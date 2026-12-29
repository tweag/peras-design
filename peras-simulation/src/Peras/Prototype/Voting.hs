{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE RecordWildCards #-}

module Peras.Prototype.Voting where

import Prelude hiding (round)

import Control.Concurrent.Class.MonadSTM (MonadSTM (..))
import Control.Monad (when)
import Control.Monad.Except (ExceptT (..), runExceptT)
import Control.Monad.Trans (lift)
import Control.Tracer (Tracer, traceWith)
import Data.Foldable (toList)
import qualified Data.Map as Map (lookup)
import qualified Data.Set as Set (insert, singleton)
import Peras.Block (Block (..), Certificate (..), Party (pid))
import Peras.Chain (Chain, referenceRound, seenInCertificateRound)
import Peras.Crypto (Hashable (..))
import Peras.Numbering (SlotNumber)
import Peras.Orphans ()
import Peras.Prototype.Crypto (createMembershipProof, createSignedVote, isCommitteeMember)
import Peras.Prototype.Trace (PerasLog (..))
import Peras.Prototype.Types (BlockSelection, DiffuseVote, PerasParams (..), PerasResult, PerasState (..), genesisHash, inRound, newRound)

-- Party P does the following at the beginning of each voting round r:
voting ::
  MonadSTM m =>
  Tracer m PerasLog ->
  PerasParams ->
  Party ->
  TVar m PerasState ->
  SlotNumber ->
  BlockSelection m ->
  DiffuseVote m ->
  m (PerasResult ())
voting tracer params@MkPerasParams{perasR, perasK, perasU, perasLmax, perasRboot, perasΔ} party perasState slotNumber blockSelection diffuseVote =
  if newRound slotNumber params
    then runExceptT $ do
      MkPerasState{..} <- lift $ readTVarIO perasState
      -- 1. Invoke BlockSelection(r) when in the first slot of r to get valid voting candidate B in slot r U + T.
      ExceptT (blockSelection params party perasState roundNumber) >>= \case
        Nothing -> pure ()
        Just (block, stake) ->
          -- 2. If party P is (voting) committee member in a round r,
          when (isCommitteeMember party roundNumber) $ do
            let
              -- (VR-1A) The previous round's certificate was first seen by
              -- the inclusive deadline (r - 1) * U + Δ, in that round.
              vr1a =
                flip any certPrime $ \cert ->
                  round cert + 1 == roundNumber
                    && seenInCertificateRound
                      (fromIntegral perasU)
                      (fromIntegral perasΔ)
                      cert
                      (Map.lookup cert certs)
              -- (VR-1B) B extends the block certified by cert', or
              vr1b = any (\cert -> extends block cert $ toList chains) certPrime
              -- (VR-2A) r >= round(cert') + R, if there is a cert',
              vr2a = all (\cert -> roundNumber >= round cert + fromIntegral perasR) certPrime
              -- (VR-2B) r = r0 + c K for some c >= 0, where r0 is round(cert*),
              -- or the bootstrap round if that is later, and
              vr2b =
                flip any (referenceRound (fromInteger <$> perasRboot) (round <$> certStar)) $ \r0 ->
                  roundNumber >= r0
                    && fromIntegral (roundNumber - r0) `mod` perasK == 0
              MkBlock{slotNumber = blockSlot} = block
              -- (VR-3) B is not too old. Block selection checks that it is old enough.
              vr3 = fromIntegral blockSlot + perasLmax >= fromIntegral slotNumber
            lift $ traceWith tracer $ VotingLogic (pid party) vr1a vr1b vr2a vr2b vr3
            -- then create a vote v = (r, P, h, π, σ)
            when ((vr1a && vr1b || vr2a && vr2b) && vr3) $
              do
                proofM <- ExceptT $ createMembershipProof roundNumber (Set.singleton party)
                -- h is the hash of B,
                -- π is the committee-membership proof,
                -- and σ is a signature on the rest of v.
                vote <- ExceptT $ createSignedVote party roundNumber (hash block) proofM stake
                -- Add v to V and diffuse it.
                lift $ atomically $ modifyTVar' perasState $ \s -> s{votes = vote `Set.insert` votes}
                ExceptT $ diffuseVote (fromIntegral $ fromIntegral roundNumber * perasU) vote
                lift $ traceWith tracer $ CastVote (pid party) vote
    else pure $ pure ()
 where
  roundNumber = inRound slotNumber params

-- | Check whether a block extends the block certified in a certificate.
-- Note that the `extends` relationship is transitive ''and'' reflexive.
extends :: Block -> Certificate -> [Chain] -> Bool
extends block cert chain
  | blockRef cert == genesisHash = True -- All blocks extend genesis.
  | otherwise = any chainExtends chain
 where
  chainExtends :: Chain -> Bool
  chainExtends =
    any ((== blockRef cert) . hash) -- Is the certified block on the chain?
      . dropWhile ((/= hash block) . hash) -- Truncate the chain to the block in question.

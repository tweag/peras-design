{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE TupleSections #-}

module Peras.Prototype.VotingSpec where

import Control.Concurrent.Class.MonadSTM (MonadSTM (readTVarIO), newTVarIO)
import Control.Monad (void)
import Control.Tracer (nullTracer)
import Data.Default (def)
import Data.Foldable (toList)
import qualified Data.Map as Map
import qualified Data.Set as Set
import Peras.Arbitraries (generateWith)
import Peras.Block (Block (..), Certificate (..))
import qualified Peras.Conformance.Model as Model
import Peras.Crypto (hash)
import qualified Peras.Prototype.BlockSelection as Selection (selectBlock)
import Peras.Prototype.Crypto (mkParty)
import Peras.Prototype.Diffusion (allPendingVotes, defaultDiffuser, diffuseVote)
import Peras.Prototype.Types (PerasParams (..), PerasState (..), initialPerasState)
import Peras.Prototype.Voting (voting)
import Test.Hspec (Spec, describe, it, shouldBe, shouldReturn)
import Test.QuickCheck (arbitrary)
import Prelude hiding (round)

spec :: Spec
spec = do
  let params@MkPerasParams{perasR, perasU} =
        def
          { perasU = 20
          , perasA = 2160
          , perasR = 100
          , perasK = 100
          , perasL = 30
          , perasLmax = 200
          , perasτ = 75
          , perasB = 100
          , perasΔ = 5
          }
      roundNumber = 430
      slotNumber = fromInteger $ fromIntegral roundNumber * perasU
      someChain = [block{slotNumber = youngEnough} | block <- arbitrary `generateWith` 42]
      youngEnough = slotNumber - 200
      someCertificate = (arbitrary `generateWith` 42){round = roundNumber - 1, blockRef = hash (head someChain)}
      someBlock = (arbitrary `generateWith` 12){parentBlock = blockRef someCertificate, slotNumber = youngEnough}
      selectBlock _ _ _ _ = pure $ Right $ Just (someBlock, 1)
      committeeMember = mkParty (arbitrary `generateWith` 42) [] [roundNumber]
      nonCommitteeMember = mkParty (arbitrary `generateWith` 42) [] []
      steadyState =
        initialPerasState
          { chainPref = someChain
          , certPrime = Just someCertificate
          , certs = Map.singleton someCertificate (fromInteger ((fromIntegral roundNumber - 1) * perasU))
          , chains = Set.singleton someChain
          }

      checkReceipt label receipt expected = it label $ do
        let received = maybe Map.empty (Map.singleton someCertificate) receipt
            model =
              Model.initialModelState
                { Model.clock = slotNumber
                , Model.protocol = params
                , Model.allSeenCerts = [someCertificate]
                , Model.certSeenSlots = Map.toList received
                }
            selectCertified _ _ _ _ = pure $ Right $ Just (head someChain, 1)
        Model.vr1A model `shouldBe` expected
        perasState <- newTVarIO steadyState{certs = received}
        diffuser <- newTVarIO $ defaultDiffuser 0
        result <- voting nullTracer params committeeMember perasState slotNumber selectCertified (diffuseVote diffuser)
        result `shouldBe` Right ()
        length . allPendingVotes <$> readTVarIO diffuser `shouldReturn` (if expected then 1 else 0)

      certRoundStart = fromInteger $ (fromIntegral roundNumber - 1) * perasU

  describe "VR1-A certificate receipt window" $ do
    checkReceipt "accepts receipt at the start of the certificate's round" (Just certRoundStart) True
    checkReceipt "accepts receipt exactly at the Delta deadline" (Just (certRoundStart + 5)) True
    checkReceipt "rejects receipt one slot after the Delta deadline" (Just (certRoundStart + 6)) False
    checkReceipt "rejects receipt in the voting round" (Just slotNumber) False
    checkReceipt "rejects receipt before the certificate's round" (Just (certRoundStart - 1)) False
    checkReceipt "rejects certificates without a receipt timestamp" Nothing False
    it "is not satisfied without any certificate" $
      Model.vr1A Model.initialModelState{Model.clock = 5} `shouldBe` False

  describe "VR-2B bootstrap and end of a cooldown" $ do
    -- The round is 430 and both R and K are 100, so voting can only start by VR-2.
    let checkStart label perasRboot onChain expected = it label $ do
          let params' = params{perasRboot}
              base = (head someChain){certificate = Nothing}
              cert = (\r -> MkCertificate r (hash base) 100) <$> onChain
              tip = someBlock{parentBlock = hash base, slotNumber = slotNumber - 50, certificate = cert}
              chain = [tip, base]
              seen = (,1) <$> toList cert
              model =
                Model.initialModelState
                  { Model.clock = slotNumber
                  , Model.protocol = params'
                  , Model.allChains = [chain]
                  , Model.allSeenCerts = toList cert
                  , Model.certSeenSlots = seen
                  }
          Model.checkVotingRules model `shouldBe` expected
          perasState <-
            newTVarIO
              initialPerasState
                { chainPref = chain
                , chains = Set.singleton chain
                , certPrime = cert
                , certStar = cert
                , certs = Map.fromList seen
                }
          diffuser <- newTVarIO $ defaultDiffuser 0
          result <- voting nullTracer params' committeeMember perasState slotNumber (Selection.selectBlock nullTracer) (diffuseVote diffuser)
          result `shouldBe` Right ()
          length . allPendingVotes <$> readTVarIO diffuser `shouldReturn` (if expected then 1 else 0)
    checkStart "does not vote without a certificate and a bootstrap round" Nothing Nothing False
    checkStart "votes in the bootstrap round" (Just 430) Nothing True
    checkStart "votes a multiple of K rounds after the bootstrap round" (Just 230) Nothing True
    checkStart "does not vote in between" (Just 231) Nothing False
    checkStart "does not vote before the bootstrap round" (Just 530) Nothing False
    checkStart "votes a multiple of K rounds after the certificate on chain" Nothing (Just 230) True
    checkStart "ignores a bootstrap round before the certificate on chain" (Just 129) (Just 230) True
    checkStart "prefers a bootstrap round after the certificate on chain" (Just 231) (Just 230) False
    checkStart "resumes voting with a new bootstrap round" (Just 330) (Just 231) True

  describe "VR-3 block age" $ do
    let checkAge label age expected = it label $ do
          let block = (head someChain){slotNumber = slotNumber - age}
              chain = [block]
              cert = someCertificate{blockRef = hash block}
              seen = [(cert, certRoundStart)]
              model =
                Model.initialModelState
                  { Model.clock = slotNumber
                  , Model.protocol = params
                  , Model.allChains = [chain]
                  , Model.allSeenCerts = [cert]
                  , Model.certSeenSlots = seen
                  }
          (Model.vr1A model && Model.vr1B model) `shouldBe` (age > 30)
          Model.checkVotingRules model `shouldBe` expected
          perasState <-
            newTVarIO
              steadyState{chainPref = chain, chains = Set.singleton chain, certPrime = Just cert, certs = Map.fromList seen}
          diffuser <- newTVarIO $ defaultDiffuser 0
          result <- voting nullTracer params committeeMember perasState slotNumber (Selection.selectBlock nullTracer) (diffuseVote diffuser)
          result `shouldBe` Right ()
          length . allPendingVotes <$> readTVarIO diffuser `shouldReturn` (if expected then 1 else 0)
    checkAge "does not vote for a block that is L slots old" 30 False
    checkAge "votes for a block that is more than L slots old" 31 True
    checkAge "votes for a block that is Lmax slots old" 200 True
    checkAge "does not vote for a block that is more than Lmax slots old" 201 False

  {- FIXME: Needs a better generator.
    it "votes on selectBlock's block given party is committee member" $ do
      perasState <- newTVarIO steadyState
      diffuser <- newTVarIO $ defaultDiffuser 0

      void $
        voting
          nullTracer
          params
          committeeMember
          perasState
          roundNumber
          selectBlock
          (diffuseVote diffuser)

      Set.size . pendingVotes <$> readTVarIO diffuser `shouldReturn` 1
  -}

  it "does not vote given party is not committee member" $ do
    perasState <- newTVarIO steadyState
    diffuser <- newTVarIO $ defaultDiffuser 0

    void $
      voting
        nullTracer
        params
        nonCommitteeMember
        perasState
        slotNumber
        selectBlock
        (diffuseVote diffuser)

    allPendingVotes <$> readTVarIO diffuser `shouldReturn` mempty

  it "VR1-A - does not vote if last seen certificate is older than previous round" $ do
    let certPrime = Just someCertificate{round = roundNumber - 2}
        lastSeenCertificateOlderThanPreviousRound = initialPerasState{certPrime}
    perasState <- newTVarIO lastSeenCertificateOlderThanPreviousRound
    diffuser <- newTVarIO $ defaultDiffuser 0

    void $
      voting
        nullTracer
        params
        committeeMember
        perasState
        slotNumber
        selectBlock
        (diffuseVote diffuser)

    allPendingVotes <$> readTVarIO diffuser `shouldReturn` mempty

  describe "VR1-B" $ do
    it "does not vote if block does not extend last seen certificate" $ do
      let blockOnFork = someBlock{parentBlock = arbitrary `generateWith` 41}
          selectBlockSelectsFork _ _ _ _ = pure $ Right $ Just (blockOnFork, 1)
      perasState <- newTVarIO steadyState
      diffuser <- newTVarIO $ defaultDiffuser 0

      void $
        voting
          nullTracer
          params
          committeeMember
          perasState
          slotNumber
          selectBlockSelectsFork
          (diffuseVote diffuser)

      allPendingVotes <$> readTVarIO diffuser `shouldReturn` mempty

    it "does vote if block is same as the one from last seen certificate" $ do
      let certifiedBlock = head someChain
          selectBlockSelectsCertifiedBlock _ _ _ _ = pure $ Right $ Just (certifiedBlock, 1)
      perasState <- newTVarIO steadyState
      diffuser <- newTVarIO $ defaultDiffuser 0

      void $
        voting
          nullTracer
          params
          committeeMember
          perasState
          slotNumber
          selectBlockSelectsCertifiedBlock
          (diffuseVote diffuser)

      length . allPendingVotes <$> readTVarIO diffuser `shouldReturn` 1

    it "only vote at beginning of round" $ do
      let certifiedBlock = head someChain
          selectBlockSelectsCertifiedBlock _ _ _ _ = pure $ Right $ Just (certifiedBlock, 1)
      perasState <- newTVarIO steadyState
      diffuser <- newTVarIO $ defaultDiffuser 0

      void $
        voting
          nullTracer
          params
          committeeMember
          perasState
          (slotNumber + 1)
          selectBlockSelectsCertifiedBlock
          (diffuseVote diffuser)

      allPendingVotes <$> readTVarIO diffuser `shouldReturn` mempty

  it "VR2-A - votes on selectBlock's block given last seen certificate is older than cooldown period" $ do
    let cooldownState = steadyState{certPrime = Just someCertificate{round = roundNumber - fromInteger perasR}, certStar = Just someCertificate{round = 430 - 2 * 100}}
    perasState <- newTVarIO cooldownState
    diffuser <- newTVarIO $ defaultDiffuser 0

    void $
      voting
        nullTracer
        params
        committeeMember
        perasState
        slotNumber
        selectBlock
        (diffuseVote diffuser)

    length . allPendingVotes <$> readTVarIO diffuser `shouldReturn` 1

  it "VR2-B - Cooldown periods have ended." $ do
    let cooldownState =
          steadyState
            { certPrime = Just someCertificate{round = roundNumber - fromInteger perasR}
            , certStar = Just someCertificate{round = 430 - 2 * 100}
            }
    perasState <- newTVarIO cooldownState
    diffuser <- newTVarIO $ defaultDiffuser 0

    void $
      voting
        nullTracer
        params
        committeeMember
        perasState
        slotNumber
        selectBlock
        (diffuseVote diffuser)

    length . allPendingVotes <$> readTVarIO diffuser `shouldReturn` 1

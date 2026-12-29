module Peras.Prototype.FetchingSpec where

import Control.Concurrent.Class.MonadSTM (newTVarIO, readTVarIO)
import Control.Tracer (nullTracer)
import Data.List (nub)
import qualified Data.Map as Map
import qualified Data.Set as Set
import Peras.Arbitraries (generateWith)
import Peras.Block (Block (certificate), Certificate (..))
import qualified Peras.Chain as Vote
import qualified Peras.Conformance.Model as Model
import Peras.Crypto (hash)
import Peras.Numbering (RoundNumber)
import Peras.Prototype.Crypto (mkParty)
import Peras.Prototype.Fetching (chainWeight, fetching)
import Peras.Prototype.Types (PerasParams (..), PerasState (..), initialPerasState)
import Test.Hspec (Spec, describe, it, shouldBe, shouldReturn)
import Test.Hspec.QuickCheck (prop)
import Test.QuickCheck (Gen, NonEmptyList (NonEmpty), arbitrary, checkCoverage, chooseInteger, cover, elements, forAll)

spec :: Spec
spec = do
  let block = arbitrary `generateWith` 42 :: Block
      otherBlock = arbitrary `generateWith` 43 :: Block
      cert = MkCertificate 1 (hash block) 7
      heavierCert = MkCertificate 2 (hash block) 19
      unrelatedCert = MkCertificate 3 (hash otherBlock) 100
  describe "Certificate weights" $ do
    it "counts blocks without certificates" $
      chainWeight Set.empty [block, otherBlock] `shouldBe` 2
    it "adds up the weights of all certificates for a block and ignores unrelated certificates" $ do
      let certs' = [cert, heavierCert, unrelatedCert]
      chainWeight (Set.fromList certs') [block] `shouldBe` 27
      Model.chainWeight certs' [block] `shouldBe` 27
    it "does not add a boost for a zero-weight certificate" $
      chainWeight (Set.singleton cert{weight = 0}) [block] `shouldBe` 1
    it "includes weight in certificate equality and ordering" $ do
      let changed = cert{weight = 19}
      (cert == changed) `shouldBe` False
      compare cert changed `shouldBe` LT
      Set.size (Set.fromList [cert, changed]) `shouldBe` 2
    it "rejects chains with a wrong boost in a certificate" $ do
      let params = Model.testParams
          withBoost b = [block{certificate = Just cert{weight = fromInteger b}}]
          fetchChain chain = do
            stateVar <- newTVarIO initialPerasState
            fetching nullTracer params (mkParty 1 [] []) stateVar 7 [chain] [] `shouldReturn` Right ()
            readTVarIO stateVar
      accepted <- fetchChain . withBoost $ perasB params
      chainPref accepted `shouldBe` withBoost (perasB params)
      rejected <- fetchChain . withBoost $ perasB params + 1
      (chainPref rejected, Map.size $ certs rejected) `shouldBe` ([], 0)
    prop "prototype and conformance chain weights agree" $ \(NonEmpty blocks) rounds ->
      -- Certify blocks of the chain: arbitrary certificates would match none.
      forAll (nub <$> traverse (certifyOneOf blocks) rounds) $ \certs' ->
        checkCoverage . cover 30 (length (nub $ blockRef <$> certs') < length certs') "block with several certificates" $
          chainWeight (Set.fromList certs') blocks == fromIntegral (Model.chainWeight certs' blocks)
    mapM_ (checkParameter block) [0, 7, 23]

  describe "Certificate first-seen times" $ do
    it "preserves the original receipt time when fetching a certificate again" $ do
      let certifiedChain = [block{certificate = Just validCert}]
          validCert = cert{weight = fromInteger $ perasB Model.testParams}
          model = Model.initialModelState{Model.clock = 7}
          once = Model.addChain' model certifiedChain
          twice = Model.addChain' once{Model.clock = 12} certifiedChain
      Model.certificateFirstSeen once validCert `shouldBe` Just 7
      Model.certificateFirstSeen twice validCert `shouldBe` Just 7
      stateVar <- newTVarIO initialPerasState
      fetching nullTracer Model.testParams (mkParty 1 [] []) stateVar 7 [certifiedChain] [] `shouldReturn` Right ()
      fetching nullTracer Model.testParams (mkParty 1 [] []) stateVar 12 [certifiedChain] [] `shouldReturn` Right ()
      state <- readTVarIO stateVar
      Map.lookup validCert (certs state) `shouldBe` Just 7
    it "records the slot in which a quorum creates a certificate" $ do
      let vote = (arbitrary `generateWith` 42){Vote.votingRound = 1, Vote.blockHash = hash block}
          model = Model.initialModelState{Model.clock = 7}
          updated = Model.addVote' model vote
          expected = MkCertificate 1 (hash block) (fromIntegral (perasB Model.testParams))
      Model.certificateFirstSeen updated expected `shouldBe` Just 7

  describe "Weighted quorum" $ do
    -- Parties 1 to 3 have weights 1, 2 and 3; the quorum is 4.
    let params = Model.testParams{perasτ = 4, perasWeights = [(1, 1), (2, 2), (3, 3)]}
        voteBy party target = (arbitrary `generateWith` 42){Vote.votingRound = 1, Vote.creatorId = party, Vote.blockHash = hash target}
        checkQuorum label votes' expected = it label $ do
          let model = foldl Model.addVote' Model.initialModelState{Model.protocol = params} votes'
          fmap blockRef (Model.allSeenCerts model) `shouldBe` expected
          stateVar <- newTVarIO initialPerasState
          fetching nullTracer params (mkParty 9 [] []) stateVar 1 [] votes' `shouldReturn` Right ()
          state <- readTVarIO stateVar
          fmap blockRef (Map.keys $ certs state) `shouldBe` expected
    checkQuorum "is not reached by the number of votes" [voteBy 1 block, voteBy 2 block] []
    checkQuorum "is reached by enough weight" [voteBy 1 block, voteBy 3 block] [hash block]
    checkQuorum "does not count votes for another block" [voteBy 1 block, voteBy 3 otherBlock] []
    checkQuorum "counts a party once" [voteBy 3 block, voteBy 3 block] []
    checkQuorum "ignores an equivocating vote" [voteBy 3 otherBlock, voteBy 3 block, voteBy 1 block] []

certifyOneOf :: [Block] -> RoundNumber -> Gen Certificate
certifyOneOf blocks r = MkCertificate r . hash <$> elements blocks <*> (fromInteger <$> chooseInteger (0, 20))

checkParameter :: Block -> Integer -> Spec
checkParameter block boost =
  it ("creates certificates using current B = " <> show boost) $ do
    let params = Model.testParams{perasB = boost, perasτ = 1}
        vote = (arbitrary `generateWith` 42){Vote.votingRound = 1, Vote.blockHash = hash block}
        expected = MkCertificate 1 (hash block) (fromIntegral boost)
        model = Model.initialModelState{Model.protocol = params, Model.allVotes = [vote]}
    Model.certsFromQuorum model `shouldBe` [expected]
    stateVar <- newTVarIO initialPerasState
    result <- fetching nullTracer params (mkParty 1 [] []) stateVar 1 [[block{certificate = Nothing}]] [vote]
    result `shouldBe` Right ()
    state <- readTVarIO stateVar
    Map.member expected (certs state) `shouldBe` True
    chainWeight (Map.keysSet (certs state)) [block] `shouldBe` 1 + boost
    -- A later parameter change must not reweight an existing certificate.
    result' <- fetching nullTracer params{perasB = boost + 100} (mkParty 1 [] []) stateVar 2 [] []
    result' `shouldBe` Right ()
    state' <- readTVarIO stateVar
    chainWeight (Map.keysSet (certs state')) [block] `shouldBe` 1 + boost

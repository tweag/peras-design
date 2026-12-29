
module Peras.Conformance.Params where

open import Data.Nat

{-# FOREIGN AGDA2HS
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RecordWildCards #-}
{-# OPTIONS_GHC -fno-warn-missing-pattern-synonym-signatures #-}
{-# OPTIONS_GHC -fno-warn-missing-signatures #-}
{-# OPTIONS_GHC -fno-warn-name-shadowing #-}
{-# OPTIONS_GHC -fno-warn-type-defaults #-}
{-# OPTIONS_GHC -fno-warn-unused-imports #-}
{-# OPTIONS_GHC -fno-warn-unused-matches #-}
#-}

{-# FOREIGN AGDA2HS
import Data.Aeson (FromJSON, ToJSON)
import qualified Data.Aeson as A
import Data.Default (Default (..))
import GHC.Generics (Generic)
#-}

open import Haskell.Prelude

record PerasParams : Set where
  constructor MkPerasParams
  field
    perasU : ℕ
    -- ^ Round length, in slots
    perasA : ℕ
    -- ^ Certificate expiration age, in slots
    perasR : ℕ
    -- ^ Length of chain-ignorance period, in rounds
    perasK : ℕ
    -- ^ Length of cool-down period, in rounds
    perasL : ℕ
    -- ^ Minimum age for voted block, in slots (exclusive)
    perasLmax : ℕ
    -- ^ Maximum age for voted block, in slots (inclusive)
    perasτ : ℕ
    -- ^ Voting weight needed for a quorum
    perasRboot : Maybe ℕ
    -- ^ Bootstrap round, if any
    perasB : ℕ
    -- ^ Certificate boost, in blocks
    perasT : ℕ
    -- ^ Termination bound for block selection, in slots
    perasΔ : ℕ
    -- ^ Delivery guarantee for diffusion, in slots
    perasWeights : List (ℕ × ℕ)
    -- ^ Voting weight of parties, 1 for a party that is not listed. This is not
    --   a protocol parameter: a real node computes it from the stake distribution.
    @0 ⦃ perasNonZeroU ⦄ : NonZero perasU
    @0 ⦃ perasNonZeroK ⦄ : NonZero perasK

{-# FOREIGN AGDA2HS
data PerasParams = MkPerasParams{perasU :: Integer,
                                 perasA :: Integer, perasR :: Integer, perasK :: Integer,
                                 perasL :: Integer, perasLmax :: Integer, perasτ :: Integer, perasRboot :: Maybe Integer, perasB :: Integer,
                                 perasT :: Integer, perasΔ :: Integer,
                                 perasWeights :: [(Integer, Integer)]}
  deriving (Eq, Generic, Show)
#-}

open PerasParams public

defaultPerasParams : PerasParams
defaultPerasParams =
  record
    { perasU = 20
    ; perasA = 200
    ; perasR = 10
    ; perasK = 17
    ; perasL = 10
    ; perasLmax = 200
    ; perasτ = 3
    ; perasRboot = Just 1
    ; perasB = 10
    ; perasT = 15
    ; perasΔ = 5
    ; perasWeights = []
    }


{-# COMPILE AGDA2HS defaultPerasParams #-}

{-# FOREIGN AGDA2HS

instance FromJSON PerasParams where
  parseJSON =
    A.withObject "PerasParams" $ \o -> do
      perasU <- o A..: "U"
      perasA <- o A..: "A"
      perasR <- o A..: "R"
      perasK <- o A..: "K"
      perasL <- o A..: "L"
      perasLmax <- o A..: "Lmax"
      perasτ <- o A..: "τ"
      perasRboot <- o A..:? "Rboot"
      perasB <- o A..: "B"
      perasT <- o A..: "T"
      perasΔ <- o A..: "Δ"
      perasWeights <- o A..:? "weights" A..!= []
      pure MkPerasParams{..}

instance ToJSON PerasParams where
  toJSON MkPerasParams{..} =
    A.object
      [ "U" A..= perasU
      , "A" A..= perasA
      , "R" A..= perasR
      , "K" A..= perasK
      , "L" A..= perasL
      , "Lmax" A..= perasLmax
      , "τ" A..= perasτ
      , "Rboot" A..= perasRboot
      , "B" A..= perasB
      , "T" A..= perasT
      , "Δ" A..= perasΔ
      , "weights" A..= perasWeights
      ]

-- FIXME: What are the actual values of T_heal, T_CQ, and T_CP?
-- For now I am assuming they all are in the order of security parameter, eg. 2160 on mainnet.
instance Default PerasParams where
  def = defaultPerasParams
#-}

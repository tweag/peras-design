```agda
module Peras.Chain where
```
```agda
open import Haskell.Prelude
open import Haskell.Extra.Dec
open import Haskell.Extra.Refinement
open import Haskell.Law.Equality

open import Data.Nat using (NonZero; _/_; _≤_)
open import Relation.Binary.PropositionalEquality using (_≢_)

open import Peras.Crypto
open import Peras.Block hiding (weight)
open import Peras.Numbering
open import Peras.Params
open import Peras.Util

{-# FOREIGN AGDA2HS
{-# LANGUAGE DeriveGeneric #-}
{-# OPTIONS_GHC -fno-warn-missing-pattern-synonym-signatures #-}
{-# OPTIONS_GHC -fno-warn-missing-signatures #-}
{-# OPTIONS_GHC -fno-warn-name-shadowing #-}
{-# OPTIONS_GHC -fno-warn-type-defaults #-}
{-# OPTIONS_GHC -fno-warn-unused-imports #-}
{-# OPTIONS_GHC -fno-warn-unused-matches #-}
import GHC.Generics (Generic)
import Prelude hiding (round)
#-}

{-# FOREIGN GHC
import qualified Peras.Chain as G
#-}
```
## Voting

### Vote

```agda
VotingWeight = Nat

record Vote : Set where
  constructor MkVote
  field votingRound : RoundNumber
        creatorId   : PartyId
        proofM      : MembershipProof
        blockHash   : Hash Block
        signature   : Signature

  votingRound' : Nat
  votingRound' = getRoundNumber votingRound

open Vote public

instance
  iVoteEq : Eq Vote
  iVoteEq ._==_ x y = votingRound x == votingRound y
                        && creatorId x == creatorId y
                        && proofM x == proofM y
                        && blockHash x == blockHash y
                        && signature x == signature y
```
```agda
{-# COMPILE AGDA2HS VotingWeight #-}
{-# COMPILE AGDA2HS Vote deriving (Generic) #-}
{-# COMPILE GHC Vote = data G.Vote (G.MkVote) #-}
{-# COMPILE AGDA2HS iVoteEq #-}
```
```agda
record Postulates : Set₁ where
  field
    VoteWeight : PartyId → RoundNumber → Nat
    IsCertificate : Certificate → Set
    IsSlotLeader : PartyId → SlotNumber → LeadershipProof → Set
    IsCommitteeMember : PartyId → RoundNumber → MembershipProof → Set
    IsBlockSignature : Block → Signature → Set
    IsVoteSignature : Vote → Signature → Set

record Network : Set₁ where
  field
    Δ : Nat
```
```agda
module _ ⦃ _ : Postulates ⦄
         where

  open Postulates ⦃...⦄

  ValidVote : Vote → Set
  ValidVote v =
    IsCommitteeMember
        (creatorId v)
        (votingRound v)
        (proofM v)
    × IsVoteSignature v (signature v)
```

Votes are weighted. The weight of a vote is not part of it: it depends on the
stake of the party that casts it, and every party can compute it.

### Equivocation relation

Equivocal votes are multiple votes by the same party for the same round.

```agda
data _∻_ : Vote → Vote → Set where

  Equivocation : ∀ {v₁ v₂}
    → creatorId v₁ ≡ creatorId v₂
    → votingRound v₁ ≡ votingRound v₂
    → v₁ ≢ v₂
    → v₁ ∻ v₂
```
A party has at most one vote per round. Any further vote is ignored, whether it is
the same vote again or an equivocation.

```agda
SameVoter : Vote → Vote → Set
SameVoter v₁ v₂ =
    creatorId v₁ ≡ creatorId v₂
  × votingRound v₁ ≡ votingRound v₂

sameVoter : Vote → Vote → Bool
sameVoter (MkVote r₁ p₁ _ _ _) (MkVote r₂ p₂ _ _ _) = p₁ == p₂ && r₁ == r₂

{-# COMPILE AGDA2HS sameVoter #-}

insertVote : Vote → List Vote → List Vote
insertVote v vs = if any (sameVoter v) vs then vs else v ∷ vs

{-# COMPILE AGDA2HS insertVote #-}
```
## Chain

```agda
Chain = List Block

{-# COMPILE AGDA2HS Chain #-}
```
```agda
certsFromChain : Chain → List Certificate
certsFromChain = mapMaybe certificate

{-# COMPILE AGDA2HS certsFromChain #-}
```
### Certificate receipt window

A certificate for round `r` must first be seen between slots `r * U` and
`r * U + Δ`, inclusive. A missing receipt time does not satisfy the rule.

```agda
SeenInCertificateRound : Nat → Nat → Certificate → Maybe SlotNumber → Set
SeenInCertificateRound u delta cert Nothing = ⊥
SeenInCertificateRound u delta cert (Just seen) =
  let start = getRoundNumber (round cert) * fromNat u
      received = getSlotNumber seen
  in start ≤ received × received ≤ start + fromNat delta

seenInCertificateRound : (u delta : Nat) → (cert : Certificate) → (seen : Maybe SlotNumber)
  → Dec (SeenInCertificateRound u delta cert seen)
seenInCertificateRound u delta cert Nothing = False ⟨ (λ ()) ⟩
seenInCertificateRound u delta cert (Just seen) =
  let start = getRoundNumber (round cert) * fromNat u
      received = getSlotNumber seen
  in decP (ge received start) (ge (start + fromNat delta) received)

{-# COMPILE AGDA2HS seenInCertificateRound #-}
```
### Reference round for the end of a cooldown

After a cooldown, voting resumes a multiple of `K` rounds after a reference round:
the round of the latest certificate on chain, or the bootstrap round if that is
later. Without either of them voting cannot start.

```agda
referenceRound : Maybe RoundNumber → Maybe RoundNumber → Maybe RoundNumber
referenceRound Nothing onChain = onChain
referenceRound (Just boot) Nothing = Just boot
referenceRound (Just boot) (Just onChain) = Just (max boot onChain)

{-# COMPILE AGDA2HS referenceRound #-}
```
```agda
insertCert : Certificate → List Certificate → List Certificate
insertCert cert [] = cert ∷ []
insertCert cert (cert' ∷ certs) =
  if cert == cert'
  then cert' ∷ certs
  else cert' ∷ insertCert cert certs

{-# COMPILE AGDA2HS insertCert #-}
```
```agda
lastSlot : ∀ (c : Chain) → SlotNumber
lastSlot = foldr max (MkSlotNumber 0) ∘ map slotNumber

{-# COMPILE AGDA2HS lastSlot #-}
```
```agda
open Params ⦃...⦄
```

```agda
module _ ⦃ _ : Hashable Block ⦄
         where

  open Hashable ⦃...⦄

  ChainExtends : Hash Block → Certificate → Chain → Set
  ChainExtends h c ch =
    Any (λ block → (hash block ≡ blockRef c))
      (dropWhile (λ block' → (hash block' /= h)) ch)

  Extends : Hash Block → Certificate → List Chain → Set
  Extends h c ch = if (blockRef c == MkHash emptyBS) then ⊤ else Any (ChainExtends h c) ch
```
Every block extends the genesis block, whose hash is empty.

The weight of a chain is computed wrt to a set of dangling votes
```agda
module _ ⦃ _ : Hashable Block ⦄
         ⦃ _ : Params ⦄
         where
```
```agda
  open Hashable ⦃...⦄
```
```agda
  StartOfRound : SlotNumber → RoundNumber → Set
  StartOfRound (MkSlotNumber sl) (MkRoundNumber r) = sl ≡ r * U
```
```agda
  rnd : Nat → ⦃ _ : NonZero U ⦄ → Nat
  rnd s = s / U
```
```agda
  v-round : SlotNumber → RoundNumber
  v-round (MkSlotNumber s) = MkRoundNumber (rnd s)
```

### Chain weight

Each block contributes one plus the weights of all certificates for that block. A
block can have several certificates, from different rounds, for example when no
new block was old enough to vote for in the later round.

```agda
  weight : Chain → List Certificate → Nat
  weight ch cts = chainWeight' 0 ch
    where
      certificateBoost : Block → Nat
      certificateBoost block = sum (map Certificate.weight (filter (λ cert → hash block == blockRef cert) cts))

      chainWeight' : Nat → Chain → Nat
      chainWeight' accum [] = accum
      chainWeight' accum (block ∷ blocks) =
        chainWeight' (accum + 1 + certificateBoost block) blocks
```

### Chain validity

A certificate in a block has to be valid, and it has to carry the right boost.
Otherwise a corrupt party could give its chain any weight. If `B` changes over
time, the value for the round of the certificate counts.

```agda
module _ ⦃ _ : Hashable Block ⦄
         ⦃ _ : Params ⦄
         ⦃ _ : Postulates ⦄
         ⦃ _ : Network ⦄

         where

  open Hashable ⦃...⦄
  open Postulates ⦃...⦄
  open Network ⦃...⦄
```
```agda
  ValidCertificate : Certificate → Set
  ValidCertificate c = IsCertificate c × Certificate.weight c ≡ B

  data ValidChain : Chain → Set where

    Genesis : ValidChain []

    Cons : ∀ {c : Chain} {b : Block}
      → IsBlockSignature b (signature b)
      → IsSlotLeader (creatorId b) (slotNumber b) (leadershipProof b)
      → compare (lastSlot c) (slotNumber b) ≡ LT
      → parentBlock b ≡ tipHash c
      → maybe ⊤ ValidCertificate (certificate b)
      → ValidChain c
      → ValidChain (b ∷ c)
```
<!--
```agda
-- | `foldl` does not exist in `Haskell.Prelude` so let's roll our own
-- but let's make it total.
foldl1Maybe : ∀ {a : Set} -> (a -> a -> a) -> List a -> Maybe a
foldl1Maybe f xs =
  foldl (λ m y -> Just (case m of λ where
                             Nothing -> y
                             (Just x)  -> f x y))
        Nothing xs

{-# COMPILE AGDA2HS foldl1Maybe #-}

prefix : List Block -> List Block -> List Block -> List Block
prefix acc (x ∷ xs) (y ∷ ys) =
  if x == y
   then prefix (x ∷ acc) xs ys
   else reverse acc
prefix acc _ _ = reverse acc

{-# COMPILE AGDA2HS prefix #-}

commonPrefix : List Chain -> List Block
commonPrefix chains =
  case listPrefix of λ where
     Nothing -> []
     (Just bs) -> reverse bs
   where
     listPrefix : Maybe (List Block)
     listPrefix = foldl1Maybe (prefix []) (map (λ l -> reverse l) chains)

{-# COMPILE AGDA2HS commonPrefix #-}
-->

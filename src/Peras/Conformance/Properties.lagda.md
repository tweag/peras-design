```agda
module Peras.Conformance.Properties where
```
<!--
```agda
open import Haskell.Prelude hiding (_<_)
import Haskell.Prelude as Haskell using (_<_)
open import Haskell.Control.Monad using (guard)
open import Haskell.Law.Equality using (cong)

open import Data.Empty using (⊥-elim)
open import Data.Nat using (_≤_; _<_; _≥_; _%_; z≤n; s≤s)
open import Data.Nat.Properties
  using (≤-refl; ≤-trans; +-mono-≤; +-monoʳ-≤; m≤m+n; <⇒≱; m≤n⇒m≤1+n; +-commutativeSemigroup)
open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using (interchange)

open import Peras.Block
open import Peras.Chain hiding (weight)
open import Peras.Conformance.Model
open import Peras.Conformance.Params
open import Peras.Crypto
open import Peras.Foreign
open import Peras.Numbering
open import Peras.Util
```
-->

# Properties of the executable model

The executable model in `Peras.Conformance.Model` is the reference for conformance
tests. This module proves properties of it, without holes. They rest on:

- the postulates of the model for cryptography, byte strings and the comparison of
  numbers (`Peras.Crypto`, `Peras.Foreign`, `Peras.Util`);
- the termination of `newQuora`, which the model asserts.

Not proved: that the model follows the small-step semantics, and the safety and
liveness of the protocol.

## At most one certificate per round

Two quorums for different blocks in the same round need parties that vote twice.
Let `W` be the weight of the whole committee and `A` the weight of the parties that
vote twice. Then two quorums are only possible if `2 τ ≤ W + A`.

The committee is a list of parties. The votes for two different blocks are given by
the parties that cast them, `s₁` and `s₂`, as seen by any two nodes. The theorem is
about committees in general: it is not yet connected to the certificates of the
model.

```agda
module QuorumIntersection {Party : Set} (w : Party → Nat) where

  weightOf : (Party → Bool) → List Party → Nat
  weightOf s [] = 0
  weightOf s (p ∷ ps) = (if s p then w p else 0) + weightOf s ps

  everyone : Party → Bool
  everyone _ = True

  -- Whoever voted for both blocks is adversarial
  HonestVoteOnce : (s₁ s₂ adversarial : Party → Bool) → Set
  HonestVoteOnce s₁ s₂ adversarial =
    ∀ p → s₁ p ≡ True → s₂ p ≡ True → adversarial p ≡ True
```
<!--
```agda
  private
    step : ∀ (b₁ b₂ a : Bool) (n : Nat)
      → (b₁ ≡ True → b₂ ≡ True → a ≡ True)
      → (if b₁ then n else 0) + (if b₂ then n else 0) ≤ n + (if a then n else 0)
    step True True a n f rewrite f refl refl = ≤-refl
    step True False a n f = +-monoʳ-≤ n z≤n
    step False True a n f = m≤m+n n _
    step False False a n f = z≤n
```
-->
```agda
  overlap-bound : ∀ s₁ s₂ adversarial → HonestVoteOnce s₁ s₂ adversarial
    → ∀ ps → weightOf s₁ ps + weightOf s₂ ps ≤ weightOf everyone ps + weightOf adversarial ps
  overlap-bound s₁ s₂ a h [] = z≤n
  overlap-bound s₁ s₂ a h (p ∷ ps)
    rewrite interchange (if s₁ p then w p else 0) (weightOf s₁ ps) (if s₂ p then w p else 0) (weightOf s₂ ps)
          | interchange (w p) (weightOf everyone ps) (if a p then w p else 0) (weightOf a ps)
    = +-mono-≤ (step (s₁ p) (s₂ p) (a p) (w p) (h p)) (overlap-bound s₁ s₂ a h ps)

  no-two-quorums : ∀ (τ : Nat) s₁ s₂ adversarial committee
    → HonestVoteOnce s₁ s₂ adversarial
    → weightOf everyone committee + weightOf adversarial committee < τ + τ
    → τ ≤ weightOf s₁ committee
    → τ ≤ weightOf s₂ committee
    → ⊥
  no-two-quorums τ s₁ s₂ a c h bound q₁ q₂ =
    ⊥-elim (<⇒≱ bound (≤-trans (+-mono-≤ q₁ q₂) (overlap-bound s₁ s₂ a h c)))
```

## Voting cannot start without a bootstrap round

A party that has seen no certificate at all, neither from votes nor on its chain,
does not vote unless there is a bootstrap round.

```agda
no-spontaneous-start : ∀ (s : NodeModel)
  → cert' s ≡ Nothing
  → certS s ≡ Nothing
  → perasRboot (protocol s) ≡ Nothing
  → CheckVotingRules s
  → ⊥
no-spontaneous-start s seen onChain boot rules
  with cert' s | certS s | perasRboot (protocol s)
no-spontaneous-start s refl refl refl (Left (() , _) , _) | Nothing | Nothing | Nothing
no-spontaneous-start s refl refl refl (Right (_ , ()) , _) | Nothing | Nothing | Nothing
```

## Parties agree on when to resume voting

Two parties in the same round, with the same parameters, whose chains have the same
latest certificate, agree on VR-2B.
<!--
```agda
private
  -- VR-2B only depends on the parameters, the round and the reference round
  Resume : PerasParams → RoundNumber → Maybe RoundNumber → Set
  Resume p r Nothing = ⊥
  Resume p r (Just ref) =
    (getRoundNumber r ≥ getRoundNumber ref)
      × (_%_ (getRoundNumber r) (perasK p) ⦃ uneraseNonZero (perasNonZeroK p) ⦄
         ≡ _%_ (getRoundNumber ref) (perasK p) ⦃ uneraseNonZero (perasNonZeroK p) ⦄)

  vr2B→resume : ∀ s ref → Vr2BFor s ref → Resume (protocol s) (rFromSlot s) ref
  vr2B→resume s (Just ref) v = v

  resume→vr2B : ∀ s ref → Resume (protocol s) (rFromSlot s) ref → Vr2BFor s ref
  resume→vr2B s (Just ref) v = v

  reference : PerasParams → Maybe Certificate → Maybe RoundNumber
  reference p c = referenceRound (fmap MkRoundNumber (perasRboot p)) (fmap round c)

  transport : ∀ {p₁ p₂ r₁ r₂ c₁ c₂} → p₁ ≡ p₂ → r₁ ≡ r₂ → c₁ ≡ c₂
    → Resume p₁ r₁ (reference p₁ c₁) → Resume p₂ r₂ (reference p₂ c₂)
  transport refl refl refl v = v
```
-->
```agda
same-restart : ∀ (s₁ s₂ : NodeModel)
  → protocol s₁ ≡ protocol s₂
  → rFromSlot s₁ ≡ rFromSlot s₂
  → certS s₁ ≡ certS s₂
  → Vr2B s₁
  → Vr2B s₂
same-restart s₁ s₂ p r c v =
  resume→vr2B s₂ _ (transport p r c (vr2B→resume s₁ _ v))
```

## Invariants of the model

```agda
-- No party has two votes in a round
Distinct : List Vote → Set
Distinct [] = ⊤
Distinct (v ∷ vs) = (any (sameVoter v) vs ≡ False) × Distinct vs

-- All certificates carry the right boost
Boosted : Nat → List Certificate → Set
Boosted b [] = ⊤
Boosted b (c ∷ cs) = (Certificate.weight c ≡ b) × Boosted b cs

record Invariant (s : NodeModel) : Set where
  constructor invariant
  field
    distinct : Distinct (allVotes s)
    boosted  : Boosted (fromNat (perasB (protocol s))) (allSeenCerts s)

open Invariant
```
The invariant holds in the initial state,
```agda
initial-invariant : Invariant initialModelState
initial-invariant = invariant tt tt
```
<!--
```agda
insertVote-distinct : ∀ v vs → Distinct vs → Distinct (insertVote v vs)
insertVote-distinct v vs d with any (sameVoter v) vs in eq
... | True = d
... | False = eq , d

insertVotes-distinct : ∀ (new : List Vote) vs → Distinct vs → Distinct (foldr insertVote vs new)
insertVotes-distinct [] vs d = d
insertVotes-distinct (v ∷ new) vs d =
  insertVote-distinct v (foldr insertVote vs new) (insertVotes-distinct new vs d)

insertCert-boosted : ∀ b c cs → Certificate.weight c ≡ b → Boosted b cs → Boosted b (insertCert c cs)
insertCert-boosted b c [] w bs = w , tt
insertCert-boosted b c (c' ∷ cs) w (w' , bs) with c == c'
... | True = w' , bs
... | False = w' , insertCert-boosted b c cs w bs

insertCerts-boosted : ∀ b new cs → Boosted b new → Boosted b cs → Boosted b (foldr insertCert cs new)
insertCerts-boosted b [] cs _ bs = bs
insertCerts-boosted b (c ∷ new) cs (w , ws) bs =
  insertCert-boosted b c (foldr insertCert cs new) w (insertCerts-boosted b new cs ws bs)

private
  filter-shorter : ∀ {a : Set} (p : a → Bool) (xs : List a) (n : Nat)
    → lengthNat xs ≤ n → lengthNat (filter p xs) ≤ n
  filter-shorter p [] n l = l
  filter-shorter p (x ∷ xs) (suc n) (s≤s l) with p x
  ... | True = s≤s (filter-shorter p xs n l)
  ... | False = m≤n⇒m≤1+n (filter-shorter p xs n l)

sameTarget : Vote → Vote → Bool
sameTarget v v' = votingRound v == votingRound v' && blockHash v == blockHash v'

-- By induction on a bound of the number of votes
newQuora-boosted : ∀ (n : Nat) weightOf b q prior vs → lengthNat vs ≤ n
  → Boosted b (newQuora weightOf b q prior vs)
newQuora-boosted n weightOf b q prior [] _ = tt
newQuora-boosted (suc n) weightOf b q prior (v ∷ vs) (s≤s l)
  with not (any (λ cert → votingRound v == round cert && blockHash v == blockRef cert) prior)
       && (sum (map weightOf (v ∷ filter (sameTarget v) vs)) >= q)
... | True = refl ,
      newQuora-boosted n weightOf b q (MkCertificate (votingRound v) (blockHash v) b ∷ prior)
        (filter (not ∘ sameTarget v) vs) (filter-shorter (not ∘ sameTarget v) vs n l)
... | False =
      newQuora-boosted n weightOf b q prior
        (filter (not ∘ sameTarget v) vs) (filter-shorter (not ∘ sameTarget v) vs n l)

private
  &&-split : ∀ (a b : Bool) → (a && b) ≡ True → (a ≡ True) × (b ≡ True)
  &&-split True True _ = refl , refl

  ==-sound : ∀ (n m : Nat) → (n == m) ≡ True → n ≡ m
  ==-sound zero zero _ = refl
  ==-sound (suc n) (suc m) e = cong suc (==-sound n m e)

  Valid : Nat → List Certificate → Set
  Valid b cs = all (λ c → Certificate.weight c == b) cs ≡ True

  valid-boosted : ∀ b cs → Valid b cs → Boosted b cs
  valid-boosted b [] _ = tt
  valid-boosted b (c ∷ cs) v with (w , ws) ← &&-split (Certificate.weight c == b) _ v
    = ==-sound _ _ w , valid-boosted b cs ws

-- Bad messages do not change the state
Unchanged : NodeModel → Maybe ((List Chain × List Vote) × NodeModel) → Set
Unchanged s Nothing = ⊤
Unchanged s (Just (_ , s')) = s ≡ s'

unchanged-guard : ∀ {c : Set} s (m : Maybe c) → Unchanged s (m >> Just (([] , []) , s))
unchanged-guard s Nothing = tt
unchanged-guard s (Just _) = refl

bad-chain : ∀ p s c → Unchanged s (transition p s (BadChain c))
bad-chain p s c = unchanged-guard s
  (guard (hasEquivocatedBlock s c || not (validCertificates (protocol s) c)))

bad-vote : ∀ p s v → Unchanged s (transition p s (BadVote v))
bad-vote p s v = unchanged-guard s (guard (hasVoted (voterId v) (votingRound v) s))

ignored : ∀ {s m out s'} → Unchanged s m → Invariant s → m ≡ Just (out , s') → Invariant s'
ignored refl i refl = i

fromQuorum-boosted : ∀ s → Boosted (fromNat (perasB (protocol s))) (allSeenCerts s)
  → Boosted (fromNat (perasB (protocol s))) (foldr insertCert (allSeenCerts s) (certsFromQuorum s))
fromQuorum-boosted s bs = insertCerts-boosted _ (certsFromQuorum s) (allSeenCerts s)
  (newQuora-boosted _ _ _ _ _ (allVotes s) ≤-refl) bs
```
-->
and every step of the model preserves it, whatever the environment does.
```agda
step-invariant : ∀ sortition (s : NodeModel) (a : EnvAction) {out s'}
  → Invariant s
  → transition sortition s a ≡ Just (out , s')
  → Invariant s'
step-invariant (leader , voter) s Tick (invariant d b) refl =
  invariant
    (insertVotes-distinct (votesInState voter (record s { clock = nextSlot (clock s) })) (allVotes s) d)
    (fromQuorum-boosted
      (record s
        { clock = nextSlot (clock s)
        ; allVotes = foldr insertVote (allVotes s) (votesInState voter (record s { clock = nextSlot (clock s) }))
        })
      b)
step-invariant _ s (NewChain (block ∷ rest)) (invariant d b) e
  with certificate block == needCert' s
     | validCertificates (protocol s) (block ∷ rest) in valid
     | slotNumber block == clock s
     | checkBlockFromOther block
     | parentBlock block == tipHash rest
     | rest == pref s
     | checkSignedBlock block
     | checkLeadershipProof (leadershipProof block)
     | lastSlot rest Haskell.< slotNumber block
     | bodyHash block == Hashable.hash hashPayload []
step-invariant _ s (NewChain (block ∷ rest)) (invariant d b) () | False | _ | _ | _ | _ | _ | _ | _ | _ | _
step-invariant _ s (NewChain (block ∷ rest)) (invariant d b) () | True | False | _ | _ | _ | _ | _ | _ | _ | _
step-invariant _ s (NewChain (block ∷ rest)) (invariant d b) () | True | True | False | _ | _ | _ | _ | _ | _ | _
step-invariant _ s (NewChain (block ∷ rest)) (invariant d b) () | True | True | True | False | _ | _ | _ | _ | _ | _
step-invariant _ s (NewChain (block ∷ rest)) (invariant d b) () | True | True | True | True | False | _ | _ | _ | _ | _
step-invariant _ s (NewChain (block ∷ rest)) (invariant d b) () | True | True | True | True | True | False | _ | _ | _ | _
step-invariant _ s (NewChain (block ∷ rest)) (invariant d b) () | True | True | True | True | True | True | False | _ | _ | _
step-invariant _ s (NewChain (block ∷ rest)) (invariant d b) () | True | True | True | True | True | True | True | False | _ | _
step-invariant _ s (NewChain (block ∷ rest)) (invariant d b) () | True | True | True | True | True | True | True | True | False | _
step-invariant _ s (NewChain (block ∷ rest)) (invariant d b) () | True | True | True | True | True | True | True | True | True | False
step-invariant _ s (NewChain (block ∷ rest)) (invariant d b) refl | True | True | True | True | True | True | True | True | True | True
  = invariant d (insertCerts-boosted _ (certsFromChain (block ∷ rest)) (allSeenCerts s)
      (valid-boosted _ (certsFromChain (block ∷ rest)) valid) b)
step-invariant _ s (NewVote v) (invariant d b) e
  with slotInRound (protocol s) (clock s) == 0
     | slotToRound (protocol s) (clock s) == votingRound v
     | checkSignedVote v
     | checkVoteFromOther v
     | isYes (checkVotingRules s)
     | votingBlockHash s == blockHash v
step-invariant _ s (NewVote v) (invariant d b) () | False | _ | _ | _ | _ | _
step-invariant _ s (NewVote v) (invariant d b) () | True | False | _ | _ | _ | _
step-invariant _ s (NewVote v) (invariant d b) () | True | True | False | _ | _ | _
step-invariant _ s (NewVote v) (invariant d b) () | True | True | True | False | _ | _
step-invariant _ s (NewVote v) (invariant d b) () | True | True | True | True | False | _
step-invariant _ s (NewVote v) (invariant d b) () | True | True | True | True | True | False
step-invariant _ s (NewVote v) (invariant d b) refl | True | True | True | True | True | True
  = invariant (insertVote-distinct v (allVotes s) d)
      (fromQuorum-boosted (record s { allVotes = insertVote v (allVotes s) }) b)
step-invariant p s (BadChain c) i e = ignored (bad-chain p s c) i e
step-invariant p s (BadVote v) i e = ignored (bad-vote p s v) i e
```

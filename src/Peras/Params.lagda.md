```agda
module Peras.Params where
```
<!--
```agda
open import Agda.Builtin.Float
open import Data.Nat using (ℕ; NonZero)
open import Haskell.Prelude using (Maybe)
```
-->
## Peras parameters
```agda
record Params : Set where
  field U : ℕ
        K : ℕ
        R : ℕ
        L : ℕ
        Lmax : ℕ
        A : ℕ
        τ : ℕ
        Rboot : Maybe ℕ
        B : ℕ
        T : ℕ

        ⦃ U-nonZero ⦄ : NonZero U
        ⦃ K-nonZero ⦄ : NonZero K

```
#### U
The length (in slots) of a voting round

#### K
The length of a cooldown period (in voting rounds). This needs to be large enough so that order of b\*n + k blocks are produced in time T\*K, where k is the current common-prefix parameter

#### R
Chain-ignorance period

#### L
Cutoff window (in slots) which is ignored to select block to vote for in a round.
A block can only be voted for if it is more than L slots old at the start of the round.

#### Lmax
The maximum age (in slots) of a block that can be voted for, at the start of the
round. It bounds how old a block can be when it is certified, which is needed to
validate certificates while syncing. The implementation derives it from the
security parameter and the active slot coefficient (k/f).

#### A
Max age for including a certificate

#### τ
The voting weight required for a quorum: more than 3/4 of the total weight of the
committee, plus a safety margin.

#### Rboot
The bootstrap round, if any. There is no certificate when Peras is enabled for the
first time, so voting can only start in this round, or a multiple of K rounds
later. It can also be used to make all parties resume voting in the same round,
as it takes precedence over older certificates on chain.

#### B
The weight boost per certificate

#### T
Termination bound for block selection, in slots

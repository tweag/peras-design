```agda
module Peras.Params where
```
<!--
```agda
open import Agda.Builtin.Float
open import Data.Nat using (ℕ; NonZero)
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
The Number of votes required for quorum (3/4\*n + 2\*δ for some δ > 0)

#### B
The weight boost per vote

#### T
Termination bound for block selection, in slots


import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.QuotientGroup.Basic


/-!
# Tits systems

We present the Weyl group by a surjection from the normalizer subgroup.  The kernel
condition identifies it with the usual quotient, without installing a normality instance.
The simple generators are specified only by generation, involutivity and the two Tits
axioms. In particular no Coxeter presentation or uniqueness of double cosets is assumed.
-/

namespace LFInfra.RootTits

open DoubleCoset
open scoped Pointwise

/-- A BN-pair with a specified quotient model and simple generating set. -/
structure TitsBNPair (G W : Type*) [Group G] [Group W] where
  B : Subgroup G
  N : Subgroup G
  π : N →* W
  S : Set W
  surj : Function.Surjective π
  ker : ∀ n : N, π n = 1 ↔ (n : G) ∈ B
  gen : B ⊔ N = ⊤
  simple_gen : Subgroup.closure S = ⊤
  invol : ∀ s ∈ S, s * s = 1
  step : ∀ s : N, π s ∈ S → ∀ (w : N) (b : G), b ∈ B →
    (s : G) * b * (w : G) ∈ doubleCoset ((s : G) * (w : G)) B B ∪ doubleCoset (w : G) B B
  thick : ∀ s : N, π s ∈ S → ∃ b : G, b ∈ B ∧ (s : G) * b * (s : G) ∉ B

end LFInfra.RootTits

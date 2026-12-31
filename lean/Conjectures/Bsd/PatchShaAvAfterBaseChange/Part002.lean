import Conjectures.Bsd.ShaAvArenaV2MxTheory
-- SPDX-License-Identifier: Apache-2.0

-- RawSpec
section
/- SPDX-License-Identifier: Apache-2.0
Modified for the faithful base-change Sha statement.
Based on openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
and CGandGameEngineLearner/goldbach-proofs (Apache 2.0).
See https://www.apache.org/licenses/LICENSE-2.0
-/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Filter

/-- Finite interpolation data together with the trivial switch. -/
def ArenaV.SuppliedBc {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : ArenaV u K) : Prop :=
  Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Theory B ∧
    ∀ M : Type, ∃ T : SwitchV B M, T.z = fun _ _ => B.zero.zero

class FiniteArenaBc : Prop where
  limit : ∃ C : ℝ, ∀ u : ParamV, C ≤ u.L →
    ∀ (K : Amb) [NumberField K] [IsGalois ℚ K] (B : ArenaV u K),
      B.SuppliedBc → ∀ q : B.Offsets, ¬ B.Prepared q

class FiniteDrawBc [ArchTorusKit] : Prop where
  kit (X : AV) [X.Algebraic] [X.Standard] [NeZero X.g]
      (F : Amb) [NumberField F] (h : X.Defined F) :
    ∃ S : Finset Nat.Primes, ∀ᶠ u in largeV X.g, ∀ A : MX.DynData X,
      A.u = u → F ≤ A.K → (∀ q ∈ A.need, q ∉ S) →
      @ArenaV.SuppliedBc A.u A.K A.num A.gal A.arena

def ViaFiniteArenaBc : Prop :=
  [MetricKit] → [TorusKit] → [ArchTorusKit] → [Approximation] →
  [FiniteDrawBc] → [FiniteArenaBc] → NoSimpleBad
end Conjectures.Bsd.ShaAvArenaV2
end
end

import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.CRT

namespace SelOrder.Places
noncomputable section
open scoped Classical Pointwise
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)

def descentSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    {H J : IntermediateField K (L K)} [NumberField H] [NumberField J]
    [Normal K H] [Normal K J] {D : ℕ}
    (h : H ≤ J) (_ : D ≠ 0) (b : S J D → J) (_ : ∀ w, IsIntegral ℤ (b w))
    (_ : ∀ (σ : G K), res H σ = 1 → ∀ w, res J σ (b w) = b (push (res J σ) w)),
    ∃ a : H, IsIntegral ℤ a ∧ ∀ w : S J D, close w.val D (IntermediateField.inclusion h a) (b w)

end
end SelOrder.Places

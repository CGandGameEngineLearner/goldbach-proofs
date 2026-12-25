module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section

lemma unfoldFinsuppLe {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : submoduleInProof_3) : idealEqLog D' w ≤ idealEqLog D w := by
  unfold idealEqLog Finsupp.sum
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (abs_nonneg _)
  have : (0 : ℝ) < D := by exact_mod_cast h0
  gcongr
lemma ConstVarSaturationData.normLeSingle {D D' i : ℕ} {p : AddMonoidAlgebraData} {I : Prop} {g : addMonoidAlgebra → submoduleInProof_3} (H : ConstVarSaturationData D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    ConstVarSaturationData D' i p I g := ⟨H.epImpl, H.sum, H.small, H.pole, H.div, fun s => (unfoldFinsuppLe h0 h _).trans (H.norm s)⟩

end
end ArithmeticProofFramework.DyadicCycleBound

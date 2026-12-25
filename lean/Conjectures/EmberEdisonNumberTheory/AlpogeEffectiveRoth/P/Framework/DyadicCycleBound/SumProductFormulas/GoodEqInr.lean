module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ShapeKindDataTags

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem goodEqInr {𝓛 : MatrixSubmoduleSrcData} {x : ℕ} (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (hψ : 𝓛.InjectiveInlCondition) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3)
    (w : zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10) → submoduleInProof_6 (𝓛.l + 1)) :
    ∑ κ, adjoinEqTop (P.good κ) * (P.cardBound_3 κ).val E w =
      P.natDegreeIdentity (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.oneLeValuation (submoduleInProof_98 E) z * adjoinEqTop (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2)) fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  rw [GoodCardBoundSubmoduleSrcData.natDegreeIdentity, aevalNeIdeal, @elimGt_4 Val.aevalEqZero_2]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : P.good κ
  · rw [← ShapeKindData.submoduleGtElim_3 (P.ok κ h) (ShapeKindData.centerInvariantNeNoneIffExists (P.ok κ h) hψ hb) E κ, oneIdentity_2 h, one_mul]
    simp only [Sum.elim_inl, oneIdentity_2 h, one_mul]
  · simp only [Sum.elim_inl, valueEqZero_9 h, zero_mul, sum_const_zero]

end
end ArithmeticProofFramework.DyadicCycleBound

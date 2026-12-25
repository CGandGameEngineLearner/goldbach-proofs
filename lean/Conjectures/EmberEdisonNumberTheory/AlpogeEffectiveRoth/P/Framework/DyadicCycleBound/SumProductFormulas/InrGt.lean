module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.MatrixSubmoduleValuationSubring
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.TermLift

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

theorem goodGt_2 {𝓛 : MatrixSubmoduleSrcData} {x c : ℕ} (hψ : 𝓛.InjectiveInlCondition) (hn : 𝓛.MatrixSubmoduleSubmoduleCondition_2 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6Impl : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.matrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x)
    (h8Impl : x ≤ 2 ^ 𝓛.T) : @StarCastGtCondition Val.aevalEqZero_2 _ _ _ (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x)
      (y : zMod 𝓛.T → Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.Cc ⊕ 𝓛.matrixSubmodule × Fin 𝓛.b ⊕ Fin 𝓛.SubmoduleMatrixCondition → F) =>
      adjoinEqTop (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.cardBound_3 fun g k => y g (.inl k)).valuationBound_20 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.cardBound_3 fun g k => y g (.inl k)).centerInvariant (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          adjoinEqTop ((P.cardBound_3 fun g k => y g (.inl k)).matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none)) :=
  goodGt hψ hn hb h5 h6Impl h7 h8Impl

theorem inrGt_6 [V : Val] {𝓛 : MatrixSubmoduleSrcData} {x c s α : ℕ} (hψ : 𝓛.InjectiveInlCondition) (hn : 𝓛.MatrixSubmoduleSubmoduleCondition_2 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (h6Impl : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.matrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x) (h8Impl : x ≤ 2 ^ 𝓛.T)
    (submoduleInProof_39 : Fin (𝓛.H + 1) → (zMod 𝓛.T → 𝓛.submonoidEnd_2 ⊕ Bool × 𝓛.subalgebraValuationSubring → F) → submoduleInProof_3) (hB : ∀ c, ArgCondition s α (submoduleInProof_39 c)) :
    StarCastGtCondition (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
             10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.matrixSubmodule + (𝓛.l + 2) * card 𝓛.matrixSubmodule_4))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (y : zMod 𝓛.T → 𝓛.valuationSubringInProof → F) =>
      P.natDegreeIdentity (fun a => 𝓛.submoduleInProof_127 y (a.1, .inr a.2)) (fun c z a b => submoduleInProof_39 c (algebraicIndependentAlgebraic z a b)) (𝓛.mulMemOfReal 0 y) (𝓛.mulMemOfReal 1 y) := by
  have valuationBound_20 : AtTopCondition.ValGoodCondition 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    @StarCastGtCondition.mono Val.aevalEqZero_2 _ _ _ _ _ _ _ _ _ (goodGt_2 hψ hn hb h5 h6Impl h7 h8Impl) le_rfl le_rfl fun P y =>
      propextExactsEq (and_congr_right' (AtTopCondition.submoduleCardIffInl (y := fun g k => y g (.inr k))).symm)
  exact (AtTopCondition.submoduleGt_46 valuationBound_20 hn hb hB).mono (AtTopCondition.cardLePow h5 h6Impl h7) (AtTopCondition.powBoundInProof_473 h5 h7) fun _ _ => rfl

end
end ArithmeticProofFramework.DyadicCycleBound

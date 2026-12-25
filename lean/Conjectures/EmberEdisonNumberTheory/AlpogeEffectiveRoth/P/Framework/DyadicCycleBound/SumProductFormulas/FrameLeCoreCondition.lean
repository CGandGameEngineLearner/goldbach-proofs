module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.UniformMordellCountSharpEqRoot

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

theorem frameLeCoreCondition {𝓛 : MatrixSubmoduleSrcData} {P : FrameFrameNormData} {k nR tNotMem G q₀ u x : ℕ} {linearIndependentInProof : Bool → ℕ} {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3}
    {f : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3} (h : LowOrbitRangeActionData P k P.σ nR tNotMem G q₀ u linearIndependentInProof E
      fun w : 𝓛.valuationSubringInProof × zMod 𝓛.T' → submoduleInProof_6 (𝓛.l + 1) => f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : linearIndependentInProof false ≤ card 𝓛.matrixSubmodule_2) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T) (h3 : tNotMem ≤ G * (𝓛.SubmoduleMatrixCondition * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.submoduleInProof_25 ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T) (h6Impl : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10 + (𝓛.H + 1) * (𝓛.π + card 𝓛.TwoNegCondition * (u + card 𝓛.Ls + card 𝓛.submoduleInProof_25) + 1)) *
      (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (h8Impl : x ≤ 2 ^ 𝓛.T) :
    ∃ PrImpl : GoodCardBoundSubmoduleSrcData 𝓛 x, ∀ L : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3, (∀ y, CoeffSupportCondition 0 P.i₀ (L y)) → ∑ y, idealEqLog P.frameInProof.D (L y) ≤ 2 ^ P.c →
      CoreCondition (2 * k / 2 ^ P.frameInProof.s) (comapBoundZeroLeOneLe P.frameInProof.H P.i₀ (∑ y, L y * f y))
        (comapBoundZeroLeOneLe P.frameInProof.H (P.i₀ + k) (∑ y, L y * ∑ κ, adjoinEqTop (PrImpl.good κ) * (PrImpl.cardBound_3 κ).val E (𝓛.submoduleInProof_127 y))) := by
  obtain ⟨R, submoduleInProof_49, _, _, lab, V, argInProof_14, hR, hExpIdentity_3, hS⟩ := h
  generalize hA : 𝓛.k₀ + k + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.TwoNegCondition * (u + card 𝓛.Ls + card 𝓛.submoduleInProof_25) + 1) = A at h7
  generalize hq : q₀ + 10 * 𝓛.T = q at h7
  obtain ⟨hA1, hV, hu⟩ := LocPosCondition.addLeCard hA
  obtain ⟨hLogBound_45, hN, hq2Impl, hk⟩ := LocPosCondition.powBoundInProof_283 hA1 (by omega) (h7.trans h8Impl)
  have hx : A * 2 ^ 𝓛.T * q ^ 1030 ≤ x * 2 ^ 𝓛.T := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ h7
  clear h7 hA
  obtain ⟨padicIntDistinct, c0, c1⟩ := LocPosCondition.existsSubmoduleSubgroup (submoduleInProof_49 := submoduleInProof_49) (subgroupInProof := Fin (2 * 𝓛.T)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨leCiSupBddAboveRangeLe, tg, hF, hc, hw⟩ := hS false 𝓛.matrixSubmodule_2 _ _ (LocPosCondition.submoduleInProof_204 (LocPosCondition.valuationSubringSubalgebra_2 𝓛)) padicIntDistinct (A * 2 ^ 𝓛.T) q (2 * 𝓛.T + 1)
    (LocPosCondition.submoduleEqZero_9 _) c0 h1 hu (by simp; omega) (by rw [pow_succ]; omega) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ zMod 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hR.trans h2)
  let TwoFamGenSymData := fun κ : zMod 𝓛.T × Fin 𝓛.k₀ → F =>
    (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ LevelReduction.ValuationCondition P.σ lab fun r => κ (e r)
  obtain ⟨cardBound_3, p1, p2⟩ := LocPosCondition.cardBoundEqElim (TwoFamGenSymData := TwoFamGenSymData) (v := fun κ => V fun r => κ (e r)) (q := q) c0 c1 (hF.supportEqAlgebraMap e)
    (fun κ g => hw _ (.inr g.2)) (fun κ g => Nat.le_of_mul_le_mul_left ((hc _ g.2).trans h3) hG) hV hLogBound_45
    (by rw [Fintype.card_fin]; omega) h4
  have toXInProof : card (zMod 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  have p3Impl := p2.evalDistinctElim (submoduleInProof_4.algebIdentity e (w := 2 * 𝓛.T + 1) P.σ argInProof_14.1 (by rw [toXInProof, pow_succ]; omega))
  refine ⟨⟨fun κ => TwoFamGenSymData fun p => κ p.1 p.2, fun κ => cardBound_3 fun p => κ p.1 p.2, fun κ g => (p1 _ g).1,
    p3Impl.le ?_ fun _ => rfl⟩, fun L l1 l2Impl => ?_⟩
  · refine (LocPosCondition.powBoundInProof_314 (by omega) (by omega) ?_ (hV.cardLeMul_7 (by omega))).trans hx
    rw [toXInProof, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show _ ≤ 3 * (A * 2 ^ 𝓛.T) by omega)
      (show _ ≤ q by omega))).trans_eq (by ring)
  · convert LocPosCondition.valuationConditionIdentity argInProof_14 hQ e L l1 l2Impl using 4 with y
    refine (Fintype.sum_equiv (Equiv.curry _ _ F) _ _ fun κ => ?_).symm
    change _ = adjoinEqTop (TwoFamGenSymData κ) * (cardBound_3 κ).val E _
    by_cases g : TwoFamGenSymData κ
    · rw [(p1 κ g).2]
    · rw [valueEqZero_9 g, zero_mul, zero_mul]

end
end ArithmeticProofFramework.DyadicCycleBound

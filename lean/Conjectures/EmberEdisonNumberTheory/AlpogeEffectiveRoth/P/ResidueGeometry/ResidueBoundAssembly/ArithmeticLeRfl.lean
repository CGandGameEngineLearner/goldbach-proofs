import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace SubringArithmeticCondition_7

theorem minEqQ (k : ℕ) : ∑ v : Fin (k + 2), (ncardCard v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [ncardCard, Fin.val_succ]
  ring

end SubringArithmeticCondition_7

theorem arithmeticLeRfl_4 : SubringArithmeticCondition_7 := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj hPowBound_73 hPowBound_75
  have ok := hs.ok
  obtain ⟨C', rfl, prodMulDistribHprod⟩ := Arithmetic.ScaleRegime.isRatBound (C₀ := 10) hA le_rfl 1 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  have prodMulDistribHprod := Arithmetic.ScaleRegime.iffSubIffSubring.1 prodMulDistribHprod s ok
  have hw := Arithmetic.ScaleRegime.iffSubIffSubring.1 Arithmetic.ScaleRegime.arithmeticSubIff_2 s ok
  have h8Impl := Arithmetic.ScaleRegime.iffSubIffSubring.1 (Arithmetic.ScaleRegime.aevalIdentity_9 8 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))
    (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))) s ok
  obtain ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ := Arithmetic.ScaleRegime.iffSubIffSubring.1 Arithmetic.ScaleRegime.lamBound_2 s ok
  rw [pow_one] at h8Impl
  have hlo : 0 ≤ lo (Arithmetic.ScaleRegime.subringMembership s) s.lam := by linarith [hw.mulBoundInProof_2]
  have e : (toNNRealSubmodule_2 (Arithmetic.ScaleRegime.subringMembership s) s.lam : ℝ) = lo (Arithmetic.ScaleRegime.subringMembership s) s.lam := Real.coe_toNNReal _ hlo
  have hJImpl : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, hred⟩ := prodMulDistribHprod U.y₁ U.y₂ _ _ _ _ U.isRatInProof_4 U.isRatInProof_5 (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := toNNRealSubmodule_2 (Arithmetic.ScaleRegime.subringMembership s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (Arithmetic.ScaleRegime.sumIffAeval s + 1 + (Arithmetic.ScaleRegime.sumIffAeval s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (sumIdentity_11 (Arithmetic.ScaleRegime.sumIffAeval s) + 2), ∃ u, A.IsFiniteStepGenerated u ∧ StepStepConditionCondition u 1 R ∧
      d.D u ≤ ncardCard v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (ncardCard v • c • w) ≤ 2 ∧ |u.firstMoment| ≤ 2 := by
    intro v
    have hvImpl : (ncardCard v : ℝ) ≤ 1 := by unfold ncardCard; split_ifs <;> norm_num
    obtain ⟨u, fin, cellInProof, hD, isOpenMemTarget, mean⟩ := (hz.smul hA (ncardCard v)).inlBound hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (Arithmetic.ScaleRegime.sumIffAeval s + 1 + (Arithmetic.ScaleRegime.sumIffAeval s + 1) + 1) := by positivity
        nlinarith [(ncardCard v).2])
    exact ⟨u, fin, cellInProof, hD, by simpa using isOpenMemTarget, by simpa using mean⟩
  choose u fin cellInProof hD isOpenMemTarget mean using round
  have spanUniv_33 : ∀ v, (ncardCard v • U.g v • c • w).firstMoment = 0 := fun v => by
    rw [L2Filtration.mulIdentity_2, (actIndEq _ _).2, hz.mean, mul_zero]
  have valuationAlgebraMap_5 : ∀ v, dist (U.g v • u v) (ncardCard v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (ncardCard v), _root_.dist_smul]
    exact isOpenMemTarget v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, radius (c • w), ?_, fun v => ⟨(fin v).valuationStrictBound _,
    supportMonomialIff.1 ((stepCondition_3 (U.g v)).2 (cellInProof v)), by rw [(actIndEq _ _).2]; exact mean v, by rw [radius, radius, ← _root_.dist_smul (U.g v) (c • w) 0, valueEqZero_4], valuationAlgebraMap_5 v,
    (distBound_2 (subEqOne A) _ (spanUniv_33 v)).1.trans (valuationAlgebraMap_5 v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.actNatAbsEq _ (fin v)
      _ ≤ ∑ v, (ncardCard v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, SubringArithmeticCondition_7.minEqQ, e, disjointUnionImpl]
        push_cast
        ring
  · have hti : lo (Arithmetic.ScaleRegime.subringMembership s) s.lam * s.tiImpl 1 ≤ 1 := by
      rw [Sc.tiImpl, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.leRfl_3.depGt U.lift₂).depGt hred).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [resIdentity_7]
    refine TranscendentalAevalCondition.distBound_48 (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.locInProof_12 U.locInProof_4 (fun E E' hE hEImpl => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [TranscendentalAevalCondition.lab, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.coneIdentityMatrixEq, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (distBound _ _ ((𝒮 p).evalEqZero_2 ((𝒮 p).T.ValuationMvPolynomialCondition j 1 E))
      ((𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' hEImpl]

end Arithmetic.E.WidthExponentTheory

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion

open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition (existsIdealMvPolynomial lab)
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl valuationIdentity_5)

namespace ArithmeticCondition_97

theorem integralConstMulLe {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem logBound_15 {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ arithmeticInProof_22 t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (integralConstMulLe t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ arithmeticInProof_22 t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [arithmeticInProof_22, pow_succ, div_eq_mul_inv]
    gcongr
  have e3Impl : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have e4 : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have e5 : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end ArithmeticCondition_97

open ArithmeticCondition_97 in
theorem logBoundPlaceForm : ArithmeticCondition_97 := by
  intro logBound aevalEqAlgebraMap placeForm K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hSubmoduleLeM hj hQ differentiableOnEqExp he₁ he₂ hPowBound_73 hPowBound_75
  obtain ⟨h, logHeightLeNum, good⟩ := aevalEqAlgebraMap U hA hW hj hQ differentiableOnEqExp he₁ he₂ hPowBound_73 hPowBound_75
  obtain ⟨hT, halImpl, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ sumIffAeval s := (Arithmetic.ScaleRegime.xLeSubring le_rfl).trans hT
  have hl : sumIffAeval s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans halImpl
  have hl1Impl : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (subringMembership s) s.lam := integralConstMulLe (by linarith) (by linarith)
  have hT2Impl : (2 : ℝ) ≤ disjointUnionImpl (sumIffAeval s) := by exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + sumIdentity_11 (sumIffAeval s) / 2)
  have hL0Impl : (0 : ℝ) < lo (subringMembership s) s.lam := by linarith
  have hAddOrderOfEqN : 1 ≤ (disjointUnionImpl (sumIffAeval s) : ℝ) * lo (subringMembership s) s.lam := by nlinarith
  have coe : (((disjointUnionImpl (sumIffAeval s) * toNNRealSubmodule_2 (subringMembership s) s.lam)⁻¹ : ℝ≥0) : ℝ) = ((disjointUnionImpl (sumIffAeval s) : ℝ) * lo (subringMembership s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, toNNRealSubmodule_2, Real.coe_toNNReal _ hL0Impl.le]
  have hNeInProof : disjointUnionImpl (sumIffAeval s) * toNNRealSubmodule_2 (subringMembership s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, toNNRealSubmodule_2, Real.coe_toNNReal _ hL0Impl.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(disjointUnionImpl (sumIffAeval s) * toNNRealSubmodule_2 (subringMembership s) s.lam)⁻¹ • h,
    (logHeightLeNum.smul hA (disjointUnionImpl (sumIffAeval s) * toNNRealSubmodule_2 (subringMembership s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hAddOrderOfEqN)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := placeForm (𝒮 p) (Q : ℤ) (logBound hW p) (hSubmoduleLeM p) hj (U.valuationIdentity_2 p)
    have hT0Impl : disjointUnionImpl (sumIffAeval s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at hT2Impl
      linarith
    set Z := hZImpl p.1 (existsIdealMvPolynomial (sumIdentity_11 (sumIffAeval s) + 2)) (fun v => ncardCard v • U.x p v) Q
    set b := (𝒮 p).T.ValuationMvPolynomialCondition j 1 (isHomogeneousMemAlgebraMap (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : disjointUnionImpl (sumIffAeval s) • aevalNeIdeal (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = (disjointUnionImpl (sumIffAeval s) * toNNRealSubmodule_2 (subringMembership s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).evalEqZero_2 b = (disjointUnionImpl (sumIffAeval s) * toNNRealSubmodule_2 (subringMembership s) s.lam)⁻¹ • (𝒮 p).evalEqZero_2 ((disjointUnionImpl (sumIffAeval s) * toNNRealSubmodule_2 (subringMembership s) s.lam) • b) := by
      rw [LamDenseIsDenseLamData.isometryDistEqEq, smul_smul, inv_mul_cancel₀ hNeInProof, one_smul]
    have d2 : dist ((𝒮 p).evalEqZero_2 Z) ((𝒮 p).evalEqZero_2 ((disjointUnionImpl (sumIffAeval s) * toNNRealSubmodule_2 (subringMembership s) s.lam) • b)) ≤
        disjointUnionImpl (sumIffAeval s) * (3 * lo (subringMembership s) s.lam * (arithmeticInProof_22 (sumIffAeval s) + (sumIffAeval s)⁻¹ ^ 8)) := by
      rw [← e0, LamDenseIsDenseLamData.distIdentity_8]
      calc dist Z _ = dist (disjointUnionImpl (sumIffAeval s) • (disjointUnionImpl (sumIffAeval s))⁻¹ • Z) (disjointUnionImpl (sumIffAeval s) • aevalNeIdeal (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ hT0Impl, one_smul]
        _ = disjointUnionImpl (sumIffAeval s) * dist ((disjointUnionImpl (sumIffAeval s))⁻¹ • Z) (aevalNeIdeal (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := RadialMetricAction.distIdentity _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := logBound_15 ht hl
    have hLe_65 : subringMembership s = (sumIffAeval s)⁻¹ ^ 2 := rfl
    rw [← hLe_65] at key
    rw [ArithmeticGaussianGeometry.resIdentity, e1, RadialMetricAction.distIdentity, coe]
    have triImpl := dist_triangle (A.reduceFiltration p.1 h) ((𝒮 p).evalEqZero_2 Z) ((𝒮 p).evalEqZero_2 ((disjointUnionImpl (sumIffAeval s) * toNNRealSubmodule_2 (subringMembership s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have depCondition_6 : 14 = lo (subringMembership s) s.lam * (14 / lo (subringMembership s) s.lam) := by field_simp
    have hLtOfLtOfLeIdentity : (0 : ℝ) < disjointUnionImpl (sumIffAeval s) := by linarith
    have hsum : dist (A.reduceFiltration p.1 h) ((𝒮 p).evalEqZero_2 Z) + disjointUnionImpl (sumIffAeval s) * (3 * lo (subringMembership s) s.lam * (arithmeticInProof_22 (sumIffAeval s) + (sumIffAeval s)⁻¹ ^ 8)) ≤
        (disjointUnionImpl (sumIffAeval s) : ℝ) * lo (subringMembership s) s.lam * (ε₁ + ε₂ + 7 / 2 * arithmeticInProof_22 (sumIffAeval s)) := by
      have hp' : dist (A.reduceFiltration p.1 h) ((𝒮 p).evalEqZero_2 Z) ≤ disjointUnionImpl (sumIffAeval s) * (lo (subringMembership s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [depCondition_6] at hp'
      have : (disjointUnionImpl (sumIffAeval s) : ℝ) * lo (subringMembership s) s.lam * (14 / lo (subringMembership s) s.lam + 3 * (sumIffAeval s)⁻¹ ^ 8) ≤
          (disjointUnionImpl (sumIffAeval s) : ℝ) * lo (subringMembership s) s.lam * (arithmeticInProof_22 (sumIffAeval s) / 2) := by gcongr
      nlinarith
    linarith

end Arithmetic.E.WidthExponentTheory

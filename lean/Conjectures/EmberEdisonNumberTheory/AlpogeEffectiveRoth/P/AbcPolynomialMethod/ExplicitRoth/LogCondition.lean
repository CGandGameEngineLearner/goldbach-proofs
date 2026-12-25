import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.CoefficientNormLeSub

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial

theorem logBound_509 {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    Real.log ((d : ℝ) * L * (L + 1) ^ d) ≤ 2 * d * (1 + Real.log L) := by
  have hDPos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hAbsPosIdentity : 0 < L := by linarith
  have hIdealEqPosOfNeZero : 0 < L + 1 := by linarith
  have hLogIdentity_11 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hLogEqBy : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hDPos
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hLogLePow_15 : Real.log (L + 1) ≤ 1 + Real.log L := by
    have h2 : L + 1 ≤ 2 * L := by linarith
    have := Real.log_le_log hIdealEqPosOfNeZero h2
    rw [Real.log_mul two_ne_zero hAbsPosIdentity.ne'] at this
    linarith
  rw [Real.log_mul (mul_pos hDPos hAbsPosIdentity).ne' (pow_ne_zero _ hIdealEqPosOfNeZero.ne'),
    Real.log_mul hDPos.ne' hAbsPosIdentity.ne', Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hLogLePow_15 hDPos.le, mul_le_mul_of_nonneg_right hd1Impl hLogIdentity_11]

theorem isCoprimeIdentity_2 (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ x' y' : ℤ, 0 < y' ∧ y' ≤ y ∧ IsCoprime x' y' ∧ (x : ℝ) / y = x' / y' := by
  obtain ⟨g, x', y', hg0, hcoImpl, hx, hy'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right x
      hy.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hValuationDistinct : 0 < y' := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨x', y', hValuationDistinct, ?_, Int.isCoprime_iff_gcd_eq_one.mpr hcoImpl, ?_⟩
  · nlinarith
  · have hMulBound_24 : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hyR : (y' : ℝ) ≠ 0 := by     exact_mod_cast hValuationDistinct.ne'
    rw [hx, hy']
    push_cast
    field_simp

theorem powLeB_6 {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e ≤ Real.log B) :
    y ^ e ≤ B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_le_exp.mpr h

theorem powLtB {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem rothBound_of_reduced_approximations {d t : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hred : 3 ≤ d → ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → IsCoprime x y → |α - x / y| ≤ 1 →
        C * (1 + Real.log (coefficientNorm f)) ≤ Real.log y →
        (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) < |α - x /
            y|) :
    RothBoundAt d (1 / ((t : ℝ) + 1)) (((d : ℝ) + 4) * (C + 8 * ((d : ℝ) + 2) * ((t : ℝ) + 1))) := by
  intro f hfd hirr α hα x y hy differentiableOnEqExp
  have hYLeP : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hF0 : optionEquivLeftEqAeval_2 (OneLeAbsCastAbsTheory.mvPolynomialInProof_191 d f) x y ≠ 0 :=
      OneLeAbsCastAbsTheory.mvPolynomialNeZero_10 hfd hd hirr x y hy.ne'
  have hL1Impl : 1 ≤ coefficientNorm f := by
    rw [← OneLeAbsCastAbsTheory.mvPolynomialEqCoefficientNorm d f]
    apply OneLeAbsCastAbsTheory.oneBound_28
    intro h
    apply hF0
    rw [h]
    simp [optionEquivLeftEqAeval_2]
  have hLogIdentity_11 : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg hL1Impl
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set submoduleInProof_19 := 1 + Real.log (coefficientNorm f) with lamInProof_78
  have hSubmoduleIdentity_112 : 1 ≤ submoduleInProof_19 := by linarith
  set T : ℝ := (t : ℝ) + 1 with hT
  have coefficientNormInProof : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  set e : ℝ := 1 / T with he
  have he0 : 0 < e := by positivity
  have hEBound : e * T = 1 := by
    rw [he]
    field_simp
  have extInProof_5 : 0 ≤ C * submoduleInProof_19 := mul_nonneg hC (by linarith)
  have hbig : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * submoduleInProof_19 ≤ Real.log y := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 4) extInProof_5]
  have hValueNonneg_46 : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * submoduleInProof_19 ≤ e * Real.log y := by
    have := mul_le_mul_of_nonneg_left hbig he0.le
    calc 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * submoduleInProof_19
        = e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * submoduleInProof_19) := by
          rw [show e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * submoduleInProof_19) =
            8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * submoduleInProof_19 * (e * T) by ring, hEBound, mul_one]
      _ ≤ e * Real.log y := this
  have hLogEqBy_9 : 0 ≤ Real.log y := Real.log_nonneg hy1
  by_cases h1 : 1 < |α - x / y|
  · exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) h1
  push_neg at h1
  have hCoefficientNormEqMulPos : 0 < (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d := by
    have : (0 : ℝ) < coefficientNorm f + 1 := by linarith
    have : (0 : ℝ) < coefficientNorm f := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have realInProof_80 : Real.log ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) ≤ 2 * d * submoduleInProof_19 :=
    logBound_509 (by omega) hL1Impl
  obtain ⟨x', y', hValuationDistinct, hHy_8, hcoImpl, heq⟩ := isCoprimeIdentity_2 x hy
  have hAdm_4 : (0 : ℝ) < y' := by exact_mod_cast hValuationDistinct
  have hAdm_6 : (1 : ℝ) ≤ y' := by exact_mod_cast hValuationDistinct
  have hLogEqLogLeLog_56 : Real.log y' ≤ Real.log y := Real.log_le_log hAdm_4 (by exact_mod_cast hHy_8)
  have hLogEqLogNonneg_103 : 0 ≤ Real.log y' := Real.log_nonneg hAdm_6
  rw [heq] at h1 ⊢
  by_cases hcaseImpl : 3 ≤ d ∧ C * submoduleInProof_19 ≤ Real.log y'
  · have hR := hred hcaseImpl.1 f hfd hirr α hα x' y' hValuationDistinct hcoImpl h1 hcaseImpl.2
    refine lt_of_le_of_lt ?_ hR
    have hToRealEqENNReal_2 : 0 < (y' : ℝ) ^ (-(2 + 11 / (12 * T))) / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) := by
      positivity
    apply powLeB_6 hYLeP hToRealEqENNReal_2
    rw [Real.log_div (Real.rpow_pos_of_pos hAdm_4 _).ne' hCoefficientNormEqMulPos.ne', Real.log_rpow hAdm_4]
    have h11Impl : 11 / (12 * T) = 11 / 12 * e := by
      rw [he]
      field_simp
    rw [h11Impl]
    have hK' : Real.log ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) ≤ e * Real.log y / 12 := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 3 * d + 8) (by linarith : (0 :
          ℝ) ≤ submoduleInProof_19)]
    linarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_56 (by positivity : (0 : ℝ) ≤ 2 + 11 / 12 * e)]
  · have hL := coefficientNormLeSub hfd hd hirr hα hValuationDistinct h1
    refine lt_of_lt_of_le ?_ hL
    have hToRealEqENNReal_2 : 0 < 1 / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * (y' : ℝ) ^ d) := by positivity
    apply powLtB hYLeP hToRealEqENNReal_2
    rw [one_div, Real.log_inv, Real.log_mul hCoefficientNormEqMulPos.ne' (pow_pos hAdm_4 d).ne', Real.log_pow]
    by_cases hD3EqAdd : 3 ≤ d
    · have hlt : Real.log y' < C * submoduleInProof_19 := by
        by_contra hc
        exact hcaseImpl ⟨hD3EqAdd, not_lt.mp hc⟩
      have hd0Impl : (0 : ℝ) < d := by linarith
      have hA : (d : ℝ) * Real.log y' < d * (C * submoduleInProof_19) := mul_lt_mul_of_pos_left hlt hd0Impl
      have hB : (d : ℝ) * (C * submoduleInProof_19) + 2 * d * submoduleInProof_19 ≤ 2 * Real.log y := by
        have hP : 0 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T - 2 * d := by
          have expInProof_148 : 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * 1 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T
              :=
            mul_le_mul_of_nonneg_left coefficientNormInProof (by positivity)
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 14) (sq_nonneg (d : ℝ))]
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 8) extInProof_5,
          mul_nonneg hP (by linarith : (0 : ℝ) ≤ submoduleInProof_19)]
      have hLogEqMulNonneg_30 : 0 ≤ e * Real.log y := mul_nonneg he0.le hLogEqBy_9
      linarith
    · have hd2Impl : d = 2 := by omega
      subst hd2Impl
      have hA : (((2 : ℕ) : ℝ))   * Real.log y' ≤ 2 * Real.log y := by
        push_cast
        linarith
      push_cast at hValueNonneg_46 realInProof_80 hA ⊢
      linarith

theorem approximationError_gt_of_binaryFormBounds {adm : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hC : AdmMvPolynomialCondition adm C)
    {d t : ℕ} (hK : adm (logInProof_29 d t) d (2 + 5 / (6 * ((t : ℝ) + 1))))
    (hd : 3 ≤ d) {f : Polynomial ℤ} (hfd : f.natDegree = d) (hirr : Irreducible (f.map
        (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) (h1 : |α -
        x / y| ≤ 1)
    (hY : (C (logInProof_29 d t) d (arithmeticRoth_9 t) : ℝ) * (1 + Real.log (coefficientNorm f)) ≤ Real.log y) :
    (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) < |α - x / y|
        := by
  have hYLeP : (0 : ℝ) < y := by exact_mod_cast hy
  have ht1Impl : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hD3EqAdd : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hDerivativeIdentity_6 : 1 / (((arithmeticRoth_9 t : ℕ) : ℝ) + 1) = 1 / (12 * ((t : ℝ) + 1)) := by
    rw [show ((arithmeticRoth_9 t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold arithmeticRoth_9; push_cast; ring]
  have hLogEqBy_128 : 1 / (12 * ((t : ℝ) + 1)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hAddIdentity_366 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hkbImpl : 1 / (((arithmeticRoth_9 t : ℕ) : ℝ) + 1) ≤ (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) := by
    rw [hDerivativeIdentity_6]
    linarith
  have hsum : (2 + 5 / (6 * ((t : ℝ) + 1))) + 1 / (((arithmeticRoth_9 t : ℕ) : ℝ) + 1) =
      2 + 11 / (12 * ((t : ℝ) + 1)) := by
    rw [hDerivativeIdentity_6]
    field_simp
    ring
  have hn : 2 ≤ logInProof_29 d t := by
    unfold logInProof_29
    omega
  have hF0 : optionEquivLeftEqAeval_2 (OneLeAbsCastAbsTheory.mvPolynomialInProof_191 d f) x y ≠ 0 :=
      OneLeAbsCastAbsTheory.mvPolynomialNeZero_10 hfd (by omega) hirr x y
      hy.ne'
  have hL1Impl : 1 ≤ coefficientNorm f := by
    rw [← OneLeAbsCastAbsTheory.mvPolynomialEqCoefficientNorm d f]
    apply OneLeAbsCastAbsTheory.oneBound_28
    intro h
    apply hF0
    rw [h]
    simp [optionEquivLeftEqAeval_2]
  have hM : (y : ℝ) ≤ maxInProof_14 x y := by
    unfold maxInProof_14
    rw [abs_of_pos hYLeP]
    exact le_max_right _ _
  have hMp : 0 < maxInProof_14 x y := lt_of_lt_of_le hYLeP hM
  have hcondImpl : (C (logInProof_29 d t) d (arithmeticRoth_9 t) : ℝ) * (1 + Real.log (IsOpenIsConnectedCondition (OneLeAbsCastAbsTheory.mvPolynomialInProof_191
      d f))) ≤
      Real.log (maxInProof_14 x y) := by
    rw [OneLeAbsCastAbsTheory.mvPolynomialEqCoefficientNorm]
    exact hY.trans (Real.log_le_log hYLeP hM)
  have hlowImpl := hC (logInProof_29 d t) d (arithmeticRoth_9 t) hn hd _ hK hkbImpl (OneLeAbsCastAbsTheory.mvPolynomialInProof_191 d f)
    ⟨OneLeAbsCastAbsTheory.mvPolynomialIsHomogeneous_12 hfd.le,
        OneLeAbsCastAbsTheory.squarefreeMvPolynomial hfd hirr⟩ x y hxy hF0 hcondImpl
  set E : ℝ := (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 1 / (((arithmeticRoth_9 t : ℕ) : ℝ) + 1) with hBallIdentity_2
  have hE0 : 0 ≤ E := by
    rw [hBallIdentity_2]
    linarith
  have hFNotMemP : (0 : ℝ) < |((optionEquivLeftEqAeval_2 (OneLeAbsCastAbsTheory.mvPolynomialInProof_191 d f) x y : ℤ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hF0
  have conjInProof_2 : maxInProof_14 x y ^ E < |((optionEquivLeftEqAeval_2 (OneLeAbsCastAbsTheory.mvPolynomialInProof_191 d f) x y : ℤ) : ℝ)| := by
    rw [Real.rpow_def_of_pos hMp, ← Real.exp_log hFNotMemP]
    apply Real.exp_lt_exp.mpr
    linarith [hlowImpl]
  have nonnegativeGt : (y : ℝ) ^ E < |((optionEquivLeftEqAeval_2 (OneLeAbsCastAbsTheory.mvPolynomialInProof_191 d f) x y : ℤ) : ℝ)| :=
    lt_of_le_of_lt (Real.rpow_le_rpow hYLeP.le hM hE0) conjInProof_2
  have hupImpl := mvPolynomialCoefficientNorm hfd (by omega) hirr hα hy h1
  have hsplit : (y : ℝ) ^ E = (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hYLeP, ← hsum, hBallIdentity_2]
    congr 1
    ring
  have hDPos : (0 : ℝ) < d := by linarith
  have hCoefficientNormEqMulPos : 0 < (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d := by
    have : (0 : ℝ) < coefficientNorm f + 1 := by linarith
    have : (0 : ℝ) < coefficientNorm f := by linarith
    positivity
  rw [div_lt_iff₀ hCoefficientNormEqMulPos]
  have hmainImpl : (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) <
      (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := by
    rw [← hsplit]
    exact lt_of_lt_of_le nonnegativeGt hupImpl
  have := lt_of_mul_lt_mul_left hmainImpl (pow_nonneg hYLeP.le d)
  linarith


theorem logInProof_124 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : IsRothExponentAdmissible (logInProof_29 d t) d (2 + 5 / (6 * ((t : ℝ) +
    1))) := by
  unfold IsRothExponentAdmissible
  have coefficientNormInProof : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hT0Impl : (t : ℝ) + 1 ≠ 0 := by linarith
  have hValueNonneg : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have hAddIdentity_60 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at hValueNonneg hAddIdentity_60 ⊢
  have hValueNonneg_22 : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have hq0Impl : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have hmxImpl : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have memComplSingletonIff_5 : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [memComplSingletonIff_5, le_div_iff₀ (by positivity)]
    nlinarith
  have hexpImpl : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have he2Impl : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hMultiplicityEqBy : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have hpmImpl : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) :=
          pow_le_pow_left₀ hq0Impl hexpImpl _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [hMultiplicityEqBy]; linarith)
      _ ≤ 1 / 2 := he2Impl
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : logInProof_29 d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold logInProof_29
    ring
  have hpn : (1 - x) ^ logInProof_29 d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ logInProof_29 d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one hq0Impl (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg hq0Impl _) hpmImpl _
  have hd1Impl : (d : ℝ) * (1 - x) ^ logInProof_29 d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ logInProof_29 d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ logInProof_29 d t * (1 - x) ^ logInProof_29 d t)
      = ((2 + δ) ^ 2) ^ logInProof_29 d t * ((d : ℝ) * (1 - x) ^ logInProof_29 d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ logInProof_29 d t * 1 := mul_le_mul_of_nonneg_left hd1Impl (by positivity)
    _ = ((2 + δ) ^ 2) ^ logInProof_29 d t := mul_one _

theorem rothThresholds_of_binaryFormBounds : LogCondition_13 := by
  intro C hC d t hd
  have h := rothBound_of_reduced_approximations (t := t) hd (C := (C (logInProof_29 d t) d (arithmeticRoth_9 t) : ℝ)) (Nat.cast_nonneg
      _)
    (fun hD3EqAdd _ hfd hirr _ hα _ _ hy hxy h1 hY =>
      approximationError_gt_of_binaryFormBounds (adm := IsRothExponentAdmissible) hC (logInProof_124 (by omega) t) hD3EqAdd hfd hirr hα hy hxy h1 hY)
  unfold logInProof_40
  push_cast
  exact h

end ExplicitBounds.RothTheorem

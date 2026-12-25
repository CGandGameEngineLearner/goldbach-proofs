import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.ArithmeticRothCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.OneBound

section

noncomputable section
namespace ExplicitBounds.OneLeAbsCastAbsTheory
open Arithmetic Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace Liouville

theorem mulLeAdd_14 (u v : ℤ) : Arithmetic.intLogHeight (u * v) ≤ Arithmetic.intLogHeight u + Arithmetic.intLogHeight v := by
  unfold Arithmetic.intLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  have h1 : (1 : ℝ) ≤ max 1 |(u : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(v : ℝ)| := le_max_left _ _
  have h3 : |(u : ℝ)| ≤ max 1 |(u : ℝ)| := le_max_right _ _
  have h4 : |(v : ℝ)| ≤ max 1 |(v : ℝ)| := le_max_right _ _
  apply max_le
  · nlinarith
  · exact mul_le_mul h3 h4 (abs_nonneg _) (by linarith)

theorem logIdentity_9 {c : ℤ} (h : c ≠ 0) : Arithmetic.intLogHeight c = Real.log |(c : ℝ)| := by
  unfold Arithmetic.intLogHeight
  rw [max_eq_right]
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

theorem valueEqZero_125 {c : ℤ} (h : |c| ≤ 1) : Arithmetic.intLogHeight c = 0 := by
  unfold Arithmetic.intLogHeight
  rw [max_eq_left (by rw [← Int.cast_abs]; exact_mod_cast h), Real.log_one]

theorem logBound_153 {c : ℤ} {R : ℝ} (h1 : 1 ≤ R)
    (h : |(c : ℝ)| ≤ R) : Arithmetic.intLogHeight c ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 h)

theorem logBound_311 {c : ℤ} {X : ℝ} {e : ℕ} (hX : 1 ≤ X) (h : |(c : ℝ)| ≤ X ^ e) :
    Arithmetic.intLogHeight c ≤ e * Real.log X := by
  rw [← Real.log_pow]
  exact logBound_153 (one_le_pow₀ hX) h

theorem valueNonneg_156 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ IsOpenIsConnectedCondition Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeffBound_2 (Φ : MvPolynomial (Fin 2) ℤ)
    (d : Fin 2 →₀ ℕ) : |(Φ.coeff d : ℝ)| ≤ IsOpenIsConnectedCondition Φ := by
  by_cases hd : d ∈ Φ.support
  · exact Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hd
  · have h0 : Φ.coeff d = 0 := by
      by_contra h
      exact hd (MvPolynomial.mem_support_iff.2 h)
    rw [h0, Int.cast_zero, abs_zero]
    exact valueNonneg_156 Φ

theorem renameCastSucc (Φ : MvPolynomial (Fin 2) ℤ) (d : Fin 3 →₀ ℕ) :
    |((rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff d : ℝ)| ≤ IsOpenIsConnectedCondition Φ := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain Fin.castSucc = d
  · obtain ⟨u, rfl⟩ := h
    rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
    exact coeffBound_2 Φ u
  · push_neg at h
    rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), Int.cast_zero,
        abs_zero]
    exact valueNonneg_156 Φ

theorem coeffEqZero_53 (Φ : MvPolynomial (Fin 2) ℤ) :
    (rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff (Finsupp.single 2 1) = 0 := by
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  have h2 : (2 : Fin 3) ∉ Set.range (Fin.castSucc : Fin 2 → Fin 3) := by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)
  have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hu
  simp only [Finsupp.mapDomain_notin_range _ _ h2, Finsupp.single_eq_same] at this
  exact absurd this (by decide)

theorem mvPolynomialCoeff_3 (Φ : MvPolynomial (Fin 2) ℤ) (hL : 1 ≤ IsOpenIsConnectedCondition Φ) (d : Fin 3 →₀ ℕ)
    (j : Unit) :
    |((mvPolynomialInProof_116 Φ j).coeff d : ℝ)| ≤ IsOpenIsConnectedCondition Φ := by
  simp only [mvPolynomialInProof_116, MvPolynomial.coeff_sub, MvPolynomial.coeff_X']
  split_ifs with h
  · subst h
    rw [coeffEqZero_53, sub_zero, Int.cast_one, abs_one]
    exact hL
  · rw [zero_sub, Int.cast_neg, abs_neg]
    exact renameCastSucc Φ d

theorem finsuppEqAdd_7 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (h : IsWeightedHomogeneous (wt a b) Φ δ)
    {d : Fin 2 →₀ ℕ} (hd : Φ.coeff d ≠ 0) : d 0 * a + d 1 * b = δ := by
  have hw := h hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  simpa [Fin.sum_univ_two, wt] using hw

theorem totalDegreeBound_31 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (ha : 0 < a)
    (hb : 0 < b) (h : IsWeightedHomogeneous (wt a b) Φ δ) : Φ.totalDegree ≤ δ := by
  unfold totalDegree
  apply Finset.sup_le
  intro d hd
  have hw := finsuppEqAdd_7 h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  nlinarith

theorem mvPolynomialBound_16 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 1 ≤ δ) (h : IsWeightedHomogeneous (wt a b) Φ δ) (j : Unit) :
        (mvPolynomialInProof_116 Φ j).totalDegree ≤ δ := by
  unfold mvPolynomialInProof_116
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X]
    exact hδ
  · exact (totalDegree_rename_le _ _).trans (totalDegreeBound_31 ha hb h)

theorem mulEqPow_38 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (y : ℤ) (hm : optionEquivLeftEqAeval_2 Φ 0 y ≠ 0) :
    ∃ j : ℕ, j * b = δ ∧ y ^ j ∣ optionEquivLeftEqAeval_2 Φ 0 y := by
  have he : optionEquivLeftEqAeval_2 Φ 0 y = ∑ d ∈ Φ.support, Φ.coeff d * (0 ^ d 0 * y ^ d 1) := by
    rw [optionEquivLeftEqAeval_2, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hd0Impl : d 0 = 0 := by
    by_contra h0
    rw [zero_pow h0, zero_mul, mul_zero] at hNeInProof
    exact hNeInProof rfl
  have hw := finsuppEqAdd_7 h (MvPolynomial.mem_support_iff.1 hd)
  rw [hd0Impl, zero_mul, zero_add] at hw
  refine ⟨d 1, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := finsuppEqAdd_7 h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 0 = 0
  · rw [h0, zero_mul, zero_add] at hw'
    have h1 : d' 1 = d 1 := Nat.eq_of_mul_eq_mul_right hb (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, one_mul]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, zero_mul, mul_zero]
    exact dvd_zero _

theorem mulEqPow_33 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (x : ℤ) (hm : optionEquivLeftEqAeval_2 Φ x 0 ≠ 0) :
    ∃ j : ℕ, j * a = δ ∧ x ^ j ∣ optionEquivLeftEqAeval_2 Φ x 0 := by
  have he : optionEquivLeftEqAeval_2 Φ x 0 = ∑ d ∈ Φ.support, Φ.coeff d * (x ^ d 0 * 0 ^ d 1) := by
    rw [optionEquivLeftEqAeval_2, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hd1Impl : d 1 = 0 := by
    by_contra h0
    rw [zero_pow h0, mul_zero, mul_zero] at hNeInProof
    exact hNeInProof rfl
  have hw := finsuppEqAdd_7 h (MvPolynomial.mem_support_iff.1 hd)
  rw [hd1Impl, zero_mul, add_zero] at hw
  refine ⟨d 0, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := finsuppEqAdd_7 h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 1 = 0
  · rw [h0, zero_mul, add_zero] at hw'
    have h1 : d' 0 = d 0 := Nat.eq_of_mul_eq_mul_right ha (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, mul_one]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, mul_zero, mul_zero]
    exact dvd_zero _

theorem valueNonneg_204 (a b : ℕ) (x y : ℤ) : 0 ≤ ratFuncSubmodule_2 a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem powBoundInProof_595 {a : ℕ} (b : ℕ) (ha : 0 < a) (x y : ℤ) : |(x : ℝ)| ≤ ratFuncSubmodule_2 a b x y ^ a := by
  calc |(x : ℝ)| = (|(x : ℝ)| ^ ((1 : ℝ) / a)) ^ a := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
    _ ≤ ratFuncSubmodule_2 a b x y ^ a := by
        gcongr
        exact le_max_left _ _

theorem powBoundInProof_654 (a : ℕ) {b : ℕ} (hb : 0 < b)
    (x y : ℤ) : |(y : ℝ)| ≤ ratFuncSubmodule_2 a b x y ^ b := by
  calc |(y : ℝ)| = (|(y : ℝ)| ^ ((1 : ℝ) / b)) ^ b := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']
    _ ≤ ratFuncSubmodule_2 a b x y ^ b := by
        gcongr
        exact le_max_right _ _

theorem powBoundInProof_777 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {y : ℤ} (hm : optionEquivLeftEqAeval_2 Φ 0 y ≠ 0) :
    ratFuncSubmodule_2 a b 0 y ^ (δ : ℝ) ≤ |(optionEquivLeftEqAeval_2 Φ 0 y : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := mulEqPow_38 hb h y hm
  have hX : ratFuncSubmodule_2 a b 0 y = |(y : ℝ)| ^ ((1 : ℝ) / b) := by
    unfold ratFuncSubmodule_2
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 ha.ne'))]
    exact max_eq_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |y ^ j| ≤ |optionEquivLeftEqAeval_2 Φ 0 y| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have hexpImpl : (1 : ℝ) / b * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), hexpImpl, Real.rpow_natCast]
  have h2 : ((|y ^ j| : ℤ) : ℝ) ≤ ((|optionEquivLeftEqAeval_2 Φ 0 y| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem powBoundInProof_822 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {x : ℤ} (hm : optionEquivLeftEqAeval_2 Φ x 0 ≠ 0) :
    ratFuncSubmodule_2 a b x 0 ^ (δ : ℝ) ≤ |(optionEquivLeftEqAeval_2 Φ x 0 : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := mulEqPow_33 ha h x hm
  have hX : ratFuncSubmodule_2 a b x 0 = |(x : ℝ)| ^ ((1 : ℝ) / a) := by
    unfold ratFuncSubmodule_2
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 hb.ne'))]
    exact max_eq_left (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |x ^ j| ≤ |optionEquivLeftEqAeval_2 Φ x 0| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hexpImpl : (1 : ℝ) / a * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), hexpImpl, Real.rpow_natCast]
  have h2 : ((|x ^ j| : ℤ) : ℝ) ≤ ((|optionEquivLeftEqAeval_2 Φ x 0| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem ltOfLtOfLePowBound {a b δ k K J₀ Q : ℕ} {e μ β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbig : a + b < δ)
    (hcomapInProof_2 : δ ≤ k) (hKBound_3 : K ≤ k) (hμ : 0 < μ) (hβ : 0 < β) (realInProof_166 : (δ : ℝ) * μ ≤ a * K + e)
    (hMatrixBound : e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (rowIdentity_2 a b δ + β))
    (hN : MvPolynomialDataCondition_8 a b δ k K e μ) (hC : IntegerPrimeVanishingCriterion (Fin 3) Unit Unit 2 1 k J₀ Q)
    {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : DataImpl a b δ Φ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : optionEquivLeftEqAeval_2 Φ x y ≠ 0) (hL1Impl : 1 ≤ IsOpenIsConnectedCondition Φ) (hJ0Impl : (J₀ : ℝ) + 1 ≤ Real.log (ratFuncSubmodule_2 a b x y))
    (hQ : (Q : ℝ) * Real.log (IsOpenIsConnectedCondition Φ) ≤ Real.log (ratFuncSubmodule_2 a b x y))
    (logInProof_160 : 1 + Real.log (IsOpenIsConnectedCondition Φ) ≤ Real.log (ratFuncSubmodule_2 a b x y))
    (i : Fin 2) (hai : a ≤ wt a b i) (hib : wt a b i ≤ b)
    (hvImpl : |((![x, y] i : ℤ) : ℝ)| = ratFuncSubmodule_2 a b x y ^ (wt a b i))
    (realInProof_58 : |(optionEquivLeftEqAeval_2 Φ x y : ℝ)| ≤ ratFuncSubmodule_2 a b x y ^ ((δ : ℝ) - rowIdentity_2 a b δ - β)) : False := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨X, hDerivativeIdentity_3⟩ : ∃ X, X = ratFuncSubmodule_2 a b x y := ⟨_, rfl⟩
  have hAddLeX : |(x : ℝ)| ≤ X ^ a := hDerivativeIdentity_3 ▸ powBoundInProof_595 b ha x y
  have distInProof_15 : |(y : ℝ)| ≤ X ^ b := hDerivativeIdentity_3 ▸ powBoundInProof_654 a hb x y
  have hClosedBallMembership : 0 ≤ X := hDerivativeIdentity_3 ▸ valueNonneg_204 a b x y
  rw [← hDerivativeIdentity_3] at hJ0Impl hQ logInProof_160 hvImpl realInProof_58
  obtain ⟨naturalInProof_3, hNaturalLog⟩ : ∃ naturalInProof_3, naturalInProof_3 = Real.log X := ⟨_, rfl⟩
  rw [← hNaturalLog] at hJ0Impl hQ logInProof_160
  have hAddEqCastNonneg : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hNaturalIdentity_5 : 1 ≤ naturalInProof_3 := by linarith
  have hNaturalIdentity_3 : 0 ≤ naturalInProof_3 := by linarith
  have hXPos : 0 < X := by
    rcases hClosedBallMembership.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at hNaturalLog
      linarith
  have hX1 : 1 ≤ X := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos hXPos.le hc.le
    linarith
  have hLogEqLogNonneg_59 : 0 ≤ Real.log (IsOpenIsConnectedCondition Φ) := Real.log_nonneg hL1Impl
  have hMulEqLogBound : Arithmetic.intLogHeight x ≤ a * naturalInProof_3 := hNaturalLog ▸ logBound_311 hX1 hAddLeX
  have hMulEqLogBound_2 : Arithmetic.intLogHeight y ≤ b * naturalInProof_3 := hNaturalLog ▸ logBound_311 hX1 distInProof_15
  have hmpos : 0 < |(optionEquivLeftEqAeval_2 Φ x y : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  have realInProof_51 : 0 ≤ rowIdentity_2 a b δ := Real.sqrt_nonneg _
  have hMinEqMinLeLeft : |(optionEquivLeftEqAeval_2 Φ x y : ℝ)| ≤ X ^ δ := by
    rw [← Real.rpow_natCast]
    exact realInProof_58.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have hLiouvilleIdentity_2 : Arithmetic.intLogHeight (optionEquivLeftEqAeval_2 Φ x y) ≤ δ * naturalInProof_3 := hNaturalLog ▸ logBound_311 hX1 hMinEqMinLeLeft
  have logInProof_153 : Arithmetic.intLogHeight (optionEquivLeftEqAeval_2 Φ x y) ≤ ((δ : ℝ) - rowIdentity_2 a b δ - β) * naturalInProof_3 := by
    rw [logIdentity_9 hm, hNaturalLog, ← Real.log_rpow hXPos]
    exact Real.log_le_log hmpos realInProof_58
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = ((max δ b : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hBd] at hMatrixBound
  have hLeMaxLeftIdentity_4 : (δ : ℝ) ≤ B := by rw [hBd]; exact_mod_cast le_max_left δ b
  have hBBound_6 : (b : ℝ) ≤ B := by rw [hBd]; exact_mod_cast le_max_right δ b
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hLe_58 : (3 : ℝ) ≤ δ := by exact_mod_cast (show 3 ≤ δ by omega)
  obtain ⟨J, hJdImpl⟩ : ∃ J : ℝ, J = 4 * B * naturalInProof_3 := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have hIdealEqBy : 0 < J := by rw [hJdImpl]; exact mul_pos (mul_pos (by norm_num) hB0) (by linarith)
  have hJne : J ≠ 0 := hIdealEqBy.ne'
  have hNaturalEqBy : 3 * naturalInProof_3 ≤ J := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * B - 3) hNaturalIdentity_3
    rw [hJdImpl]
    linarith
  obtain ⟨s, hsdImpl⟩ : ∃ s : ℝ, s = naturalInProof_3 / J := ⟨_, rfl⟩
  obtain ⟨τ, valuationInProof_91⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => Arithmetic.intLogHeight (matrixInProof_65 Φ x y l) / J := ⟨_, rfl⟩
  obtain ⟨γ, hPowIdentity_38⟩ : ∃ γ : ℝ, γ = s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ := ⟨_, rfl⟩
  have hsJImpl : s * J = naturalInProof_3 := by rw [hsdImpl, div_mul_cancel₀ _ hJne]
  have hMulEqDivMulCancel : ∀ l, τ l * J = Arithmetic.intLogHeight (matrixInProof_65 Φ x y l) := fun l => by rw [valuationInProof_91, div_mul_cancel₀ _ hJne]
  have hz0Impl : matrixInProof_65 Φ x y 0 = x := rfl
  have hz1Impl : matrixInProof_65 Φ x y 1 = y := rfl
  have hz2 : matrixInProof_65 Φ x y 2 = optionEquivLeftEqAeval_2 Φ x y := rfl
  have hzb : ∀ l, Arithmetic.intLogHeight (matrixInProof_65 Φ x y l) ≤ B * naturalInProof_3 := by
    intro l
    fin_cases l
    · exact hMulEqLogBound.trans (mul_le_mul_of_nonneg_right (hab'.trans hBBound_6) hNaturalIdentity_3)
    · exact hMulEqLogBound_2.trans (mul_le_mul_of_nonneg_right hBBound_6 hNaturalIdentity_3)
    · exact hLiouvilleIdentity_2.trans (mul_le_mul_of_nonneg_right hLeMaxLeftIdentity_4 hNaturalIdentity_3)
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => by
    rw [valuationInProof_91]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hIdealEqBy.le
  obtain ⟨D, hD0, hDl, transcendentalZMod⟩ := hN Φ hΦ
  have hv0Impl : (![x, y] i : ℤ) ≠ 0 := by fin_cases i <;> assumption
  obtain ⟨σ, hσ, supportedInProof⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * (![x, y] i : ℤ) = |(![x, y] i : ℤ)| := by
    rcases lt_or_gt_of_ne hv0Impl with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hzi : matrixInProof_65 Φ x y (Fin.castSucc i) = ![x, y] i := by fin_cases i <;> rfl
  have logHeightLeFinrank : ∀ j f, eval (matrixInProof_65 Φ x y) (mvPolynomialInProof_95 i σ j f) = |(![x, y] i : ℤ)| := by
    intro j f
    simp only [mvPolynomialInProof_95, eval_mul, eval_C, eval_X]
    rw [hzi, supportedInProof]
  have hNaturalIdentity_4 : Arithmetic.intLogHeight |(![x, y] i : ℤ)| = (wt a b i : ℝ) * naturalInProof_3 := by
    rw [logIdentity_9 (abs_ne_zero.2 hv0Impl), Int.cast_abs, abs_abs, hvImpl, Real.log_pow, hNaturalLog]
  have hwB : ((wt a b i : ℕ) : ℝ) ≤ B :=
      (by exact_mod_cast hib : ((wt a b i : ℕ) : ℝ) ≤ b).trans hBBound_6
  have hwa : (a : ℝ) ≤ ((wt a b i : ℕ) : ℝ) := by exact_mod_cast hai
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hValueNonneg_24 : 0 ≤ γ := by
    have hs0 : 0 ≤ s := by rw [hsdImpl]; exact div_nonneg hNaturalIdentity_3 hIdealEqBy.le
    have h1 : (a : ℝ) * K ≤ (wt a b i : ℝ) * K := mul_le_mul_of_nonneg_right hwa hK0
    have h2 : 0 ≤ s * ((a : ℝ) * K + e - δ * μ) := mul_nonneg hs0 (by linarith)
    have h3 : 0 ≤ τ 2 * μ := mul_nonneg (inlInProof_57 2) hμ.le
    have h4 : s * ((a : ℝ) * K) ≤ s * ((wt a b i : ℝ) * K) := mul_le_mul_of_nonneg_left h1 hs0
    have e : s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ =
        s * ((a : ℝ) * K + e - δ * μ) +
            (s * ((wt a b i : ℝ) * K) - s * ((a : ℝ) * K)) + τ 2 * μ := by ring
    rw [hPowIdentity_38, e]
    exact add_nonneg (add_nonneg h2 (sub_nonneg.2 h4)) h3
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have sigInProof_8 : γ + 1 / (k : ℝ) ≤ (K : ℝ) * ((wt a b i : ℝ) * naturalInProof_3 / J) := by
    have e1 : (γ + 1 / (k : ℝ)) * J = naturalInProof_3 * ((wt a b i : ℝ) * K + e) -
        (naturalInProof_3 * δ - Arithmetic.intLogHeight (optionEquivLeftEqAeval_2 Φ x y)) * μ + J / k := by
      have h := hMulEqDivMulCancel 2
      rw [hz2] at h
      rw [hPowIdentity_38, ← hsJImpl, ← h]
      ring
    have e2 : ((K : ℝ) * ((wt a b i : ℝ) * naturalInProof_3 / J)) * J = K * (wt a b i : ℝ) * naturalInProof_3 := by
      rw [mul_assoc, div_mul_cancel₀ _ hJne]
      ring
    have g1 : naturalInProof_3 * (e + 4 * B / k) ≤ naturalInProof_3 *
        (μ * (rowIdentity_2 a b δ + β)) := mul_le_mul_of_nonneg_left hMatrixBound hNaturalIdentity_3
    have g2 : Arithmetic.intLogHeight (optionEquivLeftEqAeval_2 Φ x y) * μ ≤
        ((δ : ℝ) - rowIdentity_2 a b δ - β) * naturalInProof_3 * μ := mul_le_mul_of_nonneg_right logInProof_153 hμ.le
    have hJLeLog : J / k = naturalInProof_3 * (4 * B / k) := by rw [hJdImpl]; ring
    refine le_of_mul_le_mul_right ?_ hIdealEqBy
    rw [e1, e2, hJLeLog]
    linarith
  have hM0Impl : x * y * optionEquivLeftEqAeval_2 Φ x y * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hm) hD0
  have lamInProof_80 : Arithmetic.intLogHeight (x * y * optionEquivLeftEqAeval_2 Φ x y * D) ≤ k * J := by
    have h1 := mulLeAdd_14 (x * y * optionEquivLeftEqAeval_2 Φ x y) D
    have h2 := mulLeAdd_14 (x * y) (optionEquivLeftEqAeval_2 Φ x y)
    have h3 := mulLeAdd_14 x y
    have h4 : (k : ℝ) * (1 + Real.log (IsOpenIsConnectedCondition Φ)) ≤ k * naturalInProof_3 := mul_le_mul_of_nonneg_left logInProof_160 hk0Impl.le
    have h5 : ((a : ℝ) + b + δ) ≤ 2 * k := by exact_mod_cast (show a + b + δ ≤ 2 * k by omega)
    have h6Impl : ((a : ℝ) + b + δ) * naturalInProof_3 ≤ 2 * k * naturalInProof_3 := mul_le_mul_of_nonneg_right h5 hNaturalIdentity_3
    have h7 : (k : ℝ) * (3 * naturalInProof_3) ≤ k * J := mul_le_mul_of_nonneg_left hNaturalEqBy hk0Impl.le
    linarith
  obtain ⟨p, hp, hPDvdM, hkp, hF⟩ := hC J (matrixInProof_65 Φ x y) (mvPolynomialInProof_116 Φ) (mvPolynomialInProof_95 i σ) (fun _ _ => K) τ (fun _ => γ)
    (x * y * optionEquivLeftEqAeval_2 Φ x y * D) (by linarith)
    (fun l => ⟨(hMulEqDivMulCancel l).ge, by
      rw [valuationInProof_91]
      rw [div_le_iff₀ hIdealEqBy]
      have := hzb l
      rw [hJdImpl]
      linarith⟩)
    (fun j => ⟨⟨(mvPolynomialBound_16 ha hb (by omega) hΦ.iso j).trans hcomapInProof_2, fun d => by
      have h1 := logBound_153 hL1Impl (mvPolynomialCoeff_3 Φ hL1Impl d j)
      have h2 : (Q : ℝ) * Arithmetic.intLogHeight ((mvPolynomialInProof_116 Φ j).coeff d) ≤ Q * Real.log (IsOpenIsConnectedCondition Φ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith⟩, by
      simp only [mvPolynomialInProof_116, map_sub, eval_X, eval_rename]
      have hzcImpl : (matrixInProof_65 Φ x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
        funext j
        fin_cases j <;> rfl
      rw [hzcImpl]
      exact sub_self _⟩)
    (fun j _ => ⟨fun f => ⟨⟨by
        simp only [mvPolynomialInProof_95]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        omega, fun d => by
        have h : |(mvPolynomialInProof_95 i σ j f).coeff d| ≤ 1 := by
          simp only [mvPolynomialInProof_95, coeff_C_mul, coeff_X']
          rcases hσ with rfl | rfl <;> split_ifs <;> simp
        rw [valueEqZero_125 h, mul_zero]
        exact hIdealEqBy.le⟩, hKBound_3, by
        rw [logHeightLeFinrank]
        exact abs_pos.2 hv0Impl, by
        rw [logHeightLeFinrank, hNaturalIdentity_4, hJdImpl]
        have := mul_le_mul_of_nonneg_right hwB hNaturalIdentity_3
        linarith⟩,
      fun f f' h => absurd (Subsingleton.elim f f') h, hValueNonneg_24, by
        rw [Fintype.sum_unique, logHeightLeFinrank, hNaturalIdentity_4]
        exact sigInProof_8⟩)
    hM0Impl lamInProof_80
  have hs0 : 0 ≤ s := by rw [hsdImpl]; exact div_nonneg hNaturalIdentity_3 hIdealEqBy.le
  have hAddEqLeTrans : ∀ l, ∀ c : ℕ, Arithmetic.intLogHeight (matrixInProof_65 Φ x y l) ≤ c * naturalInProof_3 → τ l ≤ c * s := fun l c h => by
    rw [valuationInProof_91, hsdImpl, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hIdealEqBy).2 h
  obtain ⟨F, monicInProof_34, hBall⟩ := transcendentalZMod i σ x y hσ hx hy hm p hp hkp hPDvdM s τ hs0 (inlInProof_57 0) (hAddEqLeTrans 0 a hMulEqLogBound)
      (inlInProof_57 1)
    (hAddEqLeTrans 1 b hMulEqLogBound_2) (inlInProof_57 2) (hAddEqLeTrans 2 δ hLiouvilleIdentity_2)
  rw [← hPowIdentity_38] at monicInProof_34
  exact hBall (hF F monicInProof_34)

end Liouville

open Liouville in
theorem ltOfLtOfLe_6 : MvPolynomialDataCondition_3 := by
  intro a b δ n k K J₀ Q e μ ha hab hbig hG hN hC Φ hΦ x y hm hX
  obtain ⟨hk3, hcomapInProof_2, hKBound_3, hμ, realInProof_166, hMatrixBound⟩ := hG
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hβ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have mvPowerSeriesConstantCoeff_4 : Φ ≠ 0 := by
    rintro rfl
    exact hm (by simp [optionEquivLeftEqAeval_2])
  have hL1Impl : 1 ≤ IsOpenIsConnectedCondition Φ := oneBound_28 mvPowerSeriesConstantCoeff_4
  have hLogEqLogNonneg_59 : 0 ≤ Real.log (IsOpenIsConnectedCondition Φ) := Real.log_nonneg hL1Impl
  have hAevalGtElim : (0 : ℝ) ≤ Q * Real.log (IsOpenIsConnectedCondition Φ) := mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_59
  have hCastNonnegIdentity_25 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  push_cast at hX
  have hJ0Impl : (J₀ : ℝ) + 1 ≤ Real.log (ratFuncSubmodule_2 a b x y) := by linarith
  have hQ : (Q : ℝ) * Real.log (IsOpenIsConnectedCondition Φ) ≤ Real.log (ratFuncSubmodule_2 a b x y) := by linarith
  have logInProof_160 : 1 + Real.log (IsOpenIsConnectedCondition Φ) ≤ Real.log (ratFuncSubmodule_2 a b x y) := by linarith
  have hSumNeZero : 1 ≤ Real.log (ratFuncSubmodule_2 a b x y) := by linarith
  have hXPos : 0 < ratFuncSubmodule_2 a b x y := by
    rcases (valueNonneg_204 a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at hSumNeZero
      linarith
  have hX1 : 1 < ratFuncSubmodule_2 a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos hXPos.le hc
    linarith
  have realInProof_51 : 0 ≤ rowIdentity_2 a b δ := Real.sqrt_nonneg _
  have hlt : ratFuncSubmodule_2 a b x y ^ ((δ : ℝ) - rowIdentity_2 a b δ - 1 / ((n : ℝ) + 1)) < ratFuncSubmodule_2 a b x y ^ (δ : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
  by_cases hx0 : x = 0
  · subst hx0
    exact hlt.trans_le (powBoundInProof_777 ha hb hΦ.iso hm)
  by_cases hy0 : y = 0
  · subst hy0
    exact hlt.trans_le (powBoundInProof_822 ha hb hΦ.iso hm)
  by_contra hcon
  push_neg at hcon
  by_cases hxy : |(y : ℝ)| ^ ((1 : ℝ) / b) ≤ |(x : ℝ)| ^ ((1 : ℝ) / a)
  · have hXIdentity_6 : ratFuncSubmodule_2 a b x y = |(x : ℝ)| ^ ((1 : ℝ) / a) := max_eq_left hxy
    refine ltOfLtOfLePowBound ha hab hbig hcomapInProof_2 hKBound_3 hμ hβ realInProof_166 hMatrixBound hN hC hΦ hx0 hy0 hm hL1Impl hJ0Impl hQ
        logInProof_160 0
      le_rfl hab ?_ hcon
    show |(x : ℝ)| = ratFuncSubmodule_2 a b x y ^ a
    rw [hXIdentity_6, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
  · have isCoprimeInProof_29 : ratFuncSubmodule_2 a b x y = |(y : ℝ)| ^ ((1 : ℝ) / b) := max_eq_right (not_le.1 hxy).le
    refine ltOfLtOfLePowBound ha hab hbig hcomapInProof_2 hKBound_3 hμ hβ realInProof_166 hMatrixBound hN hC hΦ hx0 hy0 hm hL1Impl hJ0Impl hQ
        logInProof_160 1
      hab le_rfl ?_ hcon
    show |(y : ℝ)| = ratFuncSubmodule_2 a b x y ^ b
    rw [isCoprimeInProof_29, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']

end ExplicitBounds.OneLeAbsCastAbsTheory

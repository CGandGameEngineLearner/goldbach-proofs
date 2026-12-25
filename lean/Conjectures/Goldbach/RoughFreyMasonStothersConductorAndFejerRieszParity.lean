import Mathlib


namespace RFMSHelp

open Polynomial UniqueFactorizationMonoid

theorem part1 {K : Type} [Field K] [CharZero K] (c4 c6 : Polynomial K)
    (hc : IsCoprime c4 c6) (hnc : ¬ (c4.natDegree = 0 ∧ c6.natDegree = 0)) :
    ¬ ∃ (u : K) (q : Polynomial K) (k : ℕ), q.natDegree ≤ 1 ∧
      c4 ^ 3 - c6 ^ 2 = Polynomial.C u * q ^ k := by
  classical
  rintro ⟨u, q, k, hq, heq⟩
  apply hnc
  have h4 : c4 ≠ 0 := by
    rintro rfl
    have hu : IsUnit c6 := isCoprime_zero_left.mp hc
    exact hnc ⟨by simp, natDegree_eq_zero_of_isUnit hu⟩
  have h6 : c6 ≠ 0 := by
    rintro rfl
    have hu : IsUnit c4 := isCoprime_zero_right.mp hc
    exact hnc ⟨natDegree_eq_zero_of_isUnit hu, by simp⟩
  by_cases hcz : Polynomial.C u * q ^ k = 0
  · rw [hcz, sub_eq_zero] at heq
    have hcc : IsCoprime (c4 ^ 3) (c6 ^ 2) := hc.pow
    rw [heq] at hcc
    have hu6 : IsUnit (c6 ^ 2) := isCoprime_self.mp hcc
    have hu6' : IsUnit c6 := (isUnit_pow_iff (by norm_num)).mp hu6
    have hu4 : IsUnit (c4 ^ 3) := by rw [heq]; exact hu6
    have hu4' : IsUnit c4 := (isUnit_pow_iff (by norm_num)).mp hu4
    exact ⟨natDegree_eq_zero_of_isUnit hu4', natDegree_eq_zero_of_isUnit hu6'⟩
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hcz
  have hqk : q ^ k ≠ 0 := by
    intro h
    apply hcz
    simp [h]
  have ha : c4 ^ 3 ≠ 0 := pow_ne_zero _ h4
  have hb : -c6 ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ h6)
  have hcc : -(Polynomial.C u * q ^ k) ≠ 0 := neg_ne_zero.mpr hcz
  have hab : IsCoprime (c4 ^ 3) (-c6 ^ 2) := (hc.pow).neg_right
  have hsum : c4 ^ 3 + -c6 ^ 2 + -(Polynomial.C u * q ^ k) = 0 := by
    rw [← heq]; ring
  rcases Polynomial.abc ha hb hcc hab hsum with ⟨hA, hB, _⟩ | ⟨dA, dB, _⟩
  · -- radical bound
    have hr1 : (radical (c4 ^ 3)).natDegree ≤ c4.natDegree := by
      rw [radical_pow _ (by norm_num)]; exact natDegree_radical_le
    have hr2 : (radical (-c6 ^ 2)).natDegree ≤ c6.natDegree := by
      rw [radical_eq_of_associated (Associated.neg_left (Associated.refl (c6 ^ 2))),
        radical_pow _ (by norm_num)]
      exact natDegree_radical_le
    have hr3 : (radical (-(Polynomial.C u * q ^ k))).natDegree ≤ 1 := by
      have hassoc : Associated (-(Polynomial.C u * q ^ k)) (q ^ k) := by
        refine Associated.neg_left ?_
        exact (associated_unit_mul_left _ _ (isUnit_C.mpr (IsUnit.mk0 u hu)))
      rw [radical_eq_of_associated hassoc]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [radical_of_isUnit]
      · rw [radical_pow _ hk.ne']
        exact natDegree_radical_le.trans hq
    have hdvd : radical (c4 ^ 3 * -c6 ^ 2 * -(Polynomial.C u * q ^ k)) ∣
        radical (c4 ^ 3) * radical (-c6 ^ 2) * radical (-(Polynomial.C u * q ^ k)) :=
      radical_mul_dvd.trans (mul_dvd_mul_right radical_mul_dvd _)
    have hne : radical (c4 ^ 3) * radical (-c6 ^ 2) *
        radical (-(Polynomial.C u * q ^ k)) ≠ 0 := by
      simp [radical_ne_zero]
    have hle := natDegree_le_of_dvd hdvd hne
    rw [natDegree_mul (mul_ne_zero radical_ne_zero radical_ne_zero) radical_ne_zero,
      natDegree_mul radical_ne_zero radical_ne_zero] at hle
    rw [natDegree_pow] at hA
    rw [natDegree_neg, natDegree_pow] at hB
    constructor <;> omega
  · have e1 := natDegree_eq_zero_of_derivative_eq_zero dA
    have e2 := natDegree_eq_zero_of_derivative_eq_zero dB
    rw [natDegree_pow] at e1
    rw [natDegree_neg, natDegree_pow] at e2
    constructor <;> omega

theorem cs (σ : ℝ) (g : ℝ → ℂ) (hσ : 0 < σ) (hg : Continuous g)
    (hint : (∫ u in (-σ / 2)..(σ / 2), g u) = 1) :
    1 / σ ≤ ∫ u in (-σ / 2)..(σ / 2), ‖g u‖ ^ 2 := by
  set c : ℝ := 1 / σ with hcdef
  have hab : -σ / 2 ≤ σ / 2 := by linarith
  have h0 : 0 ≤ ∫ u in (-σ / 2)..(σ / 2), ‖g u - (c : ℂ)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun u _ => sq_nonneg _)
  have hpt : ∀ u, ‖g u - (c : ℂ)‖ ^ 2 =
      (‖g u‖ ^ 2 - 2 * c * Complex.reCLM (g u)) + c ^ 2 := by
    intro u
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.reCLM_apply]
    ring
  simp_rw [hpt] at h0
  have i1 : IntervalIntegrable (fun u => ‖g u‖ ^ 2) MeasureTheory.volume (-σ / 2) (σ / 2) :=
    (hg.norm.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u => 2 * c * Complex.reCLM (g u)) MeasureTheory.volume
      (-σ / 2) (σ / 2) :=
    (continuous_const.mul (Complex.reCLM.continuous.comp hg)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
    intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    Complex.reCLM.intervalIntegral_comp_comm (hg.intervalIntegrable _ _), hint,
    intervalIntegral.integral_const] at h0
  simp only [Complex.reCLM_apply, Complex.one_re, smul_eq_mul] at h0
  have : c ^ 2 * σ = c := by rw [hcdef]; field_simp
  nlinarith

theorem fej (σ : ℝ) (hσ : 1 < σ) :
    (∫ u in (-1 : ℝ)..1, (1 / σ) * (1 - |u| / σ)) = (2 / σ) * (1 - 1 / (2 * σ)) := by
  have hc : Continuous (fun u : ℝ => (1 / σ) * (1 - |u| / σ)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : (∫ u in (-1 : ℝ)..0, (1 / σ) * (1 - |u| / σ)) =
      ∫ u in (-1 : ℝ)..0, (1 / σ + (1 / σ ^ 2) * u) := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at hu
    rw [abs_of_nonpos hu.2]
    ring
  have e2 : (∫ u in (0 : ℝ)..1, (1 / σ) * (1 - |u| / σ)) =
      ∫ u in (0 : ℝ)..1, (1 / σ - (1 / σ ^ 2) * u) := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at hu
    rw [abs_of_nonneg hu.1]
    ring
  rw [e1, e2, intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun u : ℝ => 1 / σ ^ 2 * u).intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun u : ℝ => 1 / σ ^ 2 * u).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const]
  have : σ ≠ 0 := by linarith
  simp only [smul_eq_mul]
  field_simp
  ring

theorem part4 :
    ((∀ (σ : ℝ) (g : ℝ → ℂ), 0 < σ → Continuous g →
      (∫ u in (-σ / 2)..(σ / 2), g u) = 1 →
      1 / σ ≤ ∫ u in (-σ / 2)..(σ / 2), ‖g u‖ ^ 2) ∧
      (∀ σ : ℝ, 0 < σ →
        (∫ u in (-σ / 2)..(σ / 2), ((1 / σ : ℝ) : ℂ)) = 1 ∧
        (∫ u in (-σ / 2)..(σ / 2), ‖((1 / σ : ℝ) : ℂ)‖ ^ 2) = 1 / σ ∧
        (1 / σ + 1 / 2 < 1 ↔ 2 < σ)) ∧
      (∀ σ : ℝ, 1 < σ →
        (∫ u in (-1 : ℝ)..1, (1 / σ) * (1 - |u| / σ)) = (2 / σ) * (1 - 1 / (2 * σ)) ∧
        1 / σ + (1 / 2) * ((2 / σ) * (1 - 1 / (2 * σ))) = (4 * σ - 1) / (2 * σ ^ 2) ∧
        ((4 * σ - 1) / (2 * σ ^ 2) < 1 ↔ 1 + Real.sqrt 2 / 2 < σ) ∧
        1 / σ + 1 - (1 / 2) * ((2 / σ) * (1 - 1 / (2 * σ))) = 1 + 1 / (2 * σ ^ 2) ∧
        1 < 1 + 1 / (2 * σ ^ 2))) := by
  refine ⟨cs, fun σ hσ => ⟨?_, ?_, ?_⟩, fun σ hσ => ⟨fej σ hσ, ?_, ?_, ?_, ?_⟩⟩
  · rw [intervalIntegral.integral_const]
    have : σ ≠ 0 := hσ.ne'
    have : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    simp only [Complex.real_smul]
    push_cast
    field_simp
    ring
  · rw [intervalIntegral.integral_const]
    have : σ ≠ 0 := hσ.ne'
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), smul_eq_mul]
    field_simp
    ring
  · constructor
    · intro h
      by_contra hc
      push_neg at hc
      have : 1 / 2 ≤ 1 / σ := one_div_le_one_div_of_le hσ hc
      linarith
    · intro h
      have : 1 / σ < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) h
      linarith
  · have : σ ≠ 0 := by linarith
    field_simp
    ring
  · have hpos : 0 < 2 * σ ^ 2 := by positivity
    rw [div_lt_one hpos]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hs1 : Real.sqrt 2 < 2 := by nlinarith
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      nlinarith
    · intro h
      nlinarith
  · have : σ ≠ 0 := by linarith
    field_simp
    ring
  · have : 0 < 1 / (2 * σ ^ 2) := by positivity
    linarith

end RFMSHelp

theorem Conjectures.Goldbach.RoughFreyMasonStothersConductorAndFejerRieszParity : (by
  classical
  let w2 (a : ℕ) : ℤ := if a % 8 = 5 then 1 else -1
  let wOdd (a b : ℕ) : ℤ :=
    (if a % 4 = 1 then -1 else 1) * (ArithmeticFunction.moebius a : ℤ) *
      (ArithmeticFunction.moebius b : ℤ)
  let wGlob (a b : ℕ) : ℤ := -(w2 a * wOdd a b)
  exact
    (∀ {K : Type} [Field K] [CharZero K] (c4 c6 : Polynomial K),
      IsCoprime c4 c6 → ¬ (c4.natDegree = 0 ∧ c6.natDegree = 0) →
      ¬ ∃ (u : K) (q : Polynomial K) (k : ℕ), q.natDegree ≤ 1 ∧ c4 ^ 3 - c6 ^ 2 = Polynomial.C u * q ^ k) ∧
    ((∀ {R : Type} [CommRing R] (a1 M4 X Y : R),
      let a : R := 4 * a1 + 1
      let M : R := 16 * M4
      (8 * Y + 4 * X) ^ 2 - (4 * X + a) * (4 * X) * (4 * X + M) =
        64 * (Y ^ 2 + X * Y - (X ^ 3 + (a1 + 4 * M4) * X ^ 2 + M4 * a * X))) ∧
      (∀ a b : ℕ, Odd a → Odd b → Odd (a ^ 2 + a * b + b ^ 2))) ∧
    (∀ m p : ℕ, 5 ≤ m → Nat.Prime p → Odd p → p < 2 ^ m →
      ((p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) →
        wGlob p (2 ^ m - p) = -(ArithmeticFunction.moebius (2 ^ m - p) : ℤ) ∧
        (∀ q1 q2 : ℕ, Nat.Prime q1 → Nat.Prime q2 → q1 ≠ q2 → 2 ^ m - p = q1 * q2 →
          wGlob p (2 ^ m - p) = -1)) ∧
      (p % 8 = 1 → wGlob p (2 ^ m - p) = (ArithmeticFunction.moebius (2 ^ m - p) : ℤ))) ∧
    ((∀ (σ : ℝ) (g : ℝ → ℂ), 0 < σ → Continuous g →
      (∫ u in (-σ / 2)..(σ / 2), g u) = 1 →
      1 / σ ≤ ∫ u in (-σ / 2)..(σ / 2), ‖g u‖ ^ 2) ∧
      (∀ σ : ℝ, 0 < σ →
        (∫ u in (-σ / 2)..(σ / 2), ((1 / σ : ℝ) : ℂ)) = 1 ∧
        (∫ u in (-σ / 2)..(σ / 2), ‖((1 / σ : ℝ) : ℂ)‖ ^ 2) = 1 / σ ∧
        (1 / σ + 1 / 2 < 1 ↔ 2 < σ)) ∧
      (∀ σ : ℝ, 1 < σ →
        (∫ u in (-1 : ℝ)..1, (1 / σ) * (1 - |u| / σ)) = (2 / σ) * (1 - 1 / (2 * σ)) ∧
        1 / σ + (1 / 2) * ((2 / σ) * (1 - 1 / (2 * σ))) = (4 * σ - 1) / (2 * σ ^ 2) ∧
        ((4 * σ - 1) / (2 * σ ^ 2) < 1 ↔ 1 + Real.sqrt 2 / 2 < σ) ∧
        1 / σ + 1 - (1 / 2) * ((2 / σ) * (1 - 1 / (2 * σ))) = 1 + 1 / (2 * σ ^ 2) ∧
        1 < 1 + 1 / (2 * σ ^ 2)))) := by
  intro w2 wOdd wGlob
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro K _ _ c4 c6 hc hnc
    exact RFMSHelp.part1 c4 c6 hc hnc
  · intro R _ a1 M4 X Y
    dsimp only
    ring
  · intro a b ha hb
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨2 * x ^ 2 + 2 * x * y + 2 * y ^ 2 + 3 * x + 3 * y + 1, by ring⟩
  · intro m p _ hp _ _
    have hμp : (ArithmeticFunction.moebius p : ℤ) = -1 :=
      ArithmeticFunction.moebius_apply_prime hp
    have key : (p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) →
        wGlob p (2 ^ m - p) = -(ArithmeticFunction.moebius (2 ^ m - p) : ℤ) := by
      intro h
      simp only [wGlob, wOdd, w2, hμp]
      rcases h with h | h | h
      · have h4 : p % 4 = 3 := by omega
        simp [h, h4]
      · have h4 : p % 4 = 1 := by omega
        simp [h, h4]
      · have h4 : p % 4 = 3 := by omega
        simp [h, h4]
    refine ⟨fun h => ⟨key h, ?_⟩, ?_⟩
    · intro q1 q2 h1 h2 hne hb
      rw [key h, hb, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        ((Nat.coprime_primes h1 h2).mpr hne), ArithmeticFunction.moebius_apply_prime h1,
        ArithmeticFunction.moebius_apply_prime h2]
      norm_num
    · intro h
      have h4 : p % 4 = 1 := by omega
      simp only [wGlob, wOdd, w2, hμp]
      simp [h, h4]
  · exact RFMSHelp.part4

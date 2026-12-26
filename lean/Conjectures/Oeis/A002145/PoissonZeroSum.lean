import Mathlib
import Conjectures.Oeis.A002145.PoissonZeroSumCore

/- Adapted for mod-4 ternary Goldbach using the Hadamard fraction-sum theorems from
   LixiangBombieriVinogradovZeroDensity (Apache-2.0) and contour lemmas from
   Helfgott2013CompleteTernaryGoldbachAndFourPrimes (Apache-2.0). -/

noncomputable section
open Real Complex MeasureTheory Filter Topology Set Finset
open scoped ArithmeticFunction.vonMangoldt
open LixiangAnalyticNumberTheory.AnalyticTools.Gamma
open LixiangAnalyticNumberTheory.DirichletLFunctions
open LixiangAnalyticNumberTheory.RiemannZeta

namespace A002145Poisson

/-- Middle-range zero sum bound at `σ = 1/2 + b` (`b ≥ 2`): `∑ 4b/(b²+γ²) ≤ 2 log(q(b+3)/(2π)) + 2.64`. -/
theorem middle_zero_sum_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q)
    (grh : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {b : ℝ} (hb : 2 ≤ b) :
    (∃ a : ℕ → ℂ,
      (∀ n, a n ∈ CriticalStripZerosL χ) ∧
      (∀ n, (a n).re = 1 / 2) ∧
      (∀ z, z ≠ 0 → {n | a n = z}.ncard =
        analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z) ∧
      Summable (fun n : ℕ => 4 * b / (b ^ 2 + (a n).im ^ 2)) ∧
      ∑' n : ℕ, 4 * b / (b ^ 2 + (a n).im ^ 2) ≤
        2 * Real.log ((q : ℝ) * (b + 3) / (2 * π)) + 2.64) ∨
    (∃ zs : List ℂ,
      (∀ z ∈ zs, z ∈ CriticalStripZerosL χ) ∧
      (∀ z ∈ zs, z.re = 1 / 2) ∧
      (∀ z, z ≠ 0 → List.count z zs =
        analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z) ∧
      (zs.map fun z => 4 * b / (b ^ 2 + z.im ^ 2)).sum ≤
        2 * Real.log ((q : ℝ) * (b + 3) / (2 * π)) + 2.64) := by
  have hσ : 1 < 1 / 2 + b := by linarith
  have hld_re : (logDeriv χ.LFunction ((1 / 2 + b : ℝ) + (0 : ℝ) * I)).re ≤ 0.66 := by
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ (s := ((1 / 2 + b : ℝ) : ℂ) + (0 : ℝ) * I) (by simpa [Complex.add_re] using hσ)
    rw [← DirichletCharacter.LFunction_eq_LSeries χ (by simpa [Complex.add_re] using hσ),
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ (by simpa [Complex.add_re] using hσ)] at hL
    have e : logDeriv χ.LFunction ((1 / 2 + b : ℝ) + (0 : ℝ) * I) =
        -LSeries ((fun n : ℕ => χ n) * fun n : ℕ => (Λ n : ℂ)) ((1 / 2 + b : ℝ) + (0 : ℝ) * I) := by
      rw [hL, logDeriv_apply]; ring
    refine (Complex.re_le_norm _).trans ?_
    rw [e, norm_neg]
    have hsum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := ((1 / 2 + b : ℝ) : ℂ) + (0 : ℝ) * I) (by simpa [Complex.add_re] using hσ)
    have hs2 : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-(2 : ℝ))) := by
      refine Summable.of_nonneg_of_le
        (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        (fun n => ?_) TernaryGoldbach.Explicit.summable_C3
      by_cases hn : n = 0
      · simp [hn]
      · apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) (by norm_num)
    refine (norm_tsum_le_tsum_norm hsum.norm).trans ((hsum.norm.tsum_le_tsum (fun n => ?_) hs2).trans
      tsum_vonMangoldt_inv_sq_le)
    rw [LSeries.norm_term_eq]
    split_ifs with h0
    · simp [h0]
    · have hsre : ((1 / 2 + b : ℝ) + (0 : ℝ) * I).re = 1 / 2 + b := by simp
      rw [hsre, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.rpow_neg (Nat.cast_nonneg n),
        div_eq_mul_inv]
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hpow : ((n : ℝ) ^ (1 / 2 + b))⁻¹ ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_neg (Nat.cast_nonneg n)]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      calc ‖χ n‖ * Λ n * ((n : ℝ) ^ (1 / 2 + b))⁻¹
          ≤ 1 * Λ n * (n : ℝ) ^ (-(2 : ℝ)) := by
            have := DirichletCharacter.norm_le_one χ n
            have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
            exact mul_le_mul (mul_le_mul_of_nonneg_right this hΛ) hpow (by positivity) (by linarith)
        _ = Λ n * (n : ℝ) ^ (-(2 : ℝ)) := by rw [one_mul]
        _ = Λ n * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hdig : (LixiangAnalyticNumberTheory.AnalyticTools.Gamma.digamma ((((1 / 2 + b : ℝ) : ℂ) + (0 : ℝ) * I + (parityExp χ : ℂ)) / 2)).re ≤
      Real.log ((b + 3) / 2) := by
    have hre_ge : 3 / 4 ≤ ((((1 / 2 + b : ℝ) : ℂ) + (0 : ℝ) * I + (parityExp χ : ℂ)) / 2).re := by
      simp; have : (0 : ℝ) ≤ parityExp χ := Nat.cast_nonneg _; linarith
    refine (re_digamma_le_log_norm hre_ge).trans (Real.log_le_log (by
      exact norm_pos_iff.mpr (by intro h; have := congrArg Complex.re h; simp at this; linarith)) ?_)
    have hpe : parityExp χ ≤ 1 := by unfold parityExp; split_ifs <;> decide
    have hpeR : (parityExp χ : ℝ) ≤ 1 := by exact_mod_cast hpe
    have hpe0 : (0 : ℝ) ≤ (parityExp χ : ℝ) := Nat.cast_nonneg _
    rw [norm_div, Complex.norm_ofNat]
    have hnum : ‖((1 / 2 + b : ℝ) : ℂ) + (0 : ℝ) * I + (parityExp χ : ℂ)‖ = 1 / 2 + b + parityExp χ := by
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      rw [show ((1 / 2 + b : ℝ) : ℂ) + (parityExp χ : ℂ) = ((1 / 2 + b + parityExp χ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hnum]; linarith
  have hlog_comb : (1 / 2) * Real.log ((q : ℝ) / π) + (1 / 2) * Real.log ((b + 3) / 2) =
      (1 / 2) * Real.log ((q : ℝ) * (b + 3) / (2 * π)) := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
    congr 2; ring
  rcases hadamard_poisson_primitive hχ hq grh with ⟨a, hmem, hre, hnc, _, hform⟩ | ⟨zs, hmem, hre, hcnt, hform⟩
  · obtain ⟨hs, heq⟩ := hform (1 / 2 + b) 0 hσ
    simp only [show 1 / 2 + b - 1 / 2 = b by ring, zero_sub, neg_sq] at hs heq
    have hs4 : Summable (fun n : ℕ => 4 * b / (b ^ 2 + (a n).im ^ 2)) := by
      convert hs.mul_left 4 using 1; ext n; ring
    have heq4 : ∑' n : ℕ, 4 * b / (b ^ 2 + (a n).im ^ 2) = 4 * ∑' n : ℕ, b / (b ^ 2 + (a n).im ^ 2) := by
      rw [← tsum_mul_left]; congr 1; ext n; ring
    exact Or.inl ⟨a, hmem, hre, hnc, hs4, by rw [heq4, heq]; linarith⟩
  · have heq := hform (1 / 2 + b) 0 hσ
    simp only [show 1 / 2 + b - 1 / 2 = b by ring, zero_sub, neg_sq] at heq
    have heq4 : (zs.map fun z => 4 * b / (b ^ 2 + z.im ^ 2)).sum =
        4 * (zs.map fun z => b / (b ^ 2 + z.im ^ 2)).sum := by
      have hmap : ∀ l : List ℂ, (l.map fun z => 4 * b / (b ^ 2 + z.im ^ 2)).sum =
          4 * (l.map fun z => b / (b ^ 2 + z.im ^ 2)).sum := fun l => by
        induction l with
        | nil => simp
        | cons z l ih => simp [ih]; ring
      exact hmap zs
    exact Or.inr ⟨zs, hmem, hre, hcnt, by rw [heq4, heq]; linarith⟩

/-- Middle-range zero sum bound for `riemannZeta` at `σ = 1/2 + b` (`b ≥ 10`). -/
theorem middle_zero_sum_zeta (rh : RiemannHypothesis) {b : ℝ} (hb : 10 ≤ b) :
    ∃ a : ℕ → ℂ,
      (∀ n, a n ∈ CriticalStripZeros) ∧
      (∀ n, (a n).re = 1 / 2) ∧
      (∀ ρ ∈ CriticalStripZeros, {n | a n = ρ}.ncard = analyticOrderNatAt riemannZeta ρ) ∧
      Summable (fun n : ℕ => 4 * b / (b ^ 2 + (a n).im ^ 2)) ∧
      ∑' n : ℕ, 4 * b / (b ^ 2 + (a n).im ^ 2) ≤
        2 * Real.log ((b + 4) / (2 * π)) + 3.2 := by
  obtain ⟨a, hmem, hre, hnc, _, hform⟩ := hadamard_poisson_zeta rh
  obtain ⟨hs, heq⟩ := hform (1 / 2 + b) 0 (by linarith)
  simp only [show 1 / 2 + b - 1 / 2 = b by ring, zero_sub, neg_sq] at hs heq
  have hld : (logDeriv riemannZeta ((1 / 2 + b : ℝ) + (0 : ℝ) * I)).re ≤ 0.66 := by
    have h1 := norm_logDeriv_L_two (1 : DirichletCharacter ℂ 1) 0
    have hσb : 1 < 1 / 2 + b := by linarith
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq (1 : DirichletCharacter ℂ 1)
      (s := ((1 / 2 + b : ℝ) : ℂ) + (0 : ℝ) * I) (by simpa [Complex.add_re] using hσb)
    rw [← DirichletCharacter.LFunction_eq_LSeries _ (by simpa [Complex.add_re] using hσb),
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ (by simpa [Complex.add_re] using hσb),
      TernaryGoldbach.Explicit.LFunction_one_mod_one] at hL
    have e : logDeriv riemannZeta ((1 / 2 + b : ℝ) + (0 : ℝ) * I) =
        -LSeries ((fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) * fun n : ℕ => (Λ n : ℂ))
          ((1 / 2 + b : ℝ) + (0 : ℝ) * I) := by
      rw [logDeriv_apply, hL]; ring
    refine (Complex.re_le_norm _).trans ?_
    rw [e, norm_neg]
    have hsum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 1)
      (s := ((1 / 2 + b : ℝ) : ℂ) + (0 : ℝ) * I) (by simpa [Complex.add_re] using hσb)
    have hs2 : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-(2 : ℝ))) := by
      refine Summable.of_nonneg_of_le
        (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        (fun n => ?_) TernaryGoldbach.Explicit.summable_C3
      by_cases hn : n = 0
      · simp [hn]
      · apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) (by norm_num)
    refine (norm_tsum_le_tsum_norm hsum.norm).trans ((hsum.norm.tsum_le_tsum (fun n => ?_) hs2).trans
      tsum_vonMangoldt_inv_sq_le)
    rw [LSeries.norm_term_eq]
    split_ifs with h0
    · simp [h0]
    · rw [show ((1 / 2 + b : ℝ) + (0 : ℝ) * I).re = 1 / 2 + b by simp, Pi.mul_apply, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      have hpow : ((n : ℝ) ^ (1 / 2 + b))⁻¹ ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_neg (Nat.cast_nonneg n)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero h0) (by linarith)
      calc ‖(1 : DirichletCharacter ℂ 1) n‖ * Λ n * ((n : ℝ) ^ (1 / 2 + b))⁻¹
          ≤ 1 * Λ n * (n : ℝ) ^ (-(2 : ℝ)) := by
            have := DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ 1) n
            have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
            exact mul_le_mul (mul_le_mul_of_nonneg_right this hΛ) hpow (by positivity) (by linarith)
        _ = Λ n * (n : ℝ) ^ (-(2 : ℝ)) := by rw [one_mul]
        _ = Λ n * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hpole : ((1 : ℂ) / (((1 / 2 + b : ℝ) : ℂ) + (0 : ℝ) * I - 1)).re ≤ 0.14 := by
    have : (((1 / 2 + b : ℝ) : ℂ) + (0 : ℝ) * I - 1) = ((b - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, one_div, ← Complex.ofReal_inv, Complex.ofReal_re]
    have : (b - 1 / 2 : ℝ)⁻¹ ≤ (9.5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    linarith
  have hdig : (LixiangAnalyticNumberTheory.AnalyticTools.Gamma.digamma ((((1 / 2 + b : ℝ) : ℂ) + (0 : ℝ) * I) / 2 + 1)).re ≤ Real.log ((b + 4) / 2) := by
    have hre_ge : 3 / 4 ≤ ((((1 / 2 + b : ℝ) : ℂ) + (0 : ℝ) * I) / 2 + 1).re := by simp; linarith
    refine (re_digamma_le_log_norm hre_ge).trans (Real.log_le_log (norm_pos_iff.mpr (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)) ?_)
    have : (((1 / 2 + b : ℝ) : ℂ) + (0 : ℝ) * I) / 2 + 1 = ((b / 2 + 5 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hlog : -(1 / 2) * Real.log π + (1 / 2) * Real.log ((b + 4) / 2) =
      (1 / 2) * Real.log ((b + 4) / (2 * π)) := by
    rw [show -(1 / 2) * Real.log π + (1 / 2) * Real.log ((b + 4) / 2) =
      (1 / 2) * (Real.log ((b + 4) / 2) - Real.log π) by ring,
      ← Real.log_div (by positivity) Real.pi_pos.ne']
    congr 2; ring
  have hs4 : Summable (fun n : ℕ => 4 * b / (b ^ 2 + (a n).im ^ 2)) := by
    convert hs.mul_left 4 using 1; ext n; ring
  have heq4 : ∑' n : ℕ, 4 * b / (b ^ 2 + (a n).im ^ 2) = 4 * ∑' n : ℕ, b / (b ^ 2 + (a n).im ^ 2) := by
    rw [← tsum_mul_left]; congr 1; ext n; ring
  exact ⟨a, hmem, hre, hnc, hs4, by rw [heq4, heq]; linarith⟩

/-- 22-step Riemann lower bound for `2 * ∫_0^∞ e^{-ang * u} * (3/2) / (9/4 + u²) du`. -/
def poisPts : List ℝ :=
  [0.05, 0.1, 0.16, 0.23, 0.31, 0.4, 0.5, 0.62, 0.76, 0.92, 1.1,
   1.3, 1.55, 1.85, 2.2, 2.6, 3.1, 3.7, 4.4, 5.2, 6.2, 7.5]

def poisCLo (ang : ℝ) : ℝ :=
  2 * ((poisPts.zip (0 :: poisPts)).map fun p =>
    Real.exp (-p.1) * (Real.arctan (p.1 / (1.5 * ang)) - Real.arctan (p.2 / (1.5 * ang)))).sum

private theorem pois_step_ftc (ang : ℝ) (hang : 0 < ang) (c₀ c₁ : ℝ) :
    ∫ u in (c₀ / ang)..(c₁ / ang), (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + u ^ 2) =
      Real.arctan (c₁ / (1.5 * ang)) - Real.arctan (c₀ / (1.5 * ang)) := by
  have hden : ∀ u : ℝ, (3 / 2 : ℝ) ^ 2 + u ^ 2 ≠ 0 := fun u =>
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)) (sq_nonneg u))
  have hd : ∀ u ∈ uIcc (c₀ / ang) (c₁ / ang),
      HasDerivAt (fun x : ℝ => Real.arctan (x / (3 / 2))) ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + u ^ 2)) u := by
    intro u _
    have h1 := Real.hasDerivAt_arctan (u / (3 / 2))
    have h2 : HasDerivAt (fun x : ℝ => x / (3 / 2)) (1 / (3 / 2)) u := (hasDerivAt_id u).div_const (3 / 2)
    have hc := HasDerivAt.comp u h1 h2
    refine hc.congr_deriv ?_
    have hd0 : (3 / 2 : ℝ) ^ 2 + u ^ 2 ≠ 0 := hden u
    have hd1 : 1 + (u / (3 / 2)) ^ 2 ≠ 0 := by positivity
    field_simp [hd0, hd1]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.div (continuous_const.add (continuous_pow 2)) hden).intervalIntegrable _ _)
  rw [h]; norm_num; congr 2 <;> ring

-- Wait: note above `u = c / ang` has `u / 1.5 = c / (1.5 * ang)`! EXACT!
private theorem pois_step_aux (ang : ℝ) (hang : 0 < ang) (c₀ c₁ : ℝ) (h0 : 0 ≤ c₀) (hle : c₀ ≤ c₁) :
    Real.exp (-c₁) * (Real.arctan (c₁ / (1.5 * ang)) - Real.arctan (c₀ / (1.5 * ang))) ≤
      ∫ u in (c₀ / ang)..(c₁ / ang), Real.exp (-ang * u) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + u ^ 2)) := by
  have hab : c₀ / ang ≤ c₁ / ang := div_le_div_of_nonneg_right hle hang.le
  have hden : ∀ u : ℝ, (3 / 2 : ℝ) ^ 2 + u ^ 2 ≠ 0 := fun u =>
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)) (sq_nonneg u))
  have hcont : Continuous (fun u : ℝ => Real.exp (-ang * u) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + u ^ 2))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.div (continuous_const.add (continuous_pow 2)) hden)
  have hftc := pois_step_ftc ang hang c₀ c₁
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    ((continuous_const.mul (continuous_const.div (continuous_const.add (continuous_pow 2)) hden)).intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _) fun u hu => ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have : ang * u ≤ c₁ := by
    calc ang * u ≤ ang * (c₁ / ang) := mul_le_mul_of_nonneg_left hu.2 hang.le
      _ = c₁ := mul_div_cancel₀ c₁ hang.ne'
  linarith

private theorem lintegral_shift_add (g : ℝ → ENNReal) (γ : ℝ) :
    ∫⁻ T : ℝ, g T = ∫⁻ u : ℝ, g (u + γ) :=
  (MeasureTheory.lintegral_add_right_eq_self g γ).symm

private theorem lintegral_even_eq_two_mul_Ioi {g : ℝ → ENNReal} (hg : ∀ u, g (-u) = g u) :
    ∫⁻ u : ℝ, g u = 2 * ∫⁻ u in Ioi (0 : ℝ), g u := by
  have h1 : ∫⁻ u : ℝ, g u = (∫⁻ u in Iic (0 : ℝ), g u) + ∫⁻ u in Ioi (0 : ℝ), g u := by
    rw [← MeasureTheory.lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl),
      Set.Iic_union_Ioi, MeasureTheory.setLIntegral_univ]
  have h2 : ∫⁻ u in Iic (0 : ℝ), g u = ∫⁻ u in Ioi (0 : ℝ), g u := by
    rw [MeasureTheory.setLIntegral_congr Iio_ae_eq_Iic.symm]
    have hmp := (MeasureTheory.Measure.measurePreserving_neg (MeasureTheory.volume : MeasureTheory.Measure ℝ)).setLIntegral_comp_preimage_emb
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding g (Ioi (0 : ℝ))
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    rw [hpre] at hmp
    simpa only [hg] using hmp
  rw [h1, h2, two_mul]

private theorem lintegral_exp_pois_ge {ang : ℝ} (hang : 0 < ang) (γ : ℝ) :
    ENNReal.ofReal (Real.exp (-ang * |γ|) * poisCLo ang) ≤
      ∫⁻ T : ℝ, ENNReal.ofReal (Real.exp (-ang * |T|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - γ) ^ 2))) := by
  have hshift := lintegral_shift_add
    (fun T : ℝ => ENNReal.ofReal (Real.exp (-ang * |T|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - γ) ^ 2)))) γ
  simp only [add_sub_cancel_right] at hshift
  rw [hshift]
  have htri : ∀ u : ℝ, Real.exp (-ang * |γ|) * Real.exp (-ang * |u|) ≤ Real.exp (-ang * |u + γ|) := by
    intro u; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := abs_add_le u γ; nlinarith
  have h1 : ENNReal.ofReal (Real.exp (-ang * |γ|)) *
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-ang * |u|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + u ^ 2))) ≤
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-ang * |u + γ|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + u ^ 2))) := by
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.lintegral_mono fun u => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (htri u) (by positivity))
  refine le_trans ?_ h1
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  let f : ℝ → ℝ := fun u => Real.exp (-ang * |u|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + u ^ 2))
  have hpos_int : ∫⁻ u : ℝ, ENNReal.ofReal (f u) =
      2 * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (f u) :=
    lintegral_even_eq_two_mul_Ioi fun u => by simp [f]
  rw [show poisCLo ang = 2 * ((poisPts.zip (0 :: poisPts)).map fun p =>
    Real.exp (-p.1) * (Real.arctan (p.1 / (1.5 * ang)) - Real.arctan (p.2 / (1.5 * ang)))).sum from rfl,
    hpos_int, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hchain : ∀ (prev : ℝ) (cs : List ℝ), 0 ≤ prev → cs.Pairwise (· ≤ ·) → (∀ c ∈ cs, prev ≤ c) →
      ENNReal.ofReal ((cs.zip (prev :: cs)).map fun p =>
        Real.exp (-p.1) * (Real.arctan (p.1 / (1.5 * ang)) - Real.arctan (p.2 / (1.5 * ang)))).sum ≤
        ∫⁻ u in Ioc (prev / ang) ((cs.getLastD prev) / ang), ENNReal.ofReal (f u) := by
    intro prev cs hp hpw hge
    induction cs generalizing prev with
    | nil => simp
    | cons c rest ih =>
      have hpc : prev ≤ c := hge c List.mem_cons_self
      have hpw' := List.pairwise_cons.mp hpw
      have hc0 : 0 ≤ c := hp.trans hpc
      have hrest_ge : ∀ x ∈ rest, c ≤ x := fun x hx => hpw'.1 x hx
      have hsub : ∫⁻ u in Ioc (prev / ang) (c / ang), ENNReal.ofReal (f u) =
          ENNReal.ofReal (∫ u in (prev / ang)..(c / ang),
            Real.exp (-ang * u) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + u ^ 2))) := by
        have hab : prev / ang ≤ c / ang := div_le_div_of_nonneg_right hpc hang.le
        have hcont : Continuous (fun u : ℝ => Real.exp (-ang * u) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + u ^ 2))) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_const.div (continuous_const.add (continuous_pow 2))
              (fun u => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)) (sq_nonneg u))))
        rw [intervalIntegral.integral_of_le hab,
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
            (ae_of_all _ fun u => by positivity)]
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        have hu0 : 0 ≤ u := (div_nonneg hp hang.le).trans hu.1.le
        simp [f, abs_of_nonneg hu0]
      have hstep := (ENNReal.ofReal_le_ofReal (pois_step_aux ang hang prev c hp hpc)).trans_eq hsub.symm
      have hrest := ih c hc0 hpw'.2 hrest_ge
      have hlast : (c :: rest).getLastD prev = rest.getLastD c := by cases rest <;> rfl
      rw [hlast]
      have hlast_ge : c ≤ rest.getLastD c := by
        cases rest with
        | nil => simp
        | cons d ds =>
          have hmem' : ∀ (l : List ℝ) (a : ℝ), a ∈ l → l.getLastD a ∈ l := fun l => by
            induction l with
            | nil => intro _ ha; cases ha
            | cons e es ihL =>
              intro _ _
              cases es with
              | nil => exact List.mem_cons_self
              | cons e2 es2 => exact List.mem_cons_of_mem _ (ihL e2 List.mem_cons_self)
          exact hrest_ge _ (hmem' (d :: ds) d List.mem_cons_self)
      have hunion : Ioc (prev / ang) (rest.getLastD c / ang) =
          Ioc (prev / ang) (c / ang) ∪ Ioc (c / ang) (rest.getLastD c / ang) :=
        (Set.Ioc_union_Ioc_eq_Ioc (div_le_div_of_nonneg_right hpc hang.le)
          (div_le_div_of_nonneg_right hlast_ge hang.le)).symm
      have hpair_le : ∀ (l : List ℝ) (p : ℝ), l.Pairwise (· ≤ ·) → (∀ x ∈ l, p ≤ x) →
          ∀ q ∈ l.zip (p :: l), q.2 ≤ q.1 := by
        intro l; induction l with
        | nil => intro _ _ _ q hq; cases hq
        | cons d ds ihP =>
          intro p hpl hgl q hq
          simp only [List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hm
          · exact hgl d List.mem_cons_self
          · exact ihP d (List.pairwise_cons.mp hpl).2 (List.pairwise_cons.mp hpl).1 q hm
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons,
        ENNReal.ofReal_add
          (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right hpc (by positivity)))))
          (List.sum_nonneg fun x hx => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
            have hba := hpair_le rest c hpw'.2 hrest_ge q hq
            exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right hba (by positivity))))),
        hunion, MeasureTheory.lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
      exact add_le_add hstep hrest
  have hres := hchain 0 poisPts le_rfl (by norm_num [poisPts]) (by norm_num [poisPts])
  simp only [zero_div] at hres
  exact hres.trans (MeasureTheory.lintegral_mono_set Set.Ioc_subset_Ioi_self)

theorem lintegral_exp_pois_ge_of_le {ang angHi C : ℝ} (hang : 0 < ang) (hle : ang ≤ angHi)
    (hC : C ≤ poisCLo angHi) (γ : ℝ) :
    ENNReal.ofReal (Real.exp (-ang * |γ|) * C) ≤
      ∫⁻ T : ℝ, ENNReal.ofReal (Real.exp (-ang * |T|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - γ) ^ 2))) := by
  have hshift := lintegral_shift_add
    (fun T : ℝ => ENNReal.ofReal (Real.exp (-ang * |T|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - γ) ^ 2)))) γ
  simp only [add_sub_cancel_right] at hshift
  rw [hshift]
  have htri : ∀ u : ℝ, Real.exp (-ang * |γ|) * Real.exp (-angHi * |u|) ≤ Real.exp (-ang * |u + γ|) := by
    intro u; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := abs_add_le u γ; nlinarith [abs_nonneg u]
  have hsub : ENNReal.ofReal (Real.exp (-ang * |γ|)) *
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-angHi * |u|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + u ^ 2))) ≤
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-ang * |u + γ|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + u ^ 2))) := by
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.lintegral_mono fun u => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (htri u) (by positivity))
  refine le_trans ?_ hsub
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have h0 := lintegral_exp_pois_ge (lt_of_lt_of_le hang hle) 0
  have h1 : ENNReal.ofReal C ≤ ENNReal.ofReal (poisCLo angHi) := ENNReal.ofReal_le_ofReal hC
  exact h1.trans (by simpa [sub_zero, abs_zero, mul_zero, Real.exp_zero, one_mul] using h0)

private theorem integrable_exp_neg_abs' {ang : ℝ} (hang : 0 < ang) :
    Integrable (fun T : ℝ => Real.exp (-ang * |T|)) := by
  have hpos : IntegrableOn (fun T : ℝ => Real.exp (-ang * |T|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hang) 0).congr_fun
      (fun T hT => by simp [abs_of_pos (mem_Ioi.mp hT)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun T : ℝ => Real.exp (-ang * |T|)) (Iic 0) := by
    have hio : IntegrableOn (fun T : ℝ => Real.exp (-ang * |T|)) (Iio 0) := by
      have hmp := (MeasureTheory.Measure.measurePreserving_neg (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding (f := fun T : ℝ => Real.exp (-ang * |T|)) (s := Ioi 0)
      have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      rw [hpre] at hmp
      simpa only [Function.comp_def, abs_neg] using hmp.mpr hpos
    exact hio.congr_set_ae Iio_ae_eq_Iic.symm
  have hun : IntegrableOn (fun T : ℝ => Real.exp (-ang * |T|)) (Iic 0 ∪ Ioi 0) := hneg.union hpos
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hun

private theorem integral_exp_neg_mul_abs' {ang : ℝ} (hang : 0 < ang) :
    ∫ T : ℝ, Real.exp (-ang * |T|) = 2 / ang := by
  have hi := integrable_exp_neg_abs' hang
  have hpos : ∫ T in Ioi (0 : ℝ), Real.exp (-ang * |T|) = 1 / ang := by
    have heq : ∫ T in Ioi (0 : ℝ), Real.exp (-ang * |T|) = ∫ T in Ioi (0 : ℝ), Real.exp (-ang * T) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun T hT => by simp [abs_of_pos (mem_Ioi.mp hT)]
    rw [heq, integral_exp_mul_Ioi (neg_lt_zero.mpr hang) 0]; simp [neg_div, neg_neg]
  have hsplit : ∫ T : ℝ, Real.exp (-ang * |T|) =
      (∫ T in Iic (0 : ℝ), Real.exp (-ang * |T|)) + ∫ T in Ioi (0 : ℝ), Real.exp (-ang * |T|) := by
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hi.integrableOn hi.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
  have hneg : ∫ T in Iic (0 : ℝ), Real.exp (-ang * |T|) = ∫ T in Ioi (0 : ℝ), Real.exp (-ang * |T|) := by
    simpa only [neg_zero, abs_neg] using
      integral_comp_neg_Iic (0 : ℝ) (fun T : ℝ => Real.exp (-ang * |T|))
  rw [hsplit, hneg, hpos]; ring

private theorem integral_exp_mul_log_le {ang c : ℝ} (hang : 0 < ang) (hc : 0 < c) :
    ∫ T : ℝ, Real.exp (-ang * |T|) * Real.log (|T| + c) ≤
      (2 / ang) * Real.log (1 / ang + c) := by
  have hmu : 0 < 1 / ang + c := by positivity
  have hle : ∀ T : ℝ, Real.log (|T| + c) ≤ Real.log (1 / ang + c) + (|T| + c) / (1 / ang + c) - 1 := by
    intro T
    have hpos : 0 < (|T| + c) / (1 / ang + c) := div_pos (by positivity) hmu
    have := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by positivity) hmu.ne'] at this
    linarith
  have hi_exp : Integrable (fun T : ℝ => Real.exp (-ang * |T|)) := integrable_exp_neg_abs' hang
  have hi_T : Integrable (fun T : ℝ => Real.exp (-ang * |T|) * |T|) := by
    have hhalf : Integrable (fun T : ℝ => Real.exp (-(ang / 2) * |T|)) :=
      integrable_exp_neg_abs' (by linarith)
    refine (hhalf.const_mul (2 / ang)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul continuous_abs).aestronglyMeasurable
      (ae_of_all _ fun T => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ang / 2 * |T| ≤ Real.exp (ang / 2 * |T|) := by linarith [Real.add_one_le_exp (ang / 2 * |T|)]
    have h2 : |T| ≤ (2 / ang) * Real.exp (ang / 2 * |T|) := by
      rw [show (2 / ang) * Real.exp (ang / 2 * |T|) = (ang / 2)⁻¹ * Real.exp (ang / 2 * |T|) by ring]
      exact (le_inv_mul_iff₀ (by linarith)).mpr h1
    calc Real.exp (-ang * |T|) * |T|
        ≤ Real.exp (-ang * |T|) * ((2 / ang) * Real.exp (ang / 2 * |T|)) := by gcongr
      _ = (2 / ang) * Real.exp (-(ang / 2) * |T|) := by rw [← mul_left_comm, ← Real.exp_add]; ring_nf
  have hi_lin : Integrable (fun T : ℝ => Real.exp (-ang * |T|) * (|T| + c)) := by
    have : (fun T : ℝ => Real.exp (-ang * |T|) * (|T| + c)) =
        fun T => Real.exp (-ang * |T|) * |T| + c * Real.exp (-ang * |T|) := by ext T; ring
    rw [this]; exact hi_T.add (hi_exp.const_mul c)
  have hval_T : ∫ T : ℝ, Real.exp (-ang * |T|) * |T| = 2 / ang ^ 2 := by
    have hpos : ∫ T in Ioi (0 : ℝ), Real.exp (-ang * |T|) * |T| = 1 / ang ^ 2 := by
      have heq : ∫ T in Ioi (0 : ℝ), Real.exp (-ang * |T|) * |T| =
          ∫ T in Ioi (0 : ℝ), Real.exp (-ang * T) * T :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun T hT => by
          rw [abs_of_pos (mem_Ioi.mp hT)]
      rw [heq]
      have hftc : ∀ R : ℝ, 0 ≤ R →
          ∫ T in (0 : ℝ)..R, Real.exp (-ang * T) * T =
            (1 - (1 + ang * R) * Real.exp (-ang * R)) / ang ^ 2 := by
        intro R hR
        let F : ℝ → ℝ := fun t => -((1 + ang * t) * Real.exp (-ang * t)) / ang ^ 2
        have hd : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt F (Real.exp (-ang * t) * t) t := by
          intro t _
          have h1 : HasDerivAt (fun x : ℝ => 1 + ang * x) ang t := by
            simpa using ((hasDerivAt_id t).const_mul ang).const_add 1
          have h2 : HasDerivAt (fun x : ℝ => Real.exp (-ang * x)) (-ang * Real.exp (-ang * t)) t := by
            have := (Real.hasDerivAt_exp (-ang * t)).comp t ((hasDerivAt_id t).const_mul (-ang))
            exact this.congr_deriv (by ring)
          exact ((h1.mul h2).neg.div_const (ang ^ 2)).congr_deriv (by field_simp [hang.ne']; ring)
        have hc' : Continuous (fun t : ℝ => Real.exp (-ang * t) * t) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_id
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc'.intervalIntegrable _ _)]
        dsimp only [F]; simp; ring
      have htend : Tendsto (fun R : ℝ => ∫ T in (0 : ℝ)..R, Real.exp (-ang * T) * T) atTop
          (𝓝 (∫ T in Ioi (0 : ℝ), Real.exp (-ang * T) * T)) :=
        MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
          (hi_T.integrableOn.congr_fun (fun T hT => by dsimp only; rw [abs_of_pos (mem_Ioi.mp hT)]) measurableSet_Ioi)
          tendsto_id
      have htend2 : Tendsto (fun R : ℝ => (1 - (1 + ang * R) * Real.exp (-ang * R)) / ang ^ 2) atTop
          (𝓝 (1 / ang ^ 2)) := by
        have h1 : Tendsto (fun R : ℝ => ang * R * Real.exp (-(ang * R))) atTop (𝓝 0) :=
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (tendsto_id.const_mul_atTop hang) |>.congr (fun R => by simp)
        have h2 : Tendsto (fun R : ℝ => Real.exp (-(ang * R))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hang)
        have h3 : Tendsto (fun R : ℝ => (1 + ang * R) * Real.exp (-ang * R)) atTop (𝓝 0) := by
          have := h2.add h1
          simpa [add_mul, neg_mul] using this
        have h4 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h3).div_const (ang ^ 2)
        simpa using h4
      have hev : (fun R : ℝ => ∫ T in (0 : ℝ)..R, Real.exp (-ang * T) * T) =ᶠ[atTop]
          (fun R : ℝ => (1 - (1 + ang * R) * Real.exp (-ang * R)) / ang ^ 2) :=
        Filter.eventually_atTop.mpr ⟨0, hftc⟩
      exact tendsto_nhds_unique htend (htend2.congr' hev.symm)
    have hsplit : ∫ T : ℝ, Real.exp (-ang * |T|) * |T| =
        (∫ T in Iic (0 : ℝ), Real.exp (-ang * |T|) * |T|) +
        (∫ T in Ioi (0 : ℝ), Real.exp (-ang * |T|) * |T|) := by
      rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hi_T.integrableOn hi_T.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
    have hneg : ∫ T in Iic (0 : ℝ), Real.exp (-ang * |T|) * |T| =
        ∫ T in Ioi (0 : ℝ), Real.exp (-ang * |T|) * |T| := by
      simpa only [neg_zero, abs_neg] using
        integral_comp_neg_Iic (0 : ℝ) (fun T : ℝ => Real.exp (-ang * |T|) * |T|)
    rw [hsplit, hneg, hpos]; ring
  have hval_e : ∫ T : ℝ, Real.exp (-ang * |T|) = 2 / ang := integral_exp_neg_mul_abs' hang
  have hi_rhs : Integrable (fun T : ℝ =>
      Real.exp (-ang * |T|) * (Real.log (1 / ang + c) + (|T| + c) / (1 / ang + c) - 1)) := by
    have : (fun T : ℝ => Real.exp (-ang * |T|) * (Real.log (1 / ang + c) + (|T| + c) / (1 / ang + c) - 1)) =
        fun T => (Real.log (1 / ang + c) - 1) * Real.exp (-ang * |T|) +
          (1 / ang + c)⁻¹ * (Real.exp (-ang * |T|) * (|T| + c)) := by ext T; ring
    rw [this]; exact (hi_exp.const_mul _).add (hi_lin.const_mul _)
  have hi_lhs : Integrable (fun T : ℝ => Real.exp (-ang * |T|) * Real.log (|T| + c)) := by
    refine ((hi_exp.const_mul |Real.log c|).add (hi_T.const_mul c⁻¹)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        ((continuous_abs.add continuous_const).log (fun T => ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg T) hc)))).aestronglyMeasurable
      (ae_of_all _ fun T => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hl_lo : -|Real.log c| ≤ Real.log (|T| + c) :=
      (neg_abs_le _).trans (Real.log_le_log hc (by linarith [abs_nonneg T]))
    have hl_hi : Real.log (|T| + c) ≤ |Real.log c| + c⁻¹ * |T| := by
      have h1 : Real.log ((|T| + c) / c) ≤ (|T| + c) / c - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hc.ne'] at h1
      have h2 : (|T| + c) / c - 1 = c⁻¹ * |T| := by field_simp [hc.ne']; ring
      linarith [le_abs_self (Real.log c)]
    have habs : |Real.log (|T| + c)| ≤ |Real.log c| + c⁻¹ * |T| := by
      rw [abs_le]; constructor <;> linarith [mul_nonneg (inv_nonneg.mpr hc.le) (abs_nonneg T)]
    have hmul := mul_le_mul_of_nonneg_left habs (Real.exp_pos (-ang * |T|)).le
    dsimp only [Pi.add_apply]; linarith
  calc ∫ T : ℝ, Real.exp (-ang * |T|) * Real.log (|T| + c)
      ≤ ∫ T : ℝ, Real.exp (-ang * |T|) * (Real.log (1 / ang + c) + (|T| + c) / (1 / ang + c) - 1) :=
        MeasureTheory.integral_mono hi_lhs hi_rhs fun T => mul_le_mul_of_nonneg_left (hle T) (Real.exp_pos _).le
    _ = (Real.log (1 / ang + c) - 1) * (∫ T : ℝ, Real.exp (-ang * |T|)) +
        (1 / ang + c)⁻¹ * ((∫ T : ℝ, Real.exp (-ang * |T|) * |T|) + c * ∫ T : ℝ, Real.exp (-ang * |T|)) := by
        have hrew : (fun T : ℝ => Real.exp (-ang * |T|) * (Real.log (1 / ang + c) + (|T| + c) / (1 / ang + c) - 1)) =
            fun T => (Real.log (1 / ang + c) - 1) * Real.exp (-ang * |T|) +
              (1 / ang + c)⁻¹ * (Real.exp (-ang * |T|) * |T| + c * Real.exp (-ang * |T|)) := by ext T; ring
        have hadd := MeasureTheory.integral_add (hi_exp.const_mul (Real.log (1 / ang + c) - 1))
          ((hi_T.add (hi_exp.const_mul c)).const_mul (1 / ang + c)⁻¹)
        dsimp only [Pi.add_apply] at hadd
        rw [hrew, hadd, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add hi_T (hi_exp.const_mul c), MeasureTheory.integral_const_mul]
    _ = (2 / ang) * Real.log (1 / ang + c) := by
        rw [hval_e, hval_T]; field_simp [hang.ne', hmu.ne']; ring

/-- Core Poisson-Fubini bound for primitive `χ` (`q ≥ 2`): bounds `∑' n, exp(-ang * |γ_n|)` using any `0 < C ≤ poisCLo angHi` with `ang ≤ angHi`. -/
theorem poisson_exp_sum_primitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q)
    (grh : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {ang angHi C : ℝ} (hang : 0 < ang) (hle : ang ≤ angHi) (hCpos : 0 < C) (hC : C ≤ poisCLo angHi) :
    (∃ a : ℕ → ℂ,
      (∀ n, a n ∈ CriticalStripZerosL χ) ∧
      (∀ n, (a n).re = 1 / 2) ∧
      (∀ z, z ≠ 0 → {n | a n = z}.ncard =
        analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z) ∧
      Summable (fun n : ℕ => Real.exp (-ang * |(a n).im|)) ∧
      ∑' n : ℕ, Real.exp (-ang * |(a n).im|) ≤
        (2 / (ang * C)) *
          (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)))) ∨
    (∃ zs : List ℂ,
      (∀ z ∈ zs, z ∈ CriticalStripZerosL χ) ∧
      (∀ z ∈ zs, z.re = 1 / 2) ∧
      (∀ z, z ≠ 0 → List.count z zs =
        analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z) ∧
      (zs.map fun z => Real.exp (-ang * |z.im|)).sum ≤
        (2 / (ang * C)) *
          (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)))) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hRHS_pt : ∀ T : ℝ,
      (logDeriv χ.LFunction (2 + T * I)).re + (1 / 2) * Real.log ((q : ℝ) / π) +
        (1 / 2) * (LixiangAnalyticNumberTheory.AnalyticTools.Gamma.digamma (((2 : ℂ) + T * I + (parityExp χ : ℂ)) / 2)).re ≤
      0.66 + (1 / 2) * Real.log ((q : ℝ) / (2 * π)) + (1 / 2) * Real.log (|T| + 3) := by
    intro T
    have hld := (Complex.re_le_norm _).trans (norm_logDeriv_L_two χ T)
    have hpe : parityExp χ ≤ 1 := by unfold parityExp; split_ifs <;> decide
    have hpeR : (parityExp χ : ℝ) ≤ 1 := by exact_mod_cast hpe
    have hpe0 : (0 : ℝ) ≤ (parityExp χ : ℝ) := Nat.cast_nonneg _
    have hre_ge : 3 / 4 ≤ (((2 : ℂ) + T * I + (parityExp χ : ℂ)) / 2).re := by simp; linarith
    have hdig : (LixiangAnalyticNumberTheory.AnalyticTools.Gamma.digamma (((2 : ℂ) + T * I + (parityExp χ : ℂ)) / 2)).re ≤ Real.log ((|T| + 3) / 2) := by
      refine (re_digamma_le_log_norm hre_ge).trans (Real.log_le_log (norm_pos_iff.mpr (by
        intro h; have := congrArg Complex.re h; simp at this; linarith)) ?_)
      rw [norm_div, Complex.norm_ofNat]
      have hn := Complex.norm_le_abs_re_add_abs_im ((2 : ℂ) + T * I + (parityExp χ : ℂ))
      simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add,
        Complex.natCast_re, Complex.natCast_im] at hn
      rw [abs_of_nonneg (by linarith)] at hn
      linarith
    have hlog_eq : (1 / 2) * Real.log ((q : ℝ) / π) + (1 / 2) * Real.log ((|T| + 3) / 2) =
        (1 / 2) * Real.log ((q : ℝ) / (2 * π)) + (1 / 2) * Real.log (|T| + 3) := by
      rw [← mul_add, ← mul_add, ← Real.log_mul (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
      congr 2; ring
    linarith
  have hRHS_int : ∫ T : ℝ, Real.exp (-ang * |T|) *
      (0.66 + (1 / 2) * Real.log ((q : ℝ) / (2 * π)) + (1 / 2) * Real.log (|T| + 3)) ≤
      (2 / ang) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π))) := by
    have hi_e : Integrable (fun T : ℝ => Real.exp (-ang * |T|)) := integrable_exp_neg_abs' hang
    have hi_l : Integrable (fun T : ℝ => Real.exp (-ang * |T|) * Real.log (|T| + 3)) := by
      have hhalf : Integrable (fun T : ℝ => Real.exp (-(ang / 2) * |T|)) :=
        integrable_exp_neg_abs' (by linarith)
      refine (hhalf.const_mul (Real.log 3 + (1 / 3) * (2 / ang))).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        ((continuous_abs.add continuous_const).log (fun T => ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg T) (by norm_num : (0 : ℝ) < 3))))).aestronglyMeasurable
        (ae_of_all _ fun T => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hl_nn : 0 ≤ Real.log (|T| + 3) := Real.log_nonneg (by linarith [abs_nonneg T])
      rw [abs_of_nonneg hl_nn]
      have h1 : Real.log ((|T| + 3) / 3) ≤ (|T| + 3) / 3 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      have h2 : ang / 2 * |T| ≤ Real.exp (ang / 2 * |T|) := by linarith [Real.add_one_le_exp (ang / 2 * |T|)]
      have h3 : |T| ≤ (2 / ang) * Real.exp (ang / 2 * |T|) := by
        rw [show (2 / ang) * Real.exp (ang / 2 * |T|) = (ang / 2)⁻¹ * Real.exp (ang / 2 * |T|) by ring]
        exact (le_inv_mul_iff₀ (by linarith)).mpr h2
      have h4 : 1 ≤ Real.exp (ang / 2 * |T|) := Real.one_le_exp (by positivity)
      have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      calc Real.exp (-ang * |T|) * Real.log (|T| + 3)
          ≤ Real.exp (-ang * |T|) * ((Real.log 3 + (1 / 3) * (2 / ang)) * Real.exp (ang / 2 * |T|)) := by
            gcongr; nlinarith
        _ = (Real.log 3 + (1 / 3) * (2 / ang)) * Real.exp (-(ang / 2) * |T|) := by
            rw [← mul_left_comm, ← Real.exp_add]; ring_nf
    have hrew : (fun T : ℝ => Real.exp (-ang * |T|) *
        (0.66 + (1 / 2) * Real.log ((q : ℝ) / (2 * π)) + (1 / 2) * Real.log (|T| + 3))) =
        fun T => (0.66 + (1 / 2) * Real.log ((q : ℝ) / (2 * π))) * Real.exp (-ang * |T|) +
          (1 / 2) * (Real.exp (-ang * |T|) * Real.log (|T| + 3)) := by ext T; ring
    rw [hrew, integral_add (hi_e.const_mul _) (hi_l.const_mul _),
      integral_const_mul, integral_const_mul, integral_exp_neg_mul_abs' hang]
    have hl := integral_exp_mul_log_le hang (by norm_num : (0 : ℝ) < 3)
    have hlog_eq : Real.log ((q : ℝ) / (2 * π)) + Real.log (1 / ang + 3) =
        Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
    rw [← hlog_eq]; linarith
  have hlint_rhs_nn : ∀ T : ℝ,
      0 ≤ Real.exp (-ang * |T|) *
        (0.66 + (1 / 2) * Real.log ((q : ℝ) / (2 * π)) + (1 / 2) * Real.log (|T| + 3)) := by
    intro T
    apply mul_nonneg (Real.exp_pos _).le
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : (2 : ℝ) * 3 / (2 * π) ≤ (q : ℝ) * (|T| + 3) / (2 * π) := by
      gcongr; linarith [abs_nonneg T]
    have h2 : (1 : ℝ) / 2 ≤ (q : ℝ) * (|T| + 3) / (2 * π) := by
      have : (2 : ℝ) * 3 / (2 * π) = 3 / π := by ring
      have := Real.pi_lt_four
      nlinarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) Real.pi_pos this.le]
    have hl : -0.7 ≤ Real.log ((q : ℝ) * (|T| + 3) / (2 * π)) := by
      calc (-0.7 : ℝ) ≤ -Real.log 2 := by linarith [Real.log_two_lt_d9]
        _ = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
        _ ≤ _ := Real.log_le_log (by norm_num) h2
    have hsplit_l : Real.log ((q : ℝ) / (2 * π)) + Real.log (|T| + 3) =
        Real.log ((q : ℝ) * (|T| + 3) / (2 * π)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
    linarith
  have hi_rhs : Integrable (fun T : ℝ => Real.exp (-ang * |T|) *
      (0.66 + (1 / 2) * Real.log ((q : ℝ) / (2 * π)) + (1 / 2) * Real.log (|T| + 3))) := by
    have hi_e : Integrable (fun T : ℝ => Real.exp (-ang * |T|)) := integrable_exp_neg_abs' hang
    have hi_l : Integrable (fun T : ℝ => Real.exp (-ang * |T|) * Real.log (|T| + 3)) := by
      have hhalf : Integrable (fun T : ℝ => Real.exp (-(ang / 2) * |T|)) :=
        integrable_exp_neg_abs' (by linarith)
      refine (hhalf.const_mul (Real.log 3 + (1 / 3) * (2 / ang))).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        ((continuous_abs.add continuous_const).log (fun T => ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg T) (by norm_num : (0 : ℝ) < 3))))).aestronglyMeasurable
        (ae_of_all _ fun T => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (Real.log_nonneg (by linarith [abs_nonneg T]))]
      have h1 : Real.log ((|T| + 3) / 3) ≤ (|T| + 3) / 3 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      have h2 : ang / 2 * |T| ≤ Real.exp (ang / 2 * |T|) := by linarith [Real.add_one_le_exp (ang / 2 * |T|)]
      have h3 : |T| ≤ (2 / ang) * Real.exp (ang / 2 * |T|) := by
        rw [show (2 / ang) * Real.exp (ang / 2 * |T|) = (ang / 2)⁻¹ * Real.exp (ang / 2 * |T|) by ring]
        exact (le_inv_mul_iff₀ (by linarith)).mpr h2
      have h4 : 1 ≤ Real.exp (ang / 2 * |T|) := Real.one_le_exp (by positivity)
      have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      calc Real.exp (-ang * |T|) * Real.log (|T| + 3)
          ≤ Real.exp (-ang * |T|) * ((Real.log 3 + (1 / 3) * (2 / ang)) * Real.exp (ang / 2 * |T|)) := by
            gcongr; nlinarith
        _ = (Real.log 3 + (1 / 3) * (2 / ang)) * Real.exp (-(ang / 2) * |T|) := by
            rw [← mul_left_comm, ← Real.exp_add]; ring_nf
    have : (fun T : ℝ => Real.exp (-ang * |T|) *
        (0.66 + (1 / 2) * Real.log ((q : ℝ) / (2 * π)) + (1 / 2) * Real.log (|T| + 3))) =
        fun T => (0.66 + (1 / 2) * Real.log ((q : ℝ) / (2 * π))) * Real.exp (-ang * |T|) +
          (1 / 2) * (Real.exp (-ang * |T|) * Real.log (|T| + 3)) := by ext T; ring
    rw [this]; exact (hi_e.const_mul _).add (hi_l.const_mul _)
  have hRHS_lint : ∫⁻ T : ℝ, ENNReal.ofReal (Real.exp (-ang * |T|) *
      (0.66 + (1 / 2) * Real.log ((q : ℝ) / (2 * π)) + (1 / 2) * Real.log (|T| + 3))) ≤
      ENNReal.ofReal ((2 / ang) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)))) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi_rhs (ae_of_all _ hlint_rhs_nn)]
    exact ENNReal.ofReal_le_ofReal hRHS_int
  have hbound_nn : 0 ≤ (2 / (ang * C)) *
      (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π))) := by
    have : 0 ≤ (2 / ang) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π))) :=
      (integral_nonneg hlint_rhs_nn).trans hRHS_int
    have : (2 / (ang * C)) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π))) =
        ((2 / ang) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)))) / C := by ring
    rw [this]; exact div_nonneg (by assumption) hCpos.le
  rcases hadamard_poisson_primitive hχ hq grh with ⟨a, hmem, hre, hnc, _, hform⟩ | ⟨zs, hmem, hre, hcnt, hform⟩
  · have hton : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ang * |(a n).im|) * C) ≤
        ENNReal.ofReal ((2 / ang) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)))) := by
      calc ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ang * |(a n).im|) * C)
          ≤ ∑' n : ℕ, ∫⁻ T : ℝ, ENNReal.ofReal
              (Real.exp (-ang * |T|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2))) :=
            ENNReal.tsum_le_tsum fun n => lintegral_exp_pois_ge_of_le hang hle hC (a n).im
        _ = ∫⁻ T : ℝ, ∑' n : ℕ, ENNReal.ofReal
              (Real.exp (-ang * |T|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2))) := by
            refine (MeasureTheory.lintegral_tsum fun n => ?_).symm
            exact (ENNReal.continuous_ofReal.comp
              ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
                (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
                (fun T => ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg _)))))).aemeasurable
        _ ≤ ∫⁻ T : ℝ, ENNReal.ofReal (Real.exp (-ang * |T|) *
              (0.66 + (1 / 2) * Real.log ((q : ℝ) / (2 * π)) + (1 / 2) * Real.log (|T| + 3))) := by
            refine MeasureTheory.lintegral_mono fun T => ?_
            obtain ⟨hsumT, heqT⟩ := hform 2 T (by norm_num)
            have hsum_eq : ∑' n : ℕ, ENNReal.ofReal
                (Real.exp (-ang * |T|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2))) =
                ENNReal.ofReal (Real.exp (-ang * |T|) *
                  ∑' n : ℕ, (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2)) := by
              have hts : Summable (fun n : ℕ => Real.exp (-ang * |T|) *
                  ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2))) := by
                have h2 : (fun n : ℕ => (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2)) =
                    fun n => (2 - 1 / 2 : ℝ) / ((2 - 1 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2) := by
                  ext n; norm_num
                exact (h2 ▸ hsumT).mul_left _
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hts, tsum_mul_left]
            rw [hsum_eq]
            apply ENNReal.ofReal_le_ofReal
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have h2 : (fun n : ℕ => (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2)) =
                fun n => (2 - 1 / 2 : ℝ) / ((2 - 1 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2) := by
              ext n; norm_num
            rw [h2, heqT]
            exact hRHS_pt T
        _ ≤ _ := hRHS_lint
    have hfin : ∀ F : Finset ℕ, ∑ n ∈ F, Real.exp (-ang * |(a n).im|) ≤
        (2 / (ang * C)) *
          (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π))) := by
      intro F
      have h1 : ENNReal.ofReal ((∑ n ∈ F, Real.exp (-ang * |(a n).im|)) * C) ≤
          ENNReal.ofReal ((2 / ang) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)))) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
        exact (ENNReal.sum_le_tsum F).trans hton
      have h2 := ENNReal.ofReal_le_ofReal_iff (by
        exact (integral_nonneg hlint_rhs_nn).trans hRHS_int) |>.mp h1
      calc ∑ n ∈ F, Real.exp (-ang * |(a n).im|)
          ≤ ((2 / ang) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)))) / C :=
            (le_div_iff₀ hCpos).mpr h2
        _ = _ := by ring
    have hsumm := summable_of_sum_le (fun n => (Real.exp_pos _).le) hfin
    exact Or.inl ⟨a, hmem, hre, hnc, hsumm, Real.tsum_le_of_sum_le (fun n => (Real.exp_pos _).le) hfin⟩
  · have hton : ENNReal.ofReal ((zs.map fun z => Real.exp (-ang * |z.im|)).sum * C) ≤
        ENNReal.ofReal ((2 / ang) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)))) := by
      have hlist_sum : ENNReal.ofReal ((zs.map fun z => Real.exp (-ang * |z.im|)).sum * C) ≤
          ∫⁻ T : ℝ, ENNReal.ofReal (Real.exp (-ang * |T|) *
            (zs.map fun z => (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - z.im) ^ 2)).sum) := by
        clear hmem hre hcnt hform
        induction zs with
        | nil => simp
        | cons z zs ih =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (List.sum_nonneg fun x hx => by
            obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; exact (Real.exp_pos _).le) hCpos.le)]
          calc ENNReal.ofReal (Real.exp (-ang * |z.im|) * C) +
                 ENNReal.ofReal ((zs.map fun z => Real.exp (-ang * |z.im|)).sum * C)
              ≤ (∫⁻ T : ℝ, ENNReal.ofReal (Real.exp (-ang * |T|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - z.im) ^ 2)))) +
                (∫⁻ T : ℝ, ENNReal.ofReal (Real.exp (-ang * |T|) * (zs.map fun z => (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - z.im) ^ 2)).sum)) :=
                  by exact add_le_add (lintegral_exp_pois_ge_of_le hang hle hC z.im) ih
            _ = _ := by
                have hm : Measurable (fun T : ℝ => ENNReal.ofReal (Real.exp (-ang * |T|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - z.im) ^ 2)))) :=
                  (ENNReal.continuous_ofReal.comp
                    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
                      (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
                        (fun T => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)) (sq_nonneg _)))))).measurable
                rw [← MeasureTheory.lintegral_add_left hm]
                congr 1; ext T
                rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (Real.exp_pos _).le
                  (List.sum_nonneg fun x hx => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; positivity)),
                  ← mul_add]
      refine hlist_sum.trans ((MeasureTheory.lintegral_mono fun T => ?_).trans hRHS_lint)
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have heqT := hform 2 T (by norm_num)
      have h2 : (zs.map fun z => (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - z.im) ^ 2)).sum =
          (zs.map fun z => (2 - 1 / 2 : ℝ) / ((2 - 1 / 2 : ℝ) ^ 2 + (T - z.im) ^ 2)).sum := by
        congr 1; apply List.map_congr_left; intro z _; norm_num
      rw [h2, heqT]; exact hRHS_pt T
    have h2 := ENNReal.ofReal_le_ofReal_iff ((integral_nonneg hlint_rhs_nn).trans hRHS_int) |>.mp hton
    refine Or.inr ⟨zs, hmem, hre, hcnt, ?_⟩
    calc (zs.map fun z => Real.exp (-ang * |z.im|)).sum
        ≤ ((2 / ang) * (0.66 + (1 / 2) * Real.log ((q : ℝ) * (1 / ang + 3) / (2 * π)))) / C :=
          (le_div_iff₀ hCpos).mpr h2
      _ = _ := by ring

/-- Core Poisson-Fubini bound for `riemannZeta` under RH using any `0 < C ≤ poisCLo angHi` with `ang ≤ angHi`. -/
theorem poisson_exp_sum_zeta (rh : RiemannHypothesis) {ang angHi C : ℝ}
    (hang : 0 < ang) (hle : ang ≤ angHi) (hCpos : 0 < C) (hC : C ≤ poisCLo angHi) :
    ∃ a : ℕ → ℂ,
      (∀ n, a n ∈ CriticalStripZeros) ∧
      (∀ n, (a n).re = 1 / 2) ∧
      (∀ ρ ∈ CriticalStripZeros, {n | a n = ρ}.ncard = analyticOrderNatAt riemannZeta ρ) ∧
      Summable (fun n : ℕ => Real.exp (-ang * |(a n).im|)) ∧
      ∑' n : ℕ, Real.exp (-ang * |(a n).im|) ≤
        ((2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π) / C := by
  obtain ⟨a, hmem, hre, hnc, _, hform⟩ := hadamard_poisson_zeta rh
  have hRHS_pt : ∀ T : ℝ,
      (logDeriv riemannZeta (2 + T * I)).re - (1 / 2) * Real.log π +
        (1 / (((2 : ℂ) + T * I) - 1)).re + (1 / 2) * (LixiangAnalyticNumberTheory.AnalyticTools.Gamma.digamma (((2 : ℂ) + T * I) / 2 + 1)).re ≤
      0.66 + (1 / 2) * Real.log ((|T| + 4) / (2 * π)) + 1 / (1 + T ^ 2) := by
    intro T
    have hld := (Complex.re_le_norm _).trans (norm_logDeriv_zeta_two T)
    have hre_ge : 3 / 4 ≤ (((2 : ℂ) + T * I) / 2 + 1).re := by simp; norm_num
    have hdig : (LixiangAnalyticNumberTheory.AnalyticTools.Gamma.digamma (((2 : ℂ) + T * I) / 2 + 1)).re ≤ Real.log ((|T| + 4) / 2) := by
      refine (re_digamma_le_log_norm hre_ge).trans (Real.log_le_log (norm_pos_iff.mpr (by
        intro h; have := congrArg Complex.re h; simp at this)) ?_)
      have hn := Complex.norm_le_abs_re_add_abs_im (((2 : ℂ) + T * I) / 2 + 1)
      have hre1 : (((2 : ℂ) + T * I) / 2 + 1).re = 2 := by simp; norm_num
      have him1 : (((2 : ℂ) + T * I) / 2 + 1).im = T / 2 := by simp
      rw [hre1, him1] at hn; norm_num at hn; linarith [abs_div T (2 : ℝ)]
    have hpole : (1 / (((2 : ℂ) + T * I) - 1)).re = 1 / (1 + T ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]; simp; ring
    have hlog_eq : -(1 / 2) * Real.log π + (1 / 2) * Real.log ((|T| + 4) / 2) =
        (1 / 2) * Real.log ((|T| + 4) / (2 * π)) := by
      rw [show -(1 / 2) * Real.log π + (1 / 2) * Real.log ((|T| + 4) / 2) =
        (1 / 2) * (Real.log ((|T| + 4) / 2) - Real.log π) by ring,
        ← Real.log_div (by positivity) Real.pi_pos.ne']; congr 2; ring
    rw [hpole]; linarith
  have hi_pole : Integrable (fun T : ℝ => 1 / (1 + T ^ 2)) := by
    simpa only [one_div] using integrable_inv_one_add_sq
  have hi_e : Integrable (fun T : ℝ => Real.exp (-ang * |T|)) := integrable_exp_neg_abs' hang
  have hi_l : Integrable (fun T : ℝ => Real.exp (-ang * |T|) * Real.log (|T| + 4)) := by
    have hhalf : Integrable (fun T : ℝ => Real.exp (-(ang / 2) * |T|)) := integrable_exp_neg_abs' (by linarith)
    refine (hhalf.const_mul (Real.log 4 + (1 / 4) * (2 / ang))).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        ((continuous_abs.add continuous_const).log (fun T => ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg T) (by norm_num : (0 : ℝ) < 4))))).aestronglyMeasurable
      (ae_of_all _ fun T => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.log_nonneg (by linarith [abs_nonneg T]))]
    have h1 : Real.log ((|T| + 4) / 4) ≤ (|T| + 4) / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have h2 : ang / 2 * |T| ≤ Real.exp (ang / 2 * |T|) := by linarith [Real.add_one_le_exp (ang / 2 * |T|)]
    have h3 : |T| ≤ (2 / ang) * Real.exp (ang / 2 * |T|) := by
      rw [show (2 / ang) * Real.exp (ang / 2 * |T|) = (ang / 2)⁻¹ * Real.exp (ang / 2 * |T|) by ring]
      exact (le_inv_mul_iff₀ (by linarith)).mpr h2
    have h4 : 1 ≤ Real.exp (ang / 2 * |T|) := Real.one_le_exp (by positivity)
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc Real.exp (-ang * |T|) * Real.log (|T| + 4)
        ≤ Real.exp (-ang * |T|) * ((Real.log 4 + (1 / 4) * (2 / ang)) * Real.exp (ang / 2 * |T|)) := by
          gcongr; nlinarith
      _ = (Real.log 4 + (1 / 4) * (2 / ang)) * Real.exp (-(ang / 2) * |T|) := by
          rw [← mul_left_comm, ← Real.exp_add]; ring_nf
  have hRHS_pt2 : ∀ T : ℝ,
      Real.exp (-ang * |T|) * (0.66 + (1 / 2) * Real.log ((|T| + 4) / (2 * π)) + 1 / (1 + T ^ 2)) ≤
      (0.66 - (1 / 2) * Real.log (2 * π)) * Real.exp (-ang * |T|) +
        (1 / 2) * (Real.exp (-ang * |T|) * Real.log (|T| + 4)) + 1 / (1 + T ^ 2) := by
    intro T
    have hlog : Real.log ((|T| + 4) / (2 * π)) = Real.log (|T| + 4) - Real.log (2 * π) :=
      Real.log_div (by positivity) (by positivity)
    have hp : Real.exp (-ang * |T|) * (1 / (1 + T ^ 2)) ≤ 1 / (1 + T ^ 2) :=
      mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg T]))
    rw [hlog]; linarith
  have hi_maj : Integrable (fun T : ℝ =>
      (0.66 - (1 / 2) * Real.log (2 * π)) * Real.exp (-ang * |T|) +
        (1 / 2) * (Real.exp (-ang * |T|) * Real.log (|T| + 4)) + 1 / (1 + T ^ 2)) :=
    ((hi_e.const_mul _).add (hi_l.const_mul _)).add hi_pole
  have hRHS_int : ∫ T : ℝ,
      ((0.66 - (1 / 2) * Real.log (2 * π)) * Real.exp (-ang * |T|) +
        (1 / 2) * (Real.exp (-ang * |T|) * Real.log (|T| + 4)) + 1 / (1 + T ^ 2)) ≤
      (2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π := by
    have hadd1 := MeasureTheory.integral_add ((hi_e.const_mul (0.66 - (1 / 2) * Real.log (2 * π))).add
      (hi_l.const_mul (1 / 2))) hi_pole
    have hadd2 := MeasureTheory.integral_add (hi_e.const_mul (0.66 - (1 / 2) * Real.log (2 * π)))
      (hi_l.const_mul (1 / 2))
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_exp_neg_mul_abs' hang]
    have hpi_int : ∫ T : ℝ, 1 / (1 + T ^ 2) = π := by simpa only [one_div] using integral_univ_inv_one_add_sq
    rw [hpi_int]
    have hl := integral_exp_mul_log_le hang (by norm_num : (0 : ℝ) < 4)
    have hlog : Real.log ((1 / ang + 4) / (2 * π)) = Real.log (1 / ang + 4) - Real.log (2 * π) :=
      Real.log_div (by positivity) (by positivity)
    rw [hlog]; linarith
  have hRHS_nn : ∀ T : ℝ, 0 ≤ (0.66 - (1 / 2) * Real.log (2 * π)) * Real.exp (-ang * |T|) +
      (1 / 2) * (Real.exp (-ang * |T|) * Real.log (|T| + 4)) + 1 / (1 + T ^ 2) := by
    intro T
    have hlog_ge : (1.38 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_gt_d9]
    have hlog_2pi : Real.log (2 * π) ≤ 1.84 := by
      apply (Real.log_le_iff_le_exp (by positivity)).mpr
      have h1 := Real.exp_one_gt_d9
      rw [show (1.84 : ℝ) = 1 + 0.84 by norm_num, Real.exp_add]
      have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.84) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at h2
      nlinarith [Real.pi_lt_d4]
    have h4 : Real.log 4 ≤ Real.log (|T| + 4) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg T])
    have : 0 ≤ (0.66 - (1 / 2) * Real.log (2 * π)) * Real.exp (-ang * |T|) +
        (1 / 2) * (Real.exp (-ang * |T|) * Real.log (|T| + 4)) := by nlinarith [Real.exp_pos (-ang * |T|)]
    linarith [show (0 : ℝ) ≤ 1 / (1 + T ^ 2) by positivity]
  have hton : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ang * |(a n).im|) * C) ≤
      ENNReal.ofReal ((2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π) := by
    calc ∑' n : ℕ, ENNReal.ofReal (Real.exp (-ang * |(a n).im|) * C)
        ≤ ∑' n : ℕ, ∫⁻ T : ℝ, ENNReal.ofReal
            (Real.exp (-ang * |T|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2))) :=
          ENNReal.tsum_le_tsum fun n => lintegral_exp_pois_ge_of_le hang hle hC (a n).im
      _ = ∫⁻ T : ℝ, ∑' n : ℕ, ENNReal.ofReal
            (Real.exp (-ang * |T|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2))) := by
          refine (MeasureTheory.lintegral_tsum fun n => ?_).symm
          exact (ENNReal.continuous_ofReal.comp
            ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
              (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
                (fun T => ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg _)))))).aemeasurable
      _ ≤ ∫⁻ T : ℝ, ENNReal.ofReal
            ((0.66 - (1 / 2) * Real.log (2 * π)) * Real.exp (-ang * |T|) +
              (1 / 2) * (Real.exp (-ang * |T|) * Real.log (|T| + 4)) + 1 / (1 + T ^ 2)) := by
          refine MeasureTheory.lintegral_mono fun T => ?_
          obtain ⟨hsumT, heqT⟩ := hform 2 T (by norm_num)
          have h2 : (fun n : ℕ => (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2)) =
              fun n => (2 - 1 / 2 : ℝ) / ((2 - 1 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2) := by ext n; norm_num
          have hsum_m : Summable (fun n : ℕ => Real.exp (-ang * |T|) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (T - (a n).im) ^ 2))) :=
            (h2 ▸ hsumT).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_m, tsum_mul_left]
          apply ENNReal.ofReal_le_ofReal
          exact (mul_le_mul_of_nonneg_left (by rw [h2, heqT]; exact hRHS_pt T) (Real.exp_pos _).le).trans (hRHS_pt2 T)
      _ = ENNReal.ofReal (∫ T : ℝ,
            ((0.66 - (1 / 2) * Real.log (2 * π)) * Real.exp (-ang * |T|) +
              (1 / 2) * (Real.exp (-ang * |T|) * Real.log (|T| + 4)) + 1 / (1 + T ^ 2))) :=
          (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi_maj (ae_of_all _ hRHS_nn)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hRHS_int
  have hfin : ∀ F : Finset ℕ, ∑ n ∈ F, Real.exp (-ang * |(a n).im|) ≤
      ((2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π) / C := by
    intro F
    have h1 : ENNReal.ofReal ((∑ n ∈ F, Real.exp (-ang * |(a n).im|)) * C) ≤
        ENNReal.ofReal ((2 / ang) * (0.66 + (1 / 2) * Real.log ((1 / ang + 4) / (2 * π))) + π) := by
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
      exact (ENNReal.sum_le_tsum F).trans hton
    have h2 := (ENNReal.ofReal_le_ofReal_iff ((integral_nonneg hRHS_nn).trans hRHS_int)).mp h1
    exact (le_div_iff₀ hCpos).mpr h2
  exact ⟨a, hmem, hre, hnc, summable_of_sum_le (fun n => (Real.exp_pos _).le) hfin,
    Real.tsum_le_of_sum_le (fun n => (Real.exp_pos _).le) hfin⟩

end A002145Poisson

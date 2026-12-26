import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.DirichletLFunctions.ZeroExpansion
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.RiemannZeta.HadamardProduct
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Upper09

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

/-- For `Re s ≥ 3/4`, Stirling gives `Re ψ(s) ≤ log ‖s‖` with zero additive constant. -/
theorem re_digamma_le_log_norm {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    (LixiangAnalyticNumberTheory.AnalyticTools.Gamma.digamma s).re ≤ Real.log ‖s‖ := by
  have hs_pos : 0 < s.re := by linarith
  have hs_slit : s ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hs_pos)
  have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr (by intro h; rw [h] at hs_pos; simp at hs_pos)
  have hst := digamma_eq_stirling hs_slit
  rw [hst, Complex.add_re, Complex.sub_re, Complex.log_re]
  have harg : |s.arg / 2| ≤ π / 4 := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_pos)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcos : Real.sqrt 2 / 2 ≤ Real.cos (s.arg / 2) := by
    rw [← Real.cos_abs (s.arg / 2), ← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, harg.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ harg
  have hcos_pos : 0 < Real.cos (s.arg / 2) := lt_of_lt_of_le (by positivity) hcos
  have hinv_le : (Real.cos (s.arg / 2))⁻¹ ≤ Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2); linarith
    exact (inv_le_iff_one_le_mul₀ hcos_pos).mpr (by
      have := mul_le_mul_of_nonneg_left hcos (Real.sqrt_nonneg 2); linarith)
  have hcub : (Real.cos (s.arg / 2))⁻¹ ^ 3 ≤ 3 := by
    have h1 : (Real.cos (s.arg / 2))⁻¹ ^ 3 ≤ (Real.sqrt 2) ^ 3 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hcos_pos.le) hinv_le 3
    have h2 : (Real.sqrt 2) ^ 3 ≤ 3 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs2, mul_comm]
      rw [hs3]
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hrem := norm_deriv_stirlingRemainder_le hs_slit
  have hrem_re : (deriv stirlingRemainder s).re ≤ (1 / 3 : ℝ) / ‖s‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans (hrem.trans ?_)
    have hnum : (1 + (Real.cos (s.arg / 2))⁻¹ ^ 3) ≤ 4 := by linarith
    calc (1 + (Real.cos (s.arg / 2))⁻¹ ^ 3) / (12 * ‖s‖ ^ 2)
        ≤ 4 / (12 * ‖s‖ ^ 2) := by gcongr
      _ = (1 / 3 : ℝ) / ‖s‖ ^ 2 := by ring
  have hterm : (-1 / (2 * s)).re = -s.re / (2 * ‖s‖ ^ 2) := by
    rw [show -1 / (2 * s) = -((2 * s)⁻¹) by ring, Complex.neg_re, Complex.inv_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_ofNat]
    ring
  have hsub_le : (-1 / (2 * s)).re + (deriv stirlingRemainder s).re ≤ 0 := by
    rw [hterm]
    have : -s.re / (2 * ‖s‖ ^ 2) ≤ -(3 / 8 : ℝ) / ‖s‖ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ‖s‖]
    have hdiff : -(3 / 8 : ℝ) / ‖s‖ ^ 2 + (1 / 3 : ℝ) / ‖s‖ ^ 2 = -(1 / 24 : ℝ) / ‖s‖ ^ 2 := by ring
    have hneg : -(1 / 24 : ℝ) / ‖s‖ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
    linarith
  have h1 : -(1 / (2 * s)).re = (-1 / (2 * s)).re := by
    rw [show -1 / (2 * s) = -(1 / (2 * s)) by ring, Complex.neg_re]
  linarith

private theorem sum_range_log_inv_sq_tail_le (M : ℕ) :
    ∑ k ∈ Finset.range M,
      Real.log ((k + 51 : ℕ) : ℝ) / ((k + 51 : ℕ) : ℝ) ^ 2 ≤ (Real.log 50 + 1) / 50 := by
  have hanti : AntitoneOn (fun x : ℝ => Real.log x / x ^ 2) (Ici (50 : ℝ)) := by
    intro x hx y hy hxy
    have hdiff : ∀ t ∈ Ici (50 : ℝ), HasDerivAt (fun u : ℝ => Real.log u / u ^ 2)
        ((1 - 2 * Real.log t) / t ^ 3) t := by
      intro t ht
      have htpos : 0 < t := by linarith [mem_Ici.mp ht]
      exact ((Real.hasDerivAt_log htpos.ne').div (hasDerivAt_pow 2 t)
        (pow_ne_zero 2 htpos.ne')).congr_deriv (by field_simp; ring)
    have hneg : ∀ t ∈ interior (Ici (50 : ℝ)), (1 - 2 * Real.log t) / t ^ 3 ≤ 0 := by
      intro t ht
      have ht50 : 50 < t := by simpa [interior_Ici] using ht
      have hl : (1 : ℝ) ≤ Real.log t := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact antitoneOn_of_deriv_nonpos (convex_Ici 50)
      (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hdiff t (interior_subset ht)).deriv]; exact hneg t ht)
      hx hy hxy
  have hstep : ∀ k : ℕ, Real.log ((k + 51 : ℕ) : ℝ) / ((k + 51 : ℕ) : ℝ) ^ 2 ≤
      ((Real.log ((k + 50 : ℕ) : ℝ) + 1) / ((k + 50 : ℕ) : ℝ)) -
      ((Real.log ((k + 51 : ℕ) : ℝ) + 1) / ((k + 51 : ℕ) : ℝ)) := by
    intro k
    have ha : (50 : ℝ) ≤ (k + 50 : ℕ) := by exact_mod_cast (by omega : 50 ≤ k + 50)
    have hab : ((k + 50 : ℕ) : ℝ) ≤ ((k + 51 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 50 ≤ k + 51)
    have hcont : ContinuousOn (fun t : ℝ => Real.log t / t ^ 2)
        (Icc ((k + 50 : ℕ) : ℝ) ((k + 51 : ℕ) : ℝ)) :=
      fun t ht => ((Real.continuousAt_log (by linarith [ht.1])).div
        (continuous_pow 2).continuousAt (pow_ne_zero 2 (by linarith [ht.1]))).continuousWithinAt
    have h1 : Real.log ((k + 51 : ℕ) : ℝ) / ((k + 51 : ℕ) : ℝ) ^ 2 ≤
        ∫ t in ((k + 50 : ℕ) : ℝ)..((k + 51 : ℕ) : ℝ), Real.log t / t ^ 2 := by
      calc Real.log ((k + 51 : ℕ) : ℝ) / ((k + 51 : ℕ) : ℝ) ^ 2
          = ∫ _ in ((k + 50 : ℕ) : ℝ)..((k + 51 : ℕ) : ℝ),
              Real.log ((k + 51 : ℕ) : ℝ) / ((k + 51 : ℕ) : ℝ) ^ 2 := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        _ ≤ _ := intervalIntegral.integral_mono_on hab intervalIntegrable_const
            ((uIcc_of_le hab).symm ▸ hcont).intervalIntegrable (fun t ht =>
              hanti (mem_Ici.mpr (ha.trans ht.1)) (mem_Ici.mpr (ha.trans (ht.1.trans ht.2))) ht.2)
    have hftc : ∫ t in ((k + 50 : ℕ) : ℝ)..((k + 51 : ℕ) : ℝ), Real.log t / t ^ 2 =
        ((Real.log ((k + 50 : ℕ) : ℝ) + 1) / ((k + 50 : ℕ) : ℝ)) -
        ((Real.log ((k + 51 : ℕ) : ℝ) + 1) / ((k + 51 : ℕ) : ℝ)) := by
      let F : ℝ → ℝ := fun t => -(Real.log t + 1) / t
      have hderiv : ∀ t ∈ uIcc ((k + 50 : ℕ) : ℝ) ((k + 51 : ℕ) : ℝ),
          HasDerivAt F (Real.log t / t ^ 2) t := by
        intro t ht
        rw [uIcc_of_le hab] at ht
        have htpos : 0 < t := by linarith [ht.1]
        exact (((Real.hasDerivAt_log htpos.ne').add_const 1).neg.div (hasDerivAt_id t) htpos.ne').congr_deriv
          (by dsimp only [id]; field_simp [htpos.ne']; simp only [Pi.neg_apply]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((uIcc_of_le hab).symm ▸ hcont).intervalIntegrable]
      dsimp only [F]; ring
    linarith
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m,
      (((Real.log ((k + 50 : ℕ) : ℝ) + 1) / ((k + 50 : ℕ) : ℝ)) -
       ((Real.log ((k + 51 : ℕ) : ℝ) + 1) / ((k + 51 : ℕ) : ℝ))) =
      (Real.log 50 + 1) / 50 - (Real.log ((m + 50 : ℕ) : ℝ) + 1) / ((m + 50 : ℕ) : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hpos : 0 ≤ (Real.log ((M + 50 : ℕ) : ℝ) + 1) / ((M + 50 : ℕ) : ℝ) :=
    div_nonneg (by
      have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M + 50) : (1 : ℝ) ≤ (M + 50 : ℕ))
      linarith) (by positivity)
  exact (Finset.sum_le_sum fun k _ => hstep k).trans (by rw [htel M]; linarith)

private theorem log_le_of_exp (p : ℝ) (hp : 0 < p) (u : ℝ) (n : ℕ) (r : ℝ)
    (hs : u = (n : ℝ) + r) (hr : 0 ≤ r)
    (h : p ≤ (2.7182818283 : ℝ) ^ n *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 720)) :
    Real.log p ≤ u := by
  rw [Real.log_le_iff_le_exp hp, hs, Real.exp_add,
    show (n : ℝ) = (n : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
  have h1 : (2.7182818283 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  have h2 := Real.sum_le_exp_of_nonneg hr 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  exact h.trans (mul_le_mul h1 h2 (by positivity) (by positivity))

private theorem vonMangoldt_term_le {n p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 0 < k) (hpk : p ^ k = n)
    {u : ℝ} (hu : Real.log p ≤ u) :
    Λ n * (n : ℝ) ^ (-(2 : ℝ)) ≤ u / (n : ℝ) ^ 2 := by
  rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp, Real.rpow_neg (Nat.cast_nonneg _),
    Real.rpow_ofNat, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hu (sq_nonneg _)

private theorem not_pp {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h1 : p ∣ n) (h2 : q ∣ n) : ¬IsPrimePow n := by
  rintro ⟨r, k, hr, _, rfl⟩
  have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr.nat_prime).mp (hp.dvd_of_dvd_pow h1)
  have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hr.nat_prime).mp (hq.dvd_of_dvd_pow h2)
  exact hne (hpr.trans hqr.symm)

private theorem vonMangoldt_term_zero {n : ℕ} (h : ¬IsPrimePow n) :
    Λ n * (n : ℝ) ^ (-(2 : ℝ)) = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, zero_mul]

private theorem small_prime_log_ub :
    Real.log 2 ≤ 0.694 ∧ Real.log 3 ≤ 1.099 ∧ Real.log 5 ≤ 1.610 ∧ Real.log 7 ≤ 1.946 ∧
    Real.log 11 ≤ 2.398 ∧ Real.log 13 ≤ 2.565 ∧ Real.log 17 ≤ 2.834 ∧ Real.log 19 ≤ 2.945 ∧
    Real.log 23 ≤ 3.136 ∧ Real.log 29 ≤ 3.368 ∧ Real.log 31 ≤ 3.434 ∧ Real.log 37 ≤ 3.611 ∧
    Real.log 41 ≤ 3.714 ∧ Real.log 43 ≤ 3.762 ∧ Real.log 47 ≤ 3.851 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact log_le_of_exp 2 (by norm_num) 0.694 0 0.694 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 3 (by norm_num) 1.099 1 0.099 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 5 (by norm_num) 1.610 1 0.610 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 7 (by norm_num) 1.946 1 0.946 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 11 (by norm_num) 2.398 2 0.398 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 13 (by norm_num) 2.565 2 0.565 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 17 (by norm_num) 2.834 2 0.834 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 19 (by norm_num) 2.945 2 0.945 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 23 (by norm_num) 3.136 3 0.136 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 29 (by norm_num) 3.368 3 0.368 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 31 (by norm_num) 3.434 3 0.434 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 37 (by norm_num) 3.611 3 0.611 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 41 (by norm_num) 3.714 3 0.714 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 43 (by norm_num) 3.762 3 0.762 (by norm_num) (by norm_num) (by norm_num)
  · exact log_le_of_exp 47 (by norm_num) 3.851 3 0.851 (by norm_num) (by norm_num) (by norm_num)

private def vmUb (n : ℕ) : ℝ :=
  if n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 then 0.694 / (n : ℝ) ^ 2
  else if n = 3 ∨ n = 9 ∨ n = 27 then 1.099 / (n : ℝ) ^ 2
  else if n = 5 ∨ n = 25 then 1.610 / (n : ℝ) ^ 2
  else if n = 7 ∨ n = 49 then 1.946 / (n : ℝ) ^ 2
  else if n = 11 then 2.398 / (n : ℝ) ^ 2
  else if n = 13 then 2.565 / (n : ℝ) ^ 2
  else if n = 17 then 2.834 / (n : ℝ) ^ 2
  else if n = 19 then 2.945 / (n : ℝ) ^ 2
  else if n = 23 then 3.136 / (n : ℝ) ^ 2
  else if n = 29 then 3.368 / (n : ℝ) ^ 2
  else if n = 31 then 3.434 / (n : ℝ) ^ 2
  else if n = 37 then 3.611 / (n : ℝ) ^ 2
  else if n = 41 then 3.714 / (n : ℝ) ^ 2
  else if n = 43 then 3.762 / (n : ℝ) ^ 2
  else if n = 47 then 3.851 / (n : ℝ) ^ 2
  else 0

private theorem vm_pt_le_25 : ∀ n < 26, Λ n * (n : ℝ) ^ (-(2 : ℝ)) ≤ vmUb n := by
  obtain ⟨hl2, hl3, hl5, hl7, hl11, hl13, hl17, hl19, hl23, _, _, _, _, _, _⟩ := small_prime_log_ub
  intro n hlt
  interval_cases n
  · simp [vmUb]
  · simp [vmUb]
  · have h := vonMangoldt_term_le (n := 2) (by decide : Nat.Prime 2) 1 (by decide) (by decide) hl2; norm_num [vmUb] at h ⊢; exact h
  · have h := vonMangoldt_term_le (n := 3) (by decide : Nat.Prime 3) 1 (by decide) (by decide) hl3; norm_num [vmUb] at h ⊢; exact h
  · have h := vonMangoldt_term_le (n := 4) (by decide : Nat.Prime 2) 2 (by decide) (by decide) hl2; norm_num [vmUb] at h ⊢; exact h
  · have h := vonMangoldt_term_le (n := 5) (by decide : Nat.Prime 5) 1 (by decide) (by decide) hl5; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 6) (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 7) (by decide : Nat.Prime 7) 1 (by decide) (by decide) hl7; norm_num [vmUb] at h ⊢; exact h
  · have h := vonMangoldt_term_le (n := 8) (by decide : Nat.Prime 2) 3 (by decide) (by decide) hl2; norm_num [vmUb] at h ⊢; exact h
  · have h := vonMangoldt_term_le (n := 9) (by decide : Nat.Prime 3) 2 (by decide) (by decide) hl3; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 10) (by decide : Nat.Prime 2) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 11) (by decide : Nat.Prime 11) 1 (by decide) (by decide) hl11; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 12) (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 13) (by decide : Nat.Prime 13) 1 (by decide) (by decide) hl13; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 14) (by decide : Nat.Prime 2) (by decide : Nat.Prime 7) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · rw [vonMangoldt_term_zero (not_pp (n := 15) (by decide : Nat.Prime 3) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 16) (by decide : Nat.Prime 2) 4 (by decide) (by decide) hl2; norm_num [vmUb] at h ⊢; exact h
  · have h := vonMangoldt_term_le (n := 17) (by decide : Nat.Prime 17) 1 (by decide) (by decide) hl17; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 18) (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 19) (by decide : Nat.Prime 19) 1 (by decide) (by decide) hl19; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 20) (by decide : Nat.Prime 2) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · rw [vonMangoldt_term_zero (not_pp (n := 21) (by decide : Nat.Prime 3) (by decide : Nat.Prime 7) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · rw [vonMangoldt_term_zero (not_pp (n := 22) (by decide : Nat.Prime 2) (by decide : Nat.Prime 11) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 23) (by decide : Nat.Prime 23) 1 (by decide) (by decide) hl23; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 24) (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 25) (by decide : Nat.Prime 5) 2 (by decide) (by decide) hl5; norm_num [vmUb] at h ⊢; exact h

private theorem vm_pt_26_50 : ∀ n, 26 ≤ n → n < 51 → Λ n * (n : ℝ) ^ (-(2 : ℝ)) ≤ vmUb n := by
  obtain ⟨hl2, hl3, _, hl7, _, _, _, _, _, hl29, hl31, hl37, hl41, hl43, hl47⟩ := small_prime_log_ub
  intro n hge hlt
  interval_cases n
  · rw [vonMangoldt_term_zero (not_pp (n := 26) (by decide : Nat.Prime 2) (by decide : Nat.Prime 13) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 27) (by decide : Nat.Prime 3) 3 (by decide) (by decide) hl3; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 28) (by decide : Nat.Prime 2) (by decide : Nat.Prime 7) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 29) (by decide : Nat.Prime 29) 1 (by decide) (by decide) hl29; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 30) (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 31) (by decide : Nat.Prime 31) 1 (by decide) (by decide) hl31; norm_num [vmUb] at h ⊢; exact h
  · have h := vonMangoldt_term_le (n := 32) (by decide : Nat.Prime 2) 5 (by decide) (by decide) hl2; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 33) (by decide : Nat.Prime 3) (by decide : Nat.Prime 11) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · rw [vonMangoldt_term_zero (not_pp (n := 34) (by decide : Nat.Prime 2) (by decide : Nat.Prime 17) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · rw [vonMangoldt_term_zero (not_pp (n := 35) (by decide : Nat.Prime 5) (by decide : Nat.Prime 7) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · rw [vonMangoldt_term_zero (not_pp (n := 36) (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 37) (by decide : Nat.Prime 37) 1 (by decide) (by decide) hl37; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 38) (by decide : Nat.Prime 2) (by decide : Nat.Prime 19) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · rw [vonMangoldt_term_zero (not_pp (n := 39) (by decide : Nat.Prime 3) (by decide : Nat.Prime 13) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · rw [vonMangoldt_term_zero (not_pp (n := 40) (by decide : Nat.Prime 2) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 41) (by decide : Nat.Prime 41) 1 (by decide) (by decide) hl41; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 42) (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 43) (by decide : Nat.Prime 43) 1 (by decide) (by decide) hl43; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 44) (by decide : Nat.Prime 2) (by decide : Nat.Prime 11) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · rw [vonMangoldt_term_zero (not_pp (n := 45) (by decide : Nat.Prime 3) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · rw [vonMangoldt_term_zero (not_pp (n := 46) (by decide : Nat.Prime 2) (by decide : Nat.Prime 23) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 47) (by decide : Nat.Prime 47) 1 (by decide) (by decide) hl47; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 48) (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide) (by decide) (by decide))]; norm_num [vmUb]
  · have h := vonMangoldt_term_le (n := 49) (by decide : Nat.Prime 7) 2 (by decide) (by decide) hl7; norm_num [vmUb] at h ⊢; exact h
  · rw [vonMangoldt_term_zero (not_pp (n := 50) (by decide : Nat.Prime 2) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide))]; norm_num [vmUb]

private theorem sum_range_51_vonMangoldt_inv_sq_le :
    ∑ n ∈ Finset.range 51, Λ n * (n : ℝ) ^ (-(2 : ℝ)) ≤ 0.56 := by
  have hpt : ∀ n ∈ Finset.range 51, Λ n * (n : ℝ) ^ (-(2 : ℝ)) ≤ vmUb n := fun n hn => by
    have hlt := Finset.mem_range.mp hn
    by_cases h : n < 26
    · exact vm_pt_le_25 n h
    · exact vm_pt_26_50 n (by omega) hlt
  refine (Finset.sum_le_sum hpt).trans ?_
  norm_num [Finset.sum_range_succ, vmUb]

/-- Explicit numerical bound `∑' n, Λ n / n ^ 2 ≤ 0.66`. -/
theorem tsum_vonMangoldt_inv_sq_le :
    ∑' n : ℕ, Λ n * (n : ℝ) ^ (-(2 : ℝ)) ≤ 0.66 := by
  have hsumm : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-(2 : ℝ))) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (fun n => ?_) TernaryGoldbach.Explicit.summable_C3
    by_cases hn : n = 0
    · simp [hn]
    · apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) (by norm_num)
  rw [← hsumm.sum_add_tsum_nat_add 51]
  have hnn_log : ∀ k : ℕ, 0 ≤ Real.log ((k + 51 : ℕ) : ℝ) / ((k + 51 : ℕ) : ℝ) ^ 2 := fun k =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 51))) (sq_nonneg _)
  have hs2 : Summable (fun k : ℕ => Real.log ((k + 51 : ℕ) : ℝ) / ((k + 51 : ℕ) : ℝ) ^ 2) :=
    summable_of_sum_range_le hnn_log sum_range_log_inv_sq_tail_le
  have htail : ∑' k : ℕ, Λ (k + 51) * ((k + 51 : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ (Real.log 50 + 1) / 50 := by
    refine ((hsumm.comp_injective (add_left_injective 51)).tsum_le_tsum (fun k => ?_) hs2).trans
      (Real.tsum_le_of_sum_range_le hnn_log sum_range_log_inv_sq_tail_le)
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (sq_nonneg _)
  have hlog50 : Real.log 50 ≤ 3.92 := log_le_of_exp 50 (by norm_num) 3.92 3 0.92 (by norm_num) (by norm_num) (by norm_num)
  have hhead := sum_range_51_vonMangoldt_inv_sq_le
  linarith

/-- On `Re s = 2`, `‖logDeriv χ.LFunction (2 + t * I)‖ ≤ 0.66`. -/
theorem norm_logDeriv_L_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖logDeriv χ.LFunction (2 + t * I)‖ ≤ 0.66 := by
  set s : ℂ := 2 + t * I
  have hs1 : 1 < s.re := by simp [s]
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs1,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs1] at hL
  have e : logDeriv χ.LFunction s = -LSeries ((fun n : ℕ => χ n) * fun n : ℕ => (Λ n : ℂ)) s := by
    rw [hL, logDeriv_apply]; ring
  rw [e, norm_neg]
  have hsum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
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
  · have hsre : s.re = 2 := by simp [s]
    rw [hsre, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.rpow_neg (Nat.cast_nonneg n),
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (by
        have h1 := mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ (n : ZMod q))
          (ArithmeticFunction.vonMangoldt_nonneg (n := n))
        rwa [one_mul] at h1)
      (by positivity)

theorem norm_logDeriv_zeta_two (t : ℝ) :
    ‖logDeriv riemannZeta (2 + t * I)‖ ≤ 0.66 := by
  have := norm_logDeriv_L_two (1 : DirichletCharacter ℂ 1) t
  rwa [TernaryGoldbach.Explicit.LFunction_one_mod_one] at this

private theorem re_inv_sub_half {σ t γ : ℝ} :
    ((1 : ℂ) / (((σ : ℂ) + (t : ℂ) * I) - ((1 / 2 : ℂ) + (γ : ℂ) * I))).re =
      (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - γ) ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.ofReal_im, zero_add, add_zero, Complex.div_ofNat_re,
    Complex.one_re, Complex.div_ofNat_im, Complex.one_im]
  ring

private theorem re_inv_half (γ : ℝ) :
    ((1 : ℂ) / ((1 / 2 : ℂ) + (γ : ℂ) * I)).re = (1 / 2) / (1 / 4 + γ ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
    sub_zero, Complex.add_im, Complex.div_ofNat_im, Complex.one_im, Complex.mul_im, zero_add, add_zero]
  ring

private theorem logDeriv_conj_comp {f : ℂ → ℂ} {g : ℂ → ℂ} {s : ℂ}
    (hfg : ∀ z, g (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hf : DifferentiableAt ℂ f s) :
    logDeriv g (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv f s) := by
  have hd : HasDerivAt g (starRingEnd ℂ (deriv f s)) (starRingEnd ℂ s) := by
    have h1 : ∀ w, g w = starRingEnd ℂ (f (starRingEnd ℂ w)) := fun w => by
      simpa using hfg (starRingEnd ℂ w)
    rw [show g = fun w => starRingEnd ℂ (f (starRingEnd ℂ w)) from funext h1]
    exact (hasDerivAt_conj_conj_iff.mpr (by simpa using hf.hasDerivAt))
  rw [logDeriv_apply, logDeriv_apply, hd.deriv, hfg s, map_div₀]

/-- Under GRH, exact Poisson-kernel fraction sum for primitive `χ` with `q ≥ 2`. -/
theorem hadamard_poisson_primitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q)
    (grh : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    (∃ (a : ℕ → ℂ),
      (∀ n, a n ∈ CriticalStripZerosL χ) ∧
      (∀ n, (a n).re = 1 / 2) ∧
      (∀ z, z ≠ 0 → {n | a n = z}.ncard =
        analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z) ∧
      (∀ R : ℝ, {n | ‖a n‖ ≤ R}.Finite) ∧
      (∀ σ t : ℝ, 1 < σ →
        Summable (fun n : ℕ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2)) ∧
        ∑' n : ℕ, (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2) =
          (logDeriv χ.LFunction (σ + t * I)).re + (1 / 2) * Real.log (q / π) +
            (1 / 2) * (LixiangAnalyticNumberTheory.AnalyticTools.Gamma.digamma (((σ : ℂ) + t * I + (parityExp χ : ℂ)) / 2)).re)) ∨
    (∃ (zs : List ℂ),
      (∀ z ∈ zs, z ∈ CriticalStripZerosL χ) ∧
      (∀ z ∈ zs, z.re = 1 / 2) ∧
      (∀ z, z ≠ 0 → List.count z zs =
        analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z) ∧
      (∀ σ t : ℝ, 1 < σ →
        (zs.map fun z => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - z.im) ^ 2)).sum =
          (logDeriv χ.LFunction (σ + t * I)).re + (1 / 2) * Real.log (q / π) +
            (1 / 2) * (LixiangAnalyticNumberTheory.AnalyticTools.Gamma.digamma (((σ : ℂ) + t * I + (parityExp χ : ℂ)) / 2)).re)) := by
  have hχ_ne : χ ≠ 1 := by
    intro h1; have hc : χ.conductor = 1 := h1 ▸ DirichletCharacter.conductor_one
    rw [DirichletCharacter.IsPrimitive, hc] at hχ; omega
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hfeq_ld : ∀ s : ℂ, DirichletCharacter.completedLFunction χ (1 - s) ≠ 0 →
      -(logDeriv (DirichletCharacter.completedLFunction χ) (1 - s)).re =
        Real.log q + (logDeriv (DirichletCharacter.completedLFunction χ) (starRingEnd ℂ s)).re := by
    intro s hne1
    have hdiff := differentiable_completedLFunction_of_ne_one hχ_ne
    have hdiff_s := differentiable_completedLFunction_of_ne_one
      (show star χ ≠ 1 from fun h => hχ_ne (by simpa using congrArg star h))
    have hroot0 : DirichletCharacter.rootNumber χ ≠ 0 := by
      have := DirichletCharacter.norm_rootNumber hχ; intro h; rw [h, norm_zero] at this; norm_num at this
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hne_s : DirichletCharacter.completedLFunction (star χ) s ≠ 0 := by
      intro h0
      apply hne1
      rw [completedLFunction_one_sub_primitive hχ s, h0, mul_zero]
    have hL : HasDerivAt (fun w => DirichletCharacter.completedLFunction χ (1 - w))
        (-(deriv (DirichletCharacter.completedLFunction χ) (1 - s))) s := by
      have h1 := ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s))
      exact ((hdiff (1 - s)).hasDerivAt.comp s h1).congr_deriv (by ring)
    have hR : HasDerivAt (fun w => (q : ℂ) ^ (w - 1 / 2) * DirichletCharacter.rootNumber χ *
          DirichletCharacter.completedLFunction (star χ) w)
        ((Complex.log (q : ℂ) * (q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ) *
          DirichletCharacter.completedLFunction (star χ) s +
          ((q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ) *
          deriv (DirichletCharacter.completedLFunction (star χ)) s) s := by
      have hcpow : HasDerivAt (fun w : ℂ => (q : ℂ) ^ (w - 1 / 2))
          (Complex.log (q : ℂ) * (q : ℂ) ^ (s - 1 / 2)) s := by
        have h1 := ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).const_cpow (Or.inl hq_ne)
        exact h1.congr_deriv (by dsimp only [id]; ring)
      exact (hcpow.mul_const _).mul (hdiff_s s).hasDerivAt
    have heq_fn : (fun w => DirichletCharacter.completedLFunction χ (1 - w)) =
        (fun w => (q : ℂ) ^ (w - 1 / 2) * DirichletCharacter.rootNumber χ *
          DirichletCharacter.completedLFunction (star χ) w) :=
      funext (completedLFunction_one_sub_primitive hχ)
    have hderiv_eq := hL.unique (heq_fn ▸ hR)
    have hld_eq : -logDeriv (DirichletCharacter.completedLFunction χ) (1 - s) =
        Complex.log (q : ℂ) + logDeriv (DirichletCharacter.completedLFunction (star χ)) s := by
      rw [logDeriv_apply, logDeriv_apply, ← neg_div, hderiv_eq,
        completedLFunction_one_sub_primitive hχ s]
      have hcp_ne : (q : ℂ) ^ (s - 1 / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)
      rw [show Complex.log (q : ℂ) * (q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
          DirichletCharacter.completedLFunction (star χ) s +
          (q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
          deriv (DirichletCharacter.completedLFunction (star χ)) s =
          (q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
          (Complex.log (q : ℂ) * DirichletCharacter.completedLFunction (star χ) s +
          deriv (DirichletCharacter.completedLFunction (star χ)) s) by ring]
      rw [mul_div_mul_left _ _ (mul_ne_zero hcp_ne hroot0), add_div, mul_div_cancel_right₀ _ hne_s]
    have hconj := logDeriv_conj_comp (completedLFunction_star_conj hχ_ne) (hdiff (starRingEnd ℂ s))
    have hconj' : logDeriv (DirichletCharacter.completedLFunction (star χ)) s =
        starRingEnd ℂ (logDeriv (DirichletCharacter.completedLFunction χ) (starRingEnd ℂ s)) := by
      simpa using hconj
    have hre := congrArg Complex.re hld_eq
    rw [Complex.neg_re, Complex.add_re, Complex.log_re, Complex.norm_natCast, hconj',
      Complex.conj_re] at hre
    exact hre
  have hL2_ne : DirichletCharacter.LFunction χ (2 : ℂ) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne) (by norm_num)
  have hG2_ne : DirichletCharacter.gammaFactor χ (2 : ℂ) ≠ 0 := by
    rw [gammaFactor_eq_pi_mul_Gamma]
    refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) ?_
    refine Complex.Gamma_ne_zero fun m hm => ?_
    have := congrArg Complex.re hm
    simp at this
    have hp : (0 : ℝ) ≤ (parityExp χ : ℝ) := Nat.cast_nonneg _
    have hm' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith
  have hLam2_ne : DirichletCharacter.completedLFunction χ (2 : ℂ) ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inr (by omega))] at hL2_ne
    exact (div_ne_zero_iff.mp hL2_ne).1
  have hLam_neg1_ne : DirichletCharacter.completedLFunction χ (-1 : ℂ) ≠ 0 := by
    have hstar2 : DirichletCharacter.completedLFunction (star χ) (2 : ℂ) ≠ 0 := by
      rw [show (2 : ℂ) = starRingEnd ℂ 2 by rw [map_ofNat], completedLFunction_star_conj hχ_ne]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hLam2_ne
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hroot0 : DirichletCharacter.rootNumber χ ≠ 0 := by
      have := DirichletCharacter.norm_rootNumber hχ; intro h; rw [h, norm_zero] at this; norm_num at this
    rw [show (-1 : ℂ) = 1 - (2 : ℂ) by norm_num, completedLFunction_one_sub_primitive hχ 2]
    exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)) hroot0) hstar2
  rcases hadamard_logDeriv_completedLFunction hχ hq with
    ⟨zs, _, B, hzs_mem, hzs_cnt, _, hld⟩ | ⟨a, _, B, ha_mem, ha_fin, ha_ncard, ha_sum, _, hld⟩
  · refine Or.inr ⟨zs, hzs_mem, fun z hz => grh z (hzs_mem z hz).1 (hzs_mem z hz).2.1 (hzs_mem z hz).2.2,
      hzs_cnt, fun σ t hσ => ?_⟩
    have hsym := hfeq_ld (2 : ℂ) (by simpa [show (1 : ℂ) - 2 = -1 by norm_num] using hLam_neg1_ne)
    rw [show (1 : ℂ) - 2 = -1 by norm_num, show starRingEnd ℂ (2 : ℂ) = 2 by rw [map_ofNat],
      logDeriv_apply, logDeriv_apply,
      hld (-1) (by norm_num) hLam_neg1_ne, hld 2 (by norm_num) hLam2_ne] at hsym
    have hre_sum : ∀ (l : List ℂ) (w : ℂ),
        ((l.map fun z => 1 / (w - z) + 1 / z).sum).re =
          (l.map fun z => (1 / (w - z)).re).sum + (l.map fun z => (1 / z).re).sum := by
      intro l w; induction l with
      | nil => simp
      | cons z l ih => simp only [List.map_cons, List.sum_cons, Complex.add_re, ih]; ring
    have hcancel : (zs.map fun z => (1 / ((-1 : ℂ) - z)).re).sum +
        (zs.map fun z => (1 / ((2 : ℂ) - z)).re).sum = 0 := by
      have : ∀ z ∈ zs, (1 / ((-1 : ℂ) - z)).re + (1 / ((2 : ℂ) - z)).re = 0 := by
        intro z hz
        have hzr : z.re = 1 / 2 := grh z (hzs_mem z hz).1 (hzs_mem z hz).2.1 (hzs_mem z hz).2.2
        have hzeq : z = (1 / 2 : ℂ) + (z.im : ℂ) * I := Complex.ext (by simp [hzr]) (by simp)
        rw [hzeq]
        have h1 := re_inv_sub_half (σ := -1) (t := 0) (γ := z.im)
        have h2 := re_inv_sub_half (σ := 2) (t := 0) (γ := z.im)
        simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
          Complex.ofReal_ofNat] at h1 h2
        rw [h1, h2]; ring
      have haux : ∀ l : List ℂ, (∀ z ∈ l, (1 / ((-1 : ℂ) - z)).re + (1 / ((2 : ℂ) - z)).re = 0) →
          (l.map fun z => (1 / ((-1 : ℂ) - z)).re).sum + (l.map fun z => (1 / ((2 : ℂ) - z)).re).sum = 0 := by
        intro l hl; induction l with
        | nil => simp
        | cons z l ih =>
          have hz := hl z List.mem_cons_self
          have hr := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
          simp only [List.map_cons, List.sum_cons]; linarith
      exact haux zs this
    have hB : B.re + (zs.map fun z => (1 / z).re).sum = -(1 / 2) * Real.log q := by
      rw [Complex.add_re, Complex.add_re, hre_sum zs, hre_sum zs] at hsym
      linarith
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs0 : s ≠ 0 := by intro h; rw [h] at hs_re; simp at hs_re; linarith
    have hLs : DirichletCharacter.LFunction χ s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne) (by rw [hs_re]; linarith)
    have hGs : DirichletCharacter.gammaFactor χ s ≠ 0 := by
      rw [gammaFactor_eq_pi_mul_Gamma]
      refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) ?_
      refine Complex.Gamma_ne_zero fun m hm => ?_
      have := congrArg Complex.re hm
      simp [hs_re] at this
      have hp : (0 : ℝ) ≤ (parityExp χ : ℝ) := Nat.cast_nonneg _
      have hm' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith
    have hLams : DirichletCharacter.completedLFunction χ s ≠ 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr (by omega))] at hLs
      exact (div_ne_zero_iff.mp hLs).1
    have h1 := logDeriv_completedLFunction_eq_add_gammaFactor χ hq (Or.inl hχ_ne) hLs hGs
    rw [logDeriv_apply, hld s hs0 hLams] at h1
    have hre1 := congrArg Complex.re h1
    rw [Complex.add_re, hre_sum, Complex.add_re, Complex.add_re, Complex.mul_re, Complex.mul_re] at hre1
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_ofNat_im, Complex.one_im, Complex.neg_im, mul_zero,
      sub_zero, zero_mul] at hre1
    have heq_sum : (zs.map fun z => (1 / (s - z)).re).sum =
        (zs.map fun z => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - z.im) ^ 2)).sum := by
      congr 1; apply List.map_congr_left
      intro z hz
      have hzr : z.re = 1 / 2 := grh z (hzs_mem z hz).1 (hzs_mem z hz).2.1 (hzs_mem z hz).2.2
      have hzeq : z = (1 / 2 : ℂ) + (z.im : ℂ) * I := Complex.ext (by simp [hzr]) (by simp)
      conv_lhs => rw [hzeq]
      dsimp only [s]; exact re_inv_sub_half
    rw [← heq_sum, Real.log_div hq_pos.ne' Real.pi_pos.ne']
    linarith
  · have ha_re : ∀ n, (a n).re = 1 / 2 := fun n =>
      grh (a n) (ha_mem n).1 (ha_mem n).2.1 (ha_mem n).2.2
    have ha_eq : ∀ n, a n = (1 / 2 : ℂ) + ((a n).im : ℂ) * I := fun n =>
      Complex.ext (by simp [ha_re n]) (by simp)
    have hsum_inv_a : Summable (fun n : ℕ => (1 / a n).re) := by
      have : (fun n : ℕ => (1 / a n).re) = fun n => (1 / 2 : ℝ) * ‖a n‖ ^ (-2 : ℝ) := by
        ext n
        conv_lhs => rw [ha_eq n]
        rw [re_inv_half, Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [ha_re n]; ring
      rw [this]; exact ha_sum.mul_left _
    have hsum_sub : ∀ σ t : ℝ, σ ≠ 1 / 2 →
        Summable (fun n : ℕ => (1 / (((σ : ℂ) + (t : ℂ) * I) - a n)).re) := by
      intro σ t hσ
      have hδ : 0 < (σ - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hσ)
      let C : ℝ := |σ - 1 / 2| * max (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) 2
      refine Summable.of_norm_bounded (ha_sum.mul_left C) fun n => ?_
      conv_lhs => rw [ha_eq n]
      rw [re_inv_sub_half, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : 0 < (σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2)]
      have hnorm : ‖a n‖ ^ 2 = 1 / 4 + (a n).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [ha_re n]; ring
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat, hnorm]
      have hlo : (1 / 4 + (a n).im ^ 2) ≤ max (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) 2 *
          ((σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2) := by
        have htri : (a n).im ^ 2 ≤ 2 * (t - (a n).im) ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg ((a n).im - 2 * t)]
        have h1 : 1 / 4 + 2 * t ^ 2 ≤ (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) * (σ - 1 / 2) ^ 2 := by
          rw [mul_assoc, mul_comm (1 / 4 + 2 * t ^ 2), ← mul_assoc, one_div_mul_cancel hδ.ne', one_mul]
        have hM1 := le_max_left (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) 2
        have hM2 := le_max_right (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) 2
        nlinarith [sq_nonneg (t - (a n).im)]
      have hpos1 : 0 < 1 / 4 + (a n).im ^ 2 := by positivity
      have hpos2 : 0 < (σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2 := by positivity
      calc |σ - 1 / 2| / ((σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2)
          ≤ |σ - 1 / 2| * (max (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) 2 / (1 / 4 + (a n).im ^ 2)) := by
            rw [mul_div_assoc', div_le_div_iff₀ hpos2 hpos1, mul_assoc]
            exact mul_le_mul_of_nonneg_left hlo (abs_nonneg _)
        _ = C * (1 / 4 + (a n).im ^ 2)⁻¹ := by dsimp [C]; ring
    have hsplit : ∀ σ t : ℝ, σ ≠ 1 / 2 →
        (∑' n : ℕ, (1 / (((σ : ℂ) + (t : ℂ) * I) - a n) + 1 / a n)).re =
          ∑' n : ℕ, (1 / (((σ : ℂ) + (t : ℂ) * I) - a n)).re + ∑' n : ℕ, (1 / a n).re := by
      intro σ t hσ
      have h1 := hsum_sub σ t hσ
      have h2 := hsum_inv_a
      have hsum_c : Summable (fun n : ℕ => 1 / (((σ : ℂ) + (t : ℂ) * I) - a n) + 1 / a n) := by
        let w : ℂ := (σ : ℂ) + (t : ℂ) * I
        refine Summable.of_norm_bounded (ha_sum.mul_left (2 * ‖w‖ * max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4)) ?_
        -- Actually use norm bound on w / (a_n * (w - a_n))!
        intro n
        have han0 : a n ≠ 0 := by intro h; have h' := ha_re n; rw [h] at h'; norm_num at h'
        have hwn0 : w - a n ≠ 0 := by
          intro h; have := congrArg Complex.re h
          simp [w, ha_re n] at this; exact hσ (by linarith)
        have heq : 1 / (w - a n) + 1 / a n = w / (a n * (w - a n)) := by field_simp [han0, hwn0]; ring
        rw [heq, norm_div, norm_mul]
        have hnorm_a : ‖a n‖ ^ 2 = 1 / 4 + (a n).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [ha_re n]; ring
        have hnorm_w : ‖w - a n‖ ^ 2 = (σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w, ha_re n]; ring
        have hδ : 0 < (σ - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hσ)
        have htri : (a n).im ^ 2 ≤ 2 * (t - (a n).im) ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg ((a n).im - 2 * t), sq_nonneg (t - (a n).im)]
        have hratio : ‖a n‖ ^ 2 ≤ max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4 * ‖w - a n‖ ^ 2 := by
          rw [hnorm_a, hnorm_w]
          have h1 : 1 / 4 + 2 * t ^ 2 ≤ (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) * (σ - 1 / 2) ^ 2 := by
            rw [mul_assoc, mul_comm (1 / 4 + 2 * t ^ 2), ← mul_assoc, one_div_mul_cancel hδ.ne', one_mul]
          have hM1 := le_max_left (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4
          have hM2 := le_max_right (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4
          nlinarith [sq_nonneg (t - (a n).im)]
        have hle_norm : ‖a n‖ ≤ Real.sqrt (max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4) * ‖w - a n‖ := by
          rw [← Real.sqrt_sq (norm_nonneg (a n)), ← Real.sqrt_sq (norm_nonneg (w - a n)),
            ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt hratio
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]
        have hpos_a : 0 < ‖a n‖ := norm_pos_iff.mpr han0
        have hpos_w : 0 < ‖w - a n‖ := norm_pos_iff.mpr hwn0
        have hM_nn : 0 ≤ max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4 := by positivity
        have hsqM : Real.sqrt (max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4) ≤
            2 * max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4 := by
          have hge1 : 1 ≤ max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4 :=
            (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_right _ _)
          nlinarith [Real.sq_sqrt hM_nn, Real.sqrt_nonneg (max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4)]
        calc ‖w‖ / (‖a n‖ * ‖w - a n‖)
            ≤ ‖w‖ * (Real.sqrt (max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4) / ‖a n‖ ^ 2) := by
              rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hpos_a hpos_w) (sq_pos_of_pos hpos_a)]
              have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_norm hpos_a.le) (norm_nonneg w)
              linarith
          _ ≤ 2 * ‖w‖ * max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4 * (‖a n‖ ^ 2)⁻¹ := by
              rw [div_eq_mul_inv]
              have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqM (norm_nonneg w)) (inv_nonneg.mpr (sq_nonneg ‖a n‖))
              linarith
      have hmap_re := (hsum_c.hasSum.map Complex.reCLM Complex.continuous_re).tsum_eq
      simp only [Function.comp_def, Complex.reCLM_apply] at hmap_re
      rw [← hmap_re]
      simp_rw [Complex.add_re]
      exact h1.tsum_add h2
    have hsym := hfeq_ld (2 : ℂ) (by simpa [show (1 : ℂ) - 2 = -1 by norm_num] using hLam_neg1_ne)
    rw [show (1 : ℂ) - 2 = -1 by norm_num, show starRingEnd ℂ (2 : ℂ) = 2 by rw [map_ofNat],
      logDeriv_apply, logDeriv_apply,
      hld (-1) (by norm_num) hLam_neg1_ne, hld 2 (by norm_num) hLam2_ne,
      Complex.add_re, Complex.add_re] at hsym
    have hs1 := hsplit (-1) 0 (by norm_num)
    have hs2 := hsplit 2 0 (by norm_num)
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.ofReal_ofNat] at hs1 hs2
    rw [hs1, hs2] at hsym
    have hcancel : (∑' n : ℕ, (1 / ((-1 : ℂ) - a n)).re) +
        (∑' n : ℕ, (1 / ((2 : ℂ) - a n)).re) = 0 := by
      have hsm1 : Summable fun n : ℕ => (1 / ((-1 : ℂ) - a n)).re := by simpa using hsum_sub (-1) 0 (by norm_num)
      have hsm2 : Summable fun n : ℕ => (1 / ((2 : ℂ) - a n)).re := by simpa using hsum_sub 2 0 (by norm_num)
      rw [← hsm1.tsum_add hsm2]
      convert tsum_zero with n
      conv_lhs => rw [ha_eq n]
      have h1 := re_inv_sub_half (σ := -1) (t := 0) (γ := (a n).im)
      have h2 := re_inv_sub_half (σ := 2) (t := 0) (γ := (a n).im)
      simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.ofReal_ofNat] at h1 h2
      rw [h1, h2]; ring
    have hB : B.re + ∑' n : ℕ, (1 / a n).re = -(1 / 2) * Real.log q := by linarith
    refine Or.inl ⟨a, ha_mem, ha_re, ha_ncard, ha_fin, fun σ t hσ => ?_⟩
    have hne : σ ≠ 1 / 2 := by linarith
    have heq_fn : (fun n : ℕ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2)) =
        fun n => (1 / (((σ : ℂ) + (t : ℂ) * I) - a n)).re := by
      ext n; conv_rhs => rw [ha_eq n]
      exact (re_inv_sub_half (σ := σ) (t := t) (γ := (a n).im)).symm
    refine ⟨heq_fn ▸ hsum_sub σ t hne, ?_⟩
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs0 : s ≠ 0 := by intro h; rw [h] at hs_re; simp at hs_re; linarith
    have hLs : DirichletCharacter.LFunction χ s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne) (by rw [hs_re]; linarith)
    have hGs : DirichletCharacter.gammaFactor χ s ≠ 0 := by
      rw [gammaFactor_eq_pi_mul_Gamma]
      refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) ?_
      refine Complex.Gamma_ne_zero fun m hm => ?_
      have := congrArg Complex.re hm
      simp [hs_re] at this
      have hp : (0 : ℝ) ≤ (parityExp χ : ℝ) := Nat.cast_nonneg _
      have hm' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith
    have hLams : DirichletCharacter.completedLFunction χ s ≠ 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr (by omega))] at hLs
      exact (div_ne_zero_iff.mp hLs).1
    have h1 := logDeriv_completedLFunction_eq_add_gammaFactor χ hq (Or.inl hχ_ne) hLs hGs
    rw [logDeriv_apply, hld s hs0 hLams] at h1
    have hre1 := congrArg Complex.re h1
    rw [Complex.add_re, hsplit σ t hne, Complex.add_re, Complex.add_re, Complex.mul_re, Complex.mul_re] at hre1
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_ofNat_im, Complex.one_im, Complex.neg_im, mul_zero,
      sub_zero, zero_mul] at hre1
    rw [heq_fn, Real.log_div hq_pos.ne' Real.pi_pos.ne']
    linarith

/-- Under RH, exact Poisson-kernel fraction sum for `riemannZeta`. -/
theorem hadamard_poisson_zeta (rh : RiemannHypothesis) :
    ∃ (a : ℕ → ℂ),
      (∀ n, a n ∈ CriticalStripZeros) ∧
      (∀ n, (a n).re = 1 / 2) ∧
      (∀ ρ ∈ CriticalStripZeros, {n | a n = ρ}.ncard = analyticOrderNatAt riemannZeta ρ) ∧
      (∀ R : ℝ, {n | ‖a n‖ ≤ R}.Finite) ∧
      (∀ σ t : ℝ, 1 < σ →
        Summable (fun n : ℕ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2)) ∧
        ∑' n : ℕ, (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2) =
          (logDeriv riemannZeta (σ + t * I)).re - (1 / 2) * Real.log π +
            (1 / (((σ : ℂ) + t * I) - 1)).re +
            (1 / 2) * (LixiangAnalyticNumberTheory.AnalyticTools.Gamma.digamma (((σ : ℂ) + t * I) / 2 + 1)).re) := by
  obtain ⟨a, B, ha_mem, ha_fin, ha_card, ha_sum, _, hxi_ld⟩ := exists_hadamard_factorization_xi
  have ha_re : ∀ n, (a n).re = 1 / 2 := fun n => by
    have ⟨hz, h0, h1⟩ := ha_mem n
    refine rh (a n) hz ?_ (by intro he; rw [he] at h1; norm_num at h1)
    rintro ⟨k, hk⟩
    rw [hk] at h0; push_cast at h0; norm_num at h0; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha_eq : ∀ n, a n = (1 / 2 : ℂ) + ((a n).im : ℂ) * I := fun n =>
    Complex.ext (by simp [ha_re n]) (by simp)
  have hsum_inv_a : Summable (fun n : ℕ => (1 / a n).re) := by
    have : (fun n : ℕ => (1 / a n).re) = fun n => (1 / 2 : ℝ) * ‖a n‖ ^ (-2 : ℝ) := by
      ext n
      conv_lhs => rw [ha_eq n]
      rw [re_inv_half, Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [ha_re n]; ring
    rw [this]; exact ha_sum.mul_left _
  have hsum_sub : ∀ σ t : ℝ, σ ≠ 1 / 2 →
      Summable (fun n : ℕ => (1 / (((σ : ℂ) + (t : ℂ) * I) - a n)).re) := by
    intro σ t hσ
    have hδ : 0 < (σ - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hσ)
    let C : ℝ := |σ - 1 / 2| * max (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) 2
    refine Summable.of_norm_bounded (ha_sum.mul_left C) fun n => ?_
    have hre' : (1 / (((σ : ℂ) + (t : ℂ) * I) - a n)).re =
        (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2) := by
      conv_lhs => rw [ha_eq n]
      exact re_inv_sub_half
    rw [hre', Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < (σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2)]
    have hnorm : ‖a n‖ ^ 2 = 1 / 4 + (a n).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [ha_re n]; ring
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat, hnorm]
    have hlo : (1 / 4 + (a n).im ^ 2) ≤ max (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) 2 *
        ((σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2) := by
      have htri : (a n).im ^ 2 ≤ 2 * (t - (a n).im) ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg ((a n).im - 2 * t)]
      have h1 : 1 / 4 + 2 * t ^ 2 ≤ (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) * (σ - 1 / 2) ^ 2 := by
        rw [mul_assoc, mul_comm (1 / 4 + 2 * t ^ 2), ← mul_assoc, one_div_mul_cancel hδ.ne', one_mul]
      have hM1 := le_max_left (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) 2
      have hM2 := le_max_right (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) 2
      nlinarith [sq_nonneg (t - (a n).im)]
    calc |σ - 1 / 2| / ((σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2)
        ≤ |σ - 1 / 2| * (max (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) 2 / (1 / 4 + (a n).im ^ 2)) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
          exact mul_le_mul_of_nonneg_left hlo (abs_nonneg _)
      _ = C * (1 / 4 + (a n).im ^ 2)⁻¹ := by dsimp [C]; ring
  have hsplit : ∀ σ t : ℝ, σ ≠ 1 / 2 →
      (∑' n : ℕ, (1 / (((σ : ℂ) + (t : ℂ) * I) - a n) + 1 / a n)).re =
        ∑' n : ℕ, (1 / (((σ : ℂ) + (t : ℂ) * I) - a n)).re + ∑' n : ℕ, (1 / a n).re := by
    intro σ t hσ
    let w : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hsum_c : Summable (fun n : ℕ => 1 / (w - a n) + 1 / a n) := by
      refine Summable.of_norm_bounded
        (ha_sum.mul_left (2 * ‖w‖ * max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4)) fun n => ?_
      have han0 : a n ≠ 0 := by intro h; have h' := ha_re n; rw [h] at h'; norm_num at h'
      have hwn0 : w - a n ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp [w, ha_re n] at this; exact hσ (by linarith)
      have heq : 1 / (w - a n) + 1 / a n = w / (a n * (w - a n)) := by field_simp [han0, hwn0]; ring
      rw [heq, norm_div, norm_mul]
      have hnorm_a : ‖a n‖ ^ 2 = 1 / 4 + (a n).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [ha_re n]; ring
      have hnorm_w : ‖w - a n‖ ^ 2 = (σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w, ha_re n]; ring
      have hδ : 0 < (σ - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hσ)
      have htri : (a n).im ^ 2 ≤ 2 * (t - (a n).im) ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg ((a n).im - 2 * t), sq_nonneg (t - (a n).im)]
      have hratio : ‖a n‖ ^ 2 ≤ max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4 * ‖w - a n‖ ^ 2 := by
        rw [hnorm_a, hnorm_w]
        have h1 : 1 / 4 + 2 * t ^ 2 ≤ (1 / (σ - 1 / 2) ^ 2 * (1 / 4 + 2 * t ^ 2)) * (σ - 1 / 2) ^ 2 := by
          rw [mul_assoc, mul_comm (1 / 4 + 2 * t ^ 2), ← mul_assoc, one_div_mul_cancel hδ.ne', one_mul]
        have hM1 := le_max_left (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4
        have hM2 := le_max_right (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4
        nlinarith [sq_nonneg (t - (a n).im)]
      have hle_norm : ‖a n‖ ≤ Real.sqrt (max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4) * ‖w - a n‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (a n)), ← Real.sqrt_sq (norm_nonneg (w - a n)),
          ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hratio
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]
      have hpos_a : 0 < ‖a n‖ := norm_pos_iff.mpr han0
      have hpos_w : 0 < ‖w - a n‖ := norm_pos_iff.mpr hwn0
      have hM_nn : 0 ≤ max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4 := by positivity
      have hsqM : Real.sqrt (max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4) ≤
          2 * max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4 := by
        have hge1 : 1 ≤ max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4 :=
          (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_right _ _)
        nlinarith [Real.sq_sqrt hM_nn, Real.sqrt_nonneg (max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4)]
      calc ‖w‖ / (‖a n‖ * ‖w - a n‖)
          ≤ ‖w‖ * (Real.sqrt (max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4) / ‖a n‖ ^ 2) := by
            rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hpos_a hpos_w) (sq_pos_of_pos hpos_a)]
            have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_norm hpos_a.le) (norm_nonneg w)
            linarith
        _ ≤ 2 * ‖w‖ * max (2 * (1 / (σ - 1 / 2) ^ 2) * (1 / 4 + 2 * t ^ 2)) 4 * (‖a n‖ ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]
            have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqM (norm_nonneg w)) (inv_nonneg.mpr (sq_nonneg ‖a n‖))
            linarith
    have hmap_re := (hsum_c.hasSum.map Complex.reCLM Complex.continuous_re).tsum_eq
    simp only [Function.comp_def, Complex.reCLM_apply] at hmap_re
    rw [← hmap_re]
    simp_rw [Complex.add_re]
    exact (hsum_sub σ t hσ).tsum_add hsum_inv_a
  have hxi2_ne : xi 2 ≠ 0 := by
    rw [xi_eq_formula (fun m hm => by have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) (by norm_num))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))))
      (Complex.Gamma_ne_zero (fun m hm => by have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])))
      (LixiangAnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have hxi_neg1_ne : xi (-1) ≠ 0 := by
    rw [show (-1 : ℂ) = 1 - 2 by norm_num, xi_one_sub]; exact hxi2_ne
  have hsym : -(deriv xi (-1) / xi (-1)).re = (deriv xi 2 / xi 2).re := by
    have hL : HasDerivAt (fun w => xi (1 - w)) (-(deriv xi (-1))) 2 := by
      have h1 := ((hasDerivAt_const (2 : ℂ) (1 : ℂ)).sub (hasDerivAt_id 2))
      have hd := (differentiable_xi (1 - 2)).hasDerivAt.comp 2 h1
      have h12 : (1 : ℂ) - 2 = -1 := by norm_num
      rw [h12] at hd
      exact hd.congr_deriv (by ring)
    have heq : deriv xi (-1) = -deriv xi 2 := by
      have h2 := (differentiable_xi 2).hasDerivAt
      have heq_f : (fun w => xi (1 - w)) = xi := funext xi_one_sub
      have h2' : HasDerivAt (fun w => xi (1 - w)) (deriv xi 2) 2 := heq_f.symm ▸ h2
      have huniq := hL.unique h2'
      linear_combination -huniq
    rw [heq, show (-1 : ℂ) = 1 - 2 by norm_num, xi_one_sub, neg_div, Complex.neg_re, neg_neg]
  rw [hxi_ld (-1) (by norm_num) hxi_neg1_ne, hxi_ld 2 (by norm_num) hxi2_ne,
    Complex.add_re, Complex.add_re] at hsym
  have hs1 := hsplit (-1) 0 (by norm_num)
  have hs2 := hsplit 2 0 (by norm_num)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
    Complex.ofReal_ofNat] at hs1 hs2
  rw [hs1, hs2] at hsym
  have hcancel : (∑' n : ℕ, (1 / ((-1 : ℂ) - a n)).re) + (∑' n : ℕ, (1 / ((2 : ℂ) - a n)).re) = 0 := by
    have hsm1 : Summable fun n : ℕ => (1 / ((-1 : ℂ) - a n)).re := by simpa using hsum_sub (-1) 0 (by norm_num)
    have hsm2 : Summable fun n : ℕ => (1 / ((2 : ℂ) - a n)).re := by simpa using hsum_sub 2 0 (by norm_num)
    rw [← hsm1.tsum_add hsm2]
    convert tsum_zero with n
    conv_lhs => rw [ha_eq n]
    have h1 := re_inv_sub_half (σ := -1) (t := 0) (γ := (a n).im)
    have h2 := re_inv_sub_half (σ := 2) (t := 0) (γ := (a n).im)
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.ofReal_ofNat] at h1 h2
    rw [h1, h2]; ring
  have hB : B.re + ∑' n : ℕ, (1 / a n).re = 0 := by linarith
  refine ⟨a, ha_mem, ha_re, ha_card, ha_fin, fun σ t hσ => ?_⟩
  have hne : σ ≠ 1 / 2 := by linarith
  have heq_fn : (fun n : ℕ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - (a n).im) ^ 2)) =
      fun n => (1 / (((σ : ℂ) + (t : ℂ) * I) - a n)).re := by
    ext n; conv_rhs => rw [ha_eq n]
    exact (re_inv_sub_half (σ := σ) (t := t) (γ := (a n).im)).symm
  refine ⟨heq_fn ▸ hsum_sub σ t hne, ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs1_ne : s ≠ 1 := by intro h; rw [h] at hs_re; simp at hs_re; linarith
  have hzs : riemannZeta s ≠ 0 := LixiangAnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by rwa [hs_re])
  have hpf := logDeriv_riemannZeta_eq_partial_fractions_of_xi hxi_ld
    (fun m hm => by have := congrArg Complex.re hm; simp [hs_re] at this; linarith [Nat.cast_nonneg (α := ℝ) m])
    hs1_ne hzs
  have hre := congrArg Complex.re hpf
  rw [Complex.add_re, hsplit σ t hne, Complex.sub_re, Complex.sub_re, Complex.add_re,
    Complex.mul_re, Complex.mul_re] at hre
  simp only [Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofNat_im, Complex.one_im, mul_zero, sub_zero] at hre
  rw [heq_fn, logDeriv_apply]
  linarith


end A002145Poisson

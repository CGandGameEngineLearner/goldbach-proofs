import Mathlib

open Filter

theorem Conjectures.Bsd.ClosureHwGearChargeChoose : (∀ (r c : ℝ), 0 < r → c < r → ∃ (m v g δ : ℝ), 1 ≤ m ∧ 0 < g ∧ 0 < δ ∧ m * r * (Real.exp (2 / m) - 1) - 4 * g < -2 * c ∧ ∀ (k : ℝ), |k| < δ → g * k ^ 2 ≤ (r - m * Real.exp (-v / 2)) * (k ^ 2 / (Real.exp (r / m) + k ^ 2))) := by
  intro r c hr hc
  let g := (3 * r + max c 0) / 4
  have hg : 0 < g := by unfold g; positivity
  have hgr : g < r := by
    have := max_lt hc hr
    unfold g
    linarith
  have hgc : 2 * r * 1 - 4 * g < -2 * c := by
    unfold g
    linarith [le_max_left c (0 : ℝ)]
  have hd : Filter.Tendsto (fun t : ℝ => t⁻¹ * (Real.exp t - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa only [zero_add, Real.exp_zero, smul_eq_mul] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  have h₁ := (((hd.const_mul (2 * r)).sub_const (4 * g))).eventually
    (gt_mem_nhds hgc)
  have h₂ : Continuous (fun t : ℝ => g * (Real.exp (r * t / 2) + t ^ 2) + t) := by
    fun_prop
  have h₃ := (h₂.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto.eventually
    (gt_mem_nhds (show g * (Real.exp (r * 0 / 2) + 0 ^ 2) + 0 < r by simpa using hgr))
  have pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  have small : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < 2 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 2 by norm_num))
  obtain ⟨t, ht, ht2, hfirst, hsecond⟩ :=
    (pos.and (small.and (h₁.and h₃))).exists
  change 0 < t at ht
  change t < 2 at ht2
  change 2 * r * (t⁻¹ * (Real.exp t - 1)) - 4 * g < -2 * c at hfirst
  change g * (Real.exp (r * t / 2) + t ^ 2) + t < r at hsecond
  let m := 2 / t
  have hm : 0 < m := by unfold m; positivity
  refine ⟨m, -2 * Real.log (t / m), g, t, (one_le_div ht).mpr ht2.le, hg, ht, ?_, ?_⟩
  · rw [show 2 / m = t by unfold m; field_simp]
    unfold m
    convert hfirst using 1
    ring
  · intro k hk
    rw [show -(-2 * Real.log (t / m)) / 2 = Real.log (t / m) by ring,
      Real.exp_log (by positivity), show m * (t / m) = t by field_simp,
      show r / m = r * t / 2 by unfold m; field_simp, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    have hsq : k ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs k, abs_nonneg k]
    have hb : g * (Real.exp (r * t / 2) + k ^ 2) ≤ r - t := by
      nlinarith [mul_le_mul_of_nonneg_left hsq hg.le]
    convert mul_le_mul_of_nonneg_right hb (sq_nonneg k) using 1
    ring

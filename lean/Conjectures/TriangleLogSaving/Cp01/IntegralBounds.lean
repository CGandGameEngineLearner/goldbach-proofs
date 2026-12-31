import Mathlib

namespace Conjectures.TriangleLogSaving.Cp01

/-- Degree-5 Taylor polynomial of `Real.log (1 + t)`. -/
noncomputable def logT5 (t : ℝ) : ℝ :=
  t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5

/-- Degree-7 odd Taylor polynomial of `Real.log ((1 + s) / (1 - s))`. -/
noncomputable def logOdd7 (s : ℝ) : ℝ :=
  2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7)

/-- Exact integrand for the first piece of `K_const / 2` on `[1/5, 1/4]`. -/
noncomputable def I1_fn (a : ℝ) : ℝ :=
  (-Real.log a - Real.log (2 - 3 * a)) / (a * (1 - a))

/-- Exact integrand for the second piece of `K_const / 2` on `[1/4, 1/3]`. -/
noncomputable def I2_fn (a : ℝ) : ℝ :=
  (2 * Real.log (1 - 2 * a) - 2 * Real.log a - Real.log (2 - 3 * a)) / (a * (1 - a))

/-- Exact asymptotic constant for `K n / (n / (4 * log n))`. -/
noncomputable def K_const : ℝ :=
  2 * (∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), I1_fn a) +
  2 * (∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), I2_fn a)

private lemma continuous_logT5 : Continuous logT5 := by
  unfold logT5
  exact ((((continuous_id.sub ((continuous_pow 2).div_const 2)).add
    ((continuous_pow 3).div_const 3)).sub ((continuous_pow 4).div_const 4)).add
    ((continuous_pow 5).div_const 5))

private lemma continuous_logOdd7 : Continuous logOdd7 := by
  unfold logOdd7
  exact continuous_const.mul (((continuous_id.add ((continuous_pow 3).div_const 3)).add
    ((continuous_pow 5).div_const 5)).add ((continuous_pow 7).div_const 7))

private lemma hasDerivAt_log_one_add_sub_logT5 {t : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt (fun x => Real.log (1 + x) - logT5 x) (-(t ^ 5) / (1 + t)) t := by
  have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
    have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    simpa [one_div] using hlin.log ht.ne'
  have h2 : HasDerivAt logT5 (1 - t + t ^ 2 - t ^ 3 + t ^ 4) t := by
    unfold logT5
    have d1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have d2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have d3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
    have d4 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t := by
      simpa using (hasDerivAt_pow 4 t).div_const (4 : ℝ)
    have d5 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (t ^ 4) t := by
      simpa using (hasDerivAt_pow 5 t).div_const (5 : ℝ)
    exact (((d1.fun_sub d2).fun_add d3).fun_sub d4).fun_add d5
  have hsub := h1.fun_sub h2
  convert hsub using 1
  field_simp [ht.ne']
  ring

private lemma abs_log_one_add_sub_logT5_le {t r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : |t| ≤ r) :
    |Real.log (1 + t) - logT5 t| ≤ r ^ 6 / (6 * (1 - r)) := by
  have hrem_pos : 0 < 1 - r := by linarith
  have hhi_cont : Continuous (fun x : ℝ => x ^ 6 / (6 * (1 - r))) :=
    (continuous_pow 6).div_const (6 * (1 - r))
  have hhi_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 6 / (6 * (1 - r))) (x ^ 5 / (1 - r)) x := by
    intro x
    have h := (hasDerivAt_pow 6 x).div_const (6 * (1 - r))
    convert h using 1; field_simp [hrem_pos.ne']; ring
  have hbound_pos : ∀ u : ℝ, 0 ≤ u → u ≤ r →
      |Real.log (1 + u) - logT5 u| ≤ u ^ 6 / (6 * (1 - r)) := by
    intro u hu0 hur
    let g : ℝ → ℝ := fun x => Real.log (1 + x) - logT5 x
    have h1x_cont : Continuous (fun x : ℝ => 1 + x) := continuous_const.add continuous_id
    have hg_cont : ContinuousOn g (Set.Icc 0 r) := by
      refine ContinuousOn.sub ?_ continuous_logT5.continuousOn
      exact h1x_cont.continuousOn.log fun x hx => by dsimp; linarith [hx.1]
    have hhi_mono : MonotoneOn (fun x => x ^ 6 / (6 * (1 - r)) - g x) (Set.Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (hhi_cont.continuousOn.sub hg_cont) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        have hpos : 0 < 1 + x := by linarith [hx.1]
        exact ((hhi_deriv x).fun_sub (hasDerivAt_log_one_add_sub_logT5 hpos)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hpos : 0 < 1 + x := by linarith [hx.1]
        rw [((hhi_deriv x).fun_sub (hasDerivAt_log_one_add_sub_logT5 hpos)).deriv, neg_div]
        have hx5 : 0 ≤ x ^ 5 := pow_nonneg hx.1.le 5
        have h1 : 0 ≤ x ^ 5 / (1 - r) := div_nonneg hx5 hrem_pos.le
        have h2 : 0 ≤ x ^ 5 / (1 + x) := div_nonneg hx5 hpos.le
        linarith
    have hlo_mono : MonotoneOn (fun x => g x + x ^ 6 / (6 * (1 - r))) (Set.Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (hg_cont.add hhi_cont.continuousOn) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        have hpos : 0 < 1 + x := by linarith [hx.1]
        exact ((hasDerivAt_log_one_add_sub_logT5 hpos).fun_add (hhi_deriv x)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hpos : 0 < 1 + x := by linarith [hx.1]
        rw [((hasDerivAt_log_one_add_sub_logT5 hpos).fun_add (hhi_deriv x)).deriv, neg_div]
        have hx5 : 0 ≤ x ^ 5 := pow_nonneg hx.1.le 5
        have hle : x ^ 5 / (1 + x) ≤ x ^ 5 / (1 - r) :=
          div_le_div_of_nonneg_left hx5 hrem_pos (by linarith [hx.1])
        linarith
    have hg0 : g 0 = 0 := by simp [g, logT5]
    have h1 := hhi_mono ⟨le_rfl, hr0⟩ ⟨hu0, hur⟩ hu0
    have h2 := hlo_mono ⟨le_rfl, hr0⟩ ⟨hu0, hur⟩ hu0
    simp only [hg0, zero_pow (by norm_num : 6 ≠ 0), zero_div, sub_zero, add_zero] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound_neg : ∀ u : ℝ, 0 ≤ u → u ≤ r →
      |Real.log (1 - u) - logT5 (-u)| ≤ u ^ 6 / (6 * (1 - r)) := by
    intro u hu0 hur
    let g : ℝ → ℝ := fun x => Real.log (1 - x) - logT5 (-x)
    have hdg : ∀ x : ℝ, x ≤ r → HasDerivAt g (-(x ^ 5) / (1 - x)) x := by
      intro x hxr
      have hpos : 0 < 1 + (-x) := by linarith
      have hc := (hasDerivAt_log_one_add_sub_logT5 hpos).comp x (hasDerivAt_neg x)
      convert hc using 1
      · funext y; simp [g, sub_eq_add_neg]
      · ring
    have h1mx_cont : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
    have hg_cont : ContinuousOn g (Set.Icc 0 r) := by
      refine ContinuousOn.sub ?_ (continuous_logT5.comp continuous_neg).continuousOn
      exact h1mx_cont.continuousOn.log fun x hx => by dsimp; linarith [hx.2]
    have hhi_mono : MonotoneOn (fun x => x ^ 6 / (6 * (1 - r)) - g x) (Set.Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (hhi_cont.continuousOn.sub hg_cont) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact ((hhi_deriv x).fun_sub (hdg x hx.2.le)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hpos : 0 < 1 - x := by linarith [hx.2]
        rw [((hhi_deriv x).fun_sub (hdg x hx.2.le)).deriv, neg_div]
        have hx5 : 0 ≤ x ^ 5 := pow_nonneg hx.1.le 5
        have h1 : 0 ≤ x ^ 5 / (1 - r) := div_nonneg hx5 hrem_pos.le
        have h2 : 0 ≤ x ^ 5 / (1 - x) := div_nonneg hx5 hpos.le
        linarith
    have hlo_mono : MonotoneOn (fun x => g x + x ^ 6 / (6 * (1 - r))) (Set.Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (hg_cont.add hhi_cont.continuousOn) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact ((hdg x hx.2.le).fun_add (hhi_deriv x)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hpos : 0 < 1 - x := by linarith [hx.2]
        rw [((hdg x hx.2.le).fun_add (hhi_deriv x)).deriv, neg_div]
        have hx5 : 0 ≤ x ^ 5 := pow_nonneg hx.1.le 5
        have hle : x ^ 5 / (1 - x) ≤ x ^ 5 / (1 - r) :=
          div_le_div_of_nonneg_left hx5 hrem_pos (by linarith [hx.2])
        linarith
    have hg0 : g 0 = 0 := by simp [g, logT5]
    have h1 := hhi_mono ⟨le_rfl, hr0⟩ ⟨hu0, hur⟩ hu0
    have h2 := hlo_mono ⟨le_rfl, hr0⟩ ⟨hu0, hur⟩ hu0
    simp only [hg0, zero_pow (by norm_num : 6 ≠ 0), zero_div, sub_zero, add_zero] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases ht0 : 0 ≤ t
  · have htr : t ≤ r := by rwa [abs_of_nonneg ht0] at ht
    exact (hbound_pos t ht0 htr).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0 htr 6) (by positivity))
  · have ht0' : t < 0 := lt_of_not_ge ht0
    have hu0 : 0 ≤ -t := by linarith
    have hur : -t ≤ r := by rwa [abs_of_neg ht0'] at ht
    have h := hbound_neg (-t) hu0 hur
    rw [sub_neg_eq_add, neg_neg] at h
    exact h.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu0 hur 6) (by positivity))

private lemma log_ratio_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    logOdd7 s ≤ Real.log ((1 + s) / (1 - s)) ∧
    Real.log ((1 + s) / (1 - s)) ≤ logOdd7 s + 2 * s ^ 9 / (9 * (1 - s ^ 2)) := by
  have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith
  have hc1 : Continuous (fun y : ℝ => 1 + y) := continuous_const.add continuous_id
  have hc2 : Continuous (fun y : ℝ => 1 - y) := continuous_const.sub continuous_id
  let g : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - logOdd7 x
  have hdg : ∀ x : ℝ, 0 ≤ x → x ≤ s → HasDerivAt g (2 * x ^ 8 / (1 - x ^ 2)) x := by
    intro x hx0 hxs
    have hp : 0 < 1 + x := by linarith
    have hm : 0 < 1 - x := by linarith
    have h1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa [one_div] using ((hasDerivAt_id x).const_add 1).log hp.ne'
    have h2 : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - x)) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      simpa [div_eq_mul_inv] using hlin.log hm.ne'
    have hlog : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (1 / (1 + x) - (-1 / (1 - x))) x := by
      have heq : ∀ᶠ y in nhds x, Real.log ((1 + y) / (1 - y)) = Real.log (1 + y) - Real.log (1 - y) := by
        have ho1 : IsOpen {y : ℝ | 0 < 1 + y} := isOpen_lt continuous_const hc1
        have ho2 : IsOpen {y : ℝ | 0 < 1 - y} := isOpen_lt continuous_const hc2
        filter_upwards [(ho1.inter ho2).mem_nhds ⟨hp, hm⟩] with y hy
        exact Real.log_div hy.1.ne' hy.2.ne'
      exact (h1.fun_sub h2).congr_of_eventuallyEq heq
    have hodd : HasDerivAt logOdd7 (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6)) x := by
      unfold logOdd7
      have d1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have d3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
        simpa using (hasDerivAt_pow 3 x).div_const (3 : ℝ)
      have d5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x := by
        simpa using (hasDerivAt_pow 5 x).div_const (5 : ℝ)
      have d7 : HasDerivAt (fun y : ℝ => y ^ 7 / 7) (x ^ 6) x := by
        simpa using (hasDerivAt_pow 7 x).div_const (7 : ℝ)
      exact (((d1.fun_add d3).fun_add d5).fun_add d7).const_mul 2
    convert hlog.fun_sub hodd using 1
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [hp.ne', hm.ne', h1x2]
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 s) := by
    refine ContinuousOn.sub ?_ continuous_logOdd7.continuousOn
    refine ContinuousOn.log (ContinuousOn.div hc1.continuousOn hc2.continuousOn ?_) ?_
    · intro x hx; show (1 : ℝ) - x ≠ 0; linarith [hx.2]
    · intro x hx
      dsimp
      have hp : 0 < 1 + x := by linarith [hx.1]
      have hm : 0 < 1 - x := by linarith [hx.2]
      exact (div_pos hp hm).ne'
  have hg_mono : MonotoneOn g (Set.Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hg_cont ?_ ?_
    · intro x hx; rw [interior_Icc] at hx
      exact (hdg x hx.1.le hx.2.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hdg x hx.1.le hx.2.le).deriv]
      have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
  have hhi_cont : Continuous (fun x : ℝ => 2 * x ^ 9 / (9 * (1 - s ^ 2))) :=
    (continuous_const.mul (continuous_pow 9)).div_const (9 * (1 - s ^ 2))
  have hhi_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 2 * y ^ 9 / (9 * (1 - s ^ 2)))
      (2 * x ^ 8 / (1 - s ^ 2)) x := by
    intro x
    have h := ((hasDerivAt_pow 9 x).const_mul 2).div_const (9 * (1 - s ^ 2))
    convert h using 1; field_simp [h1s_pos.ne']; ring
  have hhi_mono : MonotoneOn (fun x => 2 * x ^ 9 / (9 * (1 - s ^ 2)) - g x) (Set.Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) (hhi_cont.continuousOn.sub hg_cont) ?_ ?_
    · intro x hx; rw [interior_Icc] at hx
      exact ((hhi_deriv x).fun_sub (hdg x hx.1.le hx.2.le)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [((hhi_deriv x).fun_sub (hdg x hx.1.le hx.2.le)).deriv]
      have hx8 : 0 ≤ 2 * x ^ 8 := by positivity
      have hle : 2 * x ^ 8 / (1 - x ^ 2) ≤ 2 * x ^ 8 / (1 - s ^ 2) :=
        div_le_div_of_nonneg_left hx8 h1s_pos (by nlinarith [hx.1, hx.2])
      linarith
  have hg0 : g 0 = 0 := by simp [g, logOdd7]
  have hlo := hg_mono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
  have hup := hhi_mono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
  simp only [hg0, zero_pow (by norm_num : 9 ≠ 0), mul_zero, zero_div, sub_zero] at hlo hup
  exact ⟨by linarith, by linarith⟩

private lemma log_4_3_bounds :
    (0.2876820 : ℝ) ≤ Real.log (4 / 3) ∧ Real.log (4 / 3) ≤ (0.2876821 : ℝ) := by
  have h := log_ratio_bounds (s := (1 / 7 : ℝ)) (by norm_num) (by norm_num)
  have heq : (1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ)) = 4 / 3 := by norm_num
  rw [heq] at h; unfold logOdd7 at h; constructor <;> linarith

private lemma log_3_2_bounds :
    (0.4054649 : ℝ) ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ (0.4054652 : ℝ) := by
  have h := log_ratio_bounds (s := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
  have heq : (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = 3 / 2 := by norm_num
  rw [heq] at h; unfold logOdd7 at h; constructor <;> linarith

private lemma log_5_4_bounds :
    (0.2231435 : ℝ) ≤ Real.log (5 / 4) ∧ Real.log (5 / 4) ≤ (0.2231436 : ℝ) := by
  have h := log_ratio_bounds (s := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
  have heq : (1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ)) = 5 / 4 := by norm_num
  rw [heq] at h; unfold logOdd7 at h; constructor <;> linarith

private lemma log_7_6_bounds :
    (0.1541506 : ℝ) ≤ Real.log (7 / 6) ∧ Real.log (7 / 6) ≤ (0.1541507 : ℝ) := by
  have h := log_ratio_bounds (s := (1 / 13 : ℝ)) (by norm_num) (by norm_num)
  have heq : (1 + (1 / 13 : ℝ)) / (1 - (1 / 13 : ℝ)) = 7 / 6 := by norm_num
  rw [heq] at h; unfold logOdd7 at h; constructor <;> linarith

private lemma log_54_53_bounds :
    (0.0186921 : ℝ) ≤ Real.log (54 / 53) ∧ Real.log (54 / 53) ≤ (0.0186922 : ℝ) := by
  have h := log_ratio_bounds (s := (1 / 107 : ℝ)) (by norm_num) (by norm_num)
  have heq : (1 + (1 / 107 : ℝ)) / (1 - (1 / 107 : ℝ)) = 54 / 53 := by norm_num
  rw [heq] at h; unfold logOdd7 at h; constructor <;> linarith

private lemma log_16_15_bounds :
    (0.06453852 : ℝ) ≤ Real.log (16 / 15) ∧ Real.log (16 / 15) ≤ (0.06453853 : ℝ) := by
  have h := log_ratio_bounds (s := (1 / 31 : ℝ)) (by norm_num) (by norm_num)
  have heq : (1 + (1 / 31 : ℝ)) / (1 - (1 / 31 : ℝ)) = 16 / 15 := by norm_num
  rw [heq] at h; unfold logOdd7 at h; constructor <;> linarith

private lemma log_9_8_bounds :
    (0.11778303 : ℝ) ≤ Real.log (9 / 8) ∧ Real.log (9 / 8) ≤ (0.11778304 : ℝ) := by
  have h := log_ratio_bounds (s := (1 / 17 : ℝ)) (by norm_num) (by norm_num)
  have heq : (1 + (1 / 17 : ℝ)) / (1 - (1 / 17 : ℝ)) = 9 / 8 := by norm_num
  rw [heq] at h; unfold logOdd7 at h; constructor <;> linarith

private lemma log_primes_bounds :
    (0.6931469 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931473) ∧
    (1.0986118 ≤ Real.log 3 ∧ Real.log 3 ≤ 1.0986125) ∧
    (1.6094373 ≤ Real.log 5 ∧ Real.log 5 ≤ 1.6094382) ∧
    (1.9459093 ≤ Real.log 7 ∧ Real.log 7 ≤ 1.9459105) ∧
    (3.9702901 ≤ Real.log 53 ∧ Real.log 53 ≤ 3.9702927) := by
  have h43 := log_4_3_bounds
  have h32 := log_3_2_bounds
  have h54 := log_5_4_bounds
  have h76 := log_7_6_bounds
  have h5453 := log_54_53_bounds
  have e43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have e32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  have e54 : Real.log (5 / 4) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have e76 : Real.log (7 / 6) = Real.log 7 - Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (6 : ℝ) = 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]; ring
  have e5453 : Real.log (54 / 53) = Real.log 2 + 3 * Real.log 3 - Real.log 53 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (54 : ℝ) = 2 * 3 ^ 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma integral_inv_a_one_sub_a {u v : ℝ} (hu0 : 0 < u) (hv1 : v < 1) (huv : u ≤ v) :
    ∫ a in u..v, (1 : ℝ) / (a * (1 - a)) = Real.log (v / (1 - v)) - Real.log (u / (1 - u)) := by
  have hd : ∀ a ∈ Set.uIcc u v,
      HasDerivAt (fun x => Real.log x - Real.log (1 - x)) ((1 : ℝ) / (a * (1 - a))) a := by
    intro a ha
    rw [Set.uIcc_of_le huv] at ha
    have ha0 : 0 < a := lt_of_lt_of_le hu0 ha.1
    have ha1 : 0 < 1 - a := by linarith [ha.2]
    have h1 : HasDerivAt Real.log (a⁻¹) a := Real.hasDerivAt_log ha0.ne'
    have h2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - a)) a := by
      have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) a := (hasDerivAt_id a).const_sub 1
      simpa [div_eq_mul_inv] using hlin.log ha1.ne'
    convert h1.fun_sub h2 using 1
    field_simp [ha0.ne', ha1.ne']
    ring
  have hden : Continuous (fun a : ℝ => a * (1 - a)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have hcont : ContinuousOn (fun a : ℝ => (1 : ℝ) / (a * (1 - a))) (Set.uIcc u v) := by
    rw [Set.uIcc_of_le huv]
    refine ContinuousOn.div continuousOn_const hden.continuousOn ?_
    intro a ha; dsimp
    have ha0 : 0 < a := lt_of_lt_of_le hu0 ha.1
    have ha1 : 0 < 1 - a := by linarith [ha.2]
    exact (mul_pos ha0 ha1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have hu1 : 0 < 1 - u := by linarith
  have hv1' : 0 < 1 - v := by linarith
  rw [Real.log_div hv0.ne' hv1'.ne', Real.log_div hu0.ne' hu1.ne']

/-- Degree-5 polynomial approximation of the non-constant log part in `I1_fn` on `[1/5, 1/4]`. -/
private noncomputable def P1_poly (a : ℝ) : ℝ :=
  -logT5 ((a - 9 / 40) / (9 / 40)) - logT5 ((-3 * (a - 9 / 40)) / (53 / 40))

private lemma continuous_P1_poly : Continuous P1_poly := by
  unfold P1_poly
  have c1 : Continuous (fun a : ℝ => (a - 9 / 40) / (9 / 40)) :=
    (continuous_id.sub continuous_const).div_const _
  have c2 : Continuous (fun a : ℝ => (-3 * (a - 9 / 40)) / (53 / 40)) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).div_const _
  exact (continuous_logT5.comp c1).neg.sub (continuous_logT5.comp c2)

/-- Exact antiderivative of `P1_poly a / (a * (1 - a))`. -/
private noncomputable def F1_anti (a : ℝ) : ℝ :=
  (1069702566448000 / 24694025666157 : ℝ) * a +
  (1761615591680000 / 24694025666157 : ℝ) * a ^ 2 -
  (3604891608320000 / 74082076998471 : ℝ) * a ^ 3 +
  (2067694520320000 / 24694025666157 : ℝ) * a ^ 4 +
  (23455330541 / 12545864790 : ℝ) * Real.log a +
  (15339795938453497 / 246940256661570 : ℝ) * Real.log (1 - a)

private lemma hasDerivAt_F1_anti {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt F1_anti (P1_poly a / (a * (1 - a))) a := by
  have h1a : 0 < 1 - a := by linarith
  have d1 : HasDerivAt (fun x : ℝ => (1069702566448000 / 24694025666157 : ℝ) * x)
      (1069702566448000 / 24694025666157 : ℝ) a := by
    simpa using (hasDerivAt_id a).const_mul (1069702566448000 / 24694025666157 : ℝ)
  have d2 : HasDerivAt (fun x : ℝ => (1761615591680000 / 24694025666157 : ℝ) * x ^ 2)
      ((1761615591680000 / 24694025666157 : ℝ) * (2 * a)) a := by
    simpa using (hasDerivAt_pow 2 a).const_mul (1761615591680000 / 24694025666157 : ℝ)
  have d3 : HasDerivAt (fun x : ℝ => (3604891608320000 / 74082076998471 : ℝ) * x ^ 3)
      ((3604891608320000 / 74082076998471 : ℝ) * (3 * a ^ 2)) a := by
    simpa using (hasDerivAt_pow 3 a).const_mul (3604891608320000 / 74082076998471 : ℝ)
  have d4 : HasDerivAt (fun x : ℝ => (2067694520320000 / 24694025666157 : ℝ) * x ^ 4)
      ((2067694520320000 / 24694025666157 : ℝ) * (4 * a ^ 3)) a := by
    simpa using (hasDerivAt_pow 4 a).const_mul (2067694520320000 / 24694025666157 : ℝ)
  have d5 : HasDerivAt (fun x : ℝ => (23455330541 / 12545864790 : ℝ) * Real.log x)
      ((23455330541 / 12545864790 : ℝ) * a⁻¹) a :=
    (Real.hasDerivAt_log ha0.ne').const_mul _
  have d6 : HasDerivAt (fun x : ℝ => (15339795938453497 / 246940256661570 : ℝ) * Real.log (1 - x))
      ((15339795938453497 / 246940256661570 : ℝ) * (-1 / (1 - a))) a := by
    have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) a := (hasDerivAt_id a).const_sub 1
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - a)) a := by
      simpa [div_eq_mul_inv] using hlin.log h1a.ne'
    exact hlog.const_mul _
  have htot : HasDerivAt F1_anti
      (((((1069702566448000 / 24694025666157 : ℝ) +
        (1761615591680000 / 24694025666157 : ℝ) * (2 * a)) -
        (3604891608320000 / 74082076998471 : ℝ) * (3 * a ^ 2)) +
        (2067694520320000 / 24694025666157 : ℝ) * (4 * a ^ 3)) +
        (23455330541 / 12545864790 : ℝ) * a⁻¹ +
        (15339795938453497 / 246940256661570 : ℝ) * (-1 / (1 - a))) a :=
    ((((d1.fun_add d2).fun_sub d3).fun_add d4).fun_add d5).fun_add d6
  have hval : (((((1069702566448000 / 24694025666157 : ℝ) +
        (1761615591680000 / 24694025666157 : ℝ) * (2 * a)) -
        (3604891608320000 / 74082076998471 : ℝ) * (3 * a ^ 2)) +
        (2067694520320000 / 24694025666157 : ℝ) * (4 * a ^ 3)) +
        (23455330541 / 12545864790 : ℝ) * a⁻¹ +
        (15339795938453497 / 246940256661570 : ℝ) * (-1 / (1 - a))) =
      P1_poly a / (a * (1 - a)) := by
    unfold P1_poly logT5
    field_simp [ha0.ne', h1a.ne']
    ring
  rwa [hval] at htot

/-- Degree-5 polynomial approximation of the non-constant log part in `I2_fn` on `[1/4, 1/3]`. -/
private noncomputable def P2_poly (a : ℝ) : ℝ :=
  2 * logT5 ((-2 * (a - 7 / 24)) / (5 / 12)) -
  2 * logT5 ((a - 7 / 24) / (7 / 24)) -
  logT5 ((-3 * (a - 7 / 24)) / (9 / 8))

private lemma continuous_P2_poly : Continuous P2_poly := by
  unfold P2_poly
  have c1 : Continuous (fun a : ℝ => (-2 * (a - 7 / 24)) / (5 / 12)) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).div_const _
  have c2 : Continuous (fun a : ℝ => (a - 7 / 24) / (7 / 24)) :=
    (continuous_id.sub continuous_const).div_const _
  have c3 : Continuous (fun a : ℝ => (-3 * (a - 7 / 24)) / (9 / 8)) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).div_const _
  exact ((continuous_const.mul (continuous_logT5.comp c1)).sub
    (continuous_const.mul (continuous_logT5.comp c2))).sub (continuous_logT5.comp c3)

/-- Exact antiderivative of `P2_poly a / (a * (1 - a))`. -/
private noncomputable def F2_anti (a : ℝ) : ℝ :=
  (436111810362176 / 1722980109375 : ℝ) * a +
  (151431397897216 / 574326703125 : ℝ) * a ^ 2 -
  (68526647561216 / 574326703125 : ℝ) * a ^ 3 +
  (18853129920512 / 63814078125 : ℝ) * a ^ 4 +
  (25350154519 / 3690562500 : ℝ) * Real.log a +
  (18863591494543583 / 62027283937500 : ℝ) * Real.log (1 - a)

private lemma hasDerivAt_F2_anti {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt F2_anti (P2_poly a / (a * (1 - a))) a := by
  have h1a : 0 < 1 - a := by linarith
  have d1 : HasDerivAt (fun x : ℝ => (436111810362176 / 1722980109375 : ℝ) * x)
      (436111810362176 / 1722980109375 : ℝ) a := by
    simpa using (hasDerivAt_id a).const_mul (436111810362176 / 1722980109375 : ℝ)
  have d2 : HasDerivAt (fun x : ℝ => (151431397897216 / 574326703125 : ℝ) * x ^ 2)
      ((151431397897216 / 574326703125 : ℝ) * (2 * a)) a := by
    simpa using (hasDerivAt_pow 2 a).const_mul (151431397897216 / 574326703125 : ℝ)
  have d3 : HasDerivAt (fun x : ℝ => (68526647561216 / 574326703125 : ℝ) * x ^ 3)
      ((68526647561216 / 574326703125 : ℝ) * (3 * a ^ 2)) a := by
    simpa using (hasDerivAt_pow 3 a).const_mul (68526647561216 / 574326703125 : ℝ)
  have d4 : HasDerivAt (fun x : ℝ => (18853129920512 / 63814078125 : ℝ) * x ^ 4)
      ((18853129920512 / 63814078125 : ℝ) * (4 * a ^ 3)) a := by
    simpa using (hasDerivAt_pow 4 a).const_mul (18853129920512 / 63814078125 : ℝ)
  have d5 : HasDerivAt (fun x : ℝ => (25350154519 / 3690562500 : ℝ) * Real.log x)
      ((25350154519 / 3690562500 : ℝ) * a⁻¹) a :=
    (Real.hasDerivAt_log ha0.ne').const_mul _
  have d6 : HasDerivAt (fun x : ℝ => (18863591494543583 / 62027283937500 : ℝ) * Real.log (1 - x))
      ((18863591494543583 / 62027283937500 : ℝ) * (-1 / (1 - a))) a := by
    have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) a := (hasDerivAt_id a).const_sub 1
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - a)) a := by
      simpa [div_eq_mul_inv] using hlin.log h1a.ne'
    exact hlog.const_mul _
  have htot : HasDerivAt F2_anti
      (((((436111810362176 / 1722980109375 : ℝ) +
        (151431397897216 / 574326703125 : ℝ) * (2 * a)) -
        (68526647561216 / 574326703125 : ℝ) * (3 * a ^ 2)) +
        (18853129920512 / 63814078125 : ℝ) * (4 * a ^ 3)) +
        (25350154519 / 3690562500 : ℝ) * a⁻¹ +
        (18863591494543583 / 62027283937500 : ℝ) * (-1 / (1 - a))) a :=
    ((((d1.fun_add d2).fun_sub d3).fun_add d4).fun_add d5).fun_add d6
  have hval : (((((436111810362176 / 1722980109375 : ℝ) +
        (151431397897216 / 574326703125 : ℝ) * (2 * a)) -
        (68526647561216 / 574326703125 : ℝ) * (3 * a ^ 2)) +
        (18853129920512 / 63814078125 : ℝ) * (4 * a ^ 3)) +
        (25350154519 / 3690562500 : ℝ) * a⁻¹ +
        (18863591494543583 / 62027283937500 : ℝ) * (-1 / (1 - a))) =
      P2_poly a / (a * (1 - a)) := by
    unfold P2_poly logT5
    field_simp [ha0.ne', h1a.ne']
    ring
  rwa [hval] at htot

private lemma I1_bounds :
    (0.349325 : ℝ) ≤ (∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), I1_fn a) ∧
    (∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), I1_fn a) ≤ (0.349338 : ℝ) := by
  let c1 : ℝ := -Real.log (9 / 40) - Real.log (53 / 40)
  let e1 : ℝ := (1 / 9 : ℝ) ^ 6 / (6 * (1 - 1 / 9)) + (3 / 53 : ℝ) ^ 6 / (6 * (1 - 3 / 53))
  have hpt : ∀ a ∈ Set.Icc (1 / 5 : ℝ) (1 / 4 : ℝ),
      |I1_fn a - (c1 + P1_poly a) / (a * (1 - a))| ≤ e1 * ((1 : ℝ) / (a * (1 - a))) := by
    intro a ha
    have ha0 : 0 < a := by linarith [ha.1]
    have ha1 : 0 < 1 - a := by linarith [ha.2]
    have hu : |(a - 9 / 40) / (9 / 40)| ≤ 1 / 9 := by
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
    have hv : |(-3 * (a - 9 / 40)) / (53 / 40)| ≤ 3 / 53 := by
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
    have h1 := abs_log_one_add_sub_logT5_le (by norm_num) (by norm_num) hu
    have h2 := abs_log_one_add_sub_logT5_le (by norm_num) (by norm_num) hv
    have ha_eq : Real.log a = Real.log (9 / 40) + Real.log (1 + (a - 9 / 40) / (9 / 40)) := by
      rw [← Real.log_mul (by norm_num) (by linarith [ha.1])]; congr 1; ring
    have hb_eq : Real.log (2 - 3 * a) = Real.log (53 / 40) + Real.log (1 + (-3 * (a - 9 / 40)) / (53 / 40)) := by
      rw [← Real.log_mul (by norm_num) (by linarith [ha.2])]; congr 1; ring
    have hnum : |(-Real.log a - Real.log (2 - 3 * a)) - (c1 + P1_poly a)| ≤ e1 := by
      have hrew : (-Real.log a - Real.log (2 - 3 * a)) - (c1 + P1_poly a) =
          -(Real.log (1 + (a - 9 / 40) / (9 / 40)) - logT5 ((a - 9 / 40) / (9 / 40))) -
          (Real.log (1 + (-3 * (a - 9 / 40)) / (53 / 40)) - logT5 ((-3 * (a - 9 / 40)) / (53 / 40))) := by
        dsimp only [c1, P1_poly]; rw [ha_eq, hb_eq]; ring
      rw [hrew]
      calc |_ - _| ≤ |-(Real.log (1 + (a - 9 / 40) / (9 / 40)) - logT5 ((a - 9 / 40) / (9 / 40)))| +
            |Real.log (1 + (-3 * (a - 9 / 40)) / (53 / 40)) - logT5 ((-3 * (a - 9 / 40)) / (53 / 40))| := abs_sub _ _
        _ = |Real.log (1 + (a - 9 / 40) / (9 / 40)) - logT5 ((a - 9 / 40) / (9 / 40))| +
            |Real.log (1 + (-3 * (a - 9 / 40)) / (53 / 40)) - logT5 ((-3 * (a - 9 / 40)) / (53 / 40))| := by rw [abs_neg]
        _ ≤ e1 := by exact add_le_add h1 h2
    have hden_pos : 0 < a * (1 - a) := mul_pos ha0 ha1
    unfold I1_fn
    rw [← sub_div, abs_div, abs_of_pos hden_pos, mul_one_div]
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  have hden_cont : Continuous (fun a : ℝ => a * (1 - a)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have h23_cont : Continuous (fun a : ℝ => 2 - 3 * a) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hden_ne : ∀ a ∈ Set.Icc (1 / 5 : ℝ) (1 / 4 : ℝ), a * (1 - a) ≠ 0 :=
    fun a ha => (mul_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'
  have hcont_I1 : ContinuousOn I1_fn (Set.uIcc (1 / 5 : ℝ) (1 / 4 : ℝ)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    unfold I1_fn
    refine ContinuousOn.div (ContinuousOn.sub
      (ContinuousOn.neg (ContinuousOn.log continuousOn_id fun a ha => by dsimp; linarith [ha.1]))
      (ContinuousOn.log h23_cont.continuousOn fun a ha => by dsimp; linarith [ha.2]))
      hden_cont.continuousOn fun a ha => hden_ne a ha
  have hcont_P1 : ContinuousOn (fun a => P1_poly a / (a * (1 - a))) (Set.uIcc (1 / 5 : ℝ) (1 / 4 : ℝ)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact ContinuousOn.div continuous_P1_poly.continuousOn hden_cont.continuousOn fun a ha => hden_ne a ha
  have hcont_inv : ContinuousOn (fun a : ℝ => (1 : ℝ) / (a * (1 - a))) (Set.uIcc (1 / 5 : ℝ) (1 / 4 : ℝ)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact ContinuousOn.div continuousOn_const hden_cont.continuousOn fun a ha => hden_ne a ha
  have hcont_app : ContinuousOn (fun a => (c1 + P1_poly a) / (a * (1 - a))) (Set.uIcc (1 / 5 : ℝ) (1 / 4 : ℝ)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact ContinuousOn.div (continuousOn_const.add continuous_P1_poly.continuousOn) hden_cont.continuousOn fun a ha => hden_ne a ha
  have hint_diff : |∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), I1_fn a - (c1 + P1_poly a) / (a * (1 - a))| ≤
      ∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), e1 * ((1 : ℝ) / (a * (1 - a))) := by
    calc |∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), (I1_fn a - (c1 + P1_poly a) / (a * (1 - a)))|
        ≤ ∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), |I1_fn a - (c1 + P1_poly a) / (a * (1 - a))| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), e1 * ((1 : ℝ) / (a * (1 - a))) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (hcont_I1.sub hcont_app).abs.intervalIntegrable
            (hcont_inv.const_mul e1).intervalIntegrable ?_
          intro a ha; exact hpt a ha
  rw [intervalIntegral.integral_sub hcont_I1.intervalIntegrable hcont_app.intervalIntegrable,
    intervalIntegral.integral_const_mul] at hint_diff
  have hinv_eq : ∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), (1 : ℝ) / (a * (1 - a)) = Real.log (4 / 3) := by
    rw [integral_inv_a_one_sub_a (by norm_num) (by norm_num) (by norm_num)]
    have h1 : (1 / 4 : ℝ) / (1 - 1 / 4) = 1 / 3 := by norm_num
    have h2 : (1 / 5 : ℝ) / (1 - 1 / 5) = 1 / 4 := by norm_num
    rw [h1, h2, ← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  have hP1_eq : ∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), P1_poly a / (a * (1 - a)) =
      F1_anti (1 / 4) - F1_anti (1 / 5) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hcont_P1.intervalIntegrable
    intro a ha; rw [Set.uIcc_of_le (by norm_num)] at ha
    exact hasDerivAt_F1_anti (by linarith [ha.1]) (by linarith [ha.2])
  have happ_eq : ∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), (c1 + P1_poly a) / (a * (1 - a)) =
      c1 * Real.log (4 / 3) + (F1_anti (1 / 4) - F1_anti (1 / 5)) := by
    have hsplit : (fun a => (c1 + P1_poly a) / (a * (1 - a))) =
        fun a => c1 * ((1 : ℝ) / (a * (1 - a))) + P1_poly a / (a * (1 - a)) := by
      funext a; ring
    rw [hsplit, intervalIntegral.integral_add (hcont_inv.const_mul c1).intervalIntegrable hcont_P1.intervalIntegrable,
      intervalIntegral.integral_const_mul, hinv_eq, hP1_eq]
  rw [happ_eq, hinv_eq] at hint_diff
  rcases log_primes_bounds with ⟨⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h5l, h5u⟩, _, ⟨h53l, h53u⟩⟩
  have h43 := log_4_3_bounds
  have h54 := log_5_4_bounds
  have h1615 := log_16_15_bounds
  have hc1 : c1 = 6 * Real.log 2 - 2 * Real.log 3 + 2 * Real.log 5 - Real.log 53 := by
    dsimp only [c1]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, show (40 : ℝ) = 2 ^ 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    ring
  have hF1 : F1_anti (1 / 4) - F1_anti (1 / 5) =
      (5022320761408 / 1397775037707 : ℝ) +
      (23455330541 / 12545864790 : ℝ) * Real.log (5 / 4) -
      (15339795938453497 / 246940256661570 : ℝ) * Real.log (16 / 15) := by
    unfold F1_anti
    have hl1 : Real.log (1 / 4 : ℝ) - Real.log (1 / 5 : ℝ) = Real.log (5 / 4) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
    have hl2 : Real.log (1 - 1 / 4 : ℝ) - Real.log (1 - 1 / 5 : ℝ) = -Real.log (16 / 15) := by
      rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; congr 1; norm_num
    linarith [hl1, hl2]
  have hc1_lo : (1.210237 : ℝ) ≤ c1 := by linarith only [hc1, h2l, h3u, h5l, h53u]
  have hc1_hi : c1 ≤ (1.210248 : ℝ) := by linarith only [hc1, h2u, h3l, h5u, h53l]
  have hF1_lo : (0.001164 : ℝ) ≤ F1_anti (1 / 4) - F1_anti (1 / 5) := by linarith only [hF1, h54.1, h1615.2]
  have hF1_hi : F1_anti (1 / 4) - F1_anti (1 / 5) ≤ (0.001168 : ℝ) := by linarith only [hF1, h54.2, h1615.1]
  have he1_le : e1 ≤ (1 / 1000000 : ℝ) := by dsimp only [e1]; norm_num
  have hprod_lo : (0.348163 : ℝ) ≤ c1 * Real.log (4 / 3) := by nlinarith only [hc1_lo, h43.1]
  have hprod_hi : c1 * Real.log (4 / 3) ≤ (0.348168 : ℝ) := by nlinarith only [hc1_lo, hc1_hi, h43.1, h43.2]
  have herr_hi : e1 * Real.log (4 / 3) ≤ (1 / 1000000 : ℝ) := by nlinarith only [he1_le, h43.2, h43.1]
  rw [abs_le] at hint_diff
  exact ⟨by linarith only [hint_diff.1, hprod_lo, hF1_lo, herr_hi],
    by linarith only [hint_diff.2, hprod_hi, hF1_hi, herr_hi]⟩

private lemma I2_bounds :
    (0.246230 : ℝ) ≤ (∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), I2_fn a) ∧
    (∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), I2_fn a) ≤ (0.246270 : ℝ) := by
  let c2 : ℝ := 2 * Real.log (5 / 12) - 2 * Real.log (7 / 24) - Real.log (9 / 8)
  let e2 : ℝ := 2 * ((1 / 5 : ℝ) ^ 6 / (6 * (1 - 1 / 5))) +
    2 * ((1 / 7 : ℝ) ^ 6 / (6 * (1 - 1 / 7))) + (1 / 9 : ℝ) ^ 6 / (6 * (1 - 1 / 9))
  have hpt : ∀ a ∈ Set.Icc (1 / 4 : ℝ) (1 / 3 : ℝ),
      |I2_fn a - (c2 + P2_poly a) / (a * (1 - a))| ≤ e2 * ((1 : ℝ) / (a * (1 - a))) := by
    intro a ha
    have ha0 : 0 < a := by linarith [ha.1]
    have ha1 : 0 < 1 - a := by linarith [ha.2]
    have hu : |(-2 * (a - 7 / 24)) / (5 / 12)| ≤ 1 / 5 := by
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
    have hv : |(a - 7 / 24) / (7 / 24)| ≤ 1 / 7 := by
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
    have hw : |(-3 * (a - 7 / 24)) / (9 / 8)| ≤ 1 / 9 := by
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
    have h1 := abs_log_one_add_sub_logT5_le (by norm_num) (by norm_num) hu
    have h2 := abs_log_one_add_sub_logT5_le (by norm_num) (by norm_num) hv
    have h3 := abs_log_one_add_sub_logT5_le (by norm_num) (by norm_num) hw
    have he1 : Real.log (1 - 2 * a) = Real.log (5 / 12) + Real.log (1 + (-2 * (a - 7 / 24)) / (5 / 12)) := by
      rw [← Real.log_mul (by norm_num) (by linarith [ha.2])]; congr 1; ring
    have he2 : Real.log a = Real.log (7 / 24) + Real.log (1 + (a - 7 / 24) / (7 / 24)) := by
      rw [← Real.log_mul (by norm_num) (by linarith [ha.1])]; congr 1; ring
    have he3 : Real.log (2 - 3 * a) = Real.log (9 / 8) + Real.log (1 + (-3 * (a - 7 / 24)) / (9 / 8)) := by
      rw [← Real.log_mul (by norm_num) (by linarith [ha.2])]; congr 1; ring
    have hnum : |(2 * Real.log (1 - 2 * a) - 2 * Real.log a - Real.log (2 - 3 * a)) - (c2 + P2_poly a)| ≤ e2 := by
      set d1 := Real.log (1 + (-2 * (a - 7 / 24)) / (5 / 12)) - logT5 ((-2 * (a - 7 / 24)) / (5 / 12))
      set d2 := Real.log (1 + (a - 7 / 24) / (7 / 24)) - logT5 ((a - 7 / 24) / (7 / 24))
      set d3 := Real.log (1 + (-3 * (a - 7 / 24)) / (9 / 8)) - logT5 ((-3 * (a - 7 / 24)) / (9 / 8))
      have hrew : (2 * Real.log (1 - 2 * a) - 2 * Real.log a - Real.log (2 - 3 * a)) - (c2 + P2_poly a) =
          2 * d1 - 2 * d2 - d3 := by
        dsimp only [c2, P2_poly, d1, d2, d3]; rw [he1, he2, he3]; ring
      rw [hrew]
      have htri : |2 * d1 - 2 * d2 - d3| ≤ 2 * |d1| + 2 * |d2| + |d3| := by
        calc |2 * d1 - 2 * d2 - d3| ≤ |2 * d1 - 2 * d2| + |d3| := abs_sub _ _
          _ ≤ (|2 * d1| + |2 * d2|) + |d3| := by exact add_le_add (abs_sub _ _) le_rfl
          _ = 2 * |d1| + 2 * |d2| + |d3| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp only [e2]
      linarith only [htri, h1, h2, h3]
    have hden_pos : 0 < a * (1 - a) := mul_pos ha0 ha1
    unfold I2_fn
    rw [← sub_div, abs_div, abs_of_pos hden_pos, mul_one_div]
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  have hden_cont : Continuous (fun a : ℝ => a * (1 - a)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have h12_cont : Continuous (fun a : ℝ => 1 - 2 * a) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have h23_cont : Continuous (fun a : ℝ => 2 - 3 * a) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hden_ne : ∀ a ∈ Set.Icc (1 / 4 : ℝ) (1 / 3 : ℝ), a * (1 - a) ≠ 0 :=
    fun a ha => (mul_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'
  have hcont_I2 : ContinuousOn I2_fn (Set.uIcc (1 / 4 : ℝ) (1 / 3 : ℝ)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    unfold I2_fn
    refine ContinuousOn.div (ContinuousOn.sub (ContinuousOn.sub
      (ContinuousOn.mul continuousOn_const
        (ContinuousOn.log h12_cont.continuousOn fun a ha => by dsimp; linarith [ha.2]))
      (ContinuousOn.mul continuousOn_const
        (ContinuousOn.log continuousOn_id fun a ha => by dsimp; linarith [ha.1])))
      (ContinuousOn.log h23_cont.continuousOn fun a ha => by dsimp; linarith [ha.2]))
      hden_cont.continuousOn fun a ha => hden_ne a ha
  have hcont_P2 : ContinuousOn (fun a => P2_poly a / (a * (1 - a))) (Set.uIcc (1 / 4 : ℝ) (1 / 3 : ℝ)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact ContinuousOn.div continuous_P2_poly.continuousOn hden_cont.continuousOn fun a ha => hden_ne a ha
  have hcont_inv : ContinuousOn (fun a : ℝ => (1 : ℝ) / (a * (1 - a))) (Set.uIcc (1 / 4 : ℝ) (1 / 3 : ℝ)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact ContinuousOn.div continuousOn_const hden_cont.continuousOn fun a ha => hden_ne a ha
  have hcont_app : ContinuousOn (fun a => (c2 + P2_poly a) / (a * (1 - a))) (Set.uIcc (1 / 4 : ℝ) (1 / 3 : ℝ)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact ContinuousOn.div (continuousOn_const.add continuous_P2_poly.continuousOn) hden_cont.continuousOn fun a ha => hden_ne a ha
  have hint_diff : |∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), I2_fn a - (c2 + P2_poly a) / (a * (1 - a))| ≤
      ∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), e2 * ((1 : ℝ) / (a * (1 - a))) := by
    calc |∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), (I2_fn a - (c2 + P2_poly a) / (a * (1 - a)))|
        ≤ ∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), |I2_fn a - (c2 + P2_poly a) / (a * (1 - a))| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), e2 * ((1 : ℝ) / (a * (1 - a))) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (hcont_I2.sub hcont_app).abs.intervalIntegrable
            (hcont_inv.const_mul e2).intervalIntegrable ?_
          intro a ha; exact hpt a ha
  rw [intervalIntegral.integral_sub hcont_I2.intervalIntegrable hcont_app.intervalIntegrable,
    intervalIntegral.integral_const_mul] at hint_diff
  have hinv_eq : ∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), (1 : ℝ) / (a * (1 - a)) = Real.log (3 / 2) := by
    rw [integral_inv_a_one_sub_a (by norm_num) (by norm_num) (by norm_num)]
    have h1 : (1 / 3 : ℝ) / (1 - 1 / 3) = 1 / 2 := by norm_num
    have h2 : (1 / 4 : ℝ) / (1 - 1 / 4) = 1 / 3 := by norm_num
    rw [h1, h2, ← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  have hP2_eq : ∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), P2_poly a / (a * (1 - a)) =
      F2_anti (1 / 3) - F2_anti (1 / 4) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hcont_P2.intervalIntegrable
    intro a ha; rw [Set.uIcc_of_le (by norm_num)] at ha
    exact hasDerivAt_F2_anti (by linarith [ha.1]) (by linarith [ha.2])
  have happ_eq : ∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), (c2 + P2_poly a) / (a * (1 - a)) =
      c2 * Real.log (3 / 2) + (F2_anti (1 / 3) - F2_anti (1 / 4)) := by
    have hsplit : (fun a => (c2 + P2_poly a) / (a * (1 - a))) =
        fun a => c2 * ((1 : ℝ) / (a * (1 - a))) + P2_poly a / (a * (1 - a)) := by
      funext a; ring
    rw [hsplit, intervalIntegral.integral_add (hcont_inv.const_mul c2).intervalIntegrable hcont_P2.intervalIntegrable,
      intervalIntegral.integral_const_mul, hinv_eq, hP2_eq]
  rw [happ_eq, hinv_eq] at hint_diff
  rcases log_primes_bounds with ⟨⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h5l, h5u⟩, ⟨h7l, h7u⟩, _⟩
  have h32 := log_3_2_bounds
  have h43 := log_4_3_bounds
  have h98 := log_9_8_bounds
  have hc2 : c2 = 5 * Real.log 2 - 2 * Real.log 3 + 2 * Real.log 5 - 2 * Real.log 7 := by
    dsimp only [c2]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, show (24 : ℝ) = 2 ^ 3 * 3 by norm_num,
      show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hF2 : F2_anti (1 / 3) - F2_anti (1 / 4) =
      (2999338541344 / 88610405625 : ℝ) +
      (25350154519 / 3690562500 : ℝ) * Real.log (4 / 3) -
      (18863591494543583 / 62027283937500 : ℝ) * Real.log (9 / 8) := by
    unfold F2_anti
    have hl1 : Real.log (1 / 3 : ℝ) - Real.log (1 / 4 : ℝ) = Real.log (4 / 3) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
    have hl2 : Real.log (1 - 1 / 3 : ℝ) - Real.log (1 - 1 / 4 : ℝ) = -Real.log (9 / 8) := by
      rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; congr 1; norm_num
    linarith [hl1, hl2]
  have hc2_lo : (0.595561 : ℝ) ≤ c2 := by linarith only [hc2, h2l, h3u, h5l, h7u]
  have hc2_hi : c2 ≤ (0.595572 : ℝ) := by linarith only [hc2, h2u, h3l, h5u, h7l]
  have hF2_lo : (0.004765 : ℝ) ≤ F2_anti (1 / 3) - F2_anti (1 / 4) := by linarith only [hF2, h43.1, h98.2]
  have hF2_hi : F2_anti (1 / 3) - F2_anti (1 / 4) ≤ (0.004771 : ℝ) := by linarith only [hF2, h43.2, h98.1]
  have he2_le : e2 ≤ (31 / 1000000 : ℝ) := by dsimp only [e2]; norm_num
  have hprod_lo : (0.241479 : ℝ) ≤ c2 * Real.log (3 / 2) := by nlinarith only [hc2_lo, h32.1]
  have hprod_hi : c2 * Real.log (3 / 2) ≤ (0.241485 : ℝ) := by nlinarith only [hc2_lo, hc2_hi, h32.1, h32.2]
  have herr_hi : e2 * Real.log (3 / 2) ≤ (13 / 1000000 : ℝ) := by nlinarith only [he2_le, h32.2, h32.1]
  rw [abs_le] at hint_diff
  exact ⟨by linarith only [hint_diff.1, hprod_lo, hF2_lo, herr_hi],
    by linarith only [hint_diff.2, hprod_hi, hF2_hi, herr_hi]⟩

theorem K_const_bounds : (1.191110 : ℝ) ≤ K_const ∧ K_const ≤ (1.191216 : ℝ) := by
  unfold K_const
  have h1 := I1_bounds
  have h2 := I2_bounds
  exact ⟨by linarith, by linarith⟩

theorem K_const_pos : 0 < K_const := by
  linarith [K_const_bounds.1]

theorem cp01_lower_gap :
    2008 * K_const + 9000 * Real.log (3 / 2) < 21000 * Real.log (4 / 3) := by
  have hK := K_const_bounds.2
  have h43 := log_4_3_bounds.1
  have h32 := log_3_2_bounds.2
  linarith

theorem cp01_upper_gap :
    21000 * Real.log (4 / 3) < 2009 * K_const + 9000 * Real.log (3 / 2) := by
  have hK := K_const_bounds.1
  have h43 := log_4_3_bounds.2
  have h32 := log_3_2_bounds.1
  linarith

end Conjectures.TriangleLogSaving.Cp01

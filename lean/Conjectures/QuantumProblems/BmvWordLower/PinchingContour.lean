import Mathlib

/-!
Contour integration on the upper half-plane with rectangular pole notches
and second-order Taylor integral representation with positive part kernel.
-/

open MeasureTheory Filter Topology Complex Set
open scoped Real Interval

noncomputable section
namespace Conjectures.QuantumProblems.BmvWordLower.PinchingInternal

/-! ### Part 1: Second-order Taylor representation with positive-part kernel -/

theorem taylor_pos_part_integral
    {b_min b_max : ℝ} (hb : b_min ≤ b_max) {I : Set ℝ} (hI : IsOpen I)
    (hsub : Set.Icc b_min b_max ⊆ I) {h : ℝ → ℝ} (hh : ContDiffOn ℝ 2 h I)
    {v : ℝ} (hv : v ∈ Set.Icc b_min b_max) :
    h v = h b_min + (v - b_min) * deriv h b_min +
      ∫ b in b_min..b_max, max (v - b) 0 * deriv (deriv h) b := by
  let _ := hb
  have hc1 : ContDiffOn ℝ 1 h I := hh.of_le (by norm_num)
  have hd1 : ContDiffOn ℝ 1 (deriv h) I := hh.deriv_of_isOpen hI (by norm_num)
  have hd2_cont : ContinuousOn (deriv (deriv h)) I :=
    (hd1.deriv_of_isOpen hI (m := 0) (by norm_num)).continuousOn
  have hd1_cont : ContinuousOn (deriv h) I := hd1.continuousOn
  have hderiv1 : ∀ x ∈ I, HasDerivAt h (deriv h x) x := fun x hx =>
    ((hc1.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)).hasDerivAt
  have hderiv2 : ∀ x ∈ I, HasDerivAt (deriv h) (deriv (deriv h) x) x := fun x hx =>
    ((hd1.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)).hasDerivAt
  have hsub_bv : Set.uIcc b_min v ⊆ I := by
    rw [Set.uIcc_of_le hv.1]
    exact (Set.Icc_subset_Icc_right hv.2).trans hsub
  have hsub_vb : Set.uIcc v b_max ⊆ I := by
    rw [Set.uIcc_of_le hv.2]
    exact (Set.Icc_subset_Icc_left hv.1).trans hsub
  have hcont_kern : ContinuousOn (fun b : ℝ => max (v - b) 0 * deriv (deriv h) b) (Set.Icc b_min b_max) :=
    ((continuous_const.sub continuous_id).max continuous_const).continuousOn.mul
      (hd2_cont.mono hsub)
  have hint_left : IntervalIntegrable (fun b : ℝ => max (v - b) 0 * deriv (deriv h) b) volume b_min v :=
    (hcont_kern.mono (by rw [Set.uIcc_of_le hv.1]; exact Set.Icc_subset_Icc_right hv.2)).intervalIntegrable
  have hint_right : IntervalIntegrable (fun b : ℝ => max (v - b) 0 * deriv (deriv h) b) volume v b_max :=
    (hcont_kern.mono (by rw [Set.uIcc_of_le hv.2]; exact Set.Icc_subset_Icc_left hv.1)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hzero_right : ∫ b in v..b_max, max (v - b) 0 * deriv (deriv h) b = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro b hb'
      rw [Set.uIcc_of_le hv.2] at hb'
      have hle : v - b ≤ 0 := sub_nonpos.mpr hb'.1
      simp [max_eq_right hle]
  rw [hzero_right, add_zero]
  have hleft_eq : ∫ b in b_min..v, max (v - b) 0 * deriv (deriv h) b =
      ∫ b in b_min..v, (v - b) * deriv (deriv h) b := by
    apply intervalIntegral.integral_congr
    intro b hb'
    rw [Set.uIcc_of_le hv.1] at hb'
    have hge : 0 ≤ v - b := sub_nonneg.mpr hb'.2
    simp [max_eq_left hge]
  rw [hleft_eq]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun b : ℝ => v - b) (u' := fun _ : ℝ => (-1 : ℝ))
    (v := deriv h) (v' := deriv (deriv h))
    (a := b_min) (b := v)
    (fun x _ => by
      have h1 : HasDerivAt (fun b : ℝ => v - b) (0 - 1) x := (hasDerivAt_const x v).sub (hasDerivAt_id x)
      simpa using h1)
    (fun x hx => hderiv2 x (hsub_bv hx))
    intervalIntegrable_const
    (hd2_cont.mono hsub_bv).intervalIntegrable
  have hftc : ∫ x in b_min..v, deriv h x = h v - h b_min :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hderiv1 x (hsub_bv hx))
      (hd1_cont.mono hsub_bv).intervalIntegrable
  have hneg : ∫ x in b_min..v, (-1 : ℝ) * deriv h x = -(∫ x in b_min..v, deriv h x) := by
    simp only [neg_one_mul, intervalIntegral.integral_neg]
  rw [hibp, hneg, hftc]
  ring

/-! ### Part 2: Elementary helpers for complex interval integrals and the 3-sided box -/

private lemma intervalIntegral_im {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact (Complex.imCLM.integral_comp_comm hf.1).symm

private lemma intervalIntegral_re {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact (Complex.reCLM.integral_comp_comm hf.1).symm

/-- Three-sided top-and-sides contour integral over `[ctr - ρ, ctr + ρ] × [η, ρ]`. -/
private def boxTop3 (M : ℂ → ℂ) (ctr ρ η : ℝ) : ℂ :=
  (∫ x in (ctr - ρ)..(ctr + ρ), M ((x : ℂ) + (ρ : ℂ) * Complex.I))
  - Complex.I * (∫ y in η..ρ, M (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I))
  + Complex.I * (∫ y in η..ρ, M (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I))

private lemma hasDerivAt_arctan_div {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.arctan (x / ρ)) (ρ / (t ^ 2 + ρ ^ 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ => x / ρ) (1 / ρ) t := by
    simpa using (hasDerivAt_id t).div_const ρ
  have h2 := (Real.hasDerivAt_arctan (t / ρ)).comp t h1
  refine h2.congr_deriv ?_
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  have hden : t ^ 2 + ρ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hden2 : 1 + (t / ρ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp [hρ0, hden, hden2]
  ring

private lemma integral_arctan_quarter {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in (0 : ℝ)..ρ, ρ / (t ^ 2 + ρ ^ 2) = Real.pi / 4 := by
  have hcont : Continuous (fun t : ℝ => ρ / (t ^ 2 + ρ ^ 2)) :=
    continuous_const.div ((continuous_id.pow 2).add continuous_const)
      (fun t => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hρ)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_arctan_div hρ t)
    (hcont.intervalIntegrable 0 ρ)]
  rw [div_self (ne_of_gt hρ), zero_div, Real.arctan_one, Real.arctan_zero, sub_zero]

private lemma integral_arctan_half {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in (-ρ)..ρ, ρ / (t ^ 2 + ρ ^ 2) = Real.pi / 2 := by
  have hcont : Continuous (fun t : ℝ => ρ / (t ^ 2 + ρ ^ 2)) :=
    continuous_const.div ((continuous_id.pow 2).add continuous_const)
      (fun t => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hρ)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_arctan_div hρ t)
    (hcont.intervalIntegrable (-ρ) ρ)]
  rw [div_self (ne_of_gt hρ), neg_div, div_self (ne_of_gt hρ),
    Real.arctan_neg, Real.arctan_one]
  ring

private lemma inv_re_add_im_I (u v : ℝ) :
    (((u : ℂ) + (v : ℂ) * Complex.I)⁻¹).re = u / (u ^ 2 + v ^ 2) := by
  rw [Complex.inv_re]
  simp [Complex.normSq_apply, sq]

private lemma inv_im_add_im_I (u v : ℝ) :
    (((u : ℂ) + (v : ℂ) * Complex.I)⁻¹).im = -(v / (u ^ 2 + v ^ 2)) := by
  rw [Complex.inv_im]
  simp [Complex.normSq_apply, sq, neg_div]

private lemma boxTop3_inv_im (ctr : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (boxTop3 (fun z => (z - (ctr : ℂ))⁻¹) ctr ρ 0).im = -Real.pi := by
  unfold boxTop3
  have h1 : IntervalIntegrable (fun x : ℝ => (((x : ℂ) + (ρ : ℂ) * Complex.I) - (ctr : ℂ))⁻¹)
      volume (ctr - ρ) (ctr + ρ) := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ ?_ ?_
    · exact (Complex.continuous_ofReal.add continuous_const).sub continuous_const
    · intro x h0
      have him := congrArg Complex.im h0
      simp at him
      linarith
  have h2 : IntervalIntegrable (fun y : ℝ => ((((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ))⁻¹)
      volume 0 ρ := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ ?_ ?_
    · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
    · intro y h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
  have h3 : IntervalIntegrable (fun y : ℝ => ((((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ))⁻¹)
      volume 0 ρ := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ ?_ ?_
    · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
    · intro y h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  rw [intervalIntegral_im (by linarith) h1,
      intervalIntegral_re (le_of_lt hρ) h2,
      intervalIntegral_re (le_of_lt hρ) h3]
  have htop : (∫ x in (ctr - ρ)..(ctr + ρ), ((((x : ℂ) + (ρ : ℂ) * Complex.I) - (ctr : ℂ))⁻¹).im) =
      -(Real.pi / 2) := by
    have heq : (fun x : ℝ => ((((x : ℂ) + (ρ : ℂ) * Complex.I) - (ctr : ℂ))⁻¹).im) =
        fun x : ℝ => -(ρ / ((x - ctr) ^ 2 + ρ ^ 2)) := by
      funext x
      have hsub : ((x : ℂ) + (ρ : ℂ) * Complex.I) - (ctr : ℂ) =
          (((x - ctr : ℝ) : ℂ) + (ρ : ℂ) * Complex.I) := by push_cast; ring
      rw [hsub, inv_im_add_im_I]
    rw [heq, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_right (fun t : ℝ => ρ / (t ^ 2 + ρ ^ 2)) ctr]
    have hl : ctr - ρ - ctr = -ρ := by ring
    have hr : ctr + ρ - ctr = ρ := by ring
    rw [hl, hr, integral_arctan_half hρ]
  have hright : (∫ y in (0 : ℝ)..ρ, (((((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ))⁻¹).re) =
      Real.pi / 4 := by
    have heq : (fun y : ℝ => (((((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ))⁻¹).re) =
        fun y : ℝ => ρ / (y ^ 2 + ρ ^ 2) := by
      funext y
      have hsub : (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ) =
          ((ρ : ℂ) + (y : ℂ) * Complex.I) := by push_cast; ring
      rw [hsub, inv_re_add_im_I, add_comm (ρ ^ 2)]
    rw [heq, integral_arctan_quarter hρ]
  have hleft : (∫ y in (0 : ℝ)..ρ, (((((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ))⁻¹).re) =
      -(Real.pi / 4) := by
    have heq : (fun y : ℝ => (((((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ))⁻¹).re) =
        fun y : ℝ => -(ρ / (y ^ 2 + ρ ^ 2)) := by
      funext y
      have hsub : (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ) =
          (((-ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by push_cast; ring
      rw [hsub, inv_re_add_im_I]
      ring
    rw [heq, intervalIntegral.integral_neg, integral_arctan_quarter hρ]
  rw [htop, hright, hleft]
  ring

private lemma boxTop3_const_mul_inv_im (ctr c_val : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (boxTop3 (fun z => (c_val : ℂ) * (z - (ctr : ℂ))⁻¹) ctr ρ 0).im = -Real.pi * c_val := by
  have hscale : boxTop3 (fun z => (c_val : ℂ) * (z - (ctr : ℂ))⁻¹) ctr ρ 0 =
      (c_val : ℂ) * boxTop3 (fun z => (z - (ctr : ℂ))⁻¹) ctr ρ 0 := by
    unfold boxTop3
    simp only [intervalIntegral.integral_const_mul]
    ring
  rw [hscale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      boxTop3_inv_im ctr hρ]
  ring

/-! ### Part 3: Vertical segment integrability and limit `η ↓ 0` -/

private lemma vertical_integrable_and_bound
    {M : ℂ → ℂ} {P : Finset ℝ}
    (hM_holo : DifferentiableOn ℂ M {z : ℂ | 0 < z.im})
    (hM_loc_bd : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Set.Icc a b, x ∉ P) →
      ∃ B : ℝ, ∀ x ∈ Set.Icc a b, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ‖M (x + η * Complex.I)‖ ≤ B)
    {c₀ ρ : ℝ} (hc₀ : c₀ ∉ P) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ y ∈ Set.Ioc (0 : ℝ) ρ, ‖M ((c₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B) ∧
      IntervalIntegrable (fun y : ℝ => M ((c₀ : ℂ) + (y : ℂ) * Complex.I)) volume 0 ρ := by
  obtain ⟨B₁, hB₁⟩ := hM_loc_bd c₀ c₀ le_rfl (fun x hx => by
    have : x = c₀ := le_antisymm hx.2 hx.1
    exact this ▸ hc₀)
  have hcont_pos : ContinuousOn (fun y : ℝ => M ((c₀ : ℂ) + (y : ℂ) * Complex.I)) (Set.Ioi 0) := by
    refine hM_holo.continuousOn.comp ?_ ?_
    · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    · intro y hy
      show 0 < ((c₀ : ℂ) + (y : ℂ) * Complex.I).im
      simpa using hy
  have hB₂_ex : ∃ B₂ : ℝ, ∀ y ∈ Set.Icc (min 1 ρ) ρ, ‖M ((c₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B₂ := by
    have hcomp : IsCompact (Set.Icc (min 1 ρ) ρ) := isCompact_Icc
    have hsub : Set.Icc (min 1 ρ) ρ ⊆ Set.Ioi 0 := fun y hy =>
      lt_of_lt_of_le (lt_min zero_lt_one hρ) hy.1
    obtain ⟨B₂, hB₂⟩ := hcomp.exists_bound_of_continuousOn (hcont_pos.mono hsub)
    exact ⟨B₂, hB₂⟩
  obtain ⟨B₂, hB₂⟩ := hB₂_ex
  let B : ℝ := max (max B₁ B₂) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hbound : ∀ y ∈ Set.Ioc (0 : ℝ) ρ, ‖M ((c₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B := by
    intro y hy
    by_cases hy1 : y ≤ 1
    · exact (hB₁ c₀ ⟨le_rfl, le_rfl⟩ y ⟨hy.1, hy1⟩).trans
        ((le_max_left B₁ B₂).trans (le_max_left _ 0))
    · have hmin : min 1 ρ ≤ y := (min_le_left 1 ρ).trans (le_of_not_ge hy1)
      exact (hB₂ y ⟨hmin, hy.2⟩).trans ((le_max_right B₁ B₂).trans (le_max_left _ 0))
  have hmeas : AEStronglyMeasurable (fun y : ℝ => M ((c₀ : ℂ) + (y : ℂ) * Complex.I))
      (volume.restrict (Set.Ioc 0 ρ)) := by
    have hsub : Set.Ioc (0 : ℝ) ρ ⊆ Set.Ioi 0 := fun y hy => hy.1
    exact (hcont_pos.mono hsub).aestronglyMeasurable measurableSet_Ioc
  have hint_ioc : IntegrableOn (fun y : ℝ => M ((c₀ : ℂ) + (y : ℂ) * Complex.I)) (Set.Ioc 0 ρ) volume := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B))
      hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hbound y hy
  refine ⟨B, hB_nn, hbound, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hρ)]
  exact hint_ioc

private lemma vertical_tendsto_zero
    {M : ℂ → ℂ} {P : Finset ℝ}
    (hM_holo : DifferentiableOn ℂ M {z : ℂ | 0 < z.im})
    (hM_loc_bd : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Set.Icc a b, x ∉ P) →
      ∃ B : ℝ, ∀ x ∈ Set.Icc a b, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ‖M (x + η * Complex.I)‖ ≤ B)
    {c₀ ρ : ℝ} (hc₀ : c₀ ∉ P) (hρ : 0 < ρ) :
    Tendsto (fun η : ℝ => ∫ y in η..ρ, M ((c₀ : ℂ) + (y : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ y in (0 : ℝ)..ρ, M ((c₀ : ℂ) + (y : ℂ) * Complex.I))) := by
  obtain ⟨B, hB_nn, hbound, hint⟩ := vertical_integrable_and_bound hM_holo hM_loc_bd hc₀ hρ
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min ρ (ε / (B + 1)), lt_min hρ (div_pos hε (by linarith)), ?_⟩
  intro η hη_pos hη_dist
  rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos] at hη_dist
  have hη_le_ρ : η ≤ ρ := le_of_lt (lt_of_lt_of_le hη_dist (min_le_left _ _))
  have hη_lt_eps : η < ε / (B + 1) := lt_of_lt_of_le hη_dist (min_le_right _ _)
  have hint0η : IntervalIntegrable (fun y : ℝ => M ((c₀ : ℂ) + (y : ℂ) * Complex.I)) volume 0 η :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (le_of_lt hρ)]; exact ⟨le_of_lt hη_pos, hη_le_ρ⟩))
  have hintηρ : IntervalIntegrable (fun y : ℝ => M ((c₀ : ℂ) + (y : ℂ) * Complex.I)) volume η ρ :=
    hint.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le (le_of_lt hρ)]; exact ⟨le_of_lt hη_pos, hη_le_ρ⟩))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint0η hintηρ
  rw [dist_eq_norm, ← hsplit,
      show (∫ y in η..ρ, M ((c₀ : ℂ) + (y : ℂ) * Complex.I)) -
          ((∫ x in (0 : ℝ)..η, M ((c₀ : ℂ) + (x : ℂ) * Complex.I)) +
           ∫ x in η..ρ, M ((c₀ : ℂ) + (x : ℂ) * Complex.I)) =
        -(∫ x in (0 : ℝ)..η, M ((c₀ : ℂ) + (x : ℂ) * Complex.I)) by ring,
      norm_neg]
  rw [intervalIntegral.integral_of_le (le_of_lt hη_pos)]
  have hnorm : ‖∫ y in Set.Ioc 0 η, M ((c₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      B * (volume.real (Set.Ioc (0 : ℝ) η)) := by
    apply MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae' measure_Ioc_lt_top
    filter_upwards with y hy
    exact hbound y ⟨hy.1, hy.2.trans hη_le_ρ⟩
  rw [Real.volume_real_Ioc_of_le (le_of_lt hη_pos), sub_zero] at hnorm
  have hB1 : 0 < B + 1 := by linarith
  have hlt : B * η < ε := by
    have h1 : B * η ≤ (B + 1) * η := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hη_pos)
    have h2 : (B + 1) * η < ε := (lt_div_iff₀' hB1).mp hη_lt_eps
    linarith
  linarith

private lemma boxTop3_tendsto_zero
    {M : ℂ → ℂ} {P : Finset ℝ}
    (hM_holo : DifferentiableOn ℂ M {z : ℂ | 0 < z.im})
    (hM_loc_bd : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Set.Icc a b, x ∉ P) →
      ∃ B : ℝ, ∀ x ∈ Set.Icc a b, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ‖M (x + η * Complex.I)‖ ≤ B)
    {ctr ρ : ℝ} (hρ : 0 < ρ) (hplus : ctr + ρ ∉ P) (hminus : ctr - ρ ∉ P) :
    Tendsto (fun η : ℝ => boxTop3 M ctr ρ η) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (boxTop3 M ctr ρ 0)) := by
  unfold boxTop3
  have h1 := vertical_tendsto_zero hM_holo hM_loc_bd hplus hρ
  have h2 := vertical_tendsto_zero hM_holo hM_loc_bd hminus hρ
  exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)).add
    (tendsto_const_nhds.mul h2))

/-! ### Part 4: Box error bound `boxTop3 M - c * boxTop3 (1/(z - ctr))` -/

private lemma boxTop3_approx_bound
    {M : ℂ → ℂ} {P : Finset ℝ}
    (hM_holo : DifferentiableOn ℂ M {z : ℂ | 0 < z.im})
    (hM_loc_bd : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Set.Icc a b, x ∉ P) →
      ∃ B : ℝ, ∀ x ∈ Set.Icc a b, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ‖M (x + η * Complex.I)‖ ≤ B)
    {ctr ρ c_val ε : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hplus : ctr + ρ ∉ P) (hminus : ctr - ρ ∉ P)
    (htop : ∀ x ∈ Set.Icc (ctr - ρ) (ctr + ρ),
      ‖(((x : ℂ) + (ρ : ℂ) * Complex.I) - (ctr : ℂ)) * M ((x : ℂ) + (ρ : ℂ) * Complex.I) - (c_val : ℂ)‖ ≤ ε)
    (hright : ∀ y ∈ Set.Ioc (0 : ℝ) ρ,
      ‖((((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ)) * M (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (c_val : ℂ)‖ ≤ ε)
    (hleft : ∀ y ∈ Set.Ioc (0 : ℝ) ρ,
      ‖((((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ)) * M (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (c_val : ℂ)‖ ≤ ε) :
    |(boxTop3 M ctr ρ 0).im - (-Real.pi * c_val)| ≤ 4 * ε := by
  rw [← boxTop3_const_mul_inv_im ctr c_val hρ]
  have habs : |(boxTop3 M ctr ρ 0).im - (boxTop3 (fun z => (c_val : ℂ) * (z - (ctr : ℂ))⁻¹) ctr ρ 0).im| ≤
      ‖boxTop3 M ctr ρ 0 - boxTop3 (fun z => (c_val : ℂ) * (z - (ctr : ℂ))⁻¹) ctr ρ 0‖ := by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  refine habs.trans ?_
  let g : ℂ → ℂ := fun z => (c_val : ℂ) * (z - (ctr : ℂ))⁻¹
  have hM_top : IntervalIntegrable (fun x : ℝ => M ((x : ℂ) + (ρ : ℂ) * Complex.I)) volume (ctr - ρ) (ctr + ρ) := by
    apply ContinuousOn.intervalIntegrable
    refine hM_holo.continuousOn.comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
    intro x _; show 0 < ((x : ℂ) + (ρ : ℂ) * Complex.I).im; simpa using hρ
  have hg_top : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (ρ : ℂ) * Complex.I)) volume (ctr - ρ) (ctr + ρ) := by
    apply Continuous.intervalIntegrable
    refine continuous_const.mul (Continuous.inv₀
      ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun x h0 => ?_)
    have him := congrArg Complex.im h0; simp at him; linarith
  have hM_r := (vertical_integrable_and_bound hM_holo hM_loc_bd hplus hρ).choose_spec.2.2
  have hM_l := (vertical_integrable_and_bound hM_holo hM_loc_bd hminus hρ).choose_spec.2.2
  have hg_r : IntervalIntegrable (fun y : ℝ => g (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume 0 ρ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.mul (Continuous.inv₀
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) fun y h0 => ?_)
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hg_l : IntervalIntegrable (fun y : ℝ => g (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume 0 ρ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.mul (Continuous.inv₀
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) fun y h0 => ?_)
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hdiff : boxTop3 M ctr ρ 0 - boxTop3 g ctr ρ 0 =
      (∫ x in (ctr - ρ)..(ctr + ρ), (M ((x : ℂ) + (ρ : ℂ) * Complex.I) - g ((x : ℂ) + (ρ : ℂ) * Complex.I)))
      - Complex.I * (∫ y in (0 : ℝ)..ρ, (M (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - g (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      + Complex.I * (∫ y in (0 : ℝ)..ρ, (M (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - g (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    unfold boxTop3
    rw [intervalIntegral.integral_sub hM_top hg_top,
        intervalIntegral.integral_sub hM_r hg_r,
        intervalIntegral.integral_sub hM_l hg_l]
    ring
  rw [hdiff]
  have hpt : ∀ z : ℂ, ρ ≤ ‖z - (ctr : ℂ)‖ → ‖(z - (ctr : ℂ)) * M z - (c_val : ℂ)‖ ≤ ε →
      ‖M z - g z‖ ≤ ε / ρ := by
    intro z hzn hzm
    have hz0 : z - (ctr : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hzn
      linarith
    have hrew : M z - g z = ((z - (ctr : ℂ)) * M z - (c_val : ℂ)) / (z - (ctr : ℂ)) := by
      dsimp only [g]
      field_simp [hz0]
    rw [hrew, norm_div]
    exact div_le_div₀ hε hzm hρ hzn
  have hnt : ‖∫ x in (ctr - ρ)..(ctr + ρ), (M ((x : ℂ) + (ρ : ℂ) * Complex.I) - g ((x : ℂ) + (ρ : ℂ) * Complex.I))‖ ≤
      2 * ε := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae'
      (μ := volume) (s := Set.Ioc (ctr - ρ) (ctr + ρ)) (C := ε / ρ)
      (measure_Ioc_lt_top (μ := volume)) (by
        filter_upwards with x hx
        apply hpt
        · have him : (((x : ℂ) + (ρ : ℂ) * Complex.I) - (ctr : ℂ)).im = ρ := by simp
          calc ρ = |(((x : ℂ) + (ρ : ℂ) * Complex.I) - (ctr : ℂ)).im| := by rw [him, abs_of_pos hρ]
            _ ≤ ‖((x : ℂ) + (ρ : ℂ) * Complex.I) - (ctr : ℂ)‖ := Complex.abs_im_le_norm _
        · exact htop x ⟨le_of_lt hx.1, hx.2⟩)
    rw [Real.volume_real_Ioc_of_le (by linarith)] at hb
    have hsimp : ε / ρ * (ctr + ρ - (ctr - ρ)) = 2 * ε := by
      have hρ0 : ρ ≠ 0 := ne_of_gt hρ
      field_simp [hρ0]; ring
    linarith
  have hnr : ‖∫ y in (0 : ℝ)..ρ, (M (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - g (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      ε := by
    rw [intervalIntegral.integral_of_le (le_of_lt hρ)]
    have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae'
      (μ := volume) (s := Set.Ioc (0 : ℝ) ρ) (C := ε / ρ)
      (measure_Ioc_lt_top (μ := volume)) (by
        filter_upwards with y hy
        apply hpt
        · have hre : ((((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ)).re = ρ := by simp
          calc ρ = |((((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ)).re| := by rw [hre, abs_of_pos hρ]
            _ ≤ ‖(((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ)‖ := Complex.abs_re_le_norm _
        · exact hright y hy)
    rw [Real.volume_real_Ioc_of_le (le_of_lt hρ), sub_zero, div_mul_cancel₀ _ (ne_of_gt hρ)] at hb
    exact hb
  have hnl : ‖∫ y in (0 : ℝ)..ρ, (M (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - g (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      ε := by
    rw [intervalIntegral.integral_of_le (le_of_lt hρ)]
    have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae'
      (μ := volume) (s := Set.Ioc (0 : ℝ) ρ) (C := ε / ρ)
      (measure_Ioc_lt_top (μ := volume)) (by
        filter_upwards with y hy
        apply hpt
        · have hre : ((((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ)).re = -ρ := by simp
          calc ρ = |((((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ)).re| := by
                rw [hre, abs_neg, abs_of_pos hρ]
            _ ≤ ‖(((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (ctr : ℂ)‖ := Complex.abs_re_le_norm _
        · exact hleft y hy)
    rw [Real.volume_real_Ioc_of_le (le_of_lt hρ), sub_zero, div_mul_cancel₀ _ (ne_of_gt hρ)] at hb
    exact hb
  calc
    ‖(∫ x in (ctr - ρ)..(ctr + ρ), (M ((x : ℂ) + (ρ : ℂ) * Complex.I) - g ((x : ℂ) + (ρ : ℂ) * Complex.I)))
        - Complex.I * (∫ y in (0 : ℝ)..ρ, (M (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - g (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
        + Complex.I * (∫ y in (0 : ℝ)..ρ, (M (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - g (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))‖
      ≤ ‖(∫ x in (ctr - ρ)..(ctr + ρ), (M ((x : ℂ) + (ρ : ℂ) * Complex.I) - g ((x : ℂ) + (ρ : ℂ) * Complex.I)))
          - Complex.I * (∫ y in (0 : ℝ)..ρ, (M (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - g (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))‖
        + ‖Complex.I * (∫ y in (0 : ℝ)..ρ, (M (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - g (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))‖ :=
          norm_add_le _ _
    _ ≤ ‖∫ x in (ctr - ρ)..(ctr + ρ), (M ((x : ℂ) + (ρ : ℂ) * Complex.I) - g ((x : ℂ) + (ρ : ℂ) * Complex.I))‖
        + ‖Complex.I * (∫ y in (0 : ℝ)..ρ, (M (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - g (((ctr + ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))‖
        + ‖Complex.I * (∫ y in (0 : ℝ)..ρ, (M (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - g (((ctr - ρ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ 2 * ε + ε + ε := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
          linarith
    _ = 4 * ε := by ring

/-! ### Part 5: Recursive notched horizontal strip decomposition -/

/-- Valid strictly-separated list of poles `L` inside `(a, b)` with notch radius `r`. -/
private def ValidNotches (a b r : ℝ) : List ℝ → Prop
  | [] => a < b
  | lam :: rest => a < lam - r ∧ ValidNotches (lam + r) b r rest

private lemma validNotches_of_pairwise {a b r : ℝ} (hr : 0 < r) :
    ∀ (L : List ℝ), a < b → L.Pairwise (fun x y => x + r < y - r) →
      (∀ lam ∈ L, a < lam - r ∧ lam + r < b) → ValidNotches a b r L
  | [], hab, _, _ => hab
  | lam :: rest, _, hpw, hmem => by
    have hlam := hmem lam (List.mem_cons_self ..)
    refine ⟨hlam.1, ?_⟩
    rw [List.pairwise_cons] at hpw
    exact validNotches_of_pairwise hr rest hlam.2 hpw.2 (fun μ hμ =>
      ⟨hpw.1 μ hμ, (hmem μ (List.mem_cons_of_mem lam hμ)).2⟩)

private def stripGoodSum (f : ℝ → ℂ) (r : ℝ) : ℝ → ℝ → List ℝ → ℂ
  | a, b, [] => ∫ x in a..b, f x
  | a, b, lam :: rest => (∫ x in a..(lam - r), f x) + stripGoodSum f r (lam + r) b rest

private def stripGoodSumReal (f : ℝ → ℝ) (r : ℝ) : ℝ → ℝ → List ℝ → ℝ
  | a, b, [] => ∫ x in a..b, f x
  | a, b, lam :: rest => (∫ x in a..(lam - r), f x) + stripGoodSumReal f r (lam + r) b rest

private def goodSet (r : ℝ) : ℝ → ℝ → List ℝ → Set ℝ
  | a, b, [] => Set.Ioc a b
  | a, b, lam :: rest => Set.Ioc a (lam - r) ∪ goodSet r (lam + r) b rest

private lemma rect_cauchy_uhp {M : ℂ → ℂ} (hM : DifferentiableOn ℂ M {z : ℂ | 0 < z.im})
    {u v y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₁₂ : y₁ ≤ y₂) :
    (∫ x in u..v, M ((x : ℂ) + (y₁ : ℂ) * Complex.I)) =
      (∫ x in u..v, M ((x : ℂ) + (y₂ : ℂ) * Complex.I))
      - Complex.I * (∫ y in y₁..y₂, M ((v : ℂ) + (y : ℂ) * Complex.I))
      + Complex.I * (∫ y in y₁..y₂, M ((u : ℂ) + (y : ℂ) * Complex.I)) := by
  let z : ℂ := (u : ℂ) + (y₁ : ℂ) * Complex.I
  let w : ℂ := (v : ℂ) + (y₂ : ℂ) * Complex.I
  have hdiff : DifferentiableOn ℂ M ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    refine hM.mono ?_
    intro s hs
    show 0 < s.im
    have him : s.im ∈ [[z.im, w.im]] := hs.2
    have hz_im : z.im = y₁ := by simp [z]
    have hw_im : w.im = y₂ := by simp [w]
    rw [hz_im, hw_im, Set.uIcc_of_le hy₁₂] at him
    exact lt_of_lt_of_le hy₁ him.1
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn M z w hdiff
  simp only [z, w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul] at hc
  linear_combination hc

private lemma stripGoodSum_cauchy {M : ℂ → ℂ} (hM : DifferentiableOn ℂ M {z : ℂ | 0 < z.im})
    {r η : ℝ} (hη : 0 < η) (hηr : η ≤ r) :
    ∀ {a b : ℝ} (L : List ℝ), ValidNotches a b r L →
      stripGoodSum (fun x => M ((x : ℂ) + (η : ℂ) * Complex.I)) r a b L =
        (∫ x in a..b, M ((x : ℂ) + (r : ℂ) * Complex.I))
        - Complex.I * (∫ y in η..r, M ((b : ℂ) + (y : ℂ) * Complex.I))
        + Complex.I * (∫ y in η..r, M ((a : ℂ) + (y : ℂ) * Complex.I))
        - (L.map (fun lam => boxTop3 M lam r η)).sum
  | a, b, [], _ => by
    simp only [stripGoodSum, List.map_nil, List.sum_nil, sub_zero]
    exact rect_cauchy_uhp hM hη hηr
  | a, b, lam :: rest, ⟨h1, hrest⟩ => by
    simp only [stripGoodSum, List.map_cons, List.sum_cons]
    have hleft := rect_cauchy_uhp hM hη hηr (u := a) (v := lam - r)
    have hih := stripGoodSum_cauchy hM hη hηr rest hrest
    have hr : 0 < r := lt_of_lt_of_le hη hηr
    have hcont : Continuous (fun x : ℝ => M ((x : ℂ) + (r : ℂ) * Complex.I)) := by
      have hcomp : ContinuousOn (fun x : ℝ => M ((x : ℂ) + (r : ℂ) * Complex.I)) Set.univ :=
        hM.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
          (fun x _ => by show 0 < ((x : ℂ) + (r : ℂ) * Complex.I).im; simpa using hr)
      exact continuousOn_univ.mp hcomp
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := a) (b := lam - r) (c := lam + r)
      (hcont.intervalIntegrable a (lam - r)) (hcont.intervalIntegrable (lam - r) (lam + r))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := a) (b := lam + r) (c := b)
      (hcont.intervalIntegrable a (lam + r)) (hcont.intervalIntegrable (lam + r) b)
    rw [hleft, hih]
    unfold boxTop3
    linear_combination hsplit1 + hsplit2

private lemma validNotches_lt {r : ℝ} (hr : 0 < r) :
    ∀ {a b : ℝ} (L : List ℝ), ValidNotches a b r L → a < b
  | _, _, [], hab => hab
  | _, _, _ :: rest, ⟨h1, hrest⟩ => lt_trans h1 (lt_trans (by linarith) (validNotches_lt hr rest hrest))

private lemma validNotches_head_lt {r : ℝ} (hr : 0 < r) :
    ∀ {a b : ℝ} (L : List ℝ), ValidNotches a b r L → ∀ μ ∈ L, a < μ - r
  | _, _, [], _, _, h => by cases h
  | _, _, lam :: rest, ⟨h1, hrest⟩, μ, hμ => by
    rcases List.mem_cons.mp hμ with rfl | hμ'
    · exact h1
    · exact lt_trans h1 (lt_trans (by linarith) (validNotches_head_lt hr rest hrest μ hμ'))

private lemma goodSet_subset_Ioc {r : ℝ} (hr : 0 < r) :
    ∀ {a b : ℝ} (L : List ℝ), ValidNotches a b r L → goodSet r a b L ⊆ Set.Ioc a b
  | a, b, [], _ => Subset.rfl
  | a, b, lam :: rest, ⟨h1, hrest⟩ => by
    have hsub := goodSet_subset_Ioc hr rest hrest
    have hlt : lam + r < b := validNotches_lt hr rest hrest
    intro x hx
    rcases hx with hx | hx
    · exact ⟨hx.1, hx.2.trans (by linarith)⟩
    · have hx' := hsub hx
      exact ⟨lt_trans h1 (lt_trans (by linarith) hx'.1), hx'.2⟩

private lemma goodSet_measurable {r : ℝ} :
    ∀ {a b : ℝ} (L : List ℝ), MeasurableSet (goodSet r a b L)
  | _, _, [] => measurableSet_Ioc
  | _, _, _ :: rest => measurableSet_Ioc.union (goodSet_measurable rest)

private lemma goodSet_eq_sdiff {r : ℝ} (hr : 0 < r) :
    ∀ {a b : ℝ} (L : List ℝ), ValidNotches a b r L →
      goodSet r a b L = Set.Ioc a b \ ⋃ lam ∈ L, Set.Ioc (lam - r) (lam + r)
  | a, b, [], _ => by simp [goodSet]
  | a, b, lam :: rest, ⟨h1, hrest⟩ => by
    have hlt_b : lam + r < b := validNotches_lt hr rest hrest
    have hih := goodSet_eq_sdiff hr rest hrest
    have hrest_gt : ∀ μ ∈ rest, lam + r < μ - r := validNotches_head_lt hr rest hrest
    ext x
    simp only [goodSet, Set.mem_union, Set.mem_sdiff, Set.mem_Ioc, Set.mem_iUnion,
      List.mem_cons, exists_prop, not_exists, not_and]
    rw [hih]
    simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · rintro (⟨hax, hxl⟩ | ⟨⟨hlx, hxb⟩, hnot⟩)
      · refine ⟨⟨hax, by linarith⟩, fun μ hμ => ?_⟩
        rcases hμ with rfl | hμ
        · intro hgt; linarith
        · intro hgt; have := hrest_gt μ hμ; linarith
      · refine ⟨⟨by linarith, hxb⟩, fun μ hμ => ?_⟩
        rcases hμ with rfl | hμ
        · intro _ hle; linarith
        · exact hnot μ hμ
    · rintro ⟨⟨hax, hxb⟩, hnot⟩
      by_cases hxl : x ≤ lam - r
      · exact Or.inl ⟨hax, hxl⟩
      · right
        have hgt : lam - r < x := lt_of_not_ge hxl
        have hlx : lam + r < x := by
          by_contra hle
          exact hnot lam (Or.inl rfl) hgt (le_of_not_gt hle)
        exact ⟨⟨hlx, hxb⟩, fun μ hμ => hnot μ (Or.inr hμ)⟩

private lemma goodSet_disjoint_P {P : Finset ℝ} {r : ℝ} (hr : 0 < r)
    {a b : ℝ} {L : List ℝ} (hL : ∀ lam ∈ P, lam ∈ L) (hv : ValidNotches a b r L) :
    ∀ x ∈ goodSet r a b L, x ∉ P := by
  rw [goodSet_eq_sdiff hr L hv]
  intro x hx hxP
  have hmem : x ∈ ⋃ lam ∈ L, Set.Ioc (lam - r) (lam + r) := by
    refine Set.mem_iUnion₂.mpr ⟨x, hL x hxP, ?_⟩
    exact ⟨by linarith, by linarith⟩
  exact hx.2 hmem

private lemma stripGoodSum_tendsto_zero
    {M : ℂ → ℂ} {k : ℝ → ℝ} {P : Finset ℝ}
    (hM_holo : DifferentiableOn ℂ M {z : ℂ | 0 < z.im})
    (hk_meas : Measurable k)
    (hM_bdry : ∀ a : ℝ, a ∉ P →
      Tendsto (fun η : ℝ => -(M ((a : ℂ) + (η : ℂ) * Complex.I)).im)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * k a)))
    (hM_loc_bd : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Set.Icc a b, x ∉ P) →
      ∃ B : ℝ, ∀ x ∈ Set.Icc a b, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ‖M ((x : ℂ) + (η : ℂ) * Complex.I)‖ ≤ B)
    {r : ℝ} (hr : 0 < r) :
    ∀ {a b : ℝ} (L : List ℝ), ValidNotches a b r L →
      (∀ x ∈ goodSet r a b L, x ∉ P) →
      (∀ lam ∈ P, lam ∉ Set.Icc a b ∨ lam ∈ L) →
      IntegrableOn k (goodSet r a b L) volume ∧
      Tendsto (fun η : ℝ => -(stripGoodSum (fun x => M ((x : ℂ) + (η : ℂ) * Complex.I)) r a b L).im)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.pi * ∫ x in goodSet r a b L, k x)) := by
  have hseg : ∀ (u v : ℝ), u < v → (∀ x ∈ Set.Icc u v, x ∉ P) →
      IntegrableOn k (Set.Ioc u v) volume ∧
      Tendsto (fun η : ℝ => -(∫ x in u..v, M ((x : ℂ) + (η : ℂ) * Complex.I)).im)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.pi * ∫ x in Set.Ioc u v, k x)) := by
    intro u v huv hdisj
    obtain ⟨B, hB⟩ := hM_loc_bd u v (le_of_lt huv) hdisj
    have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hB u ⟨le_rfl, le_of_lt huv⟩ 1 ⟨zero_lt_one, le_rfl⟩)
    have hk_bd : ∀ x ∈ Set.Icc u v, ‖k x‖ ≤ B / Real.pi := by
      intro x hx
      have hlim := hM_bdry x (hdisj x hx)
      have hle : |Real.pi * k x| ≤ B := by
        have hnorm_lim : Tendsto (fun η : ℝ => |-(M ((x : ℂ) + (η : ℂ) * Complex.I)).im|)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds |Real.pi * k x|) :=
          continuous_abs.continuousAt.tendsto.comp hlim
        apply le_of_tendsto hnorm_lim
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
        rw [abs_neg]
        exact (Complex.abs_im_le_norm _).trans (hB x hx η ⟨hη.1, le_of_lt hη.2⟩)
      rw [Real.norm_eq_abs, le_div_iff₀ Real.pi_pos, mul_comm]
      rwa [abs_mul, abs_of_pos Real.pi_pos] at hle
    have hk_int : IntegrableOn k (Set.Ioc u v) volume := by
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B / Real.pi))
        hk_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hk_bd x ⟨le_of_lt hx.1, hx.2⟩
    refine ⟨hk_int, ?_⟩
    have heq_ev : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
        -(∫ x in u..v, M ((x : ℂ) + (η : ℂ) * Complex.I)).im =
          ∫ x in u..v, -(M ((x : ℂ) + (η : ℂ) * Complex.I)).im := by
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hcont : ContinuousOn (fun x : ℝ => M ((x : ℂ) + (η : ℂ) * Complex.I)) (Set.uIcc u v) :=
        hM_holo.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
          (fun x _ => by show 0 < ((x : ℂ) + (η : ℂ) * Complex.I).im; simpa using hη)
      rw [intervalIntegral_im (le_of_lt huv) hcont.intervalIntegrable, ← intervalIntegral.integral_neg]
    rw [tendsto_congr' heq_ev]
    have htarget : Real.pi * ∫ x in Set.Ioc u v, k x = ∫ x in u..v, Real.pi * k x := by
      rw [intervalIntegral.integral_of_le (le_of_lt huv), MeasureTheory.integral_const_mul]
    rw [htarget]
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hcont : ContinuousOn (fun x : ℝ => -(M ((x : ℂ) + (η : ℂ) * Complex.I)).im) (Set.uIoc u v) :=
        (continuous_neg.comp_continuousOn (Complex.continuous_im.comp_continuousOn
          (hM_holo.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
            (fun x _ => by show 0 < ((x : ℂ) + (η : ℂ) * Complex.I).im; simpa using hη))))
      exact hcont.aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
      filter_upwards with x hx
      rw [Set.uIoc_of_le (le_of_lt huv)] at hx
      rw [Real.norm_eq_abs, abs_neg]
      exact (Complex.abs_im_le_norm _).trans (hB x ⟨le_of_lt hx.1, hx.2⟩ η ⟨hη.1, le_of_lt hη.2⟩)
    · exact intervalIntegrable_const
    · filter_upwards with x hx
      rw [Set.uIoc_of_le (le_of_lt huv)] at hx
      exact hM_bdry x (hdisj x ⟨le_of_lt hx.1, hx.2⟩)
  intro a b L
  induction L generalizing a with
  | nil =>
    intro hab _ hP_in
    have hdisj : ∀ x ∈ Set.Icc a b, x ∉ P := by
      intro x hx hxP
      rcases hP_in x hxP with hnot | hmem
      · exact hnot hx
      · cases hmem
    exact hseg a b hab hdisj
  | cons lam rest ih =>
    intro ⟨h1, hrest⟩ hdisj_g hP_in
    have hlt_b : lam + r < b := validNotches_lt hr rest hrest
    have hrest_gt : ∀ μ ∈ rest, lam + r < μ - r := validNotches_head_lt hr rest hrest
    have hdisj_left : ∀ x ∈ Set.Icc a (lam - r), x ∉ P := by
      intro x hx hxP
      rcases hP_in x hxP with hnot | hmem
      · exact hnot ⟨hx.1, by linarith [hx.2, hlt_b, hr]⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · linarith [hx.2]
        · have := hrest_gt x hmem'; linarith [hx.2]
    have h1_res := hseg a (lam - r) h1 hdisj_left
    have hrest_res := ih (a := lam + r) hrest
      (fun x hx => hdisj_g x (Or.inr hx))
      (fun μ hμ => by
        rcases hP_in μ hμ with hnot | hmem
        · exact Or.inl (fun h => hnot ⟨by linarith [h.1], h.2⟩)
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact Or.inl (fun h => by linarith [h.1])
          · exact Or.inr hmem')
    have hdisj_sets : Disjoint (Set.Ioc a (lam - r)) (goodSet r (lam + r) b rest) := by
      refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
      have hx2' := goodSet_subset_Ioc hr rest hrest hx2
      linarith [hx1.2, hx2'.1]
    refine ⟨h1_res.1.union hrest_res.1, ?_⟩
    simp only [stripGoodSum, Complex.add_im, neg_add, goodSet]
    rw [MeasureTheory.setIntegral_union hdisj_sets (goodSet_measurable rest) h1_res.1 hrest_res.1,
        mul_add]
    exact h1_res.2.add hrest_res.2

private lemma tendsto_sum_finset {α β : Type*} {l : Filter α} (s : Finset β)
    {f : β → α → ℝ} {g : β → ℝ} (h : ∀ b ∈ s, Tendsto (f b) l (nhds (g b))) :
    Tendsto (fun a => ∑ b ∈ s, f b a) l (nhds (∑ b ∈ s, g b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b s)).add
      (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

/-! ### Part 6: Main Cauchy marginal theorem -/

theorem cauchy_upper_half_plane_marginal
    (M : ℂ → ℂ) (k : ℝ → ℝ) (P : Finset ℝ) (c : ℝ → ℝ) (C_inf a_min a_max : ℝ)
    (hM_holo : DifferentiableOn ℂ M {z : ℂ | 0 < z.im})
    (hk_nonneg : ∀ a : ℝ, 0 ≤ k a)
    (hk_supp : ∀ a : ℝ, a ∉ Set.Icc a_min a_max → k a = 0)
    (hk_meas : Measurable k)
    (hM_bdry : ∀ a : ℝ, a ∉ P →
      Filter.Tendsto (fun η : ℝ => -(M (a + η * Complex.I)).im) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * k a)))
    (hM_loc_bd : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Set.Icc a b, x ∉ P) →
      ∃ B : ℝ, ∀ x ∈ Set.Icc a b, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ‖M (x + η * Complex.I)‖ ≤ B)
    (hM_poles : ∀ lam ∈ P,
      Filter.Tendsto (fun z : ℂ => (z - lam) * M z) (nhdsWithin (lam : ℂ) {z : ℂ | 0 < z.im}) (nhds (c lam : ℂ)))
    (hM_inf :
      Filter.Tendsto (fun z : ℂ => z * M z)
        (Filter.comap norm Filter.atTop ⊓ Filter.principal {z : ℂ | 0 < z.im}) (nhds (C_inf : ℂ))) :
    MeasureTheory.Integrable k MeasureTheory.volume ∧
    (∫ a : ℝ, k a) = C_inf - ∑ lam ∈ P, c lam := by
  let L : List ℝ := P.sort (· ≤ ·)
  have hL_nodup : L.Nodup := P.sort_nodup (· ≤ ·)
  have hL_mem : ∀ x : ℝ, x ∈ L ↔ x ∈ P := fun x => P.mem_sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := P.pairwise_sort (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (fun heq => Nat.ne_of_lt hij (Fin.mk_eq_mk.mp
          ((List.nodup_iff_injective_getElem.mp hL_nodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)))
  let R₀ : ℝ := |a_min| + |a_max| + (∑ lam ∈ P, |lam|) + 2
  have hR₀_ge : 2 ≤ R₀ := by
    have hsum : 0 ≤ ∑ lam ∈ P, |lam| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : 0 ≤ |a_min| := abs_nonneg _
    have h2 : 0 ≤ |a_max| := abs_nonneg _
    dsimp only [R₀]; linarith
  have hlam_bd : ∀ lam ∈ P, |lam| ≤ R₀ - 2 := by
    intro lam hlam
    have hle : |lam| ≤ ∑ μ ∈ P, |μ| :=
      Finset.single_le_sum (fun _ _ => abs_nonneg _) hlam
    have h1 : 0 ≤ |a_min| := abs_nonneg _
    have h2 : 0 ≤ |a_max| := abs_nonneg _
    dsimp only [R₀]; linarith
  let diffs : Finset ℝ :=
    ((P ×ˢ P).filter (fun p => p.1 ≠ p.2)).image (fun p => |p.1 - p.2| / 3)
  let r₀ : ℝ := (insert (1 / 2 : ℝ) diffs).min' (Finset.insert_nonempty _ _)
  have hr₀_pos : 0 < r₀ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · norm_num
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have hr₀_half : r₀ ≤ 1 / 2 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hr₀_sep : ∀ lam ∈ P, ∀ μ ∈ P, lam < μ → 2 * r₀ < μ - lam := by
    intro lam hlam μ hμ hlt
    have hmem : |lam - μ| / 3 ∈ insert (1 / 2 : ℝ) diffs := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(lam, μ), ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hlam, hμ⟩, ne_of_lt hlt⟩
    have hle : r₀ ≤ |lam - μ| / 3 := Finset.min'_le _ _ hmem
    have habs : |lam - μ| = μ - lam := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    calc 2 * r₀ ≤ 2 * (|lam - μ| / 3) := by linarith
      _ = 2 * ((μ - lam) / 3) := by rw [habs]
      _ < μ - lam := by linarith
  -- Step 1: Limit at infinity: -(boxTop3 M 0 R 0).im -> pi * C_inf as R -> +infty
  have hinf_lim : Tendsto (fun R : ℝ => -(boxTop3 M 0 R 0).im) atTop (nhds (Real.pi * C_inf)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε4 : 0 < ε / 5 := by linarith
    have hev : ∀ᶠ z : ℂ in Filter.comap norm atTop ⊓ Filter.principal {z : ℂ | 0 < z.im},
        ‖z * M z - (C_inf : ℂ)‖ < ε / 5 := by
      simpa [dist_eq_norm] using hM_inf.eventually (Metric.ball_mem_nhds (C_inf : ℂ) hε4)
    rw [Filter.eventually_inf_principal, Filter.eventually_comap] at hev
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max R₀ (max R₁ 1), fun R hR => ?_⟩
    have hR_ge_R₀ : R₀ ≤ R := le_trans (le_max_left _ _) hR
    have hR_ge_R₁ : R₁ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
    have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) hR_ge_R₀
    have hplus : 0 + R ∉ P := by
      intro hmem; have := hlam_bd _ hmem; rw [zero_add, abs_of_pos hR_pos] at this; linarith
    have hminus : 0 - R ∉ P := by
      intro hmem; have := hlam_bd _ hmem; rw [zero_sub, abs_neg, abs_of_pos hR_pos] at this; linarith
    have hbd := boxTop3_approx_bound hM_holo hM_loc_bd hR_pos (le_of_lt hε4) hplus hminus
      (ctr := 0) (c_val := C_inf)
      (fun x _ => by
        have hnz : R₁ ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I‖ := by
          have him : ((x : ℂ) + (R : ℂ) * Complex.I).im = R := by simp
          calc R₁ ≤ R := hR_ge_R₁
            _ = |((x : ℂ) + (R : ℂ) * Complex.I).im| := by rw [him, abs_of_pos hR_pos]
            _ ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
        have hz_im : 0 < ((x : ℂ) + (R : ℂ) * Complex.I).im := by simp [hR_pos]
        simpa using le_of_lt (hR₁ _ hnz _ rfl hz_im))
      (fun y hy => by
        have hnz : R₁ ≤ ‖((0 + R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := by
          have hre : (((0 + R : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = R := by simp
          calc R₁ ≤ R := hR_ge_R₁
            _ = |(((0 + R : ℝ) : ℂ) + (y : ℂ) * Complex.I).re| := by rw [hre, abs_of_pos hR_pos]
            _ ≤ ‖((0 + R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
        have hz_im : 0 < (((0 + R : ℝ) : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy.1]
        simpa using le_of_lt (hR₁ _ hnz _ rfl hz_im))
      (fun y hy => by
        have hnz : R₁ ≤ ‖((0 - R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := by
          have hre : (((0 - R : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = -R := by simp
          calc R₁ ≤ R := hR_ge_R₁
            _ = |(((0 - R : ℝ) : ℂ) + (y : ℂ) * Complex.I).re| := by
                  rw [hre, abs_neg, abs_of_pos hR_pos]
            _ ≤ ‖((0 - R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
        have hz_im : 0 < (((0 - R : ℝ) : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy.1]
        simpa using le_of_lt (hR₁ _ hnz _ rfl hz_im))
    rw [Real.dist_eq]
    have heq : |-(boxTop3 M 0 R 0).im - Real.pi * C_inf| = |(boxTop3 M 0 R 0).im - (-Real.pi * C_inf)| := by
      rw [← abs_neg]; congr 1; ring
    rw [heq]
    linarith
  -- Step 2: Limit at each pole lam in P: (boxTop3 M lam r 0).im -> -pi * c lam as r -> 0+
  have hpole_lim : ∀ lam ∈ P,
      Tendsto (fun r : ℝ => (boxTop3 M lam r 0).im) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-Real.pi * c lam)) := by
    intro lam hlam
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hε4 : 0 < ε / 5 := by linarith
    have hpol := Metric.tendsto_nhdsWithin_nhds.mp (hM_poles lam hlam) (ε / 5) hε4
    obtain ⟨δ, hδ, hδ_spec⟩ := hpol
    refine ⟨min r₀ (δ / 3), lt_min hr₀_pos (by linarith), fun r hr_pos hr_dist => ?_⟩
    have hrp : 0 < r := hr_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hrp] at hr_dist
    have hr_le_r₀ : r ≤ r₀ := le_of_lt (lt_of_lt_of_le hr_dist (min_le_left _ _))
    have hr_lt_δ : 3 * r < δ := by
      have := lt_of_lt_of_le hr_dist (min_le_right _ _)
      linarith
    have hplus : lam + r ∉ P := by
      intro hmem
      have := hr₀_sep lam hlam (lam + r) hmem (by linarith)
      linarith
    have hminus : lam - r ∉ P := by
      intro hmem
      have := hr₀_sep (lam - r) hmem lam hlam (by linarith)
      linarith
    have hbd := boxTop3_approx_bound hM_holo hM_loc_bd hrp (le_of_lt hε4) hplus hminus
      (ctr := lam) (c_val := c lam)
      (fun x hx => by
        have hdist : dist ((x : ℂ) + (r : ℂ) * Complex.I) (lam : ℂ) < δ := by
          rw [dist_eq_norm]
          have hsub : ((x : ℂ) + (r : ℂ) * Complex.I) - (lam : ℂ) =
              ((x - lam : ℝ) : ℂ) + (r : ℂ) * Complex.I := by push_cast; ring
          rw [hsub]
          have hxm : |x - lam| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          calc ‖((x - lam : ℝ) : ℂ) + (r : ℂ) * Complex.I‖
              ≤ ‖((x - lam : ℝ) : ℂ)‖ + ‖(r : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |x - lam| + r := by
                  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul,
                      Complex.norm_I, mul_one, abs_of_pos hrp]
            _ ≤ r + r := by linarith
            _ < δ := by linarith
        have him : 0 < ((x : ℂ) + (r : ℂ) * Complex.I).im := by simp [hrp]
        exact le_of_lt (by simpa [dist_eq_norm] using hδ_spec him hdist))
      (fun y hy => by
        have hdist : dist (((lam + r : ℝ) : ℂ) + (y : ℂ) * Complex.I) (lam : ℂ) < δ := by
          rw [dist_eq_norm]
          have hsub : (((lam + r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (lam : ℂ) =
              (r : ℂ) + (y : ℂ) * Complex.I := by push_cast; ring
          rw [hsub]
          calc ‖(r : ℂ) + (y : ℂ) * Complex.I‖
              ≤ ‖(r : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = r + y := by
                  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                      Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos hr_pos, abs_of_pos hy.1]
            _ ≤ r + r := by linarith [hy.2]
            _ < δ := by linarith
        have him : 0 < (((lam + r : ℝ) : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy.1]
        exact le_of_lt (by simpa [dist_eq_norm] using hδ_spec him hdist))
      (fun y hy => by
        have hdist : dist (((lam - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) (lam : ℂ) < δ := by
          rw [dist_eq_norm]
          have hsub : (((lam - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - (lam : ℂ) =
              ((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I := by push_cast; ring
          rw [hsub]
          calc ‖((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
              ≤ ‖((-r : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = r + y := by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, norm_mul, Complex.norm_real,
                      Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos hr_pos, abs_of_pos hy.1]
            _ ≤ r + r := by linarith [hy.2]
            _ < δ := by linarith
        have him : 0 < (((lam - r : ℝ) : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy.1]
        exact le_of_lt (by simpa [dist_eq_norm] using hδ_spec him hdist))
    rw [Real.dist_eq]
    linarith
  -- Step 3: Exact identity for each r in (0, r_0]
  let S : ℝ → Set ℝ := fun r => Set.Icc a_min a_max \ ⋃ lam ∈ P, Set.Ioc (lam - r) (lam + r)
  have hS_meas : ∀ r : ℝ, MeasurableSet (S r) := fun r =>
    measurableSet_Icc.diff (MeasurableSet.biUnion P.countable_toSet fun _ _ => measurableSet_Ioc)
  have hfixed_r : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      IntegrableOn k (S r) volume ∧
      Real.pi * ∫ x in S r, k x = Real.pi * C_inf + ∑ lam ∈ P, (boxTop3 M lam r 0).im := by
    intro r hr hr_le
    have hvalid_R : ∀ R : ℝ, R₀ ≤ R → ValidNotches (-R) R r L := by
      intro R hR
      apply validNotches_of_pairwise hr L (by linarith)
      · exact hL_sorted.imp_of_mem fun {x y} hx hy hlt => by
          have hsep := hr₀_sep x ((hL_mem x).mp hx) y ((hL_mem y).mp hy) hlt
          linarith
      · intro lam hlam
        have hbd := hlam_bd lam ((hL_mem lam).mp hlam)
        have habs := abs_le.mp hbd
        constructor <;> linarith
    have hS_eq_good : ∀ R : ℝ, R₀ ≤ R →
        IntegrableOn k (goodSet r (-R) R L) volume →
        IntegrableOn k (S r) volume ∧
        (∫ x in goodSet r (-R) R L, k x) = ∫ x in S r, k x := by
      intro R hR hint_g
      have hg_eq := goodSet_eq_sdiff hr L (hvalid_R R hR)
      have hU_eq : (⋃ lam ∈ L, Set.Ioc (lam - r) (lam + r)) = ⋃ lam ∈ P, Set.Ioc (lam - r) (lam + r) := by
        ext x; simp [hL_mem]
      rw [hU_eq] at hg_eq
      have hIcc_sub : Set.Icc a_min a_max ⊆ Set.Ioc (-R) R := by
        intro x hx
        have h1 : |a_min| ≤ R₀ - 2 := by
          have hs : 0 ≤ ∑ lam ∈ P, |lam| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have ha2 : 0 ≤ |a_max| := abs_nonneg _
          dsimp only [R₀]; linarith
        have h2 : |a_max| ≤ R₀ - 2 := by
          have hs : 0 ≤ ∑ lam ∈ P, |lam| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have ha1 : 0 ≤ |a_min| := abs_nonneg _
          dsimp only [R₀]; linarith
        have ha1 := abs_le.mp h1
        have ha2 := abs_le.mp h2
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hS_sub : S r ⊆ goodSet r (-R) R L := by
        rw [hg_eq]
        exact Set.sdiff_subset_sdiff_left hIcc_sub
      refine ⟨hint_g.mono_set hS_sub, ?_⟩
      rw [← MeasureTheory.integral_indicator (goodSet_measurable L),
          ← MeasureTheory.integral_indicator (hS_meas r)]
      congr 1
      funext x
      by_cases hx : x ∈ Set.Icc a_min a_max
      · by_cases hxu : x ∈ ⋃ lam ∈ P, Set.Ioc (lam - r) (lam + r)
        · have h1 : x ∉ goodSet r (-R) R L := by rw [hg_eq]; exact fun h => h.2 hxu
          have h2 : x ∉ S r := fun h => h.2 hxu
          simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        · have h1 : x ∈ goodSet r (-R) R L := by rw [hg_eq]; exact ⟨hIcc_sub hx, hxu⟩
          have h2 : x ∈ S r := ⟨hx, hxu⟩
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have hk0 : k x = 0 := hk_supp x hx
        by_cases h1 : x ∈ goodSet r (-R) R L <;> by_cases h2 : x ∈ S r <;> simp [h1, h2, hk0]
    have hR_id : ∀ R : ℝ, R₀ ≤ R →
        IntegrableOn k (S r) volume ∧
        Real.pi * ∫ x in S r, k x = -(boxTop3 M 0 R 0).im + ∑ lam ∈ P, (boxTop3 M lam r 0).im := by
      intro R hR
      have hv := hvalid_R R hR
      have hdisj := goodSet_disjoint_P hr (fun lam hlam => (hL_mem lam).mpr hlam) hv
      have hstrip := stripGoodSum_tendsto_zero hM_holo hk_meas hM_bdry hM_loc_bd hr L hv hdisj
        (fun lam hlam => Or.inr ((hL_mem lam).mpr hlam))
      obtain ⟨hint_S, heq_S⟩ := hS_eq_good R hR hstrip.1
      refine ⟨hint_S, ?_⟩
      have hR_pos : 0 < R := by linarith
      have hplusR : 0 + R ∉ P := by
        intro hm; have := hlam_bd _ hm; rw [zero_add, abs_of_pos hR_pos] at this; linarith
      have hminusR : 0 - R ∉ P := by
        intro hm; have := hlam_bd _ hm; rw [zero_sub, abs_neg, abs_of_pos hR_pos] at this; linarith
      have hplus_lam : ∀ lam ∈ P, lam + r ∉ P := fun lam hlam hm => by
        have := hr₀_sep lam hlam (lam + r) hm (by linarith); linarith
      have hminus_lam : ∀ lam ∈ P, lam - r ∉ P := fun lam hlam hm => by
        have := hr₀_sep (lam - r) hm lam hlam (by linarith); linarith
      have hlim_rhs : Tendsto (fun η : ℝ =>
            -(boxTop3 M 0 R η).im + ∑ lam ∈ P, (boxTop3 M lam r η).im)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (-(boxTop3 M 0 R 0).im + ∑ lam ∈ P, (boxTop3 M lam r 0).im)) := by
        have h1 : Tendsto (fun η : ℝ => -(boxTop3 M 0 R η).im)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(boxTop3 M 0 R 0).im)) :=
          (continuous_neg.comp Complex.continuous_im).continuousAt.tendsto.comp
            (boxTop3_tendsto_zero hM_holo hM_loc_bd hR_pos hplusR hminusR)
        have h2 : Tendsto (fun η : ℝ => ∑ lam ∈ P, (boxTop3 M lam r η).im)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ lam ∈ P, (boxTop3 M lam r 0).im)) :=
          tendsto_sum_finset P fun lam hlam =>
            Complex.continuous_im.continuousAt.tendsto.comp
              (boxTop3_tendsto_zero hM_holo hM_loc_bd hr (hplus_lam lam hlam) (hminus_lam lam hlam))
        exact h1.add h2
      have hmaster : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
          -(stripGoodSum (fun x => M ((x : ℂ) + (η : ℂ) * Complex.I)) r (-R) R L).im =
            -(boxTop3 M 0 R η).im + ∑ lam ∈ P, (boxTop3 M lam r η).im := by
        filter_upwards [Ioo_mem_nhdsGT hr] with η hη
        have hbot := stripGoodSum_cauchy hM_holo hη.1 (le_of_lt hη.2) L hv
        have htop := rect_cauchy_uhp hM_holo (u := -R) (v := R) (y₁ := r) (y₂ := R) hr (by linarith)
        have hcont_vR : ContinuousOn (fun y : ℝ => M ((R : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc η R) :=
          hM_holo.continuousOn.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
            (fun y hy => by show 0 < ((R : ℂ) + (y : ℂ) * Complex.I).im; simp; linarith [hy.1, hη.1])
        have hcont_vmR : ContinuousOn (fun y : ℝ => M (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc η R) :=
          hM_holo.continuousOn.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
            (fun y hy => by show 0 < (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I).im; simp; linarith [hy.1, hη.1])
        have hjR := intervalIntegral.integral_add_adjacent_intervals
          (μ := volume) (a := η) (b := r) (c := R)
          (hcont_vR.mono (by rw [Set.uIcc_of_le (le_of_lt hη.2)]; exact Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable
          (hcont_vR.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_left (le_of_lt hη.2))).intervalIntegrable
        have hjmR := intervalIntegral.integral_add_adjacent_intervals
          (μ := volume) (a := η) (b := r) (c := R)
          (hcont_vmR.mono (by rw [Set.uIcc_of_le (le_of_lt hη.2)]; exact Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable
          (hcont_vmR.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_left (le_of_lt hη.2))).intervalIntegrable
        have hbox0 : boxTop3 M 0 R η =
            (∫ x in (-R)..R, M ((x : ℂ) + (R : ℂ) * Complex.I))
            - Complex.I * (∫ y in η..R, M ((R : ℂ) + (y : ℂ) * Complex.I))
            + Complex.I * (∫ y in η..R, M (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
          unfold boxTop3; simp
        have hsum_eq : (L.map (fun lam => boxTop3 M lam r η)).sum = ∑ lam ∈ P, boxTop3 M lam r η := by
          rw [← List.sum_toFinset _ hL_nodup]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x; simp [hL_mem]
        have htot : stripGoodSum (fun x => M ((x : ℂ) + (η : ℂ) * Complex.I)) r (-R) R L =
            boxTop3 M 0 R η - ∑ lam ∈ P, boxTop3 M lam r η := by
          rw [hbot, htop, hbox0, hsum_eq]
          linear_combination -Complex.I * hjR + Complex.I * hjmR
        rw [htot, Complex.sub_im, neg_sub]
        have hsum_im : (∑ lam ∈ P, boxTop3 M lam r η).im = ∑ lam ∈ P, (boxTop3 M lam r η).im := by
          simp
        rw [hsum_im]; ring
      have huniq := tendsto_nhds_unique (hstrip.2.congr' hmaster) hlim_rhs
      rw [← heq_S]; exact huniq
    refine ⟨(hR_id R₀ le_rfl).1, ?_⟩
    have hconst : Tendsto (fun _ : ℝ => Real.pi * ∫ x in S r, k x) atTop
        (nhds (Real.pi * ∫ x in S r, k x)) := tendsto_const_nhds
    have hrhs : Tendsto (fun R : ℝ => -(boxTop3 M 0 R 0).im + ∑ lam ∈ P, (boxTop3 M lam r 0).im)
        atTop (nhds (Real.pi * C_inf + ∑ lam ∈ P, (boxTop3 M lam r 0).im)) :=
      hinf_lim.add tendsto_const_nhds
    have hev : ∀ᶠ R : ℝ in atTop,
        Real.pi * ∫ x in S r, k x = -(boxTop3 M 0 R 0).im + ∑ lam ∈ P, (boxTop3 M lam r 0).im := by
      filter_upwards [Filter.eventually_ge_atTop R₀] with R hR
      exact (hR_id R hR).2
    exact tendsto_nhds_unique (hconst.congr' hev) hrhs
  -- Step 4: Monotone convergence as r_n = r_0 / (n + 2) -> 0+
  let rn : ℕ → ℝ := fun n => r₀ / ((n : ℝ) + 2)
  have hrn_pos : ∀ n : ℕ, 0 < rn n := fun n => div_pos hr₀_pos (by positivity)
  have hrn_le : ∀ n : ℕ, rn n ≤ r₀ := fun n =>
    div_le_self (le_of_lt hr₀_pos) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrn_anti : Antitone rn := fun m n hmn =>
    div_le_div_of_nonneg_left (le_of_lt hr₀_pos) (by positivity)
      (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
  have hrn_lim : Tendsto rn atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall hrn_pos⟩
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [rn] using tendsto_const_nhds.div_atTop h1
  let fn : ℕ → ℝ → ℝ := fun n => (S (rn n)).indicator k
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) := fun n => hk_meas.indicator (hS_meas (rn n))
  have hfn_nn : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ fn n x := fun n x =>
    Set.indicator_nonneg (fun a _ => hk_nonneg a) x
  have hfn_mono : ∀ x : ℝ, Monotone (fun n => ENNReal.ofReal (fn n x)) := by
    intro x m n hmn
    apply ENNReal.ofReal_le_ofReal
    have hsub : S (rn m) ⊆ S (rn n) := by
      intro y hy
      refine ⟨hy.1, fun hyu => hy.2 ?_⟩
      obtain ⟨lam, hlam, hyl⟩ := Set.mem_iUnion₂.mp hyu
      refine Set.mem_iUnion₂.mpr ⟨lam, hlam, ?_⟩
      have hle := hrn_anti hmn
      exact ⟨by linarith [hyl.1], by linarith [hyl.2]⟩
    dsimp only [fn]
    by_cases hxm : x ∈ S (rn m)
    · rw [Set.indicator_of_mem hxm, Set.indicator_of_mem (hsub hxm)]
    · rw [Set.indicator_of_notMem hxm]
      exact hfn_nn n x
  have hP_null : volume (P : Set ℝ) = 0 := P.finite_toSet.measure_zero volume
  have hfn_ae_lim : ∀ᵐ x ∂volume, Tendsto (fun n => ENNReal.ofReal (fn n x)) atTop (nhds (ENNReal.ofReal (k x))) := by
    have hmem : ∀ᵐ x ∂volume, x ∉ (P : Set ℝ) := by
      rw [ae_iff]; simpa using hP_null
    filter_upwards [hmem] with x hxP
    by_cases hxI : x ∈ Set.Icc a_min a_max
    · have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ lam ∈ P, δ ≤ |x - lam| := by
        let ds : Finset ℝ := P.image (fun lam => |x - lam|)
        refine ⟨(insert (1 : ℝ) ds).min' (Finset.insert_nonempty _ _), ?_, fun lam hlam => ?_⟩
        · rw [Finset.lt_min'_iff]
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact zero_lt_one
          · obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.mp hy
            exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hxP (h ▸ hlam)))
        · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hlam))
      obtain ⟨δ, hδ, hδ_spec⟩ := hgap
      have hev : ∀ᶠ n : ℕ in atTop, fn n x = k x := by
        have hlt : ∀ᶠ n : ℕ in atTop, rn n < δ :=
          (tendsto_nhdsWithin_iff.mp hrn_lim).1.eventually (gt_mem_nhds hδ)
        filter_upwards [hlt] with n hn
        apply Set.indicator_of_mem
        refine ⟨hxI, fun hxu => ?_⟩
        obtain ⟨lam, hlam, hyl⟩ := Set.mem_iUnion₂.mp hxu
        have h1 : |x - lam| ≤ rn n := abs_le.mpr ⟨by linarith [hyl.1], by linarith [hyl.2]⟩
        linarith [hδ_spec lam hlam]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => by dsimp only; rw [hn])
    · have hk0 : k x = 0 := hk_supp x hxI
      have hfn0 : ∀ n : ℕ, fn n x = 0 := fun n => by
        by_cases h : x ∈ S (rn n) <;> simp [fn, h, hk0]
      simp only [hfn0, hk0]
      exact tendsto_const_nhds
  have hmct := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (ENNReal.measurable_ofReal.comp (hfn_meas n)).aemeasurable)
    (Filter.Eventually.of_forall hfn_mono)
    hfn_ae_lim
  have hreal_lim : Tendsto (fun n : ℕ => ∫ x, fn n x) atTop (nhds (C_inf - ∑ lam ∈ P, c lam)) := by
    have hval : ∀ n : ℕ, (∫ x, fn n x) = C_inf + (∑ lam ∈ P, (boxTop3 M lam (rn n) 0).im) / Real.pi := by
      intro n
      have h := (hfixed_r (rn n) (hrn_pos n) (hrn_le n)).2
      rw [MeasureTheory.integral_indicator (hS_meas (rn n))]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpi]
      linarith
    simp_rw [hval]
    have hsum_lim : Tendsto (fun n : ℕ => ∑ lam ∈ P, (boxTop3 M lam (rn n) 0).im)
        atTop (nhds (∑ lam ∈ P, (-Real.pi * c lam))) :=
      tendsto_sum_finset P fun lam hlam => (hpole_lim lam hlam).comp hrn_lim
    have hlim : Tendsto (fun n : ℕ => C_inf + (∑ lam ∈ P, (boxTop3 M lam (rn n) 0).im) / Real.pi)
        atTop (nhds (C_inf + (∑ lam ∈ P, (-Real.pi * c lam)) / Real.pi)) :=
      tendsto_const_nhds.add (hsum_lim.div_const Real.pi)
    convert hlim using 2
    rw [← Finset.mul_sum, neg_mul, neg_div, mul_div_cancel_left₀ _ (ne_of_gt Real.pi_pos)]
    ring
  have hval_nn : 0 ≤ C_inf - ∑ lam ∈ P, c lam := by
    apply ge_of_tendsto hreal_lim
    filter_upwards with n
    exact MeasureTheory.integral_nonneg (hfn_nn n)
  have hlint_eq : ∀ n : ℕ,
      (∫⁻ x, ENNReal.ofReal (fn n x)) = ENNReal.ofReal (∫ x, fn n x) := by
    intro n
    have hint_n : Integrable (fn n) volume :=
      (integrable_indicator_iff (hS_meas (rn n))).mpr (hfixed_r (rn n) (hrn_pos n) (hrn_le n)).1
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_n
      (Filter.Eventually.of_forall (hfn_nn n))).symm
  have hlim_enn : Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (fn n x))
      atTop (nhds (ENNReal.ofReal (C_inf - ∑ lam ∈ P, c lam))) := by
    simp_rw [hlint_eq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_lim
  have hlint_k : (∫⁻ x, ENNReal.ofReal (k x)) = ENNReal.ofReal (C_inf - ∑ lam ∈ P, c lam) :=
    tendsto_nhds_unique hmct hlim_enn
  have hk_int : Integrable k volume := by
    refine ⟨hk_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ x, ‖k x‖ₑ) = ∫⁻ x, ENNReal.ofReal (k x) := by
      congr 1; funext x
      rw [Real.eNorm_eq_ofReal (hk_nonneg x)]
    rw [heq, hlint_k]
    exact ENNReal.ofReal_lt_top
  refine ⟨hk_int, ?_⟩
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hk_nonneg)
        hk_meas.aestronglyMeasurable,
      hlint_k, ENNReal.toReal_ofReal hval_nn]

end Conjectures.QuantumProblems.BmvWordLower.PinchingInternal
end

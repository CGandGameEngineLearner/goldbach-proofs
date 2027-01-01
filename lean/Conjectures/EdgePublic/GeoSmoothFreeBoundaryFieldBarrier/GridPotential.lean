import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridCohomology
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRow

open MeasureTheory Filter Topology BigOperators

namespace GeoFreeBdy
namespace GridCohom

/-- The open `2h × 2h` star around grid vertex `v` (interior of the 4 incident unit squares). -/
def openStar (h : ℝ) (v : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | ((v.1 - 1 : ℤ) : ℝ) * h < z.re ∧ z.re < ((v.1 + 1 : ℤ) : ℝ) * h ∧
           ((v.2 - 1 : ℤ) : ℝ) * h < z.im ∧ z.im < ((v.2 + 1 : ℤ) : ℝ) * h}

/-- L-path integral from vertex `q` to `z`: horizontal first, then vertical. -/
noncomputable def localPot (ω₁ ω₂ : ℂ → ℝ) (h : ℝ) (q : ℤ × ℤ) (z : ℂ) : ℝ :=
  (∫ x in ((q.1 : ℝ) * h)..z.re, ω₁ ⟨x, (q.2 : ℝ) * h⟩) +
  (∫ y in ((q.2 : ℝ) * h)..z.im, ω₂ ⟨z.re, y⟩)

/-- Exactness of `localPot` on any open rectangle containing `(x₀, y₀)` inside a closed-1-form region `U`. -/
lemma localPot_exact {ω₁ ω₂ : ℂ → ℝ} {U : Set ℂ} {x₀ y₀ x₁ x₂ y₁ y₂ : ℝ}
    (hUo : IsOpen U) (h1 : ContDiffOn ℝ smTop ω₁ U) (h2 : ContDiffOn ℝ smTop ω₂ U)
    (hcl : ∀ w ∈ U, dy ω₁ w = dx ω₂ w)
    (hrect : {w : ℂ | x₁ ≤ w.re ∧ w.re ≤ x₂ ∧ y₁ ≤ w.im ∧ w.im ≤ y₂} ⊆ U)
    (hx₀ : x₁ ≤ x₀ ∧ x₀ ≤ x₂) (hy₀ : y₁ ≤ y₀ ∧ y₀ ≤ y₂) :
    let ψ : ℂ → ℝ := fun z => (∫ x in x₀..z.re, ω₁ ⟨x, y₀⟩) + (∫ y in y₀..z.im, ω₂ ⟨z.re, y⟩)
    let O : Set ℂ := {z : ℂ | x₁ < z.re ∧ z.re < x₂ ∧ y₁ < z.im ∧ z.im < y₂}
    (∀ w, x₁ ≤ w.re ∧ w.re ≤ x₂ ∧ y₁ ≤ w.im ∧ w.im ≤ y₂ →
      ψ w = (∫ y in y₀..w.im, ω₂ ⟨x₀, y⟩) + (∫ x in x₀..w.re, ω₁ ⟨x, w.im⟩)) ∧
    (∀ z ∈ O, HasFDerivAt ψ ((ω₁ z) • Complex.reCLM + (ω₂ z) • Complex.imCLM) z) ∧
    (∀ z ∈ O, dx ψ z = ω₁ z ∧ dy ψ z = ω₂ z) ∧
    ContDiffOn ℝ smTop ψ O := by
  intro ψ O
  have h1c : ContDiffOn ℝ 1 ω₁ U := h1.of_le one_le_smTop
  have h2c : ContDiffOn ℝ 1 ω₂ U := h2.of_le one_le_smTop
  have hswap : ∀ w, x₁ ≤ w.re ∧ w.re ≤ x₂ ∧ y₁ ≤ w.im ∧ w.im ≤ y₂ →
      ψ w = (∫ y in y₀..w.im, ω₂ ⟨x₀, y⟩) + (∫ x in x₀..w.re, ω₁ ⟨x, w.im⟩) := by
    intro w hw
    have hsub : {u : ℂ | min x₀ w.re ≤ u.re ∧ u.re ≤ max x₀ w.re ∧
        min y₀ w.im ≤ u.im ∧ u.im ≤ max y₀ w.im} ⊆ U := fun u hu =>
      hrect ⟨(le_min hx₀.1 hw.1).trans hu.1, hu.2.1.trans (max_le hx₀.2 hw.2.1),
        (le_min hy₀.1 hw.2.2.1).trans hu.2.2.1, hu.2.2.2.trans (max_le hy₀.2 hw.2.2.2)⟩
    have hrc := rect_circ_zero (x₁ := min x₀ w.re) (x₂ := max x₀ w.re)
      (y₁ := min y₀ w.im) (y₂ := max y₀ w.im) min_le_max min_le_max
      (h1c.mono hsub) (h2c.mono hsub) ⟨U, hUo, hsub, h1c, h2c, hcl⟩
    dsimp [ψ]
    rcases le_total x₀ w.re with hx | hx <;> rcases le_total y₀ w.im with hy | hy
    · rw [min_eq_left hx, max_eq_right hx, min_eq_left hy, max_eq_right hy] at hrc; linarith
    · rw [min_eq_left hx, max_eq_right hx, min_eq_right hy, max_eq_left hy] at hrc
      rw [intervalIntegral.integral_symm y₀ w.im, intervalIntegral.integral_symm y₀ w.im] at hrc; linarith
    · rw [min_eq_right hx, max_eq_left hx, min_eq_left hy, max_eq_right hy] at hrc
      rw [intervalIntegral.integral_symm x₀ w.re, intervalIntegral.integral_symm x₀ w.re] at hrc; linarith
    · rw [min_eq_right hx, max_eq_left hx, min_eq_right hy, max_eq_left hy] at hrc
      rw [intervalIntegral.integral_symm x₀ w.re, intervalIntegral.integral_symm x₀ w.re,
        intervalIntegral.integral_symm y₀ w.im, intervalIntegral.integral_symm y₀ w.im] at hrc; linarith
  have hO_open : IsOpen O :=
    (isOpen_lt continuous_const Complex.reCLM.continuous).inter
      ((isOpen_lt Complex.reCLM.continuous continuous_const).inter
        ((isOpen_lt continuous_const Complex.imCLM.continuous).inter
          (isOpen_lt Complex.imCLM.continuous continuous_const)))
  have hcont_x : ∀ y, y₁ ≤ y → y ≤ y₂ → ContinuousOn (fun x : ℝ => ω₁ ⟨x, y⟩) (Set.Icc x₁ x₂) :=
    fun y h1y h2y => h1.continuousOn.comp
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun x hx => hrect ⟨hx.1, hx.2, h1y, h2y⟩
  have hcont_y : ∀ x, x₁ ≤ x → x ≤ x₂ → ContinuousOn (fun y : ℝ => ω₂ ⟨x, y⟩) (Set.Icc y₁ y₂) :=
    fun x h1x h2x => h2.continuousOn.comp
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy => hrect ⟨h1x, h2x, hy.1, hy.2⟩
  have hdx_d : ∀ z ∈ O, HasDerivAt (fun t : ℝ => ψ ⟨t, z.im⟩) (ω₁ z) z.re := fun z hz => by
    have hev : (fun t : ℝ => ψ ⟨t, z.im⟩) =ᶠ[nhds z.re]
        fun t => (∫ y in y₀..z.im, ω₂ ⟨x₀, y⟩) + ∫ x in x₀..t, ω₁ ⟨x, z.im⟩ := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hz.1, hz.2.1⟩] with t ht
      exact hswap ⟨t, z.im⟩ ⟨ht.1.le, ht.2.le, hz.2.2.1.le, hz.2.2.2.le⟩
    have hc := hcont_x z.im hz.2.2.1.le hz.2.2.2.le
    have hi : IntervalIntegrable (fun x : ℝ => ω₁ ⟨x, z.im⟩) volume x₀ z.re :=
      (hc.mono (Set.uIcc_subset_Icc hx₀ ⟨hz.1.le, hz.2.1.le⟩)).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter (fun x : ℝ => ω₁ ⟨x, z.im⟩) (nhds z.re) volume :=
      ⟨Set.Ioo x₁ x₂, isOpen_Ioo.mem_nhds ⟨hz.1, hz.2.1⟩,
        (hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hca : ContinuousAt (fun x : ℝ => ω₁ ⟨x, z.im⟩) z.re :=
      (hc z.re ⟨hz.1.le, hz.2.1.le⟩).continuousAt (Icc_mem_nhds hz.1 hz.2.1)
    have hd := (intervalIntegral.integral_hasDerivAt_right hi hsm hca).const_add (∫ y in y₀..z.im, ω₂ ⟨x₀, y⟩)
    exact (hd.congr_of_eventuallyEq hev).congr_deriv (by rw [Complex.eta z])
  have hdy_d : ∀ z ∈ O, HasDerivAt (fun s : ℝ => ψ ⟨z.re, s⟩) (ω₂ z) z.im := fun z hz => by
    have hc := hcont_y z.re hz.1.le hz.2.1.le
    have hi : IntervalIntegrable (fun y : ℝ => ω₂ ⟨z.re, y⟩) volume y₀ z.im :=
      (hc.mono (Set.uIcc_subset_Icc hy₀ ⟨hz.2.2.1.le, hz.2.2.2.le⟩)).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter (fun y : ℝ => ω₂ ⟨z.re, y⟩) (nhds z.im) volume :=
      ⟨Set.Ioo y₁ y₂, isOpen_Ioo.mem_nhds ⟨hz.2.2.1, hz.2.2.2⟩,
        (hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hca : ContinuousAt (fun y : ℝ => ω₂ ⟨z.re, y⟩) z.im :=
      (hc z.im ⟨hz.2.2.1.le, hz.2.2.2.le⟩).continuousAt (Icc_mem_nhds hz.2.2.1 hz.2.2.2)
    have hd := (intervalIntegral.integral_hasDerivAt_right hi hsm hca).const_add (∫ x in x₀..z.re, ω₁ ⟨x, y₀⟩)
    exact hd.congr_deriv (by rw [Complex.eta z])
  have hfd : ∀ z ∈ O, HasFDerivAt ψ ((ω₁ z) • Complex.reCLM + (ω₂ z) • Complex.imCLM) z := by
    intro z hz
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hc1 := (h1.continuousOn z (hrect ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩)).continuousAt
      (hUo.mem_nhds (hrect ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩))
    have hc2 := (h2.continuousOn z (hrect ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩)).continuousAt
      (hUo.mem_nhds (hrect ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩))
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hO_open z hz
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp hc1 (ε / 2) (by positivity)
    obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.continuousAt_iff.mp hc2 (ε / 2) (by positivity)
    let δ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with v hv
    have hv_lt : ‖v‖ < δ := by simpa [Metric.mem_ball] using hv
    have hv_re : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
    have hv_im : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
    have hstep_x : |ψ ⟨z.re + v.re, z.im + v.im⟩ - ψ ⟨z.re, z.im + v.im⟩ - ω₁ z * v.re| ≤ (ε / 2) * |v.re| := by
      rcases eq_or_ne v.re 0 with h0 | hne
      · simp [h0]
      · have hseg : ∀ t ∈ Set.uIcc z.re (z.re + v.re), (⟨t, z.im + v.im⟩ : ℂ) ∈ O := fun t ht => by
          refine hb₁ ?_; rw [Metric.mem_ball, dist_eq_norm]
          have htd : |t - z.re| ≤ |v.re| := by
            rcases le_total z.re (z.re + v.re) with h | h
            · rw [Set.uIcc_of_le h] at ht; rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]; linarith [ht.2]
            · rw [Set.uIcc_of_ge h] at ht; rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]; linarith [ht.1]
          have hn : ‖(⟨t, z.im + v.im⟩ : ℂ) - z‖ ≤ ‖v‖ := by
            rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
            refine Real.sqrt_le_sqrt ?_
            simp only [Complex.sub_re, Complex.sub_im, add_sub_cancel_left]
            have : (t - z.re) ^ 2 ≤ v.re ^ 2 := by nlinarith [sq_abs (t - z.re), sq_abs v.re, abs_nonneg (t - z.re)]
            linarith
          exact lt_of_le_of_lt hn (hv_lt.trans_le (min_le_left _ _))
        obtain ⟨c, hc, heq⟩ : ∃ c ∈ Set.uIcc z.re (z.re + v.re),
            ψ ⟨z.re + v.re, z.im + v.im⟩ - ψ ⟨z.re, z.im + v.im⟩ = ω₁ ⟨c, z.im + v.im⟩ * v.re := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => ψ ⟨t, z.im + v.im⟩)
              (fun t => ω₁ ⟨t, z.im + v.im⟩) (by linarith : z.re + v.re < z.re)
              (fun t ht => (hdx_d ⟨t, z.im + v.im⟩ (hseg t (Set.Icc_subset_uIcc' ht))).continuousAt.continuousWithinAt)
              (fun t ht => hdx_d ⟨t, z.im + v.im⟩ (hseg t (Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self ht))))
            refine ⟨c, Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hc), ?_⟩
            have hm := (eq_div_iff (by linarith : z.re - (z.re + v.re) ≠ 0)).mp hs
            linarith
          · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => ψ ⟨t, z.im + v.im⟩)
              (fun t => ω₁ ⟨t, z.im + v.im⟩) (by linarith : z.re < z.re + v.re)
              (fun t ht => (hdx_d ⟨t, z.im + v.im⟩ (hseg t (Set.Icc_subset_uIcc ht))).continuousAt.continuousWithinAt)
              (fun t ht => hdx_d ⟨t, z.im + v.im⟩ (hseg t (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self ht))))
            refine ⟨c, Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hc), ?_⟩
            have hm := (eq_div_iff (by linarith : z.re + v.re - z.re ≠ 0)).mp hs
            linarith
        have hcd : dist (⟨c, z.im + v.im⟩ : ℂ) z < δ₂ := by
          rw [dist_eq_norm]
          have htd : |c - z.re| ≤ |v.re| := by
            rcases le_total z.re (z.re + v.re) with h | h
            · rw [Set.uIcc_of_le h] at hc; rw [abs_of_nonneg (by linarith [hc.1]), abs_of_nonneg (by linarith)]; linarith [hc.2]
            · rw [Set.uIcc_of_ge h] at hc; rw [abs_of_nonpos (by linarith [hc.2]), abs_of_nonpos (by linarith)]; linarith [hc.1]
          have hn : ‖(⟨c, z.im + v.im⟩ : ℂ) - z‖ ≤ ‖v‖ := by
            rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
            refine Real.sqrt_le_sqrt ?_
            simp only [Complex.sub_re, Complex.sub_im, add_sub_cancel_left]
            have : (c - z.re) ^ 2 ≤ v.re ^ 2 := by nlinarith [sq_abs (c - z.re), sq_abs v.re, abs_nonneg (c - z.re)]
            linarith
          exact lt_of_le_of_lt hn (hv_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        rw [heq, show ω₁ ⟨c, z.im + v.im⟩ * v.re - ω₁ z * v.re = (ω₁ ⟨c, z.im + v.im⟩ - ω₁ z) * v.re by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hb₂ hcd).le) (abs_nonneg _)
    have hstep_y : |ψ ⟨z.re, z.im + v.im⟩ - ψ z - ω₂ z * v.im| ≤ (ε / 2) * |v.im| := by
      rcases eq_or_ne v.im 0 with h0 | hne
      · simp [h0, Complex.eta z]
      · have hseg : ∀ s ∈ Set.uIcc z.im (z.im + v.im), (⟨z.re, s⟩ : ℂ) ∈ O := fun s hs => by
          refine hb₁ ?_; rw [Metric.mem_ball, dist_eq_norm]
          have hsd : |s - z.im| ≤ |v.im| := by
            rcases le_total z.im (z.im + v.im) with h | h
            · rw [Set.uIcc_of_le h] at hs; rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]; linarith [hs.2]
            · rw [Set.uIcc_of_ge h] at hs; rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]; linarith [hs.1]
          have hn : ‖(⟨z.re, s⟩ : ℂ) - z‖ ≤ ‖v‖ := by
            rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
            refine Real.sqrt_le_sqrt ?_
            simp only [Complex.sub_re, Complex.sub_im, sub_self, zero_pow two_ne_zero, zero_add]
            have : (s - z.im) ^ 2 ≤ v.im ^ 2 := by nlinarith [sq_abs (s - z.im), sq_abs v.im, abs_nonneg (s - z.im)]
            linarith [sq_nonneg v.re]
          exact lt_of_le_of_lt hn (hv_lt.trans_le (min_le_left _ _))
        obtain ⟨c, hc, heq⟩ : ∃ c ∈ Set.uIcc z.im (z.im + v.im),
            ψ ⟨z.re, z.im + v.im⟩ - ψ ⟨z.re, z.im⟩ = ω₂ ⟨z.re, c⟩ * v.im := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => ψ ⟨z.re, s⟩)
              (fun s => ω₂ ⟨z.re, s⟩) (by linarith : z.im + v.im < z.im)
              (fun s hs => (hdy_d ⟨z.re, s⟩ (hseg s (Set.Icc_subset_uIcc' hs))).continuousAt.continuousWithinAt)
              (fun s hs => hdy_d ⟨z.re, s⟩ (hseg s (Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hs))))
            refine ⟨c, Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hc), ?_⟩
            have hm := (eq_div_iff (by linarith : z.im - (z.im + v.im) ≠ 0)).mp hs
            linarith
          · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => ψ ⟨z.re, s⟩)
              (fun s => ω₂ ⟨z.re, s⟩) (by linarith : z.im < z.im + v.im)
              (fun s hs => (hdy_d ⟨z.re, s⟩ (hseg s (Set.Icc_subset_uIcc hs))).continuousAt.continuousWithinAt)
              (fun s hs => hdy_d ⟨z.re, s⟩ (hseg s (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hs))))
            refine ⟨c, Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hc), ?_⟩
            have hm := (eq_div_iff (by linarith : z.im + v.im - z.im ≠ 0)).mp hs
            linarith
        have hcd : dist (⟨z.re, c⟩ : ℂ) z < δ₃ := by
          rw [dist_eq_norm]
          have hsd : |c - z.im| ≤ |v.im| := by
            rcases le_total z.im (z.im + v.im) with h | h
            · rw [Set.uIcc_of_le h] at hc; rw [abs_of_nonneg (by linarith [hc.1]), abs_of_nonneg (by linarith)]; linarith [hc.2]
            · rw [Set.uIcc_of_ge h] at hc; rw [abs_of_nonpos (by linarith [hc.2]), abs_of_nonpos (by linarith)]; linarith [hc.1]
          have hn : ‖(⟨z.re, c⟩ : ℂ) - z‖ ≤ ‖v‖ := by
            rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
            refine Real.sqrt_le_sqrt ?_
            simp only [Complex.sub_re, Complex.sub_im, sub_self, zero_pow two_ne_zero, zero_add]
            have : (c - z.im) ^ 2 ≤ v.im ^ 2 := by nlinarith [sq_abs (c - z.im), sq_abs v.im, abs_nonneg (c - z.im)]
            linarith [sq_nonneg v.re]
          exact lt_of_le_of_lt hn (hv_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        rw [show ψ z = ψ ⟨z.re, z.im⟩ by rw [Complex.eta z], heq,
          show ω₂ ⟨z.re, c⟩ * v.im - ω₂ z * v.im = (ω₂ ⟨z.re, c⟩ - ω₂ z) * v.im by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hb₃ hcd).le) (abs_nonneg _)
    rw [Real.norm_eq_abs, show z + v = ⟨z.re + v.re, z.im + v.im⟩ by apply Complex.ext <;> simp,
      show ((ω₁ z) • Complex.reCLM + (ω₂ z) • Complex.imCLM) v = ω₁ z * v.re + ω₂ z * v.im by
        simp [smul_eq_mul]]
    have htri := abs_add_le (ψ ⟨z.re + v.re, z.im + v.im⟩ - ψ ⟨z.re, z.im + v.im⟩ - ω₁ z * v.re)
      (ψ ⟨z.re, z.im + v.im⟩ - ψ z - ω₂ z * v.im)
    rw [show (ψ ⟨z.re + v.re, z.im + v.im⟩ - ψ ⟨z.re, z.im + v.im⟩ - ω₁ z * v.re) +
        (ψ ⟨z.re, z.im + v.im⟩ - ψ z - ω₂ z * v.im) =
        ψ ⟨z.re + v.re, z.im + v.im⟩ - ψ z - (ω₁ z * v.re + ω₂ z * v.im) by ring] at htri
    nlinarith
  have hpart : ∀ z ∈ O, dx ψ z = ω₁ z ∧ dy ψ z = ω₂ z := fun z hz => by
    have hd := (hfd z hz).differentiableAt
    constructor
    · rw [dx_eq_fderiv hd, (hfd z hz).fderiv]; simp [smul_eq_mul]
    · rw [dy_eq_fderiv hd, (hfd z hz).fderiv]; simp [smul_eq_mul]
  have hcd : ContDiffOn ℝ smTop ψ O := by
    have hnat : ∀ n : ℕ, ContDiffOn ℝ (n : WithTop ℕ∞) ψ O := fun n => by
      induction n with
      | zero => exact contDiffOn_zero.mpr (fun z hz => (hfd z hz).continuousAt.continuousWithinAt)
      | succ n ih =>
        refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := (n : ℕ∞)) hO_open).mpr
          ⟨fun z hz => (hfd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        refine ((((h1.mono fun (z : ℂ) (hz : z ∈ O) => hrect ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩).of_le
          (show (n : WithTop ℕ∞) ≤ smTop from WithTop.coe_le_coe.mpr le_top)).smul contDiffOn_const).add
          (((h2.mono fun (z : ℂ) (hz : z ∈ O) => hrect ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩).of_le
          (show (n : WithTop ℕ∞) ≤ smTop from WithTop.coe_le_coe.mpr le_top)).smul contDiffOn_const)).congr
          fun z hz => by rw [(hfd z hz).fderiv]; rfl
    exact contDiffOn_infty.mpr fun n => by simpa using hnat n
  exact ⟨hswap, hfd, hpart, hcd⟩

/-- Period of the angle 1-form `η_{p_j}` around the discrete boundary `∂(S i)` is `2π δ_{ij}`. -/
lemma eta_boundary_period {h : ℝ} (hh : 0 < h) {Rn : ℕ} {M : ℕ}
    {U : Fin M → Set ℂ} {p : Fin M → ℂ} {S : Fin M → Finset (ℤ × ℤ)} {i j : Fin M}
    (hp : ∀ k, p k ∈ U k)
    (hp_off : ∀ m : ℤ, (p j).re ≠ (m : ℝ) * h ∧ (p j).im ≠ (m : ℝ) * h)
    (hS_sub : S i ⊆ Finset.Icc (-((Rn + 1 : ℕ) : ℤ)) ((Rn + 1 : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((Rn + 1 : ℕ) : ℤ)) ((Rn + 1 : ℕ) : ℤ))
    (hS_mem : ∀ q : ℤ × ℤ, (gridSq h q ∩ U i).Nonempty → q ∈ S i)
    (hS_disj : i ≠ j → ∀ q : ℤ × ℤ, q ∈ S i → ¬ (gridSq h q ∩ U j).Nonempty) :
    let B3 : Finset (ℤ × ℤ) := Finset.Icc (-((Rn + 1 : ℕ) : ℤ) - 2) (((Rn + 1 : ℕ) : ℤ) + 2) ×ˢ
      Finset.Icc (-((Rn + 1 : ℕ) : ℤ) - 2) (((Rn + 1 : ℕ) : ℤ) + 2)
    let nI : ℤ × ℤ → ℤ := fun q => if q ∈ S i then 1 else 0
    let bH : ℤ × ℤ → ℤ := fun e => nI e - nI (e.1, e.2 - 1)
    let bV : ℤ × ℤ → ℤ := fun e => nI (e.1 - 1, e.2) - nI e
    (∑ e ∈ B3, (bH e : ℝ) * intH (etaX (p j)) h e) +
    (∑ e ∈ B3, (bV e : ℝ) * intV (etaY (p j)) h e) = if j = i then 2 * Real.pi else 0 := by
  intro B3 nI bH bV
  have hst := cycle_integral_eq_sum_circ (etaX (p j)) (etaY (p j)) h (R := Rn + 1)
    (n := nI) (cH := bH) (cV := bV)
    (fun q hq => by
      dsimp [nI]; split_ifs with hm
      · have hb := Finset.mem_product.mp (hS_sub hm)
        have := Finset.mem_Icc.mp hb.1; have := Finset.mem_Icc.mp hb.2; omega
      · rfl)
    (fun _ => rfl) (fun _ => rfl)
  rw [hst]
  have hsum_eq : ∑ q ∈ B3, (nI q : ℝ) * circSq (etaX (p j)) (etaY (p j)) h q =
      ∑ q ∈ S i, circSq (etaX (p j)) (etaY (p j)) h q := by
    have hsub : S i ⊆ B3 := fun q hq => by
      have hb := Finset.mem_product.mp (hS_sub hq)
      have h1 := Finset.mem_Icc.mp hb.1; have h2 := Finset.mem_Icc.mp hb.2
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [← Finset.sum_subset hsub fun q _ hnq => by simp [nI, hnq]]
    exact Finset.sum_congr rfl fun q hq => by simp [nI, hq]
  rw [hsum_eq]
  let qj : ℤ × ℤ := (⌊(p j).re / h⌋, ⌊(p j).im / h⌋)
  have hqj_in : (qj.1 : ℝ) * h < (p j).re ∧ (p j).re < ((qj.1 + 1 : ℤ) : ℝ) * h ∧
      (qj.2 : ℝ) * h < (p j).im ∧ (p j).im < ((qj.2 + 1 : ℤ) : ℝ) * h :=
    ⟨lt_of_le_of_ne ((le_div_iff₀ hh).mp (Int.floor_le _)) (hp_off qj.1).1.symm,
     (div_lt_iff₀ hh).mp (by push_cast; exact Int.lt_floor_add_one _),
     lt_of_le_of_ne ((le_div_iff₀ hh).mp (Int.floor_le _)) (hp_off qj.2).2.symm,
     (div_lt_iff₀ hh).mp (by push_cast; exact Int.lt_floor_add_one _)⟩
  have hcirc_q : ∀ q ∈ S i, circSq (etaX (p j)) (etaY (p j)) h q = if q = qj then 2 * Real.pi else 0 := fun q _ => by
    by_cases hqq : q = qj
    · subst hqq; rw [ite_eq_left rfl]; unfold circSq intH intV
      exact eta_rect_circ_eq_two_pi hqj_in.1 hqj_in.2.1 hqj_in.2.2.1 hqj_in.2.2.2
    · rw [ite_eq_right hqq]; unfold circSq intH intV
      have hsub : gridSq h q ⊆ ({p j} : Set ℂ)ᶜ := fun w hw heq => by
        rw [Set.mem_singleton_iff] at heq; subst heq
        have hx1 : (q.1 : ℝ) < ((qj.1 + 1 : ℤ) : ℝ) := by nlinarith [hw.1, hqj_in.2.1]
        have hx2 : (qj.1 : ℝ) < ((q.1 + 1 : ℤ) : ℝ) := by nlinarith [hw.2.1, hqj_in.1]
        have hy1 : (q.2 : ℝ) < ((qj.2 + 1 : ℤ) : ℝ) := by nlinarith [hw.2.2.1, hqj_in.2.2.2]
        have hy2 : (qj.2 : ℝ) < ((q.2 + 1 : ℤ) : ℝ) := by nlinarith [hw.2.2.2, hqj_in.2.2.1]
        have hx1z : q.1 < qj.1 + 1 := by exact_mod_cast hx1
        have hx2z : qj.1 < q.1 + 1 := by exact_mod_cast hx2
        have hy1z : q.2 < qj.2 + 1 := by exact_mod_cast hy1
        have hy2z : qj.2 < q.2 + 1 := by exact_mod_cast hy2
        exact hqq (Prod.ext (by omega) (by omega))
      have ho : IsOpen (({p j} : Set ℂ)ᶜ) := isClosed_singleton.isOpen_compl
      have hcd1 : ContDiffOn ℝ 1 (etaX (p j)) ({p j} : Set ℂ)ᶜ :=
        fun w hw => ((eta_contDiffAt hw).1.of_le one_le_smTop).contDiffWithinAt
      have hcd2 : ContDiffOn ℝ 1 (etaY (p j)) ({p j} : Set ℂ)ᶜ :=
        fun w hw => ((eta_contDiffAt hw).2.of_le one_le_smTop).contDiffWithinAt
      exact rect_circ_zero (by push_cast; linarith) (by push_cast; linarith)
        (hcd1.mono hsub) (hcd2.mono hsub)
        ⟨({p j} : Set ℂ)ᶜ, ho, hsub, hcd1, hcd2, fun w hw => eta_closed hw⟩
  rw [Finset.sum_congr rfl hcirc_q]
  by_cases hji : j = i
  · subst hji; rw [ite_eq_left rfl]
    have hmem_qj : qj ∈ S j := hS_mem qj ⟨p j, ⟨hqj_in.1.le, hqj_in.2.1.le, hqj_in.2.2.1.le, hqj_in.2.2.2.le⟩, hp j⟩
    simp [hmem_qj]
  · rw [ite_eq_right hji]
    have hnm : qj ∉ S i := fun hm =>
      hS_disj (Ne.symm hji) qj hm ⟨p j, ⟨hqj_in.1.le, hqj_in.2.1.le, hqj_in.2.2.1.le, hqj_in.2.2.2.le⟩, hp j⟩
    simp [hnm]

private lemma cycle_edge_zero_on_U {W K : Set ℂ} {M : ℕ} {U : Fin M → Set ℂ}
    {h d_K : ℝ} {Rn : ℕ} {hU : ∀ i, U i ⊆ Wᶜ} {hdK : ∀ z ∈ K, Metric.ball z d_K ⊆ W}
    {hh_K : 10 * h < d_K}
    {K_grid : Finset (ℤ × ℤ)}
    (hK_def : ∀ q ∈ K_grid, ∃ z ∈ K, ∃ w ∈ gridSq h q, dist z w < 3 * h)
    (hsq_diam : ∀ q : ℤ × ℤ, ∀ u ∈ gridSq h q, ∀ v ∈ gridSq h q, dist u v ≤ 2 * h)
    (hh : 0 < h)
    {cH cV : ℤ × ℤ → ℤ}
    (hspH : ∀ e, cH e ≠ 0 → e ∈ K_grid ∨ (e.1, e.2 - 1) ∈ K_grid)
    (hspV : ∀ e, cV e ≠ 0 → e ∈ K_grid ∨ (e.1 - 1, e.2) ∈ K_grid)
    {q₁ : ℤ × ℤ} {v : ℂ} (hv1 : v ∈ gridSq h q₁) {i : Fin M} (hi1 : (gridSq h q₁ ∩ U i).Nonempty) :
    (∀ e, v ∈ gridSq h e ∨ v ∈ gridSq h (e.1, e.2 - 1) → cH e = 0) ∧
    (∀ e, v ∈ gridSq h e ∨ v ∈ gridSq h (e.1 - 1, e.2) → cV e = 0) := by
  have _ := Rn
  obtain ⟨u, hu1, huU⟩ := hi1
  have hcontra : ∀ (a b : ℤ × ℤ) (c0 : ℂ), c0 ∈ gridSq h a → c0 ∈ gridSq h b →
      v ∈ gridSq h a → b ∈ K_grid → False := fun a b c0 hca hcb hva hbK => by
    obtain ⟨z, hz, w, hw, hdw⟩ := hK_def b hbK
    have hd : dist u z < d_K :=
      calc dist u z ≤ dist u v + (dist v c0 + (dist c0 w + dist w z)) := by
            linarith [dist_triangle u v z, dist_triangle v c0 z, dist_triangle c0 w z]
        _ ≤ 2 * h + (2 * h + (2 * h + 3 * h)) := by
            rw [dist_comm w z]
            linarith [hsq_diam q₁ u hu1 v hv1, hsq_diam a v hva c0 hca, hsq_diam b c0 hcb w hw]
        _ < d_K := by linarith
    exact hU i huU (hdK z hz (Metric.mem_ball.mpr hd))
  have hcontra_same : ∀ (a : ℤ × ℤ), v ∈ gridSq h a → a ∈ K_grid → False := fun a hva haK => by
    obtain ⟨z, hz, w, hw, hdw⟩ := hK_def a haK
    have hd : dist u z < d_K :=
      calc dist u z ≤ dist u v + (dist v w + dist w z) := by linarith [dist_triangle u v z, dist_triangle v w z]
        _ ≤ 2 * h + (2 * h + 3 * h) := by
            rw [dist_comm w z]; linarith [hsq_diam q₁ u hu1 v hv1, hsq_diam a v hva w hw]
        _ < d_K := by linarith
    exact hU i huU (hdK z hz (Metric.mem_ball.mpr hd))
  constructor
  · intro e he; by_contra hne
    let c0 : ℂ := ⟨(e.1 : ℝ) * h, (e.2 : ℝ) * h⟩
    have hc1 : c0 ∈ gridSq h e := ⟨le_rfl, by push_cast; linarith, le_rfl, by push_cast; linarith⟩
    have hc2 : c0 ∈ gridSq h (e.1, e.2 - 1) :=
      ⟨le_rfl, by push_cast; linarith, by push_cast; linarith, by push_cast; ring_nf; linarith⟩
    rcases hspH e hne with hm | hm <;> rcases he with h1 | h2
    · exact hcontra_same e h1 hm
    · exact hcontra (e.1, e.2 - 1) e c0 hc2 hc1 h2 hm
    · exact hcontra e (e.1, e.2 - 1) c0 hc1 hc2 h1 hm
    · exact hcontra_same (e.1, e.2 - 1) h2 hm
  · intro e he; by_contra hne
    let c0 : ℂ := ⟨(e.1 : ℝ) * h, (e.2 : ℝ) * h⟩
    have hc1 : c0 ∈ gridSq h e := ⟨le_rfl, by push_cast; linarith, le_rfl, by push_cast; linarith⟩
    have hc2 : c0 ∈ gridSq h (e.1 - 1, e.2) :=
      ⟨by push_cast; linarith, by push_cast; ring_nf; linarith, le_rfl, by push_cast; linarith⟩
    rcases hspV e hne with hm | hm <;> rcases he with h1 | h2
    · exact hcontra_same e h1 hm
    · exact hcontra (e.1 - 1, e.2) e c0 hc2 hc1 h2 hm
    · exact hcontra e (e.1 - 1, e.2) c0 hc1 hc2 h1 hm
    · exact hcontra_same (e.1 - 1, e.2) h2 hm

lemma cycle_period_zero_on_K {W K : Set ℂ} {M : ℕ}
    (U : Fin M → Set ℂ) (unbdd : Fin M)
    (hU_conn : ∀ i, IsConnected (U i))
    (hU_sub : ∀ i, U i ⊆ Wᶜ)
    (hU_cov : ∀ z ∈ Wᶜ, ∃ i, z ∈ U i)
    (hU_unbdd : ¬ Bornology.IsBounded (U unbdd))
    {h d_K : ℝ} (hh : 0 < h) (hdK : ∀ z ∈ K, Metric.ball z d_K ⊆ W) (hh_K : 10 * h < d_K)
    (hsq_diam : ∀ q : ℤ × ℤ, ∀ u ∈ gridSq h q, ∀ v ∈ gridSq h q, dist u v ≤ 2 * h)
    {Rn : ℕ} (B3 K_grid : Finset (ℤ × ℤ)) (S : Fin M → Finset (ℤ × ℤ))
    (nInd bH bV : Fin M → ℤ × ℤ → ℤ)
    (hnInd : ∀ i q, nInd i q = if q ∈ S i then 1 else 0)
    (hbH_def : ∀ i e, bH i e = nInd i e - nInd i (e.1, e.2 - 1))
    (hbV_def : ∀ i e, bV i e = nInd i (e.1 - 1, e.2) - nInd i e)
    (hK_box : ∀ q ∈ K_grid, q.1.natAbs ≤ Rn ∧ q.2.natAbs ≤ Rn)
    (hK_prop : ∀ q ∈ K_grid, ∃ z ∈ K, ∃ w ∈ gridSq h q, dist z w < 3 * h)
    (hK_W : ∀ q ∈ K_grid, gridSq h q ⊆ W)
    (hS_box : ∀ i q, q ∈ S i → q.1.natAbs ≤ Rn + 1 ∧ q.2.natAbs ≤ Rn + 1)
    (hS_mem : ∀ i, i ≠ unbdd → ∀ q, (gridSq h q ∩ U i).Nonempty → q ∈ S i)
    (hS_prop : ∀ i q, q ∈ S i → (gridSq h q ∩ U i).Nonempty)
    (hS_disj : ∀ i j, i ≠ j → ∀ q, (gridSq h q ∩ U i).Nonempty → ¬ (gridSq h q ∩ U j).Nonempty)
    {ω₁' ω₂' : ℂ → ℝ}
    (hbH_W : ∀ i, i ≠ unbdd → ∀ e, bH i e ≠ 0 →
      ∀ x : ℝ, (e.1 : ℝ) * h ≤ x → x ≤ ((e.1 + 1 : ℤ) : ℝ) * h → (⟨x, (e.2 : ℝ) * h⟩ : ℂ) ∈ W)
    (hbV_W : ∀ i, i ≠ unbdd → ∀ e, bV i e ≠ 0 →
      ∀ y : ℝ, (e.2 : ℝ) * h ≤ y → y ≤ ((e.2 + 1 : ℤ) : ℝ) * h → (⟨(e.1 : ℝ) * h, y⟩ : ℂ) ∈ W)
    (hbd_zero : ∀ i, i ≠ unbdd → (∑ e ∈ B3, (bH i e : ℝ) * intH ω₁' h e) + (∑ e ∈ B3, (bV i e : ℝ) * intV ω₂' h e) = 0)
    (hcirc_zero_W : ∀ q, gridSq h q ⊆ W → circSq ω₁' ω₂' h q = 0)
    (hB3_eq : B3 = Finset.Icc (-(((Rn + 1) + 2 : ℕ) : ℤ)) (((Rn + 1) + 2 : ℕ) : ℤ) ×ˢ
        Finset.Icc (-(((Rn + 1) + 2 : ℕ) : ℤ)) (((Rn + 1) + 2 : ℕ) : ℤ))
    {cH cV : ℤ × ℤ → ℤ}
    (hspH : ∀ e, cH e ≠ 0 → e ∈ K_grid ∨ (e.1, e.2 - 1) ∈ K_grid)
    (hspV : ∀ e, cV e ≠ 0 → e ∈ K_grid ∨ (e.1 - 1, e.2) ∈ K_grid)
    (hcl : ∀ v : ℤ × ℤ, cH (v.1 - 1, v.2) - cH v + cV (v.1, v.2 - 1) - cV v = 0) :
    (∑ e ∈ B3, (cH e : ℝ) * intH ω₁' h e) + (∑ e ∈ B3, (cV e : ℝ) * intV ω₂' h e) = 0 := by
  classical
  have hedgeK_W_H : ∀ e, (e ∈ K_grid ∨ (e.1, e.2 - 1) ∈ K_grid) →
      ∀ x : ℝ, (e.1 : ℝ) * h ≤ x → x ≤ ((e.1 + 1 : ℤ) : ℝ) * h → (⟨x, (e.2 : ℝ) * h⟩ : ℂ) ∈ W := by
    intro e he x hx1 hx2
    rcases he with hm | hm
    · exact hK_W e hm ⟨hx1, hx2, le_rfl, by push_cast; linarith⟩
    · exact hK_W (e.1, e.2 - 1) hm ⟨hx1, hx2, by push_cast; linarith, by push_cast; ring_nf; linarith⟩
  have hedgeK_W_V : ∀ e, (e ∈ K_grid ∨ (e.1 - 1, e.2) ∈ K_grid) →
      ∀ y : ℝ, (e.2 : ℝ) * h ≤ y → y ≤ ((e.2 + 1 : ℤ) : ℝ) * h → (⟨(e.1 : ℝ) * h, y⟩ : ℂ) ∈ W := by
    intro e he y hy1 hy2
    rcases he with hm | hm
    · exact hK_W e hm ⟨le_rfl, by push_cast; linarith, hy1, hy2⟩
    · exact hK_W (e.1 - 1, e.2) hm ⟨by push_cast; linarith, by push_cast; ring_nf; linarith, hy1, hy2⟩
  have hsuppH : ∀ e, e.1.natAbs > Rn + 1 ∨ e.2.natAbs > Rn + 1 → cH e = 0 := fun e hout => by
    by_contra hne; rcases hspH e hne with hm | hm
    · have hbd := hK_box e hm; omega
    · have hbd := hK_box (e.1, e.2 - 1) hm; omega
  have hsuppV : ∀ e, e.1.natAbs > Rn + 1 ∨ e.2.natAbs > Rn + 1 → cV e = 0 := fun e hout => by
    by_contra hne; rcases hspV e hne with hm | hm
    · have hbd := hK_box e hm; omega
    · have hbd := hK_box (e.1 - 1, e.2) hm; omega
  obtain ⟨n, hn0, hnH, hnV⟩ := discrete_cycle_eq_sum_circ hsuppH hsuppV hcl
  have hn_eq_adj : ∀ q₁ q₂ : ℤ × ℤ, (gridSq h q₁ ∩ gridSq h q₂).Nonempty →
      (∃ i, (gridSq h q₁ ∩ U i).Nonempty) → n q₁ = n q₂ := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ ⟨v, hv1, hv2⟩ ⟨i, hi1⟩
    obtain ⟨h0H, h0V⟩ := cycle_edge_zero_on_U (hU := hU_sub) (hdK := hdK) (hh_K := hh_K) (Rn := Rn)
      hK_prop hsq_diam hh hspH hspV hv1 hi1
    have hmid_v : v ∈ gridSq h (x2, y1) := ⟨hv2.1, hv2.2.1, hv1.2.2.1, hv1.2.2.2⟩
    have hx_eq : n (x1, y1) = n (x2, y1) := by
      have ha' : x1 ≤ x2 + 1 := by exact_mod_cast (show (x1 : ℝ) ≤ ((x2 + 1 : ℤ) : ℝ) by nlinarith [hv1.1, hv2.2.1])
      have hb' : x2 ≤ x1 + 1 := by exact_mod_cast (show (x2 : ℝ) ≤ ((x1 + 1 : ℤ) : ℝ) by nlinarith [hv2.1, hv1.2.1])
      by_cases h1 : x1 = x2
      · rw [h1]
      · rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have hq : x2 = x1 + 1 := by omega
          have hc := h0V (x1 + 1, y1) (Or.inl (by simpa [hq] using hmid_v))
          have := hnV (x1 + 1, y1); simp only [add_sub_cancel_right] at this
          rw [hq]; linarith
        · have hq : x1 = x2 + 1 := by omega
          have hc := h0V (x2 + 1, y1) (Or.inl (by simpa [hq] using hv1))
          have := hnV (x2 + 1, y1); simp only [add_sub_cancel_right] at this
          rw [hq]; linarith
    have hy_eq : n (x2, y1) = n (x2, y2) := by
      have ha' : y1 ≤ y2 + 1 := by exact_mod_cast (show (y1 : ℝ) ≤ ((y2 + 1 : ℤ) : ℝ) by nlinarith [hv1.2.2.1, hv2.2.2.2])
      have hb' : y2 ≤ y1 + 1 := by exact_mod_cast (show (y2 : ℝ) ≤ ((y1 + 1 : ℤ) : ℝ) by nlinarith [hv2.2.2.1, hv1.2.2.2])
      by_cases h1 : y1 = y2
      · rw [h1]
      · rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have hq : y2 = y1 + 1 := by omega
          have hc := h0H (x2, y1 + 1) (Or.inl (by simpa [hq] using hv2))
          have := hnH (x2, y1 + 1); simp only [add_sub_cancel_right] at this
          rw [hq]; linarith
        · have hq : y1 = y2 + 1 := by omega
          have hc := h0H (x2, y2 + 1) (Or.inl (by simpa [hq] using hmid_v))
          have := hnH (x2, y2 + 1); simp only [add_sub_cancel_right] at this
          rw [hq]; linarith
    exact hx_eq.trans hy_eq
  have hn_const : ∀ i : Fin M, ∃ m : ℤ, (i = unbdd → m = 0) ∧ ∀ q : ℤ × ℤ, (gridSq h q ∩ U i).Nonempty → n q = m := by
    intro i
    obtain ⟨w₀, hw₀⟩ := (hU_conn i).nonempty
    have hex_big : ∃ w ∈ U unbdd, 2 * (((Rn + 2 : ℕ) : ℝ) + 2) * h < ‖w‖ := by
      by_contra hall; push Not at hall
      exact hU_unbdd (isBounded_iff_forall_norm_le.mpr ⟨2 * (((Rn + 2 : ℕ) : ℝ) + 2) * h, hall⟩)
    let q₀ : ℤ × ℤ := if i = unbdd then
        let w := Classical.choose hex_big
        (⌊w.re / h⌋, ⌊w.im / h⌋)
      else (⌊w₀.re / h⌋, ⌊w₀.im / h⌋)
    have hq₀_meet : (gridSq h q₀ ∩ U i).Nonempty := by
      by_cases hi : i = unbdd
      · subst hi
        have hw_spec := Classical.choose_spec hex_big
        refine ⟨Classical.choose hex_big, ⟨?_, ?_, ?_, ?_⟩, hw_spec.1⟩ <;> simp only [q₀, ↓reduceIte]
        · exact (le_div_iff₀ hh).mp (Int.floor_le _)
        · exact ((div_lt_iff₀ hh).mp (by push_cast; exact Int.lt_floor_add_one _)).le
        · exact (le_div_iff₀ hh).mp (Int.floor_le _)
        · exact ((div_lt_iff₀ hh).mp (by push_cast; exact Int.lt_floor_add_one _)).le
      · refine ⟨w₀, ⟨?_, ?_, ?_, ?_⟩, hw₀⟩ <;> simp only [q₀, hi, ↓reduceIte]
        · exact (le_div_iff₀ hh).mp (Int.floor_le _)
        · exact ((div_lt_iff₀ hh).mp (by push_cast; exact Int.lt_floor_add_one _)).le
        · exact (le_div_iff₀ hh).mp (Int.floor_le _)
        · exact ((div_lt_iff₀ hh).mp (by push_cast; exact Int.lt_floor_add_one _)).le
    have hq₀_unbdd : i = unbdd → n q₀ = 0 := fun hi => by
      have hw_spec := Classical.choose_spec hex_big
      let w := Classical.choose hex_big
      have hq₀_eq : q₀ = (⌊w.re / h⌋, ⌊w.im / h⌋) := by dsimp [q₀]; rw [ite_eq_left hi]
      have hbig : 2 * (((Rn + 2 : ℕ) : ℝ) + 2) * h < |w.re| + |w.im| :=
        hw_spec.2.trans_le (by
          calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by congr 1; exact (Complex.re_add_im w).symm
            _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |w.re| + |w.im| := by simp)
      exact hn0 q₀ (by
        rw [hq₀_eq]
        by_contra hc; rw [not_or, not_lt, not_lt] at hc
        have hx1 : -((Rn + 2 : ℕ) : ℝ) ≤ (⌊w.re / h⌋ : ℝ) := by exact_mod_cast (by omega : -((Rn + 2 : ℕ) : ℤ) ≤ ⌊w.re / h⌋)
        have hx2 : (⌊w.re / h⌋ : ℝ) ≤ ((Rn + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌊w.re / h⌋ ≤ ((Rn + 2 : ℕ) : ℤ))
        have hy1 : -((Rn + 2 : ℕ) : ℝ) ≤ (⌊w.im / h⌋ : ℝ) := by exact_mod_cast (by omega : -((Rn + 2 : ℕ) : ℤ) ≤ ⌊w.im / h⌋)
        have hy2 : (⌊w.im / h⌋ : ℝ) ≤ ((Rn + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌊w.im / h⌋ ≤ ((Rn + 2 : ℕ) : ℤ))
        have hxr : |w.re| ≤ (((Rn + 2 : ℕ) : ℝ) + 1) * h := abs_le.mpr
          ⟨by nlinarith [(le_div_iff₀ hh).mp (Int.floor_le (w.re / h))],
           by nlinarith [(div_lt_iff₀ hh).mp (Int.lt_floor_add_one (w.re / h))]⟩
        have hyr : |w.im| ≤ (((Rn + 2 : ℕ) : ℝ) + 1) * h := abs_le.mpr
          ⟨by nlinarith [(le_div_iff₀ hh).mp (Int.floor_le (w.im / h))],
           by nlinarith [(div_lt_iff₀ hh).mp (Int.lt_floor_add_one (w.im / h))]⟩
        linarith)
    let m := n q₀
    let A₁ : Set ℂ := U i ∩ ⋃ (q : ℤ × ℤ) (_ : n q = m), gridSq h q
    let A₂ : Set ℂ := U i ∩ ⋃ (q : ℤ × ℤ) (_ : n q ≠ m), gridSq h q
    have hsq_closed : ∀ q : ℤ × ℤ, IsClosed (gridSq h q) := fun q =>
      (isClosed_le continuous_const Complex.reCLM.continuous).inter
        ((isClosed_le Complex.reCLM.continuous continuous_const).inter
          ((isClosed_le continuous_const Complex.imCLM.continuous).inter
            (isClosed_le Complex.imCLM.continuous continuous_const)))
    have hloc_fin_closed : ∀ P : ℤ × ℤ → Prop, IsClosed (⋃ (q : ℤ × ℤ) (_ : P q), gridSq h q) := fun P => by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro z hz
      let qz : ℤ × ℤ := (⌊z.re / h⌋, ⌊z.im / h⌋)
      let F : Finset (ℤ × ℤ) := Finset.Icc (qz.1 - 1) (qz.1 + 1) ×ˢ Finset.Icc (qz.2 - 1) (qz.2 + 1)
      let ball : Set ℂ := {w | ((qz.1 - 1 : ℤ) : ℝ) * h < w.re ∧ w.re < ((qz.1 + 2 : ℤ) : ℝ) * h ∧
        ((qz.2 - 1 : ℤ) : ℝ) * h < w.im ∧ w.im < ((qz.2 + 2 : ℤ) : ℝ) * h}
      have hb_o : IsOpen ball :=
        (isOpen_lt continuous_const Complex.reCLM.continuous).inter
          ((isOpen_lt Complex.reCLM.continuous continuous_const).inter
            ((isOpen_lt continuous_const Complex.imCLM.continuous).inter
              (isOpen_lt Complex.imCLM.continuous continuous_const)))
      have hz_b : z ∈ ball := by
        have h1 := (le_div_iff₀ hh).mp (Int.floor_le (z.re / h))
        have h2 := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z.re / h))
        have h3 := (le_div_iff₀ hh).mp (Int.floor_le (z.im / h))
        have h4 := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z.im / h))
        exact ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith⟩
      refine ⟨ball \ ⋃ q ∈ F.filter (fun q => P q), gridSq h q, ?_,
        hb_o.sdiff (isClosed_biUnion_finset fun q _ => hsq_closed q), hz_b, ?_⟩
      · intro w ⟨hwb, hwn⟩ hwU
        obtain ⟨q, hPq, hwq⟩ := Set.mem_iUnion₂.mp hwU
        have hqF : q ∈ F := by
          have hx1 : ((qz.1 - 1 : ℤ) : ℝ) < ((q.1 + 1 : ℤ) : ℝ) := by nlinarith [hwb.1, hwq.2.1]
          have hx2 : (q.1 : ℝ) < ((qz.1 + 2 : ℤ) : ℝ) := by nlinarith [hwb.2.1, hwq.1]
          have hy1 : ((qz.2 - 1 : ℤ) : ℝ) < ((q.2 + 1 : ℤ) : ℝ) := by nlinarith [hwb.2.2.1, hwq.2.2.2]
          have hy2 : (q.2 : ℝ) < ((qz.2 + 2 : ℤ) : ℝ) := by nlinarith [hwb.2.2.2, hwq.2.2.1]
          have hx1z : qz.1 - 1 < q.1 + 1 := by exact_mod_cast hx1
          have hx2z : q.1 < qz.1 + 2 := by exact_mod_cast hx2
          have hy1z : qz.2 - 1 < q.2 + 1 := by exact_mod_cast hy1
          have hy2z : q.2 < qz.2 + 2 := by exact_mod_cast hy2
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        exact hwn (Set.mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨hqF, hPq⟩, hwq⟩)
      · intro hmem; obtain ⟨q, hqF, hzq⟩ := Set.mem_iUnion₂.mp hmem
        exact hz (Set.mem_iUnion₂.mpr ⟨q, (Finset.mem_filter.mp hqF).2, hzq⟩)
    have hcov_U : U i ⊆ A₁ ∪ A₂ := fun z hzU => by
      let q : ℤ × ℤ := (⌊z.re / h⌋, ⌊z.im / h⌋)
      have hzq : z ∈ gridSq h q :=
        ⟨(le_div_iff₀ hh).mp (Int.floor_le _), ((div_lt_iff₀ hh).mp (by push_cast; exact Int.lt_floor_add_one _)).le,
         (le_div_iff₀ hh).mp (Int.floor_le _), ((div_lt_iff₀ hh).mp (by push_cast; exact Int.lt_floor_add_one _)).le⟩
      by_cases hnm : n q = m
      · exact Or.inl ⟨hzU, Set.mem_iUnion₂.mpr ⟨q, hnm, hzq⟩⟩
      · exact Or.inr ⟨hzU, Set.mem_iUnion₂.mpr ⟨q, hnm, hzq⟩⟩
    have hdisj_A : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun z ⟨hzU, hz1⟩ ⟨_, hz2⟩ => by
      obtain ⟨q₁, h1, hzq1⟩ := Set.mem_iUnion₂.mp hz1
      obtain ⟨q₂, h2, hzq2⟩ := Set.mem_iUnion₂.mp hz2
      have heq := hn_eq_adj q₁ q₂ ⟨z, hzq1, hzq2⟩ ⟨i, ⟨z, hzq1, hzU⟩⟩
      exact h2 (heq.symm.trans h1)
    have hne_1 : (U i ∩ A₁).Nonempty := by
      obtain ⟨z, hzq, hzU⟩ := hq₀_meet
      exact ⟨z, hzU, hzU, Set.mem_iUnion₂.mpr ⟨q₀, rfl, hzq⟩⟩
    have hA2_empty : A₂ = ∅ := by
      by_contra hne2
      obtain ⟨z₂, hz₂⟩ := Set.nonempty_iff_ne_empty.mpr hne2
      let C₁ : Set ℂ := ⋃ (q : ℤ × ℤ) (_ : n q = m), gridSq h q
      let C₂ : Set ℂ := ⋃ (q : ℤ × ℤ) (_ : n q ≠ m), gridSq h q
      have h1_cl : IsClosed C₁ := hloc_fin_closed (fun q => n q = m)
      have h2_cl : IsClosed C₂ := hloc_fin_closed (fun q => n q ≠ m)
      have hcov : U i ⊆ C₁ᶜ ∪ C₂ᶜ := fun w hw => by
        by_contra hc; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hc
        exact Set.disjoint_left.mp hdisj_A ⟨hw, hc.1⟩ ⟨hw, hc.2⟩
      have hne1 : (U i ∩ C₁ᶜ).Nonempty := ⟨z₂, hz₂.1, fun h => Set.disjoint_left.mp hdisj_A ⟨hz₂.1, h⟩ hz₂⟩
      have hne2' : (U i ∩ C₂ᶜ).Nonempty := by
        obtain ⟨z₁, hz₁U, hz₁⟩ := hne_1
        exact ⟨z₁, hz₁U, fun h => Set.disjoint_left.mp hdisj_A hz₁ ⟨hz₁U, h⟩⟩
      obtain ⟨w, hwU, hw1, hw2⟩ := (hU_conn i).isPreconnected C₁ᶜ C₂ᶜ h1_cl.isOpen_compl h2_cl.isOpen_compl hcov hne1 hne2'
      rcases hcov_U hwU with h | h
      · exact hw1 h.2
      · exact hw2 h.2
    refine ⟨m, hq₀_unbdd, fun q ⟨z, hzq, hzU⟩ => ?_⟩
    by_contra hnm
    exact Set.eq_empty_iff_forall_notMem.mp hA2_empty z ⟨hzU, Set.mem_iUnion₂.mpr ⟨q, hnm, hzq⟩⟩
  choose m hm_unbdd hm_eq using hn_const
  let nRes : ℤ × ℤ → ℤ := fun q => n q - ∑ i ∈ Finset.univ.erase unbdd, m i * nInd i q
  let cHr : ℤ × ℤ → ℤ := fun e => nRes e - nRes (e.1, e.2 - 1)
  let cVr : ℤ × ℤ → ℤ := fun e => nRes (e.1 - 1, e.2) - nRes e
  have hnRes_zero_U : ∀ q : ℤ × ℤ, (∃ i : Fin M, (gridSq h q ∩ U i).Nonempty) → nRes q = 0 := by
    rintro q ⟨i, hiq⟩; dsimp [nRes]
    rw [hm_eq i q hiq]
    by_cases hiu : i = unbdd
    · rw [hiu, hm_unbdd unbdd rfl, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero (s := Finset.univ.erase unbdd) (f := fun j => m j * nInd j q) fun j hj => by
        have hju : j ≠ unbdd := (Finset.mem_erase.mp hj).1
        have hnm : q ∉ S j := fun hm => hS_disj j unbdd hju q (hS_prop j q hm) (hiu ▸ hiq)
        rw [hnInd j q]; simp [hnm]
    · have hqS : q ∈ S i := hS_mem i hiu q hiq
      have hsum_eq : ∑ j ∈ Finset.univ.erase unbdd, m j * nInd j q = m i := by
        rw [Finset.sum_eq_single i]
        · rw [hnInd i q]; simp [hqS]
        · intro j _ hji
          have hnm : q ∉ S j := fun hm => hS_disj j i hji q (hS_prop j q hm) hiq
          rw [hnInd j q]; simp [hnm]
        · intro hc; exact absurd (Finset.mem_erase.mpr ⟨hiu, Finset.mem_univ i⟩) hc
      rw [hsum_eq, sub_self]
  have hnRes_sub_W : ∀ q : ℤ × ℤ, nRes q ≠ 0 → gridSq h q ⊆ W := fun q hne z hz => by
    by_contra hnot; obtain ⟨i, hi⟩ := hU_cov z hnot
    exact hne (hnRes_zero_U q ⟨i, ⟨z, hz, hi⟩⟩)
  let ω₁e : ℂ → ℝ := fun z => if z ∈ W then ω₁' z else 0
  let ω₂e : ℂ → ℝ := fun z => if z ∈ W then ω₂' z else 0
  have hcHr_eq : ∀ e, cHr e = cH e - ∑ i ∈ Finset.univ.erase unbdd, m i * bH i e := fun e => by
    dsimp [cHr, nRes]; rw [hnH e]; simp_rw [hbH_def, mul_sub, Finset.sum_sub_distrib]; ring
  have hcVr_eq : ∀ e, cVr e = cV e - ∑ i ∈ Finset.univ.erase unbdd, m i * bV i e := fun e => by
    dsimp [cVr, nRes]; rw [hnV e]; simp_rw [hbV_def, mul_sub, Finset.sum_sub_distrib]; ring
  have hres_W_H : ∀ e, cHr e ≠ 0 →
      ∀ x : ℝ, (e.1 : ℝ) * h ≤ x → x ≤ ((e.1 + 1 : ℤ) : ℝ) * h → (⟨x, (e.2 : ℝ) * h⟩ : ℂ) ∈ W := by
    intro e hne x hx1 hx2; rw [hcHr_eq] at hne
    by_cases hc : cH e ≠ 0
    · exact hedgeK_W_H e (hspH e hc) x hx1 hx2
    · push Not at hc; rw [hc, zero_sub, neg_ne_zero] at hne
      obtain ⟨i, hi, hbi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact hbH_W i (Finset.mem_erase.mp hi).1 e (fun h0 => hbi (by simp [h0])) x hx1 hx2
  have hres_W_V : ∀ e, cVr e ≠ 0 →
      ∀ y : ℝ, (e.2 : ℝ) * h ≤ y → y ≤ ((e.2 + 1 : ℤ) : ℝ) * h → (⟨(e.1 : ℝ) * h, y⟩ : ℂ) ∈ W := by
    intro e hne y hy1 hy2; rw [hcVr_eq] at hne
    by_cases hc : cV e ≠ 0
    · exact hedgeK_W_V e (hspV e hc) y hy1 hy2
    · push Not at hc; rw [hc, zero_sub, neg_ne_zero] at hne
      obtain ⟨i, hi, hbi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact hbV_W i (Finset.mem_erase.mp hi).1 e (fun h0 => hbi (by simp [h0])) y hy1 hy2
  have hres_zero : (∑ e ∈ B3, (cHr e : ℝ) * intH ω₁' h e) + (∑ e ∈ B3, (cVr e : ℝ) * intV ω₂' h e) = 0 := by
    have hH_eq : ∑ e ∈ B3, (cHr e : ℝ) * intH ω₁' h e = ∑ e ∈ B3, (cHr e : ℝ) * intH ω₁e h e :=
      Finset.sum_congr rfl fun e _ => by
        by_cases h0 : cHr e = 0; · simp [h0]
        · congr 1; unfold intH; exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
            rw [Set.uIoc_of_le (by push_cast; linarith)] at hx
            dsimp [ω₁e]; rw [ite_eq_left (hres_W_H e h0 x hx.1.le hx.2)])
    have hV_eq : ∑ e ∈ B3, (cVr e : ℝ) * intV ω₂' h e = ∑ e ∈ B3, (cVr e : ℝ) * intV ω₂e h e :=
      Finset.sum_congr rfl fun e _ => by
        by_cases h0 : cVr e = 0; · simp [h0]
        · congr 1; unfold intV; exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => by
            rw [Set.uIoc_of_le (by push_cast; linarith)] at hy
            dsimp [ω₂e]; rw [ite_eq_left (hres_W_V e h0 y hy.1.le hy.2)])
    have hB3_eq' : B3 = Finset.Icc (-↑(Rn + 1) - 2 : ℤ) (↑(Rn + 1) + 2) ×ˢ
        Finset.Icc (-↑(Rn + 1) - 2 : ℤ) (↑(Rn + 1) + 2) := by
      rw [hB3_eq]
      have h1 : -(((Rn + 1) + 2 : ℕ) : ℤ) = -↑(Rn + 1) - 2 := by omega
      have h2 : (((Rn + 1) + 2 : ℕ) : ℤ) = ↑(Rn + 1) + 2 := by omega
      rw [h1, h2]
    rw [hH_eq, hV_eq, hB3_eq']
    have hst := cycle_integral_eq_sum_circ ω₁e ω₂e h (R := Rn + 1) (n := nRes) (cH := cHr) (cV := cVr)
      (fun q hq => by
        dsimp [nRes]; rw [hn0 q hq, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun i _ => by
          have hnm : q ∉ S i := fun hm => by have := hS_box i q hm; omega
          rw [hnInd i q]; simp [hnm])
      (fun _ => rfl) (fun _ => rfl)
    rw [hst]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h0 : nRes q = 0
    · simp [h0]
    · have hqW := hnRes_sub_W q h0
      have hce : circSq ω₁e ω₂e h q = circSq ω₁' ω₂' h q := by
        unfold circSq intH intV
        have hcH : ∀ b : ℤ, (b = q.2 ∨ b = q.2 + 1) →
            ∫ x in ((q.1 : ℝ) * h)..(((q.1 + 1 : ℤ) : ℝ) * h), ω₁e ⟨x, (b : ℝ) * h⟩ =
            ∫ x in ((q.1 : ℝ) * h)..(((q.1 + 1 : ℤ) : ℝ) * h), ω₁' ⟨x, (b : ℝ) * h⟩ := fun b hb =>
          intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => by
            rw [Set.uIoc_of_le (by push_cast; linarith)] at hx
            have hm : (⟨x, (b : ℝ) * h⟩ : ℂ) ∈ W := hqW ⟨hx.1.le, hx.2, by rcases hb with rfl | rfl <;> push_cast <;> linarith, by rcases hb with rfl | rfl <;> push_cast <;> linarith⟩
            dsimp [ω₁e]; rw [ite_eq_left hm])
        have hcV : ∀ a : ℤ, (a = q.1 ∨ a = q.1 + 1) →
            ∫ y in ((q.2 : ℝ) * h)..(((q.2 + 1 : ℤ) : ℝ) * h), ω₂e ⟨(a : ℝ) * h, y⟩ =
            ∫ y in ((q.2 : ℝ) * h)..(((q.2 + 1 : ℤ) : ℝ) * h), ω₂' ⟨(a : ℝ) * h, y⟩ := fun a ha =>
          intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => by
            rw [Set.uIoc_of_le (by push_cast; linarith)] at hy
            have hm : (⟨(a : ℝ) * h, y⟩ : ℂ) ∈ W := hqW ⟨by rcases ha with rfl | rfl <;> push_cast <;> linarith, by rcases ha with rfl | rfl <;> push_cast <;> linarith, hy.1.le, hy.2⟩
            dsimp [ω₂e]; rw [ite_eq_left hm])
        rw [hcH q.2 (Or.inl rfl), hcH (q.2 + 1) (Or.inr rfl), hcV q.1 (Or.inl rfl), hcV (q.1 + 1) (Or.inr rfl)]
      rw [hce, hcirc_zero_W q hqW, mul_zero]
  have hdecomp : (∑ e ∈ B3, (cH e : ℝ) * intH ω₁' h e) + (∑ e ∈ B3, (cV e : ℝ) * intV ω₂' h e) =
      ((∑ e ∈ B3, (cHr e : ℝ) * intH ω₁' h e) + (∑ e ∈ B3, (cVr e : ℝ) * intV ω₂' h e)) +
      ∑ i ∈ Finset.univ.erase unbdd, (m i : ℝ) *
        ((∑ e ∈ B3, (bH i e : ℝ) * intH ω₁' h e) + (∑ e ∈ B3, (bV i e : ℝ) * intV ω₂' h e)) := by
    have h1 : ∀ e, (cH e : ℝ) * intH ω₁' h e = (cHr e : ℝ) * intH ω₁' h e + ∑ i ∈ Finset.univ.erase unbdd, (m i : ℝ) * ((bH i e : ℝ) * intH ω₁' h e) := fun e => by
      rw [hcHr_eq e]; push_cast; rw [sub_mul, Finset.sum_mul]; simp_rw [mul_assoc]; ring
    have h2 : ∀ e, (cV e : ℝ) * intV ω₂' h e = (cVr e : ℝ) * intV ω₂' h e + ∑ i ∈ Finset.univ.erase unbdd, (m i : ℝ) * ((bV i e : ℝ) * intV ω₂' h e) := fun e => by
      rw [hcVr_eq e]; push_cast; rw [sub_mul, Finset.sum_mul]; simp_rw [mul_assoc]; ring
    rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_congr rfl fun e _ => h2 e,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := B3), Finset.sum_comm (s := B3)]
    simp_rw [← Finset.mul_sum, mul_add, Finset.sum_add_distrib]; ring
  rw [hdecomp, hres_zero, zero_add]
  exact Finset.sum_eq_zero fun i hi => by rw [hbd_zero i (Finset.mem_erase.mp hi).1, mul_zero]

private lemma grid_path_ex (edgeInK_H edgeInK_V : ℤ × ℤ → Prop) :
    ∀ u v : ℤ × ℤ,
      Relation.ReflTransGen (fun a b : ℤ × ℤ =>
        (b = (a.1 + 1, a.2) ∧ edgeInK_H a) ∨
        (a = (b.1 + 1, b.2) ∧ edgeInK_H b) ∨
        (b = (a.1, a.2 + 1) ∧ edgeInK_V a) ∨
        (a = (b.1, b.2 + 1) ∧ edgeInK_V b)) u v →
      ∃ (cH cV : ℤ × ℤ → ℤ),
        (∀ e, cH e ≠ 0 → edgeInK_H e) ∧ (∀ e, cV e ≠ 0 → edgeInK_V e) ∧
        (∀ w, cH (w.1 - 1, w.2) - cH w + cV (w.1, w.2 - 1) - cV w =
          (if w = v then 1 else 0) - (if w = u then 1 else 0)) := by
  intro u v hr; induction hr with
  | refl => exact ⟨0, 0, fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ => by simp⟩
  | @tail b d _ hstep ih =>
    obtain ⟨cH, cV, h1, h2, hdiv⟩ := ih
    rcases hstep with ⟨rfl, hbH⟩ | ⟨rfl, hdH⟩ | ⟨rfl, hbV⟩ | ⟨rfl, hdV⟩
    · refine ⟨fun e => cH e + if e = b then 1 else 0, cV,
        fun e he => by by_cases h : e = b; exact h ▸ hbH; exact h1 e (by simpa [h] using he),
        h2, fun w => ?_⟩
      have hd := hdiv w
      have hne_bd : b ≠ (b.1 + 1, b.2) := fun h => by have := congrArg Prod.fst h; omega
      have hne_l : (b.1 - 1, b.2) ≠ b := fun h => by have := congrArg Prod.fst h; omega
      have he1 : (w.1 - 1, w.2) = b ↔ w = (b.1 + 1, b.2) := by constructor <;> intro h <;> ext <;> cases h <;> omega
      dsimp only
      rw [show (if (w.1 - 1, w.2) = b then (1 : ℤ) else 0) = if w = (b.1 + 1, b.2) then 1 else 0 from if_congr he1 rfl rfl]
      by_cases hwb : w = b <;> by_cases hwd : w = (b.1 + 1, b.2)
      · exact absurd (hwb.symm.trans hwd) hne_bd
      · simp only [hwb, ↓reduceIte] at hd ⊢; linarith
      · simp only [hwd, ↓reduceIte] at hd ⊢; linarith
      · simp only [hwb, hwd, ↓reduceIte] at hd ⊢; linarith
    · refine ⟨fun e => cH e - if e = d then 1 else 0, cV,
        fun e he => by by_cases h : e = d; exact h ▸ hdH; exact h1 e (by simpa [h] using he),
        h2, fun w => ?_⟩
      have hd := hdiv w
      have hne_db : d ≠ (d.1 + 1, d.2) := fun h => by have := congrArg Prod.fst h; omega
      have he1 : (w.1 - 1, w.2) = d ↔ w = (d.1 + 1, d.2) := by constructor <;> intro h <;> ext <;> cases h <;> omega
      dsimp only
      rw [show (if (w.1 - 1, w.2) = d then (1 : ℤ) else 0) = if w = (d.1 + 1, d.2) then 1 else 0 from if_congr he1 rfl rfl]
      by_cases hwd : w = d <;> by_cases hwb : w = (d.1 + 1, d.2)
      · exact absurd (hwd.symm.trans hwb) hne_db
      · simp only [hwd, ↓reduceIte] at hd ⊢; linarith
      · simp only [hwb, ↓reduceIte] at hd ⊢; linarith
      · simp only [hwd, hwb, ↓reduceIte] at hd ⊢; linarith
    · refine ⟨cH, fun e => cV e + if e = b then 1 else 0, h1,
        fun e he => by by_cases h : e = b; exact h ▸ hbV; exact h2 e (by simpa [h] using he),
        fun w => ?_⟩
      have hd := hdiv w
      have hne_bd : b ≠ (b.1, b.2 + 1) := fun h => by have := congrArg Prod.snd h; omega
      have he1 : (w.1, w.2 - 1) = b ↔ w = (b.1, b.2 + 1) := by constructor <;> intro h <;> ext <;> cases h <;> omega
      dsimp only
      rw [show (if (w.1, w.2 - 1) = b then (1 : ℤ) else 0) = if w = (b.1, b.2 + 1) then 1 else 0 from if_congr he1 rfl rfl]
      by_cases hwb : w = b <;> by_cases hwd : w = (b.1, b.2 + 1)
      · exact absurd (hwb.symm.trans hwd) hne_bd
      · simp only [hwb, ↓reduceIte] at hd ⊢; linarith
      · simp only [hwd, ↓reduceIte] at hd ⊢; linarith
      · simp only [hwb, hwd, ↓reduceIte] at hd ⊢; linarith
    · refine ⟨cH, fun e => cV e - if e = d then 1 else 0, h1,
        fun e he => by by_cases h : e = d; exact h ▸ hdV; exact h2 e (by simpa [h] using he),
        fun w => ?_⟩
      have hd := hdiv w
      have hne_db : d ≠ (d.1, d.2 + 1) := fun h => by have := congrArg Prod.snd h; omega
      have he1 : (w.1, w.2 - 1) = d ↔ w = (d.1, d.2 + 1) := by constructor <;> intro h <;> ext <;> cases h <;> omega
      dsimp only
      rw [show (if (w.1, w.2 - 1) = d then (1 : ℤ) else 0) = if w = (d.1, d.2 + 1) then 1 else 0 from if_congr he1 rfl rfl]
      by_cases hwd : w = d <;> by_cases hwb : w = (d.1, d.2 + 1)
      · exact absurd (hwd.symm.trans hwb) hne_db
      · simp only [hwd, ↓reduceIte] at hd ⊢; linarith
      · simp only [hwb, ↓reduceIte] at hd ⊢; linarith
      · simp only [hwd, hwb, ↓reduceIte] at hd ⊢; linarith

lemma grid_vertex_pot {h : ℝ} {B3 : Finset (ℤ × ℤ)} {edgeInK_H edgeInK_V : ℤ × ℤ → Prop}
    {ω₁' ω₂' : ℂ → ℝ}
    (hedgeH_B3 : ∀ e, edgeInK_H e → e ∈ B3)
    (hedgeV_B3 : ∀ e, edgeInK_V e → e ∈ B3)
    (hcycle_zero : ∀ {cH cV : ℤ × ℤ → ℤ},
      (∀ e, cH e ≠ 0 → edgeInK_H e) →
      (∀ e, cV e ≠ 0 → edgeInK_V e) →
      (∀ v : ℤ × ℤ, cH (v.1 - 1, v.2) - cH v + cV (v.1, v.2 - 1) - cV v = 0) →
      (∑ e ∈ B3, (cH e : ℝ) * intH ω₁' h e) + (∑ e ∈ B3, (cV e : ℝ) * intV ω₂' h e) = 0) :
    ∃ Φ : ℤ × ℤ → ℝ,
      (∀ e, edgeInK_H e → Φ (e.1 + 1, e.2) - Φ e = intH ω₁' h e) ∧
      (∀ e, edgeInK_V e → Φ (e.1, e.2 + 1) - Φ e = intV ω₂' h e) := by
  classical
  let adj : ℤ × ℤ → ℤ × ℤ → Prop := fun u v =>
    (v = (u.1 + 1, u.2) ∧ edgeInK_H u) ∨
    (u = (v.1 + 1, v.2) ∧ edgeInK_H v) ∨
    (v = (u.1, u.2 + 1) ∧ edgeInK_V u) ∨
    (u = (v.1, v.2 + 1) ∧ edgeInK_V v)
  let Reach : ℤ × ℤ → ℤ × ℤ → Prop := Relation.ReflTransGen adj
  have hReach_symm : ∀ u v, Reach u v → Reach v u := fun u v hr => by
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      have hrev : adj c b := by
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      exact Relation.ReflTransGen.head hrev ih
  let reachSetoid : Setoid (ℤ × ℤ) := ⟨Reach,
    ⟨fun _ => .refl, fun h => hReach_symm _ _ h, fun h1 h2 => h1.trans h2⟩⟩
  let clsRep : ℤ × ℤ → ℤ × ℤ := fun v => Quotient.out (Quotient.mk reachSetoid v)
  have hrep_reach : ∀ v, Reach (clsRep v) v := fun v =>
    Quotient.exact (Quotient.out_eq (Quotient.mk reachSetoid v))
  have hrep_eq : ∀ u v, Reach u v → clsRep u = clsRep v := fun u v hr =>
    congrArg Quotient.out (Quotient.sound hr)
  have hpath := grid_path_ex edgeInK_H edgeInK_V
  let chainEval : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) → ℝ := fun p =>
    (∑ e ∈ B3, (p.1 e : ℝ) * intH ω₁' h e) + (∑ e ∈ B3, (p.2 e : ℝ) * intV ω₂' h e)
  let Φ : ℤ × ℤ → ℝ := fun v => chainEval (Classical.choose (hpath (clsRep v) v (hrep_reach v)),
    Classical.choose (Classical.choose_spec (hpath (clsRep v) v (hrep_reach v))))
  refine ⟨Φ, ?_, ?_⟩
  · intro e he
    have hr : Reach e (e.1 + 1, e.2) := Relation.ReflTransGen.single (Or.inl ⟨rfl, he⟩)
    have hre : clsRep e = clsRep (e.1 + 1, e.2) := hrep_eq e _ hr
    let s1 := Classical.choose_spec (Classical.choose_spec (hpath (clsRep e) e (hrep_reach e)))
    let cH1 := Classical.choose (hpath (clsRep e) e (hrep_reach e))
    let cV1 := Classical.choose (Classical.choose_spec (hpath (clsRep e) e (hrep_reach e)))
    let s2 := Classical.choose_spec (Classical.choose_spec (hpath (clsRep (e.1 + 1, e.2)) (e.1 + 1, e.2) (hrep_reach (e.1 + 1, e.2))))
    let cH2 := Classical.choose (hpath (clsRep (e.1 + 1, e.2)) (e.1 + 1, e.2) (hrep_reach (e.1 + 1, e.2)))
    let cV2 := Classical.choose (Classical.choose_spec (hpath (clsRep (e.1 + 1, e.2)) (e.1 + 1, e.2) (hrep_reach (e.1 + 1, e.2))))
    have hcz := hcycle_zero (cH := fun f => cH2 f - cH1 f - if f = e then 1 else 0) (cV := fun f => cV2 f - cV1 f)
      (fun f hf => by
        by_cases hfe : f = e; · exact hfe ▸ he
        by_cases h2 : cH2 f = 0
        · exact s1.1 f (fun h1 => hf (by simp only [hfe, h2, ↓reduceIte, sub_zero, zero_sub, neg_eq_zero]; exact h1))
        · exact s2.1 f h2)
      (fun f hf => by
        by_cases h2 : cV2 f = 0
        · exact s1.2.1 f (fun h1 => hf (by simp only [h2, zero_sub, neg_eq_zero]; exact h1))
        · exact s2.2.1 f h2)
      (fun w => by
        have hd1 := s1.2.2 w; have hd2 := s2.2.2 w
        have hd2' : cH2 (w.1 - 1, w.2) - cH2 w + cV2 (w.1, w.2 - 1) - cV2 w =
            (if w = (e.1 + 1, e.2) then 1 else 0) - if w = clsRep e then 1 else 0 := by
          simpa only [← hre] using hd2
        have he1 : (w.1 - 1, w.2) = e ↔ w = (e.1 + 1, e.2) := by constructor <;> intro h <;> ext <;> cases h <;> omega
        have hne_e : e ≠ (e.1 + 1, e.2) := fun h => by have := congrArg Prod.fst h; omega
        rw [show (if (w.1 - 1, w.2) = e then (1 : ℤ) else 0) = if w = (e.1 + 1, e.2) then 1 else 0 from if_congr he1 rfl rfl]
        by_cases hwe : w = e <;> by_cases hwe2 : w = (e.1 + 1, e.2)
        · exact absurd (hwe.symm.trans hwe2) hne_e
        · simp only [hwe, ↓reduceIte] at hd1 hd2' ⊢; linarith
        · simp only [hwe2, ↓reduceIte] at hd1 hd2' ⊢; linarith
        · simp only [hwe, hwe2, ↓reduceIte] at hd1 hd2' ⊢; linarith)
    have heB : e ∈ B3 := hedgeH_B3 e he
    have hsum : (∑ f ∈ B3, ((cH2 f - cH1 f - if f = e then 1 else 0 : ℤ) : ℝ) * intH ω₁' h f) +
        (∑ f ∈ B3, ((cV2 f - cV1 f : ℤ) : ℝ) * intV ω₂' h f) = Φ (e.1 + 1, e.2) - Φ e - intH ω₁' h e := by
      dsimp [Φ, chainEval]
      have h1 : ∀ f, ((cH2 f - cH1 f - if f = e then 1 else 0 : ℤ) : ℝ) * intH ω₁' h f =
          (cH2 f : ℝ) * intH ω₁' h f - (cH1 f : ℝ) * intH ω₁' h f - if f = e then intH ω₁' h e else 0 := fun f => by
        by_cases hf : f = e <;> simp [hf] <;> ring
      have h2 : ∀ f, ((cV2 f - cV1 f : ℤ) : ℝ) * intV ω₂' h f =
          (cV2 f : ℝ) * intV ω₂' h f - (cV1 f : ℝ) * intV ω₂' h f := fun f => by push_cast; ring
      rw [Finset.sum_congr rfl fun f _ => h1 f, Finset.sum_congr rfl fun f _ => h2 f,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp [heB]; ring
    linarith
  · intro e he
    have hr : Reach e (e.1, e.2 + 1) := Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, he⟩)))
    have hre : clsRep e = clsRep (e.1, e.2 + 1) := hrep_eq e _ hr
    let s1 := Classical.choose_spec (Classical.choose_spec (hpath (clsRep e) e (hrep_reach e)))
    let cH1 := Classical.choose (hpath (clsRep e) e (hrep_reach e))
    let cV1 := Classical.choose (Classical.choose_spec (hpath (clsRep e) e (hrep_reach e)))
    let s2 := Classical.choose_spec (Classical.choose_spec (hpath (clsRep (e.1, e.2 + 1)) (e.1, e.2 + 1) (hrep_reach (e.1, e.2 + 1))))
    let cH2 := Classical.choose (hpath (clsRep (e.1, e.2 + 1)) (e.1, e.2 + 1) (hrep_reach (e.1, e.2 + 1)))
    let cV2 := Classical.choose (Classical.choose_spec (hpath (clsRep (e.1, e.2 + 1)) (e.1, e.2 + 1) (hrep_reach (e.1, e.2 + 1))))
    have hcz := hcycle_zero (cH := fun f => cH2 f - cH1 f) (cV := fun f => cV2 f - cV1 f - if f = e then 1 else 0)
      (fun f hf => by
        by_cases h2 : cH2 f = 0
        · exact s1.1 f (fun h1 => hf (by simp only [h2, zero_sub, neg_eq_zero]; exact h1))
        · exact s2.1 f h2)
      (fun f hf => by
        by_cases hfe : f = e; · exact hfe ▸ he
        by_cases h2 : cV2 f = 0
        · exact s1.2.1 f (fun h1 => hf (by simp only [hfe, h2, ↓reduceIte, sub_zero, zero_sub, neg_eq_zero]; exact h1))
        · exact s2.2.1 f h2)
      (fun w => by
        have hd1 := s1.2.2 w; have hd2 := s2.2.2 w
        have hd2' : cH2 (w.1 - 1, w.2) - cH2 w + cV2 (w.1, w.2 - 1) - cV2 w =
            (if w = (e.1, e.2 + 1) then 1 else 0) - if w = clsRep e then 1 else 0 := by
          simpa only [← hre] using hd2
        have he1 : (w.1, w.2 - 1) = e ↔ w = (e.1, e.2 + 1) := by constructor <;> intro h <;> ext <;> cases h <;> omega
        have hne_e : e ≠ (e.1, e.2 + 1) := fun h => by have := congrArg Prod.snd h; omega
        rw [show (if (w.1, w.2 - 1) = e then (1 : ℤ) else 0) = if w = (e.1, e.2 + 1) then 1 else 0 from if_congr he1 rfl rfl]
        by_cases hwe : w = e <;> by_cases hwe2 : w = (e.1, e.2 + 1)
        · exact absurd (hwe.symm.trans hwe2) hne_e
        · simp only [hwe, ↓reduceIte] at hd1 hd2' ⊢; linarith
        · simp only [hwe2, ↓reduceIte] at hd1 hd2' ⊢; linarith
        · simp only [hwe, hwe2, ↓reduceIte] at hd1 hd2' ⊢; linarith)
    have heB : e ∈ B3 := hedgeV_B3 e he
    have hsum : (∑ f ∈ B3, ((cH2 f - cH1 f : ℤ) : ℝ) * intH ω₁' h f) +
        (∑ f ∈ B3, ((cV2 f - cV1 f - if f = e then 1 else 0 : ℤ) : ℝ) * intV ω₂' h f) = Φ (e.1, e.2 + 1) - Φ e - intV ω₂' h e := by
      dsimp [Φ, chainEval]
      have h1 : ∀ f, ((cH2 f - cH1 f : ℤ) : ℝ) * intH ω₁' h f =
          (cH2 f : ℝ) * intH ω₁' h f - (cH1 f : ℝ) * intH ω₁' h f := fun f => by push_cast; ring
      have h2 : ∀ f, ((cV2 f - cV1 f - if f = e then 1 else 0 : ℤ) : ℝ) * intV ω₂' h f =
          (cV2 f : ℝ) * intV ω₂' h f - (cV1 f : ℝ) * intV ω₂' h f - if f = e then intV ω₂' h e else 0 := fun f => by
        by_cases hf : f = e <;> simp [hf] <;> ring
      rw [Finset.sum_congr rfl fun f _ => h1 f, Finset.sum_congr rfl fun f _ => h2 f,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp [heB]; ring
    linarith


end GridCohom
end GeoFreeBdy

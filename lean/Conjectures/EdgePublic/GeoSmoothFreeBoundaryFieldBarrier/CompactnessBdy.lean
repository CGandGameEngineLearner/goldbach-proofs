import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorReg

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace Compact

open EL IntReg

/-! ### Exponential boundary test proving `¬(a B_lim ≤ h/2 a.e. near ∂Ω)` -/

private lemma exp_upper_1d {g g' : ℝ → ℝ} {a b σ c_f τ : ℝ}
    (hab : a ≤ b) (hσ : σ = 1 ∨ σ = -1) (hcf : 0 < c_f) (hτ : 0 < τ)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) (hg_glob : Continuous g) (hg'c : Continuous g')
    (hge : ∀ x ∈ Set.Icc a b, c_f ≤ σ * g' x) :
    ∫ x in Set.Icc a b, (if g x < 0 then Real.exp (2 * g x / τ) else 0) ≤ τ / (2 * c_f) := by
  have hg_c : ContinuousOn g (Set.Icc a b) := hg_glob.continuousOn
  have hmono : ∀ x₁ x₂ : ℝ, a ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b →
      c_f * (x₂ - x₁) ≤ σ * (g x₂ - g x₁) := fun x₁ x₂ ha1 h12 hb2 => by
    have hd : ∀ t ∈ Set.uIcc x₁ x₂, HasDerivAt (fun x : ℝ => σ * g x) (σ * g' t) t := fun t ht => by
      rw [Set.uIcc_of_le h12] at ht
      exact (hg t ⟨ha1.trans ht.1, ht.2.trans hb2⟩).const_mul σ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul hg'c).intervalIntegrable x₁ x₂)
    have hlb := intervalIntegral.integral_mono_on (μ := volume) h12 intervalIntegrable_const
      ((continuous_const.mul hg'c).intervalIntegrable x₁ x₂)
      fun t ht => hge t ⟨ha1.trans ht.1, ht.2.trans hb2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlb
    change (x₂ - x₁) * c_f ≤ ∫ u in x₁..x₂, σ * g' u at hlb
    rw [hftc] at hlb; linarith
  have hftc_uv : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → (∀ x ∈ Set.Icc u v, g x ≤ 0) →
      ∫ x in Set.Icc u v, Real.exp (2 * g x / τ) ≤ τ / (2 * c_f) := fun u v hau huv hvb hneg => by
    have hd : ∀ t ∈ Set.uIcc u v, HasDerivAt (fun x : ℝ => Real.exp (2 * g x / τ))
        ((2 / τ) * g' t * Real.exp (2 * g t / τ)) t := fun t ht => by
      rw [Set.uIcc_of_le huv] at ht
      have h1 := ((hg t ⟨hau.trans ht.1, ht.2.trans hvb⟩).const_mul 2).div_const τ
      exact h1.exp.congr_deriv (by ring)
    have hc_der : ContinuousOn (fun t : ℝ => (2 / τ) * (σ * g' t) * Real.exp (2 * g t / τ)) (Set.Icc u v) :=
      (continuousOn_const.mul (continuousOn_const.mul hg'c.continuousOn)).mul
        (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul (hg_c.mono (Set.Icc_subset_Icc hau hvb))).div_const τ))
    have hc_e : ContinuousOn (fun t : ℝ => Real.exp (2 * g t / τ)) (Set.Icc u v) :=
      Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul (hg_c.mono (Set.Icc_subset_Icc hau hvb))).div_const τ)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
      ((hd t ht).const_mul σ).congr_deriv (by ring))
      (hc_der.intervalIntegrable_of_Icc huv)
    have hstep1 : ∫ x in Set.Icc u v, Real.exp (2 * g x / τ) ≤
        (τ / (2 * c_f)) * ∫ x in Set.Icc u v, (2 / τ) * (σ * g' x) * Real.exp (2 * g x / τ) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hc_e.integrableOn_compact isCompact_Icc)
        ((hc_der.integrableOn_compact isCompact_Icc).const_mul _) measurableSet_Icc fun x hx => ?_
      have h1 : 1 ≤ (τ / (2 * c_f)) * ((2 / τ) * (σ * g' x)) := by
        rw [show (τ / (2 * c_f)) * ((2 / τ) * (σ * g' x)) = (σ * g' x) / c_f by field_simp [hτ.ne', hcf.ne'],
            one_le_div hcf]
        exact hge x ⟨hau.trans hx.1, hx.2.trans hvb⟩
      calc Real.exp (2 * g x / τ) = 1 * Real.exp (2 * g x / τ) := (one_mul _).symm
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    have hval_le : ∫ x in Set.Icc u v, (2 / τ) * (σ * g' x) * Real.exp (2 * g x / τ) ≤ 1 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv, hftc]
      have heu_nn : 0 < Real.exp (2 * g u / τ) := Real.exp_pos _
      have heu_le : Real.exp (2 * g u / τ) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hneg u ⟨le_rfl, huv⟩]) hτ.le)
      have hev_nn : 0 < Real.exp (2 * g v / τ) := Real.exp_pos _
      have hev_le : Real.exp (2 * g v / τ) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hneg v ⟨huv, le_rfl⟩]) hτ.le)
      rcases hσ with rfl | rfl <;> linarith
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hval_le (by positivity)).trans_eq (mul_one _))
  have hce_g : Continuous (fun x : ℝ => Real.exp (2 * g x / τ)) :=
    Real.continuous_exp.comp ((continuous_const.mul hg_glob).div_const τ)
  have hi_ind : IntegrableOn (fun x => if g x < 0 then Real.exp (2 * g x / τ) else 0) (Set.Icc a b) :=
    (hce_g.continuousOn.integrableOn_compact isCompact_Icc).mono'
      ((hce_g.aestronglyMeasurable.indicator (s := {x : ℝ | g x < 0}) (isOpen_lt hg_glob continuous_const).measurableSet).congr
        (Filter.Eventually.of_forall fun x => by
          by_cases hlt : g x < 0
          · dsimp only; rw [Set.indicator_of_mem hlt, ite_eq_left hlt]
          · dsimp only; rw [Set.indicator_of_notMem hlt, ite_eq_right hlt]))
      (Filter.Eventually.of_forall fun _ => by split_ifs <;> simp [Real.exp_nonneg])
  rcases hσ with rfl | rfl
  · by_cases ha0 : 0 ≤ g a
    · have hz : ∀ x ∈ Set.Icc a b, (if g x < 0 then Real.exp (2 * g x / τ) else 0) = 0 := fun x hx =>
        ite_eq_right (not_lt.mpr (by have := hmono a x le_rfl hx.1 hx.2; rw [one_mul] at this; linarith [mul_nonneg hcf.le (sub_nonneg.mpr hx.1)]))
      rw [setIntegral_congr_fun measurableSet_Icc hz, integral_zero]; positivity
    · push Not at ha0
      by_cases hb0 : g b ≤ 0
      · have hle : ∀ x ∈ Set.Icc a b, g x ≤ 0 := fun x hx => by
          have := hmono x b hx.1 hx.2 le_rfl; rw [one_mul] at this; linarith [mul_nonneg hcf.le (sub_nonneg.mpr hx.2)]
        have heq : ∫ x in Set.Icc a b, (if g x < 0 then Real.exp (2 * g x / τ) else 0) ≤
            ∫ x in Set.Icc a b, Real.exp (2 * g x / τ) :=
          setIntegral_mono_on hi_ind ((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hg_c).div_const τ)).integrableOn_compact isCompact_Icc)
            measurableSet_Icc fun _ _ => by split_ifs; exact le_rfl; exact Real.exp_nonneg _
        exact heq.trans (hftc_uv a b le_rfl hab le_rfl hle)
      · push Not at hb0
        obtain ⟨xs, hxs, hgxs⟩ := intermediate_value_Icc hab hg_c ⟨ha0.le, hb0.le⟩
        have hle : ∀ x ∈ Set.Icc a xs, g x ≤ 0 := fun x hx => by
          have := hmono x xs hx.1 hx.2 hxs.2; rw [one_mul] at this; linarith [hgxs, mul_nonneg hcf.le (sub_nonneg.mpr hx.2)]
        have hgt : ∀ x ∈ Set.Ioc xs b, 0 < g x := fun x hx => by
          have := hmono xs x hxs.1 hx.1.le hx.2; rw [one_mul] at this; linarith [hgxs, mul_pos hcf (sub_pos.mpr hx.1)]
        have hsp : ∫ x in Set.Icc a b, (if g x < 0 then Real.exp (2 * g x / τ) else 0) =
            ∫ x in Set.Icc a xs, (if g x < 0 then Real.exp (2 * g x / τ) else 0) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← Set.Ioc_union_Ioc_eq_Ioc hxs.1 hxs.2,
              setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc a xs) (h2 : _ ∈ Set.Ioc xs b) => not_lt_of_ge h1.2 h2.1) measurableSet_Ioc
                (hi_ind.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hxs.2)))
                (hi_ind.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hxs.1 le_rfl))),
              setIntegral_congr_fun measurableSet_Ioc fun x hx => ite_eq_right (not_lt.mpr (hgt x hx).le),
              integral_zero, add_zero]
        rw [hsp]
        have heq : ∫ x in Set.Icc a xs, (if g x < 0 then Real.exp (2 * g x / τ) else 0) ≤
            ∫ x in Set.Icc a xs, Real.exp (2 * g x / τ) :=
          setIntegral_mono_on (hi_ind.mono_set (Set.Icc_subset_Icc le_rfl hxs.2))
            ((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul (hg_c.mono (Set.Icc_subset_Icc le_rfl hxs.2))).div_const τ)).integrableOn_compact isCompact_Icc)
            measurableSet_Icc fun _ _ => by split_ifs; exact le_rfl; exact Real.exp_nonneg _
        exact heq.trans (hftc_uv a xs le_rfl hxs.1 hxs.2 hle)
  · by_cases hb0 : 0 ≤ g b
    · have hz : ∀ x ∈ Set.Icc a b, (if g x < 0 then Real.exp (2 * g x / τ) else 0) = 0 := fun x hx =>
        ite_eq_right (not_lt.mpr (by have := hmono x b hx.1 hx.2 le_rfl; rw [neg_one_mul] at this; linarith [mul_nonneg hcf.le (sub_nonneg.mpr hx.2)]))
      rw [setIntegral_congr_fun measurableSet_Icc hz, integral_zero]; positivity
    · push Not at hb0
      by_cases ha0 : g a ≤ 0
      · have hle : ∀ x ∈ Set.Icc a b, g x ≤ 0 := fun x hx => by
          have := hmono a x le_rfl hx.1 hx.2; rw [neg_one_mul] at this; linarith [mul_nonneg hcf.le (sub_nonneg.mpr hx.1)]
        have heq : ∫ x in Set.Icc a b, (if g x < 0 then Real.exp (2 * g x / τ) else 0) ≤
            ∫ x in Set.Icc a b, Real.exp (2 * g x / τ) :=
          setIntegral_mono_on hi_ind ((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hg_c).div_const τ)).integrableOn_compact isCompact_Icc)
            measurableSet_Icc fun _ _ => by split_ifs; exact le_rfl; exact Real.exp_nonneg _
        exact heq.trans (hftc_uv a b le_rfl hab le_rfl hle)
      · push Not at ha0
        obtain ⟨xs, hxs, hgxs⟩ := intermediate_value_Icc' hab hg_c ⟨hb0.le, ha0.le⟩
        have hle : ∀ x ∈ Set.Icc xs b, g x ≤ 0 := fun x hx => by
          have := hmono xs x hxs.1 hx.1 hx.2; rw [neg_one_mul] at this; linarith [hgxs, mul_nonneg hcf.le (sub_nonneg.mpr hx.1)]
        have hgt : ∀ x ∈ Set.Ico a xs, 0 < g x := fun x hx => by
          have := hmono x xs hx.1 hx.2.le hxs.2; rw [neg_one_mul] at this; linarith [hgxs, mul_pos hcf (sub_pos.mpr hx.2)]
        have hsp : ∫ x in Set.Icc a b, (if g x < 0 then Real.exp (2 * g x / τ) else 0) =
            ∫ x in Set.Icc xs b, (if g x < 0 then Real.exp (2 * g x / τ) else 0) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
              MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← Set.Ioc_union_Ioc_eq_Ioc hxs.1 hxs.2,
              setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc a xs) (h2 : _ ∈ Set.Ioc xs b) => not_lt_of_ge h1.2 h2.1) measurableSet_Ioc
                (hi_ind.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hxs.2)))
                (hi_ind.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hxs.1 le_rfl))),
              MeasureTheory.integral_Ioc_eq_integral_Ioo,
              setIntegral_congr_fun measurableSet_Ioo fun x hx => ite_eq_right (not_lt.mpr (hgt x ⟨hx.1.le, hx.2⟩).le),
              integral_zero, zero_add]
        rw [hsp]
        have heq : ∫ x in Set.Icc xs b, (if g x < 0 then Real.exp (2 * g x / τ) else 0) ≤
            ∫ x in Set.Icc xs b, Real.exp (2 * g x / τ) :=
          setIntegral_mono_on (hi_ind.mono_set (Set.Icc_subset_Icc hxs.1 le_rfl))
            ((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul (hg_c.mono (Set.Icc_subset_Icc hxs.1 le_rfl))).div_const τ)).integrableOn_compact isCompact_Icc)
            measurableSet_Icc fun _ _ => by split_ifs; exact le_rfl; exact Real.exp_nonneg _
        exact heq.trans (hftc_uv xs b hxs.1 hxs.2 le_rfl hle)

private lemma exp_boundary_integral_bounds {Ω : Set ℂ} (hΩm : MeasurableSet Ω)
    {w : ℂ} {f : ℂ → ℝ} {r_w ρ : ℝ}
    (hr_w : 0 < r_w) (hρ : 0 < ρ) (hf : ContDiff ℝ smTop f) (hfw : f w = 0)
    (hiff : ∀ z ∈ Metric.ball w r_w, z ∈ Ω ↔ f z < 0)
    (hdx_ne : dx f w ≠ 0) :
    ∃ (r_η c_f c_low C_up τ₀ : ℝ), 0 < r_η ∧ r_η ≤ min (r_w / 2) (ρ / 2) ∧ 0 < c_f ∧ 0 < c_low ∧ 0 < C_up ∧ 0 < τ₀ ∧
      let σ : ℝ := if 0 < dx f w then 1 else -1
      (∀ z ∈ Metric.closedBall w r_η, c_f ≤ σ * dx f z) ∧
      (∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
        c_low ≤ τ⁻¹ * ∫ z in Ω ∩ Metric.closedBall w (r_η / 2), Real.exp (f z / τ)) ∧
      (∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
        ∫ z in Ω ∩ Metric.closedBall w r_η, Real.exp (2 * f z / τ) ≤ C_up * τ) := by
  let σ : ℝ := if 0 < dx f w then 1 else -1
  have hσ_or : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσ_pos : 0 < σ * dx f w := by
    dsimp [σ]; split_ifs with h
    · linarith
    · linarith [lt_of_le_of_ne (le_of_not_gt h) hdx_ne]
  let c_f : ℝ := (σ * dx f w) / 2
  have hcf_pos : 0 < c_f := half_pos hσ_pos
  have hc_sdx : Continuous (fun z => σ * dx f z) := continuous_const.mul (contDiff_dx hf).continuous
  obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.continuousAt_iff.mp hc_sdx.continuousAt c_f hcf_pos
  let r_η : ℝ := min (min (r_w / 2) (ρ / 2)) (r₁ / 2)
  have hr_η : 0 < r_η := lt_min (lt_min (half_pos hr_w) (half_pos hρ)) (half_pos hr₁)
  have hcf_le : ∀ z ∈ Metric.closedBall w r_η, c_f ≤ σ * dx f z := fun z hz => by
    have hd : dist z w < r₁ := lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁))
    have := hr₁_bd hd; rw [Real.dist_eq, abs_lt] at this; dsimp [c_f] at *; linarith
  have hsub_w : Metric.closedBall w r_η ⊆ Metric.ball w r_w := fun z hz =>
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
      (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr_w)))
  obtain ⟨Cf0, hCf0⟩ := (isCompact_closedBall w r_η).exists_bound_of_continuousOn hc_sdx.continuousOn
  let C_f : ℝ := max Cf0 c_f
  have hCf_pos : 0 < C_f := lt_of_lt_of_le hcf_pos (le_max_right _ _)
  have hCf_ge : ∀ z ∈ Metric.closedBall w r_η, σ * dx f z ≤ C_f := fun z hz =>
    (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hCf0 z hz : |σ * dx f z| ≤ Cf0).trans (le_max_left _ _))
  let δ : ℝ := r_η / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hrect_half : ∀ x y : ℝ, |x - w.re| ≤ δ → |y - w.im| ≤ δ →
      (x : ℂ) + y * Complex.I ∈ Metric.closedBall w (r_η / 2) := fun x y hx hy => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖((x : ℂ) + y * Complex.I) - w‖ ^ 2 = (x - w.re) ^ 2 + (y - w.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pow_two]
    have h1 : (x - w.re) ^ 2 ≤ δ ^ 2 := by have := pow_le_pow_left₀ (abs_nonneg _) hx 2; rwa [sq_abs] at this
    have h2 : (y - w.im) ^ 2 ≤ δ ^ 2 := by have := pow_le_pow_left₀ (abs_nonneg _) hy 2; rwa [sq_abs] at this
    nlinarith [norm_nonneg (((x : ℂ) + y * Complex.I) - w), hδ, show r_η / 2 = 2 * δ by dsimp [δ]; ring]
  let c₀ : ℝ := c_f * δ / 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hmono_x : ∀ y x₁ x₂ : ℝ, |y - w.im| ≤ δ → w.re - δ ≤ x₁ → x₂ ≤ w.re + δ → x₁ ≤ x₂ →
      c_f * (x₂ - x₁) ≤ σ * (f ((x₂ : ℂ) + y * Complex.I) - f ((x₁ : ℂ) + y * Complex.I)) :=
    fun y x₁ x₂ hy hx1 hx2 h12 => by
      have hd : ∀ t ∈ Set.uIcc x₁ x₂, HasDerivAt (fun x : ℝ => σ * f ((x : ℂ) + y * Complex.I))
          (σ * dx f ((t : ℂ) + y * Complex.I)) t := fun t _ => by
        have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) + y * Complex.I) 1 t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * Complex.I)
        have hfd := (hf.differentiable smTop_ne_zero _).hasFDerivAt.comp_hasDerivAt t hlin
        exact (hfd.congr_deriv (by rw [← dx_eq_fderiv (hf.differentiable smTop_ne_zero _)])).const_mul σ
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hc_sdx.comp (Complex.continuous_ofReal.add continuous_const)).intervalIntegrable x₁ x₂)
      have hlb := intervalIntegral.integral_mono_on (μ := volume) h12 intervalIntegrable_const
        ((hc_sdx.comp (Complex.continuous_ofReal.add continuous_const)).intervalIntegrable x₁ x₂)
        fun t ht => hcf_le _ ((Metric.closedBall_subset_closedBall (by linarith : r_η / 2 ≤ r_η))
          (hrect_half t y (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) hy))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlb
      change (x₂ - x₁) * c_f ≤ ∫ t in x₁..x₂, σ * dx f ((t : ℂ) + y * Complex.I) at hlb
      rw [hftc] at hlb; linarith
  have hf_neg0 : f (((w.re - σ * δ : ℝ) : ℂ) + w.im * Complex.I) ≤ -2 * c₀ := by
    by_cases hdx_p : 0 < dx f w
    · have hσe : σ = 1 := ite_eq_left hdx_p
      have hm := hmono_x w.im (w.re - δ) w.re (by simp [hδ.le]) le_rfl (by linarith) (by linarith)
      rw [Complex.re_add_im w, hfw, hσe, one_mul] at hm
      rw [hσe, one_mul]; dsimp [c₀]; linarith
    · have hσe : σ = -1 := ite_eq_right hdx_p
      have hm := hmono_x w.im w.re (w.re + δ) (by simp [hδ.le]) (by linarith) le_rfl (by linarith)
      rw [Complex.re_add_im w, hfw, hσe, neg_one_mul] at hm
      rw [hσe, neg_one_mul, sub_neg_eq_add]; dsimp [c₀]; linarith
  have hf_pos0 : 2 * c₀ ≤ f (((w.re + σ * δ : ℝ) : ℂ) + w.im * Complex.I) := by
    by_cases hdx_p : 0 < dx f w
    · have hσe : σ = 1 := ite_eq_left hdx_p
      have hm := hmono_x w.im w.re (w.re + δ) (by simp [hδ.le]) (by linarith) le_rfl (by linarith)
      rw [Complex.re_add_im w, hfw, hσe, one_mul] at hm
      rw [hσe, one_mul]; dsimp [c₀]; linarith
    · have hσe : σ = -1 := ite_eq_right hdx_p
      have hm := hmono_x w.im (w.re - δ) w.re (by simp [hδ.le]) le_rfl (by linarith) (by linarith)
      rw [Complex.re_add_im w, hfw, hσe, neg_one_mul] at hm
      rw [hσe, neg_one_mul, ← sub_eq_add_neg]; dsimp [c₀]; linarith
  have hcL : Continuous (fun y : ℝ => f (((w.re - σ * δ : ℝ) : ℂ) + y * Complex.I)) :=
    hf.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hcR : Continuous (fun y : ℝ => f (((w.re + σ * δ : ℝ) : ℂ) + y * Complex.I)) :=
    hf.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  obtain ⟨η₁, hη₁, hη₁_bd⟩ := Metric.continuousAt_iff.mp (hcL.continuousAt (x := w.im)) c₀ hc₀_pos
  obtain ⟨η₂, hη₂, hη₂_bd⟩ := Metric.continuousAt_iff.mp (hcR.continuousAt (x := w.im)) c₀ hc₀_pos
  let η_y : ℝ := min δ (min (η₁ / 2) (η₂ / 2))
  have hηy_pos : 0 < η_y := lt_min hδ (lt_min (half_pos hη₁) (half_pos hη₂))
  let c_low : ℝ := η_y / C_f
  let C_up : ℝ := r_η / c_f
  let τ₀ : ℝ := c₀ / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨r_η, c_f, c_low, C_up, τ₀, hr_η, min_le_left _ _, hcf_pos, by positivity, by positivity, by positivity, hcf_le, ?_, ?_⟩
  · intro τ hτ hτ_le
    let R_box : Set ℂ := {z | z.re ∈ Set.Icc (w.re - δ) (w.re + δ) ∧ z.im ∈ Set.Icc (w.im - η_y) (w.im + η_y)}
    have hR_sub : R_box ⊆ Metric.closedBall w (r_η / 2) := fun z ⟨hx, hy⟩ => by
      rw [← Complex.re_add_im z]
      have hηd : η_y ≤ δ := min_le_left _ _
      exact hrect_half z.re z.im (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (abs_le.mpr ⟨by linarith [hy.1, hηd], by linarith [hy.2, hηd]⟩)
    let Hfun : ℝ × ℝ → ℝ := fun p => if f ((p.1 : ℂ) + p.2 * Complex.I) < 0 then Real.exp (f ((p.1 : ℂ) + p.2 * Complex.I) / τ) else 0
    have hslice : ∀ y ∈ Set.Icc (w.im - η_y) (w.im + η_y),
        (2 * C_f)⁻¹ ≤ τ⁻¹ * ∫ x in Set.Icc (w.re - δ) (w.re + δ), Hfun (x, y) := fun y hy => by
      have hηd : η_y ≤ δ := min_le_left _ _
      have hη1 : η_y ≤ η₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hη2 : η_y ≤ η₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hy_δ : |y - w.im| ≤ δ := abs_le.mpr ⟨by linarith [hy.1, hηd], by linarith [hy.2, hηd]⟩
      have hfL : f (((w.re - σ * δ : ℝ) : ℂ) + y * Complex.I) ≤ -c₀ := by
        have hd : dist y w.im < η₁ := by
          rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hy.1, hη1], by linarith [hy.2, hη1]⟩) (half_lt_self hη₁)
        have := hη₁_bd hd; rw [Real.dist_eq, abs_lt] at this; linarith [hf_neg0]
      have hfR : c₀ ≤ f (((w.re + σ * δ : ℝ) : ℂ) + y * Complex.I) := by
        have hd : dist y w.im < η₂ := by
          rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hy.1, hη2], by linarith [hy.2, hη2]⟩) (half_lt_self hη₂)
        have := hη₂_bd hd; rw [Real.dist_eq, abs_lt] at this; linarith [hf_pos0]
      let g : ℝ → ℝ := fun x => f ((x : ℂ) + y * Complex.I)
      have hg_c : Continuous g := hf.continuous.comp (Complex.continuous_ofReal.add continuous_const)
      have hge_exp : ∀ x ∈ Set.Icc (w.re - δ) (w.re + δ),
          C_f⁻¹ * ((σ * dx f ((x : ℂ) + y * Complex.I)) * (τ⁻¹ * Real.exp (g x / τ))) ≤
          τ⁻¹ * Real.exp (g x / τ) := fun x hx => by
        have hub := hCf_ge _ ((Metric.closedBall_subset_closedBall (by linarith : r_η / 2 ≤ r_η))
          (hrect_half x y (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) hy_δ))
        have h1 : C_f⁻¹ * (σ * dx f ((x : ℂ) + y * Complex.I)) ≤ 1 := by
          rw [inv_mul_le_iff₀ hCf_pos, mul_one]; exact hub
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 (by positivity)
      have h1m : 1 / 2 ≤ 1 - Real.exp (-c₀ / τ) := by
        have : -c₀ / τ ≤ -Real.log 2 := by
          rw [div_le_iff₀ hτ]
          have := mul_le_mul_of_nonneg_left hτ_le hlog2.le
          have hc : Real.log 2 * (c₀ / Real.log 2) = c₀ := mul_div_cancel₀ _ hlog2.ne'
          linarith
        have hle : Real.exp (-c₀ / τ) ≤ 1 / 2 :=
          (Real.exp_le_exp.mpr this).trans_eq (by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num)
        linarith
      have hi_H : IntegrableOn (fun x => τ⁻¹ * Hfun (x, y)) (Set.Icc (w.re - δ) (w.re + δ)) := by
        have hce : Continuous (fun x => τ⁻¹ * Real.exp (g x / τ)) := continuous_const.mul (Real.continuous_exp.comp (hg_c.div_const τ))
        exact (hce.continuousOn.integrableOn_compact isCompact_Icc).mono'
          ((hce.aestronglyMeasurable.indicator (s := {x : ℝ | g x < 0}) (isOpen_lt hg_c continuous_const).measurableSet).congr
            (Filter.Eventually.of_forall fun x => by
              dsimp only [Hfun, g]; by_cases h : f ((x : ℂ) + y * Complex.I) < 0
              · rw [Set.indicator_of_mem h, ite_eq_left h]
              · rw [Set.indicator_of_notMem h, ite_eq_right h, mul_zero]))
          (Filter.Eventually.of_forall fun x => by
            dsimp only [Hfun, g]; split_ifs
            · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            · rw [mul_zero, norm_zero]; positivity)
      have hce_d : Continuous (fun x : ℝ => (σ * dx f ((x : ℂ) + y * Complex.I)) * (τ⁻¹ * Real.exp (g x / τ))) :=
        (hc_sdx.comp (Complex.continuous_ofReal.add continuous_const)).mul (continuous_const.mul (Real.continuous_exp.comp (hg_c.div_const τ)))
      have hce : Continuous (fun x : ℝ => τ⁻¹ * Real.exp (g x / τ)) := continuous_const.mul (Real.continuous_exp.comp (hg_c.div_const τ))
      by_cases hσ1 : 0 < dx f w
      · have hσe : σ = 1 := ite_eq_left hσ1
        have hg_l : g (w.re - δ) ≤ -c₀ := by simpa [g, hσe] using hfL
        have hg_r : c₀ ≤ g (w.re + δ) := by simpa [g, hσe] using hfR
        obtain ⟨xs, hxs, hgx⟩ := intermediate_value_Icc (by linarith : w.re - δ ≤ w.re + δ) hg_c.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (g (w.re - δ)) (g (w.re + δ)) from ⟨by linarith, by linarith⟩)
        have hlt_neg : ∀ x ∈ Set.Ico (w.re - δ) xs, g x < 0 := fun x hx => by
          have hm := hmono_x y x xs hy_δ hx.1 hxs.2 hx.2.le; rw [hσe, one_mul] at hm
          change _ ≤ g xs - g x at hm; linarith [hgx, mul_pos hcf_pos (sub_pos.mpr hx.2)]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := w.re - δ) (b := xs)
          (f := fun x => Real.exp (g x / τ)) (f' := fun t => (σ * dx f ((t : ℂ) + y * Complex.I)) * (τ⁻¹ * Real.exp (g t / τ)))
          (fun t _ => (((((hf.differentiable smTop_ne_zero _).hasFDerivAt.comp_hasDerivAt t
            (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * Complex.I))).congr_deriv
            (by rw [← dx_eq_fderiv (hf.differentiable smTop_ne_zero _)])).div_const τ).exp).congr_deriv
            (by rw [hσe, one_mul]; dsimp only [g, Function.comp_apply]; ring))
          (hce_d.intervalIntegrable _ _)
        have hval : 1 / 2 ≤ ∫ t in (w.re - δ)..xs, (σ * dx f ((t : ℂ) + y * Complex.I)) * (τ⁻¹ * Real.exp (g t / τ)) := by
          rw [hftc, show g xs = 0 from hgx, zero_div, Real.exp_zero]
          linarith [Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hg_l hτ.le), h1m]
        have hlb2 : C_f⁻¹ * (1 / 2) ≤ ∫ x in Set.Ico (w.re - δ) xs, τ⁻¹ * Real.exp (g x / τ) :=
          (mul_le_mul_of_nonneg_left hval (by positivity)).trans (by
            rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hxs.1, ← MeasureTheory.integral_Ico_eq_integral_Ioc]
            exact setIntegral_mono_on (((continuous_const.mul hce_d).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self)
              ((hce.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self)
              measurableSet_Ico fun x hx => hge_exp x ⟨hx.1, hx.2.le.trans hxs.2⟩)
        have hsub_le : ∫ x in Set.Ico (w.re - δ) xs, τ⁻¹ * Real.exp (g x / τ) ≤
            τ⁻¹ * ∫ x in Set.Icc (w.re - δ) (w.re + δ), Hfun (x, y) := by
          have heq_l : ∫ x in Set.Ico (w.re - δ) xs, τ⁻¹ * Real.exp (g x / τ) =
              ∫ x in Set.Ico (w.re - δ) xs, τ⁻¹ * Hfun (x, y) :=
            setIntegral_congr_fun measurableSet_Ico fun x hx => by
              dsimp [Hfun, g]; rw [ite_eq_left (hlt_neg x hx)]
          rw [heq_l, ← integral_const_mul (r := τ⁻¹) (f := fun x => Hfun (x, y))]
          exact setIntegral_mono_set hi_H (Filter.Eventually.of_forall fun _ => by dsimp [Hfun]; split_ifs <;> positivity)
            (Filter.Eventually.of_forall fun x (hx : x ∈ Set.Ico (w.re - δ) xs) => ⟨hx.1, hx.2.le.trans hxs.2⟩)
        exact (show (2 * C_f)⁻¹ = C_f⁻¹ * (1 / 2) by ring).le.trans (hlb2.trans hsub_le)
      · have hσe : σ = -1 := ite_eq_right hσ1
        have hg_r : g (w.re + δ) ≤ -c₀ := by simpa [g, hσe, sub_eq_add_neg] using hfL
        have hg_l : c₀ ≤ g (w.re - δ) := by simpa [g, hσe, sub_eq_add_neg] using hfR
        obtain ⟨xs, hxs, hgx⟩ := intermediate_value_Icc' (by linarith : w.re - δ ≤ w.re + δ) hg_c.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (g (w.re + δ)) (g (w.re - δ)) from ⟨by linarith, by linarith⟩)
        have hlt_neg : ∀ x ∈ Set.Ioc xs (w.re + δ), g x < 0 := fun x hx => by
          have hm := hmono_x y xs x hy_δ hxs.1 hx.2 hx.1.le; rw [hσe, neg_one_mul] at hm
          change _ ≤ -(g x - g xs) at hm; linarith [hgx, mul_pos hcf_pos (sub_pos.mpr hx.1)]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := xs) (b := w.re + δ)
          (f := fun x => -Real.exp (g x / τ)) (f' := fun t => (σ * dx f ((t : ℂ) + y * Complex.I)) * (τ⁻¹ * Real.exp (g t / τ)))
          (fun t _ => ((((((hf.differentiable smTop_ne_zero _).hasFDerivAt.comp_hasDerivAt t
            (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * Complex.I))).congr_deriv
            (by rw [← dx_eq_fderiv (hf.differentiable smTop_ne_zero _)])).div_const τ).exp).neg).congr_deriv
            (by rw [hσe, neg_one_mul]; dsimp only [g, Function.comp_apply]; ring))
          (hce_d.intervalIntegrable _ _)
        have hval : 1 / 2 ≤ ∫ t in xs..(w.re + δ), (σ * dx f ((t : ℂ) + y * Complex.I)) * (τ⁻¹ * Real.exp (g t / τ)) := by
          rw [hftc, show g xs = 0 from hgx, zero_div, Real.exp_zero]
          linarith [Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hg_r hτ.le), h1m]
        have hlb2 : C_f⁻¹ * (1 / 2) ≤ ∫ x in Set.Ioc xs (w.re + δ), τ⁻¹ * Real.exp (g x / τ) :=
          (mul_le_mul_of_nonneg_left hval (by positivity)).trans (by
            rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hxs.2]
            exact setIntegral_mono_on (((continuous_const.mul hce_d).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
              ((hce.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
              measurableSet_Ioc fun x hx => hge_exp x ⟨hxs.1.trans hx.1.le, hx.2⟩)
        have hsub_le : ∫ x in Set.Ioc xs (w.re + δ), τ⁻¹ * Real.exp (g x / τ) ≤
            τ⁻¹ * ∫ x in Set.Icc (w.re - δ) (w.re + δ), Hfun (x, y) := by
          have heq_l : ∫ x in Set.Ioc xs (w.re + δ), τ⁻¹ * Real.exp (g x / τ) =
              ∫ x in Set.Ioc xs (w.re + δ), τ⁻¹ * Hfun (x, y) :=
            setIntegral_congr_fun measurableSet_Ioc fun x hx => by
              dsimp [Hfun, g]; rw [ite_eq_left (hlt_neg x hx)]
          rw [heq_l, ← integral_const_mul (r := τ⁻¹) (f := fun x => Hfun (x, y))]
          exact setIntegral_mono_set hi_H (Filter.Eventually.of_forall fun _ => by dsimp [Hfun]; split_ifs <;> positivity)
            (Filter.Eventually.of_forall fun x (hx : x ∈ Set.Ioc xs (w.re + δ)) => ⟨hxs.1.trans hx.1.le, hx.2⟩)
        exact (show (2 * C_f)⁻¹ = C_f⁻¹ * (1 / 2) by ring).le.trans (hlb2.trans hsub_le)
    have hH_int : IntegrableOn Hfun (Set.Icc (w.re - δ) (w.re + δ) ×ˢ Set.Icc (w.im - η_y) (w.im + η_y)) (volume.prod volume) := by
      have hc_e : Continuous (fun p : ℝ × ℝ => Real.exp (f ((p.1 : ℂ) + p.2 * Complex.I) / τ)) :=
        Real.continuous_exp.comp ((hf.continuous.comp ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).div_const τ)
      refine (hc_e.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono'
        ((hc_e.aestronglyMeasurable.indicator (isOpen_lt (hf.continuous.comp
          ((Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))) continuous_const).measurableSet).congr
          (Filter.Eventually.of_forall fun p => by
            dsimp [Hfun]; by_cases h : f ((p.1 : ℂ) + p.2 * Complex.I) < 0
            · rw [Set.indicator_of_mem h, ite_eq_left h]
            · rw [Set.indicator_of_notMem h, ite_eq_right h]))
        (Filter.Eventually.of_forall fun p => by dsimp [Hfun]; split_ifs <;> simp [Real.exp_nonneg])
    have hfub : ∫ z in R_box, (if f z < 0 then Real.exp (f z / τ) else 0) =
        ∫ y in Set.Icc (w.im - η_y) (w.im + η_y), ∫ x in Set.Icc (w.re - δ) (w.re + δ), Hfun (x, y) := by
      have hmp := (Complex.volume_preserving_equiv_real_prod.symm).setIntegral_preimage_emb
        (Complex.measurableEquivRealProd.symm.measurableEmbedding)
        (fun z : ℂ => if f z < 0 then Real.exp (f z / τ) else 0) R_box
      have hH_prod : Integrable Hfun ((volume.restrict (Set.Icc (w.re - δ) (w.re + δ))).prod (volume.restrict (Set.Icc (w.im - η_y) (w.im + η_y)))) := by
        rw [Measure.prod_restrict]; exact hH_int
      have hswap := MeasureTheory.integral_prod_symm Hfun hH_prod
      rw [Measure.prod_restrict] at hswap
      have hpre : Complex.measurableEquivRealProd.symm ⁻¹' R_box = Set.Icc (w.re - δ) (w.re + δ) ×ˢ Set.Icc (w.im - η_y) (w.im + η_y) := by
        ext ⟨x, y⟩; simp only [R_box, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, Complex.measurableEquivRealProd]; tauto
      rw [hpre] at hmp
      rw [← hmp]
      have hH_eq : ∫ p : ℝ × ℝ in Set.Icc (w.re - δ) (w.re + δ) ×ˢ Set.Icc (w.im - η_y) (w.im + η_y),
          (if f (Complex.measurableEquivRealProd.symm p) < 0 then Real.exp (f (Complex.measurableEquivRealProd.symm p) / τ) else 0) ∂(volume.prod volume) =
          ∫ p in Set.Icc (w.re - δ) (w.re + δ) ×ˢ Set.Icc (w.im - η_y) (w.im + η_y), Hfun p ∂(volume.prod volume) :=
        setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ => by
          have hp : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + p.2 * Complex.I := by
            apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
          rw [hp]
      change ∫ p in Set.Icc (w.re - δ) (w.re + δ) ×ˢ Set.Icc (w.im - η_y) (w.im + η_y), _ ∂(volume.prod volume) = _
      exact hH_eq.trans hswap
    have hR_le : ∫ z in R_box, (if f z < 0 then Real.exp (f z / τ) else 0) ≤
        ∫ z in Ω ∩ Metric.closedBall w (r_η / 2), Real.exp (f z / τ) := by
      have h1 : ∫ z in Ω ∩ Metric.closedBall w (r_η / 2), Real.exp (f z / τ) =
          ∫ z in Metric.closedBall w (r_η / 2), (if f z < 0 then Real.exp (f z / τ) else 0) := by
        rw [← integral_indicator (hΩm.inter measurableSet_closedBall), ← integral_indicator measurableSet_closedBall]
        congr 1; ext z
        by_cases hz : z ∈ Metric.closedBall w (r_η / 2)
        · have hi := hiff z (hsub_w (Metric.closedBall_subset_closedBall (by linarith) hz))
          by_cases hΩz : z ∈ Ω
          · simp [hz, hΩz, hi.mp hΩz]
          · simp [hz, hΩz, not_lt.mpr (not_lt.mp fun hlt => hΩz (hi.mpr hlt))]
        · simp [hz]
      rw [h1]
      exact setIntegral_mono_set
        (((Real.continuous_exp.comp (hf.continuous.div_const τ)).continuousOn.integrableOn_compact (isCompact_closedBall w (r_η / 2))).mono'
          (((Real.continuous_exp.comp (hf.continuous.div_const τ)).aestronglyMeasurable.indicator (isOpen_lt hf.continuous continuous_const).measurableSet).congr
            (Filter.Eventually.of_forall fun z => by
              by_cases h : f z < 0
              · change ({u : ℂ | f u < 0}).indicator (fun x => Real.exp (f x / τ)) z = if f z < 0 then Real.exp (f z / τ) else 0
                rw [Set.indicator_of_mem h, ite_eq_left h]
              · change ({u : ℂ | f u < 0}).indicator (fun x => Real.exp (f x / τ)) z = if f z < 0 then Real.exp (f z / τ) else 0
                rw [Set.indicator_of_notMem h, ite_eq_right h]))
          (Filter.Eventually.of_forall fun z => by split_ifs <;> simp [Real.exp_nonneg]))
        (Filter.Eventually.of_forall fun z => by dsimp only [Pi.zero_apply]; split_ifs <;> positivity)
        (Filter.Eventually.of_forall hR_sub)
    have hlow_y : c_low ≤ ∫ y in Set.Icc (w.im - η_y) (w.im + η_y),
        τ⁻¹ * ∫ x in Set.Icc (w.re - δ) (w.re + δ), Hfun (x, y) := by
      have h1 : ∫ _y in Set.Icc (w.im - η_y) (w.im + η_y), (2 * C_f)⁻¹ = c_low := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            show w.im + η_y - (w.im - η_y) = 2 * η_y by ring, ENNReal.toReal_ofReal (by positivity)]
        dsimp [c_low]; field_simp [hCf_pos.ne']
      rw [← h1]
      have hH_prod : Integrable Hfun ((volume.restrict (Set.Icc (w.re - δ) (w.re + δ))).prod (volume.restrict (Set.Icc (w.im - η_y) (w.im + η_y)))) := by
        rw [Measure.prod_restrict]; exact hH_int
      exact setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (hH_prod.integral_prod_right.const_mul τ⁻¹) measurableSet_Icc hslice
    rw [integral_const_mul] at hlow_y
    exact hlow_y.trans (by rw [← hfub]; exact mul_le_mul_of_nonneg_left hR_le (by positivity))
  · intro τ hτ _
    let B_sq : Set ℂ := {z | z.re ∈ Set.Icc (w.re - r_η) (w.re + r_η) ∧ z.im ∈ Set.Icc (w.im - r_η) (w.im + r_η)}
    have hsub_sq : Metric.closedBall w r_η ⊆ B_sq := fun z hz => by
      have hd : ‖z - w‖ ≤ r_η := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hd)
      have him := abs_le.mp ((Complex.abs_im_le_norm _).trans hd)
      exact ⟨⟨by simp at hre; linarith, by simp at hre; linarith⟩, ⟨by simp at him; linarith, by simp at him; linarith⟩⟩
    let Gfun : ℝ × ℝ → ℝ := fun p => if (p.1 : ℂ) + p.2 * Complex.I ∈ Ω ∩ Metric.closedBall w r_η
      then Real.exp (2 * f ((p.1 : ℂ) + p.2 * Complex.I) / τ) else 0
    have hG_int : IntegrableOn Gfun (Set.Icc (w.re - r_η) (w.re + r_η) ×ˢ Set.Icc (w.im - r_η) (w.im + r_η)) (volume.prod volume) := by
      have hc_e : Continuous (fun p : ℝ × ℝ => Real.exp (2 * f ((p.1 : ℂ) + p.2 * Complex.I) / τ)) :=
        Real.continuous_exp.comp (((continuous_const.mul (hf.continuous.comp
          ((Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))))).div_const τ)
      let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | (q.1 : ℂ) + q.2 * Complex.I ∈ Ω ∩ Metric.closedBall w r_η}
      have hmS : MeasurableSet S :=
        (Complex.continuous_ofReal.comp continuous_fst |>.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable
          (hΩm.inter measurableSet_closedBall)
      have hG_m : AEStronglyMeasurable Gfun (volume.prod volume) := by
        refine (hc_e.aestronglyMeasurable.indicator hmS).congr (Filter.Eventually.of_forall fun p => ?_)
        dsimp [Gfun]
        by_cases h : p ∈ S
        · rw [Set.indicator_of_mem h]; exact (ite_eq_left (show (p.1 : ℂ) + p.2 * Complex.I ∈ Ω ∩ Metric.closedBall w r_η from h)).symm
        · rw [Set.indicator_of_notMem h]; exact (ite_eq_right (show (p.1 : ℂ) + p.2 * Complex.I ∉ Ω ∩ Metric.closedBall w r_η from h)).symm
      exact (hc_e.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono'
        hG_m.restrict
        (Filter.Eventually.of_forall fun p => by dsimp [Gfun]; split_ifs <;> simp [Real.exp_nonneg])
    have hslice : ∀ y ∈ Set.Icc (w.im - r_η) (w.im + r_η),
        ∫ x in Set.Icc (w.re - r_η) (w.re + r_η), Gfun (x, y) ≤ τ / (2 * c_f) := fun y hy => by
      have hdiscr : (y - w.im) ^ 2 ≤ r_η ^ 2 := by
        have hy_a : |y - w.im| ≤ r_η := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        nlinarith [sq_abs (y - w.im), hr_η, pow_le_pow_left₀ (abs_nonneg (y - w.im)) hy_a 2]
      let s := Real.sqrt (r_η ^ 2 - (y - w.im) ^ 2)
      let a := w.re - s; let b := w.re + s
      have hab : a ≤ b := by dsimp [a, b]; linarith [Real.sqrt_nonneg (r_η ^ 2 - (y - w.im) ^ 2)]
      have hcb : ∀ x ∈ Set.Icc a b, (x : ℂ) + y * Complex.I ∈ Metric.closedBall w r_η := fun x hx => by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hab' : (x - w.re) ^ 2 ≤ r_η ^ 2 - (y - w.im) ^ 2 := by
          have : |x - w.re| ≤ s := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have := pow_le_pow_left₀ (abs_nonneg _) this 2
          rw [sq_abs, Real.sq_sqrt (by linarith)] at this; exact this
        have hsq : ‖((x : ℂ) + y * Complex.I) - w‖ ^ 2 ≤ r_η ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa [pow_two] using by linarith
        nlinarith [norm_nonneg (((x : ℂ) + y * Complex.I) - w), hr_η]
      have hsub_ab : Set.Icc a b ⊆ Set.Icc (w.re - r_η) (w.re + r_η) := fun x hx => by
        have hs_le : s ≤ r_η := (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y - w.im)])).trans_eq (Real.sqrt_sq hr_η.le)
        exact ⟨by dsimp [a] at hx; linarith [hx.1], by dsimp [b] at hx; linarith [hx.2]⟩
      have hzero_out : ∀ x ∈ Set.Icc (w.re - r_η) (w.re + r_η), x ∉ Set.Icc a b → Gfun (x, y) = 0 := fun x _ hnx => by
        dsimp [Gfun]; refine ite_eq_right fun ⟨_, hmem⟩ => hnx ?_
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem
        have hsq : (x - w.re) ^ 2 + (y - w.im) ^ 2 ≤ r_η ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hmem 2
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; simpa [pow_two] using this
        have hab' : |x - w.re| ≤ s := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        exact ⟨by dsimp [a]; linarith [(abs_le.mp hab').1], by dsimp [b]; linarith [(abs_le.mp hab').2]⟩
      have heq_ab : ∫ x in Set.Icc (w.re - r_η) (w.re + r_η), Gfun (x, y) =
          ∫ x in Set.Icc a b, (if f ((x : ℂ) + y * Complex.I) < 0 then Real.exp (2 * f ((x : ℂ) + y * Complex.I) / τ) else 0) := by
        have h1 : ∫ x in Set.Icc (w.re - r_η) (w.re + r_η), Gfun (x, y) = ∫ x in Set.Icc a b, Gfun (x, y) := by
          rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
          congr 1; ext x; by_cases hx : x ∈ Set.Icc a b
          · simp [hx, hsub_ab hx]
          · by_cases hx2 : x ∈ Set.Icc (w.re - r_η) (w.re + r_η)
            · simp [hx, hx2, hzero_out x hx2 hx]
            · simp [hx, hx2]
        rw [h1]
        refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
        dsimp [Gfun]; have hi := hiff _ (hsub_w (hcb x hx))
        by_cases hΩx : (x : ℂ) + y * Complex.I ∈ Ω
        · simp [hΩx, hcb x hx, hi.mp hΩx]
        · simp [hΩx, hcb x hx, not_lt.mpr (not_lt.mp fun hlt => hΩx (hi.mpr hlt))]
      rw [heq_ab]
      exact exp_upper_1d (g := fun x : ℝ => f ((x : ℂ) + y * Complex.I))
        (g' := fun x : ℝ => dx f ((x : ℂ) + y * Complex.I)) hab hσ_or hcf_pos hτ
        (fun x _ => ((hf.differentiable smTop_ne_zero _).hasFDerivAt.comp_hasDerivAt x
          ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)) :
            HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) 1 x)).congr_deriv
          (by rw [← dx_eq_fderiv (hf.differentiable smTop_ne_zero _)]))
        (hf.continuous.comp (Complex.continuous_ofReal.add continuous_const))
        ((contDiff_dx hf).continuous.comp (Complex.continuous_ofReal.add continuous_const))
        (fun x hx => by
          have : ((x : ℂ) + y * Complex.I) ∈ Metric.closedBall w r_η := hcb x hx
          exact (hcf_le ((x : ℂ) + y * Complex.I) this).trans_eq rfl)
    have hG_prod : Integrable Gfun ((volume.restrict (Set.Icc (w.re - r_η) (w.re + r_η))).prod (volume.restrict (Set.Icc (w.im - r_η) (w.im + r_η)))) := by
      rw [Measure.prod_restrict]; exact hG_int
    have hfub : ∫ z in Ω ∩ Metric.closedBall w r_η, Real.exp (2 * f z / τ) =
        ∫ y in Set.Icc (w.im - r_η) (w.im + r_η), ∫ x in Set.Icc (w.re - r_η) (w.re + r_η), Gfun (x, y) := by
      have hmB : MeasurableSet B_sq :=
        (Complex.continuous_re.measurable measurableSet_Icc).inter (Complex.continuous_im.measurable measurableSet_Icc)
      have h1 : ∫ z in Ω ∩ Metric.closedBall w r_η, Real.exp (2 * f z / τ) =
          ∫ z in B_sq, (if z ∈ Ω ∩ Metric.closedBall w r_η then Real.exp (2 * f z / τ) else 0) := by
        rw [← integral_indicator (hΩm.inter measurableSet_closedBall), ← integral_indicator hmB]
        congr 1; ext z
        by_cases hz : z ∈ Ω ∩ Metric.closedBall w r_η
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hsub_sq hz.2), ite_eq_left hz]
        · rw [Set.indicator_of_notMem hz]; by_cases hb : z ∈ B_sq
          · rw [Set.indicator_of_mem hb, ite_eq_right hz]
          · rw [Set.indicator_of_notMem hb]
      rw [h1]
      have hmp := (Complex.volume_preserving_equiv_real_prod.symm).setIntegral_preimage_emb
        (Complex.measurableEquivRealProd.symm.measurableEmbedding)
        (fun z : ℂ => if z ∈ Ω ∩ Metric.closedBall w r_η then Real.exp (2 * f z / τ) else 0) B_sq
      have hpre : Complex.measurableEquivRealProd.symm ⁻¹' B_sq = Set.Icc (w.re - r_η) (w.re + r_η) ×ˢ Set.Icc (w.im - r_η) (w.im + r_η) := by
        ext ⟨x, y⟩; simp only [B_sq, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, Complex.measurableEquivRealProd]; tauto
      rw [hpre] at hmp; rw [← hmp]
      have hswap := MeasureTheory.integral_prod_symm Gfun hG_prod
      rw [Measure.prod_restrict] at hswap
      have hG_eq : ∫ p : ℝ × ℝ in Set.Icc (w.re - r_η) (w.re + r_η) ×ˢ Set.Icc (w.im - r_η) (w.im + r_η),
          (if Complex.measurableEquivRealProd.symm p ∈ Ω ∩ Metric.closedBall w r_η
           then Real.exp (2 * f (Complex.measurableEquivRealProd.symm p) / τ) else 0) ∂(volume.prod volume) =
          ∫ p in Set.Icc (w.re - r_η) (w.re + r_η) ×ˢ Set.Icc (w.im - r_η) (w.im + r_η), Gfun p ∂(volume.prod volume) :=
        setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ => by
          have hp : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + p.2 * Complex.I := by
            apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
          rw [hp]
      change ∫ p in Set.Icc (w.re - r_η) (w.re + r_η) ×ˢ Set.Icc (w.im - r_η) (w.im + r_η), _ ∂(volume.prod volume) = _
      exact hG_eq.trans hswap
    rw [hfub]
    have hhi : ∫ _y in Set.Icc (w.im - r_η) (w.im + r_η), τ / (2 * c_f) = C_up * τ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          show w.im + r_η - (w.im - r_η) = 2 * r_η by ring, ENNReal.toReal_ofReal (by positivity)]
      dsimp [C_up]; field_simp [hcf_pos.ne']
    rw [← hhi]
    exact setIntegral_mono_on hG_prod.integral_prod_right
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc hslice

private lemma boundary_cs_r {Ω : Set ℂ} (hΩ : SmoothDom Ω) {p q : ℂ → ℝ}
    (hp : ContinuousOn p (closure Ω)) (hq : ContinuousOn q (closure Ω)) :
    |∫ z in Ω, p z * q z| ≤ Real.sqrt (∫ z in Ω, p z ^ 2) * Real.sqrt (∫ z in Ω, q z ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top⟩
  have hmem : ∀ {f : ℂ → ℝ}, ContinuousOn f (closure Ω) → MemLp f 2 (volume.restrict Ω) := fun hf => by
    obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hf
    exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hΩ.1.measurableSet) M
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => hM z (subset_closure hz))
  have hhold := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) (μ := volume.restrict Ω)
    (by constructor <;> norm_num) (hmem hp) (hmem hq)
  have hr1 : (∫ z in Ω, ‖p z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z in Ω, p z ^ 2) := by
    rw [show (fun z => ‖p z‖ ^ (2 : ℝ)) = fun z => p z ^ 2 from funext fun _ => by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs], Real.sqrt_eq_rpow]
  have hr2 : (∫ z in Ω, ‖q z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z in Ω, q z ^ 2) := by
    rw [show (fun z => ‖q z‖ ^ (2 : ℝ)) = fun z => q z ^ 2 from funext fun _ => by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs], Real.sqrt_eq_rpow]
  rw [hr1, hr2] at hhold
  exact (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => p z * q z) (μ := volume.restrict Ω) : |∫ z in Ω, p z * q z| ≤ ∫ z in Ω, |p z * q z|).trans
    ((by simp_rw [abs_mul, Real.norm_eq_abs] : ∫ z in Ω, |p z * q z| = ∫ z in Ω, ‖p z‖ * ‖q z‖).le.trans hhold)

private lemma boundary_cur_Y_bounds {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    {M_P E_max M_k M_a : ℝ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hMk_nn : 0 ≤ M_k) (hMa_nn : 0 ≤ M_a)
    (hk_le : ∀ z ∈ closure Ω, k z ≤ M_k) (ha_le : ∀ z ∈ closure Ω, a z ≤ M_a)
    (hP_bd : ∀ z ∈ Ω, ‖U.1 z‖ ≤ M_P) (hE_bd : energy Ω k a s q H U ≤ E_max) :
    (∫ z in Ω, (k z * (starRingEnd ℂ (U.1 z) * covY U z).im) ^ 2 ≤
      Real.sqrt (2 * M_k * max M_P 0 ^ 2 * max E_max 0) ^ 2) ∧
    (∫ z in Ω, Yfield a H U z ^ 2 ≤ Real.sqrt (2 * M_a * max E_max 0) ^ 2) := by
  have hi_d : IntegrableOn (dens k a s q H U) Ω := by
    have h1 : ContinuousOn (fun z => k z * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2)) (closure Ω) :=
      (hc.1.continuous.mul (((contDiff_covX hU).continuous.norm.pow 2).add
        ((contDiff_covY hU).continuous.norm.pow 2))).continuousOn
    have h2 : ContinuousOn (fun z => (a z * B U z - H z) ^ 2 / a z) (closure Ω) :=
      (((hc.2.1.continuous.mul (contDiff_B hU).continuous).sub hc.2.2.2.2.1.continuous).pow 2).continuousOn.div
        hc.2.1.continuous.continuousOn fun z hz => (hc.2.2.2.2.2 z hz).2.1.ne'
    have h3 : ContinuousOn (fun z => s z / 4 * (q z - ‖U.1 z‖ ^ 2) ^ 2) (closure Ω) :=
      ((hc.2.2.1.continuous.div_const 4).mul
        ((hc.2.2.2.1.continuous.sub (hU.1.continuous.norm.pow 2)).pow 2)).continuousOn
    have hc_d : ContinuousOn (fun z => (1 / 2 : ℝ) * (k z * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) +
        (a z * B U z - H z) ^ 2 / a z + s z / 4 * (q z - ‖U.1 z‖ ^ 2) ^ 2)) (closure Ω) :=
      continuousOn_const.mul ((h1.add h2).add h3)
    exact intOn_of_contOn_compact hΩ.2.2.1 (hc_d.congr fun z _ => by unfold dens; ring)
  constructor
  · rw [Real.sq_sqrt (by positivity)]
    have hpt : ∀ z ∈ Ω, (k z * (starRingEnd ℂ (U.1 z) * covY U z).im) ^ 2 ≤
        2 * M_k * max M_P 0 ^ 2 * dens k a s q H U z := fun z hz => by
      have hk_p := (hc.2.2.2.2.2 z (subset_closure hz)).1
      have ha_p := (hc.2.2.2.2.2 z (subset_closure hz)).2.1
      have hs_p := (hc.2.2.2.2.2 z (subset_closure hz)).2.2.1
      have him_sq : (starRingEnd ℂ (U.1 z) * covY U z).im ^ 2 ≤ ‖U.1 z‖ ^ 2 * ‖covY U z‖ ^ 2 := by
        have h1 := Complex.abs_im_le_norm (starRingEnd ℂ (U.1 z) * covY U z)
        rw [norm_mul, Complex.norm_conj] at h1
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs, mul_pow] at this
      have hP2 : ‖U.1 z‖ ^ 2 ≤ max M_P 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((hP_bd z hz).trans (le_max_left _ _)) 2
      have hdens_ge : k z * ‖covY U z‖ ^ 2 ≤ 2 * dens k a s q H U z := by
        dsimp [dens]; have : 0 ≤ (a z * B U z - H z) ^ 2 / a z := by positivity
        have : 0 ≤ s z / 4 * (q z - ‖U.1 z‖ ^ 2) ^ 2 := by positivity
        nlinarith [sq_nonneg ‖covX U z‖, hk_p]
      calc (k z * (starRingEnd ℂ (U.1 z) * covY U z).im) ^ 2
          = k z ^ 2 * (starRingEnd ℂ (U.1 z) * covY U z).im ^ 2 := mul_pow _ _ 2
        _ ≤ k z * (M_k * (max M_P 0 ^ 2 * ‖covY U z‖ ^ 2)) := by
            rw [sq, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hk_p.le
            exact mul_le_mul (hk_le z (subset_closure hz)) (him_sq.trans (mul_le_mul_of_nonneg_right hP2 (sq_nonneg _))) (sq_nonneg _) hMk_nn
        _ = M_k * max M_P 0 ^ 2 * (k z * ‖covY U z‖ ^ 2) := by ring
        _ ≤ M_k * max M_P 0 ^ 2 * (2 * dens k a s q H U z) := mul_le_mul_of_nonneg_left hdens_ge (by positivity)
        _ = 2 * M_k * max M_P 0 ^ 2 * dens k a s q H U z := by ring
    have hi1 : IntegrableOn (fun z => (k z * (starRingEnd ℂ (U.1 z) * covY U z).im) ^ 2) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 ((hc.1.continuous.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp hU.1.continuous).mul (contDiff_covY hU).continuous))).pow 2).continuousOn
    exact (setIntegral_mono_on hi1 (hi_d.const_mul _) hΩ.1.measurableSet hpt).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hE_bd.trans (le_max_left _ _)) (by positivity))
  · rw [Real.sq_sqrt (by positivity)]
    have hpt : ∀ z ∈ Ω, Yfield a H U z ^ 2 ≤ 2 * M_a * dens k a s q H U z := fun z hz => by
      have ha_p := (hc.2.2.2.2.2 z (subset_closure hz)).2.1
      have hk_p := (hc.2.2.2.2.2 z (subset_closure hz)).1
      have hs_p := (hc.2.2.2.2.2 z (subset_closure hz)).2.2.1
      have hd : Yfield a H U z ^ 2 / a z ≤ 2 * dens k a s q H U z := by
        dsimp [dens, Yfield]
        have : 0 ≤ k z * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) := by positivity
        have : 0 ≤ s z / 4 * (q z - ‖U.1 z‖ ^ 2) ^ 2 := by positivity
        linarith
      calc Yfield a H U z ^ 2 = a z * (Yfield a H U z ^ 2 / a z) := (mul_div_cancel₀ _ ha_p.ne').symm
        _ ≤ M_a * (2 * dens k a s q H U z) := mul_le_mul (ha_le z (subset_closure hz)) hd (by positivity) hMa_nn
        _ = 2 * M_a * dens k a s q H U z := by ring
    have hi1 : IntegrableOn (fun z => Yfield a H U z ^ 2) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_Yfield hc hU).continuous.pow 2).continuousOn
    exact (setIntegral_mono_on hi1 (hi_d.const_mul _) hΩ.1.measurableSet hpt).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hE_bd.trans (le_max_left _ _)) (by positivity))

private lemma boundary_exp_test_x {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h_val : ℝ} {U_star : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h_val)
    (hh_pos : 0 < h_val)
    (hmin : ∀ W, okS W → energy Ω k a s q H U_star ≤ energy Ω k a s q H W)
    {U : ℕ → Field} {η : ℕ → ℝ} {M_P E_max : ℝ} {B_lim : ℂ → ℝ}
    (hU_ok : ∀ n, okS (U n)) (hP_bd : ∀ n, ∀ z ∈ Ω, ‖(U n).1 z‖ ≤ M_P)
    (hE_bd : ∀ n, energy Ω k a s q H (U n) ≤ E_max)
    (hη_nn : ∀ n, 0 ≤ η n) (hη_t : Tendsto η atTop (𝓝 0))
    (hE_min : ∀ n, energy Ω k a s q H (U n) ≤ energy Ω k a s q H U_star + η n)
    (hB_l2 : MemLp B_lim 2 (volume.restrict Ω))
    (hB_weak : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
      Tendsto (fun n => ∫ z in Ω, B (U n) z * g z) atTop (𝓝 (∫ z in Ω, B_lim z * g z)))
    {w : ℂ} {f : ℂ → ℝ} {r_w ρ : ℝ}
    (hr_w : 0 < r_w) (hρ : 0 < ρ) (hf : ContDiff ℝ smTop f) (hfw : f w = 0)
    (hiff : ∀ z ∈ Metric.ball w r_w, z ∈ Ω ↔ f z < 0)
    (hdx_ne : dx f w ≠ 0) :
    ¬ (∀ᵐ z ∂(volume.restrict (Ω ∩ Metric.ball w ρ)), a z * B_lim z ≤ h_val / 2) := by
  intro hle_ae
  obtain ⟨r_η, c_f, c_low, C_up, τ₀, hr_η, hr_le, hcf_pos, hclow_pos, hCup_pos, hτ₀_pos, hcf_ge, hlow_bd, hup_bd⟩ :=
    exp_boundary_integral_bounds hΩ.1.measurableSet hr_w hρ hf hfw hiff hdx_ne
  let σ : ℝ := if 0 < dx f w then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_sq : σ ^ 2 = 1 := by rw [← sq_abs, hσ_abs, one_pow]
  let b : ContDiffBump w := ⟨r_η / 2, r_η, half_pos hr_η, half_lt_self hr_η⟩
  have hb_cd : ContDiff ℝ smTop (b : ℂ → ℝ) := b.contDiff
  have hvol_lt : volume Ω < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  -- Uniform bounds on `k, a, dx b` on `closure Ω`
  obtain ⟨Mk0, hMk0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.1.continuous.continuousOn
  obtain ⟨Ma0, hMa0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.2.1.continuous.continuousOn
  obtain ⟨Mdb0, hMdb0⟩ := (isCompact_closedBall w r_η).exists_bound_of_continuousOn (contDiff_dx hb_cd).continuous.continuousOn
  let M_k := max Mk0 0; let M_a := max Ma0 0; let M_db := max Mdb0 0
  have hMk_nn : 0 ≤ M_k := le_max_right _ _
  have hMa_nn : 0 ≤ M_a := le_max_right _ _
  have hMdb_nn : 0 ≤ M_db := le_max_right _ _
  -- Uniform `L²(Ω)` bounds on `k * (conj P_n covY_n).im` and `Y_n = a B_n - h_val` from `energy (U n) ≤ E_max`
  have hEmax_nn : 0 ≤ max E_max 0 := le_max_right _ _
  let C_cur : ℝ := Real.sqrt (2 * M_k * max M_P 0 ^ 2 * max E_max 0)
  let C_Y : ℝ := Real.sqrt (2 * M_a * max E_max 0)
  have hcurY : ∀ n, (∫ z in Ω, (k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im) ^ 2 ≤ C_cur ^ 2) ∧
      (∫ z in Ω, Yfield a H (U n) z ^ 2 ≤ C_Y ^ 2) := fun n =>
    boundary_cur_Y_bounds hΩ hc (hU_ok n) hMk_nn hMa_nn
      (fun z hz => (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMk0 z hz : |k z| ≤ Mk0).trans (le_max_left _ _)))
      (fun z hz => (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMa0 z hz : |a z| ≤ Ma0).trans (le_max_left _ _)))
      (hP_bd n) (hE_bd n)
  -- For every `τ ∈ (0, τ₀]`, prove `h_val / 2 * c_f * c_low ≤ (C_cur + C_Y * M_db) * √(C_up * τ)`
  let C_tot : ℝ := C_cur + C_Y * M_db
  have hCtot_nn : 0 ≤ C_tot := by positivity
  have hτ_ineq : ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → h_val / 2 * c_f * c_low ≤ C_tot * Real.sqrt (C_up * τ) := fun τ hτ hτ_le => by
    let α₂ : ℂ → ℝ := fun z => σ * b z * Real.exp (f z / τ)
    have hα2_cd : ContDiff ℝ smTop α₂ :=
      (contDiff_const.mul hb_cd).mul (Real.contDiff_exp.comp (hf.div_const τ))
    let w_fun : ℂ → ℝ := fun z => b z * (σ * dx f z / τ) * Real.exp (f z / τ)
    have hw_cd : ContDiff ℝ smTop w_fun :=
      (hb_cd.mul ((contDiff_const.mul (contDiff_dx hf)).div_const τ)).mul (Real.contDiff_exp.comp (hf.div_const τ))
    have hα2_l2 : ∫ z in Ω, α₂ z ^ 2 ≤ C_up * τ := by
      have hi1 : IntegrableOn (fun z => α₂ z ^ 2) Ω := intOn_of_contOn_compact hΩ.2.2.1 (hα2_cd.continuous.pow 2).continuousOn
      have hi2 : IntegrableOn (fun z => Real.exp (2 * f z / τ)) (Ω ∩ Metric.closedBall w r_η) :=
        ((Real.continuous_exp.comp ((continuous_const.mul hf.continuous).div_const τ)).continuousOn.integrableOn_compact
          (isCompact_closedBall w r_η)).mono_set Set.inter_subset_right
      have h1 : ∫ z in Ω, α₂ z ^ 2 = ∫ z in Ω ∩ Metric.closedBall w r_η, α₂ z ^ 2 := by
        rw [setIntegral_subset_of_zero hΩ.1.measurableSet (hΩ.1.measurableSet.inter measurableSet_closedBall) Set.inter_subset_left]
        intro z hzΩ hn
        have hnb : z ∉ Metric.closedBall w r_η := fun hm => hn ⟨hzΩ, hm⟩
        have : b z = 0 := b.zero_of_le_dist (le_of_not_ge (by rwa [Metric.mem_closedBall] at hnb))
        dsimp [α₂]; rw [this]; ring
      rw [h1]
      refine (setIntegral_mono_on (hi1.mono_set Set.inter_subset_left) hi2 (hΩ.1.measurableSet.inter measurableSet_closedBall) fun z _ => ?_).trans (hup_bd τ hτ hτ_le)
      dsimp [α₂]
      have hb1 : b z ^ 2 ≤ 1 := by nlinarith [b.nonneg (x := z), b.le_one (x := z)]
      have he2 : Real.exp (f z / τ) ^ 2 = Real.exp (2 * f z / τ) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      calc (σ * b z * Real.exp (f z / τ)) ^ 2 = σ ^ 2 * b z ^ 2 * Real.exp (f z / τ) ^ 2 := by ring
        _ = b z ^ 2 * Real.exp (2 * f z / τ) := by rw [hσ_sq, one_mul, he2]
        _ ≤ 1 * Real.exp (2 * f z / τ) := mul_le_mul_of_nonneg_right hb1 (Real.exp_nonneg _)
        _ = Real.exp (2 * f z / τ) := one_mul _
    have hdb_l2 : ∫ z in Ω, (σ * dx b z * Real.exp (f z / τ)) ^ 2 ≤ M_db ^ 2 * (C_up * τ) := by
      have hi1 : IntegrableOn (fun z => (σ * dx b z * Real.exp (f z / τ)) ^ 2) Ω :=
        intOn_of_contOn_compact hΩ.2.2.1 (((continuous_const.mul (contDiff_dx hb_cd).continuous).mul (Real.continuous_exp.comp (hf.continuous.div_const τ))).pow 2).continuousOn
      have h1 : ∫ z in Ω, (σ * dx b z * Real.exp (f z / τ)) ^ 2 = ∫ z in Ω ∩ Metric.closedBall w r_η, (σ * dx b z * Real.exp (f z / τ)) ^ 2 := by
        rw [setIntegral_subset_of_zero hΩ.1.measurableSet (hΩ.1.measurableSet.inter measurableSet_closedBall) Set.inter_subset_left]
        intro z hzΩ hn
        have hnb : z ∉ Metric.closedBall w r_η := fun hm => hn ⟨hzΩ, hm⟩
        have h0 : dx b z = 0 := dx_zero_of_ev_zero (Filter.eventually_of_mem
          (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnb) fun u (hu : u ∈ (Metric.closedBall w r_η)ᶜ) =>
            b.zero_of_le_dist (le_of_not_ge fun hd => hu (Metric.mem_closedBall.mpr hd)))
        rw [h0]; ring
      rw [h1]
      have hi2 : IntegrableOn (fun z => M_db ^ 2 * Real.exp (2 * f z / τ)) (Ω ∩ Metric.closedBall w r_η) :=
        ((continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul hf.continuous).div_const τ))).continuousOn.integrableOn_compact
          (isCompact_closedBall w r_η)).mono_set Set.inter_subset_right
      refine (setIntegral_mono_on (hi1.mono_set Set.inter_subset_left) hi2 (hΩ.1.measurableSet.inter measurableSet_closedBall) fun z hz => ?_).trans
        (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hup_bd τ hτ hτ_le) (sq_nonneg M_db))
      have hd_bd : dx b z ^ 2 ≤ M_db ^ 2 := by
        have h1 : |dx b z| ≤ M_db := (show |dx b z| ≤ Mdb0 by simpa [Real.norm_eq_abs] using hMdb0 z hz.2).trans (le_max_left Mdb0 0)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs] at h2
      have he2 : Real.exp (f z / τ) ^ 2 = Real.exp (2 * f z / τ) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [show (σ * dx b z * Real.exp (f z / τ)) ^ 2 = σ ^ 2 * dx b z ^ 2 * Real.exp (f z / τ) ^ 2 by ring, hσ_sq, one_mul, he2]
      exact mul_le_mul_of_nonneg_right hd_bd (Real.exp_nonneg _)
    let QA : ℝ := ∫ z in Ω, (k z * M_P ^ 2 * ((0 : ℝ) ^ 2 + α₂ z ^ 2) + a z * (dx α₂ z - dy (fun _ => (0 : ℝ)) z) ^ 2)
    have hlim_bd : |∫ z in Ω, (a z * B_lim z - h_val) * w_fun z| ≤ C_tot * Real.sqrt (C_up * τ) := by
      have ha_w_l2 : MemLp (fun z => a z * w_fun z) 2 (volume.restrict Ω) := by
        obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (hc.2.1.continuous.mul hw_cd.continuous).continuousOn
        exact MemLp.of_bound ((hc.2.1.continuous.mul hw_cd.continuous).aestronglyMeasurable) M
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => hM z (subset_closure hz))
      have ht_Y : Tendsto (fun n => ∫ z in Ω, Yfield a H (U n) z * w_fun z) atTop (𝓝 (∫ z in Ω, (a z * B_lim z - h_val) * w_fun z)) := by
        have h1 := (hB_weak (fun z => a z * w_fun z) ha_w_l2).sub_const (∫ z in Ω, h_val * w_fun z)
        have hlim_eq : (∫ z in Ω, B_lim z * (a z * w_fun z)) - ∫ z in Ω, h_val * w_fun z =
            ∫ z in Ω, (a z * B_lim z - h_val) * w_fun z := by
          have hi1 : IntegrableOn (fun z => B_lim z * (a z * w_fun z)) Ω := hB_l2.integrable_mul ha_w_l2
          have hi2 : IntegrableOn (fun z => h_val * w_fun z) Ω :=
            intOn_of_contOn_compact hΩ.2.2.1 ((continuous_const (y := h_val)).mul hw_cd.continuous).continuousOn
          rw [← integral_sub hi1 hi2]
          exact setIntegral_congr_fun hΩ.1.measurableSet fun _ _ => by ring
        rw [hlim_eq] at h1
        refine h1.congr fun n => ?_
        have hiB : IntegrableOn (fun z => B (U n) z * (a z * w_fun z)) Ω :=
          intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_B (hU_ok n)).continuous.mul (hc.2.1.continuous.mul hw_cd.continuous)).continuousOn
        have hiH : IntegrableOn (fun z => h_val * w_fun z) Ω :=
          intOn_of_contOn_compact hΩ.2.2.1 ((continuous_const (y := h_val)).mul hw_cd.continuous).continuousOn
        rw [← integral_sub hiB hiH]
        exact setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by dsimp [Yfield]; rw [hH z (subset_closure hz)]; ring
      have hEA_t : Tendsto (fun n => Real.sqrt (2 * η n * QA)) atTop (𝓝 0) := by
        have ht0 : Tendsto (fun n => 2 * η n * QA) atTop (𝓝 0) := by
          simpa using (hη_t.const_mul 2).mul_const QA
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht0
      refine le_of_tendsto_of_tendsto ht_Y.abs (by simpa using hEA_t.add tendsto_const_nhds) (Filter.Eventually.of_forall fun n => ?_)
      have hA := approx_el_A_bound hΩ hc (hU_ok n) hmin (hη_nn n) (hE_min n) (hP_bd n) (α₁ := fun _ => (0 : ℝ)) (α₂ := α₂) contDiff_const hα2_cd
      have hdx_α2 : ∀ z, dx α₂ z = σ * dx b z * Real.exp (f z / τ) + w_fun z := fun z => by
        have hf_div : HasFDerivAt (fun u => f u / τ) (τ⁻¹ • fderiv ℝ f z) z := by
          rw [show (fun u => f u / τ) = fun u => τ⁻¹ * f u from funext fun _ => by ring]
          exact (hf.differentiable smTop_ne_zero z).hasFDerivAt.const_mul τ⁻¹
        have h1 := ((hb_cd.differentiable smTop_ne_zero z).hasFDerivAt.const_mul σ).mul hf_div.exp
        change dx ((fun u => σ * b u) * (fun u => Real.exp (f u / τ))) z = _
        rw [dx_eq_fderiv h1.differentiableAt, h1.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul,
          ← dx_eq_fderiv (hb_cd.differentiable smTop_ne_zero z), ← dx_eq_fderiv (hf.differentiable smTop_ne_zero z)]
        dsimp [w_fun]; ring
      have hsplit : ∫ z in Ω, Yfield a H (U n) z * w_fun z =
          (∫ z in Ω, (-k z * (starRingEnd ℂ ((U n).1 z) * covX (U n) z).im * 0 -
              k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im * α₂ z -
              Yfield a H (U n) z * (dy (fun _ => (0 : ℝ)) z - dx α₂ z))) +
          (∫ z in Ω, (k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im) * α₂ z) -
          (∫ z in Ω, Yfield a H (U n) z * (σ * dx b z * Real.exp (f z / τ))) := by
        have hi1 : IntegrableOn (fun z => -k z * (starRingEnd ℂ ((U n).1 z) * covX (U n) z).im * 0 -
            k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im * α₂ z -
            Yfield a H (U n) z * (dy (fun _ => (0 : ℝ)) z - dx α₂ z)) Ω :=
          intOn_of_contOn_compact hΩ.2.2.1 ((((hc.1.continuous.neg.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp (hU_ok n).1.continuous).mul (contDiff_covX (hU_ok n)).continuous))).mul (continuous_const (y := (0 : ℝ)))).sub
            ((hc.1.continuous.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp (hU_ok n).1.continuous).mul (contDiff_covY (hU_ok n)).continuous))).mul hα2_cd.continuous)).sub
            ((contDiff_Yfield hc (hU_ok n)).continuous.mul ((contDiff_dy (contDiff_const (c := (0 : ℝ)))).continuous.sub (contDiff_dx hα2_cd).continuous))).continuousOn
        have hi2 : IntegrableOn (fun z => (k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im) * α₂ z) Ω :=
          intOn_of_contOn_compact hΩ.2.2.1 ((hc.1.continuous.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp (hU_ok n).1.continuous).mul (contDiff_covY (hU_ok n)).continuous))).mul hα2_cd.continuous).continuousOn
        have hi3 : IntegrableOn (fun z => Yfield a H (U n) z * (σ * dx b z * Real.exp (f z / τ))) Ω :=
          intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_Yfield hc (hU_ok n)).continuous.mul (((continuous_const (y := σ)).mul (contDiff_dx hb_cd).continuous).mul (Real.continuous_exp.comp (hf.continuous.div_const τ)))).continuousOn
        have hi12 : IntegrableOn (fun z => (-k z * (starRingEnd ℂ ((U n).1 z) * covX (U n) z).im * 0 -
            k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im * α₂ z -
            Yfield a H (U n) z * (dy (fun _ => (0 : ℝ)) z - dx α₂ z)) +
            k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im * α₂ z) Ω := hi1.add hi2
        rw [← integral_add hi1 hi2, ← integral_sub hi12 hi3]
        refine setIntegral_congr_fun hΩ.1.measurableSet fun z _ => ?_
        have hdy0 : dy (fun _ : ℂ => (0 : ℝ)) z = 0 := by simp [dy]
        rw [hdx_α2 z, hdy0]; ring
      dsimp only; rw [hsplit]
      have hterm2 : |∫ z in Ω, (k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im) * α₂ z| ≤ C_cur * Real.sqrt (C_up * τ) := by
        have h1 := boundary_cs_r hΩ (hc.1.continuous.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp (hU_ok n).1.continuous).mul (contDiff_covY (hU_ok n)).continuous))).continuousOn hα2_cd.continuous.continuousOn
        exact h1.trans (mul_le_mul ((Real.sqrt_le_sqrt (hcurY n).1).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))
          (Real.sqrt_le_sqrt hα2_l2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hterm3 : |∫ z in Ω, Yfield a H (U n) z * (σ * dx b z * Real.exp (f z / τ))| ≤ C_Y * M_db * Real.sqrt (C_up * τ) := by
        have h1 := boundary_cs_r hΩ (q := fun z => σ * dx b z * Real.exp (f z / τ)) (contDiff_Yfield hc (hU_ok n)).continuous.continuousOn (((continuous_const (y := σ)).mul (contDiff_dx hb_cd).continuous).mul (Real.continuous_exp.comp (hf.continuous.div_const τ))).continuousOn
        have hs2 : Real.sqrt (M_db ^ 2 * (C_up * τ)) = M_db * Real.sqrt (C_up * τ) := by
          rw [Real.sqrt_mul (sq_nonneg M_db), Real.sqrt_sq hMdb_nn]
        exact h1.trans ((mul_le_mul ((Real.sqrt_le_sqrt (hcurY n).2).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))
          (Real.sqrt_le_sqrt hdb_l2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by rw [hs2]; ring))
      have htri : |((∫ z in Ω, (-k z * (starRingEnd ℂ ((U n).1 z) * covX (U n) z).im * 0 -
            k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im * α₂ z -
            Yfield a H (U n) z * (dy (fun _ => (0 : ℝ)) z - dx α₂ z))) +
          (∫ z in Ω, (k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im) * α₂ z)) -
          (∫ z in Ω, Yfield a H (U n) z * (σ * dx b z * Real.exp (f z / τ)))| ≤
          |∫ z in Ω, (-k z * (starRingEnd ℂ ((U n).1 z) * covX (U n) z).im * 0 -
            k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im * α₂ z -
            Yfield a H (U n) z * (dy (fun _ => (0 : ℝ)) z - dx α₂ z))| +
          |∫ z in Ω, (k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im) * α₂ z| +
          |∫ z in Ω, Yfield a H (U n) z * (σ * dx b z * Real.exp (f z / τ))| := by
        linarith only [abs_sub ((∫ z in Ω, (-k z * (starRingEnd ℂ ((U n).1 z) * covX (U n) z).im * 0 -
            k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im * α₂ z -
            Yfield a H (U n) z * (dy (fun _ => (0 : ℝ)) z - dx α₂ z))) +
          (∫ z in Ω, (k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im) * α₂ z))
          (∫ z in Ω, Yfield a H (U n) z * (σ * dx b z * Real.exp (f z / τ))),
          abs_add_le (∫ z in Ω, (-k z * (starRingEnd ℂ ((U n).1 z) * covX (U n) z).im * 0 -
            k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im * α₂ z -
            Yfield a H (U n) z * (dy (fun _ => (0 : ℝ)) z - dx α₂ z)))
          (∫ z in Ω, (k z * (starRingEnd ℂ ((U n).1 z) * covY (U n) z).im) * α₂ z)]
      dsimp only [C_tot]; linarith only [htri, hA, hterm2, hterm3]
    -- Lower bound on `-(∫ (a B_lim - h_val) * w_fun)` from `a B_lim ≤ h_val / 2` a.e.
    have hlo_w : h_val / 2 * c_f * c_low ≤ -(∫ z in Ω, (a z * B_lim z - h_val) * w_fun z) := by
      rw [← integral_neg]
      have hsub_b : Ω ∩ Metric.closedBall w r_η ⊆ Ω ∩ Metric.ball w ρ := fun z ⟨hzΩ, hzb⟩ =>
        ⟨hzΩ, Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hzb) (lt_of_le_of_lt (hr_le.trans (min_le_right _ _)) (half_lt_self hρ)))⟩
      have hae_sub : ∀ᵐ z ∂(volume.restrict (Ω ∩ Metric.closedBall w r_η)), a z * B_lim z ≤ h_val / 2 :=
        ae_mono (Measure.restrict_mono hsub_b le_rfl) hle_ae
      have hi_neg : IntegrableOn (fun z => -((a z * B_lim z - h_val) * w_fun z)) (Ω ∩ Metric.closedBall w r_η) := by
        obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (hc.2.1.continuous.mul hw_cd.continuous).continuousOn
        have h1 : IntegrableOn (fun z => B_lim z * (a z * w_fun z)) Ω :=
          hB_l2.integrable_mul (MemLp.of_bound (p := 2) (hc.2.1.continuous.mul hw_cd.continuous).aestronglyMeasurable M
            ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => hM z (subset_closure hz)))
        have h2 : IntegrableOn (fun z => h_val * w_fun z) Ω := intOn_of_contOn_compact hΩ.2.2.1 ((continuous_const (y := h_val)).mul hw_cd.continuous).continuousOn
        have h12 : IntegrableOn (fun z => -((a z * B_lim z - h_val) * w_fun z)) Ω :=
          ((h1.sub h2).neg).congr (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.neg_apply, Pi.sub_apply]; ring)
        exact h12.mono_set Set.inter_subset_left
      have heq_s : ∫ z in Ω, -((a z * B_lim z - h_val) * w_fun z) =
          ∫ z in Ω ∩ Metric.closedBall w r_η, -((a z * B_lim z - h_val) * w_fun z) := by
        rw [setIntegral_subset_of_zero hΩ.1.measurableSet (hΩ.1.measurableSet.inter measurableSet_closedBall) Set.inter_subset_left]
        intro z hzΩ hn
        have hnb : z ∉ Metric.closedBall w r_η := fun hm => hn ⟨hzΩ, hm⟩
        have : b z = 0 := b.zero_of_le_dist (le_of_not_ge fun hd => hnb (Metric.mem_closedBall.mpr hd))
        dsimp [w_fun]; rw [this]; ring
      rw [heq_s]
      have h1 : ∫ z in Ω ∩ Metric.closedBall w (r_η / 2), (h_val / 2 * c_f / τ) * Real.exp (f z / τ) ≤
          ∫ z in Ω ∩ Metric.closedBall w r_η, -((a z * B_lim z - h_val) * w_fun z) := by
        have hi_half : IntegrableOn (fun z => (h_val / 2 * c_f / τ) * Real.exp (f z / τ)) (Ω ∩ Metric.closedBall w (r_η / 2)) :=
          ((continuous_const.mul (Real.continuous_exp.comp (hf.continuous.div_const τ))).continuousOn.integrableOn_compact
            (isCompact_closedBall w (r_η / 2))).mono_set Set.inter_subset_right
        have hsub2 : Ω ∩ Metric.closedBall w (r_η / 2) ⊆ Ω ∩ Metric.closedBall w r_η :=
          fun z hz => ⟨hz.1, Metric.closedBall_subset_closedBall (by linarith) hz.2⟩
        have hle_half : ∫ z in Ω ∩ Metric.closedBall w (r_η / 2), -((a z * B_lim z - h_val) * w_fun z) ≤
            ∫ z in Ω ∩ Metric.closedBall w r_η, -((a z * B_lim z - h_val) * w_fun z) :=
          setIntegral_mono_set hi_neg
            (by filter_upwards [ae_restrict_mem (hΩ.1.measurableSet.inter measurableSet_closedBall), hae_sub] with z hz hle
                have hw_nn : 0 ≤ w_fun z := by
                  dsimp [w_fun]; exact mul_nonneg (mul_nonneg b.nonneg (div_nonneg (hcf_pos.le.trans (hcf_ge z hz.2)) hτ.le)) (Real.exp_nonneg _)
                change 0 ≤ -((a z * B_lim z - h_val) * w_fun z)
                nlinarith [hw_nn, hle, hh_pos])
            (Filter.Eventually.of_forall hsub2)
        refine le_trans ?_ hle_half
        refine integral_mono_ae hi_half (hi_neg.mono_set hsub2) ?_
        filter_upwards [ae_restrict_mem (hΩ.1.measurableSet.inter measurableSet_closedBall),
          ae_mono (Measure.restrict_mono hsub2 le_rfl) hae_sub] with z hz hle
        have hb1 : b z = 1 := b.one_of_mem_closedBall hz.2
        have hdx_ge : c_f ≤ σ * dx f z := hcf_ge z (Metric.closedBall_subset_closedBall (by linarith) hz.2)
        have h_ge : h_val / 2 ≤ -(a z * B_lim z - h_val) := by linarith
        dsimp [w_fun]; rw [hb1, one_mul]
        calc (h_val / 2 * c_f / τ) * Real.exp (f z / τ)
            = (h_val / 2) * (c_f / τ) * Real.exp (f z / τ) := by ring
          _ ≤ -(a z * B_lim z - h_val) * (σ * dx f z / τ) * Real.exp (f z / τ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h_ge (div_le_div_of_nonneg_right hdx_ge hτ.le) (by positivity) (by linarith)) (Real.exp_nonneg _)
          _ = -((a z * B_lim z - h_val) * (σ * dx f z / τ * Real.exp (f z / τ))) := by ring
      rw [integral_const_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hlow_bd τ hτ hτ_le) (by positivity : 0 ≤ h_val / 2 * c_f)
      exact h2.trans (by simpa [div_eq_mul_inv, mul_assoc] using h1)
    linarith [hlo_w, neg_le_abs (∫ z in Ω, (a z * B_lim z - h_val) * w_fun z), hlim_bd]
  let lhs : ℝ := h_val / 2 * c_f * c_low
  have hlhs_pos : 0 < lhs := by positivity
  let τ : ℝ := min τ₀ ((lhs / (2 * (C_tot + 1))) ^ 2 / C_up)
  have hτ_pos : 0 < τ := lt_min hτ₀_pos (by positivity)
  have hbad := hτ_ineq τ hτ_pos (min_le_left _ _)
  have hsq_le : C_up * τ ≤ (lhs / (2 * (C_tot + 1))) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right τ₀ ((lhs / (2 * (C_tot + 1))) ^ 2 / C_up)) hCup_pos.le
    rwa [mul_div_cancel₀ _ hCup_pos.ne'] at this
  have hrt_le : Real.sqrt (C_up * τ) ≤ lhs / (2 * (C_tot + 1)) :=
    (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  have hrhs_lt : C_tot * Real.sqrt (C_up * τ) < lhs := calc
    C_tot * Real.sqrt (C_up * τ) ≤ C_tot * (lhs / (2 * (C_tot + 1))) := mul_le_mul_of_nonneg_left hrt_le hCtot_nn
    _ < (C_tot + 1) * (lhs / (2 * (C_tot + 1))) := mul_lt_mul_of_pos_right (lt_add_one C_tot) (by positivity)
    _ = lhs / 2 := by field_simp [(by positivity : C_tot + 1 ≠ 0)]
    _ < lhs := half_lt_self hlhs_pos
  dsimp only [lhs] at hrhs_lt; linarith

/-- Exponential boundary test (handles both `dx f w ≠ 0` and `dy f w ≠ 0` by 90° rotation). -/
lemma boundary_exp_test {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h_val : ℝ} {U_star : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h_val)
    (hh_pos : 0 < h_val) (hU_star : okS U_star)
    (hmin : ∀ W, okS W → energy Ω k a s q H U_star ≤ energy Ω k a s q H W)
    {U : ℕ → Field} {η : ℕ → ℝ} {M_P E_max : ℝ} {B_lim : ℂ → ℝ}
    (hU_ok : ∀ n, okS (U n)) (hP_bd : ∀ n, ∀ z ∈ Ω, ‖(U n).1 z‖ ≤ M_P)
    (hE_bd : ∀ n, energy Ω k a s q H (U n) ≤ E_max)
    (hη_nn : ∀ n, 0 ≤ η n) (hη_t : Tendsto η atTop (𝓝 0))
    (hE_min : ∀ n, energy Ω k a s q H (U n) ≤ energy Ω k a s q H U_star + η n)
    (hB_l2 : MemLp B_lim 2 (volume.restrict Ω))
    (hB_weak : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
      Tendsto (fun n => ∫ z in Ω, B (U n) z * g z) atTop (𝓝 (∫ z in Ω, B_lim z * g z)))
    {w : ℂ} (hw : w ∈ frontier Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ (∀ᵐ z ∂(volume.restrict (Ω ∩ Metric.ball w ρ)), a z * B_lim z ≤ h_val / 2) := by
  obtain ⟨f, r_w, hr_w, hf, hfw, hgrad_ne, hiff⟩ := hΩ.2.2.2 w hw
  by_cases hdx_ne : dx f w ≠ 0
  · exact boundary_exp_test_x hΩ hc hH hh_pos hmin hU_ok hP_bd hE_bd hη_nn hη_t hE_min hB_l2 hB_weak hr_w hρ hf hfw hiff hdx_ne
  · push Not at hdx_ne
    have hdy_ne : dy f w ≠ 0 := hgrad_ne.resolve_left (not_not.mpr hdx_ne)
    -- 90° rotation `R z := Complex.I * z` maps `dx (f ∘ R) (-I * w) = dy f w ≠ 0` and preserves `energy`, `B`, `volume`!
    let R : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.mk (LinearEquiv.ofLinearMap
      { toFun := fun z => Complex.I * z, map_add' := fun _ _ => mul_add _ _ _, map_smul' := fun r z => by simp [mul_left_comm] }
      { toFun := fun z => -Complex.I * z, map_add' := fun _ _ => mul_add _ _ _, map_smul' := fun r z => by simp [mul_left_comm] }
      (by ext z; simp [← mul_assoc]) (by ext z; simp [← mul_assoc])) (fun z => by simp)
    have hmp : MeasurePreserving R volume volume := R.measurePreserving
    let Ω' : Set ℂ := R ⁻¹' Ω
    have hΩ'_dom : SmoothDom Ω' := by
      refine ⟨hΩ.1.preimage R.continuous, by
        have hconn := hΩ.2.1.image R.symm R.symm.continuous.continuousOn
        have heq : R.symm '' Ω = Ω' := by
          ext z; exact ⟨fun ⟨x, hx, he⟩ => by change R z ∈ Ω; rw [← he, R.apply_symm_apply]; exact hx,
            fun hz => ⟨R z, hz, R.symm_apply_apply z⟩⟩
        rwa [heq] at hconn, ?_, ?_⟩
      · have heq : closure Ω' = R ⁻¹' closure Ω := R.toHomeomorph.preimage_closure Ω |>.symm
        rw [heq]; exact R.toHomeomorph.isCompact_preimage.mpr hΩ.2.2.1
      · intro w' hw'
        have hfr : R w' ∈ frontier Ω := by
          have : frontier Ω' = R ⁻¹' frontier Ω := R.toHomeomorph.preimage_frontier Ω |>.symm
          rwa [this] at hw'
        obtain ⟨fw', rw', hrw', hfw'_cd, hfw'_0, hgw'_ne, hiff'⟩ := hΩ.2.2.2 (R w') hfr
        have hdx_r : dx (fw' ∘ R) w' = dy fw' (R w') := by
          have h := (hfw'_cd.differentiable smTop_ne_zero (R w')).hasFDerivAt.comp w' R.toContinuousLinearEquiv.hasFDerivAt
          rw [dx_eq_fderiv h.differentiableAt, h.fderiv]
          have hR1 : R 1 = Complex.I := by change Complex.I * 1 = Complex.I; simp
          simp [ContinuousLinearMap.comp_apply, hR1, ← dy_eq_fderiv (hfw'_cd.differentiable smTop_ne_zero (R w'))]
        have hdy_r : dy (fw' ∘ R) w' = -dx fw' (R w') := by
          have h := (hfw'_cd.differentiable smTop_ne_zero (R w')).hasFDerivAt.comp w' R.toContinuousLinearEquiv.hasFDerivAt
          rw [dy_eq_fderiv h.differentiableAt, h.fderiv]
          have hRI : R Complex.I = -1 := by change Complex.I * Complex.I = -1; simp
          simp [ContinuousLinearMap.comp_apply, hRI, ← dx_eq_fderiv (hfw'_cd.differentiable smTop_ne_zero (R w'))]
        refine ⟨fw' ∘ R, rw', hrw', hfw'_cd.comp R.contDiff, hfw'_0, ?_, fun z hz => hiff' (R z) (by
          rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
          rwa [← R.map_sub, R.norm_map])⟩
        rcases hgw'_ne with h | h
        · right; rw [hdy_r]; exact neg_ne_zero.mpr h
        · left; rw [hdx_r]; exact h
    let rotS : (ℂ → ℝ) → (ℂ → ℝ) := fun g z => g (R z)
    have hc' : CoeffsOk Ω' (rotS k) (rotS a) (rotS s) (rotS q) (rotS H) :=
      ⟨hc.1.comp R.contDiff, hc.2.1.comp R.contDiff, hc.2.2.1.comp R.contDiff, hc.2.2.2.1.comp R.contDiff, hc.2.2.2.2.1.comp R.contDiff,
       fun z hz => hc.2.2.2.2.2 (R z) (by
         have heq : closure Ω' = R ⁻¹' closure Ω := (R.toHomeomorph.preimage_closure Ω).symm
         rw [heq] at hz; exact hz)⟩
    let rotF : Field → Field := fun V => (fun z => V.1 (R z), fun z => V.2.2 (R z), fun z => -V.2.1 (R z))
    let invF : Field → Field := fun W => (fun z => W.1 (R.symm z), fun z => -W.2.2 (R.symm z), fun z => W.2.1 (R.symm z))
    have hrot_ok : ∀ V, okS V → okS (rotF V) := fun V hV => ⟨hV.1.comp R.contDiff, hV.2.2.comp R.contDiff, (hV.2.1.comp R.contDiff).neg⟩
    have hinv_ok : ∀ W, okS W → okS (invF W) := fun W hW => ⟨hW.1.comp R.symm.contDiff, (hW.2.2.comp R.symm.contDiff).neg, hW.2.1.comp R.symm.contDiff⟩
    have hrot_B : ∀ V, okS V → ∀ z, B (rotF V) z = B V (R z) := fun V hV z => by
      have hx : dx (fun u => -V.2.1 (R u)) z = -dy V.2.1 (R z) := by
        have h := ((hV.2.1.differentiable smTop_ne_zero (R z)).hasFDerivAt.comp z R.toContinuousLinearEquiv.hasFDerivAt).neg
        change dx (-(V.2.1 ∘ R)) z = _
        rw [dx_eq_fderiv h.differentiableAt, h.fderiv]
        have hR1 : R 1 = Complex.I := by change Complex.I * 1 = Complex.I; simp
        simp [ContinuousLinearMap.comp_apply, hR1, ← dy_eq_fderiv (hV.2.1.differentiable smTop_ne_zero (R z))]
      have hy : dy (fun u => V.2.2 (R u)) z = -dx V.2.2 (R z) := by
        have h := (hV.2.2.differentiable smTop_ne_zero (R z)).hasFDerivAt.comp z R.toContinuousLinearEquiv.hasFDerivAt
        change dy (V.2.2 ∘ R) z = _
        rw [dy_eq_fderiv h.differentiableAt, h.fderiv]
        have hRI : R Complex.I = -1 := by change Complex.I * Complex.I = -1; simp
        simp [ContinuousLinearMap.comp_apply, hRI, ← dx_eq_fderiv (hV.2.2.differentiable smTop_ne_zero (R z))]
      dsimp [B, rotF]; rw [hx, hy]; ring
    have hrot_dens : ∀ V, okS V → ∀ z, dens (rotS k) (rotS a) (rotS s) (rotS q) (rotS H) (rotF V) z = dens k a s q H V (R z) := fun V hV z => by
      have hcx : covX (rotF V) z = covY V (R z) := by
        have h := (hV.1.differentiable smTop_ne_zero (R z)).hasFDerivAt.comp z R.toContinuousLinearEquiv.hasFDerivAt
        dsimp [covX, covY, rotF]
        change deriv (fun t : ℝ => (V.1 ∘ R) (z + (t : ℂ))) 0 - _ = _
        rw [deriv_x_eq_fderiv h.differentiableAt, h.fderiv, deriv_y_eq_fderiv (hV.1.differentiable smTop_ne_zero (R z))]
        have hR1 : R 1 = Complex.I := by change Complex.I * 1 = Complex.I; simp
        simp [ContinuousLinearMap.comp_apply, hR1]
      have hcy : covY (rotF V) z = -covX V (R z) := by
        have h := (hV.1.differentiable smTop_ne_zero (R z)).hasFDerivAt.comp z R.toContinuousLinearEquiv.hasFDerivAt
        dsimp [covX, covY, rotF]
        change deriv (fun t : ℝ => (V.1 ∘ R) (z + Complex.I * (t : ℂ))) 0 - _ = _
        rw [deriv_y_eq_fderiv h.differentiableAt, h.fderiv, deriv_x_eq_fderiv (hV.1.differentiable smTop_ne_zero (R z))]
        have hRI : R Complex.I = -1 := by change Complex.I * Complex.I = -1; simp
        simp [ContinuousLinearMap.comp_apply, hRI]; ring
      dsimp [dens, rotS]; rw [hcx, hcy, norm_neg, hrot_B V hV z]; dsimp [rotF]; ring
    have hrot_E : ∀ V, okS V → energy Ω' (rotS k) (rotS a) (rotS s) (rotS q) (rotS H) (rotF V) = energy Ω k a s q H V := fun V hV => by
      unfold energy; rw [setIntegral_congr_fun hΩ'_dom.1.measurableSet fun z _ => hrot_dens V hV z]
      exact hmp.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding _ Ω
    have hinv_rot : ∀ W, rotF (invF W) = W := fun W => by
      ext z <;> simp [rotF, invF]
    have hmin' : ∀ W, okS W → energy Ω' (rotS k) (rotS a) (rotS s) (rotS q) (rotS H) (rotF U_star) ≤ energy Ω' (rotS k) (rotS a) (rotS s) (rotS q) (rotS H) W := fun W hW => by
      rw [hrot_E U_star hU_star, ← hinv_rot W, hrot_E (invF W) (hinv_ok W hW)]
      exact hmin (invF W) (hinv_ok W hW)
    have hB_l2' : MemLp (rotS B_lim) 2 (volume.restrict Ω') :=
      hB_l2.comp_measurePreserving (hmp.restrict_preimage hΩ.1.measurableSet)
    have hB_weak' : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω') →
        Tendsto (fun n => ∫ z in Ω', B (rotF (U n)) z * g z) atTop (𝓝 (∫ z in Ω', rotS B_lim z * g z)) := fun g hg => by
      have hg_inv : MemLp (fun z => g (R.symm z)) 2 (volume.restrict Ω) :=
        hg.comp_measurePreserving (by
          have h1 := R.symm.measurePreserving.restrict_preimage hΩ'_dom.1.measurableSet
          have hpre : R.symm ⁻¹' Ω' = Ω := by ext z; simp [Ω']
          rwa [hpre] at h1)
      have h1 := hB_weak (fun z => g (R.symm z)) hg_inv
      have hlim_eq : ∫ z in Ω, B_lim z * g (R.symm z) = ∫ z in Ω', rotS B_lim z * g z := by
        simpa [rotS] using (hmp.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding (fun z => B_lim z * g (R.symm z)) Ω).symm
      rw [hlim_eq] at h1
      refine h1.congr fun n => ?_
      rw [setIntegral_congr_fun hΩ'_dom.1.measurableSet fun z _ => by rw [hrot_B (U n) (hU_ok n) z]]
      simpa [Ω'] using (hmp.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding (fun z => B (U n) z * g (R.symm z)) Ω).symm
    have hdx'_ne : dx (f ∘ R) (R.symm w) ≠ 0 := by
      have h := (hf.differentiable smTop_ne_zero (R (R.symm w))).hasFDerivAt.comp (R.symm w) R.toContinuousLinearEquiv.hasFDerivAt
      rw [dx_eq_fderiv h.differentiableAt, h.fderiv]
      have hR1 : R 1 = Complex.I := by change Complex.I * 1 = Complex.I; simp
      simpa [ContinuousLinearMap.comp_apply, hR1, ← dy_eq_fderiv (hf.differentiable smTop_ne_zero w)] using hdy_ne
    intro hle_ae
    refine boundary_exp_test_x hΩ'_dom hc'
      (fun z hz => hH (R z) (by
        have heq : closure Ω' = R ⁻¹' closure Ω := (R.toHomeomorph.preimage_closure Ω).symm
        rw [heq] at hz; exact hz)) hh_pos hmin'
      (fun n => hrot_ok (U n) (hU_ok n)) (fun n z hz => hP_bd n (R z) hz) (fun n => by rw [hrot_E (U n) (hU_ok n)]; exact hE_bd n)
      hη_nn hη_t (fun n => by rw [hrot_E (U n) (hU_ok n), hrot_E U_star hU_star]; exact hE_min n)
      hB_l2' hB_weak' hr_w hρ (hf.comp R.contDiff) (by simp [hfw])
      (fun z hz => hiff (R z) (by
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        have : R z - w = R (z - R.symm w) := by rw [R.map_sub, R.apply_symm_apply]
        rwa [this, R.norm_map])) hdx'_ne ?_
    have hmp_s := hmp.restrict_preimage (hΩ.1.measurableSet.inter (measurableSet_ball (x := w) (ε := ρ)))
    have hpre_s : R ⁻¹' (Ω ∩ Metric.ball w ρ) = Ω' ∩ Metric.ball (R.symm w) ρ := by
      ext z; simp only [Ω', Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm]
      have : R z - w = R (z - R.symm w) := by rw [R.map_sub, R.apply_symm_apply]
      rw [this, R.norm_map]
    exact (hpre_s ▸ hmp_s.quasiMeasurePreserving.ae hle_ae)

end Compact
end GeoFreeBdy

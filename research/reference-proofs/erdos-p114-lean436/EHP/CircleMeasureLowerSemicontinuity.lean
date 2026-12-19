module

public import EHP.LengthContinuity
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal Classical

namespace EHP

theorem circle_intersection_count_inter_eq_card (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (U : Set ℂ) (θ h : ℝ) :
    curveIntersectionCount (U ∩ lemniscate p) θ h =
      (((circleSlice p (exp ((θ : ℂ) * I)) h).roots.toFinset.filter
        (fun x : ℝ => exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I) ∈ U)).card : ℝ≥0∞) := by
  let u := exp ((θ : ℂ) * I)
  let g : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
  let T := (circleSlice p u h).roots.toFinset.filter (fun x => g x ∈ U)
  have hq0 := circleSlice_ne_zero p hp hn u (norm_exp_ofReal_mul_I θ) h
  have hroot (x : ℝ) : x ∈ (circleSlice p u h).roots.toFinset ↔ ‖p.eval (g x)‖ = 1 := by
    simp only [Multiset.mem_toFinset, mem_roots hq0, IsRoot, circleSlice_eval]
    have H := norm_nonneg (p.eval (g x))
    change ‖p.eval (g x)‖ ^ 2 - 1 = 0 ↔ ‖p.eval (g x)‖ = 1
    constructor <;> intro he <;> nlinarith
  have hmem (x : ℝ) : x ∈ T ↔ g x ∈ U ∩ lemniscate p := by
    simp only [T, Finset.mem_filter, hroot, mem_inter_iff, mem_lemniscate, and_comm]
  have hgi : Function.Injective g := by
    intro x y hxy
    exact ofReal_injective (add_right_cancel (mul_left_cancel₀ (exp_ne_zero _) hxy))
  have heq : {z | z ∈ U ∩ lemniscate p ∧ normalProjection θ z = h} = g '' (T : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨hz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      refine ⟨x, (hmem x).mpr ?_, hx⟩
      simpa only [g, u, hx] using hz
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hmem x).mp hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  rw [heq, hgi.encard_image, ← (Finset.finite_toSet T).cast_ncard_eq]
  simp only [ncard_coe_finset]
  norm_cast

theorem ae_eventually_circle_open_intersection_count_ge
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (U : Set ℂ) (hU : IsOpen U) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
      curveIntersectionCount (U ∩ lemniscate p) θ h ≤
        curveIntersectionCount (U ∩ lemniscate (P k)) θ h := by
  let u := exp ((θ : ℂ) * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  filter_upwards [ae_circleSlice_simple_real_roots p hn θ] with h hsimple
  let g : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
  let V := g ⁻¹' U
  let S := (circleSlice p u h).roots.toFinset.filter (fun x => x ∈ V)
  have hV : IsOpen V := hU.preimage (by dsimp [g]; fun_prop)
  have hdeg (k : ℕ) : (circleSlice (P k) u h).natDegree ≤ 2 * p.natDegree := by
    simpa only [hd k] using (circleSlice_degree_and_top_coeff (P k) (hP k) (hnP k) u hu h).1
  have H := eventually_real_root_count_in_open_le (fun k => circleSlice (P k) u h)
    (circleSlice p u h) (2 * p.natDegree) hdeg
    (circleSlice_degree_and_top_coeff p hp hn u hu h).1
    (fun j => tendsto_circleSlice_coeff P p p.natDegree (fun k => (hd k).le) le_rfl hc u h j)
    S (fun x hx => by
      have he := isRoot_of_mem_roots (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
      exact ⟨he, hsimple x he⟩) V hV (fun x hx => (Finset.mem_filter.mp hx).2)
  filter_upwards [H] with k hk
  rw [circle_intersection_count_inter_eq_card p hp hn U,
    circle_intersection_count_inter_eq_card (P k) (hP k) (hnP k) U]
  exact_mod_cast hk

/-- Arclength cannot disappear in an open source region under fixed-degree
coefficient convergence. Together with total-length continuity this gives
the measure convergence needed for weighted boundary formulas. -/
theorem circle_measure_open_le_liminf
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (U : Set ℂ) (hU : IsOpen U) :
    μH[1] (U ∩ lemniscate p) ≤ liminf (fun k => μH[1] (U ∩ lemniscate (P k))) atTop := by
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  let J (q : ℂ[X]) (θ : ℝ) := ∫⁻ h : ℝ, curveIntersectionCount (U ∩ lemniscate q) θ h
  have hS (q : ℂ[X]) : MeasurableSet (U ∩ lemniscate q) :=
    hU.measurableSet.inter (isClosed_lemniscate q).measurableSet
  have hJ (k : ℕ) : Measurable (J (P k)) :=
    (circle_projection_measurability (P k) (hnP k) _ (hS (P k)) inter_subset_right).2
  have hinner (θ : ℝ) : J p θ ≤ liminf (fun k => J (P k) θ) atTop := by
    apply le_trans ?_ (lintegral_liminf_le' (fun k =>
      (circle_projection_measurability (P k) (hnP k) _ (hS (P k)) inter_subset_right).1 θ))
    apply lintegral_mono_ae
    filter_upwards [ae_eventually_circle_open_intersection_count_ge P p hp hn hP hd hc U hU θ]
      with h hh
    exact le_liminf_of_le (by isBoundedDefault) hh
  have H := (lintegral_mono (μ := volume.restrict (Icc (0 : ℝ) Real.pi)) hinner).trans
    (lintegral_liminf_le hJ)
  have heqP (k : ℕ) : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J (P k) θ) =
      2 * μH[1] (U ∩ lemniscate (P k)) :=
    crofton_polynomial_circle_subset (P k) (hnP k) _ (hS (P k)) inter_subset_right
  have heqp : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J p θ) =
      2 * μH[1] (U ∩ lemniscate p) :=
    crofton_polynomial_circle_subset p hn _ (hS p) inter_subset_right
  simp_rw [heqP, heqp] at H
  rw [ENNReal.liminf_const_mul_of_ne_zero_of_ne_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at H
  have H' := mul_le_mul_of_nonneg_left H
    (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using H'

theorem weighted_circle_length_le_liminf
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (f : ℂ → ℝ) (hf : Continuous f) (hpos : ∀ z, 0 ≤ f z) :
    (∫⁻ z in lemniscate p, ENNReal.ofReal (f z) ∂(μH[1] : Measure ℂ)) ≤
      liminf (fun k => ∫⁻ z in lemniscate (P k), ENNReal.ofReal (f z) ∂(μH[1] : Measure ℂ)) atTop := by
  apply lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf hpos
  intro U hU
  simpa only [Measure.restrict_apply hU.measurableSet] using
    circle_measure_open_le_liminf P p hp hn hP hd hc U hU

end EHP

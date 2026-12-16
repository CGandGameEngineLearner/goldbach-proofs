module

public import EHP.CircleTransversality
public import EHP.RealRootCountStability
public import EHP.CircleSliceContinuity
public import EHP.LemniscateUniformBound

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Filter Complex
open scoped Topology ENNReal

namespace EHP

theorem circleSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) : circleSlice p u h ≠ 0 := by
  have H := (circleSlice_degree_and_top_coeff p hp hn u hu h).2
  intro he
  simp only [he, coeff_zero, zero_ne_one] at H

theorem circle_intersection_count_eq_card (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (θ h : ℝ) :
    curveIntersectionCount (lemniscate p) θ h =
      ((circleSlice p (exp ((θ : ℂ) * I)) h).roots.toFinset.card : ℝ≥0∞) := by
  classical
  let u := exp ((θ : ℂ) * I)
  let g : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
  let T := ((circleSlice p u h).roots.toFinset : Set ℝ)
  have hq0 := circleSlice_ne_zero p hp hn u (norm_exp_ofReal_mul_I θ) h
  have hmem (x : ℝ) : x ∈ T ↔ ‖p.eval (g x)‖ = 1 := by
    simp only [T, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq0, IsRoot, circleSlice_eval]
    have H := norm_nonneg (p.eval (g x))
    change ‖p.eval (g x)‖ ^ 2 - 1 = 0 ↔ ‖p.eval (g x)‖ = 1
    constructor <;> intro he <;> nlinarith
  have hgi : Function.Injective g := by
    intro x y hxy
    exact ofReal_injective (add_right_cancel (mul_left_cancel₀ (exp_ne_zero _) hxy))
  have heq : {z | z ∈ lemniscate p ∧ normalProjection θ z = h} = g '' T := by
    ext z
    constructor
    · rintro ⟨hz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      refine ⟨x, (hmem x).mpr ?_, hx⟩
      change ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ = 1
      simpa only [u, hx, lemniscate, Set.mem_ofPred_eq] using hz
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hmem x).mp hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  rw [heq, hgi.encard_image]
  rw [← (Finset.finite_toSet _).cast_ncard_eq]
  simp [Set.ncard_coe_finset, u]

theorem ae_eventually_circle_intersection_count_le
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
      curveIntersectionCount (lemniscate (P k)) θ h ≤
        curveIntersectionCount (lemniscate p) θ h := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_lemniscate_bound P p p.natDegree hn hP hd hc
  let u := exp ((θ : ℂ) * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  filter_upwards [ae_circleSlice_simple_real_roots p hn θ] with h hsimple
  have hdeg (k : ℕ) : (circleSlice (P k) u h).natDegree ≤ 2 * p.natDegree := by
    simpa only [hd k] using (circleSlice_degree_and_top_coeff (P k) (hP k) (hnP k) u hu h).1
  have hrootbound (k : ℕ) (x : ℝ) (hx : (circleSlice (P k) u h).eval x = 0) : |x| ≤ B := by
    let z := u * ((x : ℂ) + (h : ℂ) * I)
    have hz : z ∈ lemniscate (P k) := by
      rw [circleSlice_eval] at hx
      change ‖(P k).eval z‖ = 1
      have H := norm_nonneg ((P k).eval z)
      change ‖(P k).eval z‖ ^ 2 - 1 = 0 at hx
      nlinarith
    have hnorm : ‖z‖ = ‖(x : ℂ) + (h : ℂ) * I‖ := by simp only [z, norm_mul, hu, one_mul]
    have H := abs_re_le_norm ((x : ℂ) + (h : ℂ) * I)
    have H' : |x| ≤ ‖z‖ := by simpa [hnorm] using H
    exact H'.trans (hbound k z hz)
  have H := eventually_real_root_count_le (fun k => circleSlice (P k) u h)
    (circleSlice p u h) (2 * p.natDegree) hdeg
    (circleSlice_degree_and_top_coeff p hp hn u hu h).1 (circleSlice_ne_zero p hp hn u hu h)
    (fun j => tendsto_circleSlice_coeff P p p.natDegree (fun k => (hd k).le) le_rfl hc u h j)
    B hB.le hrootbound hsimple
  filter_upwards [H] with k hk
  rw [circle_intersection_count_eq_card (P k) (hP k) (hnP k),
    circle_intersection_count_eq_card p hp hn]
  exact_mod_cast hk

end EHP

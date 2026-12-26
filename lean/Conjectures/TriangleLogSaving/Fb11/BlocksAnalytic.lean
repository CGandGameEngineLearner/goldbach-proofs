import Conjectures.Goldbach.CentralPositiveDensity

noncomputable section
namespace FB11
open Finset
open scoped Classical

private theorem block_young {p m f t r B S : ℝ} (hp : p ≤ r + m)
    (hf : 0 ≤ f) (ht : 0 ≤ t) (hr : 0 ≤ r) (hB : 0 < B) (hS : t^2 ≤ S) :
    p * f * t ≤ B * f^2 + S / B * r^2 + m * f * t := by
  have hh : r * f * t ≤ B * f^2 + S / B * r^2 := by
    have hg := mul_le_mul_of_nonneg_right hS (sq_nonneg r)
    have ho : 0 ≤ B * (r*f*t) := by positivity
    apply le_of_mul_le_mul_left _ hB
    have he : B * (S / B * r^2) = S * r^2 := by field_simp
    rw [mul_add, he]
    nlinarith only [hg, ho, sq_nonneg (B*f - r*t)]
  calc
    _ ≤ (r+m)*f*t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hf) ht
    _ = r*f*t + m*f*t := by ring
    _ ≤ _ := add_le_add_left hh _

private theorem block_one {a b B S : ℝ} (hab : a ≤ b) (hB : 0 < B)
    {p m f g : ℝ → ℂ} (hp : Continuous p) (hm : Continuous m)
    (hf : Continuous f) (hg : Continuous g)
    (hS : ∀ t ∈ Set.Icc a b, ‖g t‖^2 ≤ S) :
    (∫ t in a..b, ‖p t‖ * ‖f t‖ * ‖g t‖) ≤
      B * (∫ t in a..b, ‖f t‖^2) +
      S / B * (∫ t in a..b, ‖p t - m t‖^2) +
      (∫ t in a..b, ‖m t‖ * ‖f t‖ * ‖g t‖) := by
  have hf' : Continuous fun t => B * ‖f t‖^2 := by fun_prop
  have he' : Continuous fun t => S / B * ‖p t - m t‖^2 := by fun_prop
  have hm' : Continuous fun t => ‖m t‖ * ‖f t‖ * ‖g t‖ := by fun_prop
  have hp' : Continuous fun t => ‖p t‖ * ‖f t‖ * ‖g t‖ := by fun_prop
  have hu' : Continuous fun t => B * ‖f t‖^2 + S / B * ‖p t - m t‖^2 := by fun_prop
  calc
    _ ≤ ∫ t in a..b, B * ‖f t‖^2 + S / B * ‖p t - m t‖^2 + ‖m t‖ * ‖f t‖ * ‖g t‖ := by
      refine intervalIntegral.integral_mono_on hab (hp'.intervalIntegrable _ _)
        (((hf'.add he').add hm').intervalIntegrable _ _) ?_
      intro t ht
      have htr : ‖p t‖ ≤ ‖p t - m t‖ + ‖m t‖ := by
        simpa only [sub_add_cancel] using norm_add_le (p t - m t) (m t)
      exact block_young htr (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hB (hS t ht)
    _ = _ := by
      rw [intervalIntegral.integral_add (hu'.intervalIntegrable _ _)
        (hm'.intervalIntegrable _ _),
        intervalIntegral.integral_add (hf'.intervalIntegrable _ _) (he'.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem block_add_all {h : ℕ} (a : ℕ → ℝ) (ha : a 0 = 0) (hb : a h = 1)
    (hm : ∀ i ∈ range h, a i ≤ a (i+1))
    {p f g : ℝ → ℂ} (hp : Continuous p) (hf : Continuous f) (hg : Continuous g)
    {B V R E U : ℝ} (hB : 0 < B) (hV : 0 ≤ V) (S : ℕ → ℝ)
    (hS : ∀ i ∈ range h, 0 ≤ S i ∧ ∀ t ∈ Set.Icc (a i) (a (i+1)), ‖g t‖^2 ≤ S i)
    (hu : (∑ i ∈ range h, S i) ≤ U) (he : (∫ t in (0:ℝ)..1, ‖f t‖^2) ≤ E)
    (hr : ∀ i ∈ range h, ∃ m : ℝ → ℂ, Continuous m ∧
      (∫ t in a i..a (i+1), ‖p t - m t‖^2) ≤ V ∧
      (∫ t in a i..a (i+1), ‖m t‖ * ‖f t‖ * ‖g t‖) ≤ R) :
    (∫ t in (0:ℝ)..1, ‖p t‖ * ‖f t‖ * ‖g t‖) ≤ B * E + U / B * V + h * R := by
  have heq (v : ℝ → ℝ) (hv : Continuous v) :
      (∑ i ∈ range h, ∫ t in a i..a (i+1), v t) = ∫ t in (0:ℝ)..1, v t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (a := a) (fun _ _ => hv.intervalIntegrable _ _), ha, hb]
  rw [← heq _ (by fun_prop)]
  calc
    _ ≤ ∑ i ∈ range h, (B * (∫ t in a i..a (i+1), ‖f t‖^2) + S i / B * V + R) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨m,hcm,hmv,hmr⟩ := hr i hi
      obtain ⟨hs0,hs⟩ := hS i hi
      exact (block_one (hm i hi) hB hp hcm hf hg hs).trans
        (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hmv (div_nonneg hs0 hB.le))) hmr)
    _ = B * (∫ t in (0:ℝ)..1, ‖f t‖^2) + (∑ i ∈ range h, S i) / B * V + h * R := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_div,
        heq (fun t => ‖f t‖^2) (by fun_prop), sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left he hB.le)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu hB.le) hV)) le_rfl

end FB11
end

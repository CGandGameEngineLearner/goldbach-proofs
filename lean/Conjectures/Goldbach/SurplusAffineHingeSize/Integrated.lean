import Conjectures.Goldbach.SurplusAffineHingeSize.Moment

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

set_option maxHeartbeats 2500000 in
lemma integral_cut_one {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    (max 0 (b-x))^2 = 2 * ∫ t in (0:ℝ)..b, max 0 (t-x) := by
  have cont : Continuous (fun t : ℝ => max 0 (t-x)) :=
    continuous_const.max (continuous_id.sub continuous_const)
  have hz (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ x) :
      (∫ t in (0:ℝ)..y, max 0 (t-x)) = 0 := by
    have he : (∫ t in (0:ℝ)..y, max 0 (t-x)) = ∫ _ in (0:ℝ)..y, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hy] at ht
      exact max_eq_left (sub_nonpos.mpr (ht.2.trans hy'))
    rw [he,intervalIntegral.integral_zero]
  rcases le_total b x with h|h
  · rw [hz b hb h,max_eq_left (sub_nonpos.mpr h)]
    ring
  have he : (∫ t in x..b, max 0 (t-x)) = ∫ t in x..b, (t-x) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h] at ht
    exact max_eq_right (sub_nonneg.mpr ht.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable 0 x) (cont.intervalIntegrable x b),
      hz x hx le_rfl,he,max_eq_right (sub_nonneg.mpr h),
      intervalIntegral.integral_sub ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable x b)
        ((show Continuous (fun _ : ℝ => x) from continuous_const).intervalIntegrable x b),integral_id,intervalIntegral.integral_const,
      smul_eq_mul]
  ring

set_option maxHeartbeats 2500000 in
theorem integrated {x : ℕ → ℝ} {e : Finset ℕ} {b : ℝ}
    (hx : ∀ p ∈ e, 0 ≤ x p) (hb : 0 ≤ b) :
    b * cut x e b = 2 * (∫ t in (0:ℝ)..b, cut x e t) -
      ∑ p ∈ e, x p * cut x (e.erase p) (b - x p) := by
  rw [first_moment]
  suffices secondCut x e b = 2 * ∫ t in (0:ℝ)..b, cut x e t by rw [this]
  unfold cut secondCut
  rw [intervalIntegral.integral_finsetSum, mul_sum]
  · refine sum_congr rfl fun s hs => ?_
    have hnn : 0 ≤ ∑ p ∈ s, x p := sum_nonneg fun p hp => hx _ (mem_powerset.mp hs hp)
    rw [integral_cut_one hnn hb,intervalIntegral.integral_const_mul]
    ring
  · intro s hs
    apply Continuous.intervalIntegrable
    fun_prop
end SASH

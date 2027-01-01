import Conjectures.TriangleLogSaving.Mv04.InnerRect

noncomputable section
namespace MVFour
open Finset Filter Mv01Sum1 Inn
open scoped Classical

namespace Inn

lemma edge_cost {X : ℕ} (h : Scale X) :
    (∑ _q ∈ mods X, 21 * Real.sqrt (X:ℝ)) ≤ 21 * (X:ℝ) / (Real.log (X:ℝ))^11 := by
  have hl : 1 ≤ Real.log (X:ℝ) := by linarith only [h.hl]
  have hl0 : 0 < Real.log (X:ℝ) := lt_of_lt_of_le zero_lt_one hl
  have hc := card_le_card (mods_subset X)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (Real.sqrt (X:ℝ) / (Real.log (X:ℝ))^30) * (21 * Real.sqrt (X:ℝ)) :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity)))
        (by positivity)
    _ = 21 * (X:ℝ) / (Real.log (X:ℝ))^30 := by
      rw [div_mul_eq_mul_div,mul_left_comm,Real.mul_self_sqrt (by positivity)]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hl (by decide))

lemma final_scale {X : ℕ} (h : Scale X) {B : ℝ}
    (hB : 21 + 6 * B ≤ Real.log (X:ℝ)) :
    21 * (X:ℝ) / (Real.log (X:ℝ))^11 +
      3 * Real.log (X:ℝ) * (B * (X:ℝ) / (Real.log (X:ℝ))^12) +
      3 * Real.log (X:ℝ) * (B * (X:ℝ) / (Real.log (X:ℝ))^12) ≤
      (X:ℝ) / (Real.log (X:ℝ))^6 := by
  let L := Real.log (X:ℝ)
  have hl : 1 ≤ L := by dsimp [L]; linarith only [h.hl]
  have hl0 : 0 < L := lt_of_lt_of_le zero_lt_one hl
  calc
    _ = (21 + 6 * B) * X / L^11 := by
      change 21 * (X:ℝ) / L^11 + 3 * L * (B * (X:ℝ) / L^12) +
        3 * L * (B * (X:ℝ) / L^12) = _
      field_simp
      ring
    _ ≤ L^5 * X / L^11 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (hB.trans (le_self_pow₀ hl (by decide : (5:ℕ) ≠ 0))) (by positivity)) (by positivity)
    _ = (X:ℝ) / L^6 := by field_simp

end Inn

theorem inner : InnerBound := by
  obtain ⟨C,hc,htw⟩ := twist_exists
  unfold InnerBound
  filter_upwards [scale_eventually,log_limit.eventually_ge_atTop
    (21 + 6 * (8064 * C + 192000))] with X h hB x _
  refine le_trans ?_ (final_scale h hB)
  refine (sum_le_sum (s:=mods X) (fun q hq => disc_rect h hq x)).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add
    (add_le_add (edge_cost h) (box_bound h hc htw (upf X) fun _ _ => le_rfl))
    (box_bound h hc htw (lo X x) fun p _ => lo_le X x p)

end MVFour

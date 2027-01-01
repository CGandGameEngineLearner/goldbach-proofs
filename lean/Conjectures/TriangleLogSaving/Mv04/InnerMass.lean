import Conjectures.TriangleLogSaving.Mv04.InnerOrth
import Conjectures.TriangleLogSaving.Mv04.InnerScale

noncomputable section
namespace MVFour.Inn
open Finset Filter OAI.LargePrimeGaps
open scoped Classical

variable {M N X : ℕ}

lemma mods_subset (X : ℕ) : mods X ⊆ Icc 1 (Y X) := filter_subset _ _

lemma low_sum (h : Scale X) (hs : Size M N X)
    {C : ℝ} (hc : 0 < C) (htw : Tw C)
    (a : Fin M → ℂ) (t : Fin M → ℕ) (ha : ∀ i, ‖a i‖ ≤ 7) :
    (∑ q ∈ mods X, mass a (bt X N) t
        (fun d => d ≠ 1 ∧ (d:ℝ) ≤ 2 * (Real.log (X:ℝ))^22) q) ≤
      8064 * C * (X:ℝ) / (Real.log (X:ℝ))^12 := by
  have hx : 8 ≤ X := le_trans (by decide) h.hx
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hN : N ≤ X := by
    refine Nat.cast_le (α:=ℝ) |>.mp (hs.hn.trans ?_)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3/4:ℝ) ≤ 1)
  refine le_trans ?_ (low_scale h hs hc)
  refine small_bound_of_uniform a (bt X N) t (mods_subset X)
    (by positivity) (by positivity) ?_
  intro q hq χ h1 hd
  exact low_uniform hc htw hx hN hq ((mem_Icc.mp (mods_subset X hq)).2.trans (Y_le h))
    χ h1 hd a t ha

lemma high_sum (h : Scale X) (hs : Size M N X)
    (a : Fin M → ℂ) (t : Fin M → ℕ) (ha : ∀ i, ‖a i‖ ≤ 7) :
    (∑ q ∈ mods X, mass a (bt X N) t
        (fun d => 2 * (Real.log (X:ℝ))^22 < (d:ℝ)) q) ≤
      192000 * (X : ℝ) / (Real.log (X:ℝ))^12 := by
  have hx : 16 ≤ X := le_trans (by decide) h.hx
  have hl := h.hl
  have ha' (i : Fin M) : ‖a i‖ ≤ Real.log (X+1:ℕ) / 16 := by
    apply (ha i).trans
    have hle := Real.log_le_log (Nat.cast_pos.mpr (show 0 < X by omega) : 0 < (X:ℝ))
      (Nat.cast_le.mpr (Nat.le_succ X))
    linarith only [hle,hl]
  have h22 : (12:ℝ)+10 = ((22:ℕ):ℝ) := by norm_num
  have hp : (Real.log (X:ℝ))^((12:ℝ)+10) ≤ (X:ℝ)^(1/32:ℝ) := by
    rw [h22,Real.rpow_natCast]
    exact h.h22
  have hh := high_bound a (bt X N) t (by norm_num : (0:ℝ)<12)
    hx (by linarith) hp (Y_high h) hs ha' (bt_le X N)
  rw [show (12:ℝ) = ((12:ℕ):ℝ) by norm_num,Real.rpow_neg (by linarith),
    Real.rpow_natCast, ← div_eq_mul_inv] at hh
  have h22' : ((12:ℕ):ℝ)+10 = ((22:ℕ):ℝ) := by norm_num
  simp only [h22', Real.rpow_natCast] at hh
  exact (sum_le_sum_of_subset_of_nonneg (mods_subset X)
    (fun _ _ _ => mass_nonneg _ _ _ _ _)).trans hh

lemma tri_sum (h : Scale X) (hs : Size M N X)
    {C : ℝ} (hc : 0 < C) (htw : Tw C)
    (a : Fin M → ℂ) (t : Fin M → ℕ) (ha : ∀ i, ‖a i‖ ≤ 7)
    (hcop : ∀ q ∈ mods X, ∀ i : Fin M, a i ≠ 0 → i.val.Coprime q) :
    (∑ q ∈ mods X, ‖tri X a (bt X N) t q‖) ≤
      (8064 * C + 192000) * (X:ℝ) / (Real.log (X:ℝ))^12 := by
  rw [add_mul,add_div]
  refine le_trans ?_ (add_le_add (low_sum h hs hc htw a t ha) (high_sum h hs a t ha))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => tri_bound a (bt X N) t hq (hcop q hq) ?_ _
  intro i hi
  by_cases hh : root X < i.val ∧ i.val.Prime
  · exact cop hq hh.2 hh.1
  · exact False.elim (hi (by simp [bt,hh]))
end MVFour.Inn

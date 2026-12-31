import Conjectures.TriangleLogSaving.Db03.Defs

open Finset
namespace Dble

private theorem smallFee {p : ℕ} [NeZero p] (hp : 5 ≤ p) (n : ℕ) (hn : n ≤ 2) :
    fee p n = n ∧ fee p (-(n : ZMod p)) = n := by
  have hv := ZMod.val_natCast_of_lt (n := p) (a := n) (by omega)
  by_cases h : n = 0
  · simp [h, fee]
  have : NeZero (n : ZMod p) := ⟨fun e => by rw [e, ZMod.val_zero] at hv; omega⟩
  unfold fee
  rw [ZMod.val_neg_of_ne_zero, hv]
  omega

theorem unitFee {p : ℕ} [NeZero p] (hp : 5 ≤ p) (a b c d : ℤ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    fee p (((a-b : ℤ) : ZMod p) + ((c-d : ℤ) : ZMod p)) ≤
      (if a = d then 0 else 1) + (if c = b then 0 else 1) := by
  rw [← Int.cast_add]
  have hf (z : ℤ) (hz : -2 ≤ z) (hz' : z ≤ 2) : fee p z = z.natAbs := by
    have h0 := smallFee hp 0 (by decide)
    have h1 := smallFee hp 1 (by decide)
    have h2 := smallFee hp 2 (by decide)
    interval_cases z <;> norm_num at h0 h1 h2 ⊢ <;> simp_all
  rw [hf _ (by omega) (by omega)]
  split_ifs <;> omega

theorem clip {p : ℕ} [NeZero p] (hp : 5 ≤ p) :
    ∃ g : ZMod p → ℝ, g 1 = 1 ∧ ∀ x y, |g x + g y| ≤ (fee p (x+y) : ℝ) := by
  refine ⟨fun x => if x = 1 then 1 else if x = -1 then -1 else 0, by simp, ?_⟩
  intro x y
  have h2 := smallFee hp 2 (by decide)
  norm_num at h2
  have hpos (z : ZMod p) (hz : z ≠ 0) : (1 : ℝ) ≤ fee p z := by
    have hl := z.val_lt
    have hn : z.val ≠ 0 := fun e => hz (by rw [← ZMod.natCast_zmod_val z, e, Nat.cast_zero])
    exact_mod_cast (show 1 ≤ fee p z by unfold fee; omega)
  by_cases h : x + y = 0
  · have he : x = -y := eq_neg_of_add_eq_zero_left h
    rw [he, neg_add_cancel]
    have hd : (1 : ZMod p) ≠ -1 := by
      intro e
      have hz : (2 : ZMod p) = 0 := one_add_one_eq_two.symm.trans (add_eq_zero_iff_eq_neg.mpr e)
      simpa [hz, fee] using h2.1
    by_cases hy : y = 1
    · simp [hy, Ne.symm hd, fee]
    by_cases hn : y = -1
    · simp [hn, Ne.symm hd, fee]
    simp [neg_eq_iff_eq_neg, hy, hn, fee]
  have hl := hpos _ h
  dsimp only
  have hplus : fee p (1+1) = 2 := by rw [one_add_one_eq_two]; exact h2.1
  have hminus : fee p (-1 + -1) = 2 := by rw [← neg_add, one_add_one_eq_two]; exact h2.2
  split_ifs <;> subst_vars
  all_goals first
    | rw [hplus]; norm_num
    | rw [hminus]; norm_num
    | rw [abs_le]; constructor <;> linarith only [hl]

end Dble

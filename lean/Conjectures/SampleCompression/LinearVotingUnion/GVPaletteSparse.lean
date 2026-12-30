import Mathlib

namespace GV.Palette

open Finset

private lemma weightBound {n k : ℕ} (hn : n ≤ 300 * k) :
    64^k * 65^n ≤ 2^(20*k) * 64^n := by
  have h₀ : 64 * 65^300 ≤ 2^20 * 64^300 := by
    have h : 65^30 ≤ 2 * 64^30 := by norm_num
    calc
      _ = 64 * (65^30)^10 := by rw [← pow_mul]
      _ ≤ 64 * (2 * 64^30)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = (64 * 2^10) * 64^300 := by rw [mul_pow, ← pow_mul, ← mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  apply Nat.le_of_mul_le_mul_right (c := 64^(300*k-n)) _ (Nat.pow_pos (by decide))
  calc
    _ ≤ 64^k * 65^n * 65^(300*k-n) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = (64 * 65^300)^k := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hn, mul_pow, pow_mul]
    _ ≤ (2^20 * 64^300)^k := Nat.pow_le_pow_left h₀ _
    _ = _ := by rw [mul_assoc (2^(20*k)), ← pow_add, Nat.add_sub_of_le hn,
      mul_pow, ← pow_mul, ← pow_mul]

theorem sparse {n k : ℕ} (hn : n ≤ 300*k) :
    Fintype.card {T : Finset (Fin n) // T.card ≤ k} ≤ 2^(20*k) := by
  classical
  let S : Finset (Finset (Fin n)) := {T : Finset (Fin n) | T.card ≤ k}
  let w (T : Finset (Fin n)) := 64 ^ (n - T.card)
  have total : ∑ T ∈ (univ : Finset (Fin n)).powerset, w T = 65^n := by
    simpa [w, card_sdiff_of_subset (subset_univ _)] using
      (Finset.prod_add (fun _ : Fin n => (1 : ℕ)) (fun _ => 64) univ).symm
  rw [Fintype.card_subtype]
  change S.card ≤ _
  apply Nat.le_of_mul_le_mul_right (c := 64^n) _ (Nat.pow_pos (by decide))
  calc
    _ = ∑ _ ∈ S, 64^n := by simp
    _ ≤ ∑ T ∈ S, 64^k * w T := by
      refine sum_le_sum fun T hT => ?_
      have ht : T.card ≤ k := (mem_filter.mp hT).2
      dsimp [w]
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 64^k * 65^n := by
      rw [← Finset.mul_sum, ← total]
      exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (fun T _ => mem_powerset.mpr (subset_univ _)))
    _ ≤ _ := weightBound hn

end GV.Palette

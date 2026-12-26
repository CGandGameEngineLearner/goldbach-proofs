import Mathlib

open Finset

namespace CirclePhase

theorem mod_three {Q x y : ℕ} (hx : x < 3*Q) (hy : y < 2*Q) (h : x ≡ y [MOD Q]) :
    x = y ∨ x + Q = y ∨ x = y + Q ∨ x = y + 2*Q := by
  have h1 (a : ℕ) (ha : a < 2*Q) : a % Q = a ∨ a % Q + Q = a := by
    by_cases hq : a < Q
    · exact Or.inl (Nat.mod_eq_of_lt hq)
    right
    rw [Nat.mod_eq_sub_mod (by omega : Q ≤ a), Nat.mod_eq_of_lt (by omega : a - Q < Q)]
    omega
  have h2 : x % Q = x ∨ x % Q + Q = x ∨ x % Q + 2*Q = x := by
    by_cases hq : x < Q
    · exact Or.inl (Nat.mod_eq_of_lt hq)
    rw [Nat.mod_eq_sub_mod (by omega : Q ≤ x)]
    have := h1 (x-Q) (by omega)
    omega
  have := h1 y hy
  unfold Nat.ModEq at h
  omega

theorem small {x y Q s : ℕ} (hx : x < Q) (hy : y < Q) (hs : s ≤ 1)
    (h : 3 ^ s * x ≡ 2 * y [MOD Q]) (hsmall : 4 * min y (Q - y) ≤ Q) :
    2 * min y (Q - y) ≤ (3 ^ s) * min x (Q - x) ∧
      (Q < 4 * min x (Q - x) → 2 * min y (Q - y) ≤ min x (Q - x)) := by
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · simp only [pow_zero, one_mul] at *
    have := mod_three (by omega) (by omega) h
    omega
  simp only [pow_one] at *
  have := mod_three (by omega) (by omega) h
  omega

def dist (Q x : ℕ) := min (x % Q) (Q - x % Q)

theorem half {Q : ℕ} (ho : Q % 2 = 1) (y : ℕ) : 2 * dist Q y ≤ Q - 1 := by
  have := Nat.mod_lt y (by omega : 0 < Q)
  unfold dist
  omega

theorem one_step {Q x y s : ℕ} (hq : 0 < Q) (ho : Q % 2 = 1)
    (hx : 0 < dist Q x) (hs : s ≤ 1) (he : 2 * y = 3 ^ s * x + s * Q) :
    2 * dist Q y * (if s = 1 ∧ Q < 4 * dist Q x then 3 else 1) ≤
      (if Q < 4 * dist Q y then Q-1 else 1) * 3 ^ s * dist Q x := by
  have h : 3 ^ s * (x % Q) ≡ 2 * (y % Q) [MOD Q] := by
    refine ((Nat.mod_modEq x Q).mul_left _).trans (Nat.ModEq.trans ?_
      ((Nat.mod_modEq y Q).mul_left 2).symm)
    rw [he, add_comm, mul_comm s Q]
    exact Nat.ModEq.modulus_mul_add.symm
  by_cases hy : Q < 4 * dist Q y
  · rw [ite_eq_left hy]
    have hb := half ho y
    have hc := Nat.le_mul_of_pos_right (Q - 1) hx
    have hd : 2 * dist Q y * 3 ≤ (Q-1) * 3 * dist Q x := by
      rw [mul_right_comm (Q-1)]
      exact Nat.mul_le_mul_right 3 (hb.trans hc)
    split
    · rename_i h'
      rw [h'.1, pow_one]
      exact hd
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl <;>
        simp only [pow_zero, pow_one, mul_one] <;> omega
  rw [ite_eq_right hy, one_mul]
  obtain ⟨h₁, h₂⟩ := small (Nat.mod_lt x hq) (Nat.mod_lt y hq) hs h (le_of_not_gt hy)
  split
  · rename_i h'
    rw [h'.1, pow_one, mul_comm 3]
    exact Nat.mul_le_mul_right 3 (h₂ h'.2)
  rw [mul_one]
  exact h₁

theorem telescope (d s : ℕ → ℕ) (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B]
    (M n : ℕ) (hd : ∀ i ≤ n, 0 < d i)
    (step : ∀ i < n, 2 * d (i+1) * (if B i then 3 else 1) ≤
      (if A i then M else 1) * 3 ^ s i * d i) :
    2 ^ n * 3 ^ ((range n).filter B).card * d n ≤
      M ^ ((range n).filter A).card * 3 ^ (∑ i ∈ range n, s i) * d 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul (ih (fun i hi => hd i (by omega))
      (fun i hi => step i (by omega))) (step n (by omega))
    have first (P : ℕ → Prop) [DecidablePred P] (t : ℕ) :
        t ^ ((range (n+1)).filter P).card =
          t ^ ((range n).filter P).card * (if P n then t else 1) := by
      rw [range_add_one, filter_insert]
      split <;> simp [pow_succ]
    rw [first, first, pow_succ, sum_range_succ, pow_add]
    apply Nat.le_of_mul_le_mul_right _ (hd n (by omega))
    convert h using 1 <;> ring

end CirclePhase

theorem Conjectures.Collatz.BridgePhaseLoss : (by
  classical
  exact (∀ (Q n : ℕ) (u s : ℕ → ℕ), 0 < Q → Q % 2 = 1 → (∀ i < n, s i ≤ 1 ∧ 2 * u (i+1) = 3 ^ s i * u i + s i * Q) → let d : ℕ → ℕ := fun i => min (u i % Q) (Q - u i % Q); (∀ i ≤ n, 0 < d i) → let a := ((Finset.range n).filter (fun i => Q < 4 * d (i+1))).card; let b := ((Finset.range n).filter (fun i => s i = 1 ∧ Q < 4 * d i)).card; let k := ∑ i ∈ Finset.range n, s i; 2 ^ (n+1) * 3 ^ b ≤ (Q-1) ^ (a+1) * 3 ^ k ∧ (d n = d 0 → 2 ^ n * 3 ^ b ≤ (Q-1) ^ a * 3 ^ k))) := by
  intro Q n u s hq ho hs d hd a b k
  have h : 2 ^ n * 3 ^ b * d n ≤ (Q-1) ^ a * 3 ^ k * d 0 := by
    apply CirclePhase.telescope d s (fun i => Q < 4 * d (i+1))
      (fun i => s i = 1 ∧ Q < 4 * d i) (Q-1) n hd
    intro i hi
    exact CirclePhase.one_step hq ho (hd i hi.le) (hs i hi).1 (hs i hi).2
  have h0 := hd 0 (by omega)
  constructor
  · have hc : 2 * d 0 ≤ Q-1 := CirclePhase.half ho _
    calc
      _ ≤ 2 * (2 ^ n * 3 ^ b * d n) := by
        rw [pow_succ]
        have ht := Nat.le_mul_of_pos_right (2 ^ n * 3 ^ b) (hd n le_rfl)
        nlinarith only [ht]
      _ ≤ 2 * ((Q-1) ^ a * 3 ^ k * d 0) := Nat.mul_le_mul_left _ h
      _ ≤ _ := by
        rw [pow_succ]
        convert Nat.mul_le_mul_left ((Q-1) ^ a * 3 ^ k) hc using 1 <;> ring
  · intro hloop
    rw [hloop] at h
    exact Nat.le_of_mul_le_mul_right h h0

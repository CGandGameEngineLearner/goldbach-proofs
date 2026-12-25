import Mathlib

private theorem arc_scale (x a : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, 2 ^ a i * x (i + 1) = 3 * x i + 1) :
    3 ^ n * x 0 ≤ 2 ^ (∑ i ∈ Finset.range n, a i) * x n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_add (2 : ℕ), mul_assoc _ (2 ^ a n),
        step n (Nat.lt_succ_self n), pow_succ', mul_assoc, mul_add, mul_left_comm _ 3]
      exact (Nat.mul_le_mul_left 3 (ih fun i hi => step i (Nat.lt_succ_of_lt hi))).trans
        (Nat.le_add_right _ _)

private theorem arc_compare (n L u v : ℕ) (hu : 2 * 3 ^ (n - 1) ≤ u)
    (hv : v < 2 * 3 ^ n) (h : 3 ^ n * u ≤ 2 ^ L * v) :
    3 ^ (n - 1) < 2 ^ L := by
  apply Nat.lt_of_mul_lt_mul_right (a := 2 * 3 ^ n)
  calc
    3 ^ (n - 1) * (2 * 3 ^ n) = 3 ^ n * (2 * 3 ^ (n - 1)) := by ac_rfl
    _ ≤ 3 ^ n * u := Nat.mul_le_mul_left _ hu
    _ ≤ 2 ^ L * v := h
    _ < 2 ^ L * (2 * 3 ^ n) := Nat.mul_lt_mul_of_pos_left hv (Nat.pow_pos (by decide))

theorem Conjectures.Collatz.ArcAncestor : (by
  classical
  exact (let seg : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun n x a =>
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) ∧
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (n : ℕ) (x a : ℕ → ℕ), 0 < n → seg n x a →
      2 * 3 ^ (n - 1) ≤ x 0 → x n < 2 * 3 ^ n →
      3 ^ (n - 1) < 2 ^ (∑ i ∈ Finset.range n, a i))) := by
  exact fun n x a _ hs h₀ hn =>
    arc_compare n _ _ _ h₀ hn (arc_scale x a n fun i hi => (hs.2 i hi).2)

import Mathlib

theorem Conjectures.Goldbach.DynRestrictedWindowDoubleCount : (∀ X y W : ℕ,
  (∑ n ∈ Finset.Icc y (y + W),
      (((Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime).filter
        (fun p => p ≤ n ∧ Nat.Prime (n - p))).card) =
    ∑ p ∈ (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime,
      ((Finset.Icc y (y + W)).filter (fun n => p ≤ n ∧ Nat.Prime (n - p))).card) := by
  intro X y W
  simp only [Finset.card_filter]
  exact Finset.sum_comm

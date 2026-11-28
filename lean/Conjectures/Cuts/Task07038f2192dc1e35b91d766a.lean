import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

theorem Conjectures.Cuts.Task07038f2192dc1e35b91d766a :
∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (8 : ℕ) → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card := by
  refine ⟨9, ?_⟩
  intro n hn h8
  exact (Nat.not_succ_le_self 8 (Nat.le_trans hn h8)).elim

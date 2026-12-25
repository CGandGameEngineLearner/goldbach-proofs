import Mathlib
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Finish

/-
Counterexample at n = 15595. The original proof, including its numerical
certificate, is by Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE.

This adaptation separates candidate generation from the proofs of the
70 recurrence steps, splits the masks and inverse refinements into smaller
pieces, and certifies all 7795 splits under the frozen statement. The checks
make no assumption about the correctness of the generated candidates.
-/

theorem Conjectures.Cuts.Refute156756e7a5012d38dc48ac26 : ¬ (∀ n : ℕ, n > 5 → ∃ k m : ℕ, 2 < k ∧ k ≤ m ∧ k + m = n ∧ Nat.Prime ((Nat.Partition.distincts (Nat.totient k * Nat.totient m / 4)).card + 1)) := by
  exact Shards.finish Shards.archive Shards.assembled Shards.coverage3

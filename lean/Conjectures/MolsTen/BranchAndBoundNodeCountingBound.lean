import Mathlib

theorem Conjectures.MolsTen.BranchAndBoundNodeCountingBound : ∀ (d : ℕ) (nodes : ℕ → ℕ), (∀ i, nodes i ≤ 2 ^ i) → ∑ i ∈ Finset.range d, nodes i ≤ 2 ^ d - 1 := by
  intro d nodes h
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ]
      have h1 := h d
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        rw [pow_succ]
        ring
      omega

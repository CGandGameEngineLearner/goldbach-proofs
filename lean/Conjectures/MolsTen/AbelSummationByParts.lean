import Mathlib

theorem Conjectures.MolsTen.AbelSummationByParts : ∀ (a b : ℕ → ℝ) (n : ℕ), ∑ i ∈ Finset.range n, a i * b i = (∑ i ∈ Finset.range n, a i) * b n - ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (i + 1), a j) * (b (i + 1) - b i) := by
  intro a b n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i => a i * b i) n,
      Finset.sum_range_succ (fun i => (∑ j ∈ Finset.range (i + 1), a j) * (b (i + 1) - b i)) n,
      Finset.sum_range_succ a n, ih]
    ring

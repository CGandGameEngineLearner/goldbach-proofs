import Mathlib

theorem Conjectures.MolsTen.FosterLyapunovDriftBound : ∀ (n : ℕ) (V s : ℕ → ℝ) (eps b : ℝ), (∀ i, 0 ≤ V i) → (∀ i, V (i + 1) - V i ≤ -eps + b * s i) → (n : ℝ) * eps ≤ V 0 + b * ∑ i ∈ Finset.range n, s i := by
  intro n V s eps b hV hdrift
  have hsum : ∑ i ∈ Finset.range n, (V (i + 1) - V i)
      ≤ ∑ i ∈ Finset.range n, (-eps + b * s i) :=
    Finset.sum_le_sum fun i _ => hdrift i
  rw [Finset.sum_range_sub (fun i => V i) n] at hsum
  have hrhs : ∑ i ∈ Finset.range n, (-eps + b * s i)
      = -(n : ℝ) * eps + b * ∑ i ∈ Finset.range n, s i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hrhs] at hsum
  have hVn := hV n
  linarith

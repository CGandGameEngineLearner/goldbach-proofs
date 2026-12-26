import Mathlib

theorem Conjectures.MolsTen.DiscreteGronwallInequality : ∀ (u : ℕ → ℝ) (a b : ℝ), 0 ≤ a → (∀ k, u (k + 1) ≤ (1 + a) * u k + b) → ∀ n, u n ≤ (1 + a) ^ n * u 0 + b * ∑ k ∈ Finset.range n, (1 + a) ^ k := by
  intro u a b ha hstep n
  induction n with
  | zero => simp
  | succ n ih =>
    have hgeom : b * ∑ k ∈ Finset.range (n + 1), (1 + a) ^ k
        = (1 + a) * (b * ∑ k ∈ Finset.range n, (1 + a) ^ k) + b := by
      rw [Finset.sum_range_succ' (fun k => (1 + a) ^ k) n]
      have hshift : ∑ k ∈ Finset.range n, (1 + a) ^ (k + 1)
          = (1 + a) * ∑ k ∈ Finset.range n, (1 + a) ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']
      rw [hshift]
      ring
    have key := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 1 + a by linarith)
    have heq : (1 + a) * ((1 + a) ^ n * u 0 + b * ∑ k ∈ Finset.range n, (1 + a) ^ k) + b
        = (1 + a) ^ (n + 1) * u 0 + b * ∑ k ∈ Finset.range (n + 1), (1 + a) ^ k := by
      rw [hgeom, pow_succ']
      ring
    have hs := hstep n
    linarith

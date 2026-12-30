import Mathlib

theorem Conjectures.Goldbach.PiTriangleBudget : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A : ℕ → ℕ → ℝ) (p : ℕ → ℕ → ℕ → ℝ),
    (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, 0 ≤ p i j k) →
    (∀ i ∈ S, ∀ j ∈ S, (∑ k ∈ S, (p i j k + p k i j + p j k i)) ≤ A i j) →
    ∀ s : ℕ → ℝ, (∀ i ∈ S, |s i| = 1) →
    2 * (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, p i j k) ≤
    ∑ i ∈ S, ∑ j ∈ S, A i j * (1 + s i * s j)) := by
  classical
  intro S A p hp hc s hs
  let w := fun i j => 1 + s i * s j
  have sign (i : ℕ) (hi : i ∈ S) : s i = 1 ∨ s i = -1 := by
    rcases abs_cases (s i) with h | h <;> rw [hs i hi] at h <;> first | exact Or.inl h.1.symm | exact Or.inr (by linarith [h.1])
  have rot (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, f i j k) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, f k i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, p i j k * (w i j + w j k + w k i) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        Finset.sum_le_sum fun k hk => ?_
      rw [mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ (hp i hi j hj k hk)
      unfold w
      rcases sign i hi with h | h <;> rcases sign j hj with h' | h' <;>
        rcases sign k hk with h'' | h'' <;> norm_num [h,h',h'']
    _ = ∑ i ∈ S, ∑ j ∈ S, (∑ k ∈ S, (p i j k + p k i j + p j k i)) * w i j := by
      simp only [Finset.sum_mul, add_mul, mul_add, Finset.sum_add_distrib]
      rw [rot (fun i j k => p i j k * w j k), rot (fun i j k => p j k i * w i j)]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hc i hi j hj) ?_
      unfold w
      rcases sign i hi with h | h <;> rcases sign j hj with h' | h' <;> norm_num [h,h']

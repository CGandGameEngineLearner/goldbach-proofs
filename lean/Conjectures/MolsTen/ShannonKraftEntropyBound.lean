import Mathlib



theorem Conjectures.MolsTen.ShannonKraftEntropyBound : (∀ (n : ℕ) (p : Fin n → ℝ) (l : Fin n → ℕ), (∀ i, 0 < p i) → ∑ i, p i = 1 → ∑ i, (1 / 2 : ℝ) ^ (l i) ≤ 1 → -∑ i, p i * Real.log (p i) ≤ Real.log 2 * ∑ i, p i * (l i : ℝ)) := by
  intro n p l hp norm mass
  have point (i : Fin n) :
      -(p i * Real.log (p i)) ≤ Real.log 2 * (p i * (l i : ℝ)) +
        ((1/2 : ℝ)^l i - p i) := by
    have hi := hp i
    have h := Real.log_le_sub_one_of_pos (show 0 < (1/2 : ℝ)^l i / p i by positivity)
    rw [Real.log_div (by positivity) hi.ne', Real.log_pow,
      Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
    have a := mul_le_mul_of_nonneg_right h hi.le
    rw [sub_mul _ 1, div_mul_cancel₀ _ hi.ne'] at a
    linarith only [a]
  have le := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, norm] at le
  exact le.trans (add_le_of_nonpos_right (sub_nonpos.mpr mass))

import Mathlib

theorem Conjectures.GeneralizedRamanujan.RayAvoidance : (by
  classical
  exact ∀ (s : Finset ℕ) (a b : ℕ → ℝ) (d : ℕ), 0 < d → (∀ i ∈ s, b i ≠ 0) → ∀ N : ℕ, ∃ m : ℕ, N < m ∧ d ∣ m ∧ ∀ i ∈ s, (m : ℝ) * a i + b i ≠ 0) := by
  intro s a b d hd hb N
  obtain ⟨t,ht⟩ := exists_nat_gt (∑ i ∈ s, |b i / a i|)
  let m := d * (N+t+1)
  have hm : N+t+1 ≤ m := Nat.le_mul_of_pos_left _ hd
  refine ⟨m, by omega, dvd_mul_right _ _, ?_⟩
  intro i hi hz
  have ha : a i ≠ 0 := by
    intro he
    rw [he, mul_zero, zero_add] at hz
    exact hb i hi hz
  have hdiv : b i / a i = -(m:ℝ) := (div_eq_iff ha).mpr (by linarith)
  have hu : |b i / a i| ≤ ∑ j ∈ s, |b j / a j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (b j / a j)) hi
  rw [hdiv, abs_neg, Nat.abs_cast] at hu
  have hmt : (m:ℝ) < t := hu.trans_lt ht
  exact (show t ≤ m by omega).not_gt (by exact_mod_cast hmt)

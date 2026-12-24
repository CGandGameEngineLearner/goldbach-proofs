import Mathlib

theorem Conjectures.Goldbach.PowTwoGoldbachMomentCriterion : (by
  classical
  exact let G := fun n : ℕ => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2^n; ∀ (w : ℕ → ℝ) (k N : ℕ), 0 < k → (∀ n, w n ≠ 0 → G n) → (∀ X : ℕ, N ≤ X → (0 < ∑ i ∈ Finset.Icc 2 X, w i) ∧ (X : ℝ) * (∑ i ∈ Finset.Icc 2 X, (w i)^2) ≤ (k : ℝ) * (∑ i ∈ Finset.Icc 2 X, w i)^2) → ∀ X : ℕ, N ≤ X → X ≤ k * ((Finset.Icc 2 X).filter G).card) := by
  classical
  intro G w k N _hk hsupp hcond X hX
  let S : Finset ℕ := (Finset.Icc 2 X).filter G
  have hsum1 : ∑ i ∈ S, w i = ∑ i ∈ Finset.Icc 2 X, w i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    by_contra hw
    exact hni (Finset.mem_filter.mpr ⟨hi, hsupp i hw⟩)
  have hsum2 : ∑ i ∈ S, (w i)^2 = ∑ i ∈ Finset.Icc 2 X, (w i)^2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    by_contra hw
    have hwi : w i ≠ 0 := by
      intro h0
      simp [h0] at hw
    exact hni (Finset.mem_filter.mpr ⟨hi, hsupp i hwi⟩)
  have ⟨hpos, hineq⟩ := hcond X hX
  rw [← hsum1] at hpos hineq
  rw [← hsum2] at hineq
  have hcs : (∑ i ∈ S, w i)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, (w i)^2 := by
    have hnonneg : 0 ≤ ∑ i ∈ S, ((S.card : ℝ) * w i - ∑ j ∈ S, w j)^2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hexpand : ∑ i ∈ S, ((S.card : ℝ) * w i - ∑ j ∈ S, w j)^2 =
        (S.card : ℝ)^2 * (∑ i ∈ S, (w i)^2) - (S.card : ℝ) * (∑ i ∈ S, w i)^2 := by
      have h1 : ∀ i, ((S.card : ℝ) * w i - ∑ j ∈ S, w j)^2 =
          (S.card : ℝ)^2 * (w i)^2 - (2 * (S.card : ℝ) * ∑ j ∈ S, w j) * w i + (∑ j ∈ S, w j)^2 :=
        fun i => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
      rcases Nat.eq_zero_or_pos S.card with hcz | hcp
      · exfalso
        have hSempty : S = ∅ := Finset.card_eq_zero.mp hcz
        rw [hSempty, Finset.sum_empty] at hpos
        exact lt_irrefl 0 hpos
      · exact Nat.cast_pos.mpr hcp
    nlinarith
  have hsq_pos : 0 < ∑ i ∈ S, (w i)^2 := by
    have hnonneg : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hpsq : 0 < (∑ i ∈ S, w i)^2 := sq_pos_of_pos hpos
    nlinarith
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hreal : (X : ℝ) ≤ (k : ℝ) * (S.card : ℝ) := by
    nlinarith
  exact_mod_cast hreal

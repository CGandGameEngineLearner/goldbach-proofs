import Mathlib

theorem Conjectures.MolsTen.LovaszThetaCertificateBound : ∀ (n d : ℕ) (u : Fin n → Fin d → ℝ) (c : Fin d → ℝ) (S : Finset (Fin n)) (t : ℝ), (∀ i ∈ S, ∑ j, c j * u i j = t) → (∀ i ∈ S, ∀ k ∈ S, ∑ j, u i j * u k j = if i = k then 1 else 0) → (S.card : ℝ) * t ^ 2 ≤ ∑ j, (c j) ^ 2 := by
  intro n d u c S t hc horth
  have hmid : ∑ j, c j * (∑ i ∈ S, u i j) = (S.card : ℝ) * t := by
    calc ∑ j, c j * (∑ i ∈ S, u i j)
        = ∑ j, ∑ i ∈ S, c j * u i j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
      _ = ∑ i ∈ S, ∑ j, c j * u i j := Finset.sum_comm
      _ = ∑ i ∈ S, t := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hc i hi
      _ = (S.card : ℝ) * t := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hlast : ∑ j, (∑ i ∈ S, u i j) ^ 2 = (S.card : ℝ) := by
    calc ∑ j, (∑ i ∈ S, u i j) ^ 2
        = ∑ j, ∑ i ∈ S, ∑ k ∈ S, u i j * u k j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ i ∈ S, ∑ j, ∑ k ∈ S, u i j * u k j := Finset.sum_comm
      _ = ∑ i ∈ S, ∑ k ∈ S, ∑ j, u i j * u k j := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
      _ = ∑ i ∈ S, ∑ k ∈ S, (if i = k then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro k hk
          exact horth i hi k hk
      _ = ∑ i ∈ S, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_ite_eq S i (fun _ => (1 : ℝ))]
          simp [hi]
      _ = (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hexp : ∑ j, (c j - t * ∑ i ∈ S, u i j) ^ 2
      = (∑ j, (c j) ^ 2) - (S.card : ℝ) * t ^ 2 := by
    calc ∑ j, (c j - t * ∑ i ∈ S, u i j) ^ 2
        = ∑ j, ((c j) ^ 2 - 2 * t * (c j * ∑ i ∈ S, u i j)
            + t ^ 2 * (∑ i ∈ S, u i j) ^ 2) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (∑ j, (c j) ^ 2) - 2 * t * (∑ j, c j * ∑ i ∈ S, u i j)
            + t ^ 2 * (∑ j, (∑ i ∈ S, u i j) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ j, (c j) ^ 2) - (S.card : ℝ) * t ^ 2 := by
          rw [hmid, hlast]
          ring
  have hnonneg : 0 ≤ ∑ j, (c j - t * ∑ i ∈ S, u i j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hexp] at hnonneg
  linarith

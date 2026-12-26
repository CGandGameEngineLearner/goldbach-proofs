import Mathlib

theorem Conjectures.MolsTen.CompressedSensingNullspaceRecovery : ∀ (n m : ℕ) (A : Fin m → Fin n → ℝ) (x xh : Fin n → ℝ) (S : Finset (Fin n)) (rho : ℝ), 0 ≤ rho → rho < 1 → (∀ i ∉ S, x i = 0) → (∀ k, ∑ i, A k i * xh i = ∑ i, A k i * x i) → (∀ h : Fin n → ℝ, (∀ k, ∑ i, A k i * h i = 0) → ∑ i ∈ S, |h i| ≤ rho * ∑ i ∈ Sᶜ, |h i|) → ∑ i, |xh i| ≤ ∑ i, |x i| → xh = x := by
  intro n m A x xh S rho hrho hrho1 hxsupp hmeas hnsp hmin
  set h : Fin n → ℝ := fun i => xh i - x i with hh
  have hkernel : ∀ k, ∑ i, A k i * h i = 0 := by
    intro k
    have hexp : ∑ i, A k i * h i
        = (∑ i, A k i * xh i) - ∑ i, A k i * x i := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hexp, hmeas k, sub_self]
  have hnsp_h := hnsp h hkernel
  have hsplit_xh : ∑ i, |xh i|
      = (∑ i ∈ S, |xh i|) + ∑ i ∈ Sᶜ, |h i| := by
    rw [← Finset.sum_add_sum_compl S (fun i => |xh i|)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hiS : i ∉ S := Finset.mem_compl.mp hi
    have : h i = xh i := by simp [hh, hxsupp i hiS]
    rw [this]
  have hsplit_x : ∑ i, |x i| = ∑ i ∈ S, |x i| := by
    rw [← Finset.sum_add_sum_compl S (fun i => |x i|)]
    have hzero : ∑ i ∈ Sᶜ, |x i| = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hiS : i ∉ S := Finset.mem_compl.mp hi
      rw [hxsupp i hiS]
      simp
    rw [hzero, add_zero]
  have htri : ∑ i ∈ S, |x i|
      ≤ (∑ i ∈ S, |xh i|) + ∑ i ∈ S, |h i| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have heq : x i = xh i - h i := by simp [hh]
    calc |x i| = |xh i - h i| := by rw [heq]
      _ ≤ |xh i| + |h i| := abs_sub _ _
  have hb_nonneg : 0 ≤ ∑ i ∈ Sᶜ, |h i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hd_nonneg : 0 ≤ ∑ i ∈ S, |h i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [hsplit_xh, hsplit_x] at hmin
  have hb_zero : ∑ i ∈ Sᶜ, |h i| = 0 := by
    nlinarith [hmin, htri, hnsp_h, hb_nonneg, hd_nonneg, hrho, hrho1]
  have hd_zero : ∑ i ∈ S, |h i| = 0 := by
    rw [hb_zero, mul_zero] at hnsp_h
    linarith
  funext i
  have hi_zero : h i = 0 := by
    by_cases hiS : i ∈ S
    · have hle : |h i| ≤ ∑ j ∈ S, |h j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (h j)) hiS
      rw [hd_zero] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    · have hiC : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
      have hle : |h i| ≤ ∑ j ∈ Sᶜ, |h j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (h j)) hiC
      rw [hb_zero] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have : xh i - x i = 0 := hi_zero
  linarith

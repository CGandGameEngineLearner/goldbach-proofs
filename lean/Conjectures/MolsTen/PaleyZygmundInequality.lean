import Mathlib

theorem Conjectures.MolsTen.PaleyZygmundInequality : ∀ (n : ℕ) (p x : Fin n → ℝ) (θ : ℝ), 0 ≤ θ → θ < 1 → (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ x i) → ∑ i, p i = 1 → ((1 - θ) * ∑ i, p i * x i) ^ 2 ≤ (∑ i ∈ Finset.univ.filter (fun i => θ * ∑ j, p j * x j < x i), p i) * ∑ i, p i * x i ^ 2 := by
  intro n p x θ hθ0 hθ1 hp hx hpsum
  set μ := ∑ i, p i * x i with hμdef
  set S := Finset.univ.filter (fun i => θ * μ < x i) with hSdef
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hx i)
  have htail : (1 - θ) * μ ≤ ∑ i ∈ S, p i * x i := by
    have hsplit : μ = (∑ i ∈ S, p i * x i) + ∑ i ∈ Sᶜ, p i * x i := by
      rw [hμdef, ← Finset.sum_add_sum_compl S (fun i => p i * x i)]
    clear_value μ
    have hcompl : ∑ i ∈ Sᶜ, p i * x i ≤ θ * μ := by
      calc ∑ i ∈ Sᶜ, p i * x i ≤ ∑ i ∈ Sᶜ, p i * (θ * μ) := by
            apply Finset.sum_le_sum
            intro i hi
            have hiS : i ∉ S := Finset.mem_compl.mp hi
            have hxi : x i ≤ θ * μ := by
              by_contra hcon
              push_neg at hcon
              exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcon⟩)
            exact mul_le_mul_of_nonneg_left hxi (hp i)
        _ = (θ * μ) * ∑ i ∈ Sᶜ, p i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ θ * μ := by
            have hle : ∑ i ∈ Sᶜ, p i ≤ 1 := by
              rw [← hpsum]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun i _ _ => hp i
            nlinarith [mul_nonneg hθ0 hμ, hle,
              mul_le_mul_of_nonneg_left hle (mul_nonneg hθ0 hμ)]
    linarith [hsplit ▸ hcompl]
  have hcs : (∑ i ∈ S, p i * x i) ^ 2 ≤ (∑ i ∈ S, p i) * ∑ i ∈ S, p i * x i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (p i))
      (fun i => Real.sqrt (p i) * x i)
    have e1 : ∀ i, Real.sqrt (p i) * (Real.sqrt (p i) * x i) = p i * x i := by
      intro i
      rw [← mul_assoc, Real.mul_self_sqrt (hp i)]
    have e2 : ∀ i, (Real.sqrt (p i)) ^ 2 = p i := fun i => Real.sq_sqrt (hp i)
    have e3 : ∀ i, (Real.sqrt (p i) * x i) ^ 2 = p i * x i ^ 2 := by
      intro i
      rw [mul_pow, Real.sq_sqrt (hp i)]
    simpa only [e1, e2, e3] using h
  have hsub : ∑ i ∈ S, p i * x i ^ 2 ≤ ∑ i, p i * x i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => mul_nonneg (hp i) (sq_nonneg (x i))
  have hP : 0 ≤ ∑ i ∈ S, p i := Finset.sum_nonneg fun i _ => hp i
  have hsq : ((1 - θ) * μ) ^ 2 ≤ (∑ i ∈ S, p i * x i) ^ 2 := by
    apply pow_le_pow_left₀ _ htail
    exact mul_nonneg (by linarith) hμ
  calc ((1 - θ) * μ) ^ 2 ≤ (∑ i ∈ S, p i) * ∑ i ∈ S, p i * x i ^ 2 :=
        le_trans hsq hcs
    _ ≤ (∑ i ∈ S, p i) * ∑ i, p i * x i ^ 2 :=
        mul_le_mul_of_nonneg_left hsub hP

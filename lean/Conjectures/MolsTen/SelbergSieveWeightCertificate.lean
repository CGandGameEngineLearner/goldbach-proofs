import Mathlib

theorem Conjectures.MolsTen.SelbergSieveWeightCertificate : ∀ (A D : Finset ℕ) (lam : ℕ → ℝ), (∀ a ∈ A, 1 ≤ (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2) → (A.card : ℝ) ≤ ∑ d ∈ D, ∑ e ∈ D, lam d * lam e * ((A.filter (fun a => d ∣ a ∧ e ∣ a)).card : ℝ) := by
  intro A D lam hcert
  have hexpand : ∀ a : ℕ, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2
      = ∑ d ∈ D, ∑ e ∈ D, (if d ∣ a ∧ e ∣ a then lam d * lam e else 0) := by
    intro a
    calc (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2
        = ∑ d ∈ D.filter (fun d => d ∣ a), ∑ e ∈ D.filter (fun e => e ∣ a), lam d * lam e := by
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ d ∈ D, ∑ e ∈ D, (if d ∣ a ∧ e ∣ a then lam d * lam e else 0) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d _
          rw [Finset.sum_filter]
          by_cases hd : d ∣ a
          · rw [if_pos hd]
            apply Finset.sum_congr rfl
            intro e _
            by_cases he : e ∣ a
            · rw [if_pos he, if_pos ⟨hd, he⟩]
            · rw [if_neg he, if_neg (fun h => he h.2)]
          · rw [if_neg hd]
            symm
            apply Finset.sum_eq_zero
            intro e _
            rw [if_neg (fun h => hd h.1)]
  have hswap : ∑ a ∈ A, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2
      = ∑ d ∈ D, ∑ e ∈ D, lam d * lam e * ((A.filter (fun a => d ∣ a ∧ e ∣ a)).card : ℝ) := by
    calc ∑ a ∈ A, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2
        = ∑ a ∈ A, ∑ d ∈ D, ∑ e ∈ D, (if d ∣ a ∧ e ∣ a then lam d * lam e else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          exact hexpand a
      _ = ∑ d ∈ D, ∑ a ∈ A, ∑ e ∈ D, (if d ∣ a ∧ e ∣ a then lam d * lam e else 0) :=
          Finset.sum_comm
      _ = ∑ d ∈ D, ∑ e ∈ D, ∑ a ∈ A, (if d ∣ a ∧ e ∣ a then lam d * lam e else 0) := by
          apply Finset.sum_congr rfl
          intro d _
          exact Finset.sum_comm
      _ = ∑ d ∈ D, ∑ e ∈ D, lam d * lam e * ((A.filter (fun a => d ∣ a ∧ e ∣ a)).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro d _
          apply Finset.sum_congr rfl
          intro e _
          rw [← Finset.sum_filter]
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  calc (A.card : ℝ) = ∑ a ∈ A, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ A, (∑ d ∈ D.filter (fun d => d ∣ a), lam d) ^ 2 := by
        apply Finset.sum_le_sum
        intro a ha
        exact hcert a ha
    _ = ∑ d ∈ D, ∑ e ∈ D, lam d * lam e * ((A.filter (fun a => d ∣ a ∧ e ∣ a)).card : ℝ) :=
        hswap

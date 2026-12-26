import Mathlib

theorem Conjectures.MolsTen.GreedyApproximationRecurrenceBound : ∀ (K : ℕ) (F : ℕ → ℝ) (OPT : ℝ), 0 < K → F 0 = 0 → (∀ k < K, (OPT - F k) / K ≤ F (k + 1) - F k) → (1 - (1 - 1 / (K : ℝ)) ^ K) * OPT ≤ F K := by
  intro K F OPT hK hF0 hstep
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hfactor : 0 ≤ 1 - 1 / (K : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity : (0 : ℝ) < K)]
    exact hK1
  have key : ∀ k ≤ K, OPT - F k ≤ (1 - 1 / (K : ℝ)) ^ k * OPT := by
    intro k
    induction k with
    | zero => intro _; simp [hF0]
    | succ k ih =>
      intro hk
      have hkK : k < K := by omega
      have ih' := ih (by omega)
      have h1 : OPT - F (k + 1) ≤ (1 - 1 / (K : ℝ)) * (OPT - F k) := by
        have hs := hstep k hkK
        have hKne : (K : ℝ) ≠ 0 := by positivity
        field_simp at hs ⊢
        nlinarith [hs]
      calc OPT - F (k + 1) ≤ (1 - 1 / (K : ℝ)) * (OPT - F k) := h1
        _ ≤ (1 - 1 / (K : ℝ)) * ((1 - 1 / (K : ℝ)) ^ k * OPT) :=
            mul_le_mul_of_nonneg_left ih' hfactor
        _ = (1 - 1 / (K : ℝ)) ^ (k + 1) * OPT := by rw [pow_succ]; ring
  have h := key K le_rfl
  linarith [h]

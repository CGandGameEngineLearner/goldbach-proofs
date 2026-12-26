import Mathlib

theorem Conjectures.MolsTen.OnlineGradientDescentRegret : ∀ (d T : ℕ) (w : ℕ → Fin d → ℝ) (g : ℕ → Fin d → ℝ) (u : Fin d → ℝ) (η : ℝ), 0 < η → (∀ t, t < T → ∀ j, w (t + 1) j = w t j - η * g t j) → (∑ t ∈ Finset.range T, ∑ j, g t j * (w t j - u j)) ≤ (∑ j, (w 0 j - u j) ^ 2) / (2 * η) + η / 2 * ∑ t ∈ Finset.range T, ∑ j, (g t j) ^ 2 := by
  intro d T w g u η hη hstep
  have hstep_id : ∀ t : ℕ, t < T →
      ∑ j, g t j * (w t j - u j)
        = ((∑ j, (w t j - u j) ^ 2) - ∑ j, (w (t + 1) j - u j) ^ 2) / (2 * η)
          + η / 2 * ∑ j, (g t j) ^ 2 := by
    intro t ht
    have hid : ∑ j, (w (t + 1) j - u j) ^ 2
        = ((∑ j, (w t j - u j) ^ 2) + η ^ 2 * ∑ j, (g t j) ^ 2)
          - 2 * η * ∑ j, g t j * (w t j - u j) := by
      rw [Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hstep t ht j]; ring
    have hη2 : (2 : ℝ) * η ≠ 0 := by positivity
    field_simp
    linarith [hid]
  have key : ∀ k : ℕ, k ≤ T →
      (∑ t ∈ Finset.range k, ∑ j, g t j * (w t j - u j))
        ≤ ((∑ j, (w 0 j - u j) ^ 2) - ∑ j, (w k j - u j) ^ 2) / (2 * η)
          + η / 2 * ∑ t ∈ Finset.range k, ∑ j, (g t j) ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hkT : k < T := hk
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hstep_id k hkT]
      have hih := ih (Nat.le_of_succ_le hk)
      have hη2 : (0 : ℝ) < 2 * η := by linarith
      have hdiv : ((∑ j, (w 0 j - u j) ^ 2) - ∑ j, (w k j - u j) ^ 2) / (2 * η)
          + ((∑ j, (w k j - u j) ^ 2) - ∑ j, (w (k + 1) j - u j) ^ 2) / (2 * η)
          = ((∑ j, (w 0 j - u j) ^ 2) - ∑ j, (w (k + 1) j - u j) ^ 2) / (2 * η) := by
        rw [← add_div]; congr 1; ring
      linarith [hih, hdiv]
  have hmain := key T le_rfl
  have hdist : (0 : ℝ) ≤ ∑ j, (w T j - u j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hη2 : (0 : ℝ) < 2 * η := by linarith
  have hle : ((∑ j, (w 0 j - u j) ^ 2) - ∑ j, (w T j - u j) ^ 2) / (2 * η)
      ≤ (∑ j, (w 0 j - u j) ^ 2) / (2 * η) := by
    rw [div_le_iff₀ hη2, div_mul_cancel₀ _ hη2.ne']
    linarith
  linarith [hmain, hle]

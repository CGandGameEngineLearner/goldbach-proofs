import Mathlib

theorem Conjectures.MolsTen.PerceptronNovikoffBound : ∀ (d T : ℕ) (x : Fin T → Fin d → ℝ) (s : Fin T → ℝ) (u : Fin d → ℝ) (w : ℕ → Fin d → ℝ) (γ R : ℝ), 0 < γ → (∑ j, u j ^ 2 = 1) → (∀ t, s t ^ 2 = 1) → (∀ t, γ ≤ s t * ∑ j, u j * x t j) → (∀ t, ∑ j, (x t j) ^ 2 ≤ R ^ 2) → w 0 = 0 → (∀ (t : Fin T) (j : Fin d), w (t.val + 1) j = w t.val j + s t * x t j) → (∀ t, s t * ∑ j, w t.val j * x t j ≤ 0) → (T : ℝ) * γ ^ 2 ≤ R ^ 2 := by
  intro d T x s u w γ R hγ hu hsign hmargin hxbound hw0 hstep hmistake
  have key : ∀ k : ℕ, k ≤ T → (k : ℝ) * γ ≤ ∑ j, u j * w k j ∧
      ∑ j, (w k j) ^ 2 ≤ (k : ℝ) * R ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hw0]
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
      have hkT : k < T := hk
      set t : Fin T := ⟨k, hkT⟩ with ht
      have hst : ∀ j, w (k + 1) j = w k j + s t * x t j := fun j => hstep t j
      constructor
      · have hexp : ∑ j, u j * w (k + 1) j
            = (∑ j, u j * w k j) + s t * ∑ j, u j * x t j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [hst j]; ring
        rw [hexp]
        have hm := hmargin t
        push_cast
        linarith
      · have hexp : ∑ j, (w (k + 1) j) ^ 2
            = (∑ j, (w k j) ^ 2) + 2 * (s t * ∑ j, w k j * x t j)
              + ∑ j, (x t j) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [hst j]
          have hs := hsign t
          nlinarith [hs]
        rw [hexp]
        have hmist := hmistake t
        have hxb := hxbound t
        push_cast
        linarith
  obtain ⟨hA, hB⟩ := key T le_rfl
  by_cases hT : T = 0
  · subst hT
    simp [sq_nonneg]
  · have hTpos : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero hT
    have hcauchy : (∑ j, u j * w T j) ^ 2
        ≤ (∑ j, u j ^ 2) * ∑ j, (w T j) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (w T)
    rw [hu, one_mul] at hcauchy
    have hTγ : (0 : ℝ) ≤ (T : ℝ) * γ := mul_nonneg hTpos.le hγ.le
    have hsq : ((T : ℝ) * γ) ^ 2 ≤ (∑ j, u j * w T j) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hA)
        (show (0 : ℝ) ≤ (∑ j, u j * w T j) + (T : ℝ) * γ by linarith)]
    have hmain : (T : ℝ) ^ 2 * γ ^ 2 ≤ (T : ℝ) * R ^ 2 := by
      nlinarith [hsq, hcauchy, hB]
    apply le_of_mul_le_mul_left _ hTpos
    calc (T : ℝ) * ((T : ℝ) * γ ^ 2) = (T : ℝ) ^ 2 * γ ^ 2 := by ring
      _ ≤ (T : ℝ) * R ^ 2 := hmain

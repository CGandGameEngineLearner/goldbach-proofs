import Mathlib

theorem Conjectures.MolsTen.OddOrderAbelianOrthogonalMate : ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → ∃ Y : G → G → G, (∀ r c₁ c₂ : G, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : G, Y r₁ c = Y r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂ : G, r₁ + c₁ = r₂ + c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) := by
  intro G _ _ hodd
  have hdouble : ∀ r₁ r₂ : G, r₁ + r₁ = r₂ + r₂ → r₁ = r₂ := by
    intro r₁ r₂ h
    have hd : (r₁ - r₂) + (r₁ - r₂) = 0 := by
      calc (r₁ - r₂) + (r₁ - r₂) = (r₁ + r₁) - (r₂ + r₂) := by abel
      _ = 0 := sub_eq_zero.mpr h
    obtain ⟨k, hk⟩ := hodd
    have hk' : Fintype.card G = k * 2 + 1 := by omega
    have hc : Fintype.card G • (r₁ - r₂) = 0 := card_nsmul_eq_zero
    rw [hk', add_nsmul, mul_nsmul, two_nsmul, one_nsmul] at hc
    have hkd : k • (r₁ - r₂) + k • (r₁ - r₂) = 0 := by
      rw [← nsmul_add, hd, nsmul_zero]
    rw [hkd, zero_add] at hc
    exact sub_eq_zero.mp hc
  refine ⟨fun r c => (r + r) + c, ?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    exact add_left_cancel h
  · intro r₁ r₂ c h
    exact hdouble r₁ r₂ (add_right_cancel h)
  · intro r₁ c₁ r₂ c₂ hX hY
    change (r₁ + r₁) + c₁ = (r₂ + r₂) + c₂ at hY
    have hr : r₁ = r₂ := by
      calc r₁ = ((r₁ + r₁) + c₁) - (r₁ + c₁) := by abel
      _ = ((r₂ + r₂) + c₂) - (r₂ + c₂) := by rw [hY, hX]
      _ = r₂ := by abel
    refine ⟨hr, ?_⟩
    rw [hr] at hX
    exact add_left_cancel hX

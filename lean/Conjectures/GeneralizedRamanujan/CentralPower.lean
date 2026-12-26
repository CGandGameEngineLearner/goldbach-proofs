import Mathlib

theorem Conjectures.GeneralizedRamanujan.CentralPower : (by
  classical
  exact ∀ (G : Type) [Group G] (H : Type) [Group H] (p : G →* H) (r n : ℕ) (ρ : G →* Matrix (Fin r) (Fin r) ℂ), 0 < n → (∀ k ∈ p.ker, ∃ z : ℂ, z^n=1 ∧ ρ k=z • (1 : Matrix (Fin r) (Fin r) ℂ)) → ∀ x y, p x=p y → ∀ i j, (ρ x i j)^n=(ρ y i j)^n) := by
  intro G _ H _ p r n ρ hn h x y hxy i j
  obtain ⟨z,hz,he⟩ := h (x * y⁻¹) (by simp [MonoidHom.mem_ker,hxy])
  have ht : ρ x = z • ρ y := by
    calc
      _ = ρ (x * y⁻¹) * ρ y := by rw [← map_mul, inv_mul_cancel_right]
      _ = _ := by rw [he, smul_mul_assoc, one_mul]
  rw [ht, Matrix.smul_apply, smul_eq_mul, mul_pow, hz, one_mul]

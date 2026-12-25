import Mathlib

theorem Conjectures.MolsTen.SquaringBijectiveNoInvolution : ∀ (G : Type) [CommGroup G] [Fintype G], (∀ x : G, x * x = 1 → x = 1) → Function.Bijective (fun x : G => x * x) := by
  intro G _ _ hno
  have hinj : Function.Injective (fun x : G => x * x) := by
    intro x y hxy
    simp only at hxy
    have h1 : (x * y⁻¹) * (x * y⁻¹) = 1 := by
      have h2 : (x * y⁻¹) * (x * y⁻¹) = (x * x) * (y * y)⁻¹ := by
        rw [mul_inv_rev, mul_mul_mul_comm]
      rw [h2, hxy, mul_inv_cancel]
    have h3 : x * y⁻¹ = 1 := hno _ h1
    calc x = (x * y⁻¹) * y := by group
      _ = y := by rw [h3, one_mul]
  exact Finite.injective_iff_bijective.mp hinj

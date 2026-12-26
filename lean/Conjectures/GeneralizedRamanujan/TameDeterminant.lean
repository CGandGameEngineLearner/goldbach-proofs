import Mathlib

theorem Conjectures.GeneralizedRamanujan.TameDeterminant : (by
  classical
  exact ∀ (G : Type) [Group G] (A : Type) [CommGroup A] (χ : G →* A) (F t : G) (q : ℕ), 1 < q → F*t*F⁻¹=t^q → (χ t)^(q-1)=1) := by
  intro G _ A _ χ F t q h he
  have hh := congrArg χ he
  rw [map_mul, map_mul, map_inv, map_pow, mul_comm (χ F), mul_assoc, mul_inv_cancel, mul_one] at hh
  apply mul_right_cancel (b := χ t)
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  exact hh.symm

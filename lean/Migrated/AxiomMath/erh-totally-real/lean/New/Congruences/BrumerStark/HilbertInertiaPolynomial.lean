import New.Congruences.BrumerStark.OrdinaryHilbertAttachment

/-! # Inertial characteristic polynomials of an ordinary Hilbert representation -/

open Matrix Polynomial

namespace ERH.DKRibet

/-- In the basis of an ordinary quotient the other diagonal character is forced by the
determinant. The polynomial is computed in the original basis. -/
theorem diagonal_and_charpoly_of_quotient {K : Type*} [Field K] (M R : GL (Fin 2) K)
    (δ : Kˣ) (h₁₀ : (M⁻¹ * R * M).val 1 0 = 0) (h₁₁ : (M⁻¹ * R * M).val 1 1 = δ) :
    (M⁻¹ * R * M).val 0 0 = R.val.det / δ ∧
      R.val.charpoly = (X - C (R.val.det / δ)) * (X - C (δ : K)) := by
  let D := M⁻¹ * R * M
  have hdet : D.val.det = R.val.det := by
    have h : GeneralLinearGroup.det D = GeneralLinearGroup.det R := by
      simp [D, map_mul, mul_comm]
    exact congrArg Units.val h
  have h₀₀ : D.val 0 0 = R.val.det / δ := by
    apply (eq_div_iff δ.ne_zero).2
    rw [← hdet, Matrix.det_fin_two, h₁₀, h₁₁, mul_zero, sub_zero]
  refine ⟨h₀₀, ?_⟩
  have hpoly : D.val.charpoly = R.val.charpoly := by
    change (M⁻¹ * R * M).val.charpoly = _
    rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj']
  have htri : ∀ i j : Fin 2, j < i → D.val i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h₁₀ | exact absurd hij (by decide)
  rw [← hpoly, Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_two, h₀₀, h₁₁]

/-- Restrict to inertia where the quotient is unramified. Passing to powers kills the
finite-order nebentype. The geometric dual reads the inverse of this arithmetic inertia
action, giving the weights required by the Hilbert irreducibility theorem. -/
theorem charpoly_inv_pow_of_ordinary_inertia {G K : Type*} [Group G] [Field K]
    {ρ : G →* GL (Fin 2) K} {ψ ε : G →* Kˣ} {n e : ℕ} (hψ : ψ ^ e = 1)
    (hdet : ∀ g, (ρ g).val.det = ((ψ g * ε g ^ n : Kˣ) : K))
    {I : Subgroup G} (M : GL (Fin 2) K)
    (hI : ∀ g ∈ I, (M⁻¹ * ρ g * M).val 1 0 = 0 ∧ (M⁻¹ * ρ g * M).val 1 1 = 1)
    (t : G) (ht : t ∈ I) :
    (ρ ((t ^ e)⁻¹)).val.charpoly =
      (X - C ((((ε t) ^ (-(n : ℤ))) ^ e : Kˣ) : K)) * (X - C (1 : K)) := by
  obtain ⟨h₁₀, h₁₁⟩ := hI _ (I.inv_mem (I.pow_mem ht _))
  have h := (diagonal_and_charpoly_of_quotient M (ρ ((t ^ e)⁻¹)) 1 h₁₀ h₁₁).2
  have htψ : ψ t ^ e = 1 := DFunLike.congr_fun hψ t
  have hz : ((ε t ^ e)⁻¹) ^ n = (ε t ^ (-(n : ℤ))) ^ e := by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hdet] at h
  simpa only [map_inv, map_pow, htψ, inv_one, one_mul, hz, Units.val_one,
    div_one] using h

end ERH.DKRibet

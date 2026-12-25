import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.PoonenCollisionHypersurface
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace PolynomialMapsFromAlpoge

open MvPolynomial

/-- A degree-five form for the collision-surface construction. -/
noncomputable def collisionQuintic : MvPolynomial (Fin 2) ℚ :=
  C 1 * X 0 ^ 5 + C 3 * X 1 ^ 5

theorem collisionQuintic_isHomogeneous : collisionQuintic.IsHomogeneous 5 :=
  (isHomogeneous_C_mul_X_pow 1 0 5).add (isHomogeneous_C_mul_X_pow 3 1 5)

theorem collisionQuintic_axis : collisionQuintic.eval ![1, 0] ≠ 0 := by
  simp [collisionQuintic]

private theorem collisionEquation_quintic :
    collisionEquation collisionQuintic =
      (C 1 * X (Sum.inl 0) ^ 5 + C 3 * X (Sum.inl 1) ^ 5) -
      (C 1 * X (Sum.inr 0) ^ 5 + C 3 * X (Sum.inr 1) ^ 5) := by
  simp only [collisionEquation, collisionQuintic, map_add, map_mul, map_pow, rename_C, rename_X]

private theorem eval₂_pderiv_scaled_power {ι K : Type*} [DecidableEq ι] [Field K] [CharZero K]
    (z : ι → K) (c : ℚ) (i j : ι) (n : ℕ) :
    (pderiv i (C c * X j ^ n)).eval₂ (algebraMap ℚ K) z =
      if i = j then algebraMap ℚ K c * (n : K) * z i ^ (n - 1) else 0 := by
  by_cases h : i = j
  · subst j
    rw [pderiv_C_mul, pderiv_pow, pderiv_X_self]
    simp [mul_assoc]
  · have hji : j ≠ i := fun hij => h hij.symm
    rw [ite_eq_right h, pderiv_C_mul, pderiv_pow, pderiv_X_of_ne hji]
    simp

theorem eval₂_pderiv_collision_quintic {K : Type*} [Field K] [CharZero K]
    (z : Fin 2 ⊕ Fin 2 → K) (i : Fin 2 ⊕ Fin 2) :
    (pderiv i (collisionEquation collisionQuintic)).eval₂ (algebraMap ℚ K) z =
      Sum.elim ![(5 : K), 15] ![-5, -15] i * z i ^ 4 := by
  rw [collisionEquation_quintic, map_sub, map_add, map_add]
  rcases i with i | i <;> fin_cases i <;>
    norm_num [eval₂_pderiv_scaled_power] <;> ring

/-- The gradient of the collision equation is nonzero on every nonzero tuple,
including over an arbitrary characteristic-zero field extending the rationals. -/
theorem collisionQuintic_gradient_ne_zero {K : Type*} [Field K] [CharZero K]
    {z : Fin 2 ⊕ Fin 2 → K} (hz : z ≠ 0) :
    ∃ i, (pderiv i (collisionEquation collisionQuintic)).eval₂ (algebraMap ℚ K) z ≠ 0 := by
  by_contra! h
  apply hz
  funext i
  have hc : Sum.elim ![(5 : K), 15] ![-5, -15] i ≠ 0 := by
    rcases i with i | i <;> fin_cases i <;> norm_num
  have hi := h i
  rw [eval₂_pderiv_collision_quintic] at hi
  by_contra hiz
  exact (pow_ne_zero 4 hiz) ((mul_eq_zero.mp hi).resolve_left hc)

end PolynomialMapsFromAlpoge

#print axioms PolynomialMapsFromAlpoge.collisionQuintic_isHomogeneous
#print axioms PolynomialMapsFromAlpoge.collisionQuintic_axis
#print axioms PolynomialMapsFromAlpoge.eval₂_pderiv_collision_quintic
#print axioms PolynomialMapsFromAlpoge.collisionQuintic_gradient_ne_zero

import Mathlib

/-!
Task L-center-manuscripts-plane-high-birational.
Source of the statement: Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the
Rationals, Section 5. Proof written for this task. The hypothesis gives that both coordinate
functions are algebraic over the algebraically closed base field, so the field that they
generate is algebraic over it. The x coordinate of the curve is transcendental in the
function field, so this field is not the whole function field.
-/

namespace PlaneHighBirationalAux

/-- The polynomial ring in x inside the function field of a Weierstrass curve. -/
noncomputable def g0 (E : WeierstrassCurve (AlgebraicClosure ℚ)) :
    Polynomial (AlgebraicClosure ℚ) →ₐ[AlgebraicClosure ℚ] E.toAffine.FunctionField :=
  (IsScalarTower.toAlgHom (AlgebraicClosure ℚ) E.toAffine.CoordinateRing
    E.toAffine.FunctionField).comp
    (IsScalarTower.toAlgHom (AlgebraicClosure ℚ) (Polynomial (AlgebraicClosure ℚ))
      E.toAffine.CoordinateRing)

theorem g0_injective (E : WeierstrassCurve (AlgebraicClosure ℚ)) :
    Function.Injective (g0 E) := by
  intro p q hpq
  have h1 : algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
      (algebraMap (Polynomial (AlgebraicClosure ℚ)) E.toAffine.CoordinateRing p) =
      algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
      (algebraMap (Polynomial (AlgebraicClosure ℚ)) E.toAffine.CoordinateRing q) := hpq
  have h2 := IsFractionRing.injective E.toAffine.CoordinateRing E.toAffine.FunctionField h1
  exact FaithfulSMul.algebraMap_injective (Polynomial (AlgebraicClosure ℚ))
    E.toAffine.CoordinateRing h2

/-- The image of the variable is transcendental over the base field. -/
theorem not_algebraic (E : WeierstrassCurve (AlgebraicClosure ℚ)) :
    ¬ IsAlgebraic (AlgebraicClosure ℚ) (g0 E Polynomial.X) := by
  rintro ⟨p, hp0, hp⟩
  apply hp0
  apply g0_injective E
  rw [map_zero]
  have h : Polynomial.aeval (g0 E Polynomial.X) p = g0 E p := by
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply]
  rw [← h]
  exact hp

theorem main (E : WeierstrassCurve (AlgebraicClosure ℚ))
    (x y : E.toAffine.FunctionField)
    (hx : IsAlgebraic (AlgebraicClosure ℚ) x) (hy : IsAlgebraic (AlgebraicClosure ℚ) y) :
    IntermediateField.adjoin (AlgebraicClosure ℚ)
      ({x, y} : Set E.toAffine.FunctionField) ≠ ⊤ := by
  intro htop
  have halg : Algebra.IsAlgebraic (AlgebraicClosure ℚ)
      (IntermediateField.adjoin (AlgebraicClosure ℚ)
        ({x, y} : Set E.toAffine.FunctionField)) := by
    apply IntermediateField.isAlgebraic_adjoin
    intro z hz
    rcases hz with hz | hz
    · rw [hz]
      exact hx.isIntegral
    · rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hy.isIntegral
  have hmem : g0 E Polynomial.X ∈ IntermediateField.adjoin (AlgebraicClosure ℚ)
      ({x, y} : Set E.toAffine.FunctionField) := by
    rw [htop]
    exact IntermediateField.mem_top
  have h3 := halg.isAlgebraic (⟨g0 E Polynomial.X, hmem⟩ :
    IntermediateField.adjoin (AlgebraicClosure ℚ) ({x, y} : Set E.toAffine.FunctionField))
  exact not_algebraic E (IntermediateField.isAlgebraic_iff.mp h3)

end PlaneHighBirationalAux

theorem Conjectures.CenterManuscripts.PlaneHighBirational : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; ∀ l, high l → ∀ (E : WeierstrassCurve K) [E.IsElliptic] (x y : E.toAffine.FunctionField), MvPolynomial.aeval ![x,y] (poly l) = 0 → IntermediateField.adjoin K ({x,y} : Set E.toAffine.FunctionField) ≠ ⊤) := by
  intro poly Z high K l hl E inst x y hxy
  obtain ⟨_, hE⟩ := hl
  have h := hE E x y hxy
  exact PlaneHighBirationalAux.main E x y h.1 h.2

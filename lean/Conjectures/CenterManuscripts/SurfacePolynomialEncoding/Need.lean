import Mathlib

/-!
Statements for the task L-center-manuscripts-surface-polynomial-encoding
(Zhu, Cubic surfaces, Thm 2.1, th:cubic24).

* `TaskProp` : the task statement body, verbatim.
* `Thm21Full` : manuscript Thm 2.1 as literally stated, for an arbitrary r.e. set.
* `Thm21Field` : the weaker form this task needs from the core: integer polynomial
  solutions encode `W`, and over every characteristic zero field every solution has
  integer coefficients. Rings with zero divisors and domains are handled in `Transfer`.
-/

namespace SurfacePolynomialEncoding

/-- The equation `P(e,x,y,z) = 0` over `R[T]`, coefficients mapped from `Int[T]`. -/
def Enc (P : MvPolynomial (Fin 4) (Polynomial ℤ)) (R : Type) [CommRing R] (e : ℕ)
    (x y z : Polynomial R) : Prop :=
  MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom R)) ![(e : Polynomial R), x, y, z] P = 0

/-- The body of the task statement for a fixed `W` and `P`. -/
def Body (W : ℕ → Prop) (P : MvPolynomial (Fin 4) (Polynomial ℤ)) : Prop :=
  P.totalDegree = 3 ∧ ∀ (R : Type) [CommRing R] [CharZero R], let f := fun (e : ℕ) (x y z : Polynomial R) => MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom R)) ![(e : Polynomial R),x,y,z] P = 0; ∀ e : ℕ, (W e ↔ ∃ x y z : Polynomial R, f e x y z) ∧ (IsDomain R → ∀ x y z : Polynomial R, f e x y z → ∀ u ∈ ({x,y,z} : Set (Polynomial R)), ∃ h : Polynomial ℤ, Polynomial.map (Int.castRingHom R) h = u)

/-- The task statement, verbatim. -/
def TaskProp : Prop :=
  ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ P : MvPolynomial (Fin 4) (Polynomial ℤ), P.totalDegree = 3 ∧ ∀ (R : Type) [CommRing R] [CharZero R], let f := fun (e : ℕ) (x y z : Polynomial R) => MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom R)) ![(e : Polynomial R),x,y,z] P = 0; ∀ e : ℕ, (W e ↔ ∃ x y z : Polynomial R, f e x y z) ∧ (IsDomain R → ∀ x y z : Polynomial R, f e x y z → ∀ u ∈ ({x,y,z} : Set (Polynomial R)), ∃ h : Polynomial ℤ, Polynomial.map (Int.castRingHom R) h = u)

/-- Manuscript Thm 2.1 for an arbitrary r.e. set (completeness is not needed). -/
def Thm21Full : Prop := ∀ W : ℕ → Prop, REPred W → ∃ P, Body W P

/-- Field form of Thm 2.1: what this task needs from the core. -/
def Thm21Field : Prop :=
  ∀ W : ℕ → Prop, REPred W → ∃ P : MvPolynomial (Fin 4) (Polynomial ℤ), P.totalDegree = 3 ∧
    (∀ e : ℕ, W e ↔ ∃ x y z : Polynomial ℤ, Enc P ℤ e x y z) ∧
    ∀ (K : Type) [Field K] [CharZero K] (e : ℕ) (x y z : Polynomial K), Enc P K e x y z →
      ∀ u ∈ ({x, y, z} : Set (Polynomial K)), ∃ h : Polynomial ℤ, Polynomial.map (Int.castRingHom K) h = u

end SurfacePolynomialEncoding

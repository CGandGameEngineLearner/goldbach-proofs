import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U23

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.GenusOneFiniteImageTarget.
-/
theorem Conjectures.CenterManuscripts.GenusOneFiniteImageTarget : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let S := fun l => {u : ℚ × ℚ | u ∈ Z l ∧ ¬ bad l u}; let W := fun (a b : ℚ) => (⟨0,0,0,a,b⟩ : WeierstrassCurve ℚ); let q := fun l => MvPolynomial.map (Int.castRingHom ℚ) (poly l); let ev := fun l (u : ℚ × ℚ) => MvPolynomial.aeval ![u.1,u.2] (poly l); let D := ℚ × ℚ × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let good := fun l (t : D) => let a := t.1; let b := t.2.1; let r := q t.2.2.1; let s := q t.2.2.2.1; let d := q t.2.2.2.2; (W a b).IsElliptic ∧ ¬ (q l ∣ d) ∧ (∀ c : ℚ, ¬ (q l ∣ r - MvPolynomial.C c * d)) ∧ q l ∣ s^2*d - (r^3 + MvPolynomial.C a*r*d^2 + MvPolynomial.C b*d^3); ∀ l, one l → (Z l).Finite → (S l).Nonempty → ∀ t : D, good l t → Finite (W t.1 t.2.1).toAffine.Point) := by
  classical
  intro poly Z absq high K par one bad S W q _ev D good l hl hfin hS t ht
  rcases ht with ⟨_hE, hd, hnc, hwe⟩
  have hwe' : q l ∣ q t.2.2.2.1 ^ 2 * q t.2.2.2.2 ^ 3 -
      (q t.2.2.1 ^ 3 + MvPolynomial.C t.1 * q t.2.2.1 * q t.2.2.2.2 ^ 2 +
        MvPolynomial.C t.2.1 * q t.2.2.2.2 ^ 3) * q t.2.2.2.2 ^ 2 := by
    convert dvd_mul_of_dvd_left hwe (q t.2.2.2.2 ^ 2) using 1
    ring
  exact Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.finite_elliptic_of_finite_zeros
    hl t.1 t.2.1 t.2.2.1 t.2.2.2.2 t.2.2.2.1 t.2.2.2.2 hd hd hnc hwe' hfin hS

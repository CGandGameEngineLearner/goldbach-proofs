import Mathlib
import Conjectures.CenterManuscripts.SparseSingularEnumeration

/-!
Task L-center-manuscripts-plane-high-smooth-transfer.
Source of the statement: Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the
Rationals, Section 5. Proof written for this task. It uses the verified community module
Conjectures.CenterManuscripts.SparseSingularEnumeration: for a polynomial that is irreducible
over the rationals, that module gives a finite list of all singular rational points.
Steps: irreducibility over the algebraic closure gives irreducibility over the rationals
(a unit of the polynomial ring is a nonzero constant); the singular points are finite by the
module; the other points are finite by the given embedding in a finite type.
-/

namespace PlaneHighSmoothTransferAux

/-- A polynomial over the rationals that becomes a unit over the algebraic closure is a unit. -/
theorem unit_of_map (c : MvPolynomial (Fin 2) ℚ)
    (hc : IsUnit (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) c)) : IsUnit c := by
  obtain ⟨r, _, hcr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hc
  have hdeg : c.totalDegree = 0 := by
    have h1 : (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) c).totalDegree =
        c.totalDegree := by
      unfold MvPolynomial.totalDegree
      rw [MvPolynomial.support_map_of_injective c (algebraMap ℚ (AlgebraicClosure ℚ)).injective]
    rw [hcr, MvPolynomial.totalDegree_C] at h1
    exact h1.symm
  have hq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hne : c.coeff 0 ≠ 0 := by
    intro h0
    rw [hq, h0, map_zero, map_zero] at hc
    exact not_isUnit_zero hc
  rw [hq]
  exact (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mpr ⟨_, isUnit_iff_ne_zero.mpr hne, rfl⟩

/-- Irreducibility over the algebraic closure gives irreducibility over the rationals. -/
theorem irr_rat (f : MvPolynomial (Fin 2) ℤ)
    (h : Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) f)) :
    Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) := by
  have hcomp : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))
      (MvPolynomial.map (Int.castRingHom ℚ) f) =
      MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) f := by
    rw [MvPolynomial.map_map]
    congr 1
  rw [← hcomp] at h
  refine ⟨?_, ?_⟩
  · intro hu
    exact h.not_isUnit (hu.map (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))))
  · intro a b hab
    have h2 := h.isUnit_or_isUnit
      (a := MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) a)
      (b := MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) b)
      (by rw [hab, map_mul])
    rcases h2 with h3 | h3
    · exact Or.inl (unit_of_map a h3)
    · exact Or.inr (unit_of_map b h3)

end PlaneHighSmoothTransferAux

theorem Conjectures.CenterManuscripts.PlaneHighSmoothTransfer : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; ∀ l, high l → ∀ (C : Type) [Finite C], Nonempty ({u // u ∈ Z l ∧ ¬ bad l u} ↪ C) → (Z l).Finite) := by
  intro poly Z high bad l hl C _ hemb
  obtain ⟨hirr, _⟩ := hl
  have hQ := PlaneHighSmoothTransferAux.irr_rat (poly l) hirr
  have hS := Conjectures.CenterManuscripts.SparseSingularEnumeration
  obtain ⟨s, _, hspec⟩ := hS
  obtain ⟨w, _, _, hmem⟩ := hspec l hQ
  obtain ⟨e⟩ := hemb
  have hfin : Finite {u : ℚ × ℚ // u ∈ Z l ∧ ¬ bad l u} := Finite.of_injective e e.injective
  have hsm : {u : ℚ × ℚ | u ∈ Z l ∧ ¬ bad l u}.Finite := by
    have h1 := Set.finite_range (fun x : {u : ℚ × ℚ // u ∈ Z l ∧ ¬ bad l u} => (x : ℚ × ℚ))
    refine h1.subset ?_
    intro u hu
    exact ⟨⟨u, hu⟩, rfl⟩
  have hbad : {u : ℚ × ℚ | bad l u}.Finite := by
    refine (List.finite_toSet w).subset ?_
    intro u hu
    exact (hmem u).mpr hu
  refine (hsm.union hbad).subset ?_
  intro u hu
  by_cases hb : bad l u
  · exact Or.inr hb
  · exact Or.inl ⟨hu, hb⟩

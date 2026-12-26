/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.StrictlyStandardElement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.PopescuTranslatedPresentationData
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.PopescuTranslatedPresentationProperties

/-! # Translation of a strictly standard presentation

We translate a strictly standard presentation so that its generators vanish under a section
modulo `π⁴`, and lift the resulting constant Jacobian minor identity to `R`.

## Implementation details

No inverse matrix, substituted polynomials or smoothness assertion is constructed in this step.
The transpose convention for Jacobian minors leaves determinants unchanged.

## References

* [Stacks, Tag 07CR] (proof, from the choice of presentation through the constant Jacobian
  minor identity)
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u v w

namespace Algebra

open MvPolynomial

/-- Translate a strictly standard presentation so that its generators vanish under the
section modulo `π⁴`, and lift the resulting constant Jacobian minor identity to `R`. -/
theorem exists_popescu_translated_presentation
    (R : Type u) (Λ : Type v) (A : Type w)
    [CommRing R] [CommRing Λ] [CommRing A]
    [Algebra R Λ] [Algebra R A] [FinitePresentation R A]
    (π : R) (α : A →ₐ[R] Λ)
    (hstandard : IsStrictlyStandardElement (R := R) (algebraMap R A π))
    (hρ : ∃ ρ :
      (A ⧸ Ideal.span {(algebraMap R A π) ^ 4}) →ₐ[R]
        (R ⧸ Ideal.span {π ^ 4}),
      ∀ (a : A) (r : R),
        ρ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ r →
        Ideal.Quotient.mk (Ideal.span {(algebraMap R Λ π) ^ 4}) (α a) =
          Ideal.Quotient.mk (Ideal.span {(algebraMap R Λ π) ^ 4}) (algebraMap R Λ r)) :
    ∃ (n m c : ℕ) (P : Presentation R A (Fin n) (Fin m)) (hc : c ≤ min n m)
      (lam : Fin n → Λ) (a : Fin m → R) (t : R),
      (∀ i, α (P.val i) = algebraMap R Λ π ^ 4 * lam i) ∧
      (∀ j, constantCoeff (P.relation j) = π ^ 4 * a j) ∧
      (1 - π ^ 3 * t) * π ∈ Ideal.span (Set.range
        (fun I : {I : Finset (Fin n) // I.card = c} ↦
          (Matrix.submatrix
            (fun i j ↦ constantCoeff
              (pderiv i (P.relation (Fin.castLE (le_trans hc (min_le_right n m)) j))))
            (I.val.orderEmbOfFin I.property) (fun j ↦ j)).det)) ∧
      (∀ j : Fin m, c ≤ j.val →
        P.σ (algebraMap R A π) * P.relation j ∈
          Ideal.span {f | ∃ k : Fin m, k.val < c ∧ f = P.relation k} +
            (Ideal.span (Set.range P.relation)) ^ 2) := by
  classical
  obtain ⟨ρ, hcompat⟩ := hρ
  obtain ⟨n, m, c, P, hc, b, hzero, hminor, hsq⟩ :=
    exists_popescu_translated_presentation_data R A π ρ hstandard
  have hgen (i : Fin n) : ∃ l : Λ, α (P.val i) = algebraMap R Λ π ^ 4 * l := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_zero] using hcompat (P.val i) 0 (by simpa using hzero i)
  choose lam hgen using hgen
  obtain ⟨a, t, hconst, hminor⟩ :=
    exists_popescu_translated_presentation_properties R A π ρ n m c P hc b hzero hminor
  exact ⟨n, m, c, P, hc, lam, a, t, hgen, hconst, hminor, hsq⟩

end Algebra

/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FieldTheory.PBasisExtension

/-!
# Existence of a p-basis

Every field `k` of prime characteristic `p` has a p-basis over its subfield `k^p` of p-th
powers: a family `t` whose restricted monomials (exponents `< p`) form a `k^p`-basis of `k`.

## Implementation details

The p-basis is written inline in the form used by
`KaehlerDifferential.exists_basis_differentials_of_pBasis`, with base field the prime field
`ZMod p`: `k^p = (ZMod p) k^p` is `IntermediateField.adjoin (ZMod p) (Set.range (· ^ p))`.
The prime-field algebra structure is Mathlib's `ZMod.algebra`, registered locally as in
`WeilConjectures.FieldTheory.IntersectionSubfieldsDifferentials`.

## References

* Stacks Project, More on Algebra, Definition 07P1 and Lemma 07P2.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

attribute [local instance] ZMod.algebra

namespace Field

/-- Every field of prime characteristic `p` has a p-basis over its subfield
`k^p = IntermediateField.adjoin (ZMod p) (Set.range (· ^ p))` of p-th powers: a family `t` such
that the restricted monomials `∏ tᵢ ^ eᵢ` with all `eᵢ < p` form a `k^p`-basis of `k`. -/
theorem exists_p_basis (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] :
    ∃ (I : Type u) (t : I → k)
      (b : Module.Basis {E : I →₀ ℕ // ∀ i : I, E i < p}
        (IntermediateField.adjoin (ZMod p) (Set.range (fun x : k => x ^ p))) k),
      ∀ E, b E = E.val.prod (fun i e => t i ^ e) := by
  let I := Empty
  let x : I → k := fun i => i.elim
  have hx : LinearIndependent
      (IntermediateField.adjoin (ZMod p) (Set.range (fun a : k => a ^ p)))
      (fun E : {E : I →₀ ℕ // ∀ i : I, E i < p} =>
        E.val.prod (fun i e => x i ^ e)) := by
    rw [linearIndependent_iff]
    intro l hl
    apply Finsupp.ext
    intro E
    have hE : E = ⟨0, by intro i; exact i.elim⟩ := by
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      exact i.elim
    subst hE
    let z : {E : I →₀ ℕ // ∀ i : I, E i < p} :=
      ⟨0, by intro i; exact i.elim⟩
    have hlz : l = Finsupp.single z (l z) := by
      apply Finsupp.ext
      intro E
      have hEz : E = z := by
        apply Subtype.ext
        apply Finsupp.ext
        intro i
        exact i.elim
      subst E
      simp
    rw [hlz] at hl
    simpa [Finsupp.linearCombination_single] using hl
  obtain ⟨J, y, b, hb⟩ := FieldTheory.exists_pBasis_extension (k := ZMod p) (K := k)
    (p := p) x hx
  refine ⟨Empty ⊕ J, Sum.elim (fun i : Empty => i.elim) y, ?_, ?_⟩
  · exact b
  · exact hb


end Field

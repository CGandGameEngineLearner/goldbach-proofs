/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.AffinePointedNeighbourhoodCofinal
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.StrictHenselization
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.StrictHenselizationLocalStructure

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.StrictHenselizationStructuralMapExtension
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.StrictHenselization
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.StrictHenselizationExtension
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.StrictHenselizationLocal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.RingTheory.Henselian
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Morphisms.StrictHenselRegularDivisorQuotientRegularPart
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# The divisor quotient of the strict henselization is a domain

## References

* Stacks Project, Tag 00NP
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section
universe u
open CategoryTheory
namespace AlgebraicGeometry.Scheme

/-- The divisor quotient of the canonical strict henselization is a domain. -/
theorem strictHenselizationRing_divisor_quotient_domain_part
    (R : CommRingCat.{u}) [IsRegularRing R] (f : R)
    [IsRegularRing (R ⧸ Ideal.span {f})]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (barY : Spec (.of Ω) ⟶ Spec R)
    (b : R ⟶ strictHenselization barY)
    (hb : Spec.map b = strictLocalizationToBase barY)
    (hg : ¬ IsUnit (b.hom f)) :
    IsDomain (strictHenselization barY ⧸ Ideal.span {b.hom f}) := by
  obtain ⟨hlocal, _⟩ := (show ∃ (_ : IsLocalRing (Scheme.strictHenselization barY)),
      IsStrictlyHenselianLocalRing (Scheme.strictHenselization barY) from
      ⟨inferInstance, ⟨inferInstance⟩⟩)
  let := hlocal
  let := strictHenselizationRing_regular_divisor_quotient_part R f barY b hb hg
  have hproper : Ideal.span {b.hom f} ≠ ⊤ := fun h ↦
    hg (Ideal.span_singleton_eq_top.mp h)
  let : Nontrivial (strictHenselization barY ⧸ Ideal.span {b.hom f}) :=
    Ideal.Quotient.nontrivial_iff.mpr hproper
  let : IsLocalRing (strictHenselization barY ⧸ Ideal.span {b.hom f}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let := IsRegularLocalRing.of_isRegularRing_of_isLocalRing
    (R := strictHenselization barY ⧸ Ideal.span {b.hom f})
  infer_instance

end AlgebraicGeometry.Scheme

/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Normalized.NormalizedDVRTower
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Derived.DerivedScalarExtensionRestrictionAdjunctionSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Triangulated.DerivedLimit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Normalized.NormalizedDVRAdicConeModel

/-! # Finite reductions of a normalized DVR Roos limit

This file shows that the finite reductions of the Roos limit of a normalized DVR tower are its
levels (`normalizedDVRRoos_finite_reduction`).

## Implementation details

After strictifying the tower by K-flat resolutions with flat terms, the two-term free resolution
of the finite quotient commutes with products and the Roos cone. The fibre of the map to the
constant `n`-th level has transitions multiplied by powers of the uniformizer, so any `n+1`
successive transitions vanish and its Roos limit vanishes. Exact restriction detects
isomorphisms, and changing the adjunction conjugates the comparison by an isomorphism.

## References

* [B. Bhatt, P. Scholze, *The pro-étale topology for schemes*, Lemmas 3.5.4--3.5.7][BS15]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe d t u
open CategoryTheory CategoryTheory.Limits Opposite
namespace WeilConjectures
variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] (X : AlgebraicGeometry.Scheme.{t})
  (D : FiniteFieldDatum.{d}) (hl : l ≠ D.p)
/-- The canonical standard derived category, registered only in this file. -/
abbrev normalizedDVRRoosFiniteReductionLocal1 :
    HasDerivedCategory (completedIntegralModuleSheaves l E X D hl) :=
  HasDerivedCategory.standard _
attribute [local instance] normalizedDVRRoosFiniteReductionLocal1
/-- Canonical abelian sheafification, registered only in this file. -/
abbrev normalizedDVRRoosFiniteReductionLocal3 :
    HasSheafify (AlgebraicGeometry.Scheme.ProEt.topology X)
    AddCommGrpCat.{max u (t + 1)} := integralCoefficientAbSheafify.{t, u} X
attribute [local instance] normalizedDVRRoosFiniteReductionLocal3
/-- The canonical locally bijective sheafification criterion, registered locally. -/
abbrev normalizedDVRRoosFiniteReductionLocal4 :
    (AlgebraicGeometry.Scheme.ProEt.topology X).WEqualsLocallyBijective
    AddCommGrpCat.{max u (t + 1)} := integralCoefficientAbLocallyBijective.{t, u} X
attribute [local instance] normalizedDVRRoosFiniteReductionLocal4

private theorem exactDerived_reflects_iso
    {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : DerivedCategory A} (f : K ⟶ L) (hf : IsIso (F.mapDerivedCategory.map f)) :
    IsIso f := by
  have := hf
  rw [DerivedCategory.isIso_iff]
  intro i
  have hm : IsIso (F.map ((DerivedCategory.homologyFunctor A i).map f)) :=
    (NatIso.isIso_map_iff (F.mapDerivedCategoryHomologyFunctorIso i) f).mpr
      (by dsimp only [Functor.comp_map]; infer_instance)
  have := hm
  have : Mono ((DerivedCategory.homologyFunctor A i).map f) :=
    F.mono_of_mono_map inferInstance
  have : Epi ((DerivedCategory.homologyFunctor A i).map f) := F.epi_of_epi_map inferInstance
  exact isIso_of_mono_of_epi _

/-- Finite reduction of the Roos limit of a normalized DVR tower: the adjoint of the `n`-th limit
projection, for any reduction adjunction, is invertible. -/
theorem normalizedDVRRoos_finite_reduction
    (T : NormalizedDVRTower l E X D hl)
    (M : completedIntegralDerivedCategory l E X D hl)
    [HasProduct (fun n : ℕ ↦ (normalizedDVRTowerEvaluation l E X D hl n).obj T.tower)]
    (p : M ⟶ ∏ᶜ fun n : ℕ ↦ (normalizedDVRTowerEvaluation l E X D hl n).obj T.tower)
    (δ : (∏ᶜ fun n : ℕ ↦ (normalizedDVRTowerEvaluation l E X D hl n).obj T.tower) ⟶
      M⟦(1 : ℤ)⟧)
    (hc : IsDerivedLimitTriangle
      (fun n : ℕ ↦ (normalizedDVRTowerTransition l E X D hl n.le_succ).app T.tower)
      M p δ) (n : ℕ)
    (adj : scalarReductionDerivedExtension l E X n ⊣
      scalarReductionDerivedRestriction l E X n) :
    IsIso ((adj.homEquiv M (T.M n)).symm
      (p ≫ Pi.π _ n ≫ (T.evaluationIso n).hom)) := by
  obtain ⟨S, hS, hlin, hprod, ϖ, U, hU, eU, _, c, hc, a, he⟩ :=
    normalizedDVR_adic_cone_model l E X D hl T M p δ hc n adj
  let := hS
  let := hlin
  let := hprod
  have hi := hU.isIso_π_comp (n + 1) hc
  have hm : IsIso ((scalarReductionDerivedRestriction l E X n).map
      ((adj.homEquiv M (T.M n)).symm
        (p ≫ Pi.π _ n ≫ (T.evaluationIso n).hom))) := by
    rw [he]
    simpa only [Category.assoc] using
      (IsIso.comp_isIso' (IsIso.comp_isIso' (inferInstance : IsIso a.hom) hi)
        (IsIso.comp_isIso' (inferInstance : IsIso (eU n).hom)
          (inferInstance : IsIso (T.evaluationIso n).hom)))
  have : (scalarReductionRestriction l E X n).Faithful := ⟨by
      intro K L f g h
      ext U x
      exact congrArg (fun k ↦ (k.val.app U) x) h⟩
  let := scalarReductionRestrictionLimits l E X n
  let := scalarReductionRestrictionColimits l E X n
  exact exactDerived_reflects_iso (scalarReductionRestriction l E X n) _ hm

end WeilConjectures

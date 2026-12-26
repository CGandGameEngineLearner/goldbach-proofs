/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginWitness
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.NumberTheory.Padics.CoefficientExtensionFinite
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.NumberTheory.Padics.CoefficientExtensionSupplement
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleFiniteModulesSupplement
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.EssentialImage

/-!
# The category of bounded below complexes with a retained etale origin


Objects retain the pro-etale complex and the complete etale-origin witness. Morphisms
are all morphisms between the pro-etale complexes; no map of witnesses is required.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe u v w

open CategoryTheory

namespace AlgebraicGeometry.ProEtale

/-- The category of triples `(K, L, alpha)` with `K` bounded below on the pro-etale site,
`L` bounded below on the etale site, and `alpha : nu^* L ≅ K`. The sigma type retains
`K` and the recorded `EtaleOriginWitness`, hence both `L` and `alpha`. The induced
category has precisely the ambient derived morphisms between the underlying `K`s,
with the ambient identities and composition. -/
noncomputable abbrev EtaleOriginDerivedCategory (T : Scheme.{u}) (Λ : Type (u + 1))
    [CommRing Λ] [Finite Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] :=
  InducedCategory (FiniteCoefficientDerivedCategoryPlus T Λ)
    (fun P : Σ K : FiniteCoefficientDerivedCategoryPlus T Λ, EtaleOriginWitness T Λ K ↦ P.1)

/-- Forget the retained witness and keep `K` in the bounded below pro-etale category.
On morphisms this is the identity under `InducedCategory.homEquiv`. -/
noncomputable def etaleOriginForgetfulPlus (T : Scheme.{u}) (Λ : Type (u + 1))
    [CommRing Λ] [Finite Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] :
    EtaleOriginDerivedCategory T Λ ⥤ FiniteCoefficientDerivedCategoryPlus T Λ :=
  inducedFunctor
    (fun P : Σ K : FiniteCoefficientDerivedCategoryPlus T Λ, EtaleOriginWitness T Λ K ↦ P.1)

/-- The forgetful functor is fully faithful by the induced-category construction. -/
noncomputable def etaleOriginForgetfulPlusFullyFaithful (T : Scheme.{u})
    (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
    [TopologicalSpace Λ] [DiscreteTopology Λ] :
    (etaleOriginForgetfulPlus T Λ).FullyFaithful :=
  fullyFaithfulInducedFunctor
    (fun P : Σ K : FiniteCoefficientDerivedCategoryPlus T Λ, EtaleOriginWitness T Λ K ↦ P.1)

/-- Regard the witness-retaining category as a full subcategory of the unbounded
pro-etale derived category through the bounded below inclusion. -/
noncomputable def etaleOriginForgetful (T : Scheme.{u}) (Λ : Type (u + 1))
    [CommRing Λ] [Finite Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] :
    EtaleOriginDerivedCategory T Λ ⥤ FiniteCoefficientDerivedCategory T Λ :=
  etaleOriginForgetfulPlus T Λ ⋙ DerivedCategory.Plus.ι

end AlgebraicGeometry.ProEtale

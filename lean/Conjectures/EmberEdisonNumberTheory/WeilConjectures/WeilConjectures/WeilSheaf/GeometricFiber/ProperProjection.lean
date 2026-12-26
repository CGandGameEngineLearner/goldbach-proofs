/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.GeometricFiber.Forget
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.ProjectionPasting
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.GeometricFiber.ProperProjectionAmbient
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Native.Projection.ProperProjectionIso
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.UpperShriek
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.PoincareDuality.ProjectionFormulaOpenImmersion

/-!
# Forgetting the Weil structure commutes with the proper direct image

Let `g : Z ⟶ Y` be a proper morphism of separated `k₀`-schemes of finite type and `ḡ` its base
change to the geometric fibres. Forgetting the Weil structures (`For`,
`AlgebraicGeometry.WeilComplex.geometricFiberBoundedConstructibleFunctor`) commutes with the
direct images: `For ∘ Rḡ_* ≅ Rg_* ∘ For`, the mate `For ∘ Rg^! ⟶ Rḡ^! ∘ For` of this
isomorphism is invertible, and `For` carries the proper projection formula of Weil complexes
to the projection morphism of `Lḡ^* ⊣ Rḡ_*` on bounded constructible complexes
(`AlgebraicGeometry.WeilComplex.forgetProjectionCompat_derivedLowerStar`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.WeilComplex

open ProEtale

attribute [local instance] Compactification.over

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {Z Y : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k₀))] [Y.Over (Spec (CommRingCat.of k₀))]
  [IsSeparated (Z ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (Z ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (Z ↘ Spec (CommRingCat.of k₀))]
  [IsSeparated (Y ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (Y ↘ Spec (CommRingCat.of k₀))]
  (g : Z ⟶ Y) [g.IsOver (Spec (CommRingCat.of k₀))] [IsProper g]

/-- **Forgetting the Weil structure carries the proper projection formula to the projection
morphism.** For a proper morphism `g : Z ⟶ Y` of separated `k₀`-schemes of finite type, the
underlying morphism on the geometric fibres of the proper projection formula
`Rg_* A ⊗ T ≅ Rg_*(A ⊗ g^* T)` of Weil complexes is the projection morphism
`Rḡ_* Ā ⊗ T̄ ⟶ Rḡ_*(Ā ⊗ ḡ^* T̄)` of `ḡ^* ⊣ Rḡ_*`, up to the comparisons of forgetting the Weil
structure with `Rg_*`, `g^*` and the tensor products. -/
theorem forgetProjectionCompat_derivedLowerStar :
    Functor.ForgetProjectionCompat (derivedLowerStarNativeConstructibleTensorIso g)
      (geometricFiberBoundedConstructibleFunctorTensorIso k₀ l Z)
      (geometricFiberBoundedConstructibleFunctorTensorIso k₀ l Y)
      (geometricFiberBoundedConstructibleFunctorLowerStarIso g)
      (geometricFiberBoundedConstructibleFunctorUpperStarIso g)
      (CondensedRing.boundedConstructibleUpperStarLowerStarAdjunction l
        (geometricFiberHom (k₀ := k₀) g)).projectionMorphism := by
  intro A T
  -- compare the two sides on the ambient derived categories
  apply (ObjectProperty.fullyFaithfulι _).map_injective
  simp only [Functor.map_comp]
  simp only [ι_map_geometricFiberBoundedConstructibleFunctor_map,
    ι_map_derivedLowerStarNativeConstructibleTensorIso_hom_app,
    ι_map_geometricFiberBoundedConstructibleFunctorLowerStarIso_inv_app,
    ι_map_boundedConstructibleLowerStar_geometricFiberHom_map,
    ι_map_geometricFiberBoundedConstructibleFunctorTensorIso_hom_app,
    boundedConstructible_ι_map_whiskerRight,
    ι_map_boundedConstructibleProjectionMorphism_geometricFiberHom]
  -- the remaining comparisons, with the geometric fibres written uniformly
  have hCT := ι_map_geometricFiberBoundedConstructibleFunctorTensorIso_hom_app _ A
    ((upperStar g).obj T)
  have hW := boundedConstructible_ι_map_whiskerLeft' _
    ((geometricFiberBoundedConstructibleFunctor k₀ l _).obj A)
    ((geometricFiberBoundedConstructibleFunctorUpperStarIso g).hom.app T)
  have hγ := ι_map_geometricFiberBoundedConstructibleFunctorUpperStarIso_hom_app g T
  dsimp only [Over.mk_left] at hCT hW hγ ⊢
  simp only [hCT, hW, hγ]
  exact forget_map_projection_eq _ A T

end AlgebraicGeometry.WeilComplex

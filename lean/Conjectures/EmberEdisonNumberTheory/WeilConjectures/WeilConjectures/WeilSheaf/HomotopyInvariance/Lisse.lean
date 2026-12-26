/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.AffineSpace
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Triangulated.Adjunction
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Localization
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.UnitForget
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.AffineLineLisse

/-!
# Homotopy invariance for lisse Weil sheaves

Let `π : Y ≅ X ×_{k₀} 𝔸¹ ⟶ X` be the trivial line bundle over a `k₀`-scheme `X` of finite type,
given by a cartesian square `Y ⟶ 𝔸¹, Y ⟶ X` over `Spec k₀`. This file proves that the unit
`L ⟶ Rπ_* π^* L` of `π^* ⊣ Rπ_*` is an isomorphism for every lisse Weil sheaf `L` placed in
degree zero (`AlgebraicGeometry.WeilComplex.isIso_unit_app_toComplex_of_isLisse`).

The case of a lisse Weil sheaf is the `ℓ`-adic Weil form of the acyclicity of the affine line.
Forgetting the Weil structures reflects isomorphisms and carries the unit to the unit of the
geometric fibre `π̄ : Ȳ ⟶ X̄`
(`AlgebraicGeometry.NativeBaseChange.isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isIso`),
which is the affine line over `X̄`
(`AlgebraicGeometry.WeilComplex.exists_iso_affineSpace_geometricFiber_of_isPullback`); there the
unit is invertible at lisse sheaves
(`AlgebraicGeometry.ProEtale.isIso_adicUnit_app_singleFunctor_of_isAdicLisseSheaf`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.WeilComplex

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
variable {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))]
  [Y.Over (Spec (CommRingCat.of k₀))] (π : Y ⟶ X) (s : Y ⟶ affineLine k₀)
  [π.IsOver (Spec (CommRingCat.of k₀))]
  (hπ : IsPullback π s (X ↘ Spec (CommRingCat.of k₀))
    (affineLine k₀ ↘ Spec (CommRingCat.of k₀)))
  [IsSeparated π] [LocallyOfFiniteType π] [QuasiCompact π]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiSeparated (X ↘ Spec (CommRingCat.of k₀))]

/-- The unit of the Weil adjunction `φ^* ⊣ Rφ_*` at a Weil complex `K` is an isomorphism if and
only if the unit of the derived adjunction on pro-étale Weil sheaves is one at `K`. -/
lemma isIso_upperStarDerivedLowerStarAdjunction_unit_app_iff {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k₀))] [Y.Over (Spec (CommRingCat.of k₀))] (φ : Y ⟶ X)
    [φ.IsOver (Spec (CommRingCat.of k₀))] [QuasiCompact φ] [QuasiSeparated φ]
    [LocallyOfFiniteType φ] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
    [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))] (K : WeilComplex k₀ l X) :
    IsIso ((upperStarDerivedLowerStarAdjunction (k₀ := k₀) (l := l) φ).unit.app K) ↔
      IsIso ((ProEtaleWeilSheaf.derivedUpperStarLowerStarAdjunction k₀ l φ).unit.app K.obj) := by
  rw [← isIso_iff_of_reflects_iso _ (ObjectProperty.ι _), upperStarDerivedLowerStarAdjunction,
    Adjunction.map_restrictFullyFaithful_unit_app]
  simp

omit [Finite k₀] [IsSeparated π] [LocallyOfFiniteType π] [QuasiCompact π]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiSeparated (X ↘ Spec (CommRingCat.of k₀))] in
include hπ in
/-- The base change `π̄ : Ȳ ⟶ X̄` of the trivial line bundle `π : Y ≅ X ×_{k₀} 𝔸¹ ⟶ X` to the
algebraic closure of `k₀` is the affine line over the geometric fibre `X̄`: there is an
isomorphism `Ȳ ≅ 𝔸¹_X̄` over `X̄`. -/
lemma exists_iso_affineSpace_geometricFiber_of_isPullback :
    ∃ e : (Y ↘ Spec (CommRingCat.of k₀)).geometricFiber ≅
      𝔸(ULift.{u} (Fin 1); (X ↘ Spec (CommRingCat.of k₀)).geometricFiber),
      e.hom ≫ (𝔸(ULift.{u} (Fin 1); (X ↘ Spec (CommRingCat.of k₀)).geometricFiber) ↘
        (X ↘ Spec (CommRingCat.of k₀)).geometricFiber) = NativeBaseChange.geometricMap k₀ π := by
  have h₁ := (Scheme.Hom.isPullback_geometricFiberMap π
    (comp_over π (Spec (CommRingCat.of k₀)))).paste_vert hπ
  have h₂ := (AffineSpace.isPullback_map (n := PUnit.{u + 1})
    ((X ↘ Spec (CommRingCat.of k₀)).geometricFiberProj ≫ X ↘ Spec (CommRingCat.of k₀))).flip
  refine ⟨h₁.isoIsPullback _ _ h₂ ≪≫ AffineSpace.reindexIso _
    (Equiv.ofUnique (ULift.{u} (Fin 1)) PUnit.{u + 1}), ?_⟩
  simp [NativeBaseChange.geometricMap]

include hπ in
omit [QuasiSeparated (X ↘ Spec (CommRingCat.of k₀))] in
/-- **Homotopy invariance for lisse Weil sheaves**. For the trivial line bundle
`π : Y ≅ X ×_{k₀} 𝔸¹ ⟶ X` and a lisse Weil sheaf `L` on `X`, the unit `L ⟶ Rπ_* π^* L` of
`π^* ⊣ Rπ_*` is an isomorphism. -/
theorem isIso_unit_app_toComplex_of_isLisse (L : WeilSheaf k₀ l X) (hL : L.IsLisse) :
    IsIso ((upperStarDerivedLowerStarAdjunction (k₀ := k₀) (l := l) π).unit.app
      (WeilSheaf.toComplex.obj L)) := by
  rw [isIso_upperStarDerivedLowerStarAdjunction_unit_app_iff]
  refine NativeBaseChange.isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isIso k₀ l π _ ?_
  obtain ⟨e, he⟩ := exists_iso_affineSpace_geometricFiber_of_isPullback π s hπ
  have hl : IsUnit ((l : ℕ) : AlgebraicClosure k₀) := by
    refine IsUnit.mk0 _ fun h ↦ (Fact.out : ringChar k₀ ≠ l) ?_
    rw [Algebra.ringChar_eq k₀ (AlgebraicClosure k₀)]
    have : (ringChar (AlgebraicClosure k₀)).Prime := by
      rw [← Algebra.ringChar_eq k₀ (AlgebraicClosure k₀)]
      exact CharP.prime_ringChar k₀
    exact (Nat.prime_dvd_prime_iff_eq this Fact.out).1 ((ringChar.spec _ l).1 h)
  have h := ProEtale.isIso_adicUnit_app_singleFunctor_of_isAdicLisseSheaf hl
    (X ↘ Spec (CommRingCat.of k₀)).geometricFiberToAlgebraicClosure _ e he hL
  exact (NatTrans.isIso_app_iff_of_iso _
    (((Endofunctor.IsoAlgebra.forget _).mapDerivedCategorySingleFunctor 0).app L.obj)).2 h

end AlgebraicGeometry.WeilComplex

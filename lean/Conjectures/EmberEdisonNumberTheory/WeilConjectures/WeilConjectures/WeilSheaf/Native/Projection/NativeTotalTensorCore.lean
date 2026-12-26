/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Native.Projection.NativeSheafSquareStatement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Native.Projection.NativeTensorTotalInstances
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Native.Projection.NativeTotalSquareStatement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Monoidal.MapCochainComplexCoherence
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomotopyCategory.MapMonoidalComp
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.Bifunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Functor.Basic

/-! # The totalized native pullback tensor square -/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option Elab.async false

-- Use the coefficient-category instance fixed by the native tensor construction.
attribute [local instance 0] ModuleCat.isGrothendieckAbelian_of_commRing

universe u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj

namespace CategoryTheory

/-- Paste the restriction, realization and tensor squares on a totalization summand. -/
private lemma tensorSquare_paste_summand {D : Type*} [Category* D]
    {S T₀ T₁ T₂ U₀ U₁ U₂ V₀ V₁ V₂ W₀ W₁ : D}
    {i : S ⟶ T₀} {m : T₀ ⟶ T₁} {z : T₁ ⟶ T₂} {f : T₂ ⟶ U₂}
    {b : T₀ ⟶ U₀} {y : U₀ ⟶ U₁} {d : U₁ ⟶ U₂}
    {v : S ⟶ V₀} {j : V₀ ⟶ T₁} {sz : V₀ ⟶ V₁} {iz : V₁ ⟶ T₂}
    {aa : V₁ ⟶ V₂} {iR : V₂ ⟶ U₂} {a : S ⟶ W₀}
    {sy : W₀ ⟶ W₁} {δ : W₁ ⟶ V₂} {ri : W₀ ⟶ U₀} {iy : W₁ ⟶ U₁}
    (hu : i ≫ m = v ≫ j) (hz : j ≫ z = sz ≫ iz) (hf : iz ≫ f = aa ≫ iR)
    (hs : v ≫ sz ≫ aa = a ≫ sy ≫ δ) (hb : i ≫ b = a ≫ ri)
    (hy : ri ≫ y = sy ≫ iy) (hd : iy ≫ d = δ ≫ iR) :
    i ≫ m ≫ z ≫ f = i ≫ b ≫ y ≫ d := by
  calc
    i ≫ m ≫ z ≫ f = v ≫ sz ≫ aa ≫ iR := by
      rw [reassoc_of% hu, reassoc_of% hz, hf]
    _ = a ≫ sy ≫ δ ≫ iR := by rw [reassoc_of% hs]
    _ = i ≫ b ≫ y ≫ d := by rw [reassoc_of% hb, reassoc_of% hy, hd]

end CategoryTheory

namespace AlgebraicGeometry.ProEtaleWeilSheaf

open ProEtale

variable (k₀ : Type u) [Field k₀] [Finite k₀] (l : ℕ) [Fact l.Prime]
  [Fact (ringChar k₀ ≠ l)]
  {Z Y : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k₀))]
  [Y.Over (Spec (CommRingCat.of k₀))]

attribute [local instance] projection_hasSmallColimits projection_hasTensor
  projection_nativeHasTotal projection_tensorLeftPreservesInitial
  projection_tensorRightPreservesInitial projection_hasGoodTensor12
  projection_hasGoodTensor23 projection_hasTensor4Ext

variable
  (L : ProEtaleWeilSheaf k₀ l Y ⥤ ProEtaleWeilSheaf k₀ l Z)
  [L.Additive] [L.IsLeftAdjoint]
  (R : Mod (Sheaf (Scheme.ProEt.topology (Y ↘ Spec (CommRingCat.of k₀)).geometricFiber) Ab)
      (condensedRingObj (Profinite.padicAlgClRingObj l)
        (Y ↘ Spec (CommRingCat.of k₀)).geometricFiber) ⥤
    Mod (Sheaf (Scheme.ProEt.topology (Z ↘ Spec (CommRingCat.of k₀)).geometricFiber) Ab)
      (condensedRingObj (Profinite.padicAlgClRingObj l)
        (Z ↘ Spec (CommRingCat.of k₀)).geometricFiber))
  [R.Additive] [R.Monoidal] [R.IsLeftAdjoint]
  (mu : nativeOpenSheafTensor k₀ l Y ⋙ L ≅ L.prod L ⋙ nativeOpenSheafTensor k₀ l Z)
  (t : Functor.uncurry.obj (nativeTensorTotal k₀ l Y) ⋙ L.mapHomologicalComplex (.up ℤ) ≅
    (L.mapHomologicalComplex (.up ℤ)).prod (L.mapHomologicalComplex (.up ℤ)) ⋙
      Functor.uncurry.obj (nativeTensorTotal k₀ l Z))
  (a : condensedRealization k₀ l Y ⋙ R ≅ L ⋙ condensedRealization k₀ l Z)

/-- The total tensor square with the pullback functors left abstract. -/
def ProjectionTotalTensorSquare
    (P T : CochainComplex (ProEtaleWeilSheaf k₀ l Y) ℤ) : Prop :=
  PullTensorSquareWithComparison (L.mapHomologicalComplex (.up ℤ))
    ((condensedRealization k₀ l Z).mapHomologicalComplex (.up ℤ))
    ((condensedRealization k₀ l Y).mapHomologicalComplex (.up ℤ))
    (R.mapHomologicalComplex (.up ℤ))
    (Functor.uncurry.obj (nativeTensorTotal k₀ l Y))
    (Functor.uncurry.obj (nativeTensorTotal k₀ l Z)) t
    (condensedRealizationTotalTensorIso k₀ l Y) (condensedRealizationTotalTensorIso k₀ l Z)
    (Functor.mapHomologicalComplexCompIso a.symm (.up ℤ) ≪≫
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (condensedRealization k₀ l Y ⋙ R)) (.up ℤ)).symm).symm
    (fun A B ↦ (R.mapCochainComplexμIso A B).inv) P T

/-- The tensor squares of `AlgebraicGeometry.ProEtaleWeilSheaf.ProjectionTotalTensorSquare` on the
summand of bidegree `(p, q)` of the total tensor complex in degree `n`. -/
private def ProjectionTotalTensorSquareSummand
    (P T : CochainComplex (ProEtaleWeilSheaf k₀ l Y) ℤ) (n p q : ℤ)
    (hpq : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n) : Prop :=
  (condensedRealization k₀ l Z).map
      (L.map (HomologicalComplex.ιMapBifunctor P T (nativeTensorBifunctor k₀ l Y).flip
        (ComplexShape.up ℤ) p q n hpq)) ≫
    (condensedRealization k₀ l Z).map ((t.hom.app (P, T)).f n) ≫
      ((condensedRealizationTotalTensorIso k₀ l Z).hom.app
          ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
            (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj T)).f n ≫
        ((Functor.mapHomologicalComplexCompIso a.symm (ComplexShape.up ℤ) ≪≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (condensedRealization k₀ l Y ⋙ R))
              (ComplexShape.up ℤ)).symm).hom.app P ⊗ₘ
          (Functor.mapHomologicalComplexCompIso a.symm (ComplexShape.up ℤ) ≪≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (condensedRealization k₀ l Y ⋙ R))
              (ComplexShape.up ℤ)).symm).hom.app T).f n =
  (condensedRealization k₀ l Z).map
      (L.map (HomologicalComplex.ιMapBifunctor P T (nativeTensorBifunctor k₀ l Y).flip
        (ComplexShape.up ℤ) p q n hpq)) ≫
    a.inv.app (((Functor.uncurry.obj (nativeTensorTotal k₀ l Y)).obj (P, T)).X n) ≫
      R.map (((condensedRealizationTotalTensorIso k₀ l Y).hom.app (P, T)).f n) ≫
        (R.mapCochainComplexμIso
            (((condensedRealization k₀ l Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
            (((condensedRealization k₀ l Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj T)).inv.f
          n

/-- The total tensor square holds if it holds on each summand. -/
private lemma projectionTotalTensorSquare_of_summand
    (P T : CochainComplex (ProEtaleWeilSheaf k₀ l Y) ℤ)
    (h : ∀ (n p q : ℤ)
      (hpq : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n),
      ProjectionTotalTensorSquareSummand k₀ l L R t a P T n p q hpq) :
    ProjectionTotalTensorSquare k₀ l L R t a P T := by
  unfold ProjectionTotalTensorSquare PullTensorSquareWithComparison
  simp only [Iso.symm_inv]
  ext n : 1
  have hcomp (A : CochainComplex (ProEtaleWeilSheaf k₀ l Y) ℤ) (i : ℤ) :=
    Functor.projection_complex_square_hom_app_f L (condensedRealization k₀ l Z)
      (condensedRealization k₀ l Y) R a A i
  dsimp only [Functor.ProjectionComplexSquareComponent] at hcomp
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
  conv_rhs => arg 1; rw [hcomp]
  apply HomologicalComplex.mapBifunctor.hom_ext_of_map
    (L ⋙ condensedRealization k₀ l Z)
    (F := (nativeTensorBifunctor k₀ l Y).flip)
  intro p q hpq
  simp only [Functor.comp_map L (condensedRealization k₀ l Z)]
  exact h n p q hpq

omit [L.IsLeftAdjoint] in
/-- The summand square holds given the restriction and sheaf squares on the summand. -/
private lemma projectionTotalTensorSquareSummand_of_squares
    (P T : CochainComplex (ProEtaleWeilSheaf k₀ l Y) ℤ) (n p q : ℤ)
    (hpq : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n)
    (hpull :
      (condensedRealization k₀ l Z).map
          (L.map (HomologicalComplex.ιMapBifunctor P T (nativeTensorBifunctor k₀ l Y).flip
            (ComplexShape.up ℤ) p q n hpq)) ≫
        (condensedRealization k₀ l Z).map ((t.hom.app (P, T)).f n) =
      (condensedRealization k₀ l Z).map (mu.hom.app (P.X p, T.X q)) ≫
        (condensedRealization k₀ l Z).map
          (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj P).ιMapBifunctor
            ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj T)
            (nativeTensorBifunctor k₀ l Z).flip (ComplexShape.up ℤ) p q n hpq))
    (hs : PullTensorSquare L (condensedRealization k₀ l Z) (condensedRealization k₀ l Y) R
      (nativeOpenSheafTensor k₀ l Y) (nativeOpenSheafTensor k₀ l Z) mu
      (condensedRealizationSheafTensorIso k₀ l Y) (condensedRealizationSheafTensorIso k₀ l Z) a
      (P.X p) (T.X q)) :
    ProjectionTotalTensorSquareSummand k₀ l L R t a P T n p q hpq := by
  unfold ProjectionTotalTensorSquareSummand
  have hcomp (A : CochainComplex (ProEtaleWeilSheaf k₀ l Y) ℤ) (i : ℤ) :=
    Functor.projection_complex_square_hom_app_f L (condensedRealization k₀ l Z)
      (condensedRealization k₀ l Y) R a A i
  dsimp only [Functor.ProjectionComplexSquareComponent] at hcomp
  have hnZ := condensedRealizationTotalTensorIso_summand k₀ l Z
    ((L.mapHomologicalComplex (.up ℤ)).obj P)
    ((L.mapHomologicalComplex (.up ℤ)).obj T) p q n hpq
  dsimp only [nativeOpenTensorInsertion, Iso.app_hom] at hnZ
  dsimp only [PullTensorSquare] at hs
  have hn := a.inv.naturality
    (nativeOpenTensorInsertion k₀ l Y P T p q n hpq)
  dsimp only [nativeOpenTensorInsertion] at hn
  simp only [Functor.comp_map L (condensedRealization k₀ l Z),
    Functor.comp_map (condensedRealization k₀ l Y) R] at hn
  have hnY := condensedRealizationTotalTensorIso_summand k₀ l Y P T p q n hpq
  dsimp only [nativeOpenTensorInsertion, Iso.app_hom] at hnY
  have hy := Functor.map_comp_map_eq_map_comp_map R hnY
  have hd := Functor.map_ιTensorObj_mapCochainComplexμIso_inv_f R
    (((condensedRealization k₀ l Y).mapHomologicalComplex (.up ℤ)).obj P)
    (((condensedRealization k₀ l Y).mapHomologicalComplex (.up ℤ)).obj T) p q n hpq
  refine tensorSquare_paste_summand hpull hnZ ?_ hs hn hy hd
  erw [CochainComplex.ιTensorObj_tensorHom_f, hcomp P p, hcomp T q]
  rfl

variable
  (hmu : NativeRestrictionDescentProof.RestrictionTotalSummands L
    (nativeOpenSheafTensor k₀ l Z) (nativeOpenSheafTensor k₀ l Y)
    (nativeTensorTotal k₀ l Z) (nativeTensorTotal k₀ l Y)
    (nativeOpenTensorInsertion k₀ l Z) (nativeOpenTensorInsertion k₀ l Y) mu t)
  (hsheaf : ∀ M N, PullTensorSquare L (condensedRealization k₀ l Z)
    (condensedRealization k₀ l Y) R (nativeOpenSheafTensor k₀ l Y)
    (nativeOpenSheafTensor k₀ l Z) mu (condensedRealizationSheafTensorIso k₀ l Y)
    (condensedRealizationSheafTensorIso k₀ l Z) a M N)

omit [L.IsLeftAdjoint] in
include hmu in
/-- The restriction square of `hmu` on a summand, after the realization functor. -/
private lemma projection_restrictionSquare_summand
    (P T : CochainComplex (ProEtaleWeilSheaf k₀ l Y) ℤ) (n p q : ℤ)
    (hpq : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n) :
    (condensedRealization k₀ l Z).map
        (L.map (HomologicalComplex.ιMapBifunctor P T (nativeTensorBifunctor k₀ l Y).flip
          (ComplexShape.up ℤ) p q n hpq)) ≫
      (condensedRealization k₀ l Z).map ((t.hom.app (P, T)).f n) =
    (condensedRealization k₀ l Z).map (mu.hom.app (P.X p, T.X q)) ≫
      (condensedRealization k₀ l Z).map
        (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj P).ιMapBifunctor
          ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj T) (nativeTensorBifunctor k₀ l Z).flip
          (ComplexShape.up ℤ) p q n hpq) :=
  Functor.map_comp_map_eq_map_comp_map (condensedRealization k₀ l Z) (hmu P T p q n hpq)

include hmu hsheaf in
/-- Equality of the two total-complex tensor squares, checked on each tensor summand. -/
lemma projection_totalTensorSquare_of_sheaf
    (P T : CochainComplex (ProEtaleWeilSheaf k₀ l Y) ℤ) :
    ProjectionTotalTensorSquare k₀ l L R t a P T :=
  projectionTotalTensorSquare_of_summand k₀ l L R t a P T fun n p q hpq ↦
    projectionTotalTensorSquareSummand_of_squares k₀ l L R mu t a P T n p q hpq
      (projection_restrictionSquare_summand k₀ l L mu t hmu P T n p q hpq) (hsheaf _ _)

end AlgebraicGeometry.ProEtaleWeilSheaf

/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Coefficient.FiniteCoefficientSectionsCompatible
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleAmbientRingedExchangeCounit
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.StrictTowerRingedSquare.ProEtaleRingedSquareLocalization
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareCube
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.ComparisonMateTransportIsIso
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.Localization
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Coefficient.FiniteCoefficientSections
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ChosenCartesianSquare

/-!
# Ringed exchange through underlying sheaves of `Λ`-modules

Consider a chosen cartesian square of schemes with ring sheaves on its corners, compatible
coefficient identifications, and identifications `e` of the four ring sheaves with the constant
ring `Λ` which are compatible with the coefficient identifications. The exact equivalences
`finiteSectionFunctor` to sheaves of `Λ`-modules carry the ambient ringed exchange
`proEtaleAmbientRingedExchange` to the derived base change map of sheaves of `Λ`-modules.
Consequently the ambient ringed exchange is invertible wherever the derived base change map is
(`isIso_proEtaleAmbientRingedExchange_app_of_finiteSection`).

## Main statements

* `AlgebraicGeometry.Scheme.isIso_finiteSectionDerivedExchange_app`: the levelwise exchange of
  sheaves of `Λ`-modules is invertible wherever the derived base change map is.
* `AlgebraicGeometry.Scheme.finiteSectionPullback_square`: the inverse image comparisons form a
  commutative cube with the module square and the square of sheaf inverse images.
* `AlgebraicGeometry.Scheme.isIso_proEtaleAmbientRingedExchange_app_of_finiteSection`

## Implementation details

The transport goes through the generic transport of mates along equivalences
(`CategoryTheory.isIso_mateEquiv_app_of_comparison`) and the derived image of a commutative cube
of underived comparison isomorphisms (`CategoryTheory.Functor.mapDerivedCategorySquareIso_cube`),
so that the only cube to check is underived. Several formulations are chosen to keep kernel
checking cheap: the square of derived inverse images is the derived image of an underived square
(no `eqToIso` between derived functors); the transport `eqToIso` inside the module square is
matched by unification (`square_algebra`, `finiteSectionPullback_eqToHom` take it as a
parameter); and the passage from a ringed square `r` to explicit coefficients goes through an
equation of exchanges proved by `rfl`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Scheme

section Square

variable (Λ : Type (u + 1)) [CommRing Λ] {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X}
  {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- The square of inverse images of sheaves of `Λ`-modules attached to a commutative square. -/
def finiteSectionUpperStarSquare (w : g' ≫ f = f' ≫ g) :
    ProEtale.upperStar (ModuleCat.{u + 1} Λ) g ⋙ ProEtale.upperStar (ModuleCat.{u + 1} Λ) f' ≅
      ProEtale.upperStar (ModuleCat.{u + 1} Λ) f ⋙ ProEtale.upperStar (ModuleCat.{u + 1} Λ) g' :=
  (ProEtale.upperStarComp (ModuleCat.{u + 1} Λ) f' g).symm ≪≫
    eqToIso (congrArg (ProEtale.upperStar (ModuleCat.{u + 1} Λ)) w.symm) ≪≫
    ProEtale.upperStarComp (ModuleCat.{u + 1} Λ) g' f

/-- The square of derived inverse images of sheaves of `Λ`-modules, induced by levelwise inverse
image. -/
def finiteSectionDerivedUpperStarSquare (w : g' ≫ f = f' ≫ g) :
    (ProEtale.upperStar (ModuleCat.{u + 1} Λ) g).mapDerivedCategory ⋙
        (ProEtale.upperStar (ModuleCat.{u + 1} Λ) f').mapDerivedCategory ≅
      (ProEtale.upperStar (ModuleCat.{u + 1} Λ) f).mapDerivedCategory ⋙
        (ProEtale.upperStar (ModuleCat.{u + 1} Λ) g').mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    Functor.mapDerivedCategoryNatIso (finiteSectionUpperStarSquare Λ w) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

/-- The levelwise exchange of sheaves of `Λ`-modules is invertible wherever the derived base
change map is. -/
theorem isIso_finiteSectionDerivedExchange_app (sq : CommSq g' f' f g)
    (K : DerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ)))
    (hK : IsIso ((ProEtale.derivedBaseChangeMap (ModuleCat.{u + 1} Λ) sq).app K)) :
    IsIso ((mateEquiv (ProEtale.mapDerivedUpperStarLowerStarAdjunction Λ f)
      (ProEtale.mapDerivedUpperStarLowerStarAdjunction Λ f')
      (TwoSquare.mk _ _ _ _ (finiteSectionDerivedUpperStarSquare Λ sq.w).hom)).app K) := by
  have hc : ∀ {q₁ q₂ : X' ⟶ Y} (w : q₁ = q₂) (M),
      (ProEtale.leftDerivedUpperStarCongr (ModuleCat.{u + 1} Λ) w).hom.app M =
        (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) q₁).hom.app M ≫
          (Functor.mapDerivedCategoryNatIso
            (eqToIso (congrArg (ProEtale.upperStar (ModuleCat.{u + 1} Λ)) w))).hom.app M ≫
          (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) q₂).inv.app
            M := by
    intro q₁ q₂ w M
    subst w
    simp [Functor.mapDerivedCategoryNatIso_refl]
  have hs : TwoSquare.whiskerLeft (TwoSquare.whiskerRight (TwoSquare.whiskerBottom
      (TwoSquare.whiskerTop (TwoSquare.mk _ _ _ _ (finiteSectionDerivedUpperStarSquare Λ sq.w).hom)
        (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g).hom)
      (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g').inv)
      (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) f').hom)
      (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) f).inv =
      TwoSquare.mk _ _ _ _
        (ProEtale.leftDerivedUpperStarSquareIso (ModuleCat.{u + 1} Λ) sq).hom := by
    ext M
    simp only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app,
      TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.mk]
    simp only [finiteSectionDerivedUpperStarSquare, finiteSectionUpperStarSquare,
      ProEtale.leftDerivedUpperStarSquareIso, ProEtale.leftDerivedUpperStarComp, hc,
      Functor.leftDerivedFunctorNatIso, Functor.leftDerivedFunctorCompIso,
      ProEtale.leftDerivedUpperStarIsoMapDerivedCategory, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Category.assoc,
      Functor.mapDerivedCategoryNatIso_trans, Functor.mapDerivedCategoryNatIso_symm,
      Iso.inv_hom_id_app_assoc]
    rw [← (ProEtale.upperStar (ModuleCat.{u + 1} Λ)
      g').leftDerivedFunctorIsoMapDerivedCategory.inv.naturality]
  have h := isIso_mateEquiv_app_iff_of_iso
    (ProEtale.mapDerivedUpperStarLowerStarAdjunction Λ f)
    (ProEtale.mapDerivedUpperStarLowerStarAdjunction Λ f')
    (ProEtale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)
    (ProEtale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f')
    (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) f).symm
    (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) f').symm
    (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g)
    (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g').symm
    (TwoSquare.mk _ _ _ _ (finiteSectionDerivedUpperStarSquare Λ sq.w).hom) K
  simp only [Iso.symm_hom, Iso.symm_inv] at h
  rw [hs] at h
  exact h.mp hK

end Square

section Exchange

variable (Λ : Type (u + 1)) [CommRing Λ] {X' X Y' Y : Scheme.{u}}

/-- Inverse image comparisons along equal pairs of a morphism and a coefficient identification
are related by the transport of inverse images. -/
theorem finiteSectionPullback_eqToHom {RY : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}}
    {RX' : Sheaf (ProEt.topology X') CommRingCat.{u + 1}}
    (eY : etaleOriginRing Y Λ ≅ RY) (eX' : etaleOriginRing X' Λ ≅ RX')
    {q₁ q₂ : X' ⟶ Y} {c₁ : (proEtaleSheafInverseImage q₁ CommRingCat.{u + 1}).obj RY ≅ RX'}
    {c₂ : (proEtaleSheafInverseImage q₂ CommRingCat.{u + 1}).obj RY ≅ RX'}
    (hq : q₁ = q₂) (hcc : HEq c₁ c₂)
    (p : proEtaleRingModulePullback q₁ RY RX' c₁ = proEtaleRingModulePullback q₂ RY RX' c₂)
    (p' : ProEtale.upperStar (ModuleCat.{u + 1} Λ) q₁ = ProEtale.upperStar (ModuleCat.{u + 1} Λ) q₂)
    (hP : FiniteSectionCompatible Λ q₁ c₁ eY eX') (hQ : FiniteSectionCompatible Λ q₂ c₂ eY eX')
    (M : proEtaleRingModules Y RY) :
    (finiteSectionPullback Λ q₁ c₁ eY eX' hP).app M ≫
        (finiteSectionFunctor Λ eX').map ((eqToIso p).hom.app M) =
      (eqToIso p').hom.app ((finiteSectionFunctor Λ eY).obj M) ≫
        (finiteSectionPullback Λ q₂ c₂ eY eX' hQ).app M := by
  subst hq
  obtain rfl : c₁ = c₂ := eq_of_heq hcc
  simp

/-- The canonical composition comparison of module inverse images is the left adjoint
composition isomorphism conjugate to its direct image counterpart. -/
theorem exchangeModuleComposition_eq_leftAdjointCompIso {V W Z : Scheme.{u}} (h : Z ⟶ W)
    (k : W ⟶ V) (RV : Sheaf (ProEt.topology V) CommRingCat.{u + 1})
    (RW : Sheaf (ProEt.topology W) CommRingCat.{u + 1})
    (RZ : Sheaf (ProEt.topology Z) CommRingCat.{u + 1})
    (ck : (proEtaleSheafInverseImage k CommRingCat.{u + 1}).obj RV ≅ RW)
    (ch : (proEtaleSheafInverseImage h CommRingCat.{u + 1}).obj RW ≅ RZ) :
    (Adjunction.leftAdjointCompIso (proEtaleRingModuleAdjunction k RV RW ck)
      (proEtaleRingModuleAdjunction h RW RZ ch)
      (proEtaleRingModuleAdjunction (h ≫ k) RV RZ
        (proEtaleRingCompositeCoefficients h k RV RW RZ ck ch))
      (conjugateIsoEquiv ((proEtaleRingModuleAdjunction k RV RW ck).comp
          (proEtaleRingModuleAdjunction h RW RZ ch))
        (proEtaleRingModuleAdjunction (h ≫ k) RV RZ
          (proEtaleRingCompositeCoefficients h k RV RW RZ ck ch))
        (exchangeModuleComposition h k RV RW RZ ck ch))).inv =
      (exchangeModuleComposition h k RV RW RZ ck ch).hom := by
  apply (conjugateEquiv ((proEtaleRingModuleAdjunction k RV RW ck).comp
    (proEtaleRingModuleAdjunction h RW RZ ch)) (proEtaleRingModuleAdjunction (h ≫ k) RV RZ
      (proEtaleRingCompositeCoefficients h k RV RW RZ ck ch))).injective
  rw [Adjunction.conjugateEquiv_leftAdjointCompIso_inv]
  rfl

variable [Finite Λ] {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
  {sq : ChosenCartesianSquare g' f' f g} (r : StrictTowerRingedSquare sq)
  {eX : etaleOriginRing X Λ ≅ r.RX} {eY : etaleOriginRing Y Λ ≅ r.RY}
  {eX' : etaleOriginRing X' Λ ≅ r.RX'} {eY' : etaleOriginRing Y' Λ ≅ r.RY'}
  (hf : FiniteSectionCompatible Λ f r.cf eY eX) (hg : FiniteSectionCompatible Λ g r.cg eY eY')
  (hg' : FiniteSectionCompatible Λ g' r.cg' eX eX')
  (hf' : FiniteSectionCompatible Λ f' r.cf' eY' eX')

omit [Finite Λ] in
private theorem square_algebra {𝒞 : Type*} [Category 𝒞] {c c' d e₁ e₂ f₂ g₂ : 𝒞}
    (eS : c ⟶ c') (u2 : c' ⟶ d) (α₁ : c ⟶ e₁) (ER : e₁ ⟶ e₂) (X2 : e₂ ⟶ f₂) (iC : f₂ ⟶ g₂)
    (iGD : g₂ ⟶ d) (α₂ : c' ⟶ e₂) (GD : d ⟶ g₂) (C : g₂ ⟶ f₂) (hsig : α₁ ≫ ER = eS ≫ α₂)
    (cube2 : α₂ ≫ X2 = u2 ≫ GD ≫ C) (hC : C ≫ iC = 𝟙 _) (hGD : GD ≫ iGD = 𝟙 _) :
    eS ≫ u2 = α₁ ≫ ER ≫ X2 ≫ iC ≫ iGD := by
  rw [reassoc_of% hsig, reassoc_of% cube2, reassoc_of% hC, hGD, Category.comp_id]

/-- The inverse image comparisons of the four sides of a cartesian square are compatible with
the module square and the square of inverse images of sheaves of `Λ`-modules. -/
theorem finiteSectionPullback_square (M : proEtaleRingModules Y r.RY) :
    (inv (finiteSectionPullback Λ f' r.cf' eY' eX' hf')).app
        ((proEtaleRingModulePullback g r.RY r.RY' r.cg).obj M) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1} Λ) f').map
        ((inv (finiteSectionPullback Λ g r.cg eY eY' hg)).app M) ≫
      (finiteSectionUpperStarSquare Λ sq.w).hom.app ((finiteSectionFunctor Λ eY).obj M) =
    (finiteSectionFunctor Λ eX').map (r.exchangeModuleSquare.hom.app M) ≫
      (inv (finiteSectionPullback Λ g' r.cg' eX eX' hg')).app
        ((proEtaleRingModulePullback f r.RY r.RX r.cf).obj M) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1} Λ) g').map
        ((inv (finiteSectionPullback Λ f r.cf eY eX hf)).app M) := by
  have hc1 := hg.comp hf'
  have hc2 := hf.comp hg'
  have cube1 := finiteSectionPullback_comp Λ f' g r.cg r.cf' eY eY' eX' hg hf' hc1
    (conjugateIsoEquiv ((proEtaleRingModuleAdjunction g r.RY r.RY' r.cg).comp
      (proEtaleRingModuleAdjunction f' r.RY' r.RX' r.cf')) (proEtaleRingModuleAdjunction (f' ≫ g)
        r.RY r.RX' (proEtaleRingCompositeCoefficients f' g r.RY r.RY' r.RX' r.cg r.cf'))
      (exchangeModuleComposition f' g r.RY r.RY' r.RX' r.cg r.cf'))
    (exchangeModuleComposition_existsUnique f' g r.RY r.RY' r.RX' r.cg r.cf').choose_spec.1 M
  have cube2 := finiteSectionPullback_comp Λ g' f r.cf r.cg' eY eX eX' hf hg' hc2
    (conjugateIsoEquiv ((proEtaleRingModuleAdjunction f r.RY r.RX r.cf).comp
      (proEtaleRingModuleAdjunction g' r.RX r.RX' r.cg')) (proEtaleRingModuleAdjunction (g' ≫ f)
        r.RY r.RX' (proEtaleRingCompositeCoefficients g' f r.RY r.RX r.RX' r.cf r.cg'))
      (exchangeModuleComposition g' f r.RY r.RX r.RX' r.cf r.cg'))
    (exchangeModuleComposition_existsUnique g' f r.RY r.RX r.RX' r.cf r.cg').choose_spec.1 M
  rw [exchangeModuleComposition_eq_leftAdjointCompIso] at cube1 cube2
  unfold StrictTowerRingedSquare.exchangeModuleSquare finiteSectionUpperStarSquare
  dsimp only
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp,
    NatIso.isIso_inv_app, Category.assoc, Functor.map_inv]
  rw [← cancel_epi ((ProEtale.upperStar (ModuleCat.{u + 1} Λ) f').map
      ((finiteSectionPullback Λ g r.cg eY eY' hg).app M) ≫
    (finiteSectionPullback Λ f' r.cf' eY' eX' hf').app
      ((proEtaleRingModulePullback g r.RY r.RY' r.cg).obj M))]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← cancel_epi ((ProEtale.upperStarComp (ModuleCat.{u + 1} Λ) f' g).hom.app _),
    Iso.hom_inv_id_app_assoc, ← reassoc_of% cube1]
  simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc]
  simp only [Functor.map_comp, Category.assoc]
  refine square_algebra _ _ _ _ _ _ _ _ _ _ ?_ cube2 (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)
  exact finiteSectionPullback_eqToHom Λ eY eX' sq.w.symm r.coherent.symm _ _ hc1 hc2 M

include hf hg hg' hf' in
/-- The form of `isIso_proEtaleAmbientRingedExchange_app_of_finiteSection` for a ringed square. -/
private theorem isIso_exchange_app_of_ringedSquare
    (K : DerivedCategory (proEtaleRingModules X r.RX))
    (hK : IsIso ((ProEtale.derivedBaseChangeMap (ModuleCat.{u + 1} Λ) sq.toCommSq).app
      ((finiteSectionFunctor Λ eX).mapDerivedCategory.obj K))) :
    IsIso ((proEtaleAmbientRingedExchange sq r.RX r.RY r.RX' r.RY' r.cf r.cg r.cg' r.cf'
      r.coherent).app K) := by
  have h2 := isIso_finiteSectionDerivedExchange_app Λ sq.toCommSq _ hK
  rw [proEtaleAmbientRingedExchange_eq_mate, r.ambientSquare_localization]
  refine isIso_mateEquiv_app_of_comparison _ _
    (ProEtale.mapDerivedUpperStarLowerStarAdjunction Λ f)
    (ProEtale.mapDerivedUpperStarLowerStarAdjunction Λ f')
    (Functor.mapDerivedCategorySquareIso (asIso (finiteSectionPullback Λ f r.cf eY eX hf)).symm)
    (Functor.mapDerivedCategorySquareIso
      (asIso (finiteSectionPullback Λ f' r.cf' eY' eX' hf')).symm)
    (Functor.mapDerivedCategorySquareIso (asIso (finiteSectionPullback Λ g r.cg eY eY' hg)).symm)
    (Functor.mapDerivedCategorySquareIso
      (asIso (finiteSectionPullback Λ g' r.cg' eX eX' hg')).symm)
    _ (finiteSectionDerivedUpperStarSquare Λ sq.w).hom ?_ K h2
  intro M
  refine (Functor.mapDerivedCategorySquareIso_cube _ _ _ _ _ _ ?_ M).symm
  apply Iso.ext
  refine NatTrans.ext (funext fun N ↦ ?_)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.symm_hom, asIso_inv]
  exact finiteSectionPullback_square Λ r hf hg hg' hf' N

/-- The ambient ringed exchange for ring sheaves identified with the constant ring `Λ` is
invertible at `K` when the derived base change map of the underlying sheaves of `Λ`-modules is
invertible there. -/
theorem isIso_proEtaleAmbientRingedExchange_app_of_finiteSection
    {RX : Sheaf (ProEt.topology X) CommRingCat.{u + 1}}
    {RY : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}}
    {RX' : Sheaf (ProEt.topology X') CommRingCat.{u + 1}}
    {RY' : Sheaf (ProEt.topology Y') CommRingCat.{u + 1}}
    {c_f : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj RY ≅ RX}
    {c_g : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj RY ≅ RY'}
    {c_g' : (proEtaleSheafInverseImage g' CommRingCat.{u + 1}).obj RX ≅ RX'}
    {c_f' : (proEtaleSheafInverseImage f' CommRingCat.{u + 1}).obj RY' ≅ RX'}
    (hc : HEq (proEtaleRingCompositeCoefficients g' f RY RX RX' c_f c_g')
      (proEtaleRingCompositeCoefficients f' g RY RY' RX' c_g c_f'))
    {eX : etaleOriginRing X Λ ≅ RX} {eY : etaleOriginRing Y Λ ≅ RY}
    {eX' : etaleOriginRing X' Λ ≅ RX'} {eY' : etaleOriginRing Y' Λ ≅ RY'}
    (hf : FiniteSectionCompatible Λ f c_f eY eX) (hg : FiniteSectionCompatible Λ g c_g eY eY')
    (hg' : FiniteSectionCompatible Λ g' c_g' eX eX')
    (hf' : FiniteSectionCompatible Λ f' c_f' eY' eX')
    (K : DerivedCategory (proEtaleRingModules X RX))
    (hK : IsIso ((ProEtale.derivedBaseChangeMap (ModuleCat.{u + 1} Λ) sq.toCommSq).app
      ((finiteSectionFunctor Λ eX).mapDerivedCategory.obj K))) :
    IsIso ((proEtaleAmbientRingedExchange sq RX RY RX' RY' c_f c_g c_g' c_f' hc).app K) := by
  obtain ⟨r, hRY, hRX, hRY', hRX', hcf, hcg, hcg', hcf'⟩ : ∃ r : StrictTowerRingedSquare sq,
      r.RY = RY ∧ r.RX = RX ∧ r.RY' = RY' ∧ r.RX' = RX' ∧ HEq r.cf c_f ∧ HEq r.cg c_g ∧
        HEq r.cg' c_g' ∧ HEq r.cf' c_f' :=
    ⟨⟨RY, RX, RY', RX', c_f, c_g, c_g', c_f', hc⟩, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl,
      HEq.rfl⟩
  subst hRY hRX hRY' hRX'
  obtain rfl := eq_of_heq hcf
  obtain rfl := eq_of_heq hcg
  obtain rfl := eq_of_heq hcg'
  obtain rfl := eq_of_heq hcf'
  have e : proEtaleAmbientRingedExchange sq r.RX r.RY r.RX' r.RY' r.cf r.cg r.cg' r.cf'
      r.coherent =
        proEtaleAmbientRingedExchange sq r.RX r.RY r.RX' r.RY' r.cf r.cg r.cg' r.cf' hc :=
    rfl
  have := isIso_exchange_app_of_ringedSquare Λ r hf hg hg' hf' K hK
  rw [e] at this
  exact this

end Exchange

end AlgebraicGeometry.Scheme

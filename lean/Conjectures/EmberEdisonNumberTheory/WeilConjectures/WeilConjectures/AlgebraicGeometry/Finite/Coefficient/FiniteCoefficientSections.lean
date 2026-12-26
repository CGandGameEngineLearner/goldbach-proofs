/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Ringed.RingedEtaleOriginWitness
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Defs
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.MateHCompUnit
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.MateLeftAdjointCompIso
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleDerivedPullbackComposition
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleFiniteModulesSupplement

/-!
# Sections of modules over a constant finite coefficient ring

Let `Λ` be a commutative ring and `R` a sheaf of rings on the pro-étale site of `T`, together
with an isomorphism `e` from the constant sheaf of rings `Λ` to `R`. Restricting the scalars of an
`R`-module along the constant sections gives a sheaf of `Λ`-modules with the same sections.
This is an exact equivalence (`finiteSectionFunctor`).

When the identifications `e` on the source and target of `f : X ⟶ Y` are compatible with a
coefficient identification `c : f⁻¹ R_Y ≅ R_X` (`FiniteSectionCompatible`), these equivalences
commute with direct image, by the identity on sections (`finiteSectionDirectImageIso`), and
hence with inverse image (`finiteSectionPullback`, the inverse mate). The inverse image
comparisons are compatible with composition (`finiteSectionPullback_comp`).

## Main definitions

* `AlgebraicGeometry.Scheme.finiteSectionFunctor`
* `AlgebraicGeometry.Scheme.finiteSectionDirectImageIso`
* `AlgebraicGeometry.Scheme.finiteSectionPullback`

## Main statements

* `AlgebraicGeometry.Scheme.finiteSectionPullback_comp`
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

section Sections

variable {T : Scheme.{u}} (Λ : Type (u + 1)) [CommRing Λ]
  {R : Sheaf (ProEt.topology T) CommRingCat.{u + 1}} (e : etaleOriginRing T Λ ≅ R)

/-- The constant scalar sections of a ring sheaf identified with the constant ring `Λ`. -/
def finiteSectionScalars :
    (Functor.const T.ProEtᵒᵖ).obj (RingCat.of Λ) ⟶
      ((sheafCompose (ProEt.topology T)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj :=
  etaleOriginScalars T Λ ≫
    ((sheafCompose (ProEt.topology T) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
      e.hom).hom

/-- The sheaf of `Λ`-modules underlying a module over a ring sheaf identified with the constant
ring `Λ`: the same sections, with `Λ` acting through the constant sections. -/
def finiteSectionFunctor :
    proEtaleRingModules T R ⥤ Sheaf (ProEt.topology T) (ModuleCat.{u + 1} Λ) where
  obj M :=
    let P := (PresheafOfModules.restrictScalars (finiteSectionScalars Λ e)).obj M.val
    ⟨{ obj := P.obj
       map f := P.map f
       map_id U := by ext x; exact ConcreteCategory.congr_hom (P.presheaf.map_id U) x
       map_comp f g := by
         ext x; exact ConcreteCategory.congr_hom (P.presheaf.map_comp f g) x },
      Presheaf.isSheaf_of_isSheaf_comp _ _
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) M.isSheaf⟩
  map φ := ObjectProperty.homMk
    { app U := ((PresheafOfModules.restrictScalars (finiteSectionScalars Λ e)).map φ.val).app U
      naturality U V f := by
        ext x
        exact PresheafOfModules.naturality_apply φ.val f x }

/-- The constant scalar sections are locally injective. -/
instance finiteSectionScalars_isLocallyInjective :
    Presheaf.IsLocallyInjective (ProEt.topology T) (finiteSectionScalars Λ e) := by
  unfold finiteSectionScalars
  infer_instance

/-- The constant scalar sections are locally surjective. -/
instance finiteSectionScalars_isLocallySurjective :
    Presheaf.IsLocallySurjective (ProEt.topology T) (finiteSectionScalars Λ e) := by
  unfold finiteSectionScalars
  infer_instance

/-- Realization of sheaves of `Λ`-modules as modules over `R`, by sheafified extension along
the constant sections. -/
abbrev finiteSectionRealization :
    Sheaf (ProEt.topology T) (ModuleCat.{u + 1} Λ) ⥤ proEtaleRingModules T R :=
  sheafToPresheaf _ _ ⋙ ProEtale.finiteCoefficientModulePresheaf T.ProEt Λ ⋙
    PresheafOfModules.sheafification (finiteSectionScalars Λ e)

/-- The realization is an equivalence. -/
instance : (finiteSectionRealization Λ e).IsEquivalence :=
  ProEtale.coefficientRealization_isEquivalence (ProEt.topology T) Λ _ _

/-- The counit of the sheafification adjunction along the constant scalar sections is invertible.
-/
theorem finiteSectionCounit_isIso : IsIso (PresheafOfModules.sheafificationAdjunction.{u + 1}
    (finiteSectionScalars Λ e)).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  infer_instance

/-- Realizing the underlying sheaf of `Λ`-modules recovers the module. -/
def finiteSectionCounitIso :
    finiteSectionFunctor Λ e ⋙ finiteSectionRealization Λ e ≅ 𝟭 _ :=
  @asIso _ _ _ _ _ (finiteSectionCounit_isIso Λ e)

/-- The underlying sheaf of `Λ`-modules is the inverse of the realization. -/
def finiteSectionInverseIso :
    (finiteSectionRealization Λ e).asEquivalence.inverse ≅ finiteSectionFunctor Λ e :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (finiteSectionCounitIso Λ e).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (finiteSectionRealization Λ e).asEquivalence.unitIso.symm ≪≫
    Functor.rightUnitor _

/-- Taking underlying sheaves of `Λ`-modules is an equivalence. -/
instance : (finiteSectionFunctor Λ e).IsEquivalence :=
  Functor.isEquivalence_of_iso (finiteSectionInverseIso Λ e)

/-- Taking underlying sheaves of `Λ`-modules is additive. -/
instance : (finiteSectionFunctor Λ e).Additive := by
  constructor
  intro M N a b
  rfl

end Sections

section DirectImage

variable (Λ : Type (u + 1)) [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)
  {RY : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}}
  {RX : Sheaf (ProEt.topology X) CommRingCat.{u + 1}}
  (c : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj RY ≅ RX)
  (eY : etaleOriginRing Y Λ ≅ RY) (eX : etaleOriginRing X Λ ≅ RX)

/-- The identifications `eY` and `eX` with the constant rings are compatible with the
coefficient identification `c`: the ring map `R_Y ⟶ f_* R_X` adjoint to `c` is the direct image
of the constant ring map. -/
def FiniteSectionCompatible : Prop :=
  eY.hom ≫ proEtaleRingDirectImageMap f RY RX c =
    proEtaleConstantDirectImageMap f CommRingCat.{u + 1} (CommRingCat.of Λ) ≫
      (proEtaleSheafDirectImage f CommRingCat.{u + 1}).map eX.hom

variable {Λ f c eY eX}

/-- Compatible identifications send constant scalars to constant scalars. -/
theorem FiniteSectionCompatible.scalars (h : FiniteSectionCompatible Λ f c eY eX)
    (U : Y.ProEtᵒᵖ) (l : Λ) :
    (proEtaleRingDirectImageMap f RY RX c).hom.app U ((finiteSectionScalars Λ eY).app U l) =
      (finiteSectionScalars Λ eX).app (op ((proEtaleBaseChange f).obj U.unop)) l := by
  have h2 : toSheafify (ProEt.topology Y) ((Functor.const Y.ProEtᵒᵖ).obj (CommRingCat.of Λ)) ≫
      (proEtaleConstantDirectImageMap f CommRingCat.{u + 1} (CommRingCat.of Λ)).hom =
      Functor.whiskerLeft (proEtaleBaseChange f).op
        (toSheafify (ProEt.topology X) ((Functor.const X.ProEtᵒᵖ).obj (CommRingCat.of Λ))) := by
    unfold proEtaleConstantDirectImageMap
    rw [← sheafificationAdjunction_unit_app]
    exact ((sheafificationAdjunction _ _).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have h3 := ConcreteCategory.congr_hom (congrArg (fun t ↦ t.app U) h2) l
  have h1 := ConcreteCategory.congr_hom (congrArg (fun t ↦ t.hom.app U) h)
    ((toSheafify (ProEt.topology Y) ((Functor.const Y.ProEtᵒᵖ).obj (CommRingCat.of Λ))).app U l)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app] at h1 h3
  change (proEtaleRingDirectImageMap f RY RX c).hom.app U (eY.hom.hom.app U
      ((toSheafify (ProEt.topology Y)
        ((Functor.const Y.ProEtᵒᵖ).obj (CommRingCat.of Λ))).app U l)) =
    eX.hom.hom.app _ ((toSheafify (ProEt.topology X)
      ((Functor.const X.ProEtᵒᵖ).obj (CommRingCat.of Λ))).app _ l)
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  erw [ConcreteCategory.comp_apply] at h3
  erw [h1, ConcreteCategory.comp_apply, h3]
  rfl

variable (Λ f c eY eX) in
/-- Direct image commutes with taking underlying sheaves of `Λ`-modules, by the identity on
sections. -/
def finiteSectionDirectImageIso (h : FiniteSectionCompatible Λ f c eY eX) :
    proEtaleRingModuleDirectImage f RY RX c ⋙ finiteSectionFunctor Λ eY ≅
      finiteSectionFunctor Λ eX ⋙ ProEtale.lowerStar (ModuleCat.{u + 1} Λ) f :=
  NatIso.ofComponents (fun N ↦ ObjectProperty.isoMk _ (NatIso.ofComponents (fun U ↦ by
    let A := ((finiteSectionFunctor Λ eY).obj
      ((proEtaleRingModuleDirectImage f RY RX c).obj N)).obj.obj U
    let B := ((ProEtale.lowerStar (ModuleCat.{u + 1} Λ) f).obj
      ((finiteSectionFunctor Λ eX).obj N)).obj.obj U
    refine (Iso.mk (ModuleCat.ofHom (X := A) (Y := B)
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := ?_ })
      (ModuleCat.ofHom (X := B) (Y := A)
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := ?_ }) rfl rfl : A ≅ B)
    · intro l x
      exact congrArg (fun r : ((sheafCompose (ProEt.topology X)
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj RX).obj.obj
            (op ((proEtaleBaseChange f).obj U.unop)) ↦
        (r • (show N.val.obj (op ((proEtaleBaseChange f).obj U.unop)) from x))) (h.scalars U l)
    · intro l x
      exact (congrArg (fun r : ((sheafCompose (ProEt.topology X)
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj RX).obj.obj
            (op ((proEtaleBaseChange f).obj U.unop)) ↦
        (r • (show N.val.obj (op ((proEtaleBaseChange f).obj U.unop)) from x)))
          (h.scalars U l)).symm)
    (fun _ ↦ rfl))) (fun _ ↦ rfl)

variable (Λ f c eY eX) in
/-- Inverse image commutes with taking underlying sheaves of `Λ`-modules: the inverse mate of
`finiteSectionDirectImageIso`. -/
def finiteSectionPullback (hc : FiniteSectionCompatible Λ f c eY eX) :
    finiteSectionFunctor Λ eY ⋙ ProEtale.upperStar (ModuleCat.{u + 1} Λ) f ⟶
      proEtaleRingModulePullback f RY RX c ⋙ finiteSectionFunctor Λ eX :=
  (mateEquiv (proEtaleRingModuleAdjunction f RY RX c)
    (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)).symm
      (finiteSectionDirectImageIso Λ f c eY eX hc).hom

/-- The inverse image comparison is invertible. -/
instance (hc : FiniteSectionCompatible Λ f c eY eX) :
    IsIso (finiteSectionPullback Λ f c eY eX hc) :=
  isIso_mateEquiv_symm_of_equivalences _ _ _

end DirectImage

section Composition

attribute [-instance] CategoryTheory.catToReflQuiver

/-- The category structure of weakly étale schemes over `S`. -/
private abbrev finiteSectionOverCategory (S : Scheme.{u}) :
    Category (MorphismProperty.Over @WeaklyEtale.{u} ⊤ S) :=
  MorphismProperty.Comma.instCategory _ _ _ _ _

attribute [local instance] finiteSectionOverCategory

/-- Weakly étale morphisms are stable under base change along any morphism of schemes. -/
private theorem weaklyEtale_isStableUnderBaseChangeAlong {S T : Scheme.{u}} (q : S ⟶ T) :
    MorphismProperty.IsStableUnderBaseChangeAlong @WeaklyEtale.{u} q :=
  MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange
    (P := @WeaklyEtale.{u}) q

/-- Weakly étale morphisms have pullbacks along any morphism of schemes. -/
private theorem weaklyEtale_hasPullbacksAlong {S T : Scheme.{u}} (q : S ⟶ T) :
    MorphismProperty.HasPullbacksAlong @WeaklyEtale.{u} q :=
  ⟨fun _ _ ↦ inferInstance⟩

attribute [local instance] weaklyEtale_isStableUnderBaseChangeAlong weaklyEtale_hasPullbacksAlong

variable (Λ : Type (u + 1)) [CommRing Λ] {V W Z : Scheme.{u}} (h : Z ⟶ W) (k : W ⟶ V)
  {RV : Sheaf (ProEt.topology V) CommRingCat.{u + 1}}
  {RW : Sheaf (ProEt.topology W) CommRingCat.{u + 1}}
  {RZ : Sheaf (ProEt.topology Z) CommRingCat.{u + 1}}
  (ck : (proEtaleSheafInverseImage k CommRingCat.{u + 1}).obj RV ≅ RW)
  (ch : (proEtaleSheafInverseImage h CommRingCat.{u + 1}).obj RW ≅ RZ)
  (eV : etaleOriginRing V Λ ≅ RV) (eW : etaleOriginRing W Λ ≅ RW)
  (eZ : etaleOriginRing Z Λ ≅ RZ)
  (hk : FiniteSectionCompatible Λ k ck eV eW) (hh : FiniteSectionCompatible Λ h ch eW eZ)
  (hhk : FiniteSectionCompatible Λ (h ≫ k)
    (proEtaleRingCompositeCoefficients h k RV RW RZ ck ch) eV eZ)
  (d : proEtaleRingModuleDirectImage h RW RZ ch ⋙ proEtaleRingModuleDirectImage k RV RW ck ≅
    proEtaleRingModuleDirectImage (h ≫ k) RV RZ
      (proEtaleRingCompositeCoefficients h k RV RW RZ ck ch))
  (hd : ∀ (N : proEtaleRingModules Z RZ) (U : V.ProEt)
    (m : ((proEtaleRingModuleDirectImage h RW RZ ch ⋙
      proEtaleRingModuleDirectImage k RV RW ck).obj N).val.obj (Opposite.op U)),
    (d.hom.app N).val.app (Opposite.op U) m =
      N.val.map ((MorphismProperty.Over.pullbackComp h k).hom.app U).op m)

include hd in
/-- The direct image comparisons are compatible with a section-normalized composition
isomorphism of direct images. -/
theorem finiteSectionDirectImageIso_comp (N : proEtaleRingModules Z RZ) :
    (finiteSectionFunctor Λ eV).map (d.hom.app N) ≫
        (finiteSectionDirectImageIso Λ (h ≫ k) _ eV eZ hhk).hom.app N =
      (finiteSectionDirectImageIso Λ k ck eV eW hk).hom.app
          ((proEtaleRingModuleDirectImage h RW RZ ch).obj N) ≫
        (ProEtale.lowerStar (ModuleCat.{u + 1} Λ) k).map
          ((finiteSectionDirectImageIso Λ h ch eW eZ hh).hom.app N) ≫
        (ProEtale.lowerStarComp (ModuleCat.{u + 1} Λ) h k).hom.app
          ((finiteSectionFunctor Λ eZ).obj N) := by
  ext U x
  exact (hd N U.unop x).trans rfl

include hd in
/-- The inverse image comparisons are compatible with the composition isomorphisms of inverse
images conjugate to a section-normalized composition of direct images. -/
theorem finiteSectionPullback_comp (M : proEtaleRingModules V RV) :
    (finiteSectionPullback Λ (h ≫ k) _ eV eZ hhk).app M ≫
        (finiteSectionFunctor Λ eZ).map
          ((Adjunction.leftAdjointCompIso (proEtaleRingModuleAdjunction k RV RW ck)
            (proEtaleRingModuleAdjunction h RW RZ ch)
            (proEtaleRingModuleAdjunction (h ≫ k) RV RZ _) d).inv.app M) =
      (ProEtale.upperStarComp (ModuleCat.{u + 1} Λ) h k).hom.app
          ((finiteSectionFunctor Λ eV).obj M) ≫
        (ProEtale.upperStar (ModuleCat.{u + 1} Λ) h).map
          ((finiteSectionPullback Λ k ck eV eW hk).app M) ≫
        (finiteSectionPullback Λ h ch eW eZ hh).app
          ((proEtaleRingModulePullback k RV RW ck).obj M) :=
  mateEquiv_symm_app_comp_leftAdjointCompIso_inv _ _ _ _ _ _ _ _ _ d
    (ProEtale.lowerStarComp (ModuleCat.{u + 1} Λ) h k) _ _ _
    (finiteSectionDirectImageIso_comp Λ h k ck ch eV eW eZ hk hh hhk d hd) M

end Composition

end AlgebraicGeometry.Scheme

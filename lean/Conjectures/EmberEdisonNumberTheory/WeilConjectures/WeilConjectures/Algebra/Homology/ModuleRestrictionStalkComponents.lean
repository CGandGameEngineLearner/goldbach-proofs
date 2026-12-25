/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.ModuleStalkFunctor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedHomMayerVietoris
public import Mathlib.Topology.Sheaves.Module
public import Mathlib.Geometry.RingedSpace.Stalks

/-!
# Componentwise stalk comparison for restriction

Linear stalk comparison maps for restriction of module sheaves to an open.

## References

* Stacks Project, Sheaves, Section 6.31, Lemma 6.31.1 (3)
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section
open CategoryTheory TopologicalSpace Opposite
universe u
noncomputable section
namespace AlgebraicGeometry

-- Check scalar compatibility on germs over one common neighborhood.  Keeping the
-- presheaf abstract avoids unfolding restriction and colimit module structures here.
private theorem stalkMap_smul_of_germ_smul {Y : TopCat.{u}}
    {R : Y.Presheaf CommRingCat.{u}} (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _))
    (y : Y) {S : Type u} [CommRing S] {P : Type u} [AddCommGroup P] [Module S P]
    (f : R.stalk y →+* S) (a : TopCat.Presheaf.stalk (C := Ab.{u}) (X := Y) M.presheaf y →+ P)
    (h : ∀ (V : Opens Y) (hy : y ∈ V) (r : R.obj (op V)) (m : M.obj (op V)),
      a (TopCat.Presheaf.germ M.presheaf V y hy (r • m)) =
        f (R.germ V y hy r) • a (TopCat.Presheaf.germ M.presheaf V y hy m))
    (r : R.stalk y) (m : TopCat.Presheaf.stalk (C := Ab.{u}) (X := Y) M.presheaf y) :
    a (r • m) = f r • a m := by
  obtain ⟨U, hyU, r, rfl⟩ := R.exists_germ_eq r
  obtain ⟨V, hyV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
  have hy : y ∈ U ⊓ V := ⟨hyU, hyV⟩
  rw [← R.germ_res_apply (homOfLE inf_le_left : U ⊓ V ⟶ U) y hy r,
    ← TopCat.Presheaf.germ_res_apply M.presheaf
      (homOfLE inf_le_right : U ⊓ V ⟶ V) y hy m,
    ← PresheafOfModules.germ_smul (R := R) M]
  exact h (U ⊓ V) hy _ _

-- Build the transported linear map with abstract modules, so checking linearity
-- does not unfold the stalk module instances.
private def restrictScalarsHomOfSemilinear {R S : CommRingCat.{u}} (e : R ≅ S)
    (M : ModuleCat.{u} R) (P : ModuleCat.{u} S) (a : M →+ P)
    (h : ∀ (r : R) (m : M), a (r • m) = e.hom r • a m) :
    (ModuleCat.restrictScalars e.inv.hom).obj M ⟶ P :=
  ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars e.inv.hom).obj M) (Y := P)
    { toFun := a
      map_add' := a.map_add
      map_smul' := fun r m ↦ by
        change a (e.inv r • m) = r • a m
        exact (h (e.inv r) m).trans
          (congrArg (fun t : S ↦ t • a m) (e.inv_hom_id_apply r)) }

/-- The restricted module sheaf of `F` on `W`, viewed as a module over `X.restrict`. -/
private abbrev restrictModule (X : RingedSpace.{u}) (W : Opens X)
    (F : SheafOfModules.{u} (moduleRings X)) : RingedSpace.Modules (X.restrict W.isOpenEmbedding) :=
  (W.sheafOfModulesEquivOver (moduleRings X)).functor.obj
    ((SheafOfModules.overFunctor (moduleRings X) W).obj F)

-- The cocone of germs of `F` at `x` over the neighborhoods of `x` in `W`.
private def restrictStalkCocone (X : RingedSpace.{u}) (W : Opens X) (x : X) (hx : x ∈ W)
    (F : SheafOfModules.{u} (moduleRings X)) :
    Limits.Cocone ((OpenNhds.inclusion (⟨x, hx⟩ : W)).op ⋙
      (restrictModule X W F).val.presheaf) where
  pt := TopCat.Presheaf.stalk (C := Ab.{u}) (X := X.carrier) F.val.presheaf x
  ι :=
    { app := fun (V : (OpenNhds (⟨x, hx⟩ : W))ᵒᵖ) ↦ AddCommGrpCat.ofHom <|
        AddMonoidHom.mk'
          (fun s ↦ TopCat.Presheaf.germ (C := Ab.{u}) (X := X.carrier)
            F.val.presheaf (W.isOpenEmbedding.isOpenMap.functor.obj V.unop.1)
            x ⟨⟨x, hx⟩, V.unop.2, rfl⟩ s)
          (fun s t ↦ map_add _ s t)
      naturality := by
        intro U V f
        ext s
        change TopCat.Presheaf.germ (C := Ab.{u}) (X := X.carrier)
          F.val.presheaf _ x _
            (F.val.presheaf.map (W.isOpenEmbedding.isOpenMap.functor.map
              (homOfLE f.unop.le : V.unop.1 ⟶ U.unop.1)).op s) = _
        exact TopCat.Presheaf.germ_res_apply (C := Ab.{u}) (X := X.carrier)
          F.val.presheaf
          (W.isOpenEmbedding.isOpenMap.functor.map
            (homOfLE f.unop.le : V.unop.1 ⟶ U.unop.1)) x ⟨⟨x, hx⟩, V.unop.2, rfl⟩ s }

-- The additive stalk comparison map for restriction.
private def restrictStalkHom (X : RingedSpace.{u}) (W : Opens X) (x : X) (hx : x ∈ W)
    (F : SheafOfModules.{u} (moduleRings X)) :
    TopCat.Presheaf.stalk (C := Ab.{u}) (X := (X.restrict W.isOpenEmbedding).carrier)
        (restrictModule X W F).val.presheaf ⟨x, hx⟩ ⟶
      TopCat.Presheaf.stalk (C := Ab.{u}) (X := X.carrier) F.val.presheaf x :=
  Limits.colimit.desc _ (restrictStalkCocone X W x hx F)

private theorem restrictStalkHom_germ (X : RingedSpace.{u}) (W : Opens X) (x : X)
    (hx : x ∈ W) (F : SheafOfModules.{u} (moduleRings X)) (V : Opens W)
    (hV : (⟨x, hx⟩ : W) ∈ V)
    (s : F.val.obj (op (W.isOpenEmbedding.isOpenMap.functor.obj V))) :
    restrictStalkHom X W x hx F (TopCat.Presheaf.germ (C := Ab.{u})
        (X := (X.restrict W.isOpenEmbedding).carrier)
        (restrictModule X W F).val.presheaf V ⟨x, hx⟩ hV s) =
      TopCat.Presheaf.germ (C := Ab.{u}) (X := X.carrier) F.val.presheaf
        (W.isOpenEmbedding.isOpenMap.functor.obj V) x ⟨⟨x, hx⟩, hV, rfl⟩ s :=
  ConcreteCategory.congr_hom
    (Limits.colimit.ι_desc (restrictStalkCocone X W x hx F) (op ⟨V, hV⟩)) s

/-- The stalk isomorphism for restriction, with the stalk of `X` at `x` as codomain. -/
private abbrev restrictStalkIso' (X : RingedSpace.{u}) (W : Opens X) (x : X) (hx : x ∈ W) :
    (X.restrict W.isOpenEmbedding).presheaf.stalk ⟨x, hx⟩ ≅ X.presheaf.stalk x :=
  X.toPresheafedSpace.restrictStalkIso W.isOpenEmbedding ⟨x, hx⟩

-- Comparing stalk module structures through restriction unfolds nested colimit instances.
private theorem restrictStalkHom_smul (X : RingedSpace.{u}) (W : Opens X) (x : X)
    (hx : x ∈ W) (F : SheafOfModules.{u} (moduleRings X))
    (r : (X.restrict W.isOpenEmbedding).presheaf.stalk ⟨x, hx⟩)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) (X := (X.restrict W.isOpenEmbedding).carrier)
      (restrictModule X W F).val.presheaf ⟨x, hx⟩) :
    restrictStalkHom X W x hx F (r • m) =
      (restrictStalkIso' X W x hx).hom r •
        restrictStalkHom X W x hx F m := by
  apply stalkMap_smul_of_germ_smul (R := (X.restrict W.isOpenEmbedding).presheaf)
    (restrictModule X W F).val ⟨x, hx⟩
    (restrictStalkIso' X W x hx).hom.hom
    (restrictStalkHom X W x hx F).hom
  intro V hy r m
  rw [restrictStalkHom_germ, restrictStalkHom_germ]
  have hr := X.toPresheafedSpace.restrictStalkIso_hom_eq_germ_apply
    W.isOpenEmbedding V ⟨x, hx⟩ hy r
  exact (PresheafOfModules.germ_smul (R := X.presheaf) F.val x
    (W.isOpenEmbedding.isOpenMap.functor.obj V) ⟨⟨x, hx⟩, hy, rfl⟩ r m).trans
      (congrArg (fun t : X.presheaf.stalk x ↦ t •
        TopCat.Presheaf.germ (C := Ab.{u}) (X := X.carrier) F.val.presheaf
          (W.isOpenEmbedding.isOpenMap.functor.obj V) x ⟨⟨x, hx⟩, hy, rfl⟩ m) hr.symm)

-- Comparing stalk module structures through restriction unfolds nested colimit instances.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Componentwise linear stalk comparison for restriction, with its germ formula.
-/
theorem exists_moduleRestrictionStalk_components (X : RingedSpace.{u}) (W : Opens X)
    (x : X) (hx : x ∈ W) :
    ∃ c : ∀ F : SheafOfModules.{u} (moduleRings X),
      (ModuleCat.restrictScalars
          (X.toPresheafedSpace.restrictStalkIso W.isOpenEmbedding ⟨x, hx⟩).inv.hom).obj
        ((RingedSpace.moduleStalkFunctor (X.restrict W.isOpenEmbedding) ⟨x, hx⟩).obj
          ((W.sheafOfModulesEquivOver (moduleRings X)).functor.obj
            ((SheafOfModules.overFunctor (moduleRings X) W).obj F))) ⟶
        (RingedSpace.moduleStalkFunctor X x).obj F,
      ∀ (F : SheafOfModules.{u} (moduleRings X)) (V : Opens W)
        (hV : (⟨x, hx⟩ : W) ∈ V)
        (s : F.val.obj (op (W.isOpenEmbedding.isOpenMap.functor.obj V))),
        (c F) (TopCat.Presheaf.germ (C := Ab.{u})
          (X := (X.restrict W.isOpenEmbedding).carrier)
          ((W.sheafOfModulesEquivOver (moduleRings X)).functor.obj
            ((SheafOfModules.overFunctor (moduleRings X) W).obj F)).val.presheaf
          V ⟨x, hx⟩ hV s) =
        TopCat.Presheaf.germ (C := Ab.{u}) (X := X.carrier) F.val.presheaf
          (W.isOpenEmbedding.isOpenMap.functor.obj V) x ⟨⟨x, hx⟩, hV, rfl⟩ s :=
  ⟨fun F ↦ restrictScalarsHomOfSemilinear (restrictStalkIso' X W x hx)
      ((RingedSpace.moduleStalkFunctor (X.restrict W.isOpenEmbedding) ⟨x, hx⟩).obj
        (restrictModule X W F))
      ((RingedSpace.moduleStalkFunctor X x).obj F) (restrictStalkHom X W x hx F).hom
      (restrictStalkHom_smul X W x hx F),
    fun F V hV s ↦ restrictStalkHom_germ X W x hx F V hV s⟩

end AlgebraicGeometry
end

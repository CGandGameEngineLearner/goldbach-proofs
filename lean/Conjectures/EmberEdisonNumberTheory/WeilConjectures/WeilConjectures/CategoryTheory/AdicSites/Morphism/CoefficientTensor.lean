/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatFixedTensorTriangulated
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorTriangulated
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorCommShift
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.RingedTopoiCanonicalTensorPullback

/-!
# Total tensor on the homotopy category of a site and its inverse image comparison

Source: Stacks Project, Tags 06YU, 07A4 and 0B56.

For a small site `T` and a commutative ring `A`, the sheaf tensor product of `A`-module
sheaves induces a total tensor bifunctor on the homotopy category of complexes. For a morphism
of sites `f : V → U` the canonical comparison `f^*(M ⊗ N) ≅ f^*M ⊗ f^*N` induces, for a fixed
complex `X`, an isomorphism `f^*(X ⊗ N) ≅ f^*X ⊗ f^*N` of functors of `N` on homotopy
categories, compatible with the shifts.

## Main definitions

- `Site.tensor`: the sheaf tensor product of `A`-module sheaves, as a curried bifunctor.
- `Site.homotopyTensor`: the induced total tensor on homotopy categories.
- `Morphism.tensorPullIso`: the canonical comparison `f^*(M ⊗ N) ≅ f^*M ⊗ f^*N`.
- `Morphism.complexTensorPullIso`: its total-complex version, natural in the second variable.
- `Morphism.homotopyTensorPullIso`: its homotopy-category version.

## Main statements

- `Morphism.homotopyTensorPullIso` commutes with the shifts.
- `Site.homotopyTensor_map_commShift`: tensoring with a fixed cochain map commutes with the
  shifts.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.NatTrans.CommShift

variable {C Q D : Type*} [Category C] [Category Q] [Category D] (A : Type*) [AddMonoid A]
  [HasShift C A] [HasShift Q A] [HasShift D A] {L : C ⥤ Q} [L.CommShift A]

/-- A natural transformation between functors out of `Q` commutes with the shifts as soon as
its precomposition with a functor `L : C ⥤ Q` which is surjective on objects does. -/
theorem of_whiskerLeft_of_surjective (hL : ∀ Y : Q, ∃ X : C, L.obj X = Y) {F G : Q ⥤ D}
    [F.CommShift A] [G.CommShift A] (τ : F ⟶ G)
    [NatTrans.CommShift (Functor.whiskerLeft L τ) A] : NatTrans.CommShift τ A where
  shift_comm a := by
    ext Y
    obtain ⟨X, rfl⟩ := hL Y
    have h := NatTrans.shift_app_comm (Functor.whiskerLeft L τ) a X
    simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerLeft_app, Category.assoc,
      ← τ.naturality_assoc] at h
    exact (cancel_epi _).1 h

/-- A natural transformation `τ` between functors out of `Q` commutes with the shifts if, up to
factorization isomorphisms commuting with the shifts, its precomposition with a functor
`L : C ⥤ Q` which is surjective on objects is a natural transformation commuting with the
shifts. -/
theorem of_whiskerLeft_eq (hL : ∀ Y : Q, ∃ X : C, L.obj X = Y) {F F' : Q ⥤ D} {G G' : C ⥤ D}
    [F.CommShift A] [F'.CommShift A] [G.CommShift A] [G'.CommShift A]
    (e : L ⋙ F ≅ G) (e' : L ⋙ F' ≅ G') [NatTrans.CommShift e.hom A]
    [NatTrans.CommShift e'.hom A] (τ : F ⟶ F') (σ : G ⟶ G') [NatTrans.CommShift σ A]
    (h : Functor.whiskerLeft L τ ≫ e'.hom = e.hom ≫ σ) :
    NatTrans.CommShift τ A := by
  have hτ : Functor.whiskerLeft L τ = e.hom ≫ σ ≫ e'.inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : NatTrans.CommShift (Functor.whiskerLeft L τ) A := by
    rw [hτ]
    infer_instance
  exact of_whiskerLeft_of_surjective A hL τ

end CategoryTheory.NatTrans.CommShift

namespace CategoryTheory.AdicSites

/-- The sheaf tensor product of `A`-module sheaves on a site, as a curried bifunctor. -/
abbrev Site.tensor (T : Site.{u}) (A : Type u) [CommRing A] :
    T.modules A ⥤ T.modules A ⥤ T.modules A :=
  SheafOfModules.KFlatFixedTensor.ordinaryTensor (T.ring A)

instance Site.tensor_additive (T : Site.{u}) (A : Type u) [CommRing A] :
    (T.tensor A).Additive :=
  SheafOfModules.KFlatFixedTensor.tensorAdditive _

instance Site.tensor_obj_additive (T : Site.{u}) (A : Type u) [CommRing A]
    (M : T.modules A) : ((T.tensor A).obj M).Additive :=
  SheafOfModules.KFlatFixedTensor.tensorObjAdditive _ M

instance Site.tensor_hasMapBifunctor (T : Site.{u}) (A : Type u) [CommRing A]
    (K L : CochainComplex (T.modules A) ℤ) : K.HasMapBifunctor L (T.tensor A) :=
  SheafOfModules.KFlatFixedTensor.tensorHasMapBifunctor _ K L

/-- The total tensor product on the homotopy category of `A`-module sheaves. -/
abbrev Site.homotopyTensor (T : Site.{u}) (A : Type u) [CommRing A] :
    HomotopyCategory (T.modules A) (.up ℤ) ⥤ HomotopyCategory (T.modules A) (.up ℤ) ⥤
      HomotopyCategory (T.modules A) (.up ℤ) :=
  (T.tensor A).bifunctorMapHomotopyCategory (.up ℤ) (.up ℤ) (.up ℤ)

/-- Tensoring with a fixed cochain map commutes with the shifts in the second variable. -/
instance Site.homotopyTensor_map_commShift (T : Site.{u}) (A : Type u) [CommRing A]
    {X Y : CochainComplex (T.modules A) ℤ} (φ : X ⟶ Y) :
    NatTrans.CommShift ((T.homotopyTensor A).map
      ((HomotopyCategory.quotient (T.modules A) (.up ℤ)).map φ)) ℤ :=
  NatTrans.CommShift.of_whiskerLeft_eq ℤ (fun Y ↦ ⟨Y.as, rfl⟩)
    (F := (T.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj X))
    (F' := (T.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj Y))
    ((T.tensor A).quotientCompBifunctorMapHomotopyObjIso (.up ℤ) (.up ℤ) (.up ℤ) X)
    ((T.tensor A).quotientCompBifunctorMapHomotopyObjIso (.up ℤ) (.up ℤ) (.up ℤ) Y) _
    (Functor.whiskerRight ((T.tensor A).map₂CochainComplex.map φ)
      (HomotopyCategory.quotient _ _)) rfl

/-- The finite quotient `A/I^(n+1)` as a module over the constant sheaf `A`. -/
abbrev Site.quotientModule (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) :
    T.modules A :=
  (ConstantCompletion.res (ConstantCompletion.quotient T.topology A I n)).obj
    (SheafOfModules.unit _)

variable {V U : Site.{u}}

/-- The canonical tensor comparison of the module inverse image, unique by its pure-tensor
normalization. -/
def Morphism.canonicalTensorComparison (f : Morphism V U) (A : Type u) [CommRing A] :
    SheafOfModules.CanonicalRingedTensorComparison (V.ring A) (U.ring A)
      (f.algebra.rings.obj (V.ring A)) f.inverse (f.algebra.algebra (V.ring A))
      (ConstantCompletion.constantMap f.algebra A) (f.modulePull A) (fun _ ↦ rfl) :=
  Classical.choice (SheafOfModules.canonicalRingedTensorComparison_existsUnique _ _ _ _ _ _ _ _
    f.direct f.adjunction (fun g ↦ by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)).1

/-- The canonical comparison `f^*(M ⊗ N) ≅ f^*M ⊗ f^*N`, normalized on pure tensors. -/
def Morphism.tensorPullIso (f : Morphism V U) (A : Type u) [CommRing A] (M N : V.modules A) :
    (f.modulePull A).obj (((V.tensor A).obj M).obj N) ≅
      ((U.tensor A).obj ((f.modulePull A).obj M)).obj ((f.modulePull A).obj N) :=
  (f.canonicalTensorComparison A).mu M N

/-- The comparison `f^* 𝒪 ≅ 𝒪`, normalized by the tensor comparison and the right unitors. -/
def Morphism.unitPullIso (f : Morphism V U) (A : Type u) [CommRing A] :
    (f.modulePull A).obj (SheafOfModules.unit (siteModuleRings (V.ring A))) ≅
      SheafOfModules.unit (siteModuleRings (U.ring A)) :=
  (SheafOfModules.canonicalRingedTensorComparison_unit _ _ _ _ _ _ _ _ (fun g ↦ by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    (f.canonicalTensorComparison A)).exists.choose

/-- The tensor comparison is compatible with the right unitors through `f^* 𝒪 ≅ 𝒪`. -/
theorem Morphism.tensorPullIso_unit (f : Morphism V U) (A : Type u) [CommRing A]
    (M : V.modules A) :
    (f.tensorPullIso A M (SheafOfModules.unit _)).hom ≫
        ((U.tensor A).obj ((f.modulePull A).obj M)).map (f.unitPullIso A).hom ≫
          ((SheafOfModules.monoidalCategory (U.ring A)).rightUnitor _).hom =
      (f.modulePull A).map ((SheafOfModules.monoidalCategory (V.ring A)).rightUnitor M).hom := by
  let := SheafOfModules.monoidalCategory (V.ring A)
  let := SheafOfModules.monoidalCategory (U.ring A)
  have h := (SheafOfModules.canonicalRingedTensorComparison_unit _ _ _ _ _ _ _ _ (fun g ↦ by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    (f.canonicalTensorComparison A)).exists.choose_spec M
  rw [MonoidalCategory.id_tensorHom] at h
  exact h

/-- The comparison `f^*(M ⊗ N) ≅ f^*M ⊗ f^*N` is natural in both variables. -/
theorem Morphism.tensorPullIso_naturality (f : Morphism V U) (A : Type u) [CommRing A]
    {M M' N N' : V.modules A} (a : M ⟶ M') (b : N ⟶ N') :
    (f.modulePull A).map (((V.tensor A).map a).app N ≫ ((V.tensor A).obj M').map b) ≫
        (f.tensorPullIso A M' N').hom =
      (f.tensorPullIso A M N).hom ≫
        (((U.tensor A).map ((f.modulePull A).map a)).app ((f.modulePull A).obj N) ≫
          ((U.tensor A).obj ((f.modulePull A).obj M')).map ((f.modulePull A).map b)) := by
  let := SheafOfModules.monoidalCategory (V.ring A)
  let := SheafOfModules.monoidalCategory (U.ring A)
  have h := (f.canonicalTensorComparison A).naturality a b
  simp only [MonoidalCategory.tensorHom_def] at h
  exact h

/-- The inverse comparison `f^*M ⊗ f^*N ≅ f^*(M ⊗ N)` is natural in both variables. -/
@[reassoc]
theorem Morphism.tensorPullIso_inv_naturality (f : Morphism V U) (A : Type u) [CommRing A]
    {M M' N N' : V.modules A} (a : M ⟶ M') (b : N ⟶ N') :
    ((U.tensor A).map ((f.modulePull A).map a)).app ((f.modulePull A).obj N) ≫
        ((U.tensor A).obj ((f.modulePull A).obj M')).map ((f.modulePull A).map b) ≫
          (f.tensorPullIso A M' N').inv =
      (f.tensorPullIso A M N).inv ≫
        (f.modulePull A).map (((V.tensor A).map a).app N ≫ ((V.tensor A).obj M').map b) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq,
    f.tensorPullIso_naturality, Category.assoc]

/-- The chain map `f^*X ⊗ f^*N ⟶ f^*(X ⊗ N)` given on each summand by the inverse of the
module comparison. -/
def Morphism.complexTensorPullInv (f : Morphism V U) (A : Type u) [CommRing A]
    (X N : CochainComplex (V.modules A) ℤ) :
    HomologicalComplex.mapBifunctor (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) (U.tensor A) (.up ℤ) ⟶
      ((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj
        (HomologicalComplex.mapBifunctor X N (V.tensor A) (.up ℤ)) :=
  letI := SheafOfModules.monoidalCategory (V.ring A)
  letI := SheafOfModules.monoidalCategory (U.ring A)
  letI : MonoidalPreadditive (V.modules A) := SheafOfModules.ringedTensorPreadditive _
  letI : MonoidalPreadditive (U.modules A) := SheafOfModules.ringedTensorPreadditive _
  tensorPullbackTotal (f.modulePull A) (f.tensorPullIso A)
    (f.canonicalTensorComparison A).naturality X N

/-- The total comparison is invertible, since `f^*` preserves the coproducts. -/
instance Morphism.isIso_complexTensorPullInv (f : Morphism V U) (A : Type u) [CommRing A]
    (X N : CochainComplex (V.modules A) ℤ) : IsIso (f.complexTensorPullInv A X N) := by
  let := SheafOfModules.monoidalCategory (V.ring A)
  let := SheafOfModules.monoidalCategory (U.ring A)
  let : MonoidalPreadditive (V.modules A) := SheafOfModules.ringedTensorPreadditive _
  let : MonoidalPreadditive (U.modules A) := SheafOfModules.ringedTensorPreadditive _
  exact tensorPullbackTotal_isIso (f.modulePull A) (f.tensorPullIso A)
    (f.canonicalTensorComparison A).naturality (f.modulePush A) (f.moduleAdjunction A) X N

/-- On each summand `f^*X^p ⊗ f^*N^q` the total chain map is the inverse module comparison. -/
@[reassoc]
theorem Morphism.ι_complexTensorPullInv (f : Morphism V U) (A : Type u) [CommRing A]
    (X N : CochainComplex (V.modules A) ℤ) (p q n : ℤ) (h : p + q = n) :
    CochainComplex.ιMapBifunctor (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) (U.tensor A) p q n h ≫
        (f.complexTensorPullInv A X N).f n =
      (f.tensorPullIso A (X.X p) (N.X q)).inv ≫
        (f.modulePull A).map (CochainComplex.ιMapBifunctor X N (V.tensor A) p q n h) := by
  dsimp only [complexTensorPullInv, tensorPullbackTotal, tensorPullbackTotalComponent]
  exact HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

/-- On each summand the inverse of the total chain map is the module comparison. -/
@[reassoc]
theorem Morphism.map_ι_complexTensorPullInv_inv (f : Morphism V U) (A : Type u) [CommRing A]
    (X N : CochainComplex (V.modules A) ℤ) (p q n : ℤ) (h : p + q = n) :
    (f.modulePull A).map (CochainComplex.ιMapBifunctor X N (V.tensor A) p q n h) ≫
        (inv (f.complexTensorPullInv A X N)).f n =
      (f.tensorPullIso A (X.X p) (N.X q)).hom ≫
        CochainComplex.ιMapBifunctor (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) (U.tensor A) p q n h := by
  apply (cancel_mono ((f.complexTensorPullInv A X N).f n)).1
  erw [Category.assoc, ← HomologicalComplex.comp_f, IsIso.inv_hom_id, HomologicalComplex.id_f,
    Category.comp_id, Category.assoc, f.ι_complexTensorPullInv, Iso.hom_inv_id_assoc]

/-- The chain map `f^*X ⊗ f^*N ⟶ f^*(X ⊗ N)` is natural in `N`. -/
@[reassoc]
theorem Morphism.complexTensorPullInv_naturality (f : Morphism V U) (A : Type u) [CommRing A]
    (X : CochainComplex (V.modules A) ℤ) {N N' : CochainComplex (V.modules A) ℤ}
    (g : N ⟶ N') :
    HomologicalComplex.mapBifunctorMap
          (𝟙 (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X))
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).map g) (U.tensor A) (.up ℤ) ≫
        f.complexTensorPullInv A X N' =
      f.complexTensorPullInv A X N ≫
        ((f.modulePull A).mapHomologicalComplex (.up ℤ)).map
          (HomologicalComplex.mapBifunctorMap (𝟙 X) g (V.tensor A) (.up ℤ)) := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.ι_mapBifunctorMap_assoc, f.ι_complexTensorPullInv,
    f.ι_complexTensorPullInv_assoc]
  have := f.tensorPullIso_inv_naturality_assoc A (𝟙 (X.X p)) (g.f q)
    ((f.modulePull A).map (CochainComplex.ιMapBifunctor X N' (V.tensor A) p q n h))
  simp only [Functor.map_id, NatTrans.id_app, Category.id_comp] at this
  erw [HomologicalComplex.id_f, Functor.map_id, NatTrans.id_app, Category.id_comp, this]
  congr 1
  erw [Functor.mapHomologicalComplex_map_f, ← Functor.map_comp, ← Functor.map_comp,
    HomologicalComplex.ι_mapBifunctorMap]
  simp

/-- The total-complex comparison `f^*(X ⊗ N) ≅ f^*X ⊗ f^*N`, natural in the complex `N`. -/
def Morphism.complexTensorPullIso (f : Morphism V U) (A : Type u) [CommRing A]
    (X : CochainComplex (V.modules A) ℤ) :
    (V.tensor A).map₂CochainComplex.obj X ⋙ (f.modulePull A).mapHomologicalComplex (.up ℤ) ≅
      (f.modulePull A).mapHomologicalComplex (.up ℤ) ⋙
        (U.tensor A).map₂CochainComplex.obj
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X) :=
  (NatIso.ofComponents (fun N ↦ @asIso _ _ _ _ (f.complexTensorPullInv A X N)
      (f.isIso_complexTensorPullInv A X N))
    (fun g ↦ f.complexTensorPullInv_naturality A X g)).symm

/-- On each summand `X^p ⊗ N^q` the total-complex comparison is the module comparison. -/
theorem Morphism.ι_complexTensorPullIso_hom (f : Morphism V U) (A : Type u) [CommRing A]
    (X N : CochainComplex (V.modules A) ℤ) (p q n : ℤ) (h : p + q = n) :
    (f.modulePull A).map (CochainComplex.ιMapBifunctor X N (V.tensor A) p q n h) ≫
        ((f.complexTensorPullIso A X).hom.app N).f n =
      (f.tensorPullIso A (X.X p) (N.X q)).hom ≫
        CochainComplex.ιMapBifunctor (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) (U.tensor A) p q n h :=
  f.map_ι_complexTensorPullInv_inv A X N p q n h

/-- The inverse of the total-complex comparison is the summandwise chain map. -/
theorem Morphism.complexTensorPullIso_inv_app (f : Morphism V U) (A : Type u) [CommRing A]
    (X N : CochainComplex (V.modules A) ℤ) :
    (f.complexTensorPullIso A X).inv.app N = f.complexTensorPullInv A X N := rfl

/-- The chain map `f^*X ⊗ f^*N ⟶ f^*(X ⊗ N)` commutes with the shifts in `N`. -/
theorem Morphism.complexTensorPullInv_shift (f : Morphism V U) (A : Type u) [CommRing A]
    (X N : CochainComplex (V.modules A) ℤ) (a : ℤ) :
    HomologicalComplex.mapBifunctorMap (𝟙 (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X))
        ((((f.modulePull A).mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app N)
        (U.tensor A) (.up ℤ) ≫
      (CochainComplex.mapBifunctorShift₂Iso
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) (U.tensor A) a).hom ≫
      (shiftFunctor _ a).map (f.complexTensorPullInv A X N) =
    f.complexTensorPullInv A X (N⟦a⟧) ≫
      ((f.modulePull A).mapHomologicalComplex (.up ℤ)).map
        (CochainComplex.mapBifunctorShift₂Iso X N (V.tensor A) a).hom ≫
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app
        (HomologicalComplex.mapBifunctor X N (V.tensor A) (.up ℤ)) := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  have h' : p + q = n := h
  simp only [HomologicalComplex.comp_f]
  rw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  simp only [HomologicalComplex.id_f, Functor.map_id, NatTrans.id_app, Category.id_comp,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
  erw [CochainComplex.ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ h' (q + a) (n + a) rfl rfl]
  rw [CochainComplex.shiftFunctor_map_f']
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Iso.refl_inv, Linear.units_smul_comp, Category.assoc, Category.comp_id,
    f.ι_complexTensorPullInv]
  erw [Functor.map_id, Category.id_comp, f.ι_complexTensorPullInv_assoc, Category.comp_id,
    Functor.mapHomologicalComplex_map_f, ← Functor.map_comp,
    CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _ h' (q + a) (n + a) rfl rfl]
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Iso.refl_inv, Category.comp_id, Functor.map_units_smul, Linear.comp_units_smul]
  erw [Functor.map_id, Category.id_comp]
  rfl

/-- The inverse total-complex comparison commutes with the shifts. -/
instance Morphism.complexTensorPullIso_inv_commShift (f : Morphism V U) (A : Type u)
    [CommRing A] (X : CochainComplex (V.modules A) ℤ) :
    NatTrans.CommShift (f.complexTensorPullIso A X).inv ℤ where
  shift_comm a := by
    ext N : 2
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app, Category.assoc]
    exact f.complexTensorPullInv_shift A X N a

/-- The total-complex comparison commutes with the shifts. -/
instance Morphism.complexTensorPullIso_commShift (f : Morphism V U) (A : Type u)
    [CommRing A] (X : CochainComplex (V.modules A) ℤ) :
    NatTrans.CommShift (f.complexTensorPullIso A X).hom ℤ :=
  have : NatTrans.CommShift (f.complexTensorPullIso A X).symm.hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (f.complexTensorPullIso A X).inv ℤ)
  inferInstanceAs (NatTrans.CommShift (f.complexTensorPullIso A X).symm.inv ℤ)

/-- The factorization of `N ↦ f^*(X ⊗ N)` on homotopy categories through complexes. -/
def Morphism.quotientCompHomotopyTensorPullIso (f : Morphism V U) (A : Type u) [CommRing A]
    (X : CochainComplex (V.modules A) ℤ) :
    HomotopyCategory.quotient _ _ ⋙ ((V.homotopyTensor A).obj
        ((HomotopyCategory.quotient _ _).obj X) ⋙ (f.modulePull A).mapHomotopyCategory (.up ℤ)) ≅
      ((V.tensor A).map₂CochainComplex.obj X ⋙
        (f.modulePull A).mapHomologicalComplex (.up ℤ)) ⋙ HomotopyCategory.quotient _ _ :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    ((V.tensor A).quotientCompBifunctorMapHomotopyObjIso (.up ℤ) (.up ℤ) (.up ℤ) X) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((f.modulePull A).mapHomotopyCategoryFactors (.up ℤ)) ≪≫
    (Functor.associator _ _ _).symm

/-- The factorization of `N ↦ f^*X ⊗ f^*N` on homotopy categories through complexes. -/
def Morphism.quotientCompPullHomotopyTensorIso (f : Morphism V U) (A : Type u) [CommRing A]
    (X : CochainComplex (V.modules A) ℤ) :
    HomotopyCategory.quotient _ _ ⋙ ((f.modulePull A).mapHomotopyCategory (.up ℤ) ⋙
        (U.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X))) ≅
      ((f.modulePull A).mapHomologicalComplex (.up ℤ) ⋙
        (U.tensor A).map₂CochainComplex.obj
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)) ⋙
        HomotopyCategory.quotient _ _ :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((f.modulePull A).mapHomotopyCategoryFactors (.up ℤ)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((U.tensor A).quotientCompBifunctorMapHomotopyObjIso
      (.up ℤ) (.up ℤ) (.up ℤ) (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)) ≪≫
    (Functor.associator _ _ _).symm

/-- The factorization isomorphism commutes with the shifts. -/
instance Morphism.quotientCompHomotopyTensorPullIso_commShift (f : Morphism V U) (A : Type u)
    [CommRing A] (X : CochainComplex (V.modules A) ℤ) :
    NatTrans.CommShift (f.quotientCompHomotopyTensorPullIso A X).hom ℤ := by
  dsimp only [quotientCompHomotopyTensorPullIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  infer_instance

/-- The factorization isomorphism commutes with the shifts. -/
instance Morphism.quotientCompPullHomotopyTensorIso_commShift (f : Morphism V U) (A : Type u)
    [CommRing A] (X : CochainComplex (V.modules A) ℤ) :
    NatTrans.CommShift (f.quotientCompPullHomotopyTensorIso A X).hom ℤ := by
  dsimp only [quotientCompPullHomotopyTensorIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  infer_instance

/-- The homotopy-category comparison `f^*(X ⊗ N) ≅ f^*X ⊗ f^*N`, natural in `N`. -/
def Morphism.homotopyTensorPullIso (f : Morphism V U) (A : Type u) [CommRing A]
    (X : CochainComplex (V.modules A) ℤ) :
    (V.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj X) ⋙
        (f.modulePull A).mapHomotopyCategory (.up ℤ) ≅
      (f.modulePull A).mapHomotopyCategory (.up ℤ) ⋙
        (U.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)) :=
  Quotient.natIsoLift _ (f.quotientCompHomotopyTensorPullIso A X ≪≫
    Functor.isoWhiskerRight (f.complexTensorPullIso A X) (HomotopyCategory.quotient _ _) ≪≫
    (f.quotientCompPullHomotopyTensorIso A X).symm)

/-- On complexes, the homotopy-category comparison is the total-complex comparison. -/
theorem Morphism.homotopyTensorPullIso_hom_app (f : Morphism V U) (A : Type u) [CommRing A]
    (X N : CochainComplex (V.modules A) ℤ) :
    (f.homotopyTensorPullIso A X).hom.app ((HomotopyCategory.quotient _ _).obj N) =
      (HomotopyCategory.quotient _ _).map ((f.complexTensorPullIso A X).hom.app N) := by
  dsimp only [homotopyTensorPullIso, Quotient.natIsoLift]
  erw [Quotient.natTransLift_app]
  have h : ((f.modulePull A).mapHomotopyCategoryFactors (.up ℤ)).inv.app N = 𝟙 _ := rfl
  simp only [Functor.comp_obj, Functor.mapHomotopyCategory_obj, quotientCompHomotopyTensorPullIso,
    Functor.quotientCompBifunctorMapHomotopyObjIso, Functor.isoWhiskerRight_refl, Iso.refl_trans,
    quotientCompPullHomotopyTensorIso, Functor.isoWhiskerLeft_refl, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv, NatTrans.comp_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Functor.mapHomotopyCategoryFactors_hom_app, Functor.whiskerRight_app, h, Functor.map_id,
    Category.comp_id, Category.id_comp]
  exact Category.id_comp _

/-- The homotopy-category comparison commutes with the shifts. -/
instance Morphism.homotopyTensorPullIso_commShift (f : Morphism V U) (A : Type u)
    [CommRing A] (X : CochainComplex (V.modules A) ℤ) :
    NatTrans.CommShift (f.homotopyTensorPullIso A X).hom ℤ :=
  NatTrans.CommShift.of_whiskerLeft_eq ℤ (fun Y ↦ ⟨Y.as, rfl⟩)
    (f.quotientCompHomotopyTensorPullIso A X) (f.quotientCompPullHomotopyTensorIso A X) _
    (Functor.whiskerRight (f.complexTensorPullIso A X).hom (HomotopyCategory.quotient _ _)) (by
      ext N
      dsimp only [Functor.comp_obj, NatTrans.comp_app, Functor.whiskerLeft_app]
      erw [Quotient.natTransLift_app]
      simp)

end CategoryTheory.AdicSites

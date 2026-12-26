import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSMkAffine
import Mathlib.CategoryTheory.Sites.Point.Monoidal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.Point.ConstantSheaf
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Finite.Isotypic
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIncD1
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.GeometricPointFieldExtensionIso
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.FundamentalGroup.GeometricFiber

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIncComplex
section
universe uReassocAstraIncComplex vReassocAstraIncComplex
open CategoryTheory in
private theorem gouReassocAstraIncComplexId {C : Type uReassocAstraIncComplex} [Category.{vReassocAstraIncComplex} C] {X Y T : C}
    {a : X ⟶ Y} {b : Y ⟶ X} (e : a ≫ b = 𝟙 X) (k : X ⟶ T) :
    a ≫ b ≫ k = k := by
  simpa only [Category.assoc, Category.id_comp] using congrArg (fun m => m ≫ k) e

open CategoryTheory in
private theorem gouReassocAstraIncComplexOne {C : Type uReassocAstraIncComplex} [Category.{vReassocAstraIncComplex} C] {X Y Z T : C}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    (e : a ≫ b = c) (k : Z ⟶ T) :
    a ≫ b ≫ k = c ≫ k := by
  simpa only [Category.assoc] using congrArg (fun m => m ≫ k) e

open CategoryTheory in
private theorem gouReassocAstraIncComplexTwo {C : Type uReassocAstraIncComplex} [Category.{vReassocAstraIncComplex} C] {X Y Y' Z T : C}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z}
    (e : a ≫ b = c ≫ d) (k : Z ⟶ T) :
    a ≫ b ≫ k = c ≫ d ≫ k := by
  simpa only [Category.assoc] using congrArg (fun m => m ≫ k) e






open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouGWXMod2TruncatedSimplexExact
open GouGWXOnePointD1Stalk
open GouGWXOnePointD1FactorAndDescent
open AstraIncD1
open GouGWXOnePointSheafComplex
open AstraIncJ
open scoped Etale MonoidalCategory


namespace AstraIncComplex


noncomputable section


universe u


variable {k : Type u} [Field k]
variable (L : ℕ × ℕ) {s : ℕ} (a b : Fin s → Polynomial k) (D : Polynomial k) (hs : 1 ≤ s)


abbrev A₂ : Type (u + 2) := ModuleCat.{u + 1} Λ₂.{u}





lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl


lemma Λ₂_eq_zero_or_one (x : Λ₂.{u}) : x = 0 ∨ x = 1 := by
  rcases zmod2_eq_zero_or_one x.down with h | h
  · left; exact ULift.ext_iff.mpr h
  · right; exact ULift.ext_iff.mpr h



lemma eq_id_of_isIso_unit_A₂ (f : 𝟙_ A₂.{u} ⟶ 𝟙_ A₂.{u}) [IsIso f] : f = 𝟙 (𝟙_ A₂.{u}) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h1 : f (1 : Λ₂.{u}) = 1 := by
    rcases Λ₂_eq_zero_or_one (f (1 : Λ₂.{u})) with h0 | h1
    · exfalso
      have hinv := congrArg (fun g : 𝟙_ A₂.{u} ⟶ 𝟙_ A₂.{u} ↦ g (1 : Λ₂.{u})) (IsIso.hom_inv_id f)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        h0, map_zero] at hinv
      exact (show (1 : Λ₂.{u}) ≠ 0 from fun h ↦ by
        have := congrArg ULift.down h; exact one_ne_zero this) hinv.symm
    · exact h1
  rcases Λ₂_eq_zero_or_one x with rfl | rfl
  · simp
  · simp [h1]



lemma eq_of_isIso_of_iso_unit_A₂ {M N : A₂.{u}} (eM : M ≅ 𝟙_ A₂.{u}) (eN : N ≅ 𝟙_ A₂.{u})
    (f g : M ⟶ N) [IsIso f] [IsIso g] : f = g := by
  have hf := eq_id_of_isIso_unit_A₂ (eM.inv ≫ f ≫ eN.hom)
  have hg := eq_id_of_isIso_unit_A₂ (eM.inv ≫ g ≫ eN.hom)
  exact (cancel_epi eM.inv).mp ((cancel_mono eN.hom).mp (by
    simpa only [Category.assoc] using hf.trans hg.symm))



def constantSheafStalkIso {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) :
    (Scheme.pointSmallEtale s).sheafFiber.obj (𝟙_ (Sheaf X.smallEtaleTopology A₂.{u})) ≅ 𝟙_ A₂.{u} :=
  haveI : PreservesFilteredColimitsOfSize.{u, u} (forget A₂.{u}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} (forget A₂.{u})
  (Scheme.pointSmallEtale s).sheafFiberConstantSheafIso (𝟙_ A₂.{u})



lemma eq_of_isIso_constantSheaf_A₂ {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology A₂.{u}}
    (eF : F ≅ 𝟙_ (Sheaf X.smallEtaleTopology A₂.{u}))
    (eG : G ≅ 𝟙_ (Sheaf X.smallEtaleTopology A₂.{u}))
    (φ ψ : F ⟶ G) [IsIso φ] [IsIso ψ] : φ = ψ := by
  apply sub_eq_zero.mp
  refine eq_zero_of_uliftSheafFiber_map_eq_zero (φ - ψ) fun x ↦ ?_
  have hsub : ((X.uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).map (φ - ψ) =
      ((X.uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).map φ -
      ((X.uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).map ψ := by
    let α₁ := (Functor.Elements.π (X.uliftPointSmallEtale x).fiber).op.whiskerLeft φ.hom
    let α₂ := (Functor.Elements.π (X.uliftPointSmallEtale x).fiber).op.whiskerLeft ψ.hom
    have hwhisk : (Functor.Elements.π (X.uliftPointSmallEtale x).fiber).op.whiskerLeft (φ - ψ).hom =
        α₁ - α₂ := by ext j; rfl
    have hcolim : colimMap (α₁ - α₂) = colimMap α₁ - colimMap α₂ :=
      colimit.hom_ext fun j ↦ by
        rw [Preadditive.comp_sub, ι_colimMap, ι_colimMap, ι_colimMap]
        exact Preadditive.sub_comp _ _ _
    exact (congrArg colimMap hwhisk).trans hcolim
  rw [hsub, sub_eq_zero]
  let y := X.algClosurePoint x
  have eF' : ((X.uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj F ≅ 𝟙_ A₂.{u} :=
    ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).app F ≪≫
      (Scheme.pointSmallEtale y).sheafFiber.mapIso eF ≪≫ constantSheafStalkIso y
  have eG' : ((X.uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj G ≅ 𝟙_ A₂.{u} :=
    ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).app G ≪≫
      (Scheme.pointSmallEtale y).sheafFiber.mapIso eG ≪≫ constantSheafStalkIso y
  exact eq_of_isIso_of_iso_unit_A₂ eF' eG' _ _




lemma constantSheafStalkTransition_comp_η {Z P : Scheme.{u}} (π : P ⟶ Z) [IsFinite π]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ P) :
    constantSheafStalkTransition (Λ := Λ₂.{u}) π s ≫
      (constantSheafStalkIso s).hom = (constantSheafStalkIso (s ≫ π)).hom := by
  have : IsIso (constantSheafStalkTransition (Λ := Λ₂.{u}) π s) :=
    Etale.isIso_sheafFiber_map_ε_comp_stalkRestrict (Λ := Λ₂.{u}) π s
  have h := eq_id_of_isIso_unit_A₂
    ((constantSheafStalkIso (s ≫ π)).inv ≫
      constantSheafStalkTransition (Λ := Λ₂.{u}) π s ≫ (constantSheafStalkIso s).hom)
  calc constantSheafStalkTransition (Λ := Λ₂.{u}) π s ≫ (constantSheafStalkIso s).hom
      = (constantSheafStalkIso (s ≫ π)).hom ≫
          ((constantSheafStalkIso (s ≫ π)).inv ≫
            constantSheafStalkTransition (Λ := Λ₂.{u}) π s ≫ (constantSheafStalkIso s).hom) := by
          rw [Iso.hom_inv_id_assoc]
    _ = (constantSheafStalkIso (s ≫ π)).hom := by rw [h, Category.comp_id]






def openImmersionConstCounit {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    (j)_!open[A₂.{u}].obj (𝟙_ (Sheaf U.smallEtaleTopology A₂.{u})) ⟶
      𝟙_ (Sheaf X.smallEtaleTopology A₂.{u}) :=
  (j)_!open[A₂.{u}].map (Functor.Monoidal.εIso (j)^*[A₂.{u}]).hom ≫
    (Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} j).counit.app (𝟙_ _)



instance isIso_upperStar_map_openImmersionConstCounit {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] :
    IsIso ((j)^*[A₂.{u}].map (openImmersionConstCounit j)) := by
  rw [openImmersionConstCounit, Functor.map_comp]
  have : IsIso ((j)^*[A₂.{u}].map
      ((Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} j).counit.app
        (𝟙_ (Sheaf X.smallEtaleTopology A₂.{u})))) := by
    have hcomp := (Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} j).right_triangle_components
      (𝟙_ (Sheaf X.smallEtaleTopology A₂.{u}))
    have : IsIso ((Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} j).unit.app ((j)^*[A₂.{u}].obj (𝟙_ _)) ≫
        (j)^*[A₂.{u}].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} j).counit.app (𝟙_ _))) := by
      rw [hcomp]; exact IsIso.id _
    exact IsIso.of_isIso_comp_left
      ((Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} j).unit.app ((j)^*[A₂.{u}].obj (𝟙_ _))) _
  infer_instance




instance isIso_sheafFiber_map_openImmersionConstCounit {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (sU : Spec (.of Ω) ⟶ U) :
    IsIso ((Scheme.pointSmallEtale (sU ≫ j)).sheafFiber.map (openImmersionConstCounit j)) := by
  have hnat := (Etale.upperStarCompSheafFiberIso A₂.{u} j sU).hom.naturality (openImmersionConstCounit j)
  dsimp only [Functor.comp_map] at hnat
  have : IsIso ((Etale.upperStarCompSheafFiberIso A₂.{u} j sU).hom.app _ ≫
      (Scheme.pointSmallEtale (sU ≫ j)).sheafFiber.map (openImmersionConstCounit j)) := by
    rw [← hnat]; infer_instance
  exact IsIso.of_isIso_comp_left ((Etale.upperStarCompSheafFiberIso A₂.{u} j sU).hom.app _) _




lemma finiteOpenComparison_comp_counit_eq {U P I Pbar : Scheme.{u}}
    (jU : U ⟶ P) [IsOpenImmersion jU]
    (ϖ : U ⟶ I) [IsFinite ϖ]
    (ϖbar : P ⟶ Pbar) [IsFinite ϖbar]
    (jI : I ⟶ Pbar) [IsOpenImmersion jI]
    (sq : IsPullback jU ϖ ϖbar jI) :
    (jI)_!open[A₂.{u}].map (Functor.LaxMonoidal.ε (ϖ)_*[A₂.{u}]) ≫
      (Etale.finiteOpenComparison A₂.{u} sq).app (𝟙_ _) ≫
      (ϖbar)_*[A₂.{u}].map (openImmersionConstCounit jU) =
    openImmersionConstCounit jI ≫ Functor.LaxMonoidal.ε (ϖbar)_*[A₂.{u}] := by
  have : IsIso (Etale.baseChangeMap A₂.{u} sq.toCommSq) :=
    Etale.isIso_baseChangeMap_of_isFinite A₂.{u} sq
  apply ((Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jI).homEquiv _ _).injective
  apply (cancel_mono ((Etale.baseChangeMap A₂.{u} sq.toCommSq).app (𝟙_ _))).mp
  apply ((Etale.upperStarLowerStarAdjunction A₂.{u} ϖ).homEquiv _ _).symm.injective
  have hLHS_iso : IsIso (((Etale.upperStarLowerStarAdjunction A₂.{u} ϖ).homEquiv _ _).symm
      (((Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jI).homEquiv _ _)
        ((jI)_!open[A₂.{u}].map (Functor.LaxMonoidal.ε (ϖ)_*[A₂.{u}]) ≫
          (Etale.finiteOpenComparison A₂.{u} sq).app (𝟙_ _) ≫
          (ϖbar)_*[A₂.{u}].map (openImmersionConstCounit jU)) ≫
        (Etale.baseChangeMap A₂.{u} sq.toCommSq).app (𝟙_ _))) := by
    have h1 : ((Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jI).homEquiv _ _)
        ((jI)_!open[A₂.{u}].map (Functor.LaxMonoidal.ε (ϖ)_*[A₂.{u}]) ≫
          (Etale.finiteOpenComparison A₂.{u} sq).app (𝟙_ _) ≫
          (ϖbar)_*[A₂.{u}].map (openImmersionConstCounit jU)) ≫
        (Etale.baseChangeMap A₂.{u} sq.toCommSq).app (𝟙_ _) =
        Functor.LaxMonoidal.ε (ϖ)_*[A₂.{u}] ≫
          (ϖ)_*[A₂.{u}].map
            ((Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jU).unit.app (𝟙_ _) ≫
              (jU)^*[A₂.{u}].map (openImmersionConstCounit jU)) := by
      simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
      have hnat_u := (Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jI).unit.naturality
        (Functor.LaxMonoidal.ε (ϖ)_*[A₂.{u}])
      dsimp only [Functor.id_map, Functor.comp_map] at hnat_u
      rw [← (gouReassocAstraIncComplexTwo hnat_u)]
      have hfc : (Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jI).unit.app
            ((ϖ)_*[A₂.{u}].obj (𝟙_ _)) ≫
          (jI)^*[A₂.{u}].map ((Etale.finiteOpenComparison A₂.{u} sq).app (𝟙_ _)) =
          (Etale.finiteOpenComparisonAux A₂.{u} sq).app (𝟙_ _) := by
        dsimp [Etale.finiteOpenComparison]
        rw [Functor.map_comp]
        have hnat_fc := (Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jI).unit.naturality
          ((Etale.finiteOpenComparisonAux A₂.{u} sq).app (𝟙_ _))
        dsimp only [Functor.id_map, Functor.comp_map] at hnat_fc
        rw [← (gouReassocAstraIncComplexTwo hnat_fc)]
        dsimp only [Functor.comp_obj]
        rw [(Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jI).right_triangle_components]
        exact Category.comp_id ((Etale.finiteOpenComparisonAux A₂.{u} sq).app (𝟙_ _))
      rw [(gouReassocAstraIncComplexOne hfc)]
      dsimp [Etale.finiteOpenComparisonAux]
      have hnat := (Etale.baseChangeMap A₂.{u} sq.toCommSq).naturality (openImmersionConstCounit jU)
      dsimp only [Functor.comp_map] at hnat
      rw [Category.assoc, hnat, ← NatTrans.comp_app_assoc, IsIso.inv_hom_id, NatTrans.id_app,
        Category.id_comp, ← Functor.map_comp]
    rw [h1, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc]
    have hnat_c := (Etale.upperStarLowerStarAdjunction A₂.{u} ϖ).counit.naturality
      ((Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jU).unit.app (𝟙_ _) ≫
        (jU)^*[A₂.{u}].map (openImmersionConstCounit jU))
    dsimp only [Functor.id_map, Functor.comp_map] at hnat_c
    rw [hnat_c, ← Category.assoc ((ϖ)^*[A₂.{u}].map _)]
    dsimp only [Functor.id_obj]
    rw [Adjunction.map_ε_comp_counit_app_unit]
    infer_instance
  have hRHS_iso : IsIso (((Etale.upperStarLowerStarAdjunction A₂.{u} ϖ).homEquiv _ _).symm
      (((Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jI).homEquiv _ _)
        (openImmersionConstCounit jI ≫ Functor.LaxMonoidal.ε (ϖbar)_*[A₂.{u}]) ≫
        (Etale.baseChangeMap A₂.{u} sq.toCommSq).app (𝟙_ _))) := by
    have h2 : ((Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jI).homEquiv _ _)
        (openImmersionConstCounit jI ≫ Functor.LaxMonoidal.ε (ϖbar)_*[A₂.{u}]) =
        (Functor.Monoidal.εIso (jI)^*[A₂.{u}]).hom ≫
          (jI)^*[A₂.{u}].map (Functor.LaxMonoidal.ε (ϖbar)_*[A₂.{u}]) := by
      simp only [Adjunction.homEquiv_unit, openImmersionConstCounit, Functor.map_comp, Category.assoc]
      have hnat_u := (Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jI).unit.naturality
        (Functor.Monoidal.εIso (jI)^*[A₂.{u}]).hom
      dsimp only [Functor.id_map, Functor.comp_map] at hnat_u
      rw [← (gouReassocAstraIncComplexTwo hnat_u),
        (Etale.openImmersionLowerShriekUpperStarAdjunction A₂.{u} jI).right_triangle_components_assoc]
    rw [h2]
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    rw [Etale.upperStar_map_baseChangeMap_app_counit A₂.{u} sq.toCommSq (𝟙_ _)]
    have hnat := (Etale.squareUpperStarIso A₂.{u} sq.toCommSq).hom.naturality
      (Functor.LaxMonoidal.ε (ϖbar)_*[A₂.{u}])
    dsimp only [Functor.comp_map] at hnat
    rw [← Category.assoc ((ϖ)^*[A₂.{u}].map ((jI)^*[A₂.{u}].map _)), hnat, Category.assoc,
      ← Functor.map_comp, Adjunction.map_ε_comp_counit_app_unit]
    infer_instance
  exact eq_of_isIso_constantSheaf_A₂
    (Functor.Monoidal.εIso (ϖ)^*[A₂.{u}]).symm
    (Functor.Monoidal.εIso (jU)^*[A₂.{u}]).symm _ _






instance isFinite_σP_gwx_j (j : ℕ) (g : Equiv.Perm (Fin j)) :
    IsFinite (σP_gwx_j (k := k) L a b D hs j g) := by
  have : IsIso (σP_gwx_j (k := k) L a b D hs j g) :=
    ⟨σP_gwx_j L a b D hs j g⁻¹, by
      dsimp [σP_gwx_j]; rw [← Spec.map_comp, ← Spec.map_id]
      congr 1; apply CommRingCat.hom_ext
      simp [σPjRingHom, reindexQuotRingHom_comp, reindexQuotRingHom_id], by
      dsimp [σP_gwx_j]; rw [← Spec.map_comp, ← Spec.map_id]
      congr 1; apply CommRingCat.hom_ext
      simp [σPjRingHom, reindexQuotRingHom_comp, reindexQuotRingHom_id]⟩
  infer_instance





def πbar_gwx_j (j : ℕ) (i : Fin (j + 1)) :
    P_gwx_j (k := k) L a b D hs (j + 1) ⟶ Pbar_gwx_j (k := k) L a b D hs j :=
  π_gwx_j (k := k) L a b D hs j i ≫ ϖbar_gwx_j (k := k) L a b D hs j


lemma πbar_comp_qbar_j (j : ℕ) (i : Fin (j + 1)) :
    πbar_gwx_j (k := k) L a b D hs j i ≫ qbar_gwx_j (k := k) L a b D hs j =
      q_gwx_j (k := k) L a b D hs (j + 1) := by
  rw [πbar_gwx_j, Category.assoc, ϖbar_comp_qbar_j, π_comp_q_j]


lemma isFinite_π_gwx_j (j : ℕ) (i : Fin (j + 1))
    (hb : ∀ m : Fin s, b m ≠ 0)
    (hdeg : ∀ m : Fin s, a m = 0 ∨ (a m).natDegree + L.1 ≤ (b m).natDegree)
    (hD : D ≠ 0) :
    IsFinite (π_gwx_j (k := k) L a b D hs j i) := by
  have : IsFinite (q_gwx_j (k := k) L a b D hs j) := isFinite_q_gwx_j L a b D hs j hb hdeg hD
  have : IsFinite (q_gwx_j (k := k) L a b D hs (j + 1)) := isFinite_q_gwx_j L a b D hs (j + 1) hb hdeg hD
  have : IsFinite (π_gwx_j L a b D hs j i ≫ q_gwx_j L a b D hs j) := by
    rw [π_comp_q_j]; infer_instance
  exact IsFinite.of_comp (π_gwx_j L a b D hs j i) (q_gwx_j L a b D hs j)


lemma isFinite_πbar_gwx_j (j : ℕ) (i : Fin (j + 1))
    (hb : ∀ m : Fin s, b m ≠ 0)
    (hdeg : ∀ m : Fin s, a m = 0 ∨ (a m).natDegree + L.1 ≤ (b m).natDegree)
    (hD : D ≠ 0) :
    IsFinite (πbar_gwx_j (k := k) L a b D hs j i) := by
  have : IsFinite (π_gwx_j (k := k) L a b D hs j i) := isFinite_π_gwx_j L a b D hs j i hb hdeg hD
  dsimp [πbar_gwx_j]
  infer_instance




lemma reindexQuotRingHom_eq_on_Pbar {j m : ℕ} (f₁ f₂ : Fin j → Fin m)
    (τ : Equiv.Perm (Fin j)) (h : f₁ = f₂ ∘ τ) :
    (reindexQuotRingHom (k := k) L a b D hs f₁).comp (ϖBarjRingHom (k := k) L a b D hs j) =
      (reindexQuotRingHom (k := k) L a b D hs f₂).comp (ϖBarjRingHom (k := k) L a b D hs j) := by
  ext r
  simp only [RingHom.comp_apply]
  rw [h, ← reindexQuotRingHom_comp]
  change reindexQuotRingHom L a b D hs f₂ (σPjRingHom L a b D hs j τ r.1) =
    reindexQuotRingHom L a b D hs f₂ r.1
  rw [r.2 τ]



lemma Δ_comp_πbar_pair (j : ℕ) (e : DiagIdx j) :
    Δ_gwx_j (k := k) L a b D hs j e ≫ πbar_gwx_j (k := k) L a b D hs j e.1.1 =
      Δ_gwx_j (k := k) L a b D hs j e ≫ πbar_gwx_j (k := k) L a b D hs j e.1.2 := by
  dsimp [Δ_gwx_j, πbar_gwx_j, π_gwx_j, ϖbar_gwx_j]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext
  have hcomp : ∀ i : Fin (j + 1),
      (reindexQuotRingHom (k := k) L a b D hs (collapseFin e)).comp
        ((reindexQuotRingHom (k := k) L a b D hs i.succAbove).comp (ϖBarjRingHom L a b D hs j)) =
      (reindexQuotRingHom (k := k) L a b D hs (collapseFin e ∘ i.succAbove)).comp
        (ϖBarjRingHom L a b D hs j) := fun i ↦ by
    rw [← RingHom.comp_assoc, reindexQuotRingHom_comp]
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  rw [hcomp e.1.1, hcomp e.1.2]

  have hinj1 : Function.Injective (collapseFin e ∘ e.1.1.succAbove) := by
    intro m₁ m₂ hm
    have hne1 : e.1.1.succAbove m₁ ≠ e.1.1 := Fin.succAbove_ne e.1.1 m₁
    have hne2 : e.1.1.succAbove m₂ ≠ e.1.1 := Fin.succAbove_ne e.1.1 m₂

    by_contra hne
    have hab : e.1.1.succAbove m₁ ≠ e.1.1.succAbove m₂ := fun h ↦ hne (Fin.succAbove_right_injective h)

    have hfiber : ∀ x y : Fin (j + 1), collapseFin e x = collapseFin e y →
        x = y ∨ (x = e.1.1 ∧ y = e.1.2) ∨ (x = e.1.2 ∧ y = e.1.1) := by
      intro x y hxy
      have hval := congrArg Fin.val hxy
      have he12 : e.1.1.val < e.1.2.val := e.2
      have hcf : ∀ z : Fin (j + 1),
          (z = e.1.2 ∧ (collapseFin e z).val = e.1.1.val) ∨
          (z.val < e.1.2.val ∧ (collapseFin e z).val = z.val) ∨
          (e.1.2.val < z.val ∧ (collapseFin e z).val = z.val - 1) := by
        intro z
        rcases lt_trichotomy z e.1.2 with hlt | rfl | hgt
        · right; left; exact ⟨hlt, by simp [collapseFin, ne_of_lt hlt, hlt]⟩
        · left; exact ⟨rfl, by simp [collapseFin]⟩
        · right; right; exact ⟨hgt, by simp [collapseFin, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]⟩
      rcases hcf x with ⟨rfl, hx⟩ | ⟨hxlt, hx⟩ | ⟨hxgt, hx⟩ <;>
        rcases hcf y with ⟨rfl, hy⟩ | ⟨hylt, hy⟩ | ⟨hygt, hy⟩
      · left; rfl
      · right; right; exact ⟨rfl, Fin.ext (by omega)⟩
      · exfalso; omega
      · right; left; exact ⟨Fin.ext (by omega), rfl⟩
      · left; exact Fin.ext (by omega)
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · left; exact Fin.ext (by omega)
    rcases hfiber _ _ hm with h | ⟨h, _⟩ | ⟨_, h⟩
    · exact hab h
    · exact hne1 h
    · exact hne2 h
  let τ : Equiv.Perm (Fin j) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj1)
  exact reindexQuotRingHom_eq_on_Pbar L a b D hs _ _ τ (by
    rw [collapseFin_comp_succAbove]; rfl)



lemma σP_comp_πbar_j (j : ℕ) (g : Equiv.Perm (Fin (j + 1))) (i : Fin (j + 1)) :
    σP_gwx_j (k := k) L a b D hs (j + 1) g ≫ πbar_gwx_j (k := k) L a b D hs j i =
      πbar_gwx_j (k := k) L a b D hs j (g i) := by
  dsimp [σP_gwx_j, πbar_gwx_j, π_gwx_j, ϖbar_gwx_j, σPjRingHom]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, ← RingHom.comp_assoc, reindexQuotRingHom_comp]


  have hex : ∀ m : Fin j, ∃ n : Fin j, (g i).succAbove n = g (i.succAbove m) := fun m ↦
    Fin.exists_succAbove_eq (fun h ↦ Fin.succAbove_ne i m (g.injective h))
  choose τFun hτFun using hex
  have hτ_inj : Function.Injective τFun := fun m₁ m₂ h ↦
    Fin.succAbove_right_injective (g.injective (by rw [← hτFun m₁, ← hτFun m₂, h]))
  let τ : Equiv.Perm (Fin j) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
  exact reindexQuotRingHom_eq_on_Pbar L a b D hs (g ∘ i.succAbove) (g i).succAbove τ (by
    funext m; exact (hτFun m).symm)





def F_gwx (m : ℕ) : Sheaf (Y_gwx (k := k) L).smallEtaleTopology A₂.{u} :=
  match m with
  | 0 => 𝟙_ (Sheaf (Y_gwx (k := k) L).smallEtaleTopology A₂.{u})
  | j + 1 =>
      (qbar_gwx_j (k := k) L a b D hs (j + 1))_*[A₂.{u}].obj
        ((jI_gwx_j (k := k) L a b D hs (j + 1))_!open[A₂.{u}].obj (𝟙_ _))



def pullback_gwx_bar (j : ℕ) :
    F_gwx (k := k) L a b D hs (j + 1) ⟶
      (qbar_gwx_j (k := k) L a b D hs (j + 1))_*[A₂.{u}].obj (𝟙_ _) :=
  (qbar_gwx_j L a b D hs (j + 1))_*[A₂.{u}].map (openImmersionConstCounit (jI_gwx_j L a b D hs (j + 1)))



def pullback_gwx_succ (j : ℕ) :
    F_gwx (k := k) L a b D hs (j + 1) ⟶
      (q_gwx_j (k := k) L a b D hs (j + 1))_*[A₂.{u}].obj (𝟙_ _) :=
  pullback_gwx_bar (k := k) L a b D hs j ≫
    lowerStarConstantSheafPullback (Λ := Λ₂.{u})
      (qbar_gwx_j L a b D hs (j + 1)) (q_gwx_j L a b D hs (j + 1))
      (ϖbar_gwx_j L a b D hs (j + 1)) (ϖbar_comp_qbar_j L a b D hs (j + 1))



lemma dPj_one : dPj (k := k) L a b D hs 1 = 1 := by
  dsimp [dPj]
  have h : (Finset.univ : Finset (Fin 1)).offDiag = ∅ := by
    ext ⟨p, q⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
    exact Subsingleton.elim p q
  rw [h, Finset.prod_empty]


lemma dPbarj_one : dPbarj (k := k) L a b D hs 1 = 1 := by
  apply Subtype.ext
  exact dPj_one L a b D hs


instance isIso_jI_gwx_1 : IsIso (jI_gwx_j (k := k) L a b D hs 1) := by
  dsimp [jI_gwx_j]
  have h1 : IsUnit (dPbarj (k := k) L a b D hs 1) := by rw [dPbarj_one]; exact isUnit_one
  let e : R_Pbarj (k := k) L a b D hs 1 ≃+* R_Ij (k := k) L a b D hs 1 :=
    IsLocalization.atUnits (R := R_Pbarj L a b D hs 1) (S := R_Ij L a b D hs 1)
      (Submonoid.powers (dPbarj L a b D hs 1)) (by
        rintro x ⟨n, rfl⟩; exact h1.pow n)
  have he : e.toRingHom = algebraMap (R_Pbarj L a b D hs 1) (R_Ij L a b D hs 1) := rfl
  have : IsIso (CommRingCat.ofHom (algebraMap (R_Pbarj L a b D hs 1) (R_Ij L a b D hs 1))) := by
    rw [← he]; exact (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  infer_instance



instance isIso_counit_jI_gwx_1 :
    IsIso (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1)) := by
  have hcons := Scheme.isConservativeFamilyOfPoints_ulift_pointSmallEtale (Pbar_gwx_j (k := k) L a b D hs 1)
  have hiso_x : ∀ x : Pbar_gwx_j (k := k) L a b D hs 1,
      IsIso ((((Pbar_gwx_j (k := k) L a b D hs 1).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).map
        (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1))) := by
    intro x
    let y := (Pbar_gwx_j (k := k) L a b D hs 1).algClosurePoint x
    let sI := y ≫ inv (jI_gwx_j (k := k) L a b D hs 1)
    have hsI : sI ≫ jI_gwx_j (k := k) L a b D hs 1 = y := by
      dsimp [sI]; rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have : IsIso ((Scheme.pointSmallEtale y).sheafFiber.map
        (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1))) := by
      rw [← hsI]; infer_instance
    have hnat := ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.naturality
      (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1))
    let e0 := ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).app
      ((jI_gwx_j (k := k) L a b D hs 1)_!open[A₂.{u}].obj (𝟙_ _))
    let e1 := ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).app
      (𝟙_ (Sheaf (Pbar_gwx_j (k := k) L a b D hs 1).smallEtaleTopology A₂.{u}))
    change IsIso ((Scheme.pointSmallEtale y).ulift.sheafFiber.map
      (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1)))
    have hfeq : (Scheme.pointSmallEtale y).ulift.sheafFiber.map
        (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1)) =
        e0.hom ≫ (Scheme.pointSmallEtale y).sheafFiber.map
          (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1)) ≫ e1.inv := by
      calc (Scheme.pointSmallEtale y).ulift.sheafFiber.map
              (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1))
          = ((Scheme.pointSmallEtale y).ulift.sheafFiber.map
              (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1)) ≫ e1.hom) ≫ e1.inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = (e0.hom ≫ (Scheme.pointSmallEtale y).sheafFiber.map
              (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1))) ≫ e1.inv :=
            congrArg (· ≫ e1.inv) hnat
        _ = e0.hom ≫ (Scheme.pointSmallEtale y).sheafFiber.map
              (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1)) ≫ e1.inv :=
            Category.assoc _ _ _
    have : IsIso e0.hom := Iso.isIso_hom e0
    have : IsIso e1.inv := Iso.isIso_inv e1
    rw [hfeq]; infer_instance
  have hmono : Mono (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1)) :=
    mono_of_mono_uliftSheafFiber _ fun x ↦ by have := hiso_x x; infer_instance
  have hepi : Epi (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1)) :=
    epi_of_epi_uliftSheafFiber _ fun x ↦ by have := hiso_x x; infer_instance
  exact isIso_of_mono_of_epi _




def d0_gwx : F_gwx (k := k) L a b D hs 0 ⟶ F_gwx (k := k) L a b D hs 1 :=
  Functor.LaxMonoidal.ε (qbar_gwx_j (k := k) L a b D hs 1)_*[A₂.{u}] ≫
    (qbar_gwx_j (k := k) L a b D hs 1)_*[A₂.{u}].map
      (inv (openImmersionConstCounit (jI_gwx_j (k := k) L a b D hs 1)))


lemma d0_gwx_comp_counit :
    d0_gwx (k := k) L a b D hs ≫ pullback_gwx_bar (k := k) L a b D hs 0 =
    Functor.LaxMonoidal.ε (qbar_gwx_j L a b D hs 1)_*[A₂.{u}] := by
  dsimp only [d0_gwx, pullback_gwx_bar, F_gwx]
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]





lemma hΔ_other_gwx
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0)
    (j : ℕ) (e : DiagIdx (j + 1)) (i : Fin (j + 2))
    (hi1 : i ≠ e.1.1) (hi2 : i ≠ e.1.2) :
    pullback_gwx_bar (k := k) L a b D hs j ≫
      lowerStarConstantSheafPullback (Λ := Λ₂.{u})
        (qbar_gwx_j L a b D hs (j + 1))
        (Δ_gwx_j L a b D hs (j + 1) e ≫ q_gwx_j L a b D hs (j + 2))
        (Δ_gwx_j L a b D hs (j + 1) e ≫ πbar_gwx_j L a b D hs (j + 1) i)
        (by rw [Category.assoc, πbar_comp_qbar_j]) = 0 := by
  have : IsFinite (qbar_gwx_j (k := k) L a b D hs (j + 1)) :=
    isFinite_qbar_gwx_j L a b D hs (j + 1) hb hdeg hD
  have : IsFinite (q_gwx_j (k := k) L a b D hs (j + 2)) :=
    isFinite_q_gwx_j L a b D hs (j + 2) hb hdeg hD
  have : IsFinite (πbar_gwx_j (k := k) L a b D hs (j + 1) i) :=
    isFinite_πbar_gwx_j L a b D hs (j + 1) i hb hdeg hD
  obtain ⟨ν₁, hν₁⟩ := Fin.exists_succAbove_eq (x := e.1.1) (y := i) hi1.symm
  obtain ⟨ν₂, hν₂⟩ := Fin.exists_succAbove_eq (x := e.1.2) (y := i) hi2.symm
  have hν_ne : ν₁ ≠ ν₂ := fun h ↦ ne_of_lt e.2 (by rw [← hν₁, ← hν₂, h])
  have hcoll : collapseFin e (i.succAbove ν₁) = collapseFin e (i.succAbove ν₂) := by
    rw [hν₁, hν₂]; exact collapseFin_eq_at_pair e
  have hkill : (reindexQuotRingHom (k := k) L a b D hs (collapseFin e)).comp
      ((reindexQuotRingHom (k := k) L a b D hs i.succAbove).comp
        (ϖBarjRingHom (k := k) L a b D hs (j + 1))) (dPbarj (k := k) L a b D hs (j + 1)) = 0 := by
    simp only [RingHom.comp_apply]
    change reindexQuotRingHom L a b D hs (collapseFin e)
      (reindexQuotRingHom L a b D hs i.succAbove (dPj L a b D hs (j + 1))) = 0
    rw [dPj, map_prod, map_prod]
    refine Finset.prod_eq_zero (i := (ν₁, ν₂)) (by simp [Finset.mem_offDiag, hν_ne]) ?_
    rw [map_sub, map_sub, reindexQuotRingHom_xPj, reindexQuotRingHom_xPj,
      reindexQuotRingHom_xPj, reindexQuotRingHom_xPj, hcoll, sub_self]
  let ψ : P_gwx_j (k := k) L a b D hs (j + 1) ⟶ Pbar_gwx_j (k := k) L a b D hs (j + 1) :=
    Δ_gwx_j L a b D hs (j + 1) e ≫ πbar_gwx_j L a b D hs (j + 1) i
  have hdisj_ψ : ∀ t : P_gwx_j (k := k) L a b D hs (j + 1),
      ψ.base t ∉ Set.range (jI_gwx_j (k := k) L a b D hs (j + 1)).base := by
    rintro t ⟨u, hu⟩
    have h1 : dPbarj (k := k) L a b D hs (j + 1) ∈ (ψ.base t).asIdeal := by
      change (reindexQuotRingHom L a b D hs (collapseFin e)).comp
        ((reindexQuotRingHom L a b D hs i.succAbove).comp
          (ϖBarjRingHom L a b D hs (j + 1))) (dPbarj L a b D hs (j + 1)) ∈ t.asIdeal
      rw [hkill]; exact t.asIdeal.zero_mem
    have h2 : dPbarj (k := k) L a b D hs (j + 1) ∉ (ψ.base t).asIdeal := by
      rw [← hu]
      intro hmem
      have hu_unit : IsUnit (algebraMap (R_Pbarj L a b D hs (j + 1)) (R_Ij L a b D hs (j + 1))
          (dPbarj L a b D hs (j + 1))) :=
        IsLocalization.Away.algebraMap_isUnit (dPbarj L a b D hs (j + 1))
      exact u.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem u.asIdeal hmem hu_unit)
    exact h2 h1
  refine eq_zero_of_uliftSheafFiber_map_eq_zero _ fun x ↦ ?_
  let y := (Y_gwx (k := k) L).algClosurePoint x
  suffices hst : (Scheme.pointSmallEtale y).sheafFiber.map
      (pullback_gwx_bar (k := k) L a b D hs j ≫
        lowerStarConstantSheafPullback (Λ := Λ₂.{u})
          (qbar_gwx_j L a b D hs (j + 1))
          (Δ_gwx_j L a b D hs (j + 1) e ≫ q_gwx_j L a b D hs (j + 2))
          ψ (by dsimp [ψ]; rw [Category.assoc, πbar_comp_qbar_j])) = 0 by
    have hnat := ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.naturality
      (pullback_gwx_bar (k := k) L a b D hs j ≫
        lowerStarConstantSheafPullback (Λ := Λ₂.{u})
          (qbar_gwx_j L a b D hs (j + 1))
          (Δ_gwx_j L a b D hs (j + 1) e ≫ q_gwx_j L a b D hs (j + 2))
          ψ (by dsimp [ψ]; rw [Category.assoc, πbar_comp_qbar_j]))
    rw [hst, comp_zero] at hnat
    exact (cancel_mono (((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app _)).mp
      (hnat.trans (zero_comp).symm)
  let qΔ := Δ_gwx_j (k := k) L a b D hs (j + 1) e ≫ q_gwx_j (k := k) L a b D hs (j + 2)
  have : IsFinite qΔ := inferInstance
  apply (cancel_mono (Etale.stalkIsoPi A₂.{u} qΔ y (𝟙_ _)).hom).mp
  rw [zero_comp]
  apply Limits.Pi.hom_ext
  intro t
  rw [Category.assoc, Etale.stalkIsoPi_hom, Limits.Pi.lift_comp_π, zero_comp]
  rw [CategoryTheory.Functor.map_comp, Category.assoc]
  dsimp only [pullback_gwx_bar]
  rw [sheafFiber_map_lowerStarConstantSheafPullback_stalkRestrict (Λ := Λ₂.{u})
    (qbar_gwx_j L a b D hs (j + 1)) qΔ ψ (by dsimp [ψ]; rw [Category.assoc, πbar_comp_qbar_j]) y t]
  have hnat_sr := congrArg (· ≫ constantSheafStalkTransition (Λ := Λ₂.{u}) ψ t.1)
    (Etale.stalkRestrict_naturality (ModuleCat.{u + 1} Λ₂.{u}) (qbar_gwx_j L a b D hs (j + 1)) y
      ⟨t.1 ≫ ψ, by dsimp [qΔ, ψ] at t ⊢; rw [Category.assoc, Category.assoc, πbar_comp_qbar_j]; exact t.2⟩
      (openImmersionConstCounit (jI_gwx_j L a b D hs (j + 1)))).symm
  dsimp only at hnat_sr
  simp only [Category.assoc] at hnat_sr
  have hnotmem : (t.1 ≫ ψ).base (IsLocalRing.closedPoint _) ∉
      Set.range (jI_gwx_j (k := k) L a b D hs (j + 1)).base := by
    change ψ.base (t.1.base (IsLocalRing.closedPoint _)) ∉ _
    exact hdisj_ψ (t.1.base (IsLocalRing.closedPoint _))
  have hz := isZero_sheafFiber_openImmersionLowerShriek_outside (A := A₂.{u})
    (jI_gwx_j L a b D hs (j + 1)) (t.1 ≫ ψ) hnotmem (𝟙_ _)
  have hzero : (Scheme.pointSmallEtale (t.1 ≫ ψ)).sheafFiber.map
      (openImmersionConstCounit (jI_gwx_j L a b D hs (j + 1))) = 0 := hz.eq_of_src _ _
  exact hnat_sr.trans (by rw [hzero, zero_comp, comp_zero]; rfl)




def dSucc_gwx
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) (j : ℕ) :
    F_gwx (k := k) L a b D hs (j + 1) ⟶ F_gwx (k := k) L a b D hs (j + 2) :=
  have : IsFinite (qbar_gwx_j (k := k) L a b D hs (j + 1)) :=
    isFinite_qbar_gwx_j L a b D hs (j + 1) hb hdeg hD
  haveI : IsFinite (q_gwx_j (k := k) L a b D hs (j + 2)) :=
    isFinite_q_gwx_j L a b D hs (j + 2) hb hdeg hD
  haveI : IsFinite (qbar_gwx_j (k := k) L a b D hs (j + 2)) :=
    isFinite_qbar_gwx_j L a b D hs (j + 2) hb hdeg hD
  haveI : ∀ i : Fin (j + 2), IsFinite (πbar_gwx_j (k := k) L a b D hs (j + 1) i) := fun i ↦
    isFinite_πbar_gwx_j L a b D hs (j + 1) i hb hdeg hD
  unorderedDj (Λ := Λ₂.{u})
    (qbar_gwx_j L a b D hs (j + 1)) (q_gwx_j L a b D hs (j + 2))
    (pullback_gwx_bar L a b D hs j)
    (πbar_gwx_j L a b D hs (j + 1))
    (fun i ↦ πbar_comp_qbar_j L a b D hs (j + 1) i)
    (Δ_gwx_j L a b D hs (j + 1))
    (fun e ↦ Δ_comp_πbar_pair L a b D hs (j + 1) e)
    (fun e i hi1 hi2 ↦ hΔ_other_gwx L a b D hs hb hdeg hD j e i hi1 hi2)
    (jU_gwx_j L a b D hs (j + 2))
    (ϖ_gwx_j L a b D hs (j + 2))
    (ϖbar_gwx_j L a b D hs (j + 2))
    (jI_gwx_j L a b D hs (j + 2))
    (qbar_gwx_j L a b D hs (j + 2))
    (isPullback_gwx_j L a b D hs (j + 2))
    (ϖbar_comp_qbar_j L a b D hs (j + 2))
    (σU_gwx_j L a b D hs (j + 2))
    (fun g ↦ σU_comp_ϖ_j L a b D hs (j + 2) g)
    (σP_gwx_j L a b D hs (j + 2))
    (fun g ↦ σP_comp_ϖbar_j L a b D hs (j + 2) g)
    (fun g ↦ σU_comp_jU_j L a b D hs (j + 2) g)
    (fun g i ↦ σP_comp_πbar_j L a b D hs (j + 1) g i)
    (fun e ↦ disjoint_jU_Δ_gwx_j L a b D hs (j + 1) e)
    (fun x hx ↦ lift_outside_jU_gwx_j L a b D hs (j + 1) x hx)
    (fun x ↦ nonempty_fiber_ϖ_gwx_j L a b D hs (j + 2) x)
    (fun x u₁ u₂ ↦ trans_fiber_ϖ_gwx_j L a b D hs (j + 2) x u₁ u₂)
    two_eq_zero_Λ₂



def d_gwx
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) :
    ∀ j : ℕ, F_gwx (k := k) L a b D hs j ⟶ F_gwx (k := k) L a b D hs (j + 1)
  | 0 => d0_gwx L a b D hs
  | j + 1 => dSucc_gwx L a b D hs hb hdeg hD j



lemma unorderedDj_comp_pullback
    {Y P_prev P_next P_diag U I Pbar : Scheme.{u}} {m : ℕ}
    (q_prev : P_prev ⟶ Y) [IsFinite q_prev]
    (q_next : P_next ⟶ Y) [IsFinite q_next]
    {F_prev : Sheaf Y.smallEtaleTopology A₂.{u}}
    (pullback_prev : F_prev ⟶ (q_prev)_*[A₂.{u}].obj (𝟙_ _))
    (π : Fin (m + 1) → (P_next ⟶ P_prev)) [∀ i, IsFinite (π i)]
    (hπ : ∀ i, π i ≫ q_prev = q_next)
    (Δ : DiagIdx m → (P_diag ⟶ P_next)) [∀ e, IsFinite (Δ e)]
    (hΔ_pair : ∀ e : DiagIdx m, Δ e ≫ π e.1.1 = Δ e ≫ π e.1.2)
    (hΔ_other : ∀ (e : DiagIdx m) (i : Fin (m + 1)), i ≠ e.1.1 → i ≠ e.1.2 →
      pullback_prev ≫
        lowerStarConstantSheafPullback (Λ := Λ₂.{u}) q_prev (Δ e ≫ q_next) (Δ e ≫ π i)
          (by rw [Category.assoc, hπ]) = 0)
    (jU : U ⟶ P_next) [IsOpenImmersion jU]
    (ϖ : U ⟶ I) [IsFinite ϖ]
    (ϖbar : P_next ⟶ Pbar) [IsFinite ϖbar]
    (jI : I ⟶ Pbar) [IsOpenImmersion jI]
    (qbar : Pbar ⟶ Y) [IsFinite qbar]
    (sq : IsPullback jU ϖ ϖbar jI)
    (hϖbar_q : ϖbar ≫ qbar = q_next)
    (σU : Equiv.Perm (Fin (m + 1)) → (U ⟶ U)) [∀ g, IsFinite (σU g)]
    (hσU : ∀ g, σU g ≫ ϖ = ϖ)
    (σP : Equiv.Perm (Fin (m + 1)) → (P_next ⟶ P_next)) [∀ g, IsFinite (σP g)]
    (hσP : ∀ g, σP g ≫ ϖbar = ϖbar)
    (hσ_sq : ∀ g, σU g ≫ jU = jU ≫ σP g)
    (hσ_π : ∀ g i, σP g ≫ π i = π (g i))
    (hdisj : ∀ e : DiagIdx m, Disjoint (Set.range jU.base) (Set.range (Δ e).base))
    (hlift : ∀ (x : P_next),
      (P_next.algClosurePoint x).base (IsLocalRing.closedPoint _) ∉ Set.range jU.base →
      ∃ (e : DiagIdx m) (t : Spec (.of (AlgebraicClosure (P_next.residueField x))) ⟶ P_diag),
        t ≫ Δ e = P_next.algClosurePoint x)
    (hne : ∀ x : I, Nonempty (Scheme.Hom.GeometricFiber ϖ (I.algClosurePoint x)))
    (htrans : ∀ (x : I) (u₁ u₂ : Scheme.Hom.GeometricFiber ϖ (I.algClosurePoint x)),
      ∃ g : Equiv.Perm (Fin (m + 1)), u₂.1 = u₁.1 ≫ σU g) :
    unorderedDj (Λ := Λ₂.{u}) q_prev q_next pullback_prev π hπ Δ hΔ_pair hΔ_other
      jU ϖ ϖbar jI qbar sq hϖbar_q σU hσU σP hσP hσ_sq hσ_π hdisj hlift hne htrans
      two_eq_zero_Λ₂ ≫
      ((qbar)_*[A₂.{u}].map (openImmersionConstCounit jI) ≫
        lowerStarConstantSheafPullback (Λ := Λ₂.{u}) qbar q_next ϖbar hϖbar_q) =
      orderedDj (Λ := Λ₂.{u}) q_prev q_next pullback_prev π hπ := by
  have hpb_rw : (qbar)_*[A₂.{u}].map (openImmersionConstCounit jI) ≫
        lowerStarConstantSheafPullback (Λ := Λ₂.{u}) qbar q_next ϖbar hϖbar_q =
      (qbar)_*[A₂.{u}].map ((jI)_!open[A₂.{u}].map (Functor.LaxMonoidal.ε (ϖ)_*[A₂.{u}])) ≫
        (qbar)_*[A₂.{u}].map ((Etale.finiteOpenComparison A₂.{u} sq).app (𝟙_ _)) ≫
        (Etale.lowerStarComp A₂.{u} ϖbar qbar q_next hϖbar_q.symm).hom.app _ ≫
        (q_next)_*[A₂.{u}].map (openImmersionConstCounit jU) := by
    dsimp only [lowerStarConstantSheafPullback]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← finiteOpenComparison_comp_counit_eq jU ϖ ϖbar jI sq]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    congr 2
    exact (Etale.lowerStarComp A₂.{u} ϖbar qbar q_next hϖbar_q.symm).hom.naturality
      (openImmersionConstCounit jU)
  rw [hpb_rw]
  dsimp only [unorderedDj]
  simp only [Category.assoc]
  have hstep1 : (qbar)_*[A₂.{u}].map
      (IsLimit.conePointUniqueUpToIso
        (isLimit_mapKernelFork_openImmersionLowerShriek (Λ := Λ₂.{u}) jI
          (Functor.LaxMonoidal.ε (ϖ)_*[A₂.{u}])
          (gDiffMap (Λ := Λ₂.{u}) ϖ σU hσU)
          (ε_comp_gDiffMap_eq_zero (Λ := Λ₂.{u}) ϖ σU hσU)
          (isLimit_kernelFork_GInvariants (Λ := Λ₂.{u}) ϖ σU hσU hne htrans))
        (limit.isLimit _)).inv ≫
      (qbar)_*[A₂.{u}].map ((jI)_!open[A₂.{u}].map (Functor.LaxMonoidal.ε (ϖ)_*[A₂.{u}])) =
      (qbar)_*[A₂.{u}].map (kernel.ι _) := by
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero
  rw [(gouReassocAstraIncComplexOne hstep1)]
  dsimp only [A₂] at hstep1 ⊢
  have hstep2 : (PreservesKernel.iso (qbar)_*[ModuleCat.{u + 1} Λ₂.{u}]
        ((jI)_!open[ModuleCat.{u + 1} Λ₂.{u}].map (gDiffMap (Λ := Λ₂.{u}) ϖ σU hσU))).inv ≫
      (qbar)_*[ModuleCat.{u + 1} Λ₂.{u}].map (kernel.ι ((jI)_!open[ModuleCat.{u + 1} Λ₂.{u}].map (gDiffMap (Λ := Λ₂.{u}) ϖ σU hσU))) =
      kernel.ι ((qbar)_*[ModuleCat.{u + 1} Λ₂.{u}].map ((jI)_!open[ModuleCat.{u + 1} Λ₂.{u}].map (gDiffMap (Λ := Λ₂.{u}) ϖ σU hσU))) := by
    rw [Iso.inv_comp_eq, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  rw [(gouReassocAstraIncComplexOne hstep2), kernel.lift_ι_assoc]
  simp only [Category.assoc]
  haveI : IsIso ((Etale.finiteOpenComparison (ModuleCat.{u + 1} Λ₂.{u}) sq).app (𝟙_ _)) :=
    Etale.isIso_finiteOpenComparison_app (ModuleCat.{u + 1} Λ₂.{u}) sq (𝟙_ _)
  have hcancel : (qbar)_*[ModuleCat.{u + 1} Λ₂.{u}].map
        (inv ((Etale.finiteOpenComparison (ModuleCat.{u + 1} Λ₂.{u}) sq).app (𝟙_ _))) ≫
      (qbar)_*[ModuleCat.{u + 1} Λ₂.{u}].map
        ((Etale.finiteOpenComparison (ModuleCat.{u + 1} Λ₂.{u}) sq).app (𝟙_ _)) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [(gouReassocAstraIncComplexId hcancel), Iso.inv_hom_id_app_assoc]
  have hstep3 : (q_next)_*[ModuleCat.{u + 1} Λ₂.{u}].map
        (IsLimit.conePointUniqueUpToIso
          (isLimit_kernelFork_openImmersionCounit_multi (Λ := Λ₂.{u}) jU Δ hdisj hlift)
          (limit.isLimit _)).inv ≫
      (q_next)_*[ModuleCat.{u + 1} Λ₂.{u}].map
        ((jU)_!open[ModuleCat.{u + 1} Λ₂.{u}].map (Functor.Monoidal.εIso (jU)^*[ModuleCat.{u + 1} Λ₂.{u}]).inv) ≫
      (q_next)_*[ModuleCat.{u + 1} Λ₂.{u}].map (openImmersionConstCounit jU) =
      (q_next)_*[ModuleCat.{u + 1} Λ₂.{u}].map (kernel.ι (multiDiagMap (Λ := Λ₂.{u}) Δ)) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    dsimp only [openImmersionConstCounit]
    rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero
  rw [hstep3]
  have hstep4 : (PreservesKernel.iso (q_next)_*[A₂.{u}] (multiDiagMap (Λ := Λ₂.{u}) Δ)).inv ≫
      (q_next)_*[A₂.{u}].map (kernel.ι (multiDiagMap (Λ := Λ₂.{u}) Δ)) =
      kernel.ι ((q_next)_*[A₂.{u}].map (multiDiagMap (Λ := Λ₂.{u}) Δ)) := by
    rw [Iso.inv_comp_eq, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  rw [hstep4, kernel.lift_ι]




lemma dSucc_gwx_comp_pullback
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) (j : ℕ) :
    have : IsFinite (qbar_gwx_j (k := k) L a b D hs (j + 1)) :=
      isFinite_qbar_gwx_j L a b D hs (j + 1) hb hdeg hD
    haveI : IsFinite (q_gwx_j (k := k) L a b D hs (j + 2)) :=
      isFinite_q_gwx_j L a b D hs (j + 2) hb hdeg hD
    haveI : ∀ i : Fin (j + 2), IsFinite (πbar_gwx_j (k := k) L a b D hs (j + 1) i) := fun i ↦
      isFinite_πbar_gwx_j L a b D hs (j + 1) i hb hdeg hD
    dSucc_gwx (k := k) L a b D hs hb hdeg hD j ≫ pullback_gwx_succ L a b D hs (j + 1) =
      orderedDj (Λ := Λ₂.{u}) (qbar_gwx_j L a b D hs (j + 1)) (q_gwx_j L a b D hs (j + 2))
        (pullback_gwx_bar L a b D hs j)
        (πbar_gwx_j L a b D hs (j + 1))
        (fun i ↦ πbar_comp_qbar_j L a b D hs (j + 1) i) := by
  have : IsFinite (qbar_gwx_j (k := k) L a b D hs (j + 1)) :=
    isFinite_qbar_gwx_j L a b D hs (j + 1) hb hdeg hD
  have : IsFinite (q_gwx_j (k := k) L a b D hs (j + 2)) :=
    isFinite_q_gwx_j L a b D hs (j + 2) hb hdeg hD
  have : IsFinite (qbar_gwx_j (k := k) L a b D hs (j + 2)) :=
    isFinite_qbar_gwx_j L a b D hs (j + 2) hb hdeg hD
  have : ∀ i : Fin (j + 2), IsFinite (πbar_gwx_j (k := k) L a b D hs (j + 1) i) := fun i ↦
    isFinite_πbar_gwx_j L a b D hs (j + 1) i hb hdeg hD
  exact unorderedDj_comp_pullback
    (qbar_gwx_j L a b D hs (j + 1)) (q_gwx_j L a b D hs (j + 2))
    (pullback_gwx_bar L a b D hs j)
    (πbar_gwx_j L a b D hs (j + 1))
    (fun i ↦ πbar_comp_qbar_j L a b D hs (j + 1) i)
    (Δ_gwx_j L a b D hs (j + 1))
    (fun e ↦ Δ_comp_πbar_pair L a b D hs (j + 1) e)
    (fun e i hi1 hi2 ↦ hΔ_other_gwx L a b D hs hb hdeg hD j e i hi1 hi2)
    (jU_gwx_j L a b D hs (j + 2))
    (ϖ_gwx_j L a b D hs (j + 2))
    (ϖbar_gwx_j L a b D hs (j + 2))
    (jI_gwx_j L a b D hs (j + 2))
    (qbar_gwx_j L a b D hs (j + 2))
    (isPullback_gwx_j L a b D hs (j + 2))
    (ϖbar_comp_qbar_j L a b D hs (j + 2))
    (σU_gwx_j L a b D hs (j + 2))
    (fun g ↦ σU_comp_ϖ_j L a b D hs (j + 2) g)
    (σP_gwx_j L a b D hs (j + 2))
    (fun g ↦ σP_comp_ϖbar_j L a b D hs (j + 2) g)
    (fun g ↦ σU_comp_jU_j L a b D hs (j + 2) g)
    (fun g i ↦ σP_comp_πbar_j L a b D hs (j + 1) g i)
    (fun e ↦ disjoint_jU_Δ_gwx_j L a b D hs (j + 1) e)
    (fun x hx ↦ lift_outside_jU_gwx_j L a b D hs (j + 1) x hx)
    (fun x ↦ nonempty_fiber_ϖ_gwx_j L a b D hs (j + 2) x)
    (fun x u₁ u₂ ↦ trans_fiber_ϖ_gwx_j L a b D hs (j + 2) x u₁ u₂)






def realGWXBadRoots (x : Y_gwx (k := k) L) :
    Finset (AlgebraicClosure ((Y_gwx (k := k) L).residueField x)) :=
  letI := Classical.decEq (AlgebraicClosure ((Y_gwx (k := k) L).residueField x))
  badRootsFinset (k := k) L a b D hs
    ((Scheme.Spec.preimage ((Y_gwx (k := k) L).algClosurePoint x)).unop.hom)



def e0_gwx (x : Y_gwx (k := k) L) :
    (((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj
        (F_gwx (k := k) L a b D hs 0) ≃+ ZMod 2 :=
  let y := (Y_gwx (k := k) L).algClosurePoint x
  let eIso : (((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj
      (F_gwx (k := k) L a b D hs 0) ≅ 𝟙_ A₂.{u} :=
    ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).app _ ≪≫
      constantSheafStalkIso y
  (eIso.toLinearEquiv).toAddEquiv.trans Λ₂EquivZMod2.toAddEquiv



def eSucc_gwx_toFun
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0)
    (x : Y_gwx (k := k) L) (j : ℕ)
    (v : (((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj
        (F_gwx (k := k) L a b D hs (j + 1)))
    (T : SubsetsOfSize (realGWXBadRoots (k := k) L a b D hs x) (j + 1)) : ZMod 2 :=
  letI := Classical.decEq (AlgebraicClosure ((Y_gwx (k := k) L).residueField x))
  have : IsFinite (qbar_gwx_j (k := k) L a b D hs (j + 1)) :=
    isFinite_qbar_gwx_j L a b D hs (j + 1) hb hdeg hD
  let y := (Y_gwx (k := k) L).algClosurePoint x
  let qbar := qbar_gwx_j (k := k) L a b D hs (j + 1)
  let jI := jI_gwx_j (k := k) L a b D hs (j + 1)
  let zI := (realGWX_I_geometricFiber_equiv_subsets L a b D hs (j + 1) hb hdeg hD y).symm
    ⟨T.1, Finset.mem_powersetCard.mp T.2⟩
  Λ₂EquivZMod2
    ((((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app _ ≫
      (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_bar (k := k) L a b D hs j) ≫
      Etale.stalkRestrict A₂.{u} qbar y ⟨zI.1 ≫ jI, by rw [Category.assoc, zI.2]⟩ (𝟙_ _) ≫
      (constantSheafStalkIso (zI.1 ≫ jI)).hom) v)


def eSucc_gwx
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0)
    (x : Y_gwx (k := k) L) (j : ℕ) :
    (((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj
        (F_gwx (k := k) L a b D hs (j + 1)) ≃+
      Cochain (realGWXBadRoots (k := k) L a b D hs x) (j + 1) := by
  letI := Classical.decEq (AlgebraicClosure ((Y_gwx (k := k) L).residueField x))
  have : IsFinite (qbar_gwx_j (k := k) L a b D hs (j + 1)) :=
    isFinite_qbar_gwx_j L a b D hs (j + 1) hb hdeg hD
  let Ω := AlgebraicClosure ((Y_gwx (k := k) L).residueField x)
  let y : Spec (.of Ω) ⟶ Y_gwx (k := k) L := (Y_gwx (k := k) L).algClosurePoint x
  let qbar := qbar_gwx_j (k := k) L a b D hs (j + 1)
  let jI := jI_gwx_j (k := k) L a b D hs (j + 1)
  let G : Sheaf (Pbar_gwx_j (k := k) L a b D hs (j + 1)).smallEtaleTopology A₂.{u} :=
    (jI)_!open[A₂.{u}].obj (𝟙_ _)
  let ePi : (((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj
        (F_gwx (k := k) L a b D hs (j + 1)) ≅
      ∏ᶜ fun z : Scheme.Hom.GeometricFiber qbar y ↦ (Scheme.pointSmallEtale z.1).sheafFiber.obj G :=
    ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).app _ ≪≫
      Etale.stalkIsoPi A₂.{u} qbar y G
  let incl : Scheme.Hom.GeometricFiber (jI ≫ qbar) y → Scheme.Hom.GeometricFiber qbar y :=
    fun zI ↦ ⟨zI.1 ≫ jI, by rw [Category.assoc, zI.2]⟩
  let isoAt : ∀ zI : Scheme.Hom.GeometricFiber (jI ≫ qbar) y,
      (Scheme.pointSmallEtale (incl zI).1).sheafFiber.obj G ≅ 𝟙_ A₂.{u} := fun zI ↦
    asIso ((Scheme.pointSmallEtale (zI.1 ≫ jI)).sheafFiber.map (openImmersionConstCounit jI)) ≪≫
      constantSheafStalkIso (zI.1 ≫ jI)
  let eSub : Scheme.Hom.GeometricFiber (jI ≫ qbar) y ≃
      SubsetsOfSize (realGWXBadRoots (k := k) L a b D hs x) (j + 1) :=
    (realGWX_I_geometricFiber_equiv_subsets L a b D hs (j + 1) hb hdeg hD y).trans
      { toFun := fun T ↦ ⟨T.1, Finset.mem_powersetCard.mpr T.2⟩
        invFun := fun T ↦ ⟨T.1, Finset.mem_powersetCard.mp T.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let Ffam : Scheme.Hom.GeometricFiber qbar y → A₂.{u} :=
    fun z ↦ (Scheme.pointSmallEtale z.1).sheafFiber.obj G
  let toFun := eSucc_gwx_toFun (k := k) L a b D hs hb hdeg hD x j
  have htoFun : ∀ v T, toFun v T =
      Λ₂EquivZMod2 ((ePi.hom ≫ Limits.Pi.π Ffam (incl (eSub.symm T)) ≫ (isoAt (eSub.symm T)).hom) v) := by
    intro v T
    dsimp only [toFun, eSucc_gwx_toFun, pullback_gwx_bar, ePi, isoAt, incl, eSub, Iso.trans_hom,
      asIso_hom]
    congr 1
    have hmap : ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app _ ≫
        (Scheme.pointSmallEtale y).sheafFiber.map ((qbar)_*[A₂.{u}].map (openImmersionConstCounit jI)) ≫
        Etale.stalkRestrict A₂.{u} qbar y ⟨(eSub.symm T).1 ≫ jI, by rw [Category.assoc, (eSub.symm T).2]⟩ (𝟙_ _) ≫
        (constantSheafStalkIso ((eSub.symm T).1 ≫ jI)).hom =
        (((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app _ ≫
          (Etale.stalkIsoPi A₂.{u} qbar y G).hom) ≫
        Limits.Pi.π _ ⟨(eSub.symm T).1 ≫ jI, by rw [Category.assoc, (eSub.symm T).2]⟩ ≫
        (Scheme.pointSmallEtale ((eSub.symm T).1 ≫ jI)).sheafFiber.map (openImmersionConstCounit jI) ≫
        (constantSheafStalkIso ((eSub.symm T).1 ≫ jI)).hom := by
      simp only [Category.assoc]
      congr 1
      rw [← Category.assoc (Etale.stalkIsoPi A₂.{u} qbar y G).hom, Etale.stalkIsoPi_hom,
        Limits.Pi.lift_comp_π, Etale.stalkRestrict_naturality_assoc]
    exact congrArg (fun φ : _ ⟶ 𝟙_ A₂.{u} ↦ φ v) hmap
  let piEquiv : (∏ᶜ Ffam) ≅ ModuleCat.of Λ₂.{u} (∀ z : Scheme.Hom.GeometricFiber qbar y, Ffam z) :=
    ModuleCat.piIsoPi.{u + 1, u, u + 1} Ffam
  let invFun : Cochain (realGWXBadRoots (k := k) L a b D hs x) (j + 1) →
      (((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj
        (F_gwx (k := k) L a b D hs (j + 1)) := fun f ↦
    letI := Classical.propDecidable
    ePi.inv (piEquiv.inv (fun z ↦
      if h : ∃ zI : Scheme.Hom.GeometricFiber (jI ≫ qbar) y, incl zI = z then
        h.choose_spec ▸ (isoAt h.choose).inv (Λ₂EquivZMod2.symm (f (eSub h.choose)))
      else 0))
  have hincl_inj : Function.Injective incl := fun z₁ z₂ h ↦ by
    apply Subtype.ext
    have h1 : z₁.1 ≫ jI = z₂.1 ≫ jI := congrArg Subtype.val h
    exact (cancel_mono jI).mp h1
  have hpi_eval : ∀ (g : ∀ z : Scheme.Hom.GeometricFiber qbar y, Ffam z)
      (z : Scheme.Hom.GeometricFiber qbar y),
      (Limits.Pi.π Ffam z) (piEquiv.inv g) = g z := by
    intro g z
    have hcomp := ModuleCat.piIsoPi_inv_kernel_ι.{u + 1, u, u + 1} Ffam z
    exact congrArg (fun φ : ModuleCat.of Λ₂.{u} _ ⟶ Ffam z ↦ φ g) hcomp
  have hpi_ext : ∀ (v₁ v₂ : ↑(∏ᶜ Ffam)),
      (∀ z, (Limits.Pi.π Ffam z) v₁ = (Limits.Pi.π Ffam z) v₂) → v₁ = v₂ := by
    intro v₁ v₂ h
    apply (ConcreteCategory.bijective_of_isIso piEquiv.hom).1
    funext z
    have h1 : piEquiv.hom v₁ z = (Limits.Pi.π Ffam z) v₁ := by
      have hcomp := congrArg (fun φ : (∏ᶜ Ffam) ⟶ Ffam z ↦ φ v₁) (ModuleCat.piIsoPi_hom_ker_subtype.{u + 1, u, u + 1} Ffam z)
      exact hcomp
    have h2 : piEquiv.hom v₂ z = (Limits.Pi.π Ffam z) v₂ := by
      have hcomp := congrArg (fun φ : (∏ᶜ Ffam) ⟶ Ffam z ↦ φ v₂) (ModuleCat.piIsoPi_hom_ker_subtype.{u + 1, u, u + 1} Ffam z)
      exact hcomp
    exact h1.trans ((h z).trans h2.symm)
  refine
    { toFun := toFun
      invFun := invFun
      map_add' := fun v₁ v₂ ↦ by
        funext T
        simp [htoFun]
      left_inv := fun v ↦ by
        apply (ConcreteCategory.bijective_of_isIso ePi.hom).1
        change ePi.hom (invFun (toFun v)) = ePi.hom v
        dsimp only [invFun]
        have he_inv : ∀ w, ePi.hom (ePi.inv w) = w := fun w ↦ by simp
        rw [he_inv]
        apply hpi_ext
        intro z
        rw [hpi_eval]
        by_cases h : ∃ zI : Scheme.Hom.GeometricFiber (jI ≫ qbar) y, incl zI = z
        · simp only [h, ↓reduceDIte]
          have haux : ∀ (zI : Scheme.Hom.GeometricFiber (jI ≫ qbar) y) (heq : incl zI = z),
              heq ▸ (isoAt zI).inv (Λ₂EquivZMod2.symm (toFun v (eSub zI))) =
              Limits.Pi.π Ffam z (ePi.hom v) := by
            rintro zI rfl
            rw [htoFun, Equiv.symm_apply_apply, RingEquiv.symm_apply_apply]
            have hcomp := congrArg (fun φ : (∏ᶜ Ffam) ⟶ Ffam (incl zI) ↦ φ (ePi.hom v))
              (show (Limits.Pi.π Ffam (incl zI) ≫ (isoAt zI).hom) ≫ (isoAt zI).inv =
                Limits.Pi.π Ffam (incl zI) by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id])
            simpa using hcomp
          exact haux h.choose h.choose_spec
        · simp only [h, ↓reduceDIte]
          have hnotmem : z.1.base (IsLocalRing.closedPoint _) ∉ Set.range jI.base := by
            rintro ⟨w, hw⟩
            have hlift : ∃ zI0 : Spec (.of Ω) ⟶ I_gwx_j L a b D hs (j + 1), zI0 ≫ jI = z.1 :=
              ⟨IsOpenImmersion.lift jI z.1 (by
                rintro _ ⟨p, rfl⟩
                have hp : p = IsLocalRing.closedPoint _ := Subsingleton.elim _ _
                subst hp; exact ⟨w, hw⟩), IsOpenImmersion.lift_fac _ _ _⟩
            obtain ⟨zI0, hzI0⟩ := hlift
            exact h ⟨⟨zI0, by rw [← Category.assoc, hzI0, z.2]⟩, Subtype.ext hzI0⟩
          have hz := isZero_sheafFiber_openImmersionLowerShriek_outside (A := A₂.{u}) jI z.1 hnotmem (𝟙_ _)
          exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
      right_inv := fun f ↦ by
        funext T
        rw [htoFun]
        dsimp only [invFun]
        have he_inv : ∀ w, ePi.hom (ePi.inv w) = w := fun w ↦ by simp
        change Λ₂EquivZMod2 ((isoAt (eSub.symm T)).hom
          ((Limits.Pi.π Ffam (incl (eSub.symm T))) (ePi.hom (ePi.inv (piEquiv.inv _))))) = f T
        rw [he_inv, hpi_eval]
        have hex : ∃ zI : Scheme.Hom.GeometricFiber (jI ≫ qbar) y, incl zI = incl (eSub.symm T) :=
          ⟨eSub.symm T, rfl⟩
        simp only [hex, ↓reduceDIte]
        have haux : ∀ (zI : Scheme.Hom.GeometricFiber (jI ≫ qbar) y) (heq : incl zI = incl (eSub.symm T)),
            Λ₂EquivZMod2 ((isoAt (eSub.symm T)).hom
              (heq ▸ (isoAt zI).inv (Λ₂EquivZMod2.symm (f (eSub zI))))) = f T := by
          intro zI heq
          obtain rfl : zI = eSub.symm T := hincl_inj heq
          have h2 := congrArg (fun φ : (𝟙_ A₂.{u}) ⟶ (𝟙_ A₂.{u}) ↦ φ (Λ₂EquivZMod2.symm (f (eSub (eSub.symm T)))))
            (isoAt (eSub.symm T)).inv_hom_id
          simpa using congrArg Λ₂EquivZMod2 h2
        exact haux hex.choose hex.choose_spec }



lemma same_root_image_of_eq_ϖ {Ω : Type u} [Field Ω] [DecidableEq Ω] (m : ℕ)
    (u₁ u₂ : Spec (.of Ω) ⟶ U_gwx_j (k := k) L a b D hs m)
    (heq : u₁ ≫ ϖ_gwx_j L a b D hs m = u₂ ≫ ϖ_gwx_j L a b D hs m) :
    Finset.univ.image (fun ν : Fin m ↦ (Scheme.Spec.preimage u₁).unop.hom
      (algebraMap (R_Pj L a b D hs m) (R_Uj L a b D hs m) (xPj L a b D hs m ν))) =
    Finset.univ.image (fun ν : Fin m ↦ (Scheme.Spec.preimage u₂).unop.hom
      (algebraMap (R_Pj L a b D hs m) (R_Uj L a b D hs m) (xPj L a b D hs m ν))) := by
  have hpoly : (∏ ν : Fin m, (Polynomial.X - Polynomial.C
      ((Scheme.Spec.preimage u₁).unop.hom (algebraMap (R_Pj L a b D hs m)
        (R_Uj L a b D hs m) (xPj L a b D hs m ν))))) =
    (∏ ν : Fin m, (Polynomial.X - Polynomial.C
      ((Scheme.Spec.preimage u₂).unop.hom (algebraMap (R_Pj L a b D hs m)
        (R_Uj L a b D hs m) (xPj L a b D hs m ν))))) := by
    have hϖ_eq : (Scheme.Spec.preimage u₁).unop.hom.comp (ϖjRingHom L a b D hs m) =
        (Scheme.Spec.preimage u₂).unop.hom.comp (ϖjRingHom L a b D hs m) := by
      have h1 : (Scheme.Spec.preimage (u₁ ≫ ϖ_gwx_j L a b D hs m)).unop.hom =
          (Scheme.Spec.preimage (u₂ ≫ ϖ_gwx_j L a b D hs m)).unop.hom :=
        congrArg (fun f ↦ f.unop.hom) (congrArg Scheme.Spec.preimage heq)
      have hpre : ∀ u : Spec (.of Ω) ⟶ U_gwx_j L a b D hs m,
          (Scheme.Spec.preimage (u ≫ ϖ_gwx_j L a b D hs m)).unop.hom =
            (Scheme.Spec.preimage u).unop.hom.comp (ϖjRingHom L a b D hs m) := by
        intro u
        have := Scheme.Spec.preimage_comp u (ϖ_gwx_j L a b D hs m)
        rw [this]
        have hϖpre : (Scheme.Spec.preimage (ϖ_gwx_j L a b D hs m)).unop.hom = ϖjRingHom L a b D hs m :=
          congrArg (fun f ↦ f.unop.hom) (Scheme.Spec.preimage_map (CommRingCat.ofHom (ϖjRingHom L a b D hs m)).op)
        simp only [unop_comp, CommRingCat.hom_comp, hϖpre]
      rwa [hpre u₁, hpre u₂] at h1
    have hsym : ∀ (u : Spec (.of Ω) ⟶ U_gwx_j L a b D hs m),
        (∏ ν : Fin m, (Polynomial.X - Polynomial.C
          ((Scheme.Spec.preimage u).unop.hom (algebraMap (R_Pj L a b D hs m)
            (R_Uj L a b D hs m) (xPj L a b D hs m ν))))) =
        (symPolyPbarj L a b D hs m).map
          (((Scheme.Spec.preimage u).unop.hom.comp (ϖjRingHom L a b D hs m)).comp
            (algebraMap (R_Pbarj L a b D hs m) (R_Ij L a b D hs m))) := by
      intro u
      have hcomm : (ϖjRingHom L a b D hs m).comp (algebraMap (R_Pbarj L a b D hs m) (R_Ij L a b D hs m)) =
          (algebraMap (R_Pj L a b D hs m) (R_Uj L a b D hs m)).comp (ϖBarjRingHom L a b D hs m) := by
        ext r
        simp only [RingHom.comp_apply, ϖjRingHom]
        exact IsLocalization.map_eq (M := Submonoid.powers (dPbarj L a b D hs m)) (T := Submonoid.powers (dPj L a b D hs m)) (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp [ϖBarjRingHom, dPbarj]⟩) r
      rw [RingHom.comp_assoc, hcomm, ← RingHom.comp_assoc, ← Polynomial.map_map, map_symPolyPbarj,
        symPolyPj, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun ν _ ↦ ?_
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.comp_apply]
    rw [hsym u₁, hsym u₂, hϖ_eq]
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ν, rfl⟩
    have h0 : (∏ μ : Fin m, (Polynomial.X - Polynomial.C
        ((Scheme.Spec.preimage u₂).unop.hom (algebraMap (R_Pj L a b D hs m)
          (R_Uj L a b D hs m) (xPj L a b D hs m μ))))).eval
        ((Scheme.Spec.preimage u₁).unop.hom (algebraMap (R_Pj L a b D hs m)
          (R_Uj L a b D hs m) (xPj L a b D hs m ν))) = 0 := by
      rw [← hpoly, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ ν) (by simp)
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨μ, _, hμ⟩ := h0
    exact ⟨μ, (sub_eq_zero.mp (by simpa using hμ)).symm⟩
  · rintro ⟨ν, rfl⟩
    have h0 : (∏ μ : Fin m, (Polynomial.X - Polynomial.C
        ((Scheme.Spec.preimage u₁).unop.hom (algebraMap (R_Pj L a b D hs m)
          (R_Uj L a b D hs m) (xPj L a b D hs m μ))))).eval
        ((Scheme.Spec.preimage u₂).unop.hom (algebraMap (R_Pj L a b D hs m)
          (R_Uj L a b D hs m) (xPj L a b D hs m ν))) = 0 := by
      rw [hpoly, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ ν) (by simp)
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨μ, _, hμ⟩ := h0
    exact ⟨μ, (sub_eq_zero.mp (by simpa using hμ)).symm⟩




lemma eSucc_gwx_apply_eq_bar
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0)
    (x : Y_gwx (k := k) L) (j : ℕ)
    (v : (((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj
      (F_gwx (k := k) L a b D hs (j + 1)))
    (T : SubsetsOfSize (realGWXBadRoots (k := k) L a b D hs x) (j + 1))
    (z : Scheme.Hom.GeometricFiber (qbar_gwx_j (k := k) L a b D hs (j + 1))
      ((Y_gwx (k := k) L).algClosurePoint x))
    (hz : letI := Classical.decEq (AlgebraicClosure ((Y_gwx (k := k) L).residueField x))
      z.1 = ((realGWX_I_geometricFiber_equiv_subsets L a b D hs (j + 1) hb hdeg hD
        ((Y_gwx (k := k) L).algClosurePoint x)).symm ⟨T.1, Finset.mem_powersetCard.mp T.2⟩).1 ≫
        jI_gwx_j (k := k) L a b D hs (j + 1)) :
    have : IsFinite (qbar_gwx_j (k := k) L a b D hs (j + 1)) :=
      isFinite_qbar_gwx_j L a b D hs (j + 1) hb hdeg hD
    eSucc_gwx (k := k) L a b D hs hb hdeg hD x j v T =
      Λ₂EquivZMod2
        ((((Scheme.pointSmallEtale ((Y_gwx (k := k) L).algClosurePoint x)).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app _ ≫
          (Scheme.pointSmallEtale ((Y_gwx (k := k) L).algClosurePoint x)).sheafFiber.map
            (pullback_gwx_bar (k := k) L a b D hs j) ≫
          Etale.stalkRestrict A₂.{u} (qbar_gwx_j L a b D hs (j + 1))
            ((Y_gwx (k := k) L).algClosurePoint x) z (𝟙_ _) ≫
          (constantSheafStalkIso z.1).hom) v) := by
  classical
  have : IsFinite (qbar_gwx_j (k := k) L a b D hs (j + 1)) :=
    isFinite_qbar_gwx_j L a b D hs (j + 1) hb hdeg hD
  let y := (Y_gwx (k := k) L).algClosurePoint x
  let qbar := qbar_gwx_j (k := k) L a b D hs (j + 1)
  let jI := jI_gwx_j (k := k) L a b D hs (j + 1)
  let zI := (realGWX_I_geometricFiber_equiv_subsets L a b D hs (j + 1) hb hdeg hD y).symm
    ⟨T.1, Finset.mem_powersetCard.mp T.2⟩
  have hzeq : z = ⟨zI.1 ≫ jI, by rw [Category.assoc, zI.2]⟩ := Subtype.ext hz
  subst hzeq
  dsimp only [eSucc_gwx]
  rfl



lemma eSucc_gwx_apply_eq_pullback
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0)
    (x : Y_gwx (k := k) L) (j : ℕ)
    (v : (((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj
      (F_gwx (k := k) L a b D hs (j + 1)))
    (T : SubsetsOfSize (realGWXBadRoots (k := k) L a b D hs x) (j + 1))
    (u : Scheme.Hom.GeometricFiber (q_gwx_j (k := k) L a b D hs (j + 1))
      ((Y_gwx (k := k) L).algClosurePoint x))
    (hu : letI := Classical.decEq (AlgebraicClosure ((Y_gwx (k := k) L).residueField x))
      u.1 ≫ ϖbar_gwx_j (k := k) L a b D hs (j + 1) =
      ((realGWX_I_geometricFiber_equiv_subsets L a b D hs (j + 1) hb hdeg hD
        ((Y_gwx (k := k) L).algClosurePoint x)).symm ⟨T.1, Finset.mem_powersetCard.mp T.2⟩).1 ≫
        jI_gwx_j (k := k) L a b D hs (j + 1)) :
    haveI : IsFinite (q_gwx_j (k := k) L a b D hs (j + 1)) :=
      isFinite_q_gwx_j L a b D hs (j + 1) hb hdeg hD
    eSucc_gwx (k := k) L a b D hs hb hdeg hD x j v T =
      Λ₂EquivZMod2
        ((((Scheme.pointSmallEtale ((Y_gwx (k := k) L).algClosurePoint x)).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app _ ≫
          (Scheme.pointSmallEtale ((Y_gwx (k := k) L).algClosurePoint x)).sheafFiber.map
            (pullback_gwx_succ (k := k) L a b D hs j) ≫
          Etale.stalkRestrict A₂.{u} (q_gwx_j L a b D hs (j + 1))
            ((Y_gwx (k := k) L).algClosurePoint x) u (𝟙_ _) ≫
          (constantSheafStalkIso u.1).hom) v) := by
  classical
  have : IsFinite (q_gwx_j (k := k) L a b D hs (j + 1)) :=
    isFinite_q_gwx_j L a b D hs (j + 1) hb hdeg hD
  have : IsFinite (qbar_gwx_j (k := k) L a b D hs (j + 1)) :=
    isFinite_qbar_gwx_j L a b D hs (j + 1) hb hdeg hD
  let y := (Y_gwx (k := k) L).algClosurePoint x
  rw [eSucc_gwx_apply_eq_bar L a b D hs hb hdeg hD x j v T
    ⟨u.1 ≫ ϖbar_gwx_j L a b D hs (j + 1), by rw [Category.assoc, ϖbar_comp_qbar_j, u.2]⟩ hu]
  congr 1
  have hcomp : (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_succ (k := k) L a b D hs j) ≫
      Etale.stalkRestrict A₂.{u} (q_gwx_j L a b D hs (j + 1)) y u (𝟙_ _) ≫
      (constantSheafStalkIso u.1).hom =
      (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_bar (k := k) L a b D hs j) ≫
      Etale.stalkRestrict A₂.{u} (qbar_gwx_j L a b D hs (j + 1)) y
        ⟨u.1 ≫ ϖbar_gwx_j L a b D hs (j + 1), by rw [Category.assoc, ϖbar_comp_qbar_j, u.2]⟩ (𝟙_ _) ≫
      (constantSheafStalkIso (u.1 ≫ ϖbar_gwx_j L a b D hs (j + 1))).hom := by
    dsimp only [pullback_gwx_succ]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    congr 1
    have hst := sheafFiber_map_lowerStarConstantSheafPullback_stalkRestrict (Λ := Λ₂.{u})
      (qbar_gwx_j L a b D hs (j + 1)) (q_gwx_j L a b D hs (j + 1))
      (ϖbar_gwx_j L a b D hs (j + 1)) (ϖbar_comp_qbar_j L a b D hs (j + 1)) y u
    have hst' := congrArg (· ≫ (constantSheafStalkIso u.1).hom) hst
    dsimp only at hst'
    rw [Category.assoc, Category.assoc] at hst'
    rw [constantSheafStalkTransition_comp_η (ϖbar_gwx_j L a b D hs (j + 1)) u.1] at hst'
    exact hst'
  rw [hcomp]



lemma hd0_gwx
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0)
    (x : Y_gwx (k := k) L) (v) :
    eSucc_gwx (k := k) L a b D hs hb hdeg hD x 0
        ((((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).map
          (d0_gwx (k := k) L a b D hs) v) =
      aug (realGWXBadRoots (k := k) L a b D hs x) (e0_gwx (k := k) L a b D hs x v) := by
  classical
  have : IsFinite (qbar_gwx_j (k := k) L a b D hs 1) :=
    isFinite_qbar_gwx_j L a b D hs 1 hb hdeg hD
  funext T
  let y := (Y_gwx (k := k) L).algClosurePoint x
  let qbar := qbar_gwx_j (k := k) L a b D hs 1
  let jI := jI_gwx_j (k := k) L a b D hs 1
  let zI := (realGWX_I_geometricFiber_equiv_subsets L a b D hs 1 hb hdeg hD y).symm
    ⟨T.1, Finset.mem_powersetCard.mp T.2⟩
  let z : Scheme.Hom.GeometricFiber qbar y := ⟨zI.1 ≫ jI, by rw [Category.assoc, zI.2]⟩
  rw [eSucc_gwx_apply_eq_bar L a b D hs hb hdeg hD x 0 _ T z rfl]
  dsimp only [e0_gwx, aug]
  have hnat := ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.naturality
    (d0_gwx (k := k) L a b D hs)
  have hcomp : (((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).map
        (d0_gwx (k := k) L a b D hs) ≫
      ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app (F_gwx L a b D hs 1) ≫
      (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_bar (k := k) L a b D hs 0) ≫
      Etale.stalkRestrict A₂.{u} qbar y z (𝟙_ _) ≫
      (constantSheafStalkIso z.1).hom =
    ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app (F_gwx L a b D hs 0) ≫
      (constantSheafStalkIso y).hom := by
    change (Scheme.pointSmallEtale y).ulift.sheafFiber.map (d0_gwx (k := k) L a b D hs) ≫
      ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app (F_gwx L a b D hs 1) ≫
      (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_bar (k := k) L a b D hs 0) ≫
      Etale.stalkRestrict A₂.{u} qbar y z (𝟙_ _) ≫
      (constantSheafStalkIso z.1).hom = _
    rw [← Category.assoc, hnat, Category.assoc]
    congr 1
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, d0_gwx_comp_counit]
    have : ∀ (y' : Spec (.of (AlgebraicClosure ((Y_gwx (k := k) L).residueField x))) ⟶ Y_gwx (k := k) L)
        (z' : Scheme.Hom.GeometricFiber qbar y'),
        (Scheme.pointSmallEtale y').sheafFiber.map (Functor.LaxMonoidal.ε (qbar)_*[A₂.{u}]) ≫
          Etale.stalkRestrict A₂.{u} qbar y' z' (𝟙_ _) ≫ (constantSheafStalkIso z'.1).hom =
        (constantSheafStalkIso y').hom := by
      rintro y' ⟨z1, rfl⟩
      exact constantSheafStalkTransition_comp_η qbar z1
    exact this y z
  have hev := congrArg (fun φ : _ ⟶ 𝟙_ A₂.{u} ↦ Λ₂EquivZMod2 (φ v)) hcomp
  exact hev



lemma hdSucc_gwx
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0)
    (x : Y_gwx (k := k) L) (j : ℕ) (v) :
    eSucc_gwx (k := k) L a b D hs hb hdeg hD x (j + 1)
        ((((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).map
          (dSucc_gwx (k := k) L a b D hs hb hdeg hD j) v) =
      diff (realGWXBadRoots (k := k) L a b D hs x) (j + 1)
        (eSucc_gwx (k := k) L a b D hs hb hdeg hD x j v) := by
  classical
  have : IsFinite (qbar_gwx_j (k := k) L a b D hs (j + 1)) :=
    isFinite_qbar_gwx_j L a b D hs (j + 1) hb hdeg hD
  have : IsFinite (q_gwx_j (k := k) L a b D hs (j + 2)) :=
    isFinite_q_gwx_j L a b D hs (j + 2) hb hdeg hD
  have : ∀ i : Fin (j + 2), IsFinite (πbar_gwx_j (k := k) L a b D hs (j + 1) i) := fun i ↦
    isFinite_πbar_gwx_j L a b D hs (j + 1) i hb hdeg hD
  funext T
  have hTprop := Finset.mem_powersetCard.mp T.2
  let Ω := AlgebraicClosure ((Y_gwx (k := k) L).residueField x)
  let y : Spec (.of Ω) ⟶ Y_gwx (k := k) L := (Y_gwx (k := k) L).algClosurePoint x
  let φY : CoordX0 k L →+* Ω := (Scheme.Spec.preimage y).unop.hom
  have hy : Spec.map (CommRingCat.ofHom φY) = y := Scheme.Spec.map_preimage y
  let eT : Fin (j + 2) ≃ T.1 := (Fintype.equivFinOfCardEq (by simp [hTprop.2])).symm
  let r : Fin (j + 2) → Ω := fun ν ↦ (eT ν).1
  have hr_bad : ∀ ν, IsBadRoot (k := k) L a b D hs φY (r ν) := fun ν ↦
    (mem_badRootsFinset L a b D hs φY hb hdeg hD (r ν)).mp (hTprop.1 (eT ν).2)
  have hr_inj : Function.Injective r := fun ν₁ ν₂ h ↦ eT.injective (Subtype.ext h)
  let φU : R_Uj (k := k) L a b D hs (j + 2) →+* Ω :=
    ringHomOfDistinctBadRoots L a b D hs (j + 2) φY r hr_bad hr_inj
  let uU : Spec (.of Ω) ⟶ U_gwx_j (k := k) L a b D hs (j + 2) := Spec.map (CommRingCat.ofHom φU)
  let uP : Spec (.of Ω) ⟶ P_gwx_j (k := k) L a b D hs (j + 2) := uU ≫ jU_gwx_j L a b D hs (j + 2)
  have huP_y : uP ≫ q_gwx_j L a b D hs (j + 2) = y := by
    dsimp [uP, uU, jU_gwx_j, q_gwx_j]
    rw [← hy, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    exact ringHomOfDistinctBadRoots_base L a b D hs (j + 2) φY r hr_bad hr_inj
  have huP_ϖbar : uP ≫ ϖbar_gwx_j L a b D hs (j + 2) =
      ((realGWX_I_geometricFiber_equiv_subsets L a b D hs (j + 2) hb hdeg hD y).symm
        ⟨T.1, hTprop⟩).1 ≫ jI_gwx_j L a b D hs (j + 2) := by
    dsimp only [uP]
    rw [Category.assoc, (isPullback_gwx_j L a b D hs (j + 2)).w, ← Category.assoc]
    refine congrArg (· ≫ jI_gwx_j L a b D hs (j + 2)) ?_
    let z0 := (realGWX_I_geometricFiber_equiv_subsets L a b D hs (j + 2) hb hdeg hD y).symm ⟨T.1, hTprop⟩
    obtain ⟨u₀, hu₀⟩ := exists_lift_ϖ_gwx_j L a b D hs (j + 2) z0.1
    rw [← hu₀]
    refine eq_ϖ_of_same_badRoot_image L a b D hs (j + 2) y uU u₀ huP_y ?_ ?_
    · rw [← ϖbar_comp_qbar_j, ← Category.assoc (jU_gwx_j L a b D hs (j + 2)),
        (isPullback_gwx_j L a b D hs (j + 2)).w, Category.assoc, ← Category.assoc u₀, hu₀, z0.2]
    · have himgU : Finset.univ.image (fun ν ↦ (Scheme.Spec.preimage uU).unop.hom
          (algebraMap (R_Pj L a b D hs (j + 2)) (R_Uj L a b D hs (j + 2)) (xPj L a b D hs (j + 2) ν))) = T.1 := by
        have hpre : (Scheme.Spec.preimage uU).unop.hom = φU :=
          congrArg (fun g ↦ g.unop.hom) (Scheme.Spec.preimage_map (CommRingCat.ofHom φU).op)
        rw [hpre]
        ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and, φU, ringHomOfDistinctBadRoots_xPj]
        constructor
        · rintro ⟨ν, rfl⟩; exact (eT ν).2
        · intro hw; exact ⟨eT.symm ⟨w, hw⟩, by simp [r]⟩
      rw [himgU]
      have hz0_eq := Equiv.apply_symm_apply
        (realGWX_I_geometricFiber_equiv_subsets L a b D hs (j + 2) hb hdeg hD y) ⟨T.1, hTprop⟩
      have hT_eq : T.1 = (realGWX_I_geometricFiber_equiv_subsets L a b D hs (j + 2) hb hdeg hD y z0).1 :=
        (congrArg Subtype.val hz0_eq).symm
      rw [hT_eq]
      exact same_root_image_of_eq_ϖ L a b D hs (j + 2) _ u₀
        (by rw [hu₀]; exact (exists_lift_ϖ_gwx_j L a b D hs (j + 2) z0.1).choose_spec)
  rw [eSucc_gwx_apply_eq_pullback L a b D hs hb hdeg hD x (j + 1) _ T ⟨uP, huP_y⟩ huP_ϖbar]
  have hnat := ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.naturality
    (dSucc_gwx (k := k) L a b D hs hb hdeg hD j)
  have hLHS_eq :
      ((((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).map
          (dSucc_gwx (k := k) L a b D hs hb hdeg hD j) ≫
        ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app _ ≫
        (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_succ (k := k) L a b D hs (j + 1)) ≫
        Etale.stalkRestrict A₂.{u} (q_gwx_j L a b D hs (j + 2)) y ⟨uP, huP_y⟩ (𝟙_ _) ≫
        (constantSheafStalkIso uP).hom) v =
      ∑ i : Fin (j + 2),
        (((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app _ ≫
          (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_bar (k := k) L a b D hs j) ≫
          Etale.stalkRestrict A₂.{u} (qbar_gwx_j L a b D hs (j + 1)) y
            ⟨uP ≫ πbar_gwx_j L a b D hs (j + 1) i, by rw [Category.assoc, πbar_comp_qbar_j, huP_y]⟩ (𝟙_ _) ≫
          (constantSheafStalkIso (uP ≫ πbar_gwx_j L a b D hs (j + 1) i)).hom) v := by
    have hmap : (((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).map
          (dSucc_gwx (k := k) L a b D hs hb hdeg hD j) ≫
        ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app (F_gwx L a b D hs (j + 2)) ≫
        (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_succ (k := k) L a b D hs (j + 1)) ≫
        Etale.stalkRestrict A₂.{u} (q_gwx_j L a b D hs (j + 2)) y ⟨uP, huP_y⟩ (𝟙_ _) ≫
        (constantSheafStalkIso uP).hom =
      ∑ i : Fin (j + 2),
        ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app _ ≫
          (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_bar (k := k) L a b D hs j) ≫
          Etale.stalkRestrict A₂.{u} (qbar_gwx_j L a b D hs (j + 1)) y
            ⟨uP ≫ πbar_gwx_j L a b D hs (j + 1) i, by rw [Category.assoc, πbar_comp_qbar_j, huP_y]⟩ (𝟙_ _) ≫
          (constantSheafStalkIso (uP ≫ πbar_gwx_j L a b D hs (j + 1) i)).hom := by
      have hnat' : (((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).map
            (dSucc_gwx (k := k) L a b D hs hb hdeg hD j) ≫
          ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app (F_gwx L a b D hs (j + 2)) =
          ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app (F_gwx L a b D hs (j + 1)) ≫
          (Scheme.pointSmallEtale y).sheafFiber.map (dSucc_gwx (k := k) L a b D hs hb hdeg hD j) := hnat
      have hstep_nat : (((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).map
              (dSucc_gwx (k := k) L a b D hs hb hdeg hD j) ≫
            ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app (F_gwx L a b D hs (j + 2)) ≫
            (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_succ (k := k) L a b D hs (j + 1)) ≫
            Etale.stalkRestrict A₂.{u} (q_gwx_j L a b D hs (j + 2)) y ⟨uP, huP_y⟩ (𝟙_ _) ≫
            (constantSheafStalkIso uP).hom =
          ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app (F_gwx L a b D hs (j + 1)) ≫
            (Scheme.pointSmallEtale y).sheafFiber.map
              (orderedDj (Λ := Λ₂.{u}) (qbar_gwx_j L a b D hs (j + 1)) (q_gwx_j L a b D hs (j + 2))
                (pullback_gwx_bar L a b D hs j) (πbar_gwx_j L a b D hs (j + 1))
                (fun i ↦ πbar_comp_qbar_j L a b D hs (j + 1) i)) ≫
            Etale.stalkRestrict A₂.{u} (q_gwx_j L a b D hs (j + 2)) y ⟨uP, huP_y⟩ (𝟙_ _) ≫
            (constantSheafStalkIso uP).hom := by
        change (Scheme.pointSmallEtale y).ulift.sheafFiber.map (dSucc_gwx (k := k) L a b D hs hb hdeg hD j) ≫
          ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app (F_gwx L a b D hs (j + 2)) ≫
          (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_succ (k := k) L a b D hs (j + 1)) ≫
          Etale.stalkRestrict A₂.{u} (q_gwx_j L a b D hs (j + 2)) y ⟨uP, huP_y⟩ (𝟙_ _) ≫
          (constantSheafStalkIso uP).hom = _
        rw [← Category.assoc, hnat, Category.assoc]
        congr 1
        have hcomp_dj := congrArg (· ≫ Etale.stalkRestrict A₂.{u} (q_gwx_j L a b D hs (j + 2)) y ⟨uP, huP_y⟩ (𝟙_ _) ≫
          (constantSheafStalkIso uP).hom)
          ((CategoryTheory.Functor.map_comp (Scheme.pointSmallEtale y).sheafFiber
            (dSucc_gwx (k := k) L a b D hs hb hdeg hD j) (pullback_gwx_succ (k := k) L a b D hs (j + 1))).symm.trans
            (congrArg (Scheme.pointSmallEtale y).sheafFiber.map (dSucc_gwx_comp_pullback L a b D hs hb hdeg hD j)))
        dsimp only at hcomp_dj
        rw [Category.assoc] at hcomp_dj
        exact hcomp_dj
      rw [hstep_nat]
      dsimp only [orderedDj]
      have hsum : (Scheme.pointSmallEtale y).sheafFiber.map
          (∑ i : Fin (j + 2), pullback_gwx_bar (k := k) L a b D hs j ≫
            lowerStarConstantSheafPullback (Λ := Λ₂.{u}) (qbar_gwx_j L a b D hs (j + 1))
              (q_gwx_j L a b D hs (j + 2)) (πbar_gwx_j L a b D hs (j + 1) i)
              (πbar_comp_qbar_j L a b D hs (j + 1) i)) =
          ∑ i : Fin (j + 2), (Scheme.pointSmallEtale y).sheafFiber.map
            (pullback_gwx_bar (k := k) L a b D hs j ≫
              lowerStarConstantSheafPullback (Λ := Λ₂.{u}) (qbar_gwx_j L a b D hs (j + 1))
                (q_gwx_j L a b D hs (j + 2)) (πbar_gwx_j L a b D hs (j + 1) i)
                (πbar_comp_qbar_j L a b D hs (j + 1) i)) := by

        let f : Fin (j + 2) → _ := fun i ↦ pullback_gwx_bar (k := k) L a b D hs j ≫
          lowerStarConstantSheafPullback (Λ := Λ₂.{u}) (qbar_gwx_j L a b D hs (j + 1))
            (q_gwx_j L a b D hs (j + 2)) (πbar_gwx_j L a b D hs (j + 1) i)
            (πbar_comp_qbar_j L a b D hs (j + 1) i)
        change colimMap ((Functor.Elements.π (Scheme.pointSmallEtale y).fiber).op.whiskerLeft
          (∑ i : Fin (j + 2), f i).hom) = ∑ i : Fin (j + 2), colimMap
            ((Functor.Elements.π (Scheme.pointSmallEtale y).fiber).op.whiskerLeft (f i).hom)
        apply colimit.hom_ext
        intro c
        rw [ι_colimMap, Preadditive.comp_sum]
        have hsum_app : ((Functor.Elements.π (Scheme.pointSmallEtale y).fiber).op.whiskerLeft
            (∑ i : Fin (j + 2), f i).hom).app c =
            ∑ i : Fin (j + 2), ((Functor.Elements.π (Scheme.pointSmallEtale y).fiber).op.whiskerLeft
              (f i).hom).app c := by
          change (∑ i ∈ (Finset.univ : Finset (Fin (j + 2))), f i).hom.app _ =
            ∑ i ∈ (Finset.univ : Finset (Fin (j + 2))), (f i).hom.app _
          induction (Finset.univ : Finset (Fin (j + 2))) using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congrArg ((f a).hom.app _ + ·) ih
        rw [hsum_app, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ (ι_colimMap _ c).symm
      rw [hsum, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      congr 2
      have hst := sheafFiber_map_lowerStarConstantSheafPullback_stalkRestrict (Λ := Λ₂.{u})
        (qbar_gwx_j L a b D hs (j + 1)) (q_gwx_j L a b D hs (j + 2))
        (πbar_gwx_j L a b D hs (j + 1) i) (πbar_comp_qbar_j L a b D hs (j + 1) i) y ⟨uP, huP_y⟩
      have hst' := congrArg (· ≫ (constantSheafStalkIso uP).hom) hst
      dsimp only at hst'
      rw [Category.assoc, Category.assoc] at hst'
      rw [constantSheafStalkTransition_comp_η (πbar_gwx_j L a b D hs (j + 1) i) uP] at hst'
      exact hst'
    have hev := congrArg (fun φ : _ ⟶ 𝟙_ A₂.{u} ↦ φ v) hmap
    have hsum_ev : ∀ (s : Finset (Fin (j + 2))) (g : Fin (j + 2) → ((((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj (F_gwx L a b D hs (j + 1)) ⟶ 𝟙_ A₂.{u})),
        (∑ i ∈ s, g i) v = ∑ i ∈ s, (g i) v := by
      intro s g
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (g a v + ·) ih
    exact hev.trans (hsum_ev Finset.univ _)
  change Λ₂EquivZMod2
      (((((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).map
          (dSucc_gwx (k := k) L a b D hs hb hdeg hD j) ≫
        ((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app _ ≫
        (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_succ (k := k) L a b D hs (j + 1)) ≫
        Etale.stalkRestrict A₂.{u} (q_gwx_j L a b D hs (j + 2)) y ⟨uP, huP_y⟩ (𝟙_ _) ≫
        (constantSheafStalkIso uP).hom) v) = _
  rw [hLHS_eq, map_sum]
  have hterm : ∀ i : Fin (j + 2),
      Λ₂EquivZMod2
        ((((Scheme.pointSmallEtale y).uliftSheafFiberIso.{u + 1} A₂.{u}).hom.app _ ≫
          (Scheme.pointSmallEtale y).sheafFiber.map (pullback_gwx_bar (k := k) L a b D hs j) ≫
          Etale.stalkRestrict A₂.{u} (qbar_gwx_j L a b D hs (j + 1)) y
            ⟨uP ≫ πbar_gwx_j L a b D hs (j + 1) i, by rw [Category.assoc, πbar_comp_qbar_j, huP_y]⟩ (𝟙_ _) ≫
          (constantSheafStalkIso (uP ≫ πbar_gwx_j L a b D hs (j + 1) i)).hom) v) =
      eSucc_gwx (k := k) L a b D hs hb hdeg hD x j v
        ⟨T.1.erase (r i), Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans (Finset.erase_subset _ _) hTprop.1,
          by rw [Finset.card_erase_of_mem (eT i).2, hTprop.2]; omega⟩⟩ := by
    intro i
    symm
    refine eSucc_gwx_apply_eq_bar L a b D hs hb hdeg hD x j v
      ⟨T.1.erase (r i), Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans (Finset.erase_subset _ _) hTprop.1,
        by rw [Finset.card_erase_of_mem (eT i).2, hTprop.2]; omega⟩⟩
      ⟨uP ≫ πbar_gwx_j L a b D hs (j + 1) i, by rw [Category.assoc, πbar_comp_qbar_j, huP_y]⟩ ?_
    let r_i : Fin (j + 1) → Ω := fun ν ↦ r (i.succAbove ν)
    have hr_i_bad : ∀ ν, IsBadRoot (k := k) L a b D hs φY (r_i ν) := fun ν ↦ hr_bad (i.succAbove ν)
    have hr_i_inj : Function.Injective r_i := hr_inj.comp Fin.succAbove_right_injective
    let φU_i : R_Uj (k := k) L a b D hs (j + 1) →+* Ω :=
      ringHomOfDistinctBadRoots L a b D hs (j + 1) φY r_i hr_i_bad hr_i_inj
    let uU_i : Spec (.of Ω) ⟶ U_gwx_j (k := k) L a b D hs (j + 1) := Spec.map (CommRingCat.ofHom φU_i)
    have huU_i_eq : uU_i ≫ jU_gwx_j L a b D hs (j + 1) = uP ≫ π_gwx_j L a b D hs (j + 1) i := by
      dsimp only [uU_i, uP, uU, jU_gwx_j, π_gwx_j]
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext
      ext w
      · have h1 := RingHom.congr_fun (ringHomOfDistinctBadRoots_base L a b D hs (j + 1) φY r_i hr_i_bad hr_i_inj) (MvPolynomial.C w)
        have h2 := RingHom.congr_fun (ringHomOfDistinctBadRoots_base L a b D hs (j + 2) φY r hr_bad hr_inj) (MvPolynomial.C w)
        simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
        have hfix : reindexQuotRingHom L a b D hs i.succAbove (Ideal.Quotient.mk _ (MvPolynomial.C w)) =
            Ideal.Quotient.mk _ (MvPolynomial.C w) := by simp [reindexQuotRingHom, reindexAmbPoly0]
        rw [hfix]
        simpa [baseToQuot, φU, φU_i] using h1.trans h2.symm
      · rcases w with ℓ | ν
        · have h1 := RingHom.congr_fun (ringHomOfDistinctBadRoots_base L a b D hs (j + 1) φY r_i hr_i_bad hr_i_inj) (MvPolynomial.X ℓ)
          have h2 := RingHom.congr_fun (ringHomOfDistinctBadRoots_base L a b D hs (j + 2) φY r hr_bad hr_inj) (MvPolynomial.X ℓ)
          simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
          have hfix : reindexQuotRingHom L a b D hs i.succAbove (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl ℓ))) =
              Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl ℓ)) := by simp [reindexQuotRingHom, reindexAmbPoly0]
          rw [hfix]
          simpa [baseToQuot, φU, φU_i] using h1.trans h2.symm
        · simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
          change φU_i (algebraMap (R_Pj L a b D hs (j + 1)) (R_Uj L a b D hs (j + 1)) (xPj L a b D hs (j + 1) ν)) =
            φU (algebraMap (R_Pj L a b D hs (j + 2)) (R_Uj L a b D hs (j + 2))
              (reindexQuotRingHom L a b D hs i.succAbove (xPj L a b D hs (j + 1) ν)))
          rw [reindexQuotRingHom_xPj, ringHomOfDistinctBadRoots_xPj, ringHomOfDistinctBadRoots_xPj]
    dsimp only [πbar_gwx_j]
    rw [← Category.assoc, ← huU_i_eq, Category.assoc, (isPullback_gwx_j L a b D hs (j + 1)).w, ← Category.assoc]
    congr 1
    let T_i : { S' : Finset Ω // S' ⊆ badRootsFinset L a b D hs φY ∧ S'.card = j + 1 } :=
      ⟨T.1.erase (r i), Finset.Subset.trans (Finset.erase_subset _ _) hTprop.1,
        by rw [Finset.card_erase_of_mem (eT i).2, hTprop.2]; omega⟩
    let z0 := (realGWX_I_geometricFiber_equiv_subsets L a b D hs (j + 1) hb hdeg hD y).symm T_i
    obtain ⟨u₀, hu₀⟩ := exists_lift_ϖ_gwx_j L a b D hs (j + 1) z0.1
    rw [← hu₀]
    refine eq_ϖ_of_same_badRoot_image L a b D hs (j + 1) y uU_i u₀ ?_ ?_ ?_
    · rw [← Category.assoc, huU_i_eq, Category.assoc, π_comp_q_j, huP_y]
    · rw [← ϖbar_comp_qbar_j, ← Category.assoc (jU_gwx_j L a b D hs (j + 1)),
        (isPullback_gwx_j L a b D hs (j + 1)).w, Category.assoc, ← Category.assoc u₀, hu₀, z0.2]
    · have himgU : Finset.univ.image (fun ν ↦ (Scheme.Spec.preimage uU_i).unop.hom
          (algebraMap (R_Pj L a b D hs (j + 1)) (R_Uj L a b D hs (j + 1)) (xPj L a b D hs (j + 1) ν))) = T.1.erase (r i) := by
        have hpre : (Scheme.Spec.preimage uU_i).unop.hom = φU_i :=
          congrArg (fun g ↦ g.unop.hom) (Scheme.Spec.preimage_map (CommRingCat.ofHom φU_i).op)
        rw [hpre]
        ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and, φU_i, ringHomOfDistinctBadRoots_xPj, Finset.mem_erase]
        constructor
        · rintro ⟨ν, rfl⟩
          exact ⟨fun h ↦ Fin.succAbove_ne i ν (hr_inj h), (eT (i.succAbove ν)).2⟩
        · rintro ⟨hne, hw⟩
          have hne_idx : eT.symm ⟨w, hw⟩ ≠ i := fun h ↦ hne (by
            have := congrArg (fun t ↦ (eT t).1) h
            simpa [r] using this)
          obtain ⟨ν, hν⟩ := Fin.exists_succAbove_eq hne_idx
          refine ⟨ν, ?_⟩
          change (eT (i.succAbove ν)).1 = w
          rw [hν]; simp
      rw [himgU]
      have hz0_eq := Equiv.apply_symm_apply
        (realGWX_I_geometricFiber_equiv_subsets L a b D hs (j + 1) hb hdeg hD y) T_i
      have hT_eq : T.1.erase (r i) =
          (realGWX_I_geometricFiber_equiv_subsets L a b D hs (j + 1) hb hdeg hD y z0).1 :=
        (congrArg Subtype.val hz0_eq).symm
      rw [hT_eq]
      exact same_root_image_of_eq_ϖ L a b D hs (j + 1) _ u₀
        (by rw [hu₀]; exact (exists_lift_ϖ_gwx_j L a b D hs (j + 1) z0.1).choose_spec)
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i)]
  dsimp only [diff]
  refine Finset.sum_equiv eT (fun _ ↦ by simp) (fun i _ ↦ rfl)




def realGWXMod2SimplexSheafComplex
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) :
    Mod2SimplexSheafComplex (Y_gwx (k := k) L) where
  F := F_gwx (k := k) L a b D hs
  d := d_gwx (k := k) L a b D hs hb hdeg hD
  α := fun x ↦ AlgebraicClosure ((Y_gwx (k := k) L).residueField x)
  S := realGWXBadRoots (k := k) L a b D hs
  e0 := e0_gwx (k := k) L a b D hs
  eSucc := eSucc_gwx (k := k) L a b D hs hb hdeg hD
  hd0 := hd0_gwx (k := k) L a b D hs hb hdeg hD
  hdSucc := hdSucc_gwx (k := k) L a b D hs hb hdeg hD






theorem realGWX_d_zero_comp_one
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) :
    (realGWXMod2SimplexSheafComplex L a b D hs hb hdeg hD).d 0 ≫
      (realGWXMod2SimplexSheafComplex L a b D hs hb hdeg hD).d 1 = 0 :=
  (realGWXMod2SimplexSheafComplex L a b D hs hb hdeg hD).d_zero_comp_one



theorem realGWX_d_succ_comp_succ
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) (j : ℕ) :
    (realGWXMod2SimplexSheafComplex L a b D hs hb hdeg hD).d (j + 1) ≫
      (realGWXMod2SimplexSheafComplex L a b D hs hb hdeg hD).d (j + 2) = 0 :=
  (realGWXMod2SimplexSheafComplex L a b D hs hb hdeg hD).d_succ_comp_succ j




theorem realGWX_exact_at_degree_zero_everywhere
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) :
    let C := realGWXMod2SimplexSheafComplex L a b D hs hb hdeg hD
    (ShortComplex.mk (C.d 0) (C.d 1) C.d_zero_comp_one).Exact := by
  intro C
  refine shortComplex_exact_of_stalkwise_exact _ fun x ↦ ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro v hv
  by_cases hne : (C.S x).Nonempty
  · have hdiff0 : diff (C.S x) 1 (C.eSucc x 0 v) = 0 := by
      dsimp only [ShortComplex.map_g] at hv
      rw [← C.hdSucc x 0 v, hv, map_zero]
    obtain ⟨c, hc⟩ := GouGWXMod2TruncatedSimplexExact.exact_at_degree_zero (C.S x) hne (C.eSucc x 0 v) hdiff0
    refine ⟨(C.e0 x).symm c, ?_⟩
    apply (C.eSucc x 0).injective
    dsimp only [ShortComplex.map_f]
    rw [C.hd0 x, AddEquiv.apply_symm_apply, hc]
  · refine ⟨0, ?_⟩
    apply (C.eSucc x 0).injective
    funext T
    exfalso
    have hTp := Finset.mem_powersetCard.mp T.2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < T.1.card)
    exact hne ⟨w, hTp.1 hw⟩



theorem realGWX_exact_at_degree_succ_everywhere
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) (j : ℕ) :
    let C := realGWXMod2SimplexSheafComplex L a b D hs hb hdeg hD
    (ShortComplex.mk (C.d (j + 1)) (C.d (j + 2)) (C.d_succ_comp_succ j)).Exact := by
  intro C
  refine shortComplex_exact_of_stalkwise_exact _ fun x ↦ ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro v hv
  by_cases hne : (C.S x).Nonempty
  · have hdiff0 : diff (C.S x) (j + 2) (C.eSucc x (j + 1) v) = 0 := by
      dsimp only [ShortComplex.map_g] at hv
      rw [← C.hdSucc x (j + 1) v, hv, map_zero]
    obtain ⟨ψ, hψ⟩ := GouGWXMod2TruncatedSimplexExact.exact_at_degree_succ (C.S x) hne (j + 1)
      (C.eSucc x (j + 1) v) hdiff0
    refine ⟨(C.eSucc x j).symm ψ, ?_⟩
    apply (C.eSucc x (j + 1)).injective
    dsimp only [ShortComplex.map_f]
    rw [C.hdSucc x j, AddEquiv.apply_symm_apply, hψ]
  · refine ⟨0, ?_⟩
    apply (C.eSucc x (j + 1)).injective
    funext T
    exfalso
    have hTp := Finset.mem_powersetCard.mp T.2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < T.1.card)
    exact hne ⟨w, hTp.1 hw⟩






theorem realGWX_ker_d0_stalk_isZero_iff
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) (x : Y_gwx (k := k) L) :
    let C := realGWXMod2SimplexSheafComplex L a b D hs hb hdeg hD
    IsZero ((((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj (kernel (C.d 0))) ↔
      (realGWXBadRoots (k := k) L a b D hs x).Nonempty := by
  intro C
  let F := ((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})
  have : PreservesFiniteLimits F := inferInstance
  let eK : F.obj (kernel (C.d 0)) ≅ kernel (F.map (C.d 0)) := PreservesKernel.iso F (C.d 0)
  have hiff : IsZero (F.obj (kernel (C.d 0))) ↔ IsZero (kernel (F.map (C.d 0))) :=
    ⟨fun h ↦ h.of_iso eK.symm, fun h ↦ h.of_iso eK⟩
  rw [hiff, ModuleCat.isZero_iff_subsingleton]
  constructor
  · intro hsub
    by_contra hempty
    have hd0_zero : F.map (C.d 0) = 0 := by
      apply ModuleCat.hom_ext; ext v
      apply (C.eSucc x 0).injective
      funext T
      exfalso
      have hTp := Finset.mem_powersetCard.mp T.2
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < T.1.card)
      exact hempty ⟨w, hTp.1 hw⟩
    let liftId : F.obj (C.F 0) ⟶ kernel (F.map (C.d 0)) :=
      kernel.lift (F.map (C.d 0)) (𝟙 _) (by rw [hd0_zero, Category.id_comp])
    have hret : liftId ≫ kernel.ι (F.map (C.d 0)) = 𝟙 _ := kernel.lift_ι _ _ _
    have h01 : (0 : ZMod 2) = 1 := by
      have h := congrArg (kernel.ι (F.map (C.d 0))) (Subsingleton.elim (liftId ((C.e0 x).symm 0)) (liftId ((C.e0 x).symm 1)))
      have h' : (C.e0 x).symm 0 = (C.e0 x).symm 1 := by
        simpa [← LinearMap.comp_apply, ← ModuleCat.hom_comp, hret] using h
      simpa using congrArg (C.e0 x) h'
    exact zero_ne_one h01
  · intro hne
    have hmono : Mono (F.map (C.d 0)) := by
      rw [ModuleCat.mono_iff_injective]
      intro v₁ v₂ h
      apply (C.e0 x).injective
      apply aug_injective (C.S x) hne
      rw [← C.hd0 x v₁, ← C.hd0 x v₂, h]
    refine ⟨fun a b ↦ ?_⟩
    have h1 : (kernel.ι (F.map (C.d 0))) a = (kernel.ι (F.map (C.d 0))) b := by
      apply (ModuleCat.mono_iff_injective _).mp hmono
      have hcond := kernel.condition (F.map (C.d 0))
      have ha := congrArg (fun φ : kernel (F.map (C.d 0)) ⟶ F.obj (C.F 1) ↦ φ a) hcond
      have hb' := congrArg (fun φ : kernel (F.map (C.d 0)) ⟶ F.obj (C.F 1) ↦ φ b) hcond
      simpa using ha.trans hb'.symm
    exact (ModuleCat.mono_iff_injective _).mp inferInstance h1








theorem realGWX_coker_d_stalk_isZero_of_card_le
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) (K : ℕ) (x : Y_gwx (k := k) L)
    (hcard : (realGWXBadRoots (k := k) L a b D hs x).card ≤ K + 1) :
    let C := realGWXMod2SimplexSheafComplex L a b D hs hb hdeg hD
    IsZero ((((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})).obj
      (cokernel (C.d K))) := by
  intro C
  let F := ((Y_gwx (k := k) L).uliftPointSmallEtale x).sheafFiber (A := A₂.{u})
  have : PreservesFiniteColimits F := inferInstance
  let eC : F.obj (cokernel (C.d K)) ≅ cokernel (F.map (C.d K)) := PreservesCokernel.iso F (C.d K)
  have hepi : Epi (F.map (C.d K)) := by
    rw [ModuleCat.epi_iff_surjective]
    intro w
    cases K with
    | zero =>
      by_cases hne : (C.S x).Nonempty
      · have hcard' : (C.S x).card ≤ 1 := hcard
        obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (le_antisymm hcard' (Finset.card_pos.mpr hne))
        refine ⟨(C.e0 x).symm (C.eSucc x 0 w ⟨{r₀}, Finset.mem_powersetCard.mpr ⟨by rw [hr₀], Finset.card_singleton r₀⟩⟩), ?_⟩
        apply (C.eSucc x 0).injective
        funext T
        rw [C.hd0 x, AddEquiv.apply_symm_apply]
        have hTp := Finset.mem_powersetCard.mp T.2
        have hT : T = ⟨{r₀}, Finset.mem_powersetCard.mpr ⟨by rw [hr₀], Finset.card_singleton r₀⟩⟩ := by
          apply Subtype.ext
          have hsub : T.1 ⊆ {r₀} := hr₀ ▸ hTp.1
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hTp.2, Finset.card_singleton])
        rw [hT]; rfl
      · refine ⟨0, ?_⟩
        apply (C.eSucc x 0).injective
        funext T
        exfalso
        have hTp := Finset.mem_powersetCard.mp T.2
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < T.1.card)
        exact hne ⟨u, hTp.1 hu⟩
    | succ m =>
      by_cases hne : (C.S x).Nonempty
      · obtain ⟨ψ, hψ⟩ := top_diff_surjective_of_card_le (C.S x) hne (j := m + 1) hcard
          (C.eSucc x (m + 1) w)
        refine ⟨(C.eSucc x m).symm ψ, ?_⟩
        apply (C.eSucc x (m + 1)).injective
        rw [C.hdSucc x m, AddEquiv.apply_symm_apply, hψ]
      · refine ⟨0, ?_⟩
        apply (C.eSucc x (m + 1)).injective
        funext T
        exfalso
        have hTp := Finset.mem_powersetCard.mp T.2
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < T.1.card)
        exact hne ⟨u, hTp.1 hu⟩
  have hzero : IsZero (cokernel (F.map (C.d K))) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨a', rfl⟩ := (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (cokernel.π (F.map (C.d K)))) a
    obtain ⟨b', rfl⟩ := (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (cokernel.π (F.map (C.d K)))) b
    obtain ⟨a0, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp hepi a'
    obtain ⟨b0, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp hepi b'
    have hcond := cokernel.condition (F.map (C.d K))
    have ha := congrArg (fun φ : F.obj (C.F K) ⟶ cokernel (F.map (C.d K)) ↦ φ a0) hcond
    have hb' := congrArg (fun φ : F.obj (C.F K) ⟶ cokernel (F.map (C.d K)) ↦ φ b0) hcond
    simpa using ha.trans hb'.symm
  exact hzero.of_iso eC
end


end AstraIncComplex
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBezSheaf
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraA2
section
section
namespace AstraGWX
open GouGWXOnePointSheafComplex
universe u
abbrev A₂ : Type (u+2) := ModuleCat.{u+1} Λ₂.{u}
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPortConsumer
section
section
open scoped ZeroObject
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open GouGWXOnePointSheafComplex GouGWXMod2TruncatedSimplexExact
namespace AstraGWX
universe u
noncomputable section


set_option maxHeartbeats 1200000 in
theorem zeroExactPort {X : Scheme.{u}} (C : Mod2SimplexSheafComplex X) :
    (ShortComplex.mk (C.d 0) (C.d 1) C.d_zero_comp_one).Exact := by
  refine shortComplex_exact_of_stalkwise_exact _ fun x ↦ ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro v hv
  by_cases hne : (C.S x).Nonempty
  · have hdiff0 : diff (C.S x) 1 (C.eSucc x 0 v) = 0 := by
      dsimp only [ShortComplex.map_g] at hv
      rw [← C.hdSucc x 0 v, hv, map_zero]
    obtain ⟨c, hc⟩ := GouGWXMod2TruncatedSimplexExact.exact_at_degree_zero (C.S x) hne (C.eSucc x 0 v) hdiff0
    refine ⟨(C.e0 x).symm c, ?_⟩
    apply (C.eSucc x 0).injective
    dsimp only [ShortComplex.map_f]
    rw [C.hd0 x, AddEquiv.apply_symm_apply, hc]
  · refine ⟨0, ?_⟩
    apply (C.eSucc x 0).injective
    funext T
    exfalso
    have hTp := Finset.mem_powersetCard.mp T.2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < T.1.card)
    exact hne ⟨w, hTp.1 hw⟩

set_option maxHeartbeats 1200000 in
theorem succExactPort {X : Scheme.{u}} (C : Mod2SimplexSheafComplex X) (j : ℕ) :
    (ShortComplex.mk (C.d (j + 1)) (C.d (j + 2)) (C.d_succ_comp_succ j)).Exact := by
  refine shortComplex_exact_of_stalkwise_exact _ fun x ↦ ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro v hv
  by_cases hne : (C.S x).Nonempty
  · have hdiff0 : diff (C.S x) (j + 2) (C.eSucc x (j + 1) v) = 0 := by
      dsimp only [ShortComplex.map_g] at hv
      rw [← C.hdSucc x (j + 1) v, hv, map_zero]
    obtain ⟨ψ, hψ⟩ := GouGWXMod2TruncatedSimplexExact.exact_at_degree_succ (C.S x) hne (j + 1)
      (C.eSucc x (j + 1) v) hdiff0
    refine ⟨(C.eSucc x j).symm ψ, ?_⟩
    apply (C.eSucc x (j + 1)).injective
    dsimp only [ShortComplex.map_f]
    rw [C.hdSucc x j, AddEquiv.apply_symm_apply, hψ]
  · refine ⟨0, ?_⟩
    apply (C.eSucc x (j + 1)).injective
    funext T
    exfalso
    have hTp := Finset.mem_powersetCard.mp T.2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < T.1.card)
    exact hne ⟨w, hTp.1 hw⟩

set_option maxHeartbeats 1200000 in
theorem ddPort {X : Scheme.{u}} (C : Mod2SimplexSheafComplex X) (j : ℕ) :
    C.d j ≫ C.d (j+1) = 0 := by
  cases j with
  | zero => exact C.d_zero_comp_one
  | succ m => exact C.d_succ_comp_succ m

set_option maxHeartbeats 1200000 in
theorem chainExactPort {X : Scheme.{u}} (C : Mod2SimplexSheafComplex X) (j : ℕ) :
    (ShortComplex.mk _ _ (ddPort C j)).Exact := by
  cases j with
  | zero => exact zeroExactPort C
  | succ m => exact succExactPort C m

set_option maxHeartbeats 1200000 in
def GoodPort {X Y : Scheme.{u}} (p : X ⟶ Y) [HasCompactification p]
    (P : Sheaf Y.smallEtaleTopology A₂.{u} → Prop)
    (t : ℤ) (M : Sheaf X.smallEtaleTopology A₂.{u}) : Prop :=
  ∀ q : ℤ, t ≤ q → P ((astraH A₂.{u} p q).obj M)

set_option maxHeartbeats 1200000 in
theorem stepPort {X Y : Scheme.{u}} (p : X ⟶ Y) [HasCompactification p]
    {P : Sheaf Y.smallEtaleTopology A₂.{u} → Prop} (cl : Closed P)
    {S : ShortComplex (Sheaf X.smallEtaleTopology A₂.{u})}
    (ex : S.ShortExact) (t : ℤ)
    (mid : ∀ q, P ((astraH A₂.{u} p q).obj S.X₂))
    (prev : GoodPort p P (t-1) S.X₃) : GoodPort p P t S.X₁ := by
  intro q hq
  exact (astraFront A₂.{u} p ex q).center cl (mid _) (prev _ (by omega))
    (mid _) (prev _ (by omega))


section AbelianSplittingPort
variable {C : Type*} [Category C] [Abelian C]

set_option maxHeartbeats 1200000 in
def shortComplex_kernel_image {X Y : C} (f : X ⟶ Y) : ShortComplex C :=
  ShortComplex.mk (kernel.ι f) (factorThruImage f) (by
    have h := kernel.condition f
    rw [← image.fac f, ← Category.assoc] at h
    exact (cancel_mono (image.ι f)).mp (by simp))

set_option maxHeartbeats 1200000 in
lemma shortExact_kernel_image {X Y : C} (f : X ⟶ Y) :
    (shortComplex_kernel_image f).ShortExact := by
  have hlim : IsLimit (KernelFork.ofι (shortComplex_kernel_image f).f
      (shortComplex_kernel_image f).zero) :=
    KernelFork.IsLimit.ofι _ _
      (fun k hk ↦ kernel.lift f k (by
        let k' : _ ⟶ X := k
        have hk' : k' ≫ factorThruImage f = 0 := hk
        calc k' ≫ f = k' ≫ (factorThruImage f ≫ image.ι f) := by rw [image.fac]
          _ = (k' ≫ factorThruImage f) ≫ image.ι f := by rw [Category.assoc]
          _ = 0 ≫ image.ι f := by rw [hk']
          _ = 0 := zero_comp))
      (fun k hk ↦ kernel.lift_ι f k _)
      (fun k hk m hm ↦ equalizer.hom_ext (hm.trans (kernel.lift_ι f k _).symm))
  refine
    { exact := ShortComplex.exact_of_f_is_kernel _ hlim
      mono_f := inferInstanceAs (Mono (kernel.ι f))
      epi_g := inferInstanceAs (Epi (factorThruImage f)) }

set_option maxHeartbeats 1200000 in
def shortComplex_image_cokernel {X Y : C} (f : X ⟶ Y) : ShortComplex C :=
  ShortComplex.mk (image.ι f) (cokernel.π f) (by
    have h := cokernel.condition f
    rw [← image.fac f, Category.assoc] at h
    exact (cancel_epi (factorThruImage f)).mp (by simp))

set_option maxHeartbeats 1200000 in
lemma shortExact_image_cokernel {X Y : C} (f : X ⟶ Y) :
    (shortComplex_image_cokernel f).ShortExact := by
  have hcolim : IsColimit (CokernelCofork.ofπ (shortComplex_image_cokernel f).g
      (shortComplex_image_cokernel f).zero) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun k hk ↦ cokernel.desc f k (by
        let k' : Y ⟶ _ := k
        have hk' : image.ι f ≫ k' = 0 := hk
        calc f ≫ k' = (factorThruImage f ≫ image.ι f) ≫ k' := by rw [image.fac]
          _ = factorThruImage f ≫ (image.ι f ≫ k') := by rw [Category.assoc]
          _ = factorThruImage f ≫ 0 := by rw [hk']
          _ = 0 := comp_zero))
      (fun k hk ↦ cokernel.π_desc f k _)
      (fun k hk m hm ↦ coequalizer.hom_ext (hm.trans (cokernel.π_desc f k _).symm))
  refine
    { exact := ShortComplex.exact_of_g_is_cokernel _ hcolim
      mono_f := inferInstanceAs (Mono (image.ι f))
      epi_g := inferInstanceAs (Epi (cokernel.π f)) }

set_option maxHeartbeats 1200000 in
def shortComplex_image_image {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0) :
    ShortComplex C :=
  ShortComplex.mk (image.ι f) (factorThruImage g) (by
    have h1 : image.ι f ≫ g = 0 := by
      rw [← cancel_epi (factorThruImage f), ← Category.assoc, image.fac f, hfg, comp_zero]
    rw [← image.fac g, ← Category.assoc] at h1
    exact (cancel_mono (image.ι g)).mp (by simp [h1]))

set_option maxHeartbeats 1200000 in
lemma shortExact_image_image {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {hfg : f ≫ g = 0}
    (hex : (ShortComplex.mk f g hfg).Exact) :
    (shortComplex_image_image f g hfg).ShortExact := by
  have him_g : image.ι f ≫ g = 0 := by
    rw [← cancel_epi (factorThruImage f), ← Category.assoc, image.fac f, hfg, comp_zero]
  let φ : image f ⟶ kernel g := kernel.lift g (image.ι f) him_g
  have hφ_mono : Mono φ := mono_of_mono_fac (kernel.lift_ι g (image.ι f) him_g)
  have hφ_epi : Epi φ := by
    have hcomp : factorThruImage f ≫ φ = kernel.lift g f hfg := by
      apply equalizer.hom_ext
      rw [Category.assoc, kernel.lift_ι, image.fac, kernel.lift_ι]
    have hepi_lift : Epi (kernel.lift g f hfg) := by
      have h_toCycles : Epi (ShortComplex.mk f g hfg).toCycles := hex.epi_toCycles
      let eK : (ShortComplex.mk f g hfg).cycles ≅ kernel g :=
        (ShortComplex.mk f g hfg).cyclesIsoKernel
      have heq : (ShortComplex.mk f g hfg).toCycles ≫ eK.hom = kernel.lift g f hfg := by
        apply equalizer.hom_ext
        simp [eK]
      rw [← heq]
      infer_instance
    exact epi_of_epi_fac hcomp
  have : IsIso φ := isIso_of_mono_of_epi φ
  let e : image f ≅ kernel g := asIso φ
  have he_inv : e.inv ≫ image.ι f = kernel.ι g := by
    rw [← cancel_epi e.hom, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact (kernel.lift_ι g (image.ι f) him_g).symm
  have hlim_g : IsLimit (KernelFork.ofι (image.ι f) him_g) := by
    refine IsLimit.ofIsoLimit (limit.isLimit (parallelPair g 0)) ?_
    exact Fork.ext e.symm he_inv
  have hlim : IsLimit (KernelFork.ofι (shortComplex_image_image f g hfg).f
      (shortComplex_image_image f g hfg).zero) :=
    KernelFork.IsLimit.ofι _ _
      (fun k hk ↦ hlim_g.lift (KernelFork.ofι (k : _ ⟶ Y) (by
        let k' : _ ⟶ Y := k
        have hk' : k' ≫ factorThruImage g = 0 := hk
        calc k' ≫ g = k' ≫ (factorThruImage g ≫ image.ι g) := by rw [image.fac]
          _ = (k' ≫ factorThruImage g) ≫ image.ι g := by rw [Category.assoc]
          _ = 0 ≫ image.ι g := by rw [hk']
          _ = 0 := zero_comp)))
      (fun k hk ↦ hlim_g.fac (KernelFork.ofι k _) WalkingParallelPair.zero)
      (fun k hk m hm ↦ hlim_g.uniq (KernelFork.ofι k _) m (by
        rintro (_ | _)
        · exact hm
        · simp [him_g]; exact comp_zero))
  refine
    { exact := ShortComplex.exact_of_f_is_kernel _ hlim
      mono_f := inferInstanceAs (Mono (image.ι f))
      epi_g := inferInstanceAs (Epi (factorThruImage g)) }

end AbelianSplittingPort

set_option maxHeartbeats 1200000 in
theorem relativeSimplexPort {X Y : Scheme.{u}} (C : Mod2SimplexSheafComplex X)
    (f : X ⟶ Y) [HasCompactification f]
    {P : Sheaf Y.smallEtaleTopology A₂.{u} → Prop}
    (cl : Closed P) (K : ℕ) (t : ℤ)
    (strata : ∀ j : ℕ, j ≤ K+1 → ∀ q : ℤ,
      P ((astraH A₂.{u} f q).obj (C.F j)))
    (top : GoodPort f P (t - (K+2 : ℕ)) (cokernel (C.d K))) :
    GoodPort f P t (kernel (C.d 0)) := by
  have down : ∀ j : ℕ, j ≤ K →
      GoodPort f P (t - (j+1 : ℕ)) (image (C.d j)) := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      apply stepPort f cl (shortExact_image_cokernel (C.d K))
      · exact strata (K+1) le_rfl
      · rw [show t - ((K+1 : ℕ) : ℤ) - 1 = t - ((K+2 : ℕ) : ℤ) by omega]
        exact top
    | of_succ j hj ih =>
      apply stepPort f cl (shortExact_image_image (chainExactPort C j))
      · exact strata (j+1) (by omega)
      · rw [show t - ((j+1 : ℕ) : ℤ) - 1 = t - ((j+1+1 : ℕ) : ℤ) by omega]
        exact ih
  apply stepPort f cl (shortExact_kernel_image (C.d 0))
  · exact strata 0 (Nat.zero_le _)
  · exact down 0 (Nat.zero_le _)

variable {X V : Scheme.{u}} [ConnectedSpace V]
  [HasExt.{u+1} (Sheaf V.smallEtaleTopology AddCommGrpCat.{u+1})]

set_option maxHeartbeats 1200000 in
theorem constantSimplex (C : Mod2SimplexSheafComplex X)
    (p : X ⟶ V) [HasCompactification p] (L K : ℕ)
    (h1 : ∀ F : Sheaf V.smallEtaleTopology A₂.{u},
      Sheaf.IsConstant V.smallEtaleTopology F →
      Subsingleton (Sheaf.H ((astraForget Λ₂.{u} V).obj F) 1))
    (strata : ∀ j : ℕ, j ≤ K+1 → ∀ q : ℤ, Sheaf.IsConstant V.smallEtaleTopology
      ((astraH A₂.{u} p q).obj (C.F j)))
    (top : ∀ q : ℤ, 2*((L:ℤ)-K-2) < q → IsZero
      ((astraH A₂.{u} p q).obj (cokernel (C.d K)))) :
    ∀ q : ℤ, 2*(L:ℤ)-(K+1:ℕ) ≤ q → Sheaf.IsConstant V.smallEtaleTopology
      ((astraH A₂.{u} p q).obj (kernel (C.d 0))) := by
  refine relativeSimplexPort C p (closedEtale V Λ₂.{u} h1) K (2*(L:ℤ)-(K+1:ℕ)) strata ?_
  intro q hq
  have z := top q (by omega)
  have z' : IsZero ((constantSheaf V.smallEtaleTopology A₂.{u}).obj 0) :=
    Functor.map_isZero _ (isZero_zero _)
  exact ⟨0, ⟨z'.iso z⟩⟩

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraStalk
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouGWXOnePointSheafComplex Polynomial AstraIncD1 AstraIncJ AstraIncComplex
open scoped Etale
namespace AstraGWX
universe u

set_option maxHeartbeats 1400000 in
lemma pullZero {X Y : Scheme.{u}} (f : X ⟶ Y) {Λ : Type (u+1)} [CommRing Λ]
    (M : Sheaf Y.smallEtaleTopology (ModuleCat.{u+1} Λ))
    (h : ∀ x : X, IsZero (((Y.uliftPointSmallEtale (f x)).sheafFiber (A := ModuleCat.{u+1} Λ)).obj M)) :
    IsZero ((f)^*[ModuleCat.{u+1} Λ].obj M) := by
  refine isZero_of_isZero_uliftSheafFiber _ fun x => ?_
  let s := X.algClosurePoint x ≫ f
  let t := Y.algClosurePoint (f x)
  let p : Spec (.of (AlgebraicClosure (X.residueField x))) := IsLocalRing.closedPoint _
  have hp : p ∈ Set.range (pullback.snd t s) := by
    rw [Scheme.Pullback.range_snd]
    refine ⟨IsLocalRing.closedPoint _, ?_⟩
    change Y.algClosurePoint (f x) _ = f (X.algClosurePoint x p)
    exact (Scheme.algClosurePoint_base Y (f x) (IsLocalRing.closedPoint _)).trans (congrArg (fun y => f y) (Scheme.algClosurePoint_base X x p)).symm
  obtain ⟨z,-⟩ := hp
  let a := (pullback t s : Scheme.{u}).algClosurePoint z
  let A := ModuleCat.{u+1} Λ
  have he : (a ≫ pullback.fst t s) ≫ t = (a ≫ pullback.snd t s) ≫ s := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  exact (h x).of_iso ((GrothendieckTopology.Point.uliftSheafFiberIso _ A).app _ ≪≫
    (Etale.upperStarCompSheafFiberIso A f (X.algClosurePoint x)).app M ≪≫
    (sheafFiberPrecompIso s (a ≫ pullback.snd t s) A).app M ≪≫
    eqToIso (congrArg (fun g => ((Scheme.pointSmallEtale g).sheafFiber (A := A)).obj M) he.symm) ≪≫
    ((sheafFiberPrecompIso t (a ≫ pullback.fst t s) A).app M).symm ≪≫
    ((GrothendieckTopology.Point.uliftSheafFiberIso _ A).app M).symm)

variable {k : Type u} [Field k] (L : ℕ × ℕ) {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
set_option maxHeartbeats 1400000 in
theorem cokerOff
    (hb : ∀ t : Fin s, b t ≠ 0)
    (hdeg : ∀ t : Fin s, a t = 0 ∨ (a t).natDegree + L.1 ≤ (b t).natDegree)
    (hD : D ≠ 0) (K : ℕ) {X : Scheme.{u}} (f : X ⟶ Y_gwx (k := k) L)
    (hoff : ∀ x : X, f x ∉ Set.range (jI_gwx_j L a b D hs (K+2) ≫ qbar_gwx_j L a b D hs (K+2))) :
    IsZero ((f)^*[ModuleCat.{u+1} Λ₂.{u}].obj
      (cokernel ((realGWXMod2SimplexSheafComplex L a b D hs hb hdeg hD).d K))) := by
  refine pullZero f _ fun x => realGWX_coker_d_stalk_isZero_of_card_le L a b D hs hb hdeg hD K (f x) ?_
  by_contra hlt
  have hge : K + 2 ≤ (realGWXBadRoots L a b D hs (f x)).card := by omega
  let _ := Classical.decEq (AlgebraicClosure ((@Y_gwx k _ L).residueField (f x)))
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
  let y := (@Y_gwx k _ L).algClosurePoint (f x)
  let zI := (realGWX_I_geometricFiber_equiv_subsets L a b D hs (K + 2) hb hdeg hD y).symm
    ⟨T, hTsub, hTcard⟩
  have hz_comp : zI.1 ≫ (jI_gwx_j L a b D hs (K+2) ≫ qbar_gwx_j L a b D hs (K+2)) = y := by
    simpa [Category.assoc] using zI.2
  let pt : Spec (.of (AlgebraicClosure ((@Y_gwx k _ L).residueField (f x)))) :=
    IsLocalRing.closedPoint _
  apply hoff x
  refine ⟨zI.1.base pt, ?_⟩
  have h1 := congrArg (fun g : _ ⟶ @Y_gwx k _ L ↦ g.base pt) hz_comp
  exact h1.trans (Scheme.algClosurePoint_base (@Y_gwx k _ L) (f x) pt)

end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOpen
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouGWXOnePointSheafComplex Polynomial AstraIncD1 AstraIncJ AstraIncComplex
open scoped Etale MonoidalCategory
namespace AstraGWX
noncomputable section
universe u

variable {P X : Scheme.{u}} (b : P ⟶ X) [IsFinite b]
set_option maxHeartbeats 1500000 in
def complement : X.Opens := ⟨(Set.range b)ᶜ, b.isClosedMap.isClosed_range.isOpen_compl⟩
set_option maxHeartbeats 1500000 in
lemma liftBad (x : X) (hx : (X.algClosurePoint x).base (IsLocalRing.closedPoint _) ∉
    Set.range (complement b).ι.base) :
    ∃ t : Spec (.of (AlgebraicClosure (X.residueField x))) ⟶ P, t ≫ b = X.algClosurePoint x := by
  rw [Scheme.Opens.range_ι] at hx
  let y := X.algClosurePoint x
  have h : (IsLocalRing.closedPoint _ : Spec (.of (AlgebraicClosure (X.residueField x)))) ∈
      Set.range (pullback.snd b y) := by
    rw [Scheme.Pullback.range_snd]
    exact not_not.mp hx
  obtain ⟨w, -⟩ := h
  have : Nonempty (pullback b y : Scheme.{u}) := ⟨w⟩
  obtain ⟨s,hs⟩ := (pullback.snd b y).exists_comp_eq_id_of_isAlgClosed
  exact ⟨s ≫ pullback.fst b y, by rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]⟩
set_option maxHeartbeats 1500000 in
def kernelOpen :
    kernel (Functor.LaxMonoidal.ε (b)_*[ModuleCat.{u+1} Λ₂.{u}]) ≅
      ((complement b).ι)_!open[ModuleCat.{u+1} Λ₂.{u}].obj (𝟙_ _) := by
  let A := ModuleCat.{u+1} Λ₂.{u}
  let B : Unit → Sheaf X.smallEtaleTopology A := fun _ => (b)_*[A].obj (𝟙_ _)
  let j := (complement b).ι
  let e : (∏ᶜ B) ≅ B () := {
    hom := Pi.π B ()
    inv := Pi.lift (fun _ => 𝟙 _)
    hom_inv_id := by apply Pi.hom_ext; intro u; cases u; simp
    inv_hom_id := by simp }
  let Δ : ∀ _ : Unit, P ⟶ X := fun _ => b
  have hd : ∀ i : Unit, Disjoint (Set.range j.base) (Set.range (Δ i).base) := by
    intro i
    rw [show j = (complement b).ι from rfl, Scheme.Opens.range_ι]
    exact disjoint_compl_left
  let h := isLimit_kernelFork_openImmersionCounit_multi (Λ := Λ₂.{u}) j (Z := fun _ => P) Δ hd
    (fun x hx => ⟨(), liftBad b x hx⟩)
  let d := multiDiagMap (Λ := Λ₂.{u}) (Z := fun _ => P) Δ
  let a := Functor.LaxMonoidal.ε (b)_*[A]
  have he : d ≫ e.hom = (Iso.refl _).hom ≫ a := by
    simp [d,e,multiDiagMap,a,Δ,B,A]
  exact (kernel.mapIso d a (Iso.refl _) e he).symm ≪≫
    (limit.isLimit _).conePointUniqueUpToIso h ≪≫
    ((j)_!open[A]).mapIso (Functor.Monoidal.εIso (j)^*[A]).symm

variable {k : Type u} [Field k] (L : ℕ × ℕ) {s : ℕ} (a c : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, c i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L.1 ≤ (c i).natDegree)
    (hD : D ≠ 0)
set_option maxHeartbeats 1500000 in
def W : (Y_gwx (k:=k) L).Opens :=
  @complement _ _ (qbar_gwx_j L a c D hs 1) (isFinite_qbar_gwx_j L a c D hs 1 hb hdeg hD)
set_option maxHeartbeats 1500000 in
def kernelW :
    kernel ((realGWXMod2SimplexSheafComplex L a c D hs hb hdeg hD).d 0) ≅
      ((W L a c D hs hb hdeg hD).ι)_!open[ModuleCat.{u+1} Λ₂.{u}].obj (𝟙_ _) := by
  let q := qbar_gwx_j L a c D hs 1
  have : IsFinite q := isFinite_qbar_gwx_j L a c D hs 1 hb hdeg hD
  exact kernelCompMono (Functor.LaxMonoidal.ε (q)_*[ModuleCat.{u+1} Λ₂.{u}])
    ((q)_*[ModuleCat.{u+1} Λ₂.{u}].map (inv (openImmersionConstCounit (jI_gwx_j L a c D hs 1)))) ≪≫
    kernelOpen q

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClosedSES
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouGWXOnePointD1FactorAndDescent GouGWXOnePointSheafComplex Polynomial AstraIncD1 AstraIncJ AstraIncComplex
open scoped Etale MonoidalCategory
namespace AstraGWX
noncomputable section


variable {P X : Scheme} (b : P ⟶ X) [IsFinite b]
variable (Λ : Type 1) [CommRing Λ]
set_option maxHeartbeats 1500000 in
def kernelOpenAny :
    kernel (Functor.LaxMonoidal.ε (b)_*[ModuleCat.{1} Λ]) ≅
      ((complement b).ι)_!open[ModuleCat.{1} Λ].obj (𝟙_ _) := by
  let A := ModuleCat.{1} Λ
  let B : Unit → Sheaf X.smallEtaleTopology A := fun _ => (b)_*[A].obj (𝟙_ _)
  let j := (complement b).ι
  let e : (∏ᶜ B) ≅ B () := {
    hom := Pi.π B ()
    inv := Pi.lift (fun _ => 𝟙 _)
    hom_inv_id := by apply Pi.hom_ext; intro u; cases u; simp
    inv_hom_id := by simp }
  let Δ : ∀ _ : Unit, P ⟶ X := fun _ => b
  have hd : ∀ i : Unit, Disjoint (Set.range j.base) (Set.range (Δ i).base) := by
    intro i
    rw [show j = (complement b).ι from rfl, Scheme.Opens.range_ι]
    exact disjoint_compl_left
  let h := isLimit_kernelFork_openImmersionCounit_multi (Λ := Λ) j (Z := fun _ => P) Δ hd
    (fun x hx => ⟨(), liftBad b x hx⟩)
  let d := multiDiagMap (Λ := Λ) (Z := fun _ => P) Δ
  let a := Functor.LaxMonoidal.ε (b)_*[A]
  have he : d ≫ e.hom = (Iso.refl _).hom ≫ a := by
    simp [d,e,multiDiagMap,a,Δ,B,A]
  exact (kernel.mapIso d a (Iso.refl _) e he).symm ≪≫
    (limit.isLimit _).conePointUniqueUpToIso h ≪≫
    ((j)_!open[A]).mapIso (Functor.Monoidal.εIso (j)^*[A]).symm
set_option maxHeartbeats 1500000 in
theorem closedEpi [Mono b] : Epi (Functor.LaxMonoidal.ε (b)_*[ModuleCat.{1} Λ]) := by
  let A := ModuleCat.{1} Λ
  classical
  apply epi_of_epi_uliftSheafFiber
  intro x
  let y := X.algClosurePoint x
  let F := (pointSmallEtale y).sheafFiber (A := A)
  let P' := fun z : Scheme.Hom.GeometricFiber b y =>
    (pointSmallEtale z.1).sheafFiber.obj (𝟙_ _ : Sheaf P.smallEtaleTopology A)
  let e := Etale.stalkIsoPi A b y (𝟙_ _)
  let d := F.map (Functor.LaxMonoidal.ε (b)_*[A])
  let : Subsingleton (Scheme.Hom.GeometricFiber b y) :=
    ⟨fun v w => Subtype.ext ((cancel_mono b).mp (v.2.trans w.2.symm))⟩
  have h : Epi (d ≫ e.hom) := by
    by_cases u : Nonempty (Scheme.Hom.GeometricFiber b y)
    · let t := u.some
      let a := Etale.stalkRestrict A b y t (𝟙_ _)
      have : IsIso (d ≫ a) := GouGWXOnePointD1FactorAndDescent.isIso_stalk_ε_comp_stalkRestrict b y t
      have hsplit : (Pi.π P' t ≫ inv (d ≫ a)) ≫ d ≫ e.hom = 𝟙 _ := by
        apply Pi.hom_ext
        intro v
        rw [Subsingleton.elim v t]
        have he : e.hom ≫ Pi.π P' t = a := by simp [e,P',a]
        change (_ ≫ d ≫ e.hom) ≫ Pi.π P' t = 𝟙 _ ≫ Pi.π P' t
        rw [Category.assoc,Category.assoc,Category.assoc d,he,IsIso.inv_hom_id,Category.comp_id,Category.id_comp]
      exact epi_of_epi_fac hsplit
    · have hz : IsZero (∏ᶜ P') := by
        rw [IsZero.iff_id_eq_zero]
        apply Pi.hom_ext
        intro v
        exact (u ⟨v⟩).elim
      exact ⟨fun g g' _ => hz.eq_of_src _ _⟩
  have hd : Epi d := (epi_comp_iff_of_isIso d e.hom).mp h
  let z := (pointSmallEtale y).uliftSheafFiberIso.{1} A
  let m := Functor.LaxMonoidal.ε (b)_*[A]
  have hc : Epi (F.map m ≫ z.inv.app ((b)_*[A].obj (𝟙_ _))) := by
    change Epi (d ≫ _)
    infer_instance
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ hc (z.inv.naturality m).symm


end
end AstraGWX

end
end

import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPureDelta
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Curve.CohomologicalDimension
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.Proper
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.SmoothBaseChange.Derived
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.SmoothBaseChange.Locality
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientVanishing
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAmplitude

private noncomputable abbrev gouGuard_AstraSlicePurity_wave3ConstantSingle := @wave3ConstantSingle
private noncomputable abbrev gouGuard_AstraSlicePurity_wave3_card_cohomology_constantZMod := @wave3_card_cohomology_constantZMod
private noncomputable abbrev gouGuard_AstraSlicePurity_wave3_pullConstantSingle := @wave3_pullConstantSingle
private noncomputable abbrev gouGuard_AstraSlicePurity_wave3_restriction_has_section := @wave3_restriction_has_section

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPureSlide
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace AstraOrient
noncomputable section
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
theorem slide {P P' X X' : C} {F : C ⥤ C} (u : 𝟭 C ⟶ F)
    {f : P ⟶ X} {w : F.obj X ⟶ P⟦(1:ℤ)⟧}
    (ht : Triangle.mk f (u.app X) w ∈ distTriang _)
    (i : P ≅ P') (e : X ≅ X') :
    ∃ (f' : P' ⟶ X') (w' : F.obj X' ⟶ P'⟦(1:ℤ)⟧), Triangle.mk f' (u.app X') w' ∈ distTriang _ := by
  refine ⟨i.inv ≫ f ≫ e.hom, F.map e.inv ≫ w ≫ i.hom⟦(1:ℤ)⟧', isomorphic_distinguished _ ht _ ?_⟩
  refine Triangle.isoMk _ _ i.symm e.symm (F.mapIso e.symm) ?_ ?_ ?_
  · change (i.inv ≫ f ≫ e.hom) ≫ e.inv = i.inv ≫ f
    simp
  · exact (u.naturality e.inv).symm
  · change (F.map e.inv ≫ w ≫ i.hom⟦(1:ℤ)⟧') ≫ i.inv⟦(1:ℤ)⟧' = F.map e.inv ≫ w
    simp [← Functor.map_comp]

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPureCurve
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section





variable {X Y Z : Scheme.{0}}
set_option maxHeartbeats 1600000 in
theorem cardZero (X : Scheme.{0}) [ConnectedSpace X] : Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) 0).obj
    ((rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) X).obj (gouGuard_AstraSlicePurity_wave3ConstantSingle X))) = 2 := by
  obtain ⟨e⟩ := X.nonempty_addEquiv_sheafH_zero_constantZMod 2
  exact (gouGuard_AstraSlicePurity_wave3_card_cohomology_constantZMod X 2 0).trans ((Nat.card_congr e.toEquiv).trans (by simp))
set_option maxHeartbeats 1600000 in
theorem pullCard (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))
    (e : K ≅ gouGuard_AstraSlicePurity_wave3ConstantSingle X)
    (j : Y ⟶ X) [ConnectedSpace Y] :
    Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) 0).obj ((rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) X).obj
      (R((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj K)))) = 2 := by
  let u := (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso (ModuleCat.{1} (AstraPower.R 0)) j).app (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj K) ≪≫
    (rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) Y).mapIso (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso e ≪≫ gouGuard_AstraSlicePurity_wave3_pullConstantSingle j)
  exact (Nat.card_congr ((forget (ModuleCat.{1} (AstraPower.R 0))).mapIso (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) 0).mapIso u)).toEquiv).trans (cardZero Y)
set_option maxHeartbeats 1600000 in
theorem gammaUnit [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z]
    (j : Y ⟶ X) (g : Z ⟶ Y) {S : Scheme.{0}} (p : X ⟶ S) [IsIso ((g ≫ j) ≫ p)] :
    let K := D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj (gouGuard_AstraSlicePurity_wave3ConstantSingle S)
    IsIso (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) 0).map ((rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) X).map
      ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j).unit.app K))) := by
  let K := D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj (gouGuard_AstraSlicePurity_wave3ConstantSingle S)
  let G := rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) X ⋙ (DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) 0
  have hc : Nat.card (G.obj K) = 2 :=
    (Nat.card_congr ((forget (ModuleCat.{1} (AstraPower.R 0))).mapIso (G.mapIso (gouGuard_AstraSlicePurity_wave3_pullConstantSingle p))).toEquiv).trans (cardZero X)
  refine isoTwo _ hc (pullCard K (gouGuard_AstraSlicePurity_wave3_pullConstantSingle p) j) ?_
  intro hz
  change G.map ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j).unit.app K) = 0 at hz
  have hz' : G.map ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) (g ≫ j)).unit.app K) = 0 := by
    have h := congrArg G.map (mapDerivedUpperStarLowerStarAdjunction_unit_comp (ModuleCat.{1} (AstraPower.R 0)) j g K)
    rw [Functor.map_comp, Functor.map_comp, hz, zero_comp] at h
    rw [← cancel_mono (G.map (R((g ≫ j)_*[(ModuleCat.{1} (AstraPower.R 0))]).map
      ((Functor.mapDerivedCategoryNatIso (Etale.upperStarComp (ModuleCat.{1} (AstraPower.R 0)) g j) ≪≫
        (Functor.mapDerivedCategoryCompIso ((j)^*[(ModuleCat.{1} (AstraPower.R 0))]) ((g)^*[(ModuleCat.{1} (AstraPower.R 0))])).symm).hom.app K))), h, zero_comp]
  obtain ⟨s,hs⟩ := gouGuard_AstraSlicePurity_wave3_restriction_has_section (ModuleCat.{1} (AstraPower.R 0)) p (g ≫ j) (gouGuard_AstraSlicePurity_wave3ConstantSingle S)
  have h := congrArg ((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) 0).map hs
  change ((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) 0).map (s ≫ _) = _ at h
  rw [Functor.map_comp,((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) 0).map_id] at h
  apply two_nonzero (pullCard K (gouGuard_AstraSlicePurity_wave3_pullConstantSingle p) (g ≫ j))
  exact h.symm.trans ((congrArg (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) 0).map s ≫ ·) hz').trans comp_zero)
variable {k : Type} [Field k] [IsAlgClosed k]
set_option maxHeartbeats 1600000 in
theorem vanishOne [IsAffine X] (p : X ⟶ Spec (.of k)) [IsCurve p] (i : ℤ)
    (hi : i ≠ 0) (h1 : i = 1 → Subsingleton (Sheaf.H (X.constantZMod 2) 1)) :
    IsZero (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) i).obj ((rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) X).obj (gouGuard_AstraSlicePurity_wave3ConstantSingle X))) := by
  by_cases h : i < 0
  · have hg : ((rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) X).obj (gouGuard_AstraSlicePurity_wave3ConstantSingle X)).IsGE 0 :=
      (Sheaf.Γ _ _).isGE_rightDerivedFunctor_obj_singleFunctor _
    exact (DerivedCategory.isGE_iff _ 0).mp hg i h
  · have hi' : ↑i.toNat = i := Int.toNat_of_nonneg (by omega)
    have hc := gouGuard_AstraSlicePurity_wave3_card_cohomology_constantZMod X 2 i.toNat
    rw [hi'] at hc
    apply ModuleCat.isZero_iff_subsingleton.mpr
    apply (Nat.card_eq_one_iff_unique.mp _).1
    refine hc.trans (Nat.card_eq_one_iff_unique.mpr ⟨?_,inferInstance⟩)
    by_cases z : i.toNat = 1
    · rw [z]; exact h1 (by omega)
    · exact IsCurve.subsingleton_sheafH_of_two_le_of_isAffine p _ (X.isTorsion_constantZMod (by decide)) _
        (by omega)


end
end AstraOrient
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section





variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
  [ConnectedSpace X] [ConnectedSpace Y]
  (p : X ⟶ Spec (.of k)) [IsCurve p]
  (j : Y ⟶ X) [IsOpenImmersion j] [IsCurve (j ≫ p)]
  (b : Spec (.of k) ⟶ X) [IsClosedImmersion b]
  (s : Spec (.of k) ⟶ Y) [IsIso ((s ≫ j) ≫ p)]
include s p in
set_option maxHeartbeats 1600000 in
theorem pureCurve (hr : Set.range b.base = (Set.range j.base)ᶜ)
    (h1 : Subsingleton (Sheaf.H (X.constantZMod 2) 1))
    (hy : Nat.card (Sheaf.H (Y.constantZMod 2) 1) = 2) :
    ∃ (f : R((b)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (((sing (AstraPower.R 0) _).obj (𝟙_ _))⟦(-2:ℤ)⟧) ⟶ (sing (AstraPower.R 0) X).obj (𝟙_ _))
      (g : R((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) X).obj (𝟙_ _))) ⟶
        (R((b)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (((sing (AstraPower.R 0) _).obj (𝟙_ _))⟦(-2:ℤ)⟧))⟦(1:ℤ)⟧),
      Triangle.mk f ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j).unit.app ((sing (AstraPower.R 0) X).obj (𝟙_ _))) g ∈
        distTriang _ := by
  let S := Spec (.of k)
  let K := D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj (gouGuard_AstraSlicePurity_wave3ConstantSingle S)
  let Γx := rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) X
  let Γy := rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) Y
  let u := (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j).unit
  have : Γx.IsTriangulated := inferInstanceAs ((Sheaf.Γ X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))).rightDerivedFunctor.IsTriangulated)
  obtain ⟨C,d,w,ht,hi⟩ := starFiber j b hr K
  let T := Γx.mapTriangle.obj (Triangle.mk d (u.app K) w)
  have ht' : T ∈ distTriang _ := Γx.map_distinguished _ ht
  let e : K ≅ gouGuard_AstraSlicePurity_wave3ConstantSingle X := gouGuard_AstraSlicePurity_wave3_pullConstantSingle p
  let ey : T.obj₃ ≅ Γy.obj (gouGuard_AstraSlicePurity_wave3ConstantSingle Y) :=
    (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso (ModuleCat.{1} (AstraPower.R 0)) j).app (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj K) ≪≫
    Γy.mapIso (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso e ≪≫ gouGuard_AstraSlicePurity_wave3_pullConstantSingle j)
  have hY : Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) 1).obj T.obj₃) = 2 :=
    (Nat.card_congr ((forget (ModuleCat.{1} (AstraPower.R 0))).mapIso (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) 1).mapIso ey)).toEquiv).trans
      ((gouGuard_AstraSlicePurity_wave3_card_cohomology_constantZMod Y 2 1).trans hy)
  have hx (n : ℤ) (hn : n ≠ 0) : IsZero (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) n).obj T.obj₂) :=
    IsZero.of_iso (vanishOne p n hn fun _ => h1) (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) n).mapIso (Γx.mapIso e))
  have hz (n : ℤ) (hn : n ≠ 0) (hm : n ≠ 1) : IsZero (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) n).obj T.obj₃) :=
    IsZero.of_iso (vanishOne (j ≫ p) n hn fun h => (hm h).elim) (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) n).mapIso ey)
  have : ConnectedSpace S := inferInstanceAs (ConnectedSpace (PrimeSpectrum k))
  have h0 : IsIso (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.R 0))) 0).map T.mor₂) := gammaUnit j s p
  obtain ⟨i⟩ := purityViaSupport b C hi (pureDelta T ht' h0 hY hx hz)
  exact slide u ht i (e ≪≫ (sing (AstraPower.R 0) X).mapIso (unitConst (AstraPower.R 0) X).symm)

end
end AstraOrient

end
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPureTransport
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section





variable {S T X Y : Scheme.{0}} {g : T ⟶ S} {p : X ⟶ S} {e : Y ⟶ T} {j : Y ⟶ X}
set_option maxHeartbeats 1600000 in
def invUnit (p : X ⟶ S) : D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) S).obj (𝟙_ _)) ≅ (sing (AstraPower.R 0) X).obj (𝟙_ _) :=
  (((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategorySingleFunctor 0).app _ ≪≫
   (sing (AstraPower.R 0) X).mapIso (Functor.Monoidal.εIso (p)^*[(ModuleCat.{1} (AstraPower.R 0))]).symm
set_option maxHeartbeats 1600000 in
theorem ordinaryBC (sq : IsPullback e j g p) (F : Sheaf T.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))
    (h : IsIso ((Etale.baseChange (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    Nonempty (D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj (R((g)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) T).obj F)) ≅
      R((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (D((e)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) T).obj F))) := by
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj F
  let i := asIso ((Etale.baseChange (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).app K)
  exact ⟨D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso (((g)_*[(ModuleCat.{1} (AstraPower.R 0))]).rightDerivedFunctorPlusCompatibility.app K).symm ≪≫
    DerivedCategory.Plus.ι.mapIso i ≪≫
    ((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).rightDerivedFunctorPlusCompatibility.app (((e)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategoryPlus.obj K)⟩
set_option maxHeartbeats 1600000 in
theorem ordinaryOne (sq : IsPullback e j g p)
    (h : IsIso ((Etale.baseChange (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).app
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (𝟙_ _)))) :
    Nonempty (D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj (R((g)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (D((g)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) S).obj (𝟙_ _)))) ≅
      R((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) Y).obj (𝟙_ _))) := by
  obtain ⟨i⟩ := ordinaryBC sq (𝟙_ _) h
  exact ⟨D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso (R((g)_*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso (invUnit g)) ≪≫
    i ≪≫ R((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso (invUnit e)⟩
universe gouIAstraPureTransport0u gouIAstraPureTransport0v
noncomputable local instance gouUniqueAstraPureTransportAlias1 (coeff : Type gouIAstraPureTransport0v) [Category.{gouIAstraPureTransport0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraPureTransport0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraPureTransport0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg
set_option maxHeartbeats 1600000 in
theorem closedOne [IsClosedImmersion g] [IsClosedImmersion j] (sq : IsPullback e j g p) :
    Nonempty (D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj (R((g)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (((sing (AstraPower.R 0) T).obj (𝟙_ _))⟦(-2:ℤ)⟧)) ≅
      ((sing (AstraPower.R 0) X).obj ((j)_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)))⟦(-2:ℤ)⟧) := by
  obtain ⟨i⟩ := AstraK2.finiteBC (AstraPower.R 0) sq
  let r := (rightDerivedFunctorLowerStarIsoMapDerivedCategory (ModuleCat.{1} (AstraPower.R 0)) g).app ((sing (AstraPower.R 0) T).obj (𝟙_ _)) ≪≫
    (((g)_*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategorySingleFunctor 0).app _
  exact ⟨D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso ((R((g)_*[(ModuleCat.{1} (AstraPower.R 0))]).commShiftIso (-2)).app _) ≪≫
    (D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).commShiftIso (-2)).app _ ≪≫
    (shiftFunctor _ (-2:ℤ)).mapIso (D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso r ≪≫
      (((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategorySingleFunctor 0).app _ ≪≫ (sing (AstraPower.R 0) X).mapIso i)⟩


end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPureLocal
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section





open AlgebraicGeometry.Scheme
variable {S T X Y : Scheme.{0}} {g : T ⟶ S} {p : X ⟶ S} {e : Y ⟶ T} {j : Y ⟶ X}
set_option maxHeartbeats 1600000 in
theorem bcNear [IsOpenImmersion g] [QuasiCompact g] [IsOpenImmersion j]
    (sq : IsPullback e j g p) (U : X.Opens) [Smooth (U.ι ≫ p)]
    (h : (Set.range j.base)ᶜ ⊆ (U : Set X)) (hn : IsUnit ((2:ℕ) : Γ(S, ⊤)))
    (F : Sheaf T.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))) :
    IsIso ((Etale.baseChange (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) := by
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj F
  let L := ((𝟙 T)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategoryPlus.obj K
  have key : ∀ x : X, ∃ (B V W : Scheme.{0}) (a : B ⟶ X) (f : B ⟶ V) (b : V ⟶ S)
      (g' : T ⟶ V) (e' : W ⟶ T) (j' : W ⟶ B) (s : IsPullback e' j' g' f),
      Etale a ∧ Etale b ∧ x ∈ Set.range a.base ∧ f ≫ b = a ≫ p ∧
      IsPullback (𝟙 T) g' g b ∧ IsIso ((Etale.baseChange (ModuleCat.{1} (AstraPower.R 0)) s.toCommSq).app L) := by
    intro x
    by_cases hx : x ∈ Set.range j.base
    · refine ⟨Y,T,Y,j,e,g,𝟙 T,e,𝟙 Y,IsPullback.id_vert e,inferInstance,inferInstance,hx,
        sq.w, IsPullback.of_vert_isIso_mono ⟨rfl⟩,?_⟩
      have := Etale.isIso_baseChange_of_isProper_of_isAddTorsion_ring (AstraPower.R 0) isAddTorsion_of_finite
        (IsPullback.id_vert e)
      infer_instance
    · let s := IsPullback.of_hasPullback g (U.ι ≫ p)
      refine ⟨U,S,_,U.ι,U.ι ≫ p,𝟙 S,g,_,_,s,inferInstance,inferInstance,
        by rw [Opens.range_ι]; exact h hx,Category.comp_id _,IsPullback.id_horiz g,?_⟩
      let F' := (𝟙 T)^*[(ModuleCat.{1} (AstraPower.R 0))].obj F
      have : IsTorsionSheafOfInvertibleOrder S F' :=
        .of_natCast_eq_zero (AstraPower.R 0) 2 (by decide) (CharP.cast_eq_zero (AstraPower.R 0) (2^(0+1))) hn _
      exact (NatTrans.isIso_app_iff_of_iso _ ((((𝟙 T)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategoryPlusSingleFunctor 0).app F)).2
        (Etale.isIso_baseChange_app_singleFunctor_obj_of_smooth (AstraPower.R 0) _ s F')
  choose B V W a f b g' e' j' s ha hb hx hw hc hd using key
  exact Etale.isIso_baseChange_app_of_etale_cover (AstraPower.R 0) a (fun x => ⟨x,hx x⟩) f b hw
    (fun _ => 𝟙 T) g' hc e' j' s sq K hd

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSlicePurity
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section





open AstraK2 AstraOdd AstraHermite
variable (k : Type) [Field k] [IsAlgClosed k]
set_option maxHeartbeats 1600000 in
theorem linePurity (hn : (2:k) ≠ 0) :
    ∃ (f : R((b0 k)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (((sing (AstraPower.R 0) _).obj (𝟙_ _))⟦(-2:ℤ)⟧) ⟶
        (sing (AstraPower.R 0) (aff k (Fin 1))).obj (𝟙_ _))
      (g : R((jA k)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (D((jA k)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) _).obj (𝟙_ _))) ⟶
        (R((b0 k)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (((sing (AstraPower.R 0) _).obj (𝟙_ _))⟦(-2:ℤ)⟧))⟦(1:ℤ)⟧),
      Triangle.mk f ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) (jA k)).unit.app
        ((sing (AstraPower.R 0) _).obj (𝟙_ _))) g ∈ distTriang _ := by
  let p := aC k (Fin 1)
  let g := sm (AstraOdd.sec (1:kˣ))
  have hh : (g ≫ jA k) ≫ p = 𝟙 _ := by
    rw [Category.assoc,jA,Category.assoc,show p = aC k (Fin 1) from rfl,base1_over,jG,← sm_comp]
    change sm (AstraOdd.sec (1:kˣ)) ≫ sm (incl k) = 𝟙 _
    rw [← sm_comp,sec_incl]
    exact Spec.map_id _
  have : IsIso ((g ≫ jA k) ≫ p) := by rw [hh]; infer_instance
  have : IsDomain (Gm k) := Localization.Away.isDomain Polynomial.X_ne_zero
  have : ConnectedSpace (sp (Gm k)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum (Gm k)))
  have : ConnectedSpace (aff k (Fin 1)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum (MvPolynomial (Fin 1) k)))
  have := ftC k (Fin 1)
  have hd : topologicalKrullDim (aff k (Fin 1)) ≤ 1 := by rw [dimV];simp
  have : IsCurve p := { krullDim_le_one := hd }
  have : IsCurve (jA k ≫ p) := { krullDim_le_one := (jA k).topologicalKrullDim_le_of_etale.trans hd }
  exact pureCurve p (jA k) (b0 k) g (by rw [punctBase,compl_compl])
    (AstraKummer.cyclic k 1 2 (by simpa using hn)) (gmCard k hn)

end
end AstraOrient
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section





open AstraK2 AstraOdd AstraHermite AlgebraicGeometry.Scheme
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y Z : Scheme.{0}} {p : X ⟶ aff k (Fin 1)} {j : Y ⟶ X} {b : Z ⟶ X}
    {e : Y ⟶ sp (Gm k)} {c : Z ⟶ Spec (.of k)}
    [IsOpenImmersion j] [IsClosedImmersion b]
set_option maxHeartbeats 1600000 in
theorem slicePurity (hn : (2:k) ≠ 0)
    (sj : IsPullback e j (jA k) p) (sb : IsPullback c b (b0 k) p)
    (hr : Set.range b.base = (Set.range j.base)ᶜ)
    (hs : ∃ U : X.Opens, Set.range b.base ⊆ U ∧ Smooth (U.ι ≫ p)) :
    ∃ T : Triangle (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))), T ∈ distTriang _ ∧
      Nonempty (T.obj₁ ≅ ((sing (AstraPower.R 0) X).obj ((b)_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)))⟦(-2:ℤ)⟧) ∧
      Nonempty (T.obj₂ ≅ (sing (AstraPower.R 0) X).obj (𝟙_ _)) ∧
      Nonempty (T.obj₃ ≅ R((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) Y).obj (𝟙_ _))) := by
  obtain ⟨U,hu,hs⟩ := hs
  have hu' : IsUnit ((2:ℕ) : Γ(aff k (Fin 1), ⊤)) := by
    have hn' : ((2:ℕ) : k) ≠ 0 := by simpa using hn
    simpa only [map_natCast] using hn'.isUnit.map ((aC k (Fin 1)).structureRingHom k)
  rw [hr] at hu
  have hbc := bcNear sj U hu hu' (𝟙_ _)
  obtain ⟨u,w,ht⟩ := linePurity k hn
  exact ⟨_, D((p)^*[(ModuleCat.{1} (AstraPower.R 0))]).map_distinguished _ ht, closedOne sb, ⟨invUnit p⟩, ordinaryOne sj hbc⟩

end
end AstraOrient

end
end
end

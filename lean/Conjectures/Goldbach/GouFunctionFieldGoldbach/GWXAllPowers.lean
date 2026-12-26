import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPureDelta
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Curve.Estimate
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Cohomology.ProjectiveLine
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSmooth
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.Defs
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLinePt
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.OpenClosed.Derived
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.TensorStructure
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Invertible
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Line
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekIndependenceUnbounded
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientVanishing
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDiag
import Mathlib.CategoryTheory.Adjunction.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.UpperShriek
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientHom
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisSquare
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.FiniteEtale

private noncomputable abbrev gouGuard_GWXAllPowers_wave3ConstantSingle := @wave3ConstantSingle
private noncomputable abbrev gouGuard_GWXAllPowers_wave3_card_cohomology_constantZMod := @wave3_card_cohomology_constantZMod
private noncomputable abbrev gouGuard_GWXAllPowers_wave3_pullConstantSingle := @wave3_pullConstantSingle
private noncomputable abbrev gouGuard_GWXAllPowers_wave3_restriction_has_section := @wave3_restriction_has_section

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLineRestriction
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
noncomputable section

set_option maxHeartbeats 1350000 in
abbrev wave3Underlying (X : Scheme.{0}) (n : ℕ) :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj (AddCommGrpCat.of (AstraPower.Z n))

end
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLineP1
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Etale GouWave3 DerivedCategory.HomologySequence
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraLine
noncomputable section




open ProjectiveSpace in
set_option maxHeartbeats 1600000 in
theorem lineCards (k : Type) [Field k] [IsAlgClosed k] (hn : (2:k) ≠ 0) :
    let X := ProjectiveLine (Spec (.of k))
    Nat.card (Sheaf.H (X.constantZMod 2) 0) = 2 ∧ Nat.card (Sheaf.H (X.constantZMod 2) 2) = 2 ∧
      ∀ q : ℕ, q ≠ 0 → q ≠ 2 → Subsingleton (Sheaf.H (X.constantZMod 2) q) := by
  let X := ProjectiveLine (Spec (.of k))
  let p := X ↘ Spec (.of k)
  have hs : SmoothOfRelativeDimension 1 p := inferInstance
  have hdim : topologicalKrullDim X = 1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension p 1
  have hc : IsConnectedCurve p :=
    { krullDim_le_one := hdim.le
      connectedSpace := inferInstance
      krullDim_eq_one := hdim }
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 _
  have hg : p.genus = 0 := by
    obtain ⟨e⟩ := ProjectiveLine.nonempty_relativeDifferentials_iso_twist k
    have : Subsingleton ((twist (ULift.{0} (Fin 2)) (Spec (.of k)) (-2)).H 0) :=
      ProjectiveLine.subsingleton_H_zero_twist_of_neg k (-2) (by decide)
    have : Subsingleton (p.relativeDifferentials.H 0) := Scheme.Modules.subsingleton_H_of_iso e.symm 0
    rw [Scheme.Hom.genus_eq_finrankH_zero, Scheme.Modules.finrankH]
    exact Module.finrank_zero_of_subsingleton
  obtain ⟨⟨e₀⟩, ⟨e₁⟩, ⟨e₂⟩, h₃⟩ := IsConnectedCurve.sheafH_constantZMod_of_isProper p 2 (by simpa using hn)
  refine ⟨(Nat.card_congr e₀.toEquiv).trans (Nat.card_zmod _),
    (Nat.card_congr e₂.toEquiv).trans (Nat.card_zmod _),fun q hq hq' => ?_⟩
  by_cases h : q = 1
  · subst q
    rw [hg, mul_zero] at e₁
    exact e₁.toEquiv.subsingleton
  exact h₃ q (by omega)

set_option maxHeartbeats 1600000 in
theorem lineH (k : Type) [Field k] [IsAlgClosed k] (hn : (2:k) ≠ 0) :
    let X := ProjectiveLine (Spec (.of k))
    let Y := (rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z 2)) X).obj (gouGuard_GWXAllPowers_wave3ConstantSingle X)
    Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 0).obj Y) = 2 ∧ Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 2).obj Y) = 2 ∧
      ∀ q : ℤ, q ≠ 0 → q ≠ 2 → IsZero (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) q).obj Y) := by
  let X := ProjectiveLine (Spec (.of k))
  obtain ⟨h₀,h₂,hv⟩ := lineCards k hn
  refine ⟨(gouGuard_GWXAllPowers_wave3_card_cohomology_constantZMod X 2 0).trans h₀,
    (gouGuard_GWXAllPowers_wave3_card_cohomology_constantZMod X 2 2).trans h₂, fun i hi hi' => ?_⟩
  by_cases h : i < 0
  · have hg : ((rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z 2)) X).obj (gouGuard_GWXAllPowers_wave3ConstantSingle X)).IsGE 0 :=
      (Sheaf.Γ _ _).isGE_rightDerivedFunctor_obj_singleFunctor _
    exact (DerivedCategory.isGE_iff _ 0).mp hg i h
  · have hc := gouGuard_GWXAllPowers_wave3_card_cohomology_constantZMod X 2 i.toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ i)] at hc
    apply ModuleCat.isZero_iff_subsingleton.mpr
    apply (Nat.card_eq_one_iff_unique.mp _).1
    refine hc.trans (Nat.card_eq_one_iff_unique.mpr ⟨?_,inferInstance⟩)
    exact hv _ (by omega) (by omega)

set_option maxHeartbeats 1600000 in
theorem topOfSplit (T : Triangle (DerivedCategory (ModuleCat.{1} (AstraPower.Z 2)))) (ht : T ∈ distTriang _)
    (hs : ∃ f, f ≫ T.mor₂ = 𝟙 _) (h₀ : Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 0).obj T.obj₂) = 2)
    (h₂ : Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 2).obj T.obj₂) = 2)
    (hv : ∀ n, n ≠ 0 → n ≠ 2 → IsZero (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) n).obj T.obj₂))
    (hz : T.obj₃ ≅ (DerivedCategory.singleFunctor (ModuleCat.{1} (AstraPower.Z 2)) 0).obj (ModuleCat.of (AstraPower.Z 2) (AstraPower.Z 2))) :
    Nonempty (T.obj₁ ≅ (DerivedCategory.singleFunctor (ModuleCat.{1} (AstraPower.Z 2)) 2).obj (ModuleCat.of (AstraPower.Z 2) (AstraPower.Z 2))) := by
  have hpt (n : ℤ) (hn : n ≠ 0) : IsZero (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) n).obj T.obj₃) := by
    apply IsZero.of_iso _ (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) n).mapIso hz)
    by_cases h : n < 0
    · exact (DerivedCategory.isGE_iff _ 0).mp (by infer_instance) n h
    · exact (DerivedCategory.isLE_iff _ 0).mp (by infer_instance) n (by omega)
  have hp : Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 0).obj T.obj₃) = 2 := by
    let e := ((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 0).mapIso hz ≪≫ (singleFunctorCompHomologyFunctorIso (ModuleCat.{1} (AstraPower.Z 2)) 0).app _
    exact (Nat.card_congr ((forget (ModuleCat.{1} (AstraPower.Z 2))).mapIso e).toEquiv).trans (by
      change Nat.card (ULift.{1} (ZMod 2)) = 2
      exact (Nat.card_congr Equiv.ulift).trans (Nat.card_zmod 2))
  obtain ⟨s,hs⟩ := hs
  have h0 : IsIso (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 0).map T.mor₂) := by
    apply AstraOrient.isoTwo _ h₀ hp
    intro he
    apply AstraOrient.two_nonzero hp
    have h := congrArg ((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 0).map hs
    rw [Functor.map_comp,((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 0).map_id,he,comp_zero] at h
    exact h.symm
  have : Mono (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 2).map T.mor₁) := (exact₁ T ht 1 2 rfl).mono_g ((hpt 1 (by decide)).eq_of_src _ _)
  have : Epi (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 2).map T.mor₁) := (exact₂ T ht 2).epi_f ((hpt 2 (by decide)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 2).map T.mor₁)
  obtain ⟨e⟩ := exists_iso_mod2_of_card_two _ h₂
  apply exists_iso_single_of_homology_iso _ _ _ _ ?_ ((asIso (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) 2).map T.mor₁)) ≪≫ e)
  intro n hn
  apply (exact₁ T ht (n-1) n (by omega)).isZero_X₂
  · by_cases h : n = 1
    · subst n
      exact (epi_homologyMap_mor₂_iff T ht 0 1 rfl).mp inferInstance
    · exact (hpt (n-1) (by omega)).eq_of_src _ _
  · by_cases h : n = 0
    · subst n
      exact (mono_homologyMap_mor₂_iff T ht 0).mp inferInstance
    · exact (hv n h hn).eq_of_tgt _ _


end
end AstraLine


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLineChart
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite
namespace AstraLine
noncomputable section





variable (k : Type) [Field k] [IsAlgClosed k]

set_option maxHeartbeats 1900000 in
def ptGlobal (t : ℤ) :
    let S := Spec (.of k)
    (rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z 2)) S).obj ((gouGuard_GWXAllPowers_wave3ConstantSingle S)⟦-t⟧) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{1} (AstraPower.Z 2)) t).obj (ModuleCat.of (AstraPower.Z 2) (AstraPower.Z 2)) := by
  let S := Spec (.of k)
  let F := constantSheaf S.smallEtaleTopology (ModuleCat.{1} (AstraPower.Z 2))
  let G := rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z 2)) S
  exact G.mapIso (((DerivedCategory.singleFunctors _).shiftIso (-t) t 0 (by omega)).app _) ≪≫
    (rightDerivedGlobalSectionsIsoMapDerivedCategoryInv _ S).app _ ≪≫
    (F.inv.mapDerivedCategorySingleFunctor t).app _ ≪≫
    (DerivedCategory.singleFunctor _ t).mapIso (F.asEquivalence.unitIso.app _).symm

set_option maxHeartbeats 1900000 in
def uSingle (X : Scheme.{0}) : ((fun x => 𝟙_ (DerivedCategoryModule (AstraPower.Z 2) x)) X) ≅ gouGuard_GWXAllPowers_wave3ConstantSingle X :=
  (singleFunctorObjUnitIso (ModuleCat.{1} (AstraPower.Z 2)) X).symm ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (Functor.Monoidal.εIso (presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.Z 2))))

set_option maxHeartbeats 1900000 in
theorem compactChart (hn : (2:k) ≠ 0) {Y : Scheme.{0}}
    (j : Y ⟶ ProjectiveLine (Spec (.of k))) [IsOpenImmersion j]
    (hr : Set.range (ProjectiveLine.infinity (Spec (.of k))).base = (Set.range j.base)ᶜ) :
    Nonempty ((rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z 2)) (ProjectiveLine (Spec (.of k)))).obj
      (D((j)_!open[(ModuleCat.{1} (AstraPower.Z 2))]).obj ((fun x => 𝟙_ (DerivedCategoryModule (AstraPower.Z 2) x)) Y)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{1} (AstraPower.Z 2)) 2).obj (ModuleCat.of (AstraPower.Z 2) (AstraPower.Z 2))) := by
  let S := Spec (.of k)
  let X := ProjectiveLine S
  let p := X ↘ S
  let b := ProjectiveLine.infinity S
  have hb : b ≫ p = 𝟙 S := ProjectiveLine.infinity_over
  have : IsClosedImmersion (b ≫ p) := by rw [hb]; infer_instance
  have : IsClosedImmersion b := .of_comp _ p
  have : IsIso (b ≫ p) := by rw [hb]; infer_instance
  let K := D((p)^*[(ModuleCat.{1} (AstraPower.Z 2))]).obj (gouGuard_GWXAllPowers_wave3ConstantSingle S)
  let G := rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z 2)) X
  let G' := rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z 2)) S
  have : G.IsTriangulated := inferInstanceAs ((Sheaf.Γ X.smallEtaleTopology (ModuleCat.{1} (AstraPower.Z 2))).rightDerivedFunctor.IsTriangulated)
  obtain ⟨w,hw⟩ := exists_distTriang_openClosed (ModuleCat.{1} (AstraPower.Z 2)) j b hr K
  let T := G.mapTriangle.obj (Triangle.mk
    ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{1} (AstraPower.Z 2)) j).counit.app K)
    ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.Z 2)) b).unit.app K) w)
  have ht : T ∈ distTriang _ := G.map_distinguished _ hw
  let e : K ≅ gouGuard_GWXAllPowers_wave3ConstantSingle X := gouGuard_GWXAllPowers_wave3_pullConstantSingle p
  let ez : T.obj₃ ≅ (DerivedCategory.singleFunctor (ModuleCat.{1} (AstraPower.Z 2)) 0).obj (ModuleCat.of (AstraPower.Z 2) (AstraPower.Z 2)) :=
    (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso (ModuleCat.{1} (AstraPower.Z 2)) b).app (D((b)^*[(ModuleCat.{1} (AstraPower.Z 2))]).obj K) ≪≫
      G'.mapIso (D((b)^*[(ModuleCat.{1} (AstraPower.Z 2))]).mapIso e ≪≫ gouGuard_GWXAllPowers_wave3_pullConstantSingle b ≪≫
        (shiftFunctorZero _ ℤ).symm.app _) ≪≫ ptGlobal k 0
  obtain ⟨h₀,h₂,hv⟩ := lineH k hn
  have cs (n : ℤ) : Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) n).obj T.obj₂) =
      Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) n).obj (G.obj (gouGuard_GWXAllPowers_wave3ConstantSingle X))) :=
    Nat.card_congr ((forget (ModuleCat.{1} (AstraPower.Z 2))).mapIso (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) n).mapIso (G.mapIso e))).toEquiv
  obtain ⟨u⟩ := topOfSplit T ht (gouGuard_GWXAllPowers_wave3_restriction_has_section (ModuleCat.{1} (AstraPower.Z 2)) p b (gouGuard_GWXAllPowers_wave3ConstantSingle S))
    ((cs 0).trans h₀) ((cs 2).trans h₂)
    (fun n h h' => IsZero.of_iso (hv n h h') (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z 2))) n).mapIso (G.mapIso e))) ez
  let v : D((j)^*[(ModuleCat.{1} (AstraPower.Z 2))]).obj K ≅ (fun x => 𝟙_ (DerivedCategoryModule (AstraPower.Z 2) x)) Y :=
    D((j)^*[(ModuleCat.{1} (AstraPower.Z 2))]).mapIso e ≪≫ gouGuard_GWXAllPowers_wave3_pullConstantSingle j ≪≫ (uSingle Y).symm
  exact ⟨G.mapIso (D((j)_!open[(ModuleCat.{1} (AstraPower.Z 2))]).mapIso v.symm) ≪≫ u⟩

set_option maxHeartbeats 1900000 in
def chartIso : aff k (Fin 1) ≅ AffineSpace PUnit.{1} (Spec (.of k)) :=
  Scheme.Spec.mapIso (MvPolynomial.renameEquiv k (Equiv.ofUnique PUnit.{1} (Fin 1))).toRingEquiv.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso PUnit.{1} (.of k)).symm
omit [IsAlgClosed k] in
set_option maxHeartbeats 1900000 in
lemma chartOver :
    (chartIso k).hom ≫ AffineSpace PUnit.{1} (Spec (.of k)) ↘ Spec (.of k) = aC k (Fin 1) := by
  unfold chartIso
  rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, AffineSpace.SpecIso_inv_over]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k)
    (Equiv.ofUnique PUnit.{1} (Fin 1) : PUnit.{1} → Fin 1)).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext; simp



end
end AstraLine

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLinePush
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite
namespace AstraLine
noncomputable section





variable (k : Type) [Field k] [IsAlgClosed k]

set_option maxHeartbeats 1900000 in
theorem linePush (hn : (2:k) ≠ 0) :
    Nonempty (R(aC k (Fin 1))_![(ModuleCat.{1} (AstraPower.Z 2))].obj ((fun x => 𝟙_ (DerivedCategoryModule (AstraPower.Z 2) x)) (aff k (Fin 1))) ≅
      ((fun x => 𝟙_ (DerivedCategoryModule (AstraPower.Z 2) x)) (Spec (.of k)))⟦(-2:ℤ)⟧) := by
  let S := Spec (.of k)
  let X := ProjectiveLine S
  let p := X ↘ S
  let j := (chartIso k).hom ≫ ProjectiveLine.affineChart S
  have hj : j ≫ p = aC k (Fin 1) := by
    unfold j p X
    rw [Category.assoc, ProjectiveLine.affineChart_over,chartOver]
  have hr : Set.range (ProjectiveLine.infinity S).base = (Set.range j.base)ᶜ := by
    rw [ProjectiveLine.range_infinity]
    change (Set.range (ProjectiveLine.affineChart S).base)ᶜ =
      (Set.range ((ProjectiveLine.affineChart S).base ∘ (chartIso k).hom.base))ᶜ
    rw [Set.range_comp, Set.range_eq_univ.mpr (show Function.Surjective (chartIso k).hom.base from
      fun x => ⟨(chartIso k).inv.base x,by
        change ((chartIso k).inv ≫ (chartIso k).hom).base x = x
        rw [Iso.inv_hom_id]; rfl⟩),Set.image_univ]
  let c : Compactification (aC k (Fin 1)) := ⟨X,p,j,hj.symm,inferInstance,inferInstance⟩
  let G := rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z 2)) S
  have : G.IsEquivalence := isEquivalence_rightDerivedGlobalSections_of_isSepClosed
  obtain ⟨e⟩ := compactChart k hn j hr
  let v := (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso (ModuleCat.{1} (AstraPower.Z 2)) p).app
    (D((j)_!open[(ModuleCat.{1} (AstraPower.Z 2))]).obj ((fun x => 𝟙_ (DerivedCategoryModule (AstraPower.Z 2) x)) (aff k (Fin 1))))
  let u := G.preimageIso (v ≪≫ e ≪≫ (ptGlobal k 2).symm)
  exact ⟨((rightDerivedLowerShriekIso (AstraPower.Z 2) c).app _).symm ≪≫ u ≪≫
    (shiftFunctor _ (-2:ℤ)).mapIso (uSingle S).symm⟩


end
end AstraLine


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXLinePoint
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open AstraGWX AstraHermite AstraOdd AstraOrient AstraLine AstraK2 MvPolynomial
namespace GWXLine
noncomputable section

variable (k : Type) [Field k]
set_option maxHeartbeats 800000 in
lemma originChart :
    b0 k ≫ (chartIso k).hom = AffineSpace.zeroSection PUnit.{1} (Spec (.of k)) := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, chartOver, b0_over, AffineSpace.zeroSection_over]
  · intro i
    rw [AffineSpace.zeroSection_appTop_coord, b0_eval]
    unfold chartIso
    rw [Iso.trans_hom,Iso.symm_hom]
    change (Spec.map (CommRingCat.ofHom (eval (fun _ : Fin 1 => (0:k)))) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k)
        (Equiv.ofUnique PUnit.{1} (Fin 1) : PUnit.{1} → Fin 1)).toRingHom) ≫
          (AffineSpace.SpecIso PUnit.{1} (.of k)).inv).appTop (AffineSpace.coord (Spec (.of k)) i) = 0
    rw [← Category.assoc, ← Spec.map_comp, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord,
      ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    simp

set_option maxHeartbeats 800000 in
abbrev j0 := (chartIso k).hom ≫ ProjectiveLine.affineChart (Spec (.of k))
set_option maxHeartbeats 800000 in
abbrev j1 := (chartIso k).hom ≫ ProjectiveLine.infinityChart (Spec (.of k))
set_option maxHeartbeats 800000 in
theorem point_over : b0 k ≫ j1 k = ProjectiveLine.infinity (Spec (.of k)) := by
  rw [j1,← Category.assoc, originChart]
  rfl
set_option maxHeartbeats 800000 in
lemma j1_over : j1 k ≫ ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) = aC k (Fin 1) := by
  rw [j1,Category.assoc, ProjectiveLine.infinityChart_over,chartOver]
set_option maxHeartbeats 800000 in
lemma chartRange : Set.range (b0 k ≫ j1 k).base = (Set.range (j0 k).base)ᶜ := by
  rw [point_over, ProjectiveLine.range_infinity]
  let S := Spec (.of k)
  change (Set.range (ProjectiveLine.affineChart S).base)ᶜ =
    (Set.range ((ProjectiveLine.affineChart S).base ∘ (chartIso k).hom.base))ᶜ
  rw [Set.range_comp, Set.range_eq_univ.mpr (show Function.Surjective (chartIso k).hom.base from
    fun x => ⟨(chartIso k).inv.base x,by
      change ((chartIso k).inv ≫ (chartIso k).hom).base x = x
      rw [Iso.inv_hom_id]; rfl⟩),Set.image_univ]

end
end GWXLine

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXDiagFull
section
section
open CategoryTheory CategoryTheory.Limits
namespace AstraOrient
noncomputable section
variable {C D B : Type*} [Category* C] [Category* D] [Category* B]



set_option maxHeartbeats 700000 in
lemma reflects_at (P : C ⥤ B) (F : B ⥤ C) (e : F ⋙ P ≅ 𝟭 B)
    {I : C} {u : B} (i : I ≅ F.obj u)
    (hi : Function.Injective (P.map (X:=I) (Y:=I))) {X Y : C} (a : X ≅ I) (b : Y ≅ I)
    (f : X ⟶ Y) (h : IsIso (P.map f)) : IsIso f := by
  let g := a.inv ≫ f ≫ b.hom
  have : IsIso (P.map g) := by dsimp [g]; rw [P.map_comp,P.map_comp]; infer_instance
  obtain ⟨v,hv⟩ := sectionFull P F e i i (inv (P.map g))
  have : IsIso g := ⟨v,hi (by rw [P.map_comp,hv,IsIso.hom_inv_id,P.map_id]),
    hi (by rw [P.map_comp,hv,IsIso.inv_hom_id,P.map_id])⟩
  have w : f = a.hom ≫ g ≫ b.inv := by simp [g]
  rw [w]; infer_instance


set_option maxHeartbeats 700000 in
lemma comparison_full (P : C ⥤ B) (F : B ⥤ C) (e : F ⋙ P ≅ 𝟭 B)
    (η : 𝟭 C ⟶ P ⋙ F) (I : C) (hI : IsIso (η.app I))
    (h : ∀ K, IsIso (P.map (η.app K))) (K : C) :
    Function.Bijective (P.map (X:=K) (Y:=I)) := by
  constructor
  · intro f g hfg
    apply (cancel_mono (η.app I)).mp
    exact (η.naturality f).trans ((congrArg (fun z => η.app K ≫ F.map z) hfg).trans
       (η.naturality g).symm)
  · intro u
    have hK := h K
    obtain ⟨v,hv⟩ := sectionFull P F e (Iso.refl (F.obj (P.obj K))) (Iso.refl (F.obj (P.obj I)))
      (inv (P.map (η.app K)) ≫ u ≫ P.map (η.app I))
    exact ⟨η.app K ≫ v ≫ inv (η.app I), by
      rw [P.map_comp, P.map_comp, hv, Category.assoc, IsIso.hom_inv_id_assoc]
      simp⟩

set_option maxHeartbeats 700000 in
lemma comparison_adj {P : C ⥤ B} {J : B ⥤ C} (adj : P ⊣ J) (I : C)
    (h : ∀ K, Function.Bijective (P.map (X:=K) (Y:=I))) :
    IsIso (adj.unit.app I) := by
  have w (K : C) : Function.Bijective (fun f : K ⟶ I => f ≫ adj.unit.app I) := by
    have w' := (adj.homEquiv K (P.obj I)).bijective.comp (h K)
    convert w' using 1 <;> try rfl
    funext f
    exact adj.unit.naturality f
  obtain ⟨v,hv⟩ := (w _).surjective (𝟙 (J.obj (P.obj I)))
  dsimp at hv
  exact ⟨v, (w _).injective (by dsimp; rw [Category.assoc, hv, Category.comp_id, Category.id_comp]), hv⟩




set_option maxHeartbeats 700000 in
theorem diagFull (P : C ⥤ B) (F : B ⥤ C) (e : F ⋙ P ≅ 𝟭 B)
    (L : C ⥤ D) (Q H : D ⥤ C) (T : D ⥤ D ⥤ D) (I : C)
    {U V : D} (z : U ⟶ V) (hz : IsIso (Q.map z))
    (l : T.flip.obj (L.obj I) ≅ 𝟭 D)
    (a : L ⋙ T.obj U ⋙ Q ≅ 𝟭 C) (b : L ⋙ T.obj V ⋙ Q ≅ P ⋙ F)
    (u : H.obj U ≅ I) (v : H.obj V ≅ I)
    (eq : Q ⋙ P ≅ H ⋙ P)
    (pf : ∀ K : C, IsIso (H.map z) → IsIso (H.map ((T.map z).app (L.obj K)))) (K : C) :
    Function.Bijective (P.map (X:=K) (Y:=I)) := by
  let η : 𝟭 C ⟶ P ⋙ F :=
    a.inv ≫ Functor.whiskerLeft L (Functor.whiskerRight (T.map z) Q) ≫ b.hom
  have hI : IsIso (η.app I) := by
    have : IsIso (Q.map ((T.map z).app (L.obj I))) :=
      (NatIso.isIso_map_iff (Functor.isoWhiskerRight l Q) z).2 hz
    change IsIso (a.inv.app I ≫ Q.map ((T.map z).app (L.obj I)) ≫ b.hom.app I)
    infer_instance
  have hin : Function.Injective (P.map (X:=I) (Y:=I)) :=
    fun _ _ h => diagDetect P F L Q T z hz I l a b h
  have hu : IsIso (H.map z) :=
    reflects_at P F e (asIso (η.app I)) hin u v _ ((NatIso.isIso_map_iff eq z).1
      (inferInstanceAs (IsIso (P.map (Q.map z)))))
  apply comparison_full P F e η I hI _ K
  intro M
  have := pf M hu
  have : IsIso (P.map (Q.map ((T.map z).app (L.obj M)))) :=
    (NatIso.isIso_map_iff eq _).2
      (inferInstanceAs (IsIso (P.map (H.map ((T.map z).app (L.obj M))))))
  change IsIso (P.map (a.inv.app M ≫ Q.map ((T.map z).app (L.obj M)) ≫ b.hom.app M))
  rw [P.map_comp, P.map_comp]
  infer_instance



end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXDiagFinite
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section


variable (R : Type 1) [CommRing R] [Finite R] {X Y W : Scheme.{0}}


universe gouIGWXDiagFinite0u gouIGWXDiagFinite0v
noncomputable local instance gouUniqueGWXDiagFiniteAlias1 (coeff : Type gouIGWXDiagFinite0v) [Category.{gouIGWXDiagFinite0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIGWXDiagFinite0u + 1} coeff] {Xg Yg : Scheme.{gouIGWXDiagFinite0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance gouUniqueGWXDiagFiniteAlias2 (coeff : Type gouIGWXDiagFinite0v) [Category.{gouIGWXDiagFinite0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIGWXDiagFinite0u + 1} coeff] {Xg Yg : Scheme.{gouIGWXDiagFinite0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).IsTriangulated :=
  astraRShriekTriangulated coeff fg

set_option maxHeartbeats 1600000 in
theorem orientUnit {p : X ⟶ Y} [HasCompactification p]
    {s : Y ⟶ X} [IsFinite s] {t : ℤ} (hs : s ≫ p = 𝟙 Y) (h : Supports R p s t) :
    Nonempty (R(p)_![(ModuleCat.{1} R)].obj (((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y)) := by
  obtain ⟨z,hz⟩ := h
  let a := R(s)_![(ModuleCat.{1} R)].mapIso (unitSing R Y) ≪≫ propPush R s (𝟙_ _)
  let b := (shiftFunctor _ t).mapIso (unitSing R X)
  exact ⟨R(p)_![(ModuleCat.{1} R)].mapIso b ≪≫ (asIso (R(p)_![(ModuleCat.{1} R)].map z)).symm ≪≫
    R(p)_![(ModuleCat.{1} R)].mapIso a.symm ≪≫ (sectPush R s p hs).some.app ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y)⟩

set_option maxHeartbeats 1600000 in
theorem orientProj {p : X ⟶ Y} [HasCompactification p]
    {t : ℤ} (e : R(p)_![(ModuleCat.{1} R)].obj (((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y)) :
    Nonempty ((L((p)^*[(ModuleCat.{1} R)]) ⋙ shiftFunctor _ t) ⋙ R(p)_![(ModuleCat.{1} R)] ≅ 𝟭 _) := by
  obtain ⟨pf⟩ := nonempty_iso_derivedTensor_obj_rightDerivedLowerShriek (ModuleCat.{1} R) p (((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧)
    (fun M => hasProjectionFormula_of_finite R p _ M)
  let c := Functor.isoWhiskerLeft (L((p)^*[(ModuleCat.{1} R)])) (Functor.isoWhiskerRight (shiftLeft R X t) (R(p)_![(ModuleCat.{1} R)]))
  exact ⟨Functor.associator _ _ _ ≪≫ c.symm ≪≫ pf.symm ≪≫
    (derivedTensor (ModuleCat.{1} R) Y).mapIso e ≪≫ derivedTensorLeftUnitorNatIso (ModuleCat.{1} R) Y⟩

set_option maxHeartbeats 1600000 in
theorem orientBC {p : X ⟶ Y} {d q : W ⟶ X} [HasCompactification p] [HasCompactification q]
    [QuasiCompact q] (sq : IsPullback d q p p) {t : ℤ}
    (e : R(p)_![(ModuleCat.{1} R)].obj (((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y)) :
    Nonempty (R(q)_![(ModuleCat.{1} R)].obj (((fun x => 𝟙_ (DerivedCategoryModule R x)) W)⟦t⟧) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) X)) := by
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap R sq
  let u := (asIso (rightDerivedLowerShriekBaseChangeMap R sq)).symm.app (((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧)
  let v := leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} R) d
  let a := v.app (((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧) ≪≫ (D((d)^*[(ModuleCat.{1} R)]).commShiftIso t).app ((fun x => 𝟙_ (DerivedCategoryModule R x)) X) ≪≫
    (shiftFunctor _ t).mapIso (v.symm.app _ ≪≫ leftDerivedUpperStarUnitIso (ModuleCat.{1} R) d)
  exact ⟨R(q)_![(ModuleCat.{1} R)].mapIso a.symm ≪≫ u ≪≫ L((p)^*[(ModuleCat.{1} R)]).mapIso e ≪≫ leftDerivedUpperStarUnitIso (ModuleCat.{1} R) p⟩

set_option maxHeartbeats 1600000 in
theorem orientPF (d : W ⟶ X) [HasCompactification d] {M N : DerivedCategoryModule R W}
    (z : M ⟶ N) (K : DerivedCategoryModule R X) (h : IsIso (R(d)_![(ModuleCat.{1} R)].map z)) :
    IsIso (R(d)_![(ModuleCat.{1} R)].map (((derivedTensor (ModuleCat.{1} R) W).map z).app (L((d)^*[(ModuleCat.{1} R)]).obj K))) := by
  obtain ⟨pf⟩ := nonempty_iso_rightDerivedLowerShriek_comp_derivedTensorRight (ModuleCat.{1} R) d K
    (fun M => hasProjectionFormula_of_finite R d M K)
  exact (NatIso.isIso_map_iff pf z).1 (inferInstanceAs
    (IsIso ((derivedTensorRight (ModuleCat.{1} R) X K).map (R(d)_![(ModuleCat.{1} R)].map z))))

set_option maxHeartbeats 1600000 in
theorem orientComp {p : X ⟶ Y} {d q : W ⟶ X} [HasCompactification p]
    [HasCompactification d] [HasCompactification q] [HasCompactification (d ≫ p)]
    (h : d ≫ p = q ≫ p) :
    Nonempty (R(q)_![(ModuleCat.{1} R)] ⋙ R(p)_![(ModuleCat.{1} R)] ≅ R(d)_![(ModuleCat.{1} R)] ⋙ R(p)_![(ModuleCat.{1} R)]) := by
  have : HasCompactification (q ≫ p) := by rw [← h]; infer_instance
  have a : ∀ (f g : W ⟶ Y) [HasCompactification f] [HasCompactification g],
      f = g → Nonempty (R(f)_![(ModuleCat.{1} R)] ≅ R(g)_![(ModuleCat.{1} R)]) := by
    intro f g _ _ e
    subst g
    exact ⟨Iso.refl _⟩
  exact ⟨(nonempty_iso_rightDerivedLowerShriek_comp R q p).some.symm ≪≫
    (a _ _ h.symm).some ≪≫ (nonempty_iso_rightDerivedLowerShriek_comp R d p).some⟩

set_option maxHeartbeats 1600000 in
theorem orientAdj {p : X ⟶ Y} [HasCompactification p] {t : ℤ}
    (e : R(p)_![(ModuleCat.{1} R)].obj (((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y))
    (h : ∀ K, Function.Bijective (R(p)_![(ModuleCat.{1} R)].map (X:=K) (Y:=((fun x => 𝟙_ (DerivedCategoryModule R x)) X)))) :
    Nonempty ((rightDerivedUpperShriek R p).obj ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧) := by
  let J := rightDerivedUpperShriek R p
  let adj := rightDerivedUpperShriekAdjunction R p
  have := comparison_adj adj ((fun x => 𝟙_ (DerivedCategoryModule R x)) X) h
  let hJ : J.CommShift ℤ := adj.rightAdjointCommShift ℤ
  exact ⟨J.mapIso (e.symm ≪≫ (R(p)_![(ModuleCat.{1} R)].commShiftIso t).app ((fun x => 𝟙_ (DerivedCategoryModule R x)) X)) ≪≫
    (J.commShiftIso t).app _ ≪≫ (shiftFunctor _ t).mapIso (asIso (adj.unit.app ((fun x => 𝟙_ (DerivedCategoryModule R x)) X))).symm⟩


set_option maxHeartbeats 1600000 in
theorem orientPurity {p : X ⟶ Y} {d q : W ⟶ X} [HasCompactification p]
    [HasCompactification d] [HasCompactification q] [HasCompactification (d ≫ p)]
    [QuasiCompact d] [QuasiCompact q] (sq : IsPullback d q p p) {t : ℤ}
    {i : Y ⟶ X} [IsFinite i] (hi : i ≫ p = 𝟙 Y) (h0 : Supports R p i t)
    {s : X ⟶ W} [IsFinite s] (h : s ≫ q = 𝟙 X) (h' : s ≫ d = 𝟙 X)
    (hs : Supports R q s t) :
    Nonempty ((rightDerivedUpperShriek R p).obj ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧) := by
  obtain ⟨e⟩ := orientUnit R hi h0
  obtain ⟨z,hz⟩ := hs
  let a := R(s)_![(ModuleCat.{1} R)].mapIso (unitSing R X) ≪≫ propPush R s (𝟙_ _)
  let b := (shiftFunctor _ t).mapIso (unitSing R W).symm
  let v := a.hom ≫ z ≫ b.hom
  have hv : IsIso (R(q)_![(ModuleCat.{1} R)].map v) := by
    dsimp only [v]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  apply orientAdj R e
  exact diagFull (R(p)_![(ModuleCat.{1} R)]) (L((p)^*[(ModuleCat.{1} R)]) ⋙ shiftFunctor _ t) (orientProj R e).some
    (L((d)^*[(ModuleCat.{1} R)])) (R(q)_![(ModuleCat.{1} R)]) (R(d)_![(ModuleCat.{1} R)]) (derivedTensor (ModuleCat.{1} R) W) ((fun x => 𝟙_ (DerivedCategoryModule R x)) X) v hv
    (diagUnit R d).some (diagSrc R s d q h h').some (diagTgt R sq t).some
    ((sectPush R s d h').some.app ((fun x => 𝟙_ (DerivedCategoryModule R x)) X)) (orientBC R sq.flip e).some
    (orientComp R sq.w).some (orientPF R d v)


end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXChartLift
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraOrient
namespace GWXLine
noncomputable section




set_option maxHeartbeats 1300000 in
theorem liftTriangle {C D : Type*} [Category* C] [Category* D]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (I : C)
    {V W M : D} {u : V ⟶ F.obj I} {v : F.obj I ⟶ W} {w : W ⟶ V⟦(1:ℤ)⟧}
    (ht : Triangle.mk u v w ∈ distTriang _) (hs : Subsingleton (V ⟶ M))
    (hu : IsIso (adj.unit.app I ≫ G.map v)) (e : G.obj M ≅ I) :
    ∃ z : W ⟶ M, IsIso (G.map z) := by
  let f := (adj.homEquiv I M).symm e.inv
  obtain ⟨z,hz⟩ := (Triangle.mk u v w).yoneda_exact₂ ht f (hs.elim _ _)
  have h : adj.unit.app I ≫ G.map f = e.inv := (adj.homEquiv I M).apply_symm_apply _
  change f = v ≫ z at hz
  rw [hz, G.map_comp, ← Category.assoc] at h
  have hh : IsIso ((adj.unit.app I ≫ G.map v) ≫ G.map z) := by rw [h]; infer_instance
  exact ⟨z, IsIso.of_isIso_comp_left (adj.unit.app I ≫ G.map v) (G.map z)⟩

variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {X Y S : Scheme.{0}}


universe gouIGWXChartLift0u gouIGWXChartLift0v
noncomputable local instance (coeff : Type gouIGWXChartLift0v) [Category.{gouIGWXChartLift0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIGWXChartLift0u + 1} coeff] {Xg Yg : Scheme.{gouIGWXChartLift0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance (coeff : Type gouIGWXChartLift0v) [Category.{gouIGWXChartLift0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIGWXChartLift0u + 1} coeff] {Xg Yg : Scheme.{gouIGWXChartLift0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg

set_option maxHeartbeats 1300000 in
def pullUnit (p : X ⟶ S) : D((p)^*[(ModuleCat.{1} Λ)]).obj ((fun x => 𝟙_ (DerivedCategoryModule Λ x)) S) ≅ ((fun x => 𝟙_ (DerivedCategoryModule Λ x)) X) :=
  (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} Λ) p).symm.app ((fun x => 𝟙_ (DerivedCategoryModule Λ x)) S) ≪≫ leftDerivedUpperStarUnitIso (ModuleCat.{1} Λ) p

set_option maxHeartbeats 1300000 in
theorem compactLift {k : Type} [Field k] [IsAlgClosed k] (p : X ⟶ Spec (.of k))
    (b : Spec (.of k) ⟶ X) [IsClosedImmersion b] [IsIso (b ≫ p)]
    (j : aff k (Fin 1) ⟶ X) [IsOpenImmersion j]
    (hr : Set.range b.base = (Set.range j.base)ᶜ)
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ))
    (e : R((p)_*[(ModuleCat.{1} Λ)]).obj (((sing Λ X).obj M)⟦(2:ℤ)⟧) ≅ ((fun x => 𝟙_ (DerivedCategoryModule Λ x)) (Spec (.of k)))) :
    ∃ z : R((b)_*[(ModuleCat.{1} Λ)]).obj ((fun x => 𝟙_ (DerivedCategoryModule Λ x)) (Spec (.of k))) ⟶ ((sing Λ X).obj M)⟦(2:ℤ)⟧,
        IsIso (R((p)_*[(ModuleCat.{1} Λ)]).map z) := by
  let T := (fun x => 𝟙_ (DerivedCategoryModule Λ x)) (Spec (.of k))
  let K := D((p)^*[(ModuleCat.{1} Λ)]).obj T
  let F := R((p)_*[(ModuleCat.{1} Λ)])
  let V := D((j)_!open[(ModuleCat.{1} Λ)]).obj (D((j)^*[(ModuleCat.{1} Λ)]).obj K)
  let W := R((b)_*[(ModuleCat.{1} Λ)]).obj (D((b)^*[(ModuleCat.{1} Λ)]).obj K)
  let Z := ((sing Λ X).obj M)⟦(2:ℤ)⟧
  let v := (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} Λ) b).unit.app K
  let adj := mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} Λ) p
  have hu : IsIso (adj.unit.app T ≫ F.map v) := by
    let i := (rightDerivedLowerStarComp (ModuleCat.{1} Λ) b p).app (D((b)^*[(ModuleCat.{1} Λ)]).obj K)
    have a := mapDerivedUpperStarLowerStarAdjunction_unit_comp (ModuleCat.{1} Λ) p b T
    rw [← Category.assoc] at a
    have h := congrArg (fun y => y ≫ i.inv) a
    dsimp only [i, Iso.app_inv] at h
    rw [Category.assoc _ ((rightDerivedLowerStarComp (ModuleCat.{1} Λ) b p).hom.app _),
      Iso.hom_inv_id_app, Category.comp_id] at h
    rw [← h]
    infer_instance
  have hv : Subsingleton (V ⟶ Z) := by
    let G := D((j)^*[(ModuleCat.{1} Λ)])
    let a := (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{1} Λ) j).homEquiv (G.obj K) Z
    let u := G.mapIso (pullUnit Λ p) ≪≫ pullUnit Λ j ≪≫ unitSing Λ _
    let d := (G.commShiftIso (2:ℤ)).app ((sing Λ X).obj M) ≪≫
      (shiftFunctor _ (2:ℤ)).mapIso (((j)^*[(ModuleCat.{1} Λ)]).mapDerivedCategorySingleFunctor 0 |>.app M)
    have := ftC k (Fin 1)
    have := ordinary Λ (aC k (Fin 1)) (n:=1) (dimV k 1).le 2 (by decide) ((j)^*[(ModuleCat.{1} Λ)].obj M)
    exact ⟨fun x y => (a.trans (u.homCongr d)).injective (this.elim _ _)⟩
  obtain ⟨w,hw⟩ := exists_distTriang_openClosed (ModuleCat.{1} Λ) j b hr K
  obtain ⟨z,hz⟩ := liftTriangle adj T hw hv hu e
  let t := R((b)_*[(ModuleCat.{1} Λ)]).mapIso (D((b)^*[(ModuleCat.{1} Λ)]).mapIso (pullUnit Λ p) ≪≫ pullUnit Λ b)
  exact ⟨t.inv ≫ z, by rw [Functor.map_comp]; infer_instance⟩


end
end GWXLine

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXLineSupport
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraOrient
namespace GWXLine
noncomputable section



variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {X Y S : Scheme.{0}}


universe gouIGWXLineSupport0u gouIGWXLineSupport0v
noncomputable local instance (coeff : Type gouIGWXLineSupport0v) [Category.{gouIGWXLineSupport0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIGWXLineSupport0u + 1} coeff] {Xg Yg : Scheme.{gouIGWXLineSupport0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance (coeff : Type gouIGWXLineSupport0v) [Category.{gouIGWXLineSupport0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIGWXLineSupport0u + 1} coeff] {Xg Yg : Scheme.{gouIGWXLineSupport0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg

set_option maxHeartbeats 1500000 in
theorem openFull (j : Y ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [HasCompactification j] :
    R(j)_![(ModuleCat.{1} Λ)].Full := by
  let c : Compactification j := ⟨X,𝟙 _,j,(Category.comp_id j).symm,inferInstance,inferInstance⟩
  let a : R(j)_![(ModuleCat.{1} Λ)] ≅ D((j)_!open[(ModuleCat.{1} Λ)]) :=
    (rightDerivedLowerShriekIso Λ c).symm ≪≫
      Functor.isoWhiskerLeft _ (rightDerivedLowerStarIdIso Λ X) ≪≫ Functor.rightUnitor _
  exact ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{1} Λ) j).fullyFaithfulLOfIsIsoUnit.ofIso a.symm).full

set_option maxHeartbeats 1500000 in
theorem openSupport {k : Type} [Field k] [IsAlgClosed k] (p : X ⟶ Spec (.of k))
    [IsProper p] (a : aff k (Fin 1) ⟶ X) [IsOpenImmersion a]
    (j : Y ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (b : Spec (.of k) ⟶ Y) [IsFinite b] [IsClosedImmersion (b ≫ j)]
    [IsIso ((b ≫ j) ≫ p)]
    (f : Y ⟶ Spec (.of k)) [HasCompactification f] (hf : f = j ≫ p)
    (hr : Set.range (b ≫ j).base = (Set.range a.base)ᶜ)
    (h : Nonempty (R(f)_![(ModuleCat.{1} Λ)].obj ((fun x => 𝟙_ (DerivedCategoryModule Λ x)) Y) ≅ ((fun x => 𝟙_ (DerivedCategoryModule Λ x)) (Spec (.of k)))⟦(-2:ℤ)⟧)) :
    Supports Λ f b 2 := by
  subst f
  let c : Compactification j := ⟨X,𝟙 _,j,(Category.comp_id j).symm,inferInstance,inferInstance⟩
  have : HasCompactification j := ⟨⟨c⟩⟩
  let S := Spec (.of k)
  let F := R(j)_![(ModuleCat.{1} Λ)]
  let T := R(p)_![(ModuleCat.{1} Λ)]
  let P := R((p)_*[(ModuleCat.{1} Λ)])
  let I := (sing Λ Y).obj (𝟙_ _)
  let K := (sing Λ Y).obj ((b)_*[(ModuleCat.{1} Λ)].obj (𝟙_ _))
  let M := (j)_!open[(ModuleCat.{1} Λ)].obj (𝟙_ _)
  let V := ((sing Λ X).obj M)⟦(2:ℤ)⟧
  let e := (nonempty_iso_rightDerivedLowerShriek_comp Λ j p).some
  let u := rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{1} Λ) p
  let v : F.obj (I⟦(2:ℤ)⟧) ≅ V :=
    (F.commShiftIso (2:ℤ)).app I ≪≫ (shiftFunctor _ (2:ℤ)).mapIso (openPush Λ j (𝟙_ _))
  let r : P.obj V ≅ ((fun x => 𝟙_ (DerivedCategoryModule Λ x)) S) :=
    u.symm.app V ≪≫ T.mapIso v.symm ≪≫ e.symm.app _ ≪≫
    (R(j ≫ p)_![(ModuleCat.{1} Λ)].commShiftIso (2:ℤ)).app I ≪≫
    (shiftFunctor _ (2:ℤ)).mapIso (R(j ≫ p)_![(ModuleCat.{1} Λ)].mapIso (unitSing Λ Y).symm ≪≫ h.some) ≪≫
    (shiftFunctorAdd' _ (-2:ℤ) (2:ℤ) 0 (by decide)).symm.app ((fun x => 𝟙_ (DerivedCategoryModule Λ x)) S) ≪≫
    (shiftFunctorZero _ ℤ).app ((fun x => 𝟙_ (DerivedCategoryModule Λ x)) S)
  obtain ⟨z,hz⟩ := compactLift Λ p (b ≫ j) a hr M r
  let w : F.obj K ≅ R(((b ≫ j))_*[(ModuleCat.{1} Λ)]).obj ((fun x => 𝟙_ (DerivedCategoryModule Λ x)) S) :=
    (finTotal Λ b j (𝟙_ _)).some.symm ≪≫
      R(b ≫ j)_![(ModuleCat.{1} Λ)].mapIso (unitSing Λ S).symm ≪≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{1} Λ) (b ≫ j)).app _
  have : F.Full := openFull Λ j
  obtain ⟨y,hy⟩ := F.map_surjective (w.hom ≫ z ≫ v.inv)
  refine ⟨y,(NatIso.isIso_map_iff (e ≪≫ Functor.isoWhiskerLeft F u) y).mpr ?_⟩
  change IsIso (P.map (F.map y))
  rw [hy,P.map_comp,P.map_comp]
  infer_instance


end
end GWXLine

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXLineCyclic
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Etale GouWave3 DerivedCategory.HomologySequence
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace GWXLine
noncomputable section

variable (N : ℕ) [NeZero N]



set_option maxHeartbeats 1600000 in
theorem equiv_cohomology_constantZMod (X : Scheme.{0}) (n q : ℕ) :
    Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z n)) (q : ℤ)).obj
      ((rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z n)) X).obj (wave3ConstAt X n))) ≃+ (Sheaf.H (wave3Underlying X n) q)) := by
  let Λn := AstraPower.Z n
  obtain ⟨e⟩ := Scheme.nonempty_etaleModuleCohomology_forgetIso X Λn q
  obtain ⟨e'⟩ := Scheme.nonempty_sheafH_extDerivedIso X q
  let d : (sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{1} Λn) AddCommGrpCat.{1})).obj (wave3Const X n) ≅ wave3Underlying X n :=
    (constantSheafSheafComposeForget₂Iso Λn).app (ModuleCat.of Λn Λn)
  let c := e.app (wave3Const X n) ≪≫ (e'.app _).symm ≪≫
    (Sheaf.functorH X.smallEtaleTopology q).mapIso d
  exact ⟨c.addCommGroupIsoToAddEquiv⟩

set_option maxHeartbeats 1600000 in
theorem modIso (X : (ModuleCat.{1} (AstraPower.Z N))) (e : X ≃+ ZMod N) : Nonempty (X ≅ ModuleCat.of (AstraPower.Z N) (AstraPower.Z N)) := by
  let g := e.trans (ULift.ringEquiv : (AstraPower.Z N) ≃+* ZMod N).symm.toAddEquiv
  let a : X ≃ₗ[(AstraPower.Z N)] (AstraPower.Z N) := { g with
    map_smul' := by
      intro c x
      obtain ⟨n,rfl⟩ := AstraPower.gen c
      change g ((n:(AstraPower.Z N)) • x) = (n:(AstraPower.Z N)) • g x
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul] }
  exact ⟨a.toModuleIso⟩

set_option maxHeartbeats 1600000 in
theorem isoCard {M M' : (ModuleCat.{1} (AstraPower.Z N))} (f : M ⟶ M') (hm : Nat.card M = N) (hn : Nat.card M' = N)
    (hf : ∃ s, s ≫ f = 𝟙 _) : IsIso f := by
  have : Finite M := Nat.finite_of_card_ne_zero (by rw [hm]; exact NeZero.ne N)
  have : Finite M' := Nat.finite_of_card_ne_zero (by rw [hn]; exact NeZero.ne N)
  let := Fintype.ofFinite M
  let := Fintype.ofFinite M'
  apply (ConcreteCategory.isIso_iff_bijective f).mpr
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  obtain ⟨s,hs⟩ := hf
  exact ⟨fun y => ⟨s y, congrArg (fun u : M' ⟶ M' => u y) hs⟩,
    by simp only [Fintype.card_eq_nat_card,hm,hn]⟩

open ProjectiveSpace in
set_option maxHeartbeats 1600000 in
theorem lineCards (k : Type) [Field k] [IsAlgClosed k] (hn : (N:k) ≠ 0) :
    let X := ProjectiveLine (Spec (.of k))
    Nat.card (Sheaf.H (X.constantZMod N) 0) = N ∧ Nonempty (Sheaf.H (X.constantZMod N) 2 ≃+ ZMod N) ∧
      ∀ q : ℕ, q ≠ 0 → q ≠ 2 → Subsingleton (Sheaf.H (X.constantZMod N) q) := by
  let X := ProjectiveLine (Spec (.of k))
  let p := X ↘ Spec (.of k)
  have hs : SmoothOfRelativeDimension 1 p := inferInstance
  have hdim : topologicalKrullDim X = 1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension p 1
  have hc : IsConnectedCurve p :=
    { krullDim_le_one := hdim.le
      connectedSpace := inferInstance
      krullDim_eq_one := hdim }
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 _
  have hg : p.genus = 0 := by
    obtain ⟨e⟩ := ProjectiveLine.nonempty_relativeDifferentials_iso_twist k
    have : Subsingleton ((twist (ULift.{0} (Fin 2)) (Spec (.of k)) (-2)).H 0) :=
      ProjectiveLine.subsingleton_H_zero_twist_of_neg k (-2) (by decide)
    have : Subsingleton (p.relativeDifferentials.H 0) := Scheme.Modules.subsingleton_H_of_iso e.symm 0
    rw [Scheme.Hom.genus_eq_finrankH_zero, Scheme.Modules.finrankH]
    exact Module.finrank_zero_of_subsingleton
  obtain ⟨⟨e₀⟩, ⟨e₁⟩, ⟨e₂⟩, h₃⟩ := IsConnectedCurve.sheafH_constantZMod_of_isProper p N hn
  refine ⟨(Nat.card_congr e₀.toEquiv).trans (Nat.card_zmod _),
    ⟨e₂⟩,fun q hq hq' => ?_⟩
  by_cases h : q = 1
  · subst q
    rw [hg, mul_zero] at e₁
    exact e₁.toEquiv.subsingleton
  exact h₃ q (by omega)

set_option maxHeartbeats 1600000 in
theorem lineH (k : Type) [Field k] [IsAlgClosed k] (hn : (N:k) ≠ 0) :
    let X := ProjectiveLine (Spec (.of k))
    let Y := (rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z N)) X).obj (wave3ConstAt X N)
    Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 0).obj Y) = N ∧ Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 2).obj Y ≅ ModuleCat.of (AstraPower.Z N) (AstraPower.Z N)) ∧
      ∀ q : ℤ, q ≠ 0 → q ≠ 2 → IsZero (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) q).obj Y) := by
  let X := ProjectiveLine (Spec (.of k))
  obtain ⟨h₀,h₂,hv⟩ := lineCards N k hn
  refine ⟨(gouGuard_GWXAllPowers_wave3_card_cohomology_constantZMod X N 0).trans h₀,
    modIso N _ ((equiv_cohomology_constantZMod X N 2).some.trans h₂.some), fun i hi hi' => ?_⟩
  by_cases h : i < 0
  · have hg : ((rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z N)) X).obj (wave3ConstAt X N)).IsGE 0 :=
      (Sheaf.Γ _ _).isGE_rightDerivedFunctor_obj_singleFunctor _
    exact (DerivedCategory.isGE_iff _ 0).mp hg i h
  · have hc := gouGuard_GWXAllPowers_wave3_card_cohomology_constantZMod X N i.toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ i)] at hc
    apply ModuleCat.isZero_iff_subsingleton.mpr
    apply (Nat.card_eq_one_iff_unique.mp _).1
    refine hc.trans (Nat.card_eq_one_iff_unique.mpr ⟨?_,inferInstance⟩)
    exact hv _ (by omega) (by omega)

set_option maxHeartbeats 1600000 in
theorem topOfSplit (T : Triangle (DerivedCategory (ModuleCat.{1} (AstraPower.Z N)))) (ht : T ∈ distTriang _)
    (hs : ∃ f, f ≫ T.mor₂ = 𝟙 _) (h₀ : Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 0).obj T.obj₂) = N)
    (h₂ : Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 2).obj T.obj₂ ≅ ModuleCat.of (AstraPower.Z N) (AstraPower.Z N)))
    (hv : ∀ n, n ≠ 0 → n ≠ 2 → IsZero (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) n).obj T.obj₂))
    (hz : T.obj₃ ≅ (DerivedCategory.singleFunctor (ModuleCat.{1} (AstraPower.Z N)) 0).obj (ModuleCat.of (AstraPower.Z N) (AstraPower.Z N))) :
    Nonempty (T.obj₁ ≅ (DerivedCategory.singleFunctor (ModuleCat.{1} (AstraPower.Z N)) 2).obj (ModuleCat.of (AstraPower.Z N) (AstraPower.Z N))) := by
  have hpt (n : ℤ) (hn : n ≠ 0) : IsZero (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) n).obj T.obj₃) := by
    apply IsZero.of_iso _ (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) n).mapIso hz)
    by_cases h : n < 0
    · exact (DerivedCategory.isGE_iff _ 0).mp (by infer_instance) n h
    · exact (DerivedCategory.isLE_iff _ 0).mp (by infer_instance) n (by omega)
  have hp : Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 0).obj T.obj₃) = N := by
    let e := ((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 0).mapIso hz ≪≫ (singleFunctorCompHomologyFunctorIso (ModuleCat.{1} (AstraPower.Z N)) 0).app _
    exact (Nat.card_congr ((forget (ModuleCat.{1} (AstraPower.Z N))).mapIso e).toEquiv).trans (by
      change Nat.card (ULift.{1} (ZMod N)) = N
      exact (Nat.card_congr Equiv.ulift).trans (Nat.card_zmod N))
  obtain ⟨s,hs⟩ := hs
  have h0 : IsIso (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 0).map T.mor₂) := by
    apply isoCard N _ h₀ hp
    exact ⟨((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 0).map s, by rw [← Functor.map_comp,hs,((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 0).map_id]⟩
  have : Mono (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 2).map T.mor₁) := (exact₁ T ht 1 2 rfl).mono_g ((hpt 1 (by decide)).eq_of_src _ _)
  have : Epi (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 2).map T.mor₁) := (exact₂ T ht 2).epi_f ((hpt 2 (by decide)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 2).map T.mor₁)
  obtain ⟨e⟩ := h₂
  apply exists_iso_single_of_homology_iso _ _ _ _ ?_ ((asIso (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 2).map T.mor₁)) ≪≫ e)
  intro n hn
  apply (exact₁ T ht (n-1) n (by omega)).isZero_X₂
  · by_cases h : n = 1
    · subst n
      exact (epi_homologyMap_mor₂_iff T ht 0 1 rfl).mp inferInstance
    · exact (hpt (n-1) (by omega)).eq_of_src _ _
  · by_cases h : n = 0
    · subst n
      exact (mono_homologyMap_mor₂_iff T ht 0).mp inferInstance
    · exact (hv n h hn).eq_of_tgt _ _


end
end GWXLine


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXLinePush
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite
open AstraLine
namespace GWXLine
noncomputable section

variable (N : ℕ) [NeZero N]




variable (k : Type) [Field k] [IsAlgClosed k]

set_option maxHeartbeats 1900000 in
def pullConstantSingle {Y X : Scheme.{0}} (h : X ⟶ Y) :
    D((h)^*[ModuleCat.{1} (AstraPower.Z N)]).obj (wave3ConstAt Y N) ≅ wave3ConstAt X N :=
  (((h)^*[ModuleCat.{1} (AstraPower.Z N)]).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((constantSheafCompUpperStarIso (AstraPower.Z N) h).app (ModuleCat.of _ (AstraPower.Z N)))

set_option maxHeartbeats 1900000 in
def ptGlobal (t : ℤ) :
    let S := Spec (.of k)
    (rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z N)) S).obj ((wave3ConstAt S N)⟦-t⟧) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{1} (AstraPower.Z N)) t).obj (ModuleCat.of (AstraPower.Z N) (AstraPower.Z N)) := by
  let S := Spec (.of k)
  let F := constantSheaf S.smallEtaleTopology (ModuleCat.{1} (AstraPower.Z N))
  let G := rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z N)) S
  exact G.mapIso (((DerivedCategory.singleFunctors _).shiftIso (-t) t 0 (by omega)).app _) ≪≫
    (rightDerivedGlobalSectionsIsoMapDerivedCategoryInv _ S).app _ ≪≫
    (F.inv.mapDerivedCategorySingleFunctor t).app _ ≪≫
    (DerivedCategory.singleFunctor _ t).mapIso (F.asEquivalence.unitIso.app _).symm

set_option maxHeartbeats 1900000 in
def uSingle (X : Scheme.{0}) : ((fun x => 𝟙_ (DerivedCategoryModule (AstraPower.Z N) x)) X) ≅ wave3ConstAt X N :=
  (singleFunctorObjUnitIso (ModuleCat.{1} (AstraPower.Z N)) X).symm ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (Functor.Monoidal.εIso (presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.Z N))))

set_option maxHeartbeats 1900000 in
theorem compactChart (hn : (N:k) ≠ 0) {Y : Scheme.{0}}
    (j : Y ⟶ ProjectiveLine (Spec (.of k))) [IsOpenImmersion j]
    (hr : Set.range (ProjectiveLine.infinity (Spec (.of k))).base = (Set.range j.base)ᶜ) :
    Nonempty ((rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z N)) (ProjectiveLine (Spec (.of k)))).obj
      (D((j)_!open[(ModuleCat.{1} (AstraPower.Z N))]).obj ((fun x => 𝟙_ (DerivedCategoryModule (AstraPower.Z N) x)) Y)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{1} (AstraPower.Z N)) 2).obj (ModuleCat.of (AstraPower.Z N) (AstraPower.Z N))) := by
  let S := Spec (.of k)
  let X := ProjectiveLine S
  let p := X ↘ S
  let b := ProjectiveLine.infinity S
  have hb : b ≫ p = 𝟙 S := ProjectiveLine.infinity_over
  have : IsClosedImmersion (b ≫ p) := by rw [hb]; infer_instance
  have : IsClosedImmersion b := .of_comp _ p
  have : IsIso (b ≫ p) := by rw [hb]; infer_instance
  let K := D((p)^*[(ModuleCat.{1} (AstraPower.Z N))]).obj (wave3ConstAt S N)
  let G := rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z N)) X
  let G' := rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z N)) S
  have : G.IsTriangulated := inferInstanceAs ((Sheaf.Γ X.smallEtaleTopology (ModuleCat.{1} (AstraPower.Z N))).rightDerivedFunctor.IsTriangulated)
  obtain ⟨w,hw⟩ := exists_distTriang_openClosed (ModuleCat.{1} (AstraPower.Z N)) j b hr K
  let T := G.mapTriangle.obj (Triangle.mk
    ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{1} (AstraPower.Z N)) j).counit.app K)
    ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.Z N)) b).unit.app K) w)
  have ht : T ∈ distTriang _ := G.map_distinguished _ hw
  let e : K ≅ wave3ConstAt X N := pullConstantSingle N p
  let ez : T.obj₃ ≅ (DerivedCategory.singleFunctor (ModuleCat.{1} (AstraPower.Z N)) 0).obj (ModuleCat.of (AstraPower.Z N) (AstraPower.Z N)) :=
    (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso (ModuleCat.{1} (AstraPower.Z N)) b).app (D((b)^*[(ModuleCat.{1} (AstraPower.Z N))]).obj K) ≪≫
      G'.mapIso (D((b)^*[(ModuleCat.{1} (AstraPower.Z N))]).mapIso e ≪≫ pullConstantSingle N b ≪≫
        (shiftFunctorZero _ ℤ).symm.app _) ≪≫ ptGlobal N k 0
  obtain ⟨h₀,h₂,hv⟩ := lineH N k hn
  have cs (n : ℤ) : Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) n).obj T.obj₂) =
      Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) n).obj (G.obj (wave3ConstAt X N))) :=
    Nat.card_congr ((forget (ModuleCat.{1} (AstraPower.Z N))).mapIso (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) n).mapIso (G.mapIso e))).toEquiv
  obtain ⟨u⟩ := topOfSplit N T ht (gouGuard_GWXAllPowers_wave3_restriction_has_section (ModuleCat.{1} (AstraPower.Z N)) p b (wave3ConstAt S N))
    ((cs 0).trans h₀) ⟨((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) 2).mapIso (G.mapIso e) ≪≫ h₂.some⟩
    (fun n h h' => IsZero.of_iso (hv n h h') (((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z N))) n).mapIso (G.mapIso e))) ez
  let v : D((j)^*[(ModuleCat.{1} (AstraPower.Z N))]).obj K ≅ (fun x => 𝟙_ (DerivedCategoryModule (AstraPower.Z N) x)) Y :=
    D((j)^*[(ModuleCat.{1} (AstraPower.Z N))]).mapIso e ≪≫ pullConstantSingle N j ≪≫ (uSingle N Y).symm
  exact ⟨G.mapIso (D((j)_!open[(ModuleCat.{1} (AstraPower.Z N))]).mapIso v.symm) ≪≫ u⟩

set_option maxHeartbeats 1900000 in
theorem linePush (hn : (N:k) ≠ 0) :
    Nonempty (R(aC k (Fin 1))_![(ModuleCat.{1} (AstraPower.Z N))].obj ((fun x => 𝟙_ (DerivedCategoryModule (AstraPower.Z N) x)) (aff k (Fin 1))) ≅
      ((fun x => 𝟙_ (DerivedCategoryModule (AstraPower.Z N) x)) (Spec (.of k)))⟦(-2:ℤ)⟧) := by
  let S := Spec (.of k)
  let X := ProjectiveLine S
  let p := X ↘ S
  let j := (chartIso k).hom ≫ ProjectiveLine.affineChart S
  have hj : j ≫ p = aC k (Fin 1) := by
    unfold j p X
    rw [Category.assoc, ProjectiveLine.affineChart_over,chartOver]
  have hr : Set.range (ProjectiveLine.infinity S).base = (Set.range j.base)ᶜ := by
    rw [ProjectiveLine.range_infinity]
    change (Set.range (ProjectiveLine.affineChart S).base)ᶜ =
      (Set.range ((ProjectiveLine.affineChart S).base ∘ (chartIso k).hom.base))ᶜ
    rw [Set.range_comp, Set.range_eq_univ.mpr (show Function.Surjective (chartIso k).hom.base from
      fun x => ⟨(chartIso k).inv.base x,by
        change ((chartIso k).inv ≫ (chartIso k).hom).base x = x
        rw [Iso.inv_hom_id]; rfl⟩),Set.image_univ]
  let c : Compactification (aC k (Fin 1)) := ⟨X,p,j,hj.symm,inferInstance,inferInstance⟩
  let G := rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z N)) S
  have : G.IsEquivalence := isEquivalence_rightDerivedGlobalSections_of_isSepClosed
  obtain ⟨e⟩ := compactChart N k hn j hr
  let v := (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso (ModuleCat.{1} (AstraPower.Z N)) p).app
    (D((j)_!open[(ModuleCat.{1} (AstraPower.Z N))]).obj ((fun x => 𝟙_ (DerivedCategoryModule (AstraPower.Z N) x)) (aff k (Fin 1))))
  let u := G.preimageIso (v ≪≫ e ≪≫ (ptGlobal N k 2).symm)
  exact ⟨((rightDerivedLowerShriekIso (AstraPower.Z N) c).app _).symm ≪≫ u ≪≫
    (shiftFunctor _ (-2:ℤ)).mapIso (uSingle N S).symm⟩


end
end GWXLine


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmTotal
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXDiagAffine
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite AstraOdd GouGWXOnePointSheafComplex MvPolynomial
namespace AstraOrient
noncomputable section

variable {k T : Type} [Field k] [CommRing T] {n : ℕ}
variable (Λ : Type 1) [CommRing Λ] [Finite Λ]

set_option maxHeartbeats 1200000 in
theorem trSupportAll {X Y : Scheme} (p q : X ⟶ Y) (b c : Y ⟶ X)
    [HasCompactification p] [HasCompactification q] [IsFinite b] [IsFinite c]
    (t u : ℤ) (hp : p = q) (hb : b = c) (ht : t = u) (h : Supports Λ p b t) :
    Supports Λ q c u := by subst q; subst c; subst u; exact h
set_option maxHeartbeats 1200000 in
theorem graphAllZero (v : Fin 0 → T) : Supports Λ (base T 0) (sec v) (2*(0:ℤ)) := by
  have e : sec v ≫ base T 0 = 𝟙 _ := by
    rw [sec,base,← sm_comp,show (eval v).comp C = RingHom.id _ from (by ext; simp)]
    exact Spec.map_id _
  have : IsIso (base T 0) := by
    refine ⟨sec v,?_,e⟩
    rw [sec,base,← sm_comp,show C.comp (eval v) = RingHom.id _ from (by
      apply MvPolynomial.ringHom_ext
      · intro x; simp
      · intro i; exact Fin.elim0 i)]
    exact Spec.map_id _
  have h : Supports Λ (𝟙 (sp T)) (𝟙 _) (2*(0:ℤ)) := by
    rw [mul_zero]
    let i := (sing Λ (sp T)).mapIso ((lowerStarId (ModuleCat.{1} Λ) (sp T)).app (𝟙_ _)) ≪≫
      (shiftFunctorZero _ ℤ).symm.app _
    exact ⟨i.hom, inferInstance⟩
  have hp : IsPullback (base T 0) (base T 0) (𝟙 _) (𝟙 _) := IsPullback.of_horiz_isIso ⟨rfl⟩
  have hb : IsPullback (𝟙 _) (sec v) (𝟙 _) (base T 0) :=
    IsPullback.of_horiz_isIso ⟨by rw [e,Category.comp_id]⟩
  exact pull Λ hp hb h
variable [IsAlgClosed k]
set_option maxHeartbeats 1200000 in
theorem graphAll (σ : k →+* T) (hline : Supports Λ (aC k (Fin 1)) (AstraOdd.b0 k) 2) (n : ℕ) (v : Fin n → T) :
    Supports Λ (base T n) (sec v) (2*(n:ℤ)) := by
  induction n with
  | zero => exact graphAllZero Λ v
  | succ n ih =>
    let a := v 0
    have h : IsPullback (sm (coord n σ a)) (sm (rest T n)) (aC k (Fin 1))
        (sm ((C : T →+* P T n).comp σ)) := by
      apply isPullback_SpecMap_of_isPushout
      exact (headPush σ a).flip
    have : IsFinite (sm (headEval n a)) := MorphismProperty.of_isPullback (headSquare σ a) inferInstance
    have : LocallyOfFiniteType (sm (rest T n) ≫ base T n) := by rw [restBase]; infer_instance
    have : LocallyOfFiniteType (sm (rest T n)) := locallyOfFiniteType_of_comp _ (base T n)
    have : HasCompactification (sm (rest T n)) := HasCompactification.of_isQuasiAffine _
    have : HasCompactification (sm (rest T n) ≫ base T n) := by rw [restBase]; infer_instance
    have ht := pull Λ h (headSquare σ a) (n:=2) hline
    have hw := tower Λ (head_retract a) ht (ih (fun i => v i.succ))
    exact trSupportAll Λ _ _ _ _ _ _ restBase (secSteps v) (by omega) hw


set_option maxHeartbeats 1200000 in
lemma retractSec (v : Fin n → T) : sec v ≫ base T n = 𝟙 _ := by
  rw [sec,base,← sm_comp,show (eval v).comp C = RingHom.id _ from (by ext; simp)]
  exact Spec.map_id _


set_option maxHeartbeats 1200000 in
theorem affinePurity (k : Type) [Field k] [IsAlgClosed k]
    (hline : Supports Λ (aC k (Fin 1)) (AstraOdd.b0 k) 2) (n : ℕ) :
    Nonempty ((rightDerivedUpperShriek Λ (aC k (Fin n))).obj
      (𝟙_ (DerivedCategoryModule Λ (sp k))) ≅
      (𝟙_ (DerivedCategoryModule Λ (aff k (Fin n))))⟦2*(n:ℤ)⟧) := by
  let σ : k →+* P k n := C
  let x := sm (MvPolynomial.map σ (σ:=Fin n))
  let v : Fin n → P k n := fun i => X i
  have sq : IsPullback (base (P k n) n) x (aC k (Fin n)) (aC k (Fin n)) := by
    apply isPullback_SpecMap_of_isPushout
    exact basePush σ n
  have hb : sec v ≫ x = 𝟙 _ := by
    change sm (eval v) ≫ sm (MvPolynomial.map σ) = 𝟙 _
    rw [← sm_comp,show (eval v).comp (MvPolynomial.map σ) = RingHom.id _ from (by
      apply MvPolynomial.ringHom_ext <;> intro a <;> simp [v,σ])]
    exact Spec.map_id _
  have := ftC k (Fin n)
  have : LocallyOfFiniteType (x ≫ aC k (Fin n)) := by rw [← sq.w];infer_instance
  have : LocallyOfFiniteType x := locallyOfFiniteType_of_comp _ (aC k (Fin n))
  have : HasCompactification x := HasCompactification.of_isQuasiAffine _
  have : HasCompactification (x ≫ aC k (Fin n)) := HasCompactification.of_isQuasiAffine _
  let v₀ := fun _ : Fin n => (0:k)
  exact orientPurity Λ sq.flip (retractSec v₀) (graphAll Λ (RingHom.id k) hline n v₀)
    (retractSec v) hb (graphAll Λ σ hline n v)

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXDiagEtale
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section


variable (R : Type 1) [CommRing R] [Finite R] {X Y W : Scheme.{0}}



set_option maxHeartbeats 1500000 in
theorem orientedComp {p : X ⟶ Y} {j : W ⟶ X} [HasCompactification p]
    [HasCompactification j] [HasCompactification (j ≫ p)]
    (adj : R(j)_![(ModuleCat.{1} R)] ⊣ D((j)^*[(ModuleCat.{1} R)])) {t : ℤ}
    (e : Nonempty ((rightDerivedUpperShriek R p).obj ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧)) :
    Nonempty ((rightDerivedUpperShriek R (j ≫ p)).obj ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) W)⟦t⟧) := by
  let f := (nonempty_iso_rightDerivedLowerShriek_comp R j p).some
  let a := (adj.comp (rightDerivedUpperShriekAdjunction R p)).ofNatIsoLeft f.symm
  let b := (rightDerivedUpperShriekAdjunction R (j ≫ p)).rightAdjointUniq a
  let c := D((j)^*[(ModuleCat.{1} R)])
  let v := (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} R) j).symm.app ((fun x => 𝟙_ (DerivedCategoryModule R x)) X) ≪≫
    leftDerivedUpperStarUnitIso (ModuleCat.{1} R) j
  exact ⟨b.app ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y) ≪≫ c.mapIso e.some ≪≫ (c.commShiftIso t).app ((fun x => 𝟙_ (DerivedCategoryModule R x)) X) ≪≫
     (shiftFunctor _ t).mapIso v⟩

set_option maxHeartbeats 1500000 in
theorem orientedOpen (j : W ⟶ X) [IsOpenImmersion j] [QuasiCompact j] {p : X ⟶ Y}
    [HasCompactification p] [HasCompactification (j ≫ p)] {t : ℤ}
    (e : Nonempty ((rightDerivedUpperShriek R p).obj ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧)) :
    Nonempty ((rightDerivedUpperShriek R (j ≫ p)).obj ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) W)⟦t⟧) := by
  let c : Compactification j := ⟨X,𝟙 _,j,(Category.comp_id j).symm,inferInstance,inferInstance⟩
  have : HasCompactification j := ⟨⟨c⟩⟩
  let a : R(j)_![(ModuleCat.{1} R)] ≅ D((j)_!open[(ModuleCat.{1} R)]) :=
    (rightDerivedLowerShriekIso R c).symm ≪≫
      Functor.isoWhiskerLeft _ (rightDerivedLowerStarIdIso R X) ≪≫ Functor.rightUnitor _
  exact orientedComp R
    ((openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{1} R) j).mapDerivedCategoryAdjunction.ofNatIsoLeft a.symm) e

set_option maxHeartbeats 1500000 in
theorem orientedFinite (j : W ⟶ X) [IsFinite j] [Etale j] {p : X ⟶ Y}
    [HasCompactification p] [HasCompactification (j ≫ p)] {t : ℤ}
    (e : Nonempty ((rightDerivedUpperShriek R p).obj ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧)) :
    Nonempty ((rightDerivedUpperShriek R (j ≫ p)).obj ((fun x => 𝟙_ (DerivedCategoryModule R x)) Y) ≅ ((fun x => 𝟙_ (DerivedCategoryModule R x)) W)⟦t⟧) := by
  let a := rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{1} R) j ≪≫
    rightDerivedFunctorLowerStarIsoMapDerivedCategory (ModuleCat.{1} R) j
  exact orientedComp R
    ((lowerStarUpperStarAdjunctionOfIsFinite (ModuleCat.{1} R) j).mapDerivedCategoryAdjunction.ofNatIsoLeft a.symm) e



end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXAllPowers
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraOrient AstraOdd AstraPower
namespace GWXLine
noncomputable section



variable (k : Type) [Field k] [IsAlgClosed k] (hn : (2:k) ≠ 0) (m : ℕ)
include hn
set_option maxHeartbeats 1400000 in
theorem classAll :
    Supports (R m) (aC k (Fin 1)) (b0 k) 2 := by
  let S := Spec (.of k)
  let p := ProjectiveLine S ↘ S
  have hb : (b0 k ≫ j1 k) ≫ p = 𝟙 _ := by rw [point_over]; exact ProjectiveLine.infinity_over
  have : IsClosedImmersion ((b0 k ≫ j1 k) ≫ p) := by rw [hb]; infer_instance
  have : IsClosedImmersion (b0 k ≫ j1 k) := .of_comp _ p
  have : IsIso ((b0 k ≫ j1 k) ≫ p) := by rw [hb]; infer_instance
  have hN : ((2^(m+1) : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact pow_ne_zero _ hn
  exact openSupport (R m) p (j0 k) (j1 k) (b0 k) _ (j1_over k).symm (chartRange k)
    (linePush (2^(m+1)) k hN)

set_option maxHeartbeats 1400000 in
theorem affineOpenAndCover (n : ℕ) {Y X : Scheme} (j : Y ⟶ aff k (Fin n))
    [IsOpenImmersion j] [QuasiCompact j] (t : X ⟶ Y) [IsFinite t] [Etale t]
    [HasCompactification (j ≫ aC k (Fin n))]
    [HasCompactification (t ≫ j ≫ aC k (Fin n))] :
    Nonempty ((rightDerivedUpperShriek (R m) (j ≫ aC k (Fin n))).obj
      (constantComplex (R m) (Spec (.of k))) ≅ (constantComplex (R m) Y)⟦2*(n:ℤ)⟧) ∧
    Nonempty ((rightDerivedUpperShriek (R m) (t ≫ j ≫ aC k (Fin n))).obj
      (constantComplex (R m) (Spec (.of k))) ≅ (constantComplex (R m) X)⟦2*(n:ℤ)⟧) := by
  have u := orientedOpen (R m) j (affinePurity (R m) k (classAll k hn m) n)
  exact ⟨u, orientedFinite (R m) t u⟩

end
end GWXLine

end
end

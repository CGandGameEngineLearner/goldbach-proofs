import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraJacScheme
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticTransport
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperJac
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientVanishing
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.AffineDirectImageVanishing
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.OpenImmersionLowerShriekLowerStarExchange
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCleanMate
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClosedSES
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberGeo
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DenseCompactification
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.FieldBaseChangeDimension
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeStockHyperUniversal
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFullCleanDerived
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSlicePurity
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGWXBudget
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiniteOpen
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElimPoly
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCubicBound
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPencilSpace
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceResidual
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXCanonical
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.OpenImmersion
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.GlobalSections
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.NumberTheory.Padics.Complex

private noncomputable abbrev gouGuard_GWXMain_map_ne_zero := @map_ne_zero

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperCompact
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AstraPencil AstraElim
namespace AstraHyper
noncomputable section


variable {k : Type} [Field k] {n : ℕ}
set_option maxHeartbeats 1200000 in
abbrev Ambient (k : Type) [Field k] (n : ℕ) := AstraQuarticPencil.P k n
set_option maxHeartbeats 1200000 in
abbrev std (k : Type) [Field k] (n : ℕ) : sp (MvPolynomial (Fin n) k) ⟶ Ambient k n :=
  sm (renameEquiv k (AstraQuarticPencil.omitZero n)).toRingHom ≫
    AstraQuarticPencil.chart k (none : Option (Fin n))
set_option maxHeartbeats 1200000 in
instance (k : Type) [Field k] (n : ℕ) : IsOpenImmersion (std k n) := by
  have : IsIso (sm (renameEquiv k (AstraQuarticPencil.omitZero n)).toRingHom) :=
    (Scheme.Spec.mapIso (renameEquiv k (AstraQuarticPencil.omitZero n)).toRingEquiv.toCommRingCatIso.op).isIso_hom
  exact IsOpenImmersion.comp _ _
set_option maxHeartbeats 1200000 in
lemma std_range (k : Type) [Field k] (n : ℕ) : (std k n).opensRange = AstraQuarticPencil.O₀ k n := by
  have : IsIso (sm (renameEquiv k (AstraQuarticPencil.omitZero n)).toRingHom) :=
    (Scheme.Spec.mapIso (renameEquiv k (AstraQuarticPencil.omitZero n)).toRingEquiv.toCommRingCatIso.op).isIso_hom
  exact (Scheme.Hom.opensRange_comp_of_isIso
    (sm (renameEquiv k (AstraQuarticPencil.omitZero n)).toRingHom)
    (AstraQuarticPencil.chart k (none : Option (Fin n)))).trans (AstraQuarticPencil.chartRange ..)
set_option maxHeartbeats 1200000 in
lemma std_over (k : Type) [Field k] (n : ℕ) :
    std k n ≫ AstraQuarticPencil.πP k n = sm C := by
  rw [std,Category.assoc,AstraQuarticPencil.πP,AstraQuarticPencil.over]
  change sm _ ≫ sm C = _
  rw [← sm_comp]
  exact congrArg sm (RingHom.ext fun c => (renameEquiv k (AstraQuarticPencil.omitZero n)).commutes c)
set_option maxHeartbeats 1200000 in
theorem closureChart {D A X : Scheme.{0}} (h : D ⟶ A) (a : A ⟶ X)
    [IsOpenImmersion a] [IsClosedImmersion h] [AlgebraicGeometry.IsReduced D] :
    ∃ (Y Z : Scheme) (i : Y ⟶ X) (v : D ⟶ Y) (b : Z ⟶ Y),
      IsClosedImmersion i ∧ IsOpenImmersion v ∧ IsClosedImmersion b ∧ AlgebraicGeometry.IsReduced Y ∧
      AlgebraicGeometry.IsReduced Z ∧ v ≫ i = h ≫ a ∧ DenseRange v ∧
      Set.range v = i ⁻¹' Set.range a ∧ Set.range b = (Set.range v)ᶜ := by
  let U : X.Opens := ⟨(closure (Set.range (h ≫ a)))ᶜ,isClosed_closure.isOpen_compl⟩
  obtain ⟨Y,i,hi,hY,hr⟩ := AstraQuarticPencil.closedModel U
  change Set.range i = (closure (Set.range (h ≫ a)))ᶜᶜ at hr
  rw [compl_compl] at hr
  have he : Set.range h = a ⁻¹' Set.range i := by
    rw [hr,a.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage a.continuous]
    change _ = closure (a ⁻¹' Set.range (a ∘ h))
    rw [Set.range_comp,Set.preimage_image_eq _ a.isOpenEmbedding.injective,h.isClosedEmbedding.isClosed_range.closure_eq]
  obtain ⟨v,hv,hvi,hvr⟩ := AstraQuarticPencil.liftChart i a h he
  obtain ⟨Z,b,hb,hZ,hbr⟩ := AstraQuarticPencil.closedModel v.opensRange
  refine ⟨Y,Z,i,v,b,hi,hv,hb,hY,hZ,hvi,?_,hvr,hbr⟩
  rw [denseRange_iff_closure_range,i.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
    ←Set.range_comp]
  change i ⁻¹' closure (Set.range (v ≫ i)) = _
  rw [hvi,←hr,Set.preimage_range]
set_option maxHeartbeats 1200000 in
theorem compact (p : MvPolynomial (Fin n) k) (hs : Smooth (hyp p)) :
    ∃ (Y Z : Scheme) (i : Y ⟶ Ambient k n) (v : sp (S p) ⟶ Y) (b : Z ⟶ Y),
      IsClosedImmersion i ∧ IsOpenImmersion v ∧ IsClosedImmersion b ∧ AlgebraicGeometry.IsReduced Y ∧
      AlgebraicGeometry.IsReduced Z ∧ v ≫ i = closed p ≫ std k n ∧ DenseRange v ∧
      Set.range v = i ⁻¹' Set.range (std k n) ∧ Set.range b = (Set.range v)ᶜ := by
  change Smooth (sm (mk p) ≫ sm C) at hs
  rw [←sm_comp,sm,HasRingHomProperty.Spec_iff (P:=@Smooth),CommRingCat.hom_ofHom] at hs
  have : Algebra.Smooth k (AstraQuarticPencil.Coord p) :=
    RingHom.smooth_algebraMap.mp hs
  obtain ⟨_,hr,_⟩ := AstraQuarticPencil.nice_eqn p
  exact closureChart (closed p) (std k n)

end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG10Cut
section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial AstraElim AstraPencil
namespace AstraHyper
noncomputable section


noncomputable local instance instAstraG10CutGradedAlgebra (σg Rg : Type*) [CommSemiring Rg] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σg Rg) :=
  MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1800000 in
lemma ocRange (k : Type) [Field k] : Set.range (AstraOdd.jA k).base = (oc k).carrier := by
  ext x
  obtain ⟨y,rfl⟩ := (AstraOdd.base1 k).homeomorph.surjective x
  change AstraOdd.base1 k y ∈ Set.range (AstraOdd.base1 k ∘ AstraOdd.jG k) ↔ AstraOdd.base1 k y ∈ oc k
  rw [Set.range_comp]
  change y ∈ AstraOdd.base1 k ⁻¹' (AstraOdd.base1 k '' Set.range (AstraOdd.jG k)) ↔ _
  have hinj : Function.Injective (AstraOdd.base1 k) := (AstraOdd.base1 k).homeomorph.injective
  rw [Set.preimage_image_eq _ hinj]
  change y ∈ Set.range (PrimeSpectrum.comap (algebraMap (Polynomial k) (AstraOdd.Gm k))) ↔
    AstraOdd.oneEq k (X 0) ∉ (y : PrimeSpectrum (Polynomial k)).asIdeal
  rw [PrimeSpectrum.localization_away_comap_range _ (Polynomial.X : Polynomial k)]
  simp [AstraOdd.oneEq,uniqueAlgEquiv]
  exact not_congr ((PrimeSpectrum.mem_zeroLocus (y : PrimeSpectrum (Polynomial k)) {(Polynomial.X : Polynomial k)}).trans Set.singleton_subset_iff)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}
  (p : MvPolynomial (Fin (m+1)) k) (u : Option (Fin (m+1)) → K)
set_option maxHeartbeats 1800000 in
lemma stdMap (a : k →+* K) (n : ℕ) : std K n ≫ pmap a _ = sm (map a) ≫ std k n := by
  rw [std,std,Category.assoc,chartComp,←Category.assoc]
  conv_rhs => rw [← Category.assoc]
  rw [←sm_comp,←sm_comp]
  congr 2
  apply MvPolynomial.ringHom_ext
  · intro x; simp
  · intro i; simp

set_option maxHeartbeats 1800000 in
lemma stdEquation :
    renameEquiv K (AstraQuarticPencil.omitZero (m+1)) (dehomogenizeX K none (lin u)) = ℓ u := by
  rw [lin,Fintype.sum_option,map_add,map_mul,map_sum,map_add,map_sum,ℓ]
  congr 1
  · simp [dehomogenizeX]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,dehomogenizeX_X_of_ne K none (show some i ≠ none by simp),
    renameEquiv_apply, map_mul,rename_X]
  simp [dehomogenizeX,AstraQuarticPencil.omitZero]
set_option maxHeartbeats 1800000 in
theorem stdCut {Y' : Scheme} (b : Y' ⟶ D (Option (Fin (m+1))) K)
    (v : sp (AstraPencil.S (pK (K:=K) p)) ⟶ Y')
    (e : v ≫ b = closed (pK p) ≫ std K (m+1))
    (x : sp (AstraPencil.S (pK (K:=K) p))) :
    v x ∈ patch u b ↔ (sm (ψ p u)) x ∈ Set.range (AstraOdd.jA K).base := by
  rw [ocRange]
  change x ∈ v ⁻¹ᵁ (b ⁻¹ᵁ Proj.basicOpen _ (lin u)) ↔ x ∈ sm (ψ p u) ⁻¹ᵁ oc K
  rw [←Scheme.Hom.comp_preimage,e,Scheme.Hom.comp_preimage,std,Scheme.Hom.comp_preimage,
    AstraQuarticPencil.pre K none (lin u) (homog u) one_pos]
  let P : PrimeSpectrum (AstraPencil.S (pK (K:=K) p)) := x
  change AstraPencil.mk (pK p) (renameEquiv K (AstraQuarticPencil.omitZero (m+1)) (dehomogenizeX K none (lin u))) ∉ P.asIdeal ↔ ψ p u (X 0) ∉ P.asIdeal
  rw [stdEquation,ψ,eval₂Hom_X']

end
end AstraHyper
end



end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCleanUpper
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraClean
noncomputable section




variable {k : Type} [Field k] [IsAlgClosed k] {X Y V U : Scheme}
    {f : X ⟶ Y} {j : V ⟶ Y} {j' : U ⟶ X} {g : U ⟶ V}
    [IsOpenImmersion j] [IsOpenImmersion j']
    (hsq : IsPullback g j' j f)
    (y : Y ⟶ Spec (.of k)) [IsProper y] (x : V ⟶ Spec (.of k))
    [HasCompactification x] [QuasiCompact x] (hx : x = j ≫ y)
    [IsAffine X] [LocallyOfFiniteType (f ≫ y)] {n : ℕ}
    (hd : topologicalKrullDim X ≤ (n : WithBot ℕ∞))
include hd hx in
set_option maxHeartbeats 1800000 in
theorem upper
    (h : IsIso ((openImmersionLowerShriekLowerStarExchange (ModuleCat.{1} (AstraPower.R 0)) hsq).app ((sing (AstraPower.R 0) U).obj (𝟙_ _))))
    (q : ℤ) (hq : (n:ℤ) < q) :
    IsZero ((DerivedCategory.homologyFunctor _ q).obj
      (R(x)_![(ModuleCat.{1} (AstraPower.R 0))].obj (R((g)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) U).obj (𝟙_ _))))) := by
  let c : Compactification x := ⟨Y,y,j,hx,inferInstance,inferInstance⟩
  let M := (j')_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)
  let z := (sing (AstraPower.R 0) U).obj (𝟙_ _)
  let e : R(x)_![(ModuleCat.{1} (AstraPower.R 0))].obj (R((g)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj z) ≅ R((f ≫ y)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) X).obj M) :=
    ((rightDerivedLowerShriekIso (AstraPower.R 0) c).app _).symm ≪≫
      R((y)_*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso (asIso ((openImmersionLowerShriekLowerStarExchange (ModuleCat.{1} (AstraPower.R 0)) hsq).app z)) ≪≫
      (rightDerivedLowerStarComp (ModuleCat.{1} (AstraPower.R 0)) f y).app _ ≪≫
      R((f ≫ y)_*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso (((j')_!open[(ModuleCat.{1} (AstraPower.R 0))].mapDerivedCategorySingleFunctor 0).app (𝟙_ _))
  exact IsZero.of_iso (hasUniformDirectImageVanishingLE_of_isAffineHom (AstraPower.R 0) (f ≫ y) (f ≫ y) n hd M q hq)
    ((DerivedCategory.homologyFunctor _ q).mapIso
      (e ≪≫ ((f ≫ y)_*[(ModuleCat.{1} (AstraPower.R 0))].rightDerivedFunctorPlusCompatibility.app
        ((DerivedCategory.Plus.singleFunctor _ 0).obj M)).symm))

end
end AstraClean


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCleanUnit
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraClean
noncomputable section



variable {X Y X' Y' U : Scheme} {b' : X' ⟶ X} {b : Y' ⟶ Y}
    [IsClosedImmersion b'] [IsClosedImmersion b]
    {f : X ⟶ Y} {f' : X' ⟶ Y'}
set_option maxHeartbeats 1800000 in
lemma closedCounit (b : Y' ⟶ Y) [IsClosedImmersion b] :
    IsIso (derivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) b).counit := by
  have : ((b)_*[(ModuleCat.{1} (AstraPower.R 0))]).PreservesKInjectiveComplexes :=
    (Etale.upperStarLowerStarAdjunction _ b).preservesKInjectiveComplexes
  exact (derivedUpperStarLowerStarAdjunction _ b).counit_isIso_of_R_fully_faithful
set_option maxHeartbeats 1800000 in
lemma cleanUnit (sq : IsPullback b' f' f b)
    (h : IsIso ((derivedBaseChangeMap (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).app ((sing (AstraPower.R 0) X).obj (𝟙_ _))))
    (hw : IsIso (L((b')^*[(ModuleCat.{1} (AstraPower.R 0))]).map ((sing (AstraPower.R 0) X).map (Functor.LaxMonoidal.ε (b')_*[(ModuleCat.{1} (AstraPower.R 0))])))) :
    IsIso (L((b)^*[(ModuleCat.{1} (AstraPower.R 0))]).map (R((f)_*[(ModuleCat.{1} (AstraPower.R 0))]).map ((sing (AstraPower.R 0) X).map (Functor.LaxMonoidal.ε (b')_*[(ModuleCat.{1} (AstraPower.R 0))])))) := by
  have := closedCounit b
  have := closedCounit b'
  let i : (sing (AstraPower.R 0) X).obj ((b')_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)) ≅ R((b')_*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) X').obj (𝟙_ _)) :=
    ((((b')_*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategorySingleFunctor 0).app _).symm ≪≫
      ((rightDerivedFunctorLowerStarIsoMapDerivedCategory (ModuleCat.{1} (AstraPower.R 0)) b').app _).symm
  exact onUnitIso (derivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) f)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) f')
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) b)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) b')
    (TwoSquare.mk _ _ _ _ (derivedSquareUpperStarIso (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).hom)
    _ i h hw

end
end AstraClean


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCleanZero
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraClean
noncomputable section



variable {X Y X' Y' U : Scheme} {b' : X' ⟶ X} {b : Y' ⟶ Y}
    [IsClosedImmersion b'] [IsClosedImmersion b]
    {f : X ⟶ Y} {f' : X' ⟶ Y'}

noncomputable local instance fstarShift {Y Z : Scheme} (a : Z ⟶ Y) : (R((a)_*[(ModuleCat.{1} (AstraPower.R 0))])).CommShift ℤ :=
  (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) a).rightAdjointCommShift ℤ
local instance fstarTri {Y Z : Scheme} (a : Z ⟶ Y) : (R((a)_*[(ModuleCat.{1} (AstraPower.R 0))])).IsTriangulated :=
  have := (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) a).commShift_of_leftAdjoint ℤ
  (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) a).isTriangulated_rightAdjoint
set_option maxHeartbeats 1800000 in
lemma cleanZero (sq : IsPullback b' f' f b)
    (h : IsIso ((derivedBaseChangeMap (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).app ((sing (AstraPower.R 0) X).obj (𝟙_ _))))
    (j : U ⟶ X) [IsOpenImmersion j] (hr : Set.range b'.base = (Set.range j.base)ᶜ) :
    IsZero (D((b)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj (R((f)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (D((j)_!open[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) U).obj (𝟙_ _))))) := by
  let d := Functor.LaxMonoidal.ε (b')_*[(ModuleCat.{1} (AstraPower.R 0))]
  have : Epi d := closedEpi b' (AstraPower.R 0)
  let sc := ShortComplex.mk (kernel.ι d) d (kernel.condition d)
  have ses : sc.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel sc (kernelIsKernel d)) inferInstance inferInstance
  have r : Set.range j.base = Set.range (complement b').ι.base := by
    rw [Scheme.Opens.range_ι]
    change _ = (Set.range b'.base)ᶜ
    rw [hr,compl_compl]
  let i : D((j)_!open[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) U).obj (𝟙_ _)) ≅ (sing (AstraPower.R 0) X).obj (kernel d) :=
    (((j)_!open[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategorySingleFunctor 0).app (𝟙_ _) ≪≫ (sing (AstraPower.R 0) X).mapIso (kernelJ b' (AstraPower.R 0) j r).symm
  have hw : IsIso (L((b')^*[(ModuleCat.{1} (AstraPower.R 0))]).map ((sing (AstraPower.R 0) X).map d)) := by
    rw [NatIso.isIso_map_iff (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} (AstraPower.R 0)) b')]
    have ht := (D((b')^*[(ModuleCat.{1} (AstraPower.R 0))])).map_distinguished _ ses.singleTriangle_distinguished
    apply (Triangle.isZero₁_iff_isIso₂ _ ht).mp
    exact (isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range (ModuleCat.{1} (AstraPower.R 0)) j
      b' (by rw [hr]; exact disjoint_compl_left) ((sing (AstraPower.R 0) U).obj (𝟙_ _))).of_iso
        (D((b')^*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso i.symm)
  let F := R((f)_*[(ModuleCat.{1} (AstraPower.R 0))]) ⋙ D((b)^*[(ModuleCat.{1} (AstraPower.R 0))])
  have ht := F.map_distinguished _ ses.singleTriangle_distinguished
  refine IsZero.of_iso ((Triangle.isZero₁_iff_isIso₂ _ ht).mpr ?_) (F.mapIso i)
  have hr' := cleanUnit sq h hw
  rw [NatIso.isIso_map_iff (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} (AstraPower.R 0)) b)] at hr'
  exact hr'

end
end AstraClean
namespace AstraClean
noncomputable section



variable {X Y X' Y' U : Scheme} {b' : X' ⟶ X} {b : Y' ⟶ Y}
    [IsClosedImmersion b'] [IsClosedImmersion b]
    {f : X ⟶ Y} {f' : X' ⟶ Y'}

set_option maxHeartbeats 1800000 in
theorem exchange {V : Scheme} {j : V ⟶ Y} {j' : U ⟶ X} {g : U ⟶ V}
    [IsOpenImmersion j] [IsOpenImmersion j']
    (hsq : IsPullback g j' j f)
    (sq : IsPullback b' f' f b)
    (hr : Set.range b.base = (Set.range j.base)ᶜ)
    (hr' : Set.range b'.base = (Set.range j'.base)ᶜ)
    (h : IsIso ((derivedBaseChangeMap (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).app ((sing (AstraPower.R 0) X).obj (𝟙_ _)))) :
    IsIso ((openImmersionLowerShriekLowerStarExchange (ModuleCat.{1} (AstraPower.R 0)) hsq).app ((sing (AstraPower.R 0) U).obj (𝟙_ _))) := by
  apply isIso_of_isIso_mapDerivedCategoryUpperStar_map _ j b hr
  · exact isIso_map_mateEquiv_app_of_isIso (mapDerivedUpperStarLowerStarAdjunction _ g)
      (mapDerivedUpperStarLowerStarAdjunction _ f)
      (derivedOpenImmersionLowerShriekUpperStarAdjunction _ j)
      (derivedOpenImmersionLowerShriekUpperStarAdjunction _ j')
      (TwoSquare.mk _ _ _ _ (mapDerivedCategoryOpenImmersionLowerShriekBaseChangeIso _ hsq).inv)
      ((sing (AstraPower.R 0) U).obj (𝟙_ _))
  · exact isIso_of_source_target_iso_zero _
      (isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range _ j
        b (by rw [hr]; exact disjoint_compl_left) _).isoZero (cleanZero sq h j' hr').isoZero

end
end AstraClean

namespace AstraClean
noncomputable section




universe gouIAstraCleanZero0u gouIAstraCleanZero0v
noncomputable local instance (coeff : Type gouIAstraCleanZero0v) [Category.{gouIAstraCleanZero0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraCleanZero0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraCleanZero0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance (coeff : Type gouIAstraCleanZero0v) [Category.{gouIAstraCleanZero0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraCleanZero0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraCleanZero0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).IsTriangulated :=
  astraRShriekTriangulated coeff fg
open AstraK2
variable {k : Type} [Field k] [IsAlgClosed k] {V D : Scheme}
    (x : V ⟶ Spec (.of k)) [HasCompactification x] [QuasiCompact x]
    (b : D ⟶ V) [IsFinite b] (p : D ⟶ Spec (.of k)) [HasCompactification p]
    (hp : b ≫ x = p)
    (T : Triangle (DerivedCategory (Sheaf V.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))) (ht : T ∈ distTriang _)
    (i : T.obj₁ ≅ ((sing (AstraPower.R 0) V).obj ((b)_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)))⟦(-2:ℤ)⟧)
    (j : T.obj₂ ≅ (sing (AstraPower.R 0) V).obj (𝟙_ _))
include hp ht i j in
set_option maxHeartbeats 1800000 in
theorem cardOfSlice (q : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor _ q).obj (R(x)_![(ModuleCat.{1} (AstraPower.R 0))].obj T.obj₃)))
    (hfin : Finite (geoTwo k p (q-2) (𝟙_ _))) :
    Nat.card (geoTwo k x q (𝟙_ _)) ≤ Nat.card (geoTwo k p (q-2) (𝟙_ _)) := by
  subst p
  let J := (Spec (.of k)).smallEtaleTopology
  let E := (constantSheaf J (ModuleCat.{1} (AstraPower.R 0))).asEquivalence
  let G := Sheaf.Γ J (ModuleCat.{1} (AstraPower.R 0))
  have : PreservesFiniteColimits G := preservesFiniteColimits_of_natIso
    (E.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (ModuleCat.{1} (AstraPower.R 0))))
  let H := DerivedCategory.homologyFunctor (Sheaf J (ModuleCat.{1} (AstraPower.R 0))) q
  let F := R(x)_![(ModuleCat.{1} (AstraPower.R 0))]
  let T' := F.mapTriangle.obj T
  have ht' := F.map_distinguished _ ht
  have ep : Epi (H.map T'.mor₁) :=
    (DerivedCategory.HomologySequence.exact₂ _ ht' q).epi_f (h.eq_of_tgt _ _)
  obtain ⟨e⟩ := finTotal (AstraPower.R 0) b x (𝟙_ _)
  let u : H.obj T'.obj₁ ≅ (astraH (ModuleCat.{1} (AstraPower.R 0)) (b ≫ x) (q-2)).obj (𝟙_ _) :=
    H.mapIso (F.mapIso i ≪≫ (F.commShiftIso (-2:ℤ)).app _) ≪≫
      ((DerivedCategory.homologyFunctor (Sheaf J (ModuleCat.{1} (AstraPower.R 0))) 0).shiftIso (-2:ℤ) q (q-2) (by omega)).app _ ≪≫
      (DerivedCategory.homologyFunctor _ (q-2)).mapIso e.symm
  let v : H.obj T'.obj₂ ≅ (astraH (ModuleCat.{1} (AstraPower.R 0)) x q).obj (𝟙_ _) := H.mapIso (F.mapIso j)
  let f := G.map (u.inv ≫ H.map T'.mor₁ ≫ v.hom)
  have hs := (ModuleCat.epi_iff_surjective f).mp (by unfold f; infer_instance)
  exact Nat.card_le_card_of_surjective f hs

end
end AstraClean



end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraUpperExchange
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraK2
namespace AstraClean
noncomputable section



variable {k : Type} [Field k] [IsAlgClosed k] {X Y V U X' Y' D : Scheme}
    {f : X ⟶ Y} {j : V ⟶ Y} {j' : U ⟶ X} {g : U ⟶ V}
    [IsOpenImmersion j] [IsOpenImmersion j']
    {b' : X' ⟶ X} {b : Y' ⟶ Y}
    [IsClosedImmersion b'] [IsClosedImmersion b]
    {f' : X' ⟶ Y'} (hsq : IsPullback g j' j f)
    (sq : IsPullback b' f' f b)
    (hr : Set.range b.base = (Set.range j.base)ᶜ)
    (hr' : Set.range b'.base = (Set.range j'.base)ᶜ)
    (h : IsIso ((derivedBaseChangeMap (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).app ((sing (AstraPower.R 0) X).obj (𝟙_ _))))
    (y : Y ⟶ Spec (.of k)) [IsProper y] (x : V ⟶ Spec (.of k))
    [HasCompactification x] [QuasiCompact x] (hx : x = j ≫ y)
    [IsAffine X] [LocallyOfFiniteType (f ≫ y)] {n : ℕ}
    (hd : topologicalKrullDim X ≤ (n : WithBot ℕ∞))
    (d : D ⟶ V) [IsFinite d] (p : D ⟶ Spec (.of k)) [HasCompactification p]
    (hp : d ≫ x = p)
    (T : Triangle (DerivedCategory (Sheaf V.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))) (ht : T ∈ distTriang _)
    (i : T.obj₁ ≅ ((sing (AstraPower.R 0) V).obj ((d)_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)))⟦(-2:ℤ)⟧)
    (l : T.obj₂ ≅ (sing (AstraPower.R 0) V).obj (𝟙_ _))
    (m : T.obj₃ ≅ R((g)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) U).obj (𝟙_ _)))
include hsq sq hr hr' h hx hd hp ht i l m in
set_option maxHeartbeats 1500000 in
theorem leOfBC (q : ℤ) (hq : (n:ℤ) < q) (hfin : Finite (geoTwo k p (q-2) (𝟙_ _))) :
    Nat.card (geoTwo k x q (𝟙_ _)) ≤ Nat.card (geoTwo k p (q-2) (𝟙_ _)) := by
  have ex := exchange hsq sq hr hr' h
  exact cardOfSlice x d p hp T ht i l q
    ((upper hsq y x hx hd ex q hq).of_iso
      ((DerivedCategory.homologyFunctor _ q).mapIso (R(x)_![(ModuleCat.{1} (AstraPower.R 0))].mapIso m))) hfin

end
end AstraClean

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSliceChange
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraElim MvPolynomial
namespace AstraPencil
noncomputable section



variable {k K : Type} [Field k] [Field K] {n : ℕ} (p : R k n) (φ : k →+* K)
set_option maxHeartbeats 1400000 in
abbrev changeMap := sm (base p φ (map φ p) rfl)
set_option maxHeartbeats 1400000 in
theorem changeSquare : IsPullback (changeMap p φ) (hyp (map φ p)) (hyp p) (sm φ) := by
  have t {L : Type} [Field L] (q : R L n) : hyp q = sm (a q) := by
    change sm (mk q) ≫ sm C = _
    rw [←sm_comp]
  rw [t,t]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ (push p φ (map φ p) rfl)).flip
set_option maxHeartbeats 1400000 in
theorem changeCard [IsAlgClosed k] [IsAlgClosed K] (i : ℤ) : size p i = size (map φ p) i := by
  have : PreservesFilteredColimitsOfSize.{0,0} (CategoryTheory.forget (ModuleCat.{1} (AstraPower.R 0))) :=
    preservesFilteredColimitsOfSize_shrink.{0,1,0,1} _
  obtain ⟨e⟩ := AstraDeform.fiberGeo (AstraPower.R 0) (changeSquare p φ) (𝟙_ _) i
  let J := (sp k).smallEtaleTopology
  let F := (astraH (ModuleCat.{1} (AstraPower.R 0)) (hyp p) i).obj (𝟙_ _)
  let Φ := pointSmallEtale (sm φ)
  let z : Sheaf J (ModuleCat.{1} (AstraPower.R 0)) ⥤ (ModuleCat.{1} (AstraPower.R 0)) := Φ.sheafFiber
  let a := constantSheafΓAdj J (ModuleCat.{1} (AstraPower.R 0))
  let g := Sheaf.Γ J (ModuleCat.{1} (AstraPower.R 0))
  have : IsIso (a.counit.app F) := by dsimp [a]; infer_instance
  let d := z.mapIso (asIso (a.counit.app F)).symm ≪≫ Φ.sheafFiberConstantSheafIso (g.obj F)
  exact Nat.card_congr ((d.symm ≪≫ e).toLinearEquiv.toEquiv.trans
    (unitFiber (k:=K) (changeMap p φ) (hyp (map φ p)) i))

end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperLocus
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AstraPencil AstraElim
namespace AstraHyper
noncomputable section


set_option maxHeartbeats 350000 in
theorem sq {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}
    (p : MvPolynomial (Fin (m+1)) k) (u : Option (Fin (m+1)) → K)
    (hu : AlgebraicIndependent k u) :
    IsPullback (hyp (q p u)) (sm (φ p u)) ((sm (Polynomial.evalRingHom (0:K)) ≫ sm (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom)) (sm (ψ p u)) := by
  have e : hyp (q p u) = sm (a (q p u)) := by
    change sm (mk (q p u)) ≫ sm C = _
    rw [←sm_comp]
  have e' : (sm (Polynomial.evalRingHom (0:K)) ≫ sm (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom) = sm (ζ K) := by

    rw [←sm_comp]
  rw [e,e']
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (pushSlice p u (hu.ne_zero _))

set_option maxHeartbeats 350000 in
lemma locusRange {X U Z : Scheme.{0}} (j : U ⟶ X) (h : X ⟶ Z)
    [IsOpenImmersion j] [LocallyOfFinitePresentation h] (hs : Smooth (j ≫ h)) :
    Set.range j ⊆ (h.smoothLocus : Set X) := by
  rintro _ ⟨y,rfl⟩
  change y ∈ j ⁻¹ᵁ h.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
  trivial
set_option maxHeartbeats 350000 in
lemma locusOpen {X Z : Scheme.{0}} (h : X ⟶ Z) [LocallyOfFinitePresentation h] :
    Smooth (h.smoothLocus.ι ≫ h) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_le_iff.mp (fun x _ => x.2)
variable {K σ : Type} [Field K] [Fintype σ]
  (f g : MvPolynomial σ K)

set_option maxHeartbeats 350000 in
instance : LocallyOfFinitePresentation (sm (pr f g)) := by
  rw [sm,HasRingHomProperty.Spec_iff (P:=@LocallyOfFinitePresentation),CommRingCat.hom_ofHom]
  exact fp f g
set_option maxHeartbeats 350000 in
lemma smoothAtMinor (i j : σ) (x : PrimeSpectrum (AstraQuarticPencil.Coord f))
    (hx : mD f g i j ∉ x.asIdeal) : x ∈ (sm (pr f g)).smoothLocus := by
  have : IsOpenImmersion (sm (ρ f g i j)) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R:=.of (AstraQuarticPencil.Coord f)) (mD f g i j)
  have h : Smooth (sm (ρ f g i j) ≫ sm (pr f g)) := by
    rw [← sm_comp,sm,HasRingHomProperty.Spec_iff (P:=@Smooth),CommRingCat.hom_ofHom]
    exact smoothL f g i j
  have hx' : x ∈ Set.range (sm (ρ f g i j)) := by
    change x ∈ Set.range (PrimeSpectrum.comap (ρ f g i j))
    rw [ρ,PrimeSpectrum.localization_away_comap_range (L f g i j) (mD f g i j)]
    exact hx
  exact locusRange _ _ h hx'


variable {k : Type} [Field k] [Algebra k K] {m : ℕ}
  (p : MvPolynomial (Fin (m+1)) k) (u : Option (Fin (m+1)) → K)
set_option maxHeartbeats 350000 in
theorem smoothOpen (hu : AlgebraicIndependent k u) (hs : Jac p) :
    ∃ U : (sp (S (pK (K:=K) p))).Opens, Set.range (sm (φ p u)).base ⊆ U ∧
       Smooth (U.ι ≫ sm (ψ p u)) := by
  change ∃ U : (sp (S (pK (K:=K) p))).Opens, Set.range (sm (φ p u)).base ⊆ U ∧
    Smooth (U.ι ≫ sm (pr (pK (K:=K) p) (ℓ u)))
  refine ⟨_,?_,locusOpen (sm (pr (pK p) (ℓ u)))⟩
  rintro _ ⟨x,rfl⟩
  let P : PrimeSpectrum (S (q p u)) := x
  obtain ⟨j,hj⟩ := avoid (q p u) (jac p u hs hu) P.asIdeal
  refine smoothAtMinor (pK p) (ℓ u) j.succ 0 (PrimeSpectrum.comap (φ p u) P) ?_
  have e : φ p u (mD (pK p) (ℓ u) j.succ 0) = mk (q p u) (AstraHyper.σ u (Δ (pK p) (ℓ u) j.succ 0)) := rfl
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, e]
  intro hh
  apply hj
  unfold q at hj ⊢
  rw [dchain u (pK p) (hu.ne_zero _) j,map_mul]
  exact Ideal.mul_mem_right _ _ hh

end
end AstraHyper

namespace AstraHyper
noncomputable section


variable {k K : Type} [Field k] [Field K] {n d : ℕ}
set_option maxHeartbeats 1200000 in
instance properAmb (k : Type) [Field k] (n : ℕ) : IsProper (AstraQuarticPencil.πP k n) :=
  inferInstanceAs (IsProper (Proj.projectiveSpaceOverAffineToSpec (AstraQuarticPencil.V n) k))
set_option maxHeartbeats 1200000 in
theorem dimClosed (p : MvPolynomial (Fin n) k) (hs : SmoothOfRelativeDimension d (hyp p))
    {Y : Scheme} (i : Y ⟶ AstraQuarticPencil.P k n) [IsClosedImmersion i] (v : sp (S p) ⟶ Y)
    [IsOpenImmersion v] (hd : DenseRange v) : topologicalKrullDim Y ≤ d := by
  refine (topologicalKrullDim_le_of_dense (i ≫ AstraQuarticPencil.πP k n) v.opensRange hd).trans ?_
  exact v.isOpenEmbedding.isEmbedding.topologicalKrullDim_eq_range.symm.trans_le
    (topologicalKrullDim_le_of_smoothOfRelativeDimension (hyp p) d)
set_option maxHeartbeats 1200000 in
theorem dimComplement {Y : Scheme} (f : Y ⟶ sp k) [LocallyOfFiniteType f]
    (g : sp K ⟶ sp k) (hd : topologicalKrullDim Y ≤ d)
    (U : (pullback f g : Scheme).Opens) : topologicalKrullDim U ≤ d :=
  U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
    ((topologicalKrullDim_pullback_le_of_field f g).trans hd)


end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSliceComparisonActual
section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial AstraElim AstraPencil
namespace AstraHyper
noncomputable section


noncomputable local instance instAstraSliceComparisonActualGradedAlgebra (σg Rg : Type*) [CommSemiring Rg] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σg Rg) :=
  MvPolynomial.gradedAlgebra
section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}
  (p : MvPolynomial (Fin (m+1)) k) (u : Option (Fin (m+1)) → K)
set_option maxHeartbeats 2200000 in
lemma hyp_over : sm (φ p u) ≫ hyp (pK p) = hyp (q p u) := by
  have ha : (φ p u).comp (AstraPencil.a (pK p)) = AstraPencil.a (q p u) :=
    RingHom.ext (φa p u)
  have e {N : ℕ} (r : MvPolynomial (Fin N) K) : hyp r = sm (AstraPencil.a r) := by
    change sm (AstraPencil.mk r) ≫ sm C = _
    rw [←sm_comp]
  rw [e,e,←sm_comp,ha]
set_option maxHeartbeats 2200000 in
theorem sliceComparison [IsAlgClosed K] (hf : AstraPencil.HypFinite) (hn : (2:K) ≠ 0) (hu : AlgebraicIndependent k u)
    (hp : Jac p) {Y Z : Scheme.{0}} (y : Y ⟶ sp K) [IsProper y]
    (v : sp (AstraPencil.S (pK (K:=K) p)) ⟶ Y) [IsOpenImmersion v]
    (b : Z ⟶ Y) [IsClosedImmersion b]
    (hr : Set.range b = (Set.range v)ᶜ) (hx : v ≫ y = hyp (pK p))
    (U : Y.Opens) [IsAffine U]
    (hd : topologicalKrullDim U ≤ (m : WithBot ℕ∞))
    (hbc : AstraClean.Universal U.ι b)
    (cut : ∀ x, v x ∈ U ↔ sm (ψ p u) x ∈ Set.range (AstraOdd.jA K))
    (t : ℤ) (ht : (m:ℤ) < t) :
    AstraPencil.size (pK (K:=K) p) t ≤ AstraPencil.size (q p u) (t-2) := by
  let g := pullback.fst v U.ι
  let w := pullback.snd v U.ι
  let b' := pullback.fst U.ι b
  have sv := IsPullback.of_hasPullback v U.ι
  have sb := IsPullback.of_hasPullback U.ι b
  have hr' : Set.range b' = (Set.range w)ᶜ := by
    rw [AstraClean.preimageRange sb.flip, AstraClean.preimageRange sv, hr, Set.preimage_compl]
  have hg : sm (ψ p u) ⁻¹' Set.range (AstraOdd.jA K) = Set.range g := by
    rw [AstraClean.preimageRange sv.flip, Scheme.Opens.range_ι]
    ext x
    exact (cut x).symm
  obtain ⟨e,sj⟩ := AstraClean.cutPull hg
  have sz : IsPullback (hyp (q p u)) (sm (φ p u)) (AstraOdd.b0 K) (sm (ψ p u)) := sq p u hu
  have hcf : IsClosedImmersion (sm (φ p u)) := MorphismProperty.of_isPullback sz inferInstance
  have hrz : Set.range (sm (φ p u)) = (Set.range g)ᶜ := by
    rw [AstraClean.preimageRange sz,AstraClean.preimageRange sj,AstraOrient.punctBase,
      Set.preimage_compl,compl_compl]
  obtain ⟨T,hT,⟨i⟩,⟨l⟩,⟨a⟩⟩ := AstraOrient.slicePurity hn sj sz hrz (smoothOpen p u hu hp)
  exact AstraClean.leOfBC sv sb hr hr' (AstraClean.unboundedOfBC sb (hbc sb))
    y (hyp (pK p)) hx.symm hd (sm (φ p u)) (hyp (q p u)) (hyp_over p u)
    T hT i l a t ht (hf (q p u) hn (t-2))
end
set_option maxHeartbeats 2200000 in
lemma overHyp {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin n) k) :
    (closed p ≫ std k n) ≫ toBase (Option (Fin n)) k = hyp p := by
  exact (Category.assoc (closed p) (std k n)
    (show Ambient k n ⟶ sp k from toBase (Option (Fin n)) k)).trans
    (congrArg (fun f : sp (MvPolynomial (Fin n) k) ⟶ sp k => closed p ≫ f) (std_over k n))
set_option maxHeartbeats 2200000 in
lemma overChange {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (p : MvPolynomial (Fin n) k)
    (a : k →+* K) :
    (closed (map a p) ≫ std K n) ≫ pmap a _ = changeMap p a ≫ closed p ≫ std k n := by
  rw [Category.assoc,stdMap,← Category.assoc]
  conv_rhs => rw [← Category.assoc]
  change (sm (AstraPencil.mk (map a p)) ≫ sm (map a)) ≫ _ =
    (sm (AstraPencil.base p a (map a p) rfl) ≫ sm (AstraPencil.mk p)) ≫ _
  rw [← sm_comp,← sm_comp]
  rfl


end
end AstraHyper
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSlicedCore
section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial AstraElim AstraPencil
namespace AstraHyper
noncomputable section


noncomputable local instance instAstraSlicedCoreGradedAlgebra (σg Rg : Type*) [CommSemiring Rg] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σg Rg) :=
  MvPolynomial.gradedAlgebra

set_option maxHeartbeats 2200000 in
theorem slicedCore (hf : AstraPencil.HypFinite)
    (bc : ∀ {k : Type} [Field k] [IsAlgClosed k], (2:k) ≠ 0 → AstraClean.ProductBC (AstraOdd.jA k)) :
    AstraPencil.Slice := by
  intro k _ _ n p hn hp hs
  classical
  let I := Option (Fin (n+2))
  let K := AstraClean.Ω k I
  let : Algebra k K := AstraClean.alg k I
  let u := AstraClean.ξ k I
  let a := algebraMap k K
  have hu : AlgebraicIndependent k u := AstraClean.independent k I
  have hnK : (2:K) ≠ 0 := by simpa only [map_ofNat] using (gouGuard_GWXMain_map_ne_zero a).mpr hn
  have hjp : Jac p := (smooth_iff p).mp hs
  refine ⟨K,inferInstance,inferInstance,q p u,hnK,(deg p u).trans hp,
    (smooth_iff _).mpr (jac p u hjp hu),?_⟩
  obtain ⟨Y,Z,i,v,b,hi,hv,hb,_,_,hvi,hdense,_,hr⟩ :=
    compact p (SmoothOfRelativeDimension.smooth (n+1) (hyp p))
  have hd := dimClosed p hs i v hdense
  have hπ : IsProper (toBase I k) := properAmb k (n+2)
  letI : IsClosedImmersion i := hi
  letI : IsProper (toBase I k) := hπ
  have hfinite : IsFinite i := inferInstance
  letI : IsFinite i := hfinite
  have hip : IsProper i := inferInstance
  have hproper : IsProper (i ≫ toBase I k) :=
    MorphismProperty.comp_mem @IsProper i (show Ambient k (n+2) ⟶ sp k from toBase I k) hip hπ
  letI : IsProper (i ≫ toBase I k) := hproper
  letI : LocallyOfFiniteType (i ≫ toBase I k) := hproper.toLocallyOfFiniteType
  letI : IsProper (pullback.snd (i ≫ toBase I k) (sm a)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (i ≫ toBase I k) (sm a)) hproper
  have hv0 : v ≫ i ≫ toBase I k = hyp p :=
    (Category.assoc v i (show Ambient k (n+2) ⟶ sp k from toBase I k)).symm.trans
      ((congrArg (fun w : sp (AstraPencil.S p) ⟶ Ambient k (n+2) => w ≫ toBase I k) hvi).trans (overHyp p))
  have s := AstraPencil.changeSquare p a
  rw [← hv0] at s
  let w := closed (map a p) ≫ std K (n+2)
  have wc : w ≫ pmap a I = changeMap p a ≫ v ≫ i := by
    rw [hvi]; exact overChange p a
  obtain ⟨j,v',Z',b',c',hj,hv',hb',sq₁,sq₂,hr',hvw,hvx⟩ :=
    AstraClean.scalarCompact (projPb a I) i v b hr s w wc (overHyp (map a p))
  have hu' : AstraClean.Universal (patch u j).ι b' := AstraHyper.chartUniversal (k:=k) (I:=I) hn (AstraOdd.jA k) (ocRange k)
    (bc (k:=k) hn) i j (pullback.fst (i ≫ toBase I k) (sm a)) sq₁ (b ≫ i) b' c' sq₂
  have haf := affPatch u j
  have hd' := dimComplement (i ≫ toBase I k) (sm a) hd (patch u j)
  intro t ht
  rw [AstraPencil.changeCard p a]
  exact sliceComparison p u hf hnK hu hjp (pullback.snd (i ≫ toBase I k) (sm a))
    v' b' hr' hvx (patch u j) hd' hu' (stdCut p u j v' hvw) t (by simpa using ht)

end
end AstraHyper
end


end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraRealSlice
section
theorem AstraHyper.sliced : AstraPencil.Slice := by
  exact AstraHyper.slicedCore (fun p hn i => AstraPencil.finiteHyp p hn i)
    (fun hn => AstraOrient.productUniversal hn)


end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBudgetFinal
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section


variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)


set_option maxHeartbeats 2000000 in
theorem totalOfCubics (hn : (2:k) ≠ 0) (hpos : ∀ i, 0 < (b i).natDegree)
    (hr : ∑ i, (b i).natDegree = r)
    (hc : AstraElim.Cubics k (L + 2*(2*r-s+D.natDegree)))
    (h : ∀ q : ℤ, SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q)
    (ho : ∀ (n : ℕ) (q : ℤ) (P : (aff k (Fin n)).Opens), OpenFinite k n q P) :
    ∃ (h : ∀ i : ℤ, SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) i)
      (c : ∀ i : ℤ, SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) ((W (L,r) a b D hs hb hdeg hD)).ι)) i),
    ∀ S : Finset ℤ,
      (∑ i ∈ S, bU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) i (h i)) ≤ 1 + 6 * 5^(L + 2*(2*r-s+D.natDegree)) ∧
      (∑ i ∈ S, bU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) ((W (L,r) a b D hs hb hdeg hD)).ι)) i (c i)) ≤ (1 + 6 * 5^(L + 2*(2*r-s+D.natDegree))) * 2 := by
  obtain ⟨n,en,i,hi,he,ht⟩ := bezoutBound L r a b D hs hb hdeg hD hpos hr hn hc
  let v := fun q : ℤ => if q = 2*(n:ℤ) then 2 else (1 : ℕ)
  let t := fun q : ℤ => openCard k n (complement i) (q+1)
  have hu : ∀ q : ℤ, bareCard k L r (W (L,r) a b D hs hb hdeg hD) q ≤ v q * t q := fun q => embedBoundOfFinite k L r (W (L,r) a b D hs hb hdeg hD) n i he hn q (ho _ _ _)
  choose c e using fun q => gwxBettiOfSmall L r a b D hs hb hdeg hD hn q (h q)
  refine ⟨h,c,?_⟩
  intro S
  have hv : ∏ q ∈ S, v q ≤ 2 := ambientProduct n S
  have ht' : ∏ q ∈ S, t q ≤ 2^(6*5^(L+2*(2*r-s+D.natDegree))) := by
    rw [← show 2*n-L = L + 2*(2*r-s+D.natDegree) by omega]
    exact ht S
  refine ⟨?_,cubic_reduction (fun q _ => e q) (fun q _ => hu q) hv ht'⟩
  have hm : ∀ q ∈ S, 2 ^ bU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q (h q) ≤ v q * t q :=
    fun q _ => (AstraMod.Family.rationalBound k (aC k (Fin L)) q
      (slice k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme))) (h q)).trans (hu q)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← Finset.prod_pow_eq_pow_sum,pow_add,pow_one]
  apply (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) hm).trans
  rw [Finset.prod_mul_distrib]
  exact Nat.mul_le_mul hv ht'

end
end AstraK2
end


end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPencilFamily
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraElim
namespace AstraPencil
noncomputable section



set_option maxHeartbeats 1600000 in
def HyperLow : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k], (2:k) ≠ 0 → ∀ {n : ℕ} {X Z : Scheme} [IsAffine X]
    (j : X ⟶ aff k (Fin (n+1))) [IsOpenImmersion j] (b : Z ⟶ X) [IsClosedImmersion b]
    [IsAffine ((complement b) : Scheme)] (e : X ⟶ sp k) [HasCompactification e] [QuasiCompact e]
    [HasCompactification (b ≫ e)], j ≫ aC k (Fin (n+1)) = e → ∀ i : ℤ, i < n →
    IsZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) (b ≫ e) i).obj (𝟙_ _))
variable {k T : Type} [Field k] [CommRing T] {n : ℕ}
set_option maxHeartbeats 1600000 in
theorem affineComplement (r : MvPolynomial (Fin n) T) :
    letI : IsClosedImmersion (sm (mk r)) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    IsAffine ((complement (sm (mk r))) : Scheme) := by
  letI : IsClosedImmersion (sm (mk r)) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have e : complement (sm (mk r)) = PrimeSpectrum.basicOpen r :=
    TopologicalSpace.Opens.ext (AstraPencilSpace.complement r)
  change IsAffine ((complement (sm (mk r))) : Scheme)
  rw [e]
  exact IsAffineOpen.Spec_basicOpen (R:=.of (MvPolynomial (Fin n) T)) r
variable (p : R k (n+1)) (U : (sp (Polynomial k)).Opens)
set_option maxHeartbeats 1600000 in
abbrev pullPolynomial (y : sp T ⟶ (U : Scheme)) :=
  MvPolynomial.map (AstraK2.ev (y ≫ U.ι)) (pencil p)
set_option maxHeartbeats 1600000 in
theorem pullParam (y : sp T ⟶ (U : Scheme)) :
    ∃ v : sp (S (pullPolynomial p U y)) ⟶ ((π p ⁻¹ᵁ U) : Scheme),
      IsPullback v (sm (a (pullPolynomial p U y))) (f p U) y := by
  let φ := AstraK2.ev (y ≫ U.ι)
  let q := pullPolynomial p U y
  let u := sm (base (pencil p) φ q rfl)
  have t : sm φ = y ≫ U.ι := AstraK2.sm_ev _
  have sq : IsPullback u (sm (a q)) (π p) (y ≫ U.ι) := by
    rw [← t]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _ (push (pencil p) φ q rfl)).flip
  have r := (isPullback_morphismRestrict (π p) U).flip
  have w : u ≫ π p = (sm (a q) ≫ y) ≫ U.ι := by rw [Category.assoc,sq.w]
  refine ⟨r.lift _ _ w,IsPullback.of_right ?_ ?_ r⟩
  · rw [r.lift_fst];exact sq
  · exact r.lift_snd _ _ _
set_option maxHeartbeats 1600000 in
theorem ambient (y : sp T ⟶ (U : Scheme)) [IsIso y] (d : ℕ) :
    ∃ j : sp (MvPolynomial (Fin d) T) ⟶ aff k (Fin (d+1)),
      IsOpenImmersion j ∧ j ≫ aC k (Fin (d+1)) =
        sm MvPolynomial.C ≫ y ≫ g U := by
  let φ := AstraK2.ev (y ≫ U.ι)
  let q := sm (MvPolynomial.C : T →+* MvPolynomial (Fin d) T)
  let x := sm (MvPolynomial.map φ (σ:=Fin d))
  have t : sm φ = y ≫ U.ι := AstraK2.sm_ev _
  have sq : IsPullback q x (y ≫ U.ι) (sm MvPolynomial.C) := by
    rw [←t]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (basePush φ d)
  have : IsOpenImmersion x := MorphismProperty.of_isPullback sq inferInstance
  refine ⟨x ≫ AstraPencilSpace.flat k d,inferInstance,?_⟩
  change (x ≫ AstraPencilSpace.flat k d) ≫ sm MvPolynomial.C = q ≫ y ≫ U.ι ≫ line k
  rw [Category.assoc,AstraPencilSpace.flatOver,← Category.assoc,← sq.w,Category.assoc,Category.assoc]
variable [IsAlgClosed k] (hn : (2:k) ≠ 0) (h : HyperLow)
include hn h in
set_option maxHeartbeats 1600000 in
theorem relativeLow (i : ℤ) (hi : i < n) :
    IsZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U) i).obj (𝟙_ _)) := by
  refine isZero_of_forall_isZero_upperStar_algClosurePoint (AstraPower.R 0) _ fun t => ?_
  let Ω := AlgebraicClosure ((U : Scheme).residueField t)
  let y : sp Ω ⟶ (U : Scheme) := (U : Scheme).algClosurePoint t
  let φ : k →+* Ω := AstraK2.ev (y ≫ g U)
  have ho : (2:Ω) ≠ 0 := by simpa only [map_ofNat] using (gouGuard_GWXMain_map_ne_zero φ).mpr hn
  let q := pullPolynomial p U y
  obtain ⟨v,sq⟩ := pullParam p U y
  have eq : sm (a q) = hyp q := sm_comp _ _
  have sq' : IsPullback v (hyp q) (f p U) y := by rw [←eq];exact sq
  obtain ⟨e⟩ := fiberObj (AstraPower.R 0) sq' (𝟙_ _) i
  have : IsAffine ((complement (closed q)) : Scheme) := affineComplement q
  have hz := h ho (𝟙 (aff Ω (Fin (n+1)))) (closed q) (aC Ω (Fin (n+1))) (Category.id_comp _) i hi
  exact IsZero.of_iso hz (e ≪≫ (astraH (ModuleCat.{1} (AstraPower.R 0)) (hyp q) i).mapIso (Functor.Monoidal.εIso (v)^*[(ModuleCat.{1} (AstraPower.R 0))]).symm)
include hn h in
set_option maxHeartbeats 1600000 in
theorem totalLow : IsZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U ≫ g U) n).obj (𝟙_ _)) := by
  have : IsAffine (U : Scheme) := AstraPencilSpace.affineOpen U
  let T := Γ((U : Scheme), ⊤)
  let y : sp T ⟶ (U : Scheme) := (U : Scheme).isoSpec.inv
  let q := pullPolynomial p U y
  let b := sm (mk q)
  have : IsClosedImmersion b := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsAffine ((complement b) : Scheme) := affineComplement q
  let d := sm (MvPolynomial.C : T →+* MvPolynomial (Fin (n+1)) T) ≫ y ≫ g U
  obtain ⟨j,hj,he⟩ := ambient U y (n+1)
  have := ftC k (Fin (n+1+1))
  have : LocallyOfFiniteType d := by
    change LocallyOfFiniteType (sm MvPolynomial.C ≫ y ≫ g U)
    rw [← he]
    infer_instance
  have : HasCompactification d := HasCompactification.of_isQuasiAffine _
  have : HasCompactification (b ≫ d) := HasCompactification.of_isQuasiAffine _
  have hz := h hn j b d he n (by omega)
  obtain ⟨v,sq⟩ := pullParam p U y
  have : IsIso v := sq.isIso_fst_of_isIso
  have e : v ≫ f p U ≫ g U = b ≫ d := by
    rw [← Category.assoc,sq.w,Category.assoc]
    change sm (a q) ≫ y ≫ g U = b ≫ d
    rw [show sm (a q) = b ≫ sm MvPolynomial.C from sm_comp _ _,Category.assoc]
  have : QuasiCompact (f p U) :=
    MorphismProperty.of_isPullback (P:=@QuasiCompact) (isPullback_morphismRestrict (π p) U).flip
      (inferInstance : QuasiCompact (π p))
  obtain ⟨u⟩ := isoTotal (AstraPower.R 0) (f p U ≫ g U) (b ≫ d) v e
  exact IsZero.of_iso hz ((DerivedCategory.homologyFunctor _ _).mapIso u.symm)
set_option maxHeartbeats 1600000 in
theorem familyOfHyper (hl : HyperLow) : FamilyLow := by
  intro k _ _ n p hn U
  exact ⟨relativeLow p U hn hl,totalLow p U hn hl⟩

end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFamilyLow
section
section
namespace AstraPencil

set_option maxHeartbeats 2000000 in
theorem familyLow : FamilyLow := by
  apply familyOfHyper
  intro k _ _ hn n X Z _ j _ b _ _ e _ _ _ he i hi
  exact AstraOrient.hyperLow hn j b e he i hi
set_option maxHeartbeats 2000000 in
theorem unconditionalLow : Low := low familyLow


end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticGood
section
section
open CategoryTheory AlgebraicGeometry
namespace AstraQuarticPencil
noncomputable section


set_option maxHeartbeats 1500000 in
theorem pencilGood : AstraPencil.PencilGood := by
  intro k _ _ n p hn hp _
  obtain ⟨H,hH,hh⟩ := chart_shrink p hp hn
  refine transportPair p H hH ?_
  let d := Polynomial.X * H
  let A := Localization.Away d
  let ρ := algebraMap (Polynomial k) A
  have hH0 : H ≠ 0 := by intro h; simp [h] at hH
  have hd : d ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hH0
  have : IsDomain A := Localization.Away.isDomain hd
  have hu : IsUnit (ρ (Polynomial.X * H)) := IsLocalization.Away.algebraMap_isUnit d
  rw [map_mul,IsUnit.mul_iff] at hu
  have hp' := affinePair p ρ hp (H:=H) hh hu.2 hn hu.1
  rw [affine_chart p] at hp'
  exact hp'

end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSingleGate
section
section
open CategoryTheory AlgebraicGeometry
open AstraElim
namespace AstraPencil
theorem midUnconditional {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    (p : R k (n+1)) (hn : (2:k) ≠ 0) (hd : p.totalDegree ≤ 3)
    (hs : SmoothOfRelativeDimension n (hyp p)) : size p n ≤ 2^(2*3^(n+1)-2) := by
  obtain ⟨U,h₀,h₁,hf,hz,hr⟩ := control familyLow AstraQuarticPencil.pencilGood p hn hd hs
  exact middle p U h₀ h₁ hn n hf hz
theorem reduceToSlice (hs : Slice) (k : Type) [Field k] [IsAlgClosed k] (hn : (2:k) ≠ 0)
    (n : ℕ) : Cubics k (n+1) := reduce familyLow AstraQuarticPencil.pencilGood hs k hn n


end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeG10Finish
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section


variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)


set_option maxHeartbeats 2000000 in
theorem totalFromSlice (hn : (2:k) ≠ 0) (hL : 0 < L) (hpos : ∀ i, 0 < (b i).natDegree)
    (hr : ∑ i, (b i).natDegree = r) :
    ∃ (h : ∀ i : ℤ, SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) i)
      (c : ∀ i : ℤ, SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) ((W (L,r) a b D hs hb hdeg hD)).ι)) i),
    ∀ S : Finset ℤ,
      (∑ i ∈ S, bU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) i (h i)) ≤ 1 + 6 * 5^(L + 2*(2*r-s+D.natDegree)) ∧
      (∑ i ∈ S, bU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) ((W (L,r) a b D hs hb hdeg hD)).ι)) i (c i)) ≤ (1 + 6 * 5^(L + 2*(2*r-s+D.natDegree))) * 2 := by
  have hc := AstraPencil.reduceToSlice AstraHyper.sliced k hn (L + 2*(2*r-s+D.natDegree)-1)
  rw [Nat.sub_add_cancel (show 1 ≤ L + 2*(2*r-s+D.natDegree) by omega)] at hc
  exact totalOfCubics L r a b D hs hb hdeg hD hn hpos hr hc
    (smallU k L r (W (L,r) a b D hs hb hdeg hD) hn) (fun n q P => finiteOpen k n hn q P)

end
end AstraK2
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXMain
section
universe uReassocGWXMain vReassocGWXMain
open CategoryTheory in
private theorem gouReassocGWXMainTwo {C : Type uReassocGWXMain} [Category.{vReassocGWXMain} C] {X Y Y' Z T : C}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z}
    (e : a ≫ b = c ≫ d) (k : Z ⟶ T) :
    a ≫ b ≫ k = c ≫ d ≫ k := by
  simpa only [Category.assoc] using congrArg (fun m => m ≫ k) e


section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section



section Cohomology
variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}



set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
def constantQ (g : X ⟶ Spec (.of k)) : rawWeil g :=
  IsoAlgebra.mk (AdicSheaf.unit 2 g.geometricFiber)
    (adicLowerStarUnitIso 2 g.geometricGaloisFrobenius.asIso.symm)
variable {g : X ⟶ Spec (.of k)} (c : Compactification g)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
def shrink : rawWeil g ⥤ rawWeil c.g :=
  IsoAlgebra.mapOfNatIso
    (adicOpenImmersionLowerShriekGeometricFiberMapCompFrobeniusIso 2 c.i c.comm.symm)
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
instance : (shrink c).Additive := IsoAlgebra.additive_mapOfNatIso _
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
instance : PreservesFiniteLimits (shrink c) := IsoAlgebra.preservesFiniteLimits_mapOfNatIso _
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
instance : PreservesFiniteColimits (shrink c) := IsoAlgebra.preservesFiniteColimits_mapOfNatIso _


set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
abbrev rawDerivedOne (f : X ⟶ Spec (.of k)) : HasDerivedCategory.{1} (rawWeil f) :=
  inferInstance

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
def compactQ (i : ℤ) : rawWeil g ⥤ rawWeil ((𝟙 (Spec (.of k)))) :=
  DerivedCategory.singleFunctor.{1} (rawWeil g) 0 ⋙
    (show DerivedCategory.{1} (rawWeil g) ⥤ DerivedCategory.{1} (rawWeil c.g) from
      (shrink c).mapDerivedCategory) ⋙
    (show DerivedCategory.{1} (rawWeil c.g) ⥤ DerivedCategory.{1} (rawWeil (𝟙 (Spec (.of k)))) from
      (rawΓ c.g).rightDerivedFunctor) ⋙ DerivedCategory.homologyFunctor.{1} _ i

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
def sectionsQ : rawWeil ((𝟙 (Spec (.of k)))) ⥤ ModuleCat.{1} (PadicAlgCl 2) :=
  IsoAlgebra.forget _ ⋙ AdicSheaf.forget _ ⋙ Sheaf.Γ _ (WeilCoefficients.{0} 2) ⋙ WeilCoefficients.toModuleCat 2
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
abbrev finiteQ (M : rawWeil ((𝟙 (Spec (.of k))))) := FiniteDimensional (PadicAlgCl 2) ((sectionsQ (k:=k)).obj M)
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
abbrev asF (M : rawWeil ((𝟙 (Spec (.of k))))) (h : finiteQ M) : FrobeniusModule.{1,0} (PadicAlgCl 2) :=
  letI : FiniteDimensional (PadicAlgCl 2) ((sectionsQ (k:=k)).obj M) := h
  { carrier := (sectionsQ (k:=k)).obj M
    finiteDimensional := h
    frobenius := WeilCoefficients.linearEquivOfIso
      (((ProEtale.globalSectionsLowerStarIso _ (Scheme.Hom.geometricGaloisFrobenius ((𝟙 (Spec (.of k))))).asIso.inv).app
        M.carrier.X).symm ≪≫ (Sheaf.Γ _ _).mapIso ((AdicSheaf.forget _).mapIso M.str)) }

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
lemma eqF {M N : rawWeil ((𝟙 (Spec (.of k))))} (f : M ⟶ N) (h : finiteQ M) (e : finiteQ N)
    (x : (asF M h).carrier) :
    ((sectionsQ (k:=k)).map f).hom ((asF M h).frobenius x) =
      (asF N e).frobenius (((sectionsQ (k:=k)).map f).hom x) := by
  have h₁ := ((ProEtale.globalSectionsLowerStarIso _
      (Scheme.Hom.geometricGaloisFrobenius ((𝟙 (Spec (.of k))))).asIso.inv).inv.naturality
    ((AdicSheaf.forget _).map f.hom.f))
  have h₂ := congrArg (fun u ↦ (Sheaf.Γ _ (WeilCoefficients.{0} 2)).map
    ((AdicSheaf.forget _).map u)) f.hom.h
  simp only [Functor.map_comp] at h₂
  let fr (T : rawWeil ((𝟙 (Spec (.of k))))) :=
    ((ProEtale.globalSectionsLowerStarIso (WeilCoefficients.{0} 2) (Scheme.Hom.geometricGaloisFrobenius ((𝟙 (Spec (.of k))))).asIso.inv).app
      T.carrier.X).inv ≫ (Sheaf.Γ _ (WeilCoefficients.{0} 2)).map ((AdicSheaf.forget _).map T.str.hom)
  let j := (Sheaf.Γ _ (WeilCoefficients.{0} 2)).map ((AdicSheaf.forget _).map f.hom.f)
  have E : j ≫ fr N = fr M ≫ j := by
    simp only [j,fr,Category.assoc,Iso.app_inv]
    erw [(gouReassocGWXMainTwo h₁)]
    exact congrArg (_ ≫ ·) h₂
  have e' := congrArg (fun u ↦ ((WeilCoefficients.toModuleCat 2).map u).hom x) E
  try simp only [Functor.map_comp,ModuleCat.hom_comp,LinearMap.comp_apply] at e'
  exact e'.symm

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
lemma bySplit {M N : rawWeil ((𝟙 (Spec (.of k))))} (f : M ⟶ N) (r : N ⟶ M) (fr : f ≫ r = 𝟙 _)
    (h : finiteQ M) (e : finiteQ N) : Incl (asF M h) (asF N e) := by
  let V := sectionsQ (k:=k)
  have H : V.map f ≫ V.map r = 𝟙 _ := by rw [← Functor.map_comp,fr,V.map_id]
  refine ⟨(V.map f).hom, ?_,eqF f h e⟩
  have re : Function.LeftInverse (V.map r).hom (V.map f).hom :=
    fun x => congrArg (fun u => ModuleCat.Hom.hom u x) H
  exact re.injective

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
abbrev compactOne (i : ℤ) := (compactQ c i).obj (constantQ g)
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
abbrev actual (fd : ∀ i, finiteQ (compactOne c i)) (i : ℤ) := asF (compactOne c i) (fd i)
end Cohomology

open PolynomialGoldbach PolynomialGoldbach.Balance AstraLane AstraOdd
open AstraPower AstraUCT AstraMod AstraMod.Family
section Input
variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)
















set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
structure Ledger (ι : PadicAlgCl 2 →+* ℂ) where
  cU : Compactification (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))
  cZ : Compactification (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))
  finiteU : ∀ i, finiteQ (compactOne cU i)
  finiteZ : ∀ i, finiteQ (compactOne cZ i)
  splitUnit : ∃ f : constantQ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) ⟶ (rawPush (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r))).obj (constantQ (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))),
    ∃ r' : (rawPush (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r))).obj (constantQ (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))) ⟶ constantQ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))), f ≫ r' = 𝟙 _
  finiteCompactComparison : ∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))),
    Nonempty ((compactQ cU i).obj ((rawPush (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r))).obj (constantQ (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))))) ≅ compactOne cZ i)
  globalTraceU : (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))).pointCount 1 : PadicAlgCl 2) =
    ∑ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), altTr (actual cU finiteU) i
  globalTraceZ : (((((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))).pointCount 1 : PadicAlgCl 2) =
    ∑ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), altTr (actual cZ finiteZ) i
  lowResidual : ∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), i ≤ ((2*(L:ℤ)-((L/2-5:ℕ):ℤ))) →
    ∀ α ∈ residual (actual cU finiteU i) (actual cZ finiteZ i),
      ‖ι α‖ ≤ (Fintype.card k : ℝ)^((i:ℝ)/2)
  rankU : ∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), ∀ h : SmallU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (unit ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) : Scheme)) i,
    AstraDiff.b (actual cU finiteU i) = bU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (unit ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) : Scheme)) i h
  rankZ : ∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), ∀ h : SmallU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (cover (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι)) i,
    AstraDiff.b (actual cZ finiteZ i) = bU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (cover (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι)) i h
  highCoincidence : ∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), ((2*(L:ℤ)-((L/2-5:ℕ):ℤ))) < i →
    ∃ (h : SmallU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (unit ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) : Scheme)) i) (z : SmallU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (cover (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι)) i),
      bU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (cover (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι)) i z = bU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (unit ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) : Scheme)) i h

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
theorem packet {ι : PadicAlgCl 2 →+* ℂ} (ho : Odd (Fintype.card k)) (hL : 8 ≤ L)
    (hpos : ∀ i, 0 < (b i).natDegree) (hr : ∑ i, (b i).natDegree = r)
    (t : Ledger L r a b D hs hb hd hD ι) :
    ∃ β : ℕ, β ≤ (1 + 6 * 5^(L + 2*(2*r-s+D.natDegree))) * 2 ∧
      |deviation L r a b D hs hb hd hD| ≤ (β : ℝ) *
        (Fintype.card k : ℝ)^((L : ℝ) - ((L/2-5 : ℕ) : ℝ) / 2) := by
  let X := actual t.cU t.finiteU
  let Y := actual t.cZ t.finiteZ

  have inc : ∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), Incl (X i) (Y i) := by
    intro i hi
    obtain ⟨f,r',h⟩ := t.splitUnit
    obtain ⟨e⟩ := t.finiteCompactComparison i hi
    let H := compactQ t.cU i
    refine bySplit (H.map f ≫ e.hom) (e.inv ≫ H.map r') ?_ _ _
    rw [Category.assoc,Iso.hom_inv_id_assoc,← H.map_comp,h,H.map_id]

  have gl : (((((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))).pointCount 1 : PadicAlgCl 2) - ((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))).pointCount 1 =
      ∑ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), (altTr Y i - altTr X i) := by
    rw [t.globalTraceU,t.globalTraceZ,Finset.sum_sub_distrib]

  have hi : ∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), ((2*(L:ℤ)-((L/2-5:ℕ):ℤ))) < i → AstraDiff.b (Y i) = AstraDiff.b (X i) := by
    intro i h hh
    obtain ⟨u,z,hz⟩ := t.highCoincidence i h hh
    exact (t.rankZ i h z).trans (hz.trans (t.rankU i h u).symm)
  have est := estimateResidual (ι:=ι) (q:=Fintype.card k) (L:=L) (c:=L/2-5)
    X Y ((Finset.Icc (0 : ℤ) (2 * L : ℤ))) (Fintype.card_pos) gl inc hi t.lowResidual

  have hn : (2:k) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_odd_card ho)
  have hn' : (2:((AlgebraicClosure k))) ≠ 0 := by simpa only [map_ofNat,map_zero] using (((algebraMap k ((AlgebraicClosure k))))).injective.ne hn
  obtain ⟨_,z,hz⟩ := totalFromSlice L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs
    (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd)
    (Polynomial.map_ne_zero hD) hn' (by omega)
    (fun i => by simpa only [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] using hpos i)
    (by simpa only [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] using hr)
  have bd := (hz ((Finset.Icc (0 : ℤ) (2 * L : ℤ)))).2
  rw [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] at bd
  refine ⟨∑ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), (AstraDiff.b (Y i) - AstraDiff.b (X i)), ?_, ?_⟩
  · exact (Finset.sum_le_sum fun i h =>
      (Nat.sub_le _ _).trans (t.rankZ i h (z i)).le).trans bd
  · rw [pcGeo,pcGeo] at est
    exact est
end Input


set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
def Remaining (ι : PadicAlgCl 2 →+* ℂ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (s : ℕ) (hs : 1 ≤ s), s ≤ 2 → ∀ (a b : Fin s → F[X]) (N : F[X]) (L r : ℕ),
   N.Monic → 91 ≤ N.natDegree → 8 ≤ L → L ≤ N.natDegree → N.natDegree ≤ 4 * L + 5 →
   (∀ i, a i ≠ 0) → (∀ i, (b i).Monic) →
   (∀ i, (b i).natDegree ≤ N.natDegree) →
   (∀ i, (a i).natDegree + L ≤ (b i).natDegree) →
   (∀ i, IsCoprime (a i) (b i)) → IsCoprime (∏ i, a i) N →
   (∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = N) →
   (∑ i, (b i).natDegree) = r →
   ∀ (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
     (hN : N ≠ 0), Nonempty (Ledger L r a b N hs hb hd hN ι)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
theorem long_of_ledger (h : ∀ ι, Remaining ι) : FineLongLarge := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  apply of_balanced
  apply trace_of_geometric
  intro F _ _ q ho hq s hs ht a b N L r mN d hL hL' hD hn hm hdeg hp hc hcop hdet hr hb hd hN
  obtain ⟨t⟩ := h ι F ho hq s hs ht a b N L r mN d hL hL' hD hn hm hdeg hp hc hcop hdet hr hb hd hN
  exact packet L r a b N hs hb hd hN ho hL (fun i => by have := hp i;omega) hr t


end
end AstraG12


end
end

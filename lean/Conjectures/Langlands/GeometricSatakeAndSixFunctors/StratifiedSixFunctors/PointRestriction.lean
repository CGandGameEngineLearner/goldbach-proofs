import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.LAdicSixFunctors


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open LAdic LAdicTower Six.IntegralHeart
open scoped Classical
namespace EtalePoint
open EtaleOps (site continuousSite)
open EtaleSheaves (etaleProperty siteContinuous)
open scoped LFInfra.StratifiedSixFunctors.EtaleOps LFInfra.StratifiedSixFunctors.EtaleSheaves
variable {X U Z : Scheme.{0}} (j : U ⟶ X)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def direct : AbSh U ⥤ AbSh X :=
  (site j).sheafPushforwardContinuous AddCommGrpCat.{0} X.smallEtaleTopology U.smallEtaleTopology

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance direct_add : (direct j).Additive where
  map_add := by intros; rfl

variable [hj : Etale j]
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def restrict : AbSh X ⥤ AbSh U :=
  (MorphismProperty.Over.map (P := etaleProperty) ⊤ hj).sheafPushforwardContinuous
    AddCommGrpCat.{0} U.smallEtaleTopology X.smallEtaleTopology

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def adjunction : restrict j ⊣ direct j :=
  (MorphismProperty.Over.mapPullbackAdj etaleProperty ⊤ j hj trivial).sheafPushforwardContinuous
    U.smallEtaleTopology X.smallEtaleTopology

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance restrict_add : (restrict j).Additive where
  map_add := by intros; rfl
open scoped LFInfra.StratifiedSixFunctors.EtalePoint

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem chart {F : AbSh X} (h : finiteConstant U ((restrict j).obj F)) :
    trivialOn X j F :=
  ⟨continuousSite j,restrict j,⟨adjunction j⟩,h⟩

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- At the open component the counit identifies the original sheaf. -/
theorem counit [Mono j] : IsIso (adjunction j).counit := by
  let G := MorphismProperty.Over.map (P := etaleProperty) ⊤ hj
  let a := MorphismProperty.Over.mapPullbackAdj etaleProperty ⊤ j hj trivial
  have : G.Faithful := ⟨fun h => MorphismProperty.Over.Hom.ext
    (congrArg (fun k => k.left) h)⟩
  have : G.Full := by
    constructor
    intro A B ψ
    refine ⟨MorphismProperty.Over.homMk ψ.left ?_ trivial,?_⟩
    · rw [← cancel_mono j]
      exact (Category.assoc _ _ _).trans (MorphismProperty.Over.w ψ)
    · apply MorphismProperty.Over.Hom.ext
      rfl
  have h : IsIso a.unit := inferInstanceAs
    (IsIso (MorphismProperty.Over.mapPullbackAdj etaleProperty ⊤ j hj trivial).unit)
  suffices ∀ P, IsIso ((adjunction j).counit.app P) from NatIso.isIso_of_isIso_app _
  intro P
  rw [← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _)]
  change IsIso (((adjunction j).counit.app P).hom)
  suffices ∀ c, IsIso (((adjunction j).counit.app P).hom.app c) from NatIso.isIso_of_isIso_app _
  intro c
  let e : 𝟭 U.Etale ≅ G ⋙ site j := @asIso _ _ _ _ a.unit h
  change IsIso (𝟙 _ ≫ P.obj.map ((e.app c.unop).op.hom) ≫ 𝟙 _)
  infer_instance

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def here [Mono j] (F : AbSh U) : (restrict j).obj ((direct j).obj F) ≅ F :=
  letI := counit j
  (asIso (adjunction j).counit).app F

omit hj in
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A section on the other stratum is zero by the empty covering sieve. -/
theorem away (i : Z ⟶ X) [Etale i] (dis : Disjoint (Set.range i) (Set.range j)) (F : AbSh U) :
    IsZero ((restrict i).obj ((direct j).obj F)) := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  let A := (site j).obj
    ((MorphismProperty.Over.map (P := etaleProperty) ⊤ (f := i) inferInstance).obj T.unop)
  have em : IsEmpty A.left := by
    change IsEmpty ↥(pullback (T.unop.hom ≫ i) j)
    apply Scheme.isEmpty_pullback_iff.mpr
    exact dis.mono_left (Set.range_comp_subset_range T.unop.hom i)
  let B : Empty → U.Etale := fun x => isEmptyElim x
  let u : ∀ b, B b ⟶ A := fun b => isEmptyElim b
  have hu : Sieve.ofArrows _ u ∈ U.smallEtaleTopology A := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff u).mpr
    exact Set.eq_univ_of_forall fun x => isEmptyElim x
  change (𝟙 (F.obj.obj (Opposite.op A))) = 0
  exact F.property.hom_ext_ofArrows u hu fun b => isEmptyElim b

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Restriction commutes with every power-of-ℓ cokernel. -/
def reduceIso (p m : ℕ) (F : AbSh X) :
    (restrict j).obj (reduce p X m F) ≅ reduce p U m ((restrict j).obj F) := by
  letI := (adjunction j).leftAdjoint_preservesColimits
  refine PreservesCokernel.iso (restrict j) (p^(m+1) • 𝟙 F) ≪≫ cokernelIsoOfEq ?_
  rw [Functor.map_nsmul,(restrict j).map_id]
end EtalePoint

end LFInfra.StratifiedSixFunctors
end

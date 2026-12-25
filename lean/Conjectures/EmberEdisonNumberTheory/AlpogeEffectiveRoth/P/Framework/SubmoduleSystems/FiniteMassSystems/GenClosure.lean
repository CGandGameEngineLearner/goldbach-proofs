module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.SubRange

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
def genClosure (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  RealValuedLattice.isAlgClosedIsLocalRing (L := M.Sub ι) {A | SubmoduleSystem.GeneratedBy 𝒰 ι A}
theorem subGt_33 (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : SubmoduleBotMemInfMemBotMemData R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.genClosure 𝒰 ι} :=
  (submoduleSystemGt_3 (SubmoduleSystem.botInfGt 𝒰)).rangeGt
def submoduleSystem_21 (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : SubmoduleSystem.{u} R :=
  SubmoduleSystem.subringLinearMap M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.genClosure 𝒰 ι}) (subGt_33 M 𝒰)
theorem submoduleSystemGtRel_5 (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) :
    SubmoduleSystemRelSubRelMapData_2 (submoduleSystem_21 M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  relGt (submoduleSystemGt_3 (SubmoduleSystem.botInfGt 𝒰))
theorem submoduleSystemGtRel_7 (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : StrictSubRelRelMapData_2
    (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_21 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (submoduleSystemGtRel_5 M 𝒰)) :=
  subRel (submoduleSystemGt_3 (SubmoduleSystem.botInfGt 𝒰)) fun ι _ =>
    (RealValuedLattice.sInclusionAntisymmEq (L := M.Sub ι)
      {A | SubmoduleSystem.GeneratedBy 𝒰 ι A}).subset
def gen (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : FiniteMassSubmoduleSystem.{u} R := FiniteMassSubmoduleSystem.subringLinearMap
  (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_21 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (submoduleSystemGtRel_5 M 𝒰))
  (submoduleSystemGtRel_7 M 𝒰)
def genInProof_3 (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).toSubmoduleSystem.Hom M.toSubmoduleSystem where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl
section Gen
variable {M : FiniteMassSubmoduleSystem.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem genInProof_4 : SubAppCondition (M.genInProof_3 𝒰) := fun _ _ _ => rfl
theorem aMembership_7 {A : M.Sub ι} (h : SubmoduleSystem.GeneratedBy 𝒰 ι A) : A ∈ M.genClosure 𝒰 ι := RealValuedLattice.sInclusion_2 (L := M.Sub ι) {B | SubmoduleSystem.GeneratedBy 𝒰 ι B} h
theorem rangeIdentity_31 : Set.range ((M.genInProof_3 𝒰).app ι) = M.genClosure 𝒰 ι :=
  (submoduleSystemGt_3 (SubmoduleSystem.botInfGt 𝒰)).rangeIdentity_16
private theorem genEqU : ∀ U ∈ 𝒰, ∃ V ∈ (M.genInProof_3 𝒰).app Unit ⁻¹' 𝒰, (M.genInProof_3 𝒰).app Unit V = U := by
  intro U hU
  obtain ⟨V, rfl⟩ := rangeIdentity_31.ge (aMembership_7 (.gen hU))
  exact ⟨V, hU, rfl⟩
theorem genEqUniv_2 : (M.gen 𝒰).genClosure ((M.genInProof_3 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => by
    obtain ⟨B, hB, d⟩ := rangeIdentity_31.le ⟨A, rfl⟩ ε hε
    obtain ⟨B', hB', rfl⟩ := (M.genInProof_3 𝒰).powIdentity_17 genEqU hB
    exact ⟨B', hB', by rwa [genInProof_4.inrLeCard] at d⟩
theorem genClosure.nontrivialTensorProduct : RealValuedLattice.isAlgClosedIsLocalRing (M.genClosure 𝒰 ι) ⊆ M.genClosure 𝒰 ι :=
  (RealValuedLattice.sInclusionAntisymmEq (L := M.Sub ι)
    {A | SubmoduleSystem.GeneratedBy 𝒰 ι A}).subset
theorem genClosure.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.genClosure 𝒱 Unit) : M.genClosure 𝒰 ι ⊆ M.genClosure 𝒱 ι := fun _ hA =>
  genClosure.nontrivialTensorProduct fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨B, (submoduleSystemGt_3 (SubmoduleSystem.botInfGt 𝒱)).aMembership_15 h hB, d⟩
theorem genClosure.eNNRealIdentity {N : FiniteMassSubmoduleSystem.{u} R} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : SubAppCondition φ) {𝒱 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.genClosure 𝒱 Unit) {A : M.Sub ι} (hA : A ∈ M.genClosure 𝒰 ι) : φ.app ι A ∈ N.genClosure 𝒱 ι :=
  genClosure.mono (𝒰 := φ.app Unit '' 𝒰) (Set.forall_mem_image.2 h) fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨_, φ.matrixNeNatAbs (fun _ hU => .gen (Set.mem_image_of_mem _ hU)) hB, (hφ.inrLeCard A B).trans_lt d⟩
theorem genClosure.appIdentity_13 {N : FiniteMassSubmoduleSystem.{u} R} {φ ψ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : SubAppCondition φ) (hψ : SubAppCondition ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.genClosure 𝒰 ι) : φ.app ι A = ψ.app ι A := by
  refine RealValuedLattice.aEqB_5 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RealValuedLattice.valueNonneg_8 ..))
  obtain ⟨B, hB, d⟩ := hA (ε / 2) (half_pos hε)
  have triImpl := RealValuedLattice.relBound_4 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.inrLeCard, φ.appIdentity_15 h hB, hψ.inrLeCard, RealValuedLattice.supCommInfCommEq B] at triImpl
  linarith
theorem rangeEqStep :
    Set.range (mapFiltration (M.genInProof_3 𝒰) (genInProof_4 Unit)) = {y | ∀ a, y.step a ∈ M.genClosure 𝒰 Unit} := by
  rw [← rangeIdentity_31]
  exact L2Filtration.rangeEqStep_2 _ (genInProof_4 Unit) (M.genInProof_3 𝒰).appEqTop (M.genInProof_3 𝒰).appIdentity
theorem ClosedAppSubAppData.appIdentity_2 {G : Type} [Group G] (a : ClosedAppSubAppData G M) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.genClosure 𝒰 Unit) :
    ∃ b : ClosedAppSubAppData G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.genInProof_3 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.genInProof_3 𝒰).app ι A) := by
  let b : G → (M.gen 𝒰).toSubmoduleSystem.Hom (M.gen 𝒰).toSubmoduleSystem := fun g =>
    (submoduleSystemGt_3 (SubmoduleSystem.botInfGt 𝒰)).lift ((a.hom g).comp (M.genInProof_3 𝒰)) fun _ _ A =>
      genClosure.eNNRealIdentity (a.coneStep g) (h g) (rangeIdentity_31.le (Set.mem_range_self A))
  have hb : ∀ g ι [Fintype ι] A,
      (M.genInProof_3 𝒰).app ι ((b g).app ι A) = (a.hom g).app ι ((M.genInProof_3 𝒰).app ι A) := fun _ _ _ _ => rfl
  refine ⟨⟨⟨b, fun ι _ A => genInProof_4.injectiveAlgebraMap ?_, fun g g' ι _ A => genInProof_4.injectiveAlgebraMap ?_⟩,
    fun g ι _ A => ?_⟩, hb⟩
  · rw [hb, a.one]
  · rw [hb, hb, hb, a.mul]
  · rw [← genInProof_4, hb, a.logLeNatAbs, genInProof_4]
end Gen
theorem toRingHomEqAlgebraMap {T : Type} (M N : FiniteMassSubmoduleSystem.{u} R) (U : Option T → M.Sub Unit) (V : Option T → N.Sub Unit)
    (hU : U none = ⊤) (hV : V none = ⊤) (hgen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (U (a i))) =
      rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), rank (M := N) (φ.app ι A) = rank A :=
  subRange hU hV h hgen
theorem submoduleSystemAppIdentityEq {M N : FiniteMassSubmoduleSystem.{u} R} {𝒰 : Set (M.Sub Unit)} (hgen : ∀ (ι : Type) [Fintype ι], M.genClosure 𝒰 ι = Set.univ)
    {φ ψ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : SubAppCondition φ) (hψ : SubAppCondition ψ) (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) :
    φ = ψ := SubmoduleSystem.Hom.ext fun ι _ _ => genClosure.appIdentity_13 hφ hψ h (by rw [hgen]; trivial)
theorem subEqApp {T G : Type} [Group G] [MulAction G T] (M : FiniteMassSubmoduleSystem.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) ((a i).elim ⊤ U)) =
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : ClosedAppSubAppData G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have gen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (genClosure.mono (Set.range_subset_iff.2 fun j =>
      aMembership_7 (.gen ⟨some j, rfl⟩))))
  choose φ hφ comapBound using fun g : G => toRingHomEqAlgebraMap M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j))
    rfl rfl gen (h g)
  have app : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hφ g (some j)
  have one : φ 1 = SubmoduleSystem.Hom.idImpl _ := submoduleSystemAppIdentityEq hgen (comapBound 1) (SubAppCondition.idImpl M)
    (Set.forall_mem_range.2 fun j => by rw [app, one_smul, SubmoduleSystem.Hom.appEqA])
  have mul : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    submoduleSystemAppIdentityEq hgen (comapBound _) (SubAppCondition.comp (comapBound g') (comapBound g))
      (Set.forall_mem_range.2 fun j => by rw [SubmoduleSystem.Hom.appIdentity_10, app, app, app, mul_smul])
  exact ⟨⟨⟨φ, fun _ _ _ => by rw [one, SubmoduleSystem.Hom.appEqA], fun _ _ _ _ _ => by rw [mul, SubmoduleSystem.Hom.appIdentity_10]⟩, comapBound⟩, app⟩
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework

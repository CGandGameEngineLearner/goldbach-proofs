module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ResidueGaussianGeometry
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

def kerFormValues (ι : ℕ ↪ ℕ) (i : ℕ) (φ : FpDual p) : MixedSampleSpace → ({d : FpSpace p // IsSupportedBelow p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => linearForm p ι d.1 ω

namespace DupNamespaceIsDenseTheory
theorem logHeightLeLog : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem submoduleSizeIdentity_11 [W.IsDense] {Γ : Type} {Z : MixedSampleSpace → Γ} {I J : Finset MixedAlphabetIndex} (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex))
    (hd : Disjoint I J) : entropyFiltration W (pairVariables Z (submoduleSize J)) ⊞₂ negCoordinateFiltration W (I ∪ J) = entropyFiltration W Z ⊞₂ negCoordinateFiltration W I := by
  have hJImpl : DependsOn (submoduleSize J) (J : Set MixedAlphabetIndex) := dependsOnIffElimInr.2 le_rfl
  have topInProof := submoduleSize_3 (W := W) (I ∪ J)
  have par : ∀ {y : W.M.F}, RenamingDisjointCondition (I ∪ J) y → RadialMetricAction.IdealIndRenameBindData (negCoordinateFiltration W (I ∪ J)) (entropyFiltration W (submoduleSize (I ∪ J))) y := fun hy =>
    IdealIndRenameBindData.symm ((topInProof.sEqStep _).1 hy.comapBound)
  rw [(entropyFiltration_pair_and_orthogonal_of_indep (indepInProof hZImpl hJImpl hd)).1, unionIdentity hd]
  exact IdealIndRenameBindData.elimInProof ((boxMidIdentityEq _ _).trans topInProof)
    (par (((submoduleMatrix_3 ⟨I, hZImpl⟩).renamingZIdentity hZImpl).mono Finset.subset_union_left))
    (par (((submoduleMatrix_3 ⟨J, hJImpl⟩).renamingZIdentity hJImpl).mono Finset.subset_union_right))

theorem oneSmulEq {g : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (hg : Renaming g.1 I) : g • negCoordinateFiltration W I = negCoordinateFiltration W I :=
  (FamElimInrDepNilData.subIdentityBackEq (B := ⟨g, I⟩) (B' := FamElimInrDepNilData.cardLeMul I) hg.valuationBoundIdentity.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)
def cardLeMul (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset MixedAlphabetIndex := s.image fun l => coordIndex p (ι l)
def formsImpl (S : Set (FpSpace p)) : MixedSampleSpace → (S → ZMod p) := fun ω d => linearForm p ι d.1 ω
def hyp (s : Finset ℕ) (φ : FpDual p) : Set (FpSpace p) := {d | d.support ⊆ s ∧ φ d = 0}
def LowStepFtopData (s : Finset ℕ) (φ : FpDual p) : Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0
def formsInProof_2 (W : ResidueGaussianGeometry p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : FpDual p) : W.M.F :=
  entropyFiltration W (formsImpl ι (hyp s φ)) ⊞₂ negCoordinateFiltration W (cardLeMul p ι s)

theorem finsuppEqZero {i : ℕ} {φ : FpDual p} :
    LowStepFtopData (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by simp [LowStepFtopData]

omit [Fact p.Prime] in
theorem unionIdentity_10 (s t : Finset ℕ) : cardLeMul p ι (s ∪ t) = cardLeMul p ι s ∪ cardLeMul p ι t := Finset.image_union _ _
omit [Fact p.Prime] in
theorem disjointInProof_4 {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (cardLeMul p ι s) (cardLeMul p ι t) :=
  (Finset.disjoint_image fun _ _ e => ι.injective (congrArg Prod.snd e)).2 h

theorem evalIdentity_11 (d : FpSpace p) (ω : MixedSampleSpace) :
    linearForm p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => coordVar p (ι l) ω) d := rfl
theorem coordIff {l : ℕ} {ω ω' : MixedSampleSpace} : coordVar p l ω = coordVar p l ω' ↔ ω (coordIndex p l) = ω' (coordIndex p l) := by
  have h : Setoid.ker (coordVar p l) = coordinatePartition {coordIndex p l} := coordInProof logHeightLeLog l
  simpa [ElimCondition.valuationBoundIff] using Setoid.ext_iff.1 h ω ω'
theorem submoduleSizeIffCoord {s : Finset ℕ} {ω ω' : MixedSampleSpace} :
    submoduleSize (cardLeMul p ι s) ω = submoduleSize (cardLeMul p ι s) ω' ↔ ∀ l ∈ s, coordVar p (ι l) ω = coordVar p (ι l) ω' := by
  simp only [coordIff]
  exact ElimCondition.valuationBoundIff.trans Finset.forall_mem_image

variable {ι}
theorem finsuppSumCongrEq {d : FpSpace p} {ω ω' : MixedSampleSpace} (h : ∀ l ∈ d.support, coordVar p (ι l) ω = coordVar p (ι l) ω') :
    linearForm p ι d ω = linearForm p ι d ω' := Finsupp.sum_congr fun l hl => by rw [h l hl]
theorem dependsOnInProof_8 {d : FpSpace p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (linearForm p ι d) (cardLeMul p ι s : Set MixedAlphabetIndex) := fun _ _ e => finsuppSumCongrEq fun _ hl =>
  coordIff.2 (e _ (Finset.mem_image_of_mem _ (h hl)))
theorem locInProof_8 (d : FpSpace p) : Loc (linearForm p ι d) := ⟨_, dependsOnInProof_8 subset_rfl⟩
theorem dependsOnForms (s : Finset ℕ) (φ : FpDual p) : DependsOn (formsImpl ι (hyp s φ)) (cardLeMul p ι s : Set MixedAlphabetIndex) :=
  fun _ _ e => funext fun d => dependsOnInProof_8 d.2.1 e
theorem evalIdentityLinearMapEq {S : Set (FpSpace p)} {ω ω' : MixedSampleSpace} (h : ∀ d ∈ S, linearForm p ι d ω = linearForm p ι d ω') {d : FpSpace p}
    (hd : d ∈ Submodule.span (ZMod p) S) : linearForm p ι d ω = linearForm p ι d ω' := by
  simp only [evalIdentity_11] at h ⊢
  exact LinearMap.eqOn_span h hd
theorem formsIdentity_2 {S : Set (FpSpace p)} {d : FpSpace p} (hd : d ∈ S) (h : S ⊆ Submodule.span (ZMod p) {d}) :
    entropyFiltration W (formsImpl ι S) = entropyFiltration W (linearForm p ι d) :=
  leAntisymmSetoidBoundEq (fun _ _ e => funext fun d' => evalIdentityLinearMapEq (by simpa using e) (h d'.2))
    fun _ _ e => congrFun e ⟨d, hd⟩

theorem valueEqZero_129 {φ : FpDual p} {d : FpSpace p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) : φ d = 0 := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  beta_reduce
  rw [← Finsupp.smul_single_one, φ.map_smul, h l hl, _root_.smul_zero]

theorem formsIdentity_4 {s t : Finset ℕ} {φ : FpDual p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    entropyFiltration W (formsImpl ι (hyp (s ∪ t) φ)) = entropyFiltration W (pairVariables (formsImpl ι (hyp s φ)) (submoduleSize (cardLeMul p ι t))) := by
  refine leAntisymmSetoidBoundEq (fun ω ω' e => funext fun d => ?_) fun ω ω' e => Prod.ext (funext fun d => ?_) ?_
  · obtain ⟨d, sub, ker⟩ := d
    have signIdentity : ∀ l ∈ (d.filter (· ∉ s)).support, l ∈ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (sub hl.1)).resolve_left hl.2
    have sum := d.filter_add_filter_not (· ∈ s)
    have isOpenMemTarget : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
      rwa [← sum, map_add, valueEqZero_129 fun l hl => h l (signIdentity l hl), add_zero] at ker
    change linearForm p ι d ω = linearForm p ι d ω'
    rw [← sum, formEqSym]
    exact congrArg₂ (· + ·) (congrFun (congrArg Prod.fst e) ⟨_, isOpenMemTarget⟩)
      (finsuppSumCongrEq fun l hl => (submoduleSizeIffCoord ι).1 (congrArg Prod.snd e) l (signIdentity l hl))
  · exact congrFun e ⟨d.1, d.2.1.trans Finset.subset_union_left, d.2.2⟩
  · refine (submoduleSizeIffCoord ι).2 fun l hl => ?_
    rw [← finsuppEqCoord]
    exact congrFun e ⟨Finsupp.single l 1,
      Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩

theorem formsEqLoc (g : mixedRenamingGroup) (s : Finset ℕ) (φ : FpDual p) :
    g • formsInProof_2 W ι s φ = entropyFiltration W (moveVar g (formsImpl ι (hyp s φ))) ⊞₂ g • negCoordinateFiltration W (cardLeMul p ι s) := by
  rw [formsInProof_2, isometrySmulLipschitzWithEq, locIdentity g ⟨_, dependsOnForms s φ⟩]
theorem locRenamingZIdentity {d : FpSpace p} {s : Finset ℕ} (h : d.support ⊆ s) : RenamingDisjointCondition (cardLeMul p ι s) (entropyFiltration W (linearForm p ι d)) :=
  (submoduleMatrix_3 (locInProof_8 d)).renamingZIdentity (dependsOnInProof_8 h)
theorem formsInProof_5 (s : Finset ℕ) (φ : FpDual p) : RenamingDisjointCondition (cardLeMul p ι s) (entropyFiltration W (formsImpl ι (hyp s φ))) :=
  (submoduleMatrix_3 ⟨_, dependsOnForms s φ⟩).renamingZIdentity (dependsOnForms s φ)
theorem leTopMatrixCondition (I : Finset MixedAlphabetIndex) : RenamingDisjointCondition I (negCoordinateFiltration W I) := moveIdentity_4 (PartitionPath.submoduleCondition_2 le_top)
theorem matrixCondition_11 (I : Finset MixedAlphabetIndex) : IsPolarToInvariants (negCoordinateFiltration W I) := matrixCondition_6 ⟨I, PartitionPath.submoduleCondition_2 le_top⟩
theorem formsInProof_3 (s : Finset ℕ) (φ : FpDual p) : RenamingDisjointCondition (cardLeMul p ι s) (formsInProof_2 W ι s φ) :=
  (isClosedInProof _).1.box _ (formsInProof_5 s φ) _ (leTopMatrixCondition _)

variable [W.IsDense]
theorem matrixConditionForms (s : Finset ℕ) (φ : FpDual p) : IsPolarToInvariants (formsInProof_2 W ι s φ) := by
  have top : DependsOn (submoduleSize (cardLeMul p ι s)) (cardLeMul p ι s : Set MixedAlphabetIndex) := dependsOnIffElimInr.2 le_rfl
  simpa [formsInProof_2] using (matrixCondition_5 (submoduleSize_3 (cardLeMul p ι s)) ⟨matrixCondition ⟨_, top⟩, (submoduleMatrix_3 ⟨_, top⟩).monoSubsetUnionLeft ⟨_, top⟩⟩
    ⟨matrixCondition_11 _, _, leTopMatrixCondition _⟩ (matrixCondition ⟨_, dependsOnForms s φ⟩) (formsInProof_5 s φ).comapBound 1).2
theorem formsIdentity {s t : Finset ℕ} {φ : FpDual p} (hs : LowStepFtopData s φ) (ht : LowStepFtopData t φ) :
    formsInProof_2 W ι s φ = formsInProof_2 W ι t φ := by
  have matrixEqFinitePlace : ∀ {s : Finset ℕ} (t : Finset ℕ), LowStepFtopData s φ → formsInProof_2 W ι (s ∪ t) φ = formsInProof_2 W ι s φ := fun {s} t hs => by
    rw [← Finset.union_sdiff_self_eq_union, formsInProof_2, formsIdentity_4 fun l hl => hs l (Finset.mem_sdiff.1 hl).2,
      unionIdentity_10, submoduleSizeIdentity_11 (dependsOnForms s φ) (disjointInProof_4 ι Finset.disjoint_sdiff), formsInProof_2]
  rw [← matrixEqFinitePlace t hs, ← matrixEqFinitePlace s ht, Finset.union_comm]
end DupNamespaceIsDenseTheory

end ArithmeticProofFramework.ResidueGeometry

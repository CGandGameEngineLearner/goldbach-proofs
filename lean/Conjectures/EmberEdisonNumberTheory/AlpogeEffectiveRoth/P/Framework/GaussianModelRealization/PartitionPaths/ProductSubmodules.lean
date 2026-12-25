module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.Coord
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable {Γ Δ Θ : Type}

namespace ExportDependsOnTheory
abbrev SizeCarrier_2 (I : Finset MixedAlphabetIndex) : Type := (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))

theorem submoduleSizeEqX (I : Finset MixedAlphabetIndex) (x : SizeCarrier_2 I) : submoduleSize I (extendByZero I x) = x :=
  funext fun n => dite_eq_left n.2

theorem submoduleSizeIdentity {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex)) (ω : MixedSampleSpace) :
    Z (extendByZero I (submoduleSize I ω)) = Z ω :=
  h fun _ hn => dite_eq_left hn

theorem dependsOnSubmoduleSize (I : Finset MixedAlphabetIndex) : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex) :=
  fun _ _ h => funext fun n => h n n.2

theorem locSubmoduleSize (I : Finset MixedAlphabetIndex) : Loc (submoduleSize I) := ⟨I, dependsOnSubmoduleSize I⟩

theorem dependsOnInProof_3 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {S : Set MixedAlphabetIndex} (h : DependsOn Z S) (h' : IsDeterminedBy Z' Z) :
    DependsOn Z' S := fun _ _ e => h' _ _ (h e)

theorem dependsOnInProof {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {I I' : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex))
    (h' : DependsOn Z' (I' : Set MixedAlphabetIndex)) : DependsOn (pairVariables Z Z') ((I ∪ I' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [show n ∈ I from hn]))
    (h' fun n hn => e n (by simp [show n ∈ I' from hn]))

theorem dependsOnGt (Z : MixedSampleSpace → Γ) (f : Γ → Δ) : IsDeterminedBy (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem existsPropext {Z : MixedSampleSpace → Γ} {A : MixedSampleSpace → Prop} (h : IsDeterminedBy A Z) : ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun a => ⟨ω, rfl, a⟩, fun ⟨ω', e, a⟩ => h ω' ω e ▸ a⟩⟩
end ExportDependsOnTheory

theorem dependsOnIffElimInr {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} :
    DependsOn Z (I : Set MixedAlphabetIndex) ↔ SamplePartition.IsSupportedOn (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h (ElimCondition.valuationBoundIff.1 e), fun h _ _ e => h (ElimCondition.valuationBoundIff.2 e)⟩

theorem Loc.rootSharpMordellConjecture {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) : Loc Z' :=
  h.imp fun _ hI => ExportDependsOnTheory.dependsOnInProof_3 hI h'
theorem Loc.comp {Z : MixedSampleSpace → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) := h.rootSharpMordellConjecture (ExportDependsOnTheory.dependsOnGt Z f)
theorem Loc.evalEqZero {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') : Loc (pairVariables Z Z') :=
  let ⟨_, hI⟩ := h
  let ⟨_, hI'⟩ := h'
  ⟨_, ExportDependsOnTheory.dependsOnInProof hI hI'⟩
theorem Loc.productSubmodules {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  have := Fintype.ofFinite σ
  choose I hI using h
  refine ⟨Finset.univ.biUnion I, fun ω ω' e => funext fun α => hI α fun n hn => e n ?_⟩
  exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hn⟩
theorem Loc.finiteDimensionalFieldRange {Z : MixedSampleSpace → Γ} (h : Loc Z) : (Set.range Z).Finite := by
  obtain ⟨I, hI⟩ := h
  refine (Set.finite_range fun x => Z (extendByZero I x)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨submoduleSize I ω, ExportDependsOnTheory.submoduleSizeIdentity hI ω⟩

theorem setoidEqElimInr (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : Setoid.ker (moveVar g Z) = SamplePartition.move g.1 (Setoid.ker Z) := rfl
theorem setoidIdentity (I : Finset MixedAlphabetIndex) : Setoid.ker (submoduleSize I) = coordinatePartition I := rfl
theorem setoidIff_2 {g : mixedRenamingGroup} {Z : MixedSampleSpace → Γ} : moveVar g Z = Z ↔ g ∈ adjoinLeSubmodule (Setoid.ker Z) := by
  refine ⟨fun h ω => ?_, fun h => funext fun ω => ?_⟩
  · simpa using (congrFun h (g.1 ω)).symm
  · simpa using (h (g.1.symm ω)).symm

namespace ExportDependsOnTheory
theorem locIdentity_4 (g h : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar (g * h) Z = moveVar g (moveVar h Z) := rfl
theorem zIdentity_4 (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g (moveVar g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)

theorem dependsOnInProof_5 {g : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (hg : Renaming g.1 I) {Z : MixedSampleSpace → Γ}
    (h : DependsOn Z (I : Set MixedAlphabetIndex)) : DependsOn (moveVar g Z) (I : Set MixedAlphabetIndex) :=
  fun _ _ e => h (ElimCondition.valuationBoundIff.1 (hg.fderivIdentity.2 _ _ (ElimCondition.valuationBoundIff.2 e)))

theorem polynomialNeNum {Z : MixedSampleSpace → Γ} (h : Loc Z) (g : mixedRenamingGroup) :
    ∃ I : Finset MixedAlphabetIndex, DependsOn Z (I : Set MixedAlphabetIndex) ∧ Renaming g.1 I := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJImpl⟩ := g.2
  exact ⟨I ∪ J, hI.mono (by simp), hJImpl.mono Finset.subset_union_right⟩

theorem existsDependsOn {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset MixedAlphabetIndex, DependsOn Z (I : Set MixedAlphabetIndex) ∧ DependsOn Z' (I : Set MixedAlphabetIndex) :=
  let ⟨I, hI⟩ := h.evalEqZero h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem measurableSubmoduleSize (I : Finset MixedAlphabetIndex) : Measurable (submoduleSize I) :=
  Measurable.of_eval fun n => measurable_pi_apply n.1

theorem submoduleSizeEqCard (I : Finset MixedAlphabetIndex) (x : SizeCarrier_2 I) :
    (productUniformMeasure.map (submoduleSize I)).real {x} = 1 / Fintype.card (SizeCarrier_2 I) := by
  have h : productUniformMeasure.map (submoduleSize I) = _ := Measure.infinitePi_map_restrict _
  rw [h, measureReal_def, Measure.pi_singleton]
  simp [ENNReal.toReal_prod]

theorem unfoldCardCongrGt {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun x => p (e x)) = ContinuousDifferentiableCondition.degreeOfEqMinpoly p := by
  classical
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e fun x => by simp
end ExportDependsOnTheory

theorem Loc.locInProof {Z : MixedSampleSpace → Γ} (h : Loc Z) (g : mixedRenamingGroup) : Loc (moveVar g Z) :=
  let ⟨I, hI, hg⟩ := ExportDependsOnTheory.polynomialNeNum h g
  ⟨I, ExportDependsOnTheory.dependsOnInProof_5 hg hI⟩

theorem submoduleSizeUnivEq {A : MixedSampleSpace → Prop} {I : Finset MixedAlphabetIndex} (h : DependsOn A (I : Set MixedAlphabetIndex)) : eventProbability A = sizeInProof_3 I A := by
  classical
  have e : {ω | A ω} = submoduleSize I ⁻¹' (Finset.univ.filter fun x => A (extendByZero I x) : Finset (ExportDependsOnTheory.SizeCarrier_2 I)) := by
    ext ω
    simp [ExportDependsOnTheory.submoduleSizeIdentity h]
  rw [eventProbability, e, ← map_measureReal_apply (ExportDependsOnTheory.measurableSubmoduleSize I) MeasurableSet.of_discrete, ← sum_measureReal_singleton]
  simp only [ExportDependsOnTheory.submoduleSizeEqCard, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  unfold sizeInProof_3 ContinuousDifferentiableCondition.degreeOfEqMinpoly
  congr

theorem locIdentity_2 (g : mixedRenamingGroup) {A : MixedSampleSpace → Prop} (h : Loc A) : eventProbability (moveVar g A) = eventProbability A := by
  obtain ⟨I, hI, hg⟩ := ExportDependsOnTheory.polynomialNeNum h g
  let f : ExportDependsOnTheory.SizeCarrier_2 I → ExportDependsOnTheory.SizeCarrier_2 I := fun x => submoduleSize I (g.1.symm (extendByZero I x))
  have inj : Function.Injective f := fun x y e => by
    have := hg.2 _ _ e
    rw [g.1.apply_symm_apply, g.1.apply_symm_apply] at this
    exact (ExportDependsOnTheory.submoduleSizeEqX I x).symm.trans (Eq.trans this (ExportDependsOnTheory.submoduleSizeEqX I y))
  rw [submoduleSizeUnivEq hI, submoduleSizeUnivEq (ExportDependsOnTheory.dependsOnInProof_5 hg hI), sizeInProof_3, sizeInProof_3,
    ← ExportDependsOnTheory.unfoldCardCongrGt (Equiv.ofBijective f inj.bijective_of_finite) fun x => A (extendByZero I x)]
  exact congrArg ContinuousDifferentiableCondition.degreeOfEqMinpoly (funext fun x => (ExportDependsOnTheory.submoduleSizeIdentity hI _).symm)

namespace ExportDependsOnTheory
theorem valueNonneg_6 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := measureReal_nonneg
theorem oneBound_8 (A : MixedSampleSpace → Prop) : eventProbability A ≤ 1 := measureReal_le_one
theorem propextSubmoduleEq {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : eventProbability A = eventProbability B :=
  congrArg eventProbability (funext fun ω => propext (h ω))
theorem oneIdentity_10 {A : MixedSampleSpace → Prop} (h : ∀ ω, A ω) : eventProbability A = 1 := by
  rw [eventProbability, Set.eq_univ_of_forall (s := {ω | A ω}) h, probReal_univ]
theorem valueEqZero_26 {A : MixedSampleSpace → Prop} (h : ∀ ω, ¬ A ω) : eventProbability A = 0 := by
  rw [eventProbability, Set.eq_empty_of_forall_notMem (s := {ω | A ω}) h, measureReal_empty]

theorem measurableSetInProof_2 {A : MixedSampleSpace → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  have e : {ω | A ω} = submoduleSize I ⁻¹' {x | A (extendByZero I x)} := by
    ext ω
    simp [submoduleSizeIdentity hI]
  exact e ▸ measurableSubmoduleSize I MeasurableSet.of_discrete

theorem valuePos_22 {A : MixedSampleSpace → Prop} (h : Loc A) {ω : MixedSampleSpace} (hω : A ω) : 0 < eventProbability A := by
  classical
  obtain ⟨I, hI⟩ := h
  rw [submoduleSizeUnivEq hI, sizeInProof_3, ContinuousDifferentiableCondition.degreeOfEqMinpoly]
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨submoduleSize I ω, ?_⟩)) (Nat.cast_pos.2 Fintype.card_pos)
  simpa [submoduleSizeIdentity hI] using hω

theorem sumIdentity_27 {Z : MixedSampleSpace → Γ} {A : MixedSampleSpace → Prop} (hZImpl : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, eventProbability (fun ω => Z ω = c ∧ A ω) = eventProbability A := by
  have e : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := by
    ext ω
    simpa using hs ω
  rw [eventProbability, e, measureReal_biUnion_finset]
  · rfl
  · exact fun c _ c' _ ne => Set.disjoint_left.2 fun ω h h' => ne (h.1.symm.trans h'.1)
  · exact fun c _ => measurableSetInProof_2 ((hZImpl.evalEqZero hA).comp fun x => x.1 = c ∧ x.2)

open Classical in
theorem filterIdentity_3 {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    eventProbability (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, eventProbability fun ω => Z ω = c := by
  rw [← sumIdentity_27 (A := fun ω => P (Z ω)) hZImpl (hZImpl.comp P) (s := s.filter P) fun ω h => Finset.mem_filter.2 ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => propextSubmoduleEq fun ω => ⟨And.left, fun e => ⟨e, ?_⟩⟩
  exact (e ▸ (Finset.mem_filter.1 hc).2 : P (Z ω))

theorem separableEqEval {Z : MixedSampleSpace → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.finiteDimensionalFieldRange.toFinset, fun ω => by simp⟩

theorem iccEqW {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, eventProbability (fun ω => Z ω = c) = 1 := by
  have h := sumIdentity_27 (A := fun _ => True) hZImpl (hZImpl.comp fun _ => True) (s := s) fun ω _ => hs ω
  rw [oneIdentity_10 fun _ => trivial] at h
  simpa using h

theorem filterIdentityUnivGt [Fintype Γ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (P : Γ → Prop) : eventProbability (fun ω => P (E ω)) = ContinuousDifferentiableCondition.degreeOfEqMinpoly P := by
  rw [filterIdentity_3 h.1 P (s := Finset.univ) fun _ => Finset.mem_univ _, ContinuousDifferentiableCondition.degreeOfEqMinpoly]
  simp [h.2, div_eq_mul_inv]

theorem mulIdentity_115 {A A' : MixedSampleSpace → Prop} {I I' : Finset MixedAlphabetIndex} (h : DependsOn A (I : Set MixedAlphabetIndex))
    (h' : DependsOn A' (I' : Set MixedAlphabetIndex)) (hd : Disjoint I I') : eventProbability (fun ω => A ω ∧ A' ω) = eventProbability A * eventProbability A' := by
  have coords : ProbabilityTheory.iIndepFun (fun n (ω : MixedSampleSpace) => ω n) productUniformMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have ind := (coords.indepFun_finset I I' hd measurable_pi_apply).measure_inter_preimage_eq_mul
    {x | A (extendByZero I x)} {x | A' (extendByZero I' x)} MeasurableSet.of_discrete MeasurableSet.of_discrete
  have e : (fun (ω : MixedSampleSpace) (n : I) => ω n) ⁻¹' {x | A (extendByZero I x)} = {ω | A ω} :=
    Set.ext fun ω => (submoduleSizeIdentity h ω).to_iff
  have e' : (fun (ω : MixedSampleSpace) (n : I') => ω n) ⁻¹' {x | A' (extendByZero I' x)} = {ω | A' ω} :=
    Set.ext fun ω => (submoduleSizeIdentity h' ω).to_iff
  rw [e, e'] at ind
  exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul
end ExportDependsOnTheory

end ArithmeticProofFramework.ResidueGeometry

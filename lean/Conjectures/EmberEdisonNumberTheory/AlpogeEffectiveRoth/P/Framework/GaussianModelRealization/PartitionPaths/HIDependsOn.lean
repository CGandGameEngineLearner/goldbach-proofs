module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable {Γ Δ Θ : Type}

namespace ExportDependsOnTheory
theorem sizeCarrierIdentity_2 {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex)) (P : Γ → Prop) :
    eventProbability (fun ω => P (Z ω)) = ContinuousDifferentiableCondition.degreeOfEqMinpoly fun x : SizeCarrier_2 I => P (Z (extendByZero I x)) :=
  submoduleSizeUnivEq (dependsOnInProof_3 h (dependsOnGt Z P))

theorem sizeCarrierIdentity {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex)) :
    H Z = ContinuousDifferentiableCondition.H fun x : SizeCarrier_2 I => Z (extendByZero I x) := by
  classical
  rw [H, ContinuousDifferentiableCondition.H, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun x : SizeCarrier_2 I => Z (extendByZero I x))]
  · exact Finset.sum_congr (by congr) fun c _ => congrArg _ (sizeCarrierIdentity_2 h (· = c))
  · intro c hc
    by_contra hc'
    refine hc ((congrArg _ (valueEqZero_26 fun ω e => hc' ?_)).trans Real.negMulLog_zero)
    exact Finset.mem_image.2 ⟨submoduleSize I ω, Finset.mem_univ _, (submoduleSizeIdentity h ω).trans e⟩

theorem dependsOnInProof_9 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {S : Set MixedAlphabetIndex} (h : DependsOn Z S) (h' : DependsOn Z' S) :
    DependsOn (pairVariables Z Z') S := fun _ _ e => Prod.ext (h e) (h' e)
end ExportDependsOnTheory

theorem setoidIdentity_13 {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex)) : H Z = partitionEntropy I (Setoid.ker Z) := by
  rw [ExportDependsOnTheory.sizeCarrierIdentity h, sizeGtQuotient]
  exact ContinuousDifferentiableCondition.leAntisymmUnfoldEq fun _ _ => Quotient.eq
theorem valueNonneg_20 (Z : MixedSampleSpace → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ => Real.negMulLog_nonneg (ExportDependsOnTheory.valueNonneg_6 _) (ExportDependsOnTheory.oneBound_8 _)
theorem IsUniformLocal.H [Fintype Γ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h.1
  rw [ExportDependsOnTheory.sizeCarrierIdentity hI]
  exact ContinuousDifferentiableCondition.logIdentity_4 fun c => (ExportDependsOnTheory.sizeCarrierIdentity_2 hI (· = c)).symm.trans (h.2 c)
theorem logIdentityCardBoundLe {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [ExportDependsOnTheory.sizeCarrierIdentity hI, ExportDependsOnTheory.sizeCarrierIdentity (ExportDependsOnTheory.dependsOnInProof_3 hI h')]
  exact ContinuousDifferentiableCondition.leAntisymmLe fun _ _ => h' _ _
theorem addBound_24 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') : H (pairVariables Z Z') ≤ H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := ExportDependsOnTheory.existsDependsOn h h'
  rw [ExportDependsOnTheory.sizeCarrierIdentity hI, ExportDependsOnTheory.sizeCarrierIdentity hI', ExportDependsOnTheory.sizeCarrierIdentity (ExportDependsOnTheory.dependsOnInProof_9 hI hI')]
  exact ContinuousDifferentiableCondition.addBound_24 _ _
theorem Indep.H {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') : H (pairVariables Z Z') = H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := ExportDependsOnTheory.existsDependsOn h.1 h.2.1
  rw [ExportDependsOnTheory.sizeCarrierIdentity hI, ExportDependsOnTheory.sizeCarrierIdentity hI', ExportDependsOnTheory.sizeCarrierIdentity (ExportDependsOnTheory.dependsOnInProof_9 hI hI')]
  refine ContinuousDifferentiableCondition.addIdentity_173 fun a b => ?_
  rw [← ExportDependsOnTheory.sizeCarrierIdentity_2 hI (· = a), ← ExportDependsOnTheory.sizeCarrierIdentity_2 hI' (· = b), ← h.2.2]
  exact (ExportDependsOnTheory.sizeCarrierIdentity_2 (ExportDependsOnTheory.dependsOnInProof_9 hI hI') fun x => x.1 = a ∧ x.2 = b).symm
theorem subLeBinEntropy {Z Z' : MixedSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (pairVariables Z Z') - H Z' ≤ Real.binEntropy (eventProbability fun ω => Z ω ≠ Z' ω) + (eventProbability fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := ExportDependsOnTheory.existsDependsOn h h'
  have binEntropyBound := ContinuousDifferentiableCondition.binEntropyBound_4 (fun x : ExportDependsOnTheory.SizeCarrier_2 I => Z (extendByZero I x)) (fun x => Z' (extendByZero I x)) id h.finiteDimensionalFieldRange.toFinset
    fun x => by simp
  have log : Real.log h.finiteDimensionalFieldRange.toFinset.card ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.finiteDimensionalFieldRange ▸ hN))
  rw [ExportDependsOnTheory.sizeCarrierIdentity hI', ExportDependsOnTheory.sizeCarrierIdentity (ExportDependsOnTheory.dependsOnInProof_9 hI hI'),
    ExportDependsOnTheory.sizeCarrierIdentity_2 (ExportDependsOnTheory.dependsOnInProof_9 hI hI') fun x => x.1 ≠ x.2]
  exact binEntropyBound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (ContinuousDifferentiableCondition.valueNonneg_6 _)))
theorem binEntropyBound_2 [Fintype Γ] {Z : MixedSampleSpace → Γ} (h : Loc Z) (c₀ : Γ) : H Z ≤ Real.binEntropy (eventProbability fun ω => Z ω ≠ c₀) +
    (eventProbability fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  have binEntropyBound := ContinuousDifferentiableCondition.binEntropyBound (fun x : ExportDependsOnTheory.SizeCarrier_2 I => Z (extendByZero I x)) (fun _ => ()) fun _ => c₀
  have unit : ContinuousDifferentiableCondition.H (fun _ : ExportDependsOnTheory.SizeCarrier_2 I => ()) ≤ 0 := by simpa using ContinuousDifferentiableCondition.logBound_3 fun _ : ExportDependsOnTheory.SizeCarrier_2 I => ()
  have mono : ContinuousDifferentiableCondition.H (fun x : ExportDependsOnTheory.SizeCarrier_2 I => Z (extendByZero I x)) ≤ ContinuousDifferentiableCondition.H fun x : ExportDependsOnTheory.SizeCarrier_2 I => (Z (extendByZero I x), ()) :=
    ContinuousDifferentiableCondition.leAntisymmLe fun _ _ => congrArg Prod.fst
  rw [ExportDependsOnTheory.sizeCarrierIdentity hI, ExportDependsOnTheory.sizeCarrierIdentity_2 hI (· ≠ c₀)]
  rw [ContinuousDifferentiableCondition.negMulLogInProof_2] at binEntropyBound
  linarith

end ArithmeticProofFramework.ResidueGeometry

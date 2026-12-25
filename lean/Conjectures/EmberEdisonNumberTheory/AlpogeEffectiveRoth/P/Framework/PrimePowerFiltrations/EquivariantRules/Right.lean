module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DependsOnIndATheory
open RadialMetricAction IsCompleteCAT0
variable {Γ Δ Θ : Type}

theorem submoduleInjectiveSubmodule (Z : MixedSampleSpace → Γ) : IsDeterminedBy Z Z := fun _ _ e => e
theorem submoduleInjective (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z (pairVariables Z Z') := fun _ _ e => congrArg Prod.fst e
theorem submoduleInjective_2 (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z' (pairVariables Z Z') := fun _ _ e => congrArg Prod.snd e
theorem dependsOnGt (f : Γ → Δ) (Z : MixedSampleSpace → Γ) : IsDeterminedBy (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem indepInProof_14 {Z : MixedSampleSpace → Γ} {Y : MixedSampleSpace → Δ} {Y' : MixedSampleSpace → Θ} (h : Indep Z (pairVariables Y Y')) : Indep Z Y :=
  h.mono (submoduleInjectiveSubmodule Z) (submoduleInjective Y Y')
theorem indepInProof_13 {Z : MixedSampleSpace → Γ} {Y : MixedSampleSpace → Δ} {Y' : MixedSampleSpace → Θ} (h : Indep Z (pairVariables Y Y')) : Indep Z Y' :=
  h.mono (submoduleInjectiveSubmodule Z) (submoduleInjective_2 Y Y')

theorem pairwiseGtDisjoint {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') : ∃ (g : mixedRenamingGroup) (I I' : Finset MixedAlphabetIndex),
    Disjoint I I' ∧ DependsOn (moveVar g Z) (I : Set MixedAlphabetIndex) ∧ DependsOn (moveVar g Z') (I' : Set MixedAlphabetIndex) := by
  obtain ⟨B, hB, hB'⟩ := h.rangeIdentity
  have back : ∀ {Θ : Type} {Y : SamplePartition MixedAlphabetIndex} {V : MixedSampleSpace → Θ}, Y.move B.g.1 ≤ Setoid.ker V →
      Y ≤ Setoid.ker (moveVar B.g⁻¹ V) := fun {_ Y V} e => by
    rw [← SamplePartition.moveIff B.g.1, setoidEqElimInr, ← SamplePartition.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact e
  obtain ⟨A, hA⟩ := (hB'.1.locInProof B.g⁻¹).existsElimInrSubring
  exact ⟨B.g⁻¹, B.I, A \ B.I, Finset.disjoint_sdiff, dependsOnIffElimInr.2 (back hB),
    dependsOnIffElimInr.2 ((valuationBoundIdentity_8 A B.I).le.trans (sup_le hA (back hB'.2)))⟩

theorem dependsOnInProof_6 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {I : Set MixedAlphabetIndex} (h : DependsOn Z I) (h' : IsDeterminedBy Z' Z) :
    DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem locInProof_14 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : IsDeterminedBy Z' Z) (g : mixedRenamingGroup) : IsDeterminedBy (moveVar g Z') (moveVar g Z) :=
  fun _ _ e => h _ _ e

variable [Fintype Γ]
theorem algebraicNumbersEqConj {E E' : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') (h : Indep E Z) (h' : Indep E' Z) :
    ∃ g : mixedRenamingGroup, moveVar g E = E' ∧ moveVar g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (hE.1.evalEqZero h.2.1) (hEImpl.1.evalEqZero h.2.1) fun c => by
    simp only [Prod.ext_iff]
    rw [h.2.2, h'.2.2, hE.2, hEImpl.2]
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

theorem conjHEEq {K : Type} [Field K] {W : GaussianGeometry K} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {E E' : MixedSampleSpace → Γ}
    (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') : radius (x E) = radius (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 hEImpl.1 fun c => by rw [hE.2, hEImpl.2]
  rw [← hx g E hE, radius, radius, ← dist_smul g, valueEqZero_4]

variable [AddCommGroup Γ]
theorem shift {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z) (κ : Δ → Γ) :
    IsUniformLocal (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.mvPolynomialDvdAeval hE fun z => Equiv.addRight (κ z)

structure LeadInlCarrier (A D : MixedSampleSpace → Γ) (Z : MixedSampleSpace → Δ) : Prop where
  indAInProof : IsUniformLocal A
  indAInProof_2 : IsUniformLocal D
  indA : Indep A (pairVariables D Z)
  valueEqZero_69 : Indep D Z

theorem qEqZero {A : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hA : IsUniformLocal A) (h : Indep A Z) : ∃ D, LeadInlCarrier A D Z := by
  obtain ⟨D, hD, ind⟩ := isRatLeSqrt Γ (hA.1.evalEqZero h.2.1)
  exact ⟨D, hA, hD, (ind.elimInProof h).2, indepInProof_13 ind⟩

namespace LeadInlCarrier
variable {A D : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : LeadInlCarrier A D Z)
include h
omit [AddCommGroup Γ] in
theorem indepInProof_8 : Indep D (pairVariables A Z) := (h.indA.elimInProof h.valueEqZero_69).2
omit [AddCommGroup Γ] in
theorem indepInProof_21 : Indep A Z := indepInProof_13 h.indA
omit [AddCommGroup Γ] in
theorem valuationIdentity_2 : IsUniformLocal (pairVariables A D) := indepIff.2 ⟨h.indAInProof, h.indAInProof_2, indepInProof_14 h.indA⟩
theorem left (κ : Γ × Δ → Γ) : LeadInlCarrier (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  ⟨(shift h.indAInProof h.indA κ).1, h.indAInProof_2, (shift h.indAInProof h.indA κ).2, h.valueEqZero_69⟩
theorem right (κ : Δ → Γ) : LeadInlCarrier A (fun ω => D ω + κ (Z ω)) Z :=
  ⟨h.indAInProof, (shift h.indAInProof_2 h.valueEqZero_69 κ).1,
    h.indA.mono (submoduleInjectiveSubmodule A) (dependsOnGt (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (pairVariables D Z)),
    (shift h.indAInProof_2 h.valueEqZero_69 κ).2⟩
end LeadInlCarrier

end ArithmeticProofFramework.ResidueGeometry.DependsOnIndATheory

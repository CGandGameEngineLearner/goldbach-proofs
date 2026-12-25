module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
set_option warn.classDefReducibility false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry

abbrev MixedSampleSpace := SampleSpace MixedAlphabetIndex
abbrev mixedRenamingGroup := renamingGroup MixedAlphabetIndex
def coordinateUniformMeasure (m : MixedAlphabetIndex) : Measure (Fin (CoordinateAlphabet.size m)) :=
  Measure.uniformOfFinset Finset.univ

instance (m : MixedAlphabetIndex) : IsProbabilityMeasure (coordinateUniformMeasure m) where
  measure_univ := by
    have hsize : 0 < CoordinateAlphabet.size m := by
      change 0 < m.1 + 2
      omega
    rw [coordinateUniformMeasure, Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self, hsize.ne']

@[simp] theorem coordinateUniformMeasure_singleton (m : MixedAlphabetIndex)
    (x : Fin (CoordinateAlphabet.size m)) :
    coordinateUniformMeasure m {x} = ((CoordinateAlphabet.size m : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [coordinateUniformMeasure]

def productUniformMeasure : Measure MixedSampleSpace :=
  Measure.infinitePi coordinateUniformMeasure
instance : IsProbabilityMeasure productUniformMeasure := by unfold productUniformMeasure; infer_instance
def eventProbability (A : MixedSampleSpace → Prop) : ℝ := productUniformMeasure.real {ω | A ω}
open Classical in
def sizeInProof_3 (I : Finset MixedAlphabetIndex) (A : MixedSampleSpace → Prop) : ℝ :=
  ContinuousDifferentiableCondition.degreeOfEqMinpoly fun x : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex)) => A (extendByZero I x)

section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : MixedSampleSpace → Γ) : Prop := ∃ I : Finset MixedAlphabetIndex, DependsOn Z (I : Set MixedAlphabetIndex)
abbrev pairVariables (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : MixedSampleSpace → Γ × Δ := fun ω => (Z ω, Z' ω)
abbrev moveVar (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : MixedSampleSpace → Γ := Z ∘ g.1.symm
def submoduleSize (I : Finset MixedAlphabetIndex) : MixedSampleSpace → ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) := fun ω n => ω n
def IsUniformLocal [Fintype Γ] (E : MixedSampleSpace → Γ) : Prop := Loc E ∧ ∀ c, eventProbability (fun ω => E ω = c) = 1 / Fintype.card Γ
def Indep (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : Prop :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, eventProbability (fun ω => Z ω = c ∧ Z' ω = z) = eventProbability (fun ω => Z ω = c) * eventProbability (fun ω => Z' ω = z)
def MutuallyIndependent {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, MixedSampleSpace → Γ α) : Prop :=
  (∀ α, Loc (Z α)) ∧ ∀ c : ∀ α, Γ α, eventProbability (fun ω => ∀ α, Z α ω = c α) = ∏ α, eventProbability (fun ω => Z α ω = c α)
def ConditionallyIndependent (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) (E : MixedSampleSpace → Θ) : Prop :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, eventProbability (fun ω => Z ω = c ∧ Z' ω = z ∧ E ω = e) * eventProbability (fun ω => E ω = e) =
    eventProbability (fun ω => Z ω = c ∧ E ω = e) * eventProbability (fun ω => Z' ω = z ∧ E ω = e)
def SameLaw (Z Z' : MixedSampleSpace → Γ) : Prop := ∀ c, eventProbability (fun ω => Z ω = c) = eventProbability (fun ω => Z' ω = c)
def IsDeterminedBy (Z' : MixedSampleSpace → Δ) (Z : MixedSampleSpace → Γ) : Prop := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
def H (Z : MixedSampleSpace → Γ) : ℝ := ∑ᶠ c, Real.negMulLog (eventProbability fun ω => Z ω = c)
def SubmoduleCondition_3 [Fintype Γ] [Fintype Δ] (f : Γ → Δ) : Prop :=
  ∀ c, Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ
end Defs

def equivPerm_4 (τ : ℕ → Equiv.Perm ℕ) (n : MixedAlphabetIndex) : MixedAlphabetIndex := (n.1, τ n.1 n.2)
def equivPerm_7 (τ : ℕ → Equiv.Perm ℕ) : Equiv.Perm MixedSampleSpace where
  toFun ω n := ω (n.1, (τ n.1).symm n.2)
  invFun ω n := ω (n.1, τ n.1 n.2)
  left_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).symm_apply_apply n.2)
  right_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).apply_symm_apply n.2)
def EquivPermCondition (g : mixedRenamingGroup) (I I' : Finset MixedAlphabetIndex) : Prop :=
  ∃ τ : ℕ → Equiv.Perm ℕ, g.1 = equivPerm_7 τ ∧ (∀ n, equivPerm_4 τ (equivPerm_4 τ n) = n) ∧ I.image (equivPerm_4 τ) = I' ∧
    ∀ n, n ∉ I → n ∉ I' → equivPerm_4 τ n = n

structure FamElimInrDepNilData where
  g : mixedRenamingGroup
  I : Finset MixedAlphabetIndex
namespace FamElimInrDepNilData
def existsArithmeticAbelianHeights (B : FamElimInrDepNilData) : SamplePartition MixedAlphabetIndex := SamplePartition.move B.g.1 (coordinatePartition B.I)
def evalEqFderiv (B : FamElimInrDepNilData) : SamplePartition MixedAlphabetIndex := SamplePartition.move B.g.1 (outsidePartition B.I)
def Is {Γ : Type} (B : FamElimInrDepNilData) (Z : MixedSampleSpace → Γ) : Prop := Setoid.ker Z = B.existsArithmeticAbelianHeights
def SetoidKerCondition {Γ : Type} (B : FamElimInrDepNilData) (Z : MixedSampleSpace → Γ) : Prop := B.existsArithmeticAbelianHeights ≤ Setoid.ker Z
def LocSetoidCondition {Γ : Type} (B : FamElimInrDepNilData) (Z : MixedSampleSpace → Γ) : Prop := Loc Z ∧ B.evalEqFderiv ≤ Setoid.ker Z
def move (g : mixedRenamingGroup) (B : FamElimInrDepNilData) : FamElimInrDepNilData := ⟨g * B.g, B.I⟩
def cardLeMul (I : Finset MixedAlphabetIndex) : FamElimInrDepNilData := ⟨1, I⟩
def ArithmeticCondition (B B₁ B₂ : FamElimInrDepNilData) : Prop :=
  ∃ (g : mixedRenamingGroup) (I₁ I₂ : Finset MixedAlphabetIndex), Disjoint I₁ I₂ ∧ B₁.existsArithmeticAbelianHeights = (FamElimInrDepNilData.mk g I₁).existsArithmeticAbelianHeights ∧ B₁.evalEqFderiv = (FamElimInrDepNilData.mk g I₁).evalEqFderiv ∧
    B₂.existsArithmeticAbelianHeights = (FamElimInrDepNilData.mk g I₂).existsArithmeticAbelianHeights ∧ B₂.evalEqFderiv = (FamElimInrDepNilData.mk g I₂).evalEqFderiv ∧
    B.existsArithmeticAbelianHeights = (FamElimInrDepNilData.mk g (I₁ ∪ I₂)).existsArithmeticAbelianHeights ∧ B.evalEqFderiv = (FamElimInrDepNilData.mk g (I₁ ∪ I₂)).evalEqFderiv
end FamElimInrDepNilData

def coordIndex (q l : ℕ) : MixedAlphabetIndex := (q - 2, l)
def coordVar (q l : ℕ) : MixedSampleSpace → ZMod q := fun ω => ((ω (coordIndex q l) : ℕ) : ZMod q)

end ArithmeticProofFramework.ResidueGeometry

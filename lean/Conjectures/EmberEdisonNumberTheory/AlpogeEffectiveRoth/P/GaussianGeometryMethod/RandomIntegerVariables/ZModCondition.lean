import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.Polynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.MeasureProdCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

abbrev submoduleInProof_63 := MixedSampleSpace → ℤ

variable {σ τ : Type} [Fintype σ] [Fintype τ]

def measureInProof_12 (Z : σ → submoduleInProof_63) : Measure (σ → ℤ) := productUniformMeasure.map fun ω α => Z α ω

def LocMeasureCondition_4 (Z : σ → submoduleInProof_63) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ fderivEqAdd (measureInProof_12 Z) (Measure.pi fun α => measureInProof_4 (z α)) ≤ π

def PosCardLeCardVectorData (X : submoduleInProof_63) (x π : ℝ) : Prop := Loc X ∧ fderivEqAdd (productUniformMeasure.map X) (measureInProof_4 x) ≤ π

def ExplicitBoundsCondition (Z Z' : σ → submoduleInProof_63) (π : ℝ) : Prop :=
  eventProbability (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π

def MeasureMeasureCondition (Z : σ → submoduleInProof_63) (Q : σ → ℕ) (π : ℝ) : Prop :=
  fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => measureInProof_6 (Q α : ℤ)) ≤ π

def submoduleInProof_91 (g : subgroupEquiv) (Z : σ → submoduleInProof_63) : σ → submoduleInProof_63 := fun α => moveVar g (Z α)

def submoduleInProof_131 [DecidableEq σ] (Z : σ → submoduleInProof_63) (α γ : σ) (β χ : ℤ) : σ → submoduleInProof_63 :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω

def DependsOnMeasureCondition_2 (V : τ → submoduleInProof_63) (w : τ → ℝ) (I' : Finset MixedAlphabetIndex) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set MixedAlphabetIndex)) ∧ measureInProof_12 V = Measure.pi fun β => measureInProof_4 (w β)

def ZModCondition_2 [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → submoduleInProof_63) (E : σ → MixedSampleSpace → ZMod q) (p : ℝ) :
    Prop :=
  IsUniformLocal (fun ω α => E α ω) ∧ eventProbability (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end ExplicitBounds

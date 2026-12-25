import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.ContinuousGtSupIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.ValueNonpos
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.Shift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.IhAtom
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.RelGrpOver
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.RepFactorization
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.AtomToRealNonnegTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules RadialMetricAction RealValuedLattice
open ArithmeticProofFramework.Ultralimits.IndepCondition (valueEqZero_7)

def logFactorization_2 (A : ArithmeticGaussianGeometry) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ (φ * m.factorization ℓ) U U'

def primesLog_4 (A : ArithmeticGaussianGeometry) (U U' : A.M.Sub Unit) : ℝ :=
  ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U'

def submoduleInProof_468 {α : Type} : submoduleInProof_6 α → ℕ
  | .atom _ => 1
  | .sup x y => submoduleInProof_468 x + submoduleInProof_468 y
  | .inf x y => submoduleInProof_468 x + submoduleInProof_468 y

def submoduleInProof_464 {α : Type} (g : α → ℝ) : submoduleInProof_6 α → ℝ
  | .atom a => g a
  | .sup x y => submoduleInProof_464 g x + submoduleInProof_464 g y
  | .inf x y => submoduleInProof_464 g x + submoduleInProof_464 g y

def submoduleInProof_298 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : submoduleInProof_6 α → ℝ
  | .atom _ => 0
  | .sup x y => submoduleInProof_298 A P f x + submoduleInProof_298 A P f y + A.localJoinDefect P (x.eval f) (y.eval f)
  | .inf x y => submoduleInProof_298 A P f x + submoduleInProof_298 A P f y + A.localJoinDefect P (x.eval f) (y.eval f)

def SubLogFactorizationCondition_2 : Prop := ∀ (A : ArithmeticGaussianGeometry) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ logFactorization_2 A m φ U U' ∧ logFactorization_2 A m φ U U' ≤ Real.log m * φ * rel U U'

def SubLogFactorizationCondition : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (m : ℕ) (φ : ℝ) (U U' hGt_10 : A.M.Sub Unit), 0 ≤ φ →
    logFactorization_2 A m φ U hGt_10 ≤ logFactorization_2 A m φ U U' + logFactorization_2 A m φ U' hGt_10

def SubPrimesLogCondition : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (U U' : A.M.Sub Unit), A.IsStepGenerated U → A.IsStepGenerated U' →
    0 ≤ primesLog_4 A U U' ∧ primesLog_4 A U U' ≤ 4 - d.deg U - d.deg U' ∧
    d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def SubSubmoduleCondition_2 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : submoduleInProof_6 α),
    x.ForAllDataInProof (fun a => A.IsStepGenerated (f a) ∧ -D ≤ d.deg (f a)) →
      A.IsStepGenerated (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ submoduleInProof_468 x * (D + 4)

def PrimesSummableCondition : Prop :=
  ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
    ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def PrimesLogCondition_9 : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ),
  (∀ P ∈ s, 0 ≤ f P) → ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def SubSubmoduleCondition_5 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : submoduleInProof_6 α),
    x.ForAllDataInProof (fun a => A.IsStepGenerated (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ submoduleInProof_468 x * (4 + submoduleInProof_468 x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → submoduleInProof_298 A P f x ≤ submoduleInProof_468 x * η

def PrimesSubCondition_23 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (_ : ArakelovDegree A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.IsStepGenerated U → A.IsStepGenerated U' →
    rankDistance (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.localJoinDefect P U U' ∧
    rankDistance (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.localJoinDefect P U U'

def PrimesSubCondition_19 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (_ : ArakelovDegree A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
    (V : α → (A.res P).M.Sub Unit) (x : submoduleInProof_6 α), x.ForAllDataInProof (fun a => A.IsStepGenerated (f a)) →
    rankDistance (A.red P (x.eval f)) (x.eval V) ≤
      submoduleInProof_464 (fun a => rankDistance (A.red P (f a)) (V a)) x + submoduleInProof_298 A P f x

def SubSubmoduleCondition_3 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : submoduleInProof_6 α),
    x.ForAllDataInProof (fun a => A.IsStepGenerated (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ submoduleInProof_468 x * (4 + submoduleInProof_468 x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
        rankDistance (A.red P (x.eval f)) (x.eval V) ≤
          submoduleInProof_464 (fun a => rankDistance (A.red P (f a)) (V a)) x + submoduleInProof_468 x * η

def SqrtCondition_16 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |gaussianRealReal d b - gaussianRealReal d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def GaussianRealStepCondition : Prop := ∀ (L : Type) [CompleteRankLattice L] (y : L2Filtration L) (v : ℝ≥0), 0 < v →
  y.rankMeasure = ProbabilityTheory.gaussianReal 0 v →
    ∀ c : ℝ, val (y.step c) = gaussianRealReal (Real.sqrt v) c

def GaussianRealDistCondition_2 : Prop :=
  ∀ (L : Type) [CompleteRankLattice L] (x w : L2Filtration L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
    w.rankMeasure = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
    rankDistance (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def PrimesResCondition_3 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ),
    0 < v → 0 < r → w.rankMeasure = ProbabilityTheory.gaussianReal 0 v →
    dist (A.reduceFiltration P y) w ≤ e →
    rankDistance (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def SqrtConditionCondition_5 : Prop :=
  SubLogFactorizationCondition_2 ∧ SubLogFactorizationCondition ∧ SubPrimesLogCondition ∧ SubSubmoduleCondition_2 ∧
    PrimesSummableCondition ∧ PrimesLogCondition_9 ∧ SubSubmoduleCondition_5 ∧ PrimesSubCondition_23 ∧ PrimesSubCondition_19 ∧
    SubSubmoduleCondition_3 ∧ SqrtCondition_16 ∧ GaussianRealStepCondition ∧ GaussianRealDistCondition_2 ∧
    PrimesResCondition_3

end ExplicitBounds.AtomToRealNonnegTheory

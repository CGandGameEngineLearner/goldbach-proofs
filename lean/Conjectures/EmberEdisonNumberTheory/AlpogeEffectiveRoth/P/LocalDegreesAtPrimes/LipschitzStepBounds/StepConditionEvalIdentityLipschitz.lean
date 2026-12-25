import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop4
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.PrimesIsCoprimeCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.LinearMapMulLeft
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.MidLeMinIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.LatticeSystem
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.SqrtConditionCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimesStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

def degLog (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ :=
  d.deg T + Real.log q * A.grpOverPrimes q T n

def logInProof_34 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ :=
  d.D y - Real.log q * (A.pl q).b y n

def logInProof_60 (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  AtomToRealNonnegTheory.primesLog_4 A U U' - Real.log q * A.localJoinDefect q U U'

def logInProof_69 {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.ringHomBound (0, 1)) + 186 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)

abbrev subInProof_99 (A : ArithmeticGaussianGeometry) (g : renamingGroup MixedAlphabetIndex) (T : A.M.Sub Unit) : A.M.Sub Unit :=
  (A.act.hom g).app Unit T

def matrixSupportMonomial {A : ArithmeticGaussianGeometry} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).isUnitIffEval x) - conePairing x.shiftByNegFirstMoment z.shiftByNegFirstMoment

def StepCondition_10 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (E : SupportMonomialDataMatrixDegData A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
    (u : ℤ) ∣ s → E.subalgebraMvPolynomial (0, 1) → E.subalgebraMvPolynomial ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * AtomToRealNonnegTheory.logFactorization_2 A u G ((E.ringHomBound (0, 1)).step a) ((E.ringHomBound ((s : ℚ), 1)).step ((a : ℝ) -
          G * k)) ≤
        logInProof_69 d E

def PrimesSubgroupEquivCondition_4 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (q : Nat.Primes) (g : renamingGroup MixedAlphabetIndex) (n : A.X q),
    (∀ T, A.grpOverPrimes q (subInProof_99 A g T) (g • n) = A.grpOverPrimes q T n) ∧
    (∀ T, A.IsStepGenerated T → degLog d q (g • n) (subInProof_99 A g T) = degLog d q n T) ∧
    (∀ y, A.IsFiniteStepGenerated y → logInProof_34 d q (g • n) (A.toGaussianGeometry.actFiltration g y) = logInProof_34 d q n y) ∧
    ∀ y z, A.scalarColumnImage q (A.toGaussianGeometry.actFiltration g y) (A.toGaussianGeometry.actFiltration g z) = A.scalarColumnImage q y z

def PrimesIntegralIdentityCondition_5 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).integralIdentity n = 0 →
    (A.pl q).integralIdentity n' = 0 →
    (∀ T, |degLog d q n T - degLog d q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |logInProof_34 d q n y - logInProof_34 d q n' y| ≤ Real.log q * (radius y.shiftByNegFirstMoment * dist n n')) ∧
    (∀ S T : A.M.Sub Unit, |A.grpOverPrimes q S n - A.grpOverPrimes q T n| ≤ √(RealValuedLattice.rankDistance S T) * dist n L2Point.o) ∧
    (∀ y, A.IsFiniteStepGenerated y → -logInProof_34 d q n y ≤ Real.log q * dist n L2Point.o * radius y.shiftByNegFirstMoment) ∧
    ∀ y w : A.M.F, logInProof_34 d q ((A.pl q).isUnitIffEval w) y ≤ d.D y - Real.log q * conePairing y.shiftByNegFirstMoment w.shiftByNegFirstMoment

def PrimesIntegralIdentityCondition_9 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (q : Nat.Primes) (n : A.X q), (A.pl q).integralIdentity n = 0 →
    (∀ (T : A.M.Sub Unit) (c : ℝ≥0),
      logInProof_34 d q n (c • L2Filtration.ofLatticeElement T) = -(c * degLog d q n T)) ∧
    ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.LogPrimesLogCondition C → 1 ≤ R → A.IsFiniteStepGenerated y → A.IsFiniteStepGenerated z → BinaryForms.IsIntegerStepWithin y R →
      BinaryForms.IsIntegerStepWithin z R →
      logInProof_34 d q n (y ⊞₂ z) ≤
        logInProof_34 d q n y + logInProof_34 d q n z + C * R * Real.log (2 * R)

def PrimesSubCondition_3 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (q : Nat.Primes) (n : A.X q)
    (S T : A.M.Sub Unit), A.IsStepGenerated S → A.IsStepGenerated T → 0 ≤ logInProof_60 A q S T ∧
    degLog d q n S + degLog d q n T + logInProof_60 A q S T ≤
      degLog d q n (S ⊔ T) + degLog d q n (S ⊓ T) + 4

def PrimesIntegralIdentityCondition_8 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
    (A.pl q).integralIdentity n = 0 → A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y R → 0 < L →
    A.IsFiniteStepGenerated (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) ∧
    BinaryForms.IsIntegerStepWithin (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
    d.D (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧
    radius (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).shiftByNegFirstMoment ≤ radius y.shiftByNegFirstMoment ∧
    (∀ P, A.reduceFiltration P (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) =
      Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) (A.reduceFiltration P y)) ∧ ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
      logInProof_34 d q n (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) - logInProof_34 d q n y ≤
        L * degLog d q n (y.step c)

def PrimesSubCondition_20 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (_ : ArakelovDegree A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.IsStepGenerated U → A.IsStepGenerated U' →
    (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → AtomToRealNonnegTheory.logFactorization_2 A m φ U U' ≤ AtomToRealNonnegTheory.logFactorization_2
        A m φ' U U') ∧
    (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m → AtomToRealNonnegTheory.logFactorization_2 A m φ (U ⊔
        U') V ≤
          AtomToRealNonnegTheory.logFactorization_2 A m φ U V + AtomToRealNonnegTheory.logFactorization_2 A m φ U' V + logInProof_60 A q U
              U' ∧
        AtomToRealNonnegTheory.logFactorization_2 A m φ V (U ⊓ U') ≤
          AtomToRealNonnegTheory.logFactorization_2 A m φ V U + AtomToRealNonnegTheory.logFactorization_2 A m φ V U' + logInProof_60 A q U
              U') ∧
    ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
      Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
      ∑ f, (Real.log (m f) * φ f * RealValuedLattice.rel U U' - AtomToRealNonnegTheory.logFactorization_2 A (m f) (φ f) U U') ≤
        logInProof_60 A q U U'

def SubgroupEquivSubCondition_2 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (g : renamingGroup MixedAlphabetIndex) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
    AtomToRealNonnegTheory.logFactorization_2 A m φ (subInProof_99 A g U) (subInProof_99 A g U') = AtomToRealNonnegTheory.logFactorization_2
        A m φ U U'

def PrimesMatrixCondition_12 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (x Θ T : A.M.F),
    (A.pl q).b T ((A.pl q).isUnitIffEval x) + conePairing T.shiftByNegFirstMoment Θ.shiftByNegFirstMoment - radius T.shiftByNegFirstMoment * √(2 * matrixSupportMonomial q Θ x) ≤
      (A.pl q).b T ((A.pl q).isUnitIffEval (x ⊞₂ Θ))

def PrimesSupportMonomialCondition_8 : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (_ : ArakelovDegree A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ)
    (m : ℝ≥0), A.IsFiniteStepGenerated w → A.IsFiniteStepGenerated Θ → BinaryForms.IsIntegerStepWithin w R → BinaryForms.IsIntegerStepWithin Θ R → 0 < N →
    matrixSupportMonomial q (m • Θ) (m • w) ≤ m * (A.scalarColumnImage q ((N : ℝ≥0) • w) Θ + m * radius Θ.shiftByNegFirstMoment ^ 2 / (2 * N))

structure StepConditionEvalIdentityLipschitz : Prop where
  stepCondition_20 : StepCondition_10
  evalIdentity_25 : PrimesSubgroupEquivCondition_4
  lipschitz : PrimesIntegralIdentityCondition_5
  succBoxMem : PrimesIntegralIdentityCondition_9
  primesInProof_12 : PrimesSubCondition_3
  stepIdentityDeg : PrimesIntegralIdentityCondition_8
  logFactorization_2 : PrimesSubCondition_20
  sumCongrInProof_2 : SubgroupEquivSubCondition_2
  mvPolynomialEqLam : PrimesMatrixCondition_12
  matrixSupportMonomial : PrimesSupportMonomialCondition_8

end ExplicitBounds.PrimesStepTheory

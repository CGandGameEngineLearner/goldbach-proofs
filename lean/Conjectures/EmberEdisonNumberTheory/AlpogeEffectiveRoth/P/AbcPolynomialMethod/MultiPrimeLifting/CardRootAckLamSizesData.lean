import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.ZModCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.SubringMembershipScale
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PairwiseLeLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.Only
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.AddLeCard
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

structure RootAckPrimesLogSizesData {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n : ℕ) where
  rootAck : ℝ
  finrankFinrankPos_2 : d.NumberFieldAlgebraMapCondition rootAck
  idealNeZero : Finset Nat.Primes
  naturalInProof_17 : ℕ
  realInProof_18 : ℝ
  hLogBound_17 : ∀ P ∈ idealNeZero, naturalInProof_17 ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ realInProof_18
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  hValueNonneg_3 : 0 ≤ κ
  subringMembershipScale : ℝ
  matrixNeZero : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n
  hResIdentity : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n
  lamInProof_16 : ∀ P ∈ idealNeZero, SubmoduleZModSmulOnePointData (matrixNeZero P) κ κ₁ lam
  carrierInProof_11 : ∀ P ∈ idealNeZero, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    IsUniformLocal (fun ω α => E α ω) → matrixNeZero P (fun α ω => β α * E α ω) a = matrixNeZero P E a
  isExact : ∀ P ∈ idealNeZero, PrimePowerModules.ValuationSubringMvPolynomial (hResIdentity P) κ'
  carrierInProof_10 : ∀ P ∈ idealNeZero, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    IsUniformLocal (fun ω α => E α ω) → dist (hResIdentity P E a) (matrixNeZero P E a) ≤ subringMembershipScale * ∑ q, (a q : ℝ)
  subringMembershipScale_2 : ℕ → ℝ → ℝ
  rangeInProof_3 : ∀ P ∈ idealNeZero, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ naturalInProof_17 → ArithmeticCondition_5 (matrixNeZero P) κ α γ a k (subringMembershipScale_2 k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  hZNonneg : ∀ z ∈ sizes, 0 ≤ z
  hEvenInProof : ℕ
  logScale : ℝ
  logScaleRootAck : ℝ
  logScale_2 : ℝ
  realInProof_26 : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.IsFiniteStepGenerated (lift z j) ∧ BinaryForms.IsIntegerStepWithin (lift z j) hEvenInProof ∧
    d.D (lift z j) ≤ (1 + logScale) * ((j : ℕ) + 1) * κ * z + logScaleRootAck ∧
    ∀ P ∈ idealNeZero, ∃ E, ZModCondition_2 ((P : ℕ) ^ n) (fun _ : Unit => ResidueGeometry.submoduleInProof_60 z 0) E realInProof_26 ∧
      dist (A.reduceFiltration P (lift z j)) (matrixNeZero P E (Pi.single ((), j) 1)) ≤ logScale_2
  dimCondition : ℕ
  ackCondition : ℝ
  η : ℝ
  hOneLeDimCondition : 1 ≤ dimCondition
  hValuePos_2 : 0 < η

namespace RootAckPrimesLogSizesData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n)

def NumberFieldLogHeightCondition_3 (y : A.M.F) : Prop := A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y S.dimCondition ∧ d.D y ≤ S.ackCondition

def rootAck_2 : ℝ := 4 * (S.ackCondition + S.rootAck * (S.dimCondition : ℝ) ^ 2) / S.η

def dimCondition_2 : ℝ := √(8 * S.dimCondition * S.η)

def lamBinEntropy_3 (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.realInProof_18))

def PrimesCardCondition_2 (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.idealNeZero, P ∉ B → q P

end RootAckPrimesLogSizesData

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ}

structure CardRootAckLamSizesData (S : RootAckPrimesLogSizesData d n) (b : ℕ) (J t : ℝ) : Prop where
  hPowLeCard : J ^ 9 / 2 ≤ S.idealNeZero.card
  hPowBound_41 : ∀ P ∈ S.idealNeZero, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  naturalInProof_17 : J ^ 10 ≤ S.naturalInProof_17
  realInProof_18 : S.realInProof_18 = 11 * t
  rootAck : S.rootAck ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  toFunToLex : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧
    S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  subringMembershipScale : 0 ≤ S.subringMembershipScale ∧ S.subringMembershipScale ≤ √(2 * n) * S.lam / t ^ 2
  subringMembershipScale_2 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.subringMembershipScale_2 k s ∧ S.subringMembershipScale_2 k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  hEvenInProof : (S.hEvenInProof : ℝ) ≤ t ^ (b + 5)
  logScale : S.logScale = 3 / √(t)
  logScaleRootAck : 0 ≤ S.logScaleRootAck ∧ S.logScaleRootAck ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  logScale_2 : S.logScale_2 ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  realInProof_26 : 0 ≤ S.realInProof_26 ∧ S.realInProof_26 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  dimCondition : S.dimCondition = ⌊J ^ (1 / 4 : ℝ)⌋₊
  ackCondition : S.ackCondition = J ^ 3
  η : S.η = J⁻¹ ^ 2

end ExplicitBounds

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PrimesResSubmoduleErrData2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.ExplicitBoundsCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CardRootAckLamSizesData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.ExplicitBoundsCondition3

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeFloorIffPrimesTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

structure PairMemDomUpperData {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : d.NumberFieldAlgebraMapCondition c₀
  containsSpecialLinearLog : ExplicitBounds.LogBoundLogScaleData n b C c₀ J t
  ζ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n
  logInProof_11 : PrimesResLargeErrData d b C J t (cardFactorialLinearIndependent (1 / 2) (subringMembership t) (t ^ b)) ζ
  comapSubmodule_3 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    PrimePowerModules.SideWindowsTheory.PrimeNeZeroLamSideData (subringMembership t) (cardFactorialLinearIndependent (1 / 2) (subringMembership t) (t ^ b)) (leCeilPrimes b t) (ζ' P) (ζ P)

def PairMemDomUpperData.Λ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n) : Finset ℝ := cardFactorialLinearIndependent (1 / 2) (subringMembership W.t) (W.t ^ W.b)

def ErrPrimesCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (supportLeLog : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y ⌊W.t ^ (W.b + 5)⌋₊) ∧ PrimesResSubmoduleErrData d W.c₀ W.b W.C W.J W.t (zilberPinkHeightsIdentity W.t W.Λ) W.ζ j z (ResidueGeometry.submoduleInProof_60 z 0) y supportLeLog err

def SubringMembershipCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n),
  ((leCeilPrimes W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ zilberPinkHeightsIdentity W.t W.Λ ∧ zilberPinkHeightsIdentity W.t W.Λ ≤ PrimePowerModules.zetaInProof (subringMembership W.t) W.Λ ∧
  PrimePowerModules.zetaInProof (subringMembership W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * zilberPinkHeightsIdentity W.t W.Λ ∧
  PrimePowerModules.zetaInProof (subringMembership W.t) W.Λ ≤ 2 / 5 * ((leCeilPrimes W.b W.t : ℕ) : ℝ) ^ 2

namespace PairMemDomUpperData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n)
def subringMembership_7 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def subringMembership_2 : ℝ := 3 / √W.t
def subringMembershipCard_2 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def subringMembershipCard : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def subringMembershipCard_3 : ℝ := √(2 * n) * subringMembership W.t * (leCeilPrimes W.b W.t : ℝ)
def subringMembershipCard_4 (k : ℕ) (s : ℝ) : ℝ := subringMembership W.t * (n * zilberPinkHeightsIdentity W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (leCeilPrimes W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end PairMemDomUpperData

def PrimesSupportMonomialCondition_6 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y W.subringMembership_7 ∧ d.D y ≤ (1 + W.subringMembership_2) * ((j : ℕ) + 1) * zilberPinkHeightsIdentity W.t W.Λ * z + W.subringMembershipCard_2 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * idealNeZero W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ ExplicitBounds.primesInProof_5 W.J, P ∉ B → ∃ E, ExplicitBounds.ZModCondition_2 ((P : ℕ) ^ n) (fun _ : Unit => ResidueGeometry.submoduleInProof_60 z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.reduceFiltration P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.subringMembershipCard
def ErrCondition : Prop := ErrPrimesCondition → PrimesSupportMonomialCondition_6

def PrimesCondition_3 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n),
  (∀ P ∈ ExplicitBounds.primesInProof_5 W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    ArithmeticCondition_5 (W.ζ P) (zilberPinkHeightsIdentity W.t W.Λ) α γ a k (W.subringMembershipCard_4 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.subringMembershipCard_4 k s ∧ W.subringMembershipCard_4 k s ≤ n * ((leCeilPrimes W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def PrimesConditionCondition : Prop := ExplicitBounds.PrimeNeZeroCondition_82 → PrimesCondition_3

def SubringMembershipSubmoduleCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n), ∀ P ∈ ExplicitBounds.primesInProof_5 W.J,
  SubmoduleZModSmulOnePointData (W.ζ P) (zilberPinkHeightsIdentity W.t W.Λ) (subringMembership_3 W.t W.Λ) (leCeilPrimes W.b W.t) ∧
  PrimePowerModules.ValuationSubringMvPolynomial (W.ζ' P) (PrimePowerModules.zetaInProof (subringMembership W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    IsUniformLocal (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.subringMembershipCard_3 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    IsUniformLocal (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def CardSizesCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : ExplicitBounds.RootAckPrimesLogSizesData d n, ExplicitBounds.CardRootAckLamSizesData S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.rootAck = W.c₀ ∧ S.matrixNeZero = W.ζ ∧ S.hResIdentity = W.ζ'

def PrimesConditionCondition_2 : Prop := ExplicitBounds.PrimesCardCondition_7 → PrimesSupportMonomialCondition_6 → PrimesCondition_3 → SubringMembershipSubmoduleCondition → SubringMembershipCondition → CardSizesCondition

end Arithmetic.E.LeFloorIffPrimesTheory

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.TightDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.LatticeSystem
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.SqrtConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.CardRootAck

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

structure LevelLevelData {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n : ℕ) where
  level : RootAckPrimesLogSizesData d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  realInProof_15 : ℝ
  realInProof_22 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def submoduleInProof_211 {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → submoduleInProof_63) : τ → submoduleInProof_63 :=
  fun β ω => φ (fun α => Z α ω) β

def topBot_5 {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ)
    (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0

def InjectiveTopCondition {B σ : Type} (top bot : B → σ) : Prop :=
  Function.Injective top ∧ ∀ β β', top β ≠ bot β'

def SubgroupEquivDistCondition {A : ArithmeticGaussianGeometry} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_63)
    (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : subgroupEquiv, ExplicitBoundsCondition (submoduleInProof_91 g Z) (submoduleInProof_211 φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace LevelLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : LevelLevelData d n)

def levelLam : ℝ := K.level.lam

def logFinrank_3 (i : ℕ) : ℝ := K.level.lam / (K.Q : ℝ) ^ i

def levelInProof_2 : ℝ := K.J / (K.Q : ℝ) ^ 13

def levelInProof_5 : ℝ := √K.level.κ'

def SupportMonomialCondition_6 (c : ℕ) (y : A.M.F) : Prop :=
  A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y (c * K.ρ) ∧ d.D y ≤ c * K.D₀

def SupportMonomialCondition_5 (y : A.M.F) : Prop := BinaryForms.IsIntegerStepWithin y K.ρ₀ ∧ d.D y ≤ K.D₁

def ArithmeticHyperbolicCondition_9 (y : A.M.F) : Prop :=
  A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀

def LevelCondition {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_63) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.SupportMonomialCondition_6 c y ∧ SubalgebraDifferentiableOnCondition.ExplicitBoundsCondition_2 K.level Z a y e (i * K.π) (c * K.μ)

def logHeightFinrank_2 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, Ultralimits.eNNRealLeMetric n K.level.κ (fun j => a (α, j)) * z α

structure AddBoundPowBoundLevelLamLevelData : Prop where
  hLe_4 : 100 ≤ K.Q
  nStrictBound : 0 < n
  addBound_6 : n ≤ K.Q
  powBoundInProof_9 : (K.Q : ℝ) ^ 60 ≤ K.J
  hPowLeLevelLam : (K.Q : ℝ) ^ 60 ≤ K.levelLam
  toFunToLex : K.levelLam ^ 2 / 3 ≤ K.level.κ ∧ K.level.κ ≤ K.level.κ' ∧
    K.level.κ' ≤ 2 / 5 * K.levelLam ^ 2
  hLevelNonneg : 0 ≤ K.level.subringMembershipScale ∧ K.level.subringMembershipScale * (K.Q : ℝ) ^ 2 ≤ K.logFinrank_3 60
  trace : K.level.dimCondition_2 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.level.η ≤ 1 / (K.Q : ℝ) ^ 60
  powLeAdd : 2 * K.level.rootAck * (K.level.dimCondition : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.level.dimCondition ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.level.ackCondition ∧
      K.J ≤ K.D₀ ∧
    K.levelLam ≤ K.ρ
  lamBinEntropy_2 : 0 ≤ K.level.rootAck_2 ∧ K.level.rootAck_2 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.level.η * K.μ
  logBound : (K.Q : ℝ) ^ 60 * K.μ < K.level.idealNeZero.card
  arithmeticOrder : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.realInProof_15) ≤ K.π ∧
    (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.realInProof_18 - K.realInProof_15) ≤ K.π
  powLeLog : 0 ≤ K.realInProof_15 ∧ 0 ≤ K.level.realInProof_18 ∧ K.realInProof_15 + K.level.realInProof_18 ≤ K.J / (K.Q
      : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.realInProof_15 ≤ K.realInProof_22 ∧ K.realInProof_22 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  sqrtBoundMembership : K.realInProof_15 ∈ K.level.sizes ∧
    ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.realInProof_22 + i * K.levelInProof_2 ∈ K.level.sizes
  logPos : ∀ P ∈ K.level.idealNeZero, K.levelLam ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def LevelSizesCondition : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_63) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ PosCardLeCardVectorData (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 →
    ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
    ∃ y, K.SupportMonomialCondition_5 y ∧ K.LevelCondition Z a y (K.logFinrank_3 60) 100 1 ∧
      d.D y ≤ K.logHeightFinrank_2 z a + K.logFinrank_3 60 * K.levelLam * K.J

structure FactorialBoundCardCompletionData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_63) (z : σ → ℝ)
    (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) : Prop where
  hElimGt : LocMeasureCondition_4 Z z 0
  factorialBound : ∀ δ, K.realInProof_15 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  completionIdentity : z γ + K.realInProof_15 ≤ z α
  cardGt_2 : K.SupportMonomialCondition_5 y
  rep : K.LevelCondition Z a y (K.logFinrank_3 60) 100 1
  lamBound_6 : SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)
  sum_le : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28

def ExpLevelConditionCondition : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_63) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.FactorialBoundCardCompletionData Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J →
      K.LevelCondition (submoduleInProof_131 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.logFinrank_3 60)) 98 2)
          ∧
    K.level.PrimesCardCondition_2 K.μ fun q => ∀ m : ℕ, dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.logFinrank_3 60

def ExpLevelConditionCondition_2 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_63) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.FactorialBoundCardCompletionData Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.LevelCondition (submoduleInProof_131 Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s)
        (K.k * (2 * K.logFinrank_3 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * AtomToRealNonnegTheory.logFactorization_2 A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤
        K.k * d.D y - d.D (h 0) + K.J

structure BaseAlgebraMapCondition : Prop where
  levelInProof_4 : K.AddBoundPowBoundLevelLamLevelData
  levelInProof_7 : K.LevelSizesCondition
  levelInProof_9 : K.ExpLevelConditionCondition
  levelInProof_10 : K.ExpLevelConditionCondition_2

end LevelLevelData

def levelInProof_11 (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2

open Classical in
def insertRange_7 (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image
    fun i : ℕ => levelInProof_11 J t Q + i * (J / (Q : ℝ) ^ 13))

def levelInProof_6 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) (b : ℕ) (J t : ℝ) (Q : ℕ)
    :
    LevelLevelData d n where
  level := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  realInProof_15 := t ^ 2
  realInProof_22 := levelInProof_11 J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122

structure NumFactorialBoundRootAckLevelData {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) (b C : ℕ) (J t : ℝ)
    (Q : ℕ) : Prop where
  num : CardRootAckLamSizesData S b J t
  factorialBound : LogBoundLogScaleData n b C S.rootAck J t
  hLe_4 : 100 ≤ Q
  nStrictBound : 0 < n
  addBound_6 : n ≤ Q
  hLe_6 : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = insertRange_7 J t Q

end ExplicitBounds.PrimeLevels

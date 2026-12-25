import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CardRootAckLamSizesData

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.SubalgebraDifferentiableOnCondition

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def AddSubmonoidIsOpenIsOpenAnalyticOn (S : RootAckPrimesLogSizesData d n) (Z : σ → submoduleInProof_63) (p m : ℝ) : Prop :=
  S.PrimesCardCondition_2 m fun P => ∃ E, ZModCondition_2 ((P : ℕ) ^ n) Z E p

abbrev primesSubmodule_2 (A : ArithmeticGaussianGeometry) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def SubgroupEquivLocCondition_2 (S : RootAckPrimesLogSizesData d n) (w : primesSubmodule_2 A n σ) : Prop :=
  ∀ P ∈ S.idealNeZero, ∀ E (g : subgroupEquiv), IsUniformLocal (fun ω α => E α ω) → g • w P E = w P fun α => moveVar g (E α)

def HasFDerivAtFderivCondition (S : RootAckPrimesLogSizesData d n) (Z : σ → submoduleInProof_63) (w : primesSubmodule_2 A n σ) (y : A.M.F) (e p m : ℝ) :
    Prop :=
  S.PrimesCardCondition_2 m fun P => ∀ E, ZModCondition_2 ((P : ℕ) ^ n) Z E p → dist (A.reduceFiltration P y) (w P E) ≤ e

def ExplicitBoundsCondition_2 (S : RootAckPrimesLogSizesData d n) (Z : σ → submoduleInProof_63) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  HasFDerivAtFderivCondition S Z (fun P E => S.matrixNeZero P E a) y e p m

def extIffInProof_2 (S : RootAckPrimesLogSizesData d n) (a b : σ × Fin n → ℝ) : ℝ :=
  ∑ x, ∑ y, a x * cardEqT σ n S.κ x y * b y

def extIffInProof (S : RootAckPrimesLogSizesData d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(extIffInProof_2 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def cardRootAck (S : RootAckPrimesLogSizesData d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.logScale) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.logScaleRootAck) +
    Fintype.card (σ × Fin n) * (2 * S.rootAck * (S.dimCondition : ℝ) ^ 2)

end ExplicitBounds.SubalgebraDifferentiableOnCondition

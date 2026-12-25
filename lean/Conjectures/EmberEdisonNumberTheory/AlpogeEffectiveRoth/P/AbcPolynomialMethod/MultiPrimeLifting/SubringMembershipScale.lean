import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.Congr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.AddLeCard

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition

structure LogBoundLogScaleData (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  logBound_7 : Real.log J ≤ t
  hJBound : 20 ≤ J
  hBBound_2 : 20 ≤ b
  hPowBound_14 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  hPowLeJ_4 : t ^ C ≤ J
  hPowLeJ_3 : t ^ (10 * (b + 30)) ≤ J

structure RootAckScaleLargeScaleData {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n : ℕ) where
  naturalInProof_14 : ℕ
  naturalInProof_19 : ℕ
  rootAck : ℝ
  scale : ℝ
  finrankFinrankPos_2 : d.NumberFieldAlgebraMapCondition rootAck
  largeImpl : LogBoundLogScaleData n naturalInProof_14 naturalInProof_19 rootAck scale (Real.log scale)
  matrixNeZero : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n
  hResIdentity : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n
  logInProof_11 : PrimesResLargeErrData d naturalInProof_14 naturalInProof_19 scale
    (cardFactorialLinearIndependent (1 / 2) (subringMembership scale) (Real.log scale ^ naturalInProof_14)) matrixNeZero
  comapSubmodule_3 : ∀ P : Nat.Primes, scale ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * scale ^ 10 →
    PrimePowerModules.SideWindowsTheory.PrimeNeZeroLamSideData (subringMembership scale)
      (cardFactorialLinearIndependent (1 / 2) (subringMembership scale) (Real.log scale ^ naturalInProof_14))
      (leCeilPrimes naturalInProof_14 scale) (hResIdentity P) (matrixNeZero P)

namespace RootAckScaleLargeScaleData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ}

def logScale_3 (W : RootAckScaleLargeScaleData d n) : ℝ := Real.log W.scale

def subringMembershipScale_3 (W : RootAckScaleLargeScaleData d n) : Finset ℝ :=
  cardFactorialLinearIndependent (1 / 2) (subringMembership W.scale) (Real.log W.scale ^ W.naturalInProof_14)

end RootAckScaleLargeScaleData

def scaleInProof_3 : ℝ := 10 ^ 30

def filterInProof_46 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n : ℕ) : Filter (RootAckScaleLargeScaleData d n) :=
  Filter.principal {W | scaleInProof_3 ≤ W.logScale_3}

class OutParamAbsLeScaleClass (Q x : ℝ) (w : outParam ℤ) : Prop where
  abs_le : |x| ≤ Q ^ w

def primesInProof_5 (J : ℝ) : Finset Nat.Primes :=
  ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

namespace RootAckScaleLargeScaleData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : RootAckScaleLargeScaleData d n)

def hEvenInProof : ℕ := ⌊W.logScale_3 ^ (W.naturalInProof_14 + 5)⌋₊

def logScale : ℝ := 3 / √W.logScale_3

def logScaleRootAck : ℝ :=
  2 * W.logScale_3 ^ 2 * (W.logScale_3 ^ (W.naturalInProof_14 + W.naturalInProof_19) +
    2 * W.rootAck * W.logScale_3 ^ (2 * W.naturalInProof_14 + 10))

def logScale_2 : ℝ := 2 * W.logScale_3 ^ 2 * (3 + 2 * W.logScale_3 ^ (W.naturalInProof_14 - 5))

def subringMembershipScale : ℝ := √(2 * n) * subringMembership W.scale * (leCeilPrimes W.naturalInProof_14 W.scale : ℝ)

def subringMembershipScale_2 (k : ℕ) (s : ℝ) : ℝ := subringMembership W.scale * (n * zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3) +
  2 * n * k * (2 + 2 * n + n * s) * (W.subringMembershipScale_3.card + 1) ^ 2 *
    (leCeilPrimes W.naturalInProof_14 W.scale : ℝ) ^ 2 / ⌈W.scale ^ 10⌉₊

end RootAckScaleLargeScaleData

end ExplicitBounds

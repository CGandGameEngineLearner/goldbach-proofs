module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ValuationLePow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.SlCls
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.InfDepth

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

abbrev subalgebraInProof_3 : Type := ℕ → S.A.M.Sub Unit

theorem subGt : ∃ (N : Type) (_ : CompleteRankLattice N), Nonempty (CompleteRankLattice.UltrafilterSubmoduleSystemProduct R.U (fun _ => S.A.M.Sub Unit) N) :=
  CompleteRankLattice.subGt R.U _ 1 fun _ => S.A.mass.le

def SubGtCarrier : Type := S.subGt.choose

instance : CompleteRankLattice S.SubGtCarrier := S.subGt.choose_spec.choose

def hyperfilterNeMul : CompleteRankLattice.UltrafilterSubmoduleSystemProduct R.U (fun _ => S.A.M.Sub Unit) S.SubGtCarrier := S.subGt.choose_spec.choose_spec.some

abbrev idealInclusion : LatticeHom S.subalgebraInProof_3 S.SubGtCarrier := S.hyperfilterNeMul.cls

theorem idealInclusionIdentity (T T' : S.subalgebraInProof_3) : S.idealInclusion (T ⊔ T') = S.idealInclusion T ⊔ S.idealInclusion T' := S.idealInclusion.map_sup' _ _

theorem idealInclusionIdentity_2 (T T' : S.subalgebraInProof_3) : S.idealInclusion (T ⊓ T') = S.idealInclusion T ⊓ S.idealInclusion T' := S.idealInclusion.map_inf' _ _

def matrixAckMembership (T : S.SubGtCarrier) : S.subalgebraInProof_3 := (S.hyperfilterNeMul.surj T).choose

theorem idealInclusionEqT (T : S.SubGtCarrier) : S.idealInclusion (S.matrixAckMembership T) = T := (S.hyperfilterNeMul.surj T).choose_spec

def hySumMem (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i

def supIdentity (x : S.X) : L2Filtration S.SubGtCarrier := S.hyperfilterNeMul.mvPolynomialIffHyperfilter (S.hySumMem (S.rep x))

structure matrixInProof_24 (T : S.subalgebraInProof_3) : Prop where
  word : ∀ i, S.A.IsStepGenerated (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)

def lamNatAbs (T : S.subalgebraInProof_3) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • L2Filtration.ofLatticeElement (T i)).shift (-(⌊(S.lam i : ℝ) * FiniteMassSubmoduleSystem.rank (T i)⌋ : ℤ))

open Classical in
def isAlgClosedIsLocalRing (T : S.subalgebraInProof_3) : S.X := if h : ∃ x : S.X, S.InlCondition (S.lamNatAbs T) x.1 then h.choose else 0

def ringHomEqSupport (T : S.subalgebraInProof_3) : ℝ := ultralimit R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)

abbrev P₀ (R : UltrafilterFilterAtTopUniformOnData) : valuationSubringInProof := .inf (u₀ R)

def indepCondition (x z : S.X) : ℝ := S.valuationLePow_3.limUnderAtTop (P₀ R) x (S.valuationLePow_3.ν (P₀ R) z)

def matrixPowerSeries (z : S.X) (T : S.subalgebraInProof_3) : ℝ := S.ringHomEqSupport T + S.indepCondition (S.isAlgClosedIsLocalRing T) z

def valuationPrimes (z : S.X) (T : S.subalgebraInProof_3) : Prop := S.matrixInProof_24 T ∧ S.matrixPowerSeries z T = 0

def withZeroMultiplicative (T T' : S.subalgebraInProof_3) : ℝ :=
  ultralimit R.U fun i => (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)

def logRel (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.realize ℓ U) ((S.A.pl ℓ).T.subInProof (φ * m.factorization ℓ) (S.A.realize ℓ U'))).toReal

def lengthInProof (u : ℕ → ℕ) (g : ℝ) (T T' : S.subalgebraInProof_3) : ℝ :=
  ultralimit R.U fun i => S.logRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)

abbrev arithmeticActionSubring : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit

structure SubalgebraMatrixTendstoLamData (T : S.subalgebraInProof_3) (V : S.arithmeticActionSubring) : Prop where
  tm : S.matrixInProof_24 T
  isOpenMemTarget : Tendsto (fun p : ℕ × Nat.Primes => RealValuedLattice.rankDistance (S.A.red p.2 (T p.1)) (V p)) R.filterPrimes (𝓝 0)

end IndepCondition

def StepCondition_4 {L : Type*} [CompleteRankLattice L] (y y' : L2Filtration L) : Prop := ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a

end ArithmeticProofFramework.Ultralimits

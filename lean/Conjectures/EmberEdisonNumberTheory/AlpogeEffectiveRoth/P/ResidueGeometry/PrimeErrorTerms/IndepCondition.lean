module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.OnePointZMod
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.RationalPointApproximation.FamilyResidueBounds.FoundationsLemmas

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

section subringInProof_7
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (R : UltrafilterFilterAtTopUniformOnData) (lam : ℕ → ℕ)

structure IntegralIdentityLogCondition (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.IsFiniteStepGenerated (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, BinaryForms.IsIntegerStepWithin (y i) (ρ i)) ∧
    (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).firstMoment) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
abbrev filterInProof_6 (A : ArithmeticGaussianGeometry) := separationQuotientUltrafilter R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
def InlCondition (y : ℕ → A.M.F) (x : filterInProof_6 R lam A) : Prop := IntegralIdentityLogCondition d R lam y ∧ ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
def lamInProof_5 (a : ℝ≥0) : Set (filterInProof_6 R lam A) :=
  {x | ∃ y, InlCondition d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (y i) ⌈(a : ℝ) * lam i⌉₊}
def lamInProof : Set (filterInProof_6 R lam A) := {x | ∃ y, InlCondition d R lam y x} ∩ closure (⋃ a, lamInProof_5 d R lam a)
noncomputable def sInfInlCondition (x : filterInProof_6 R lam A) : ℝ :=
  sInf {r | ∃ y, InlCondition d R lam y x ∧ r = ultralimit R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
def InlConditionLamCondition (x : filterInProof_6 R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, InlCondition d R lam y x ∧ (fun p => dist (A.reduceFiltration p.2 (y p.1)) (w p)) =o[R.filterPrimes] fun p => (lam p.1 : ℝ)
end subringInProof_7

structure IndepCondition (R : UltrafilterFilterAtTopUniformOnData) where
  A : ArithmeticGaussianGeometry
  d : ArakelovDegree A
  c₀ : ℝ
  hA : d.NumberFieldAlgebraMapCondition c₀
  lam : ℕ → ℕ
  tendstoGtLam_2 : Tendsto lam atTop atTop
  powBoundInProof_15 : ∀ᶠ i in atTop, Real.log (R.J i) ≤ lam i
  lamLeExp : ∀ᶠ i in atTop, (lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ)
  κ : ℝ
  κ₁ : ℝ
  hValuePos_7 : 0 < κ
  mvPolynomialIff : ℕ → ℝ
  naturalInProof_20 : ℕ → ℝ
  hTendstoGtLam : Tendsto (fun i => mvPolynomialIff i / (lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 κ)
  hTendstoGtLam_2 : Tendsto (fun i => naturalInProof_20 i / lam i) (R.U : Filter ℕ) (𝓝 κ₁)
  ζ : ∀ p : ℕ × Nat.Primes, BotStepLinesCases (p := p.2) (A.res p.2) R.n
  lamInProof_3 : ∀ᶠ p in R.filterPrimes, SubmoduleZModSmulOnePointData (ζ p) (mvPolynomialIff p.1) (naturalInProof_20 p.1) (lam p.1)
  rangeInProof_3 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin R.n → ℝ≥0) (k : ℕ) (ε : ℝ), α ≠ γ →
    SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < ε →
    ∀ᶠ p in R.filterPrimes, ArithmeticCondition_5 (ζ p) (mvPolynomialIff p.1) α γ a k (ε * (lam p.1 : ℝ) ^ 2)
  lift : ∀ z, R.FilterLogCondition z → ∀ j : Fin R.n, ∃ (L : submoduleProjectiveVarieties) (y : ℕ → A.M.F) (E : _), R.MeasureUniformOnCondition L z ∧ IntegralIdentityLogCondition d R lam y ∧
    ultralimit R.U (fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.logHeightLeFinrank_2 z ∧ R.FilterPrimesPrimesCondition (fun _ : Unit => L) E ∧
    (fun p => dist (A.reduceFiltration p.2 (y p.1)) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (lam p.1 : ℝ)

end ArithmeticProofFramework.Ultralimits

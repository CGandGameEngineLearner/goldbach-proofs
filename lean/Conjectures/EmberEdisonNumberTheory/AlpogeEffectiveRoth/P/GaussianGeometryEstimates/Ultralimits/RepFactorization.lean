module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.AdmConstMulLeft

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
def X : Type := S.lamInProof
instance : MetricSpaceZeroMulActionCombClass S.X := MetricSpaceZeroMulActionCombClass.toMetricSpaceSubtype S.lamInProof S.filterMemLam_2 S.lamMembership_2 S.lamGtRange
instance : MulAction ProjectiveVarietiesImpl S.X where
  smul g x := ⟨S.filterInProof_13 g x.1, S.filterMemLam_3 g x.1 x.2⟩
  one_smul x := Subtype.ext (S.filterEqX x.1)
  mul_smul g h x := Subtype.ext (S.filterIdentity_13 g h x.1)
def D (x : S.X) : ℝ := S.sInfInlCondition x.1
def isBoundedAtImInftyGtModularForm (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.lamInProof_5 a}
def inlConditionLeDist (a : ℝ≥0) (x : S.X) : S.X := ⟨S.filterInProof_12 a x.1, lamInProof_5.powDvdIdeal (S.filterMemLam a x.1 x.2)⟩
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
theorem inlConditionRep (x : S.X) : S.InlCondition (S.rep x) x.1 := x.2.1.choose_spec
def KillingFormToSubmoduleCondition (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := InlConditionLamCondition S.d R S.lam x.1 w
open Classical in
def K {σ : Type} [Fintype σ] (Z : σ → submoduleProjectiveVarieties) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.FilterPrimesPrimesCondition Z E ∧ S.KillingFormToSubmoduleCondition x fun p => S.ζ p (E p) a then h.2.choose else 0
def triImpl (x y z : S.A.M.F) : S.A.M.F := supportMonomialData_3 S.A.mass (onePoint_2 ℚ) ![x, y, z] (0, 1)
def SSImpl (x y z : S.X) : ℝ := ultralimit R.U fun i => RadialMetricAction.radius (S.triImpl (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
def tendstoGtMvPolynomial (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  ultralimit R.U fun i => S.A.mvPolynomialInProof_4 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)

structure MetricSpaceBotGtMulActionRepData : Type 1 where
  B : Type
  [mBImpl : MetricSpace B]
  [cBImpl : IsCompleteCAT0 B]
  [botGt : MulAction ProjectiveVarietiesImpl B]
  [iMemRules : IsIsometricSMul ProjectiveVarietiesImpl B]
  ν : S.X → B
  limUnderAtTop : S.X → B → ℝ
attribute [instance] MetricSpaceBotGtMulActionRepData.mBImpl MetricSpaceBotGtMulActionRepData.cBImpl MetricSpaceBotGtMulActionRepData.botGt MetricSpaceBotGtMulActionRepData.iMemRules
variable {S}
structure MetricSpaceBotGtMulActionRepData.ModelCondition (v : S.MetricSpaceBotGtMulActionRepData) : Prop where
  subgroupEquiv_5 : ∀ (g : ProjectiveVarietiesImpl) x, v.ν (g • x) = g • v.ν x
  hDistBound : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  hDistIdentity_3 : ∀ x, dist (v.ν x) (v.ν 0) = idealEqLog x
  distSubZero : ∀ x, IsCompleteCAT0.IsGeodesicallyConcave (v.limUnderAtTop x)
  valueEqZero_54 : ∀ x, v.limUnderAtTop x (v.ν 0) = 0
  natAbsEqMul : ∀ (t : ℝ≥0) x p, v.limUnderAtTop (t • x) p = t * v.limUnderAtTop x p
  subgroupEquiv_6 : ∀ (g : ProjectiveVarietiesImpl) x p, v.limUnderAtTop (g • x) (g • p) = v.limUnderAtTop x p
  subLeDist_3 : ∀ x y p q, (v.limUnderAtTop x p - v.limUnderAtTop y p) - (v.limUnderAtTop x q - v.limUnderAtTop y q) ≤ dist x y * dist p q
  matrixBound_9 : ∀ x z, matrixInProof x z ≤ v.limUnderAtTop x (v.ν z)
  hDistBound_4 : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + idealEqLog x ^ 2 - 2 * v.limUnderAtTop x p
variable (S)
def valueEqZero_7 (m : ℕ) : Finset Nat.Primes := (m.primeFactors.subtype Nat.Prime :)
abbrev MvPolynomialAevalCondition := ℕ → ∀ ℓ, S.A.X ℓ
def logFactorization (u : ℕ → ℕ) (n n' : S.MvPolynomialAevalCondition) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
def IntegralIdentityFilterCondition (u : ℕ → ℕ) (n : S.MvPolynomialAevalCondition) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).integralIdentity (n i ℓ) = 0) ∧ ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.logFactorization u n (fun _ _ => L2Point.o) i ≤ C
variable {S}
structure SurjTendstoLogFactorizationRepData (u : ℕ → ℕ) (v : S.MetricSpaceBotGtMulActionRepData) (pt : S.MvPolynomialAevalCondition → v.B) : Prop where
  surj : ∀ p, ∃ n, S.IntegralIdentityFilterCondition u n ∧ pt n = p
  distEqPow : ∀ n n', S.IntegralIdentityFilterCondition u n → S.IntegralIdentityFilterCondition u n' →
    Tendsto (S.logFactorization u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  existsSmulInvSmulCastNeZero : ∀ (g : ProjectiveVarietiesImpl) n, S.IntegralIdentityFilterCondition u n → S.IntegralIdentityFilterCondition u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  inlCondition_2 : ∀ (x : S.X) y, S.InlCondition y x.1 →
    S.IntegralIdentityFilterCondition u (fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)
  hTendstoGt : ∀ (x : S.X) y n, S.InlCondition y x.1 → S.IntegralIdentityFilterCondition u n → Tendsto (fun i =>
    (∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.limUnderAtTop x (pt n)))
structure LogBoundInlConditionFilterRepData (u : ℕ → ℕ) (v : S.MetricSpaceBotGtMulActionRepData) : Prop where
  logBound_16 : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0), S.InlCondition y x.1 → S.InlCondition y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (y i) (ρ i) ∧ BinaryForms.IsIntegerStepWithin (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ c * S.lam i ∧
      (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i => S.d.logBound_16 (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.limUnderAtTop x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.InlCondition y x.1 → S.InlCondition y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (y i) (c * S.lam i) ∧ BinaryForms.IsIntegerStepWithin (y' i) (c * S.lam i) ∧
      S.d.primesLog (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.limUnderAtTop x n + v.limUnderAtTop z n - e ≤ v.limUnderAtTop (x ⊞ z) n
end IndepCondition

end ArithmeticProofFramework.Ultralimits

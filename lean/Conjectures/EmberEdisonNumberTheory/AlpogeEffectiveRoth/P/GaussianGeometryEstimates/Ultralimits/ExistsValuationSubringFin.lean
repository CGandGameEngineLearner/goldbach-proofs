module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Dense
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.SubfieldLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.DataAt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction OfDistEqIsIsometricSMulTheory
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

section BoxShearEstimates
variable (u : ℕ → ℕ)
private abbrev filterInProof_2 (i : ℕ) : MetricSpaceCountablePolynomialDep S.A := dataAt S.A (u i)

variable {S u}
private def ArithmeticRelativeFormCarrier (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) (n : S.MvPolynomialAevalCondition) : Prop := ∀ i ℓ, (q i).coordImpl ℓ = n i ℓ.1

private theorem ArithmeticRelativeFormCarrier.logFactorizationEqLam {q q' : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n n' : S.MvPolynomialAevalCondition} (h : ArithmeticRelativeFormCarrier q n) (h' : ArithmeticRelativeFormCarrier q' n')
    (i : ℕ) : S.logFactorization u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [TransIsBigOCeilLtAddOneTheory.lamIdentity_14, div_pow, PiLpEvalIffCarrier.distEqSubmodule, logFactorization, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', submoduleInProof_112]
  ring

private theorem ArithmeticRelativeFormCarrier.tagsIdentity {q : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n : S.MvPolynomialAevalCondition} (h : ArithmeticRelativeFormCarrier q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      PiLpEvalIffCarrier.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [PiLpEvalIffCarrier.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, submoduleInProof_112]
  ring

private theorem indepCondition_5 : ArithmeticRelativeFormCarrier (S := S) (u := u) (fun _ => .algebraMapIdentity) fun _ _ => L2Point.o := fun _ _ => rfl

private theorem ArithmeticRelativeFormCarrier.bddIntegralIdentity {q : submoduleInProof_22 S (S.filterInProof_2 u)} {n : S.MvPolynomialAevalCondition} (h : ArithmeticRelativeFormCarrier q.val n)
    (integralIdentity : ∀ i ℓ, (S.A.pl ℓ).integralIdentity (n i ℓ) = 0) : S.IntegralIdentityFilterCondition u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨integralIdentity, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.logFactorizationEqLam indepCondition_5]
  exact pow_le_pow_left₀ (by positivity) hi 2

private theorem IntegralIdentityFilterCondition.inlConditionIdentity_3 {n : S.MvPolynomialAevalCondition} (h : S.IntegralIdentityFilterCondition u n) : ∃ q : submoduleInProof_22 S (S.filterInProof_2 u), ArithmeticRelativeFormCarrier q.val n := by
  obtain ⟨integralIdentity, C, hC⟩ := h
  have coords : ArithmeticRelativeFormCarrier (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => integralIdentity i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.logFactorizationEqLam indepCondition_5] at hi
  exact Real.le_sqrt_of_sq_le hi

open Classical in
private def subfieldFilter (n : S.MvPolynomialAevalCondition) : subfieldInProof_3 S (S.filterInProof_2 u) :=
  if h : S.IntegralIdentityFilterCondition u n then separationQuotientUltrafilter.mk h.inlConditionIdentity_3.choose else separationQuotientUltrafilter.mk submoduleInProof_22.algebraMapIdentity

private theorem ArithmeticRelativeFormCarrier.subfieldFilterIdentity {q : submoduleInProof_22 S (S.filterInProof_2 u)} {n : S.MvPolynomialAevalCondition} (h : ArithmeticRelativeFormCarrier q.val n) (hn : S.IntegralIdentityFilterCondition u n) :
    subfieldFilter n = separationQuotientUltrafilter.mk q := by
  rw [subfieldFilter, dite_eq_left hn]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => PiLpEvalIffCarrier.ext fun ℓ => (hn.inlConditionIdentity_3.choose_spec i ℓ).trans (h i ℓ).symm)

private theorem mvPolynomialEqAlgOfSize (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) :
    ∃ n : S.MvPolynomialAevalCondition, ArithmeticRelativeFormCarrier q n ∧ ∀ i ℓ, (S.A.pl ℓ).integralIdentity (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ valueEqZero_7 (u i) then (q i).coordImpl ⟨ℓ, h⟩ else L2Point.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).integralIdentityEqZero_4 ⟨ℓ, h⟩, (S.A.pl ℓ).integralIdentityEqZero]

private theorem subfieldLamSubfieldFilter (H : ∀ᶠ i in (R.U : Filter ℕ), (S.filterInProof_2 u i).ModelCondition) :
    SurjTendstoLogFactorizationRepData u (subfieldLam H) subfieldFilter where
  surj p := by
    obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
    obtain ⟨n, h, integralIdentity⟩ := mvPolynomialEqAlgOfSize q.val
    exact ⟨n, h.bddIntegralIdentity integralIdentity, h.subfieldFilterIdentity (h.bddIntegralIdentity integralIdentity)⟩
  distEqPow n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.inlConditionIdentity_3
    obtain ⟨q', h'⟩ := hn'.inlConditionIdentity_3
    rw [h.subfieldFilterIdentity hn, h'.subfieldFilterIdentity hn']
    exact ((separationQuotientUltrafilter.tendstoGtDist q q').pow 2).congr fun i => (h.logFactorizationEqLam h' i).symm
  existsSmulInvSmulCastNeZero g n hn := by
    obtain ⟨q, h⟩ := hn.inlConditionIdentity_3
    have h' : ArithmeticRelativeFormCarrier (q.valuationStrictBound g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.bddIntegralIdentity fun i ℓ => (S.A.integralIdentityIdentity_3 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.subfieldFilterIdentity hn, h'.subfieldFilterIdentity hn']
    exact subfieldIdentityEq g q
  inlCondition_2 x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : ArithmeticRelativeFormCarrier (submoduleInProof_208 H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.bddIntegralIdentity fun i ℓ => ((S.A.pl ℓ).integralIdentityIdentity _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.subfieldFilterIdentity hn]
    exact (congrArg (subfieldInProof_6 H) e).trans (subfieldEqSubmodule H ⟨y, b⟩)
  hTendstoGt x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.inlConditionIdentity_3
    rw [h.subfieldFilterIdentity hn]
    change Tendsto _ _ (𝓝 (lamInProof_26 x.1 (separationQuotientUltrafilter.mk q)))
    rw [e]
    exact (tendstoGtLam_12 H ⟨y, b⟩ q).congr fun i => (h.tagsIdentity (y i) i).symm
end BoxShearEstimates

theorem existsValuationSubringFin (u : ℕ → ℕ) :
    ∃ v : S.MetricSpaceBotGtMulActionRepData, ∃ pt : S.MvPolynomialAevalCondition → v.B, (valuationSubringInProof.fin u).SubringLamCondition R → v.ModelCondition ∧ SurjTendstoLogFactorizationRepData u v pt := by
  by_cases h : (valuationSubringInProof.fin u).SubringLamCondition R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.filterInProof_2 u i).ModelCondition := h.1.mono fun i hi => dataAt_2 S.A hi
    exact ⟨subfieldLam H, subfieldFilter, fun _ => ⟨subfieldLam_2 H, subfieldLamSubfieldFilter H⟩⟩
  · let : IsCompleteCAT0 PUnit := { exists_mid_dist_sq_le := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjectiveVarietiesImpl PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, limUnderAtTop := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end IndepCondition

end ArithmeticProofFramework.Ultralimits

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.MatrixEqInl
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction FromColsISupSumTheory
universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem stepGt_3 (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) :
    IsL2Filtration fun b => columnSpan v fun i => (y i).step (b - β i) :=
  L2Filtration.stepGt_4 (monotoneInProof_11 v) (topIdentityImp hvImpl) (leBotIffSBound v) (subLeSum_2 v)
    fun i => (y i).shift (β i)

def subInProof_98 (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) : L2Filtration (M.Sub ρ) :=
  L2Filtration.ofIsL2Filtration (fun b => columnSpan v fun i => (y i).step (b - β i)) (stepGt_3 hvImpl y β)

theorem stepIdentity_14 (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (subInProof_98 hvImpl y β).step b = columnSpan v fun i => (y i).step (b - β i) := rfl

theorem stepIffSubmoduleSystem (hvImpl : GaussianRealCondition v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (subInProof_98 hvImpl y β).step b ≤ S ↔ ∀ i, SubmoduleSystem.Sub.columnImage (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S :=
  iSup_le_iff

omit [DecidableEq ρ] in
theorem subEqCard_3 (hm : M.mass = 1) : totalRank (M.Sub ρ) = Fintype.card ρ := by
  rw [← mul_one (Fintype.card ρ : ℝ), ← hm]
  exact FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass

theorem stepIdentity_12 (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) :
    stepCard v y β = fun b => val ((subInProof_98 hvImpl y β).step b) - if b < 0 then totalRank (M.Sub ρ) else 0 := by
  rw [subEqCard_3 hm]
  rfl

theorem stepIdentityEq_2 (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) :
    jd v y β = (subInProof_98 hvImpl y β).firstMoment := by
  rw [jd, stepIdentity_12 hm hvImpl, L2Filtration.stepIdentity_7]

theorem addEqNatAbs (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    subInProof_98 hvImpl y (fun i => β i + c) = (subInProof_98 hvImpl y β).shift c := by
  ext1
  funext b
  simp only [stepIdentity_14, L2Filtration.natAbsEqStep, sub_sub, add_comm c]

theorem mulIdentity_310 (hvImpl : GaussianRealCondition v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    subInProof_98 hvImpl (fun i => ξ • y i) (fun i => ξ * β i) = ξ • subInProof_98 hvImpl y β := by
  ext1
  funext b
  rcases eq_or_ne ξ 0 with rfl | h
  · simp only [stepIdentity_14, RadialMetricAction.valueEqZero_3, NNReal.coe_zero, zero_mul, sub_zero, L2Filtration.stepEqBot]
    split_ifs
    exacts [topIdentityImp hvImpl, leBotIffSBound v]
  · simp only [stepIdentity_14, L2Filtration.stepBoundInProof h, sub_div, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h)]

theorem stepBoundInProof_20 (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (subInProof_98 hvImpl y fun i => s * β i + t * β' i).step c ≤
      (s • subInProof_98 hvImpl y β ⊞₂ t • subInProof_98 hvImpl y β').step c := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs.bot_lt
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht.bot_lt
  rw [L2Filtration.stepEqIcc]
  refine le_iInf₂ fun c' hc' => (stepIffSubmoduleSystem hvImpl).2 fun i => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = c - (s * β i + t * β' i) := ⟨_, rfl⟩
  rw [← ha]
  refine le_iSup_of_le (s * (a + β i)) (le_inf ?_ ?_)
  · rw [L2Filtration.stepBoundInProof hs, mul_div_cancel_left₀ _ hs'.ne']
    simpa only [add_sub_cancel_right] using (stepIffSubmoduleSystem hvImpl (y := y) (β := β) (b := a + β i)).1 le_rfl i
  · rw [L2Filtration.stepBoundInProof ht]
    refine le_trans (SubmoduleSystem.Sub.scalarColumnImageInclusion _ ((y i).anti ?_)) ((stepIffSubmoduleSystem hvImpl).1 le_rfl i)
    have e : c = s * (a + β i) + t * (a + β' i) := by linear_combination -ha - a * hst
    rw [sub_le_iff_le_add, div_le_iff₀ ht']
    linarith [Set.mem_Iio.1 hc']

end ArithmeticProofFramework

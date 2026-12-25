module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.SubLeCard
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.VolumeRealIooOfLeIInfTheory
open RadialMetricAction FromColsISupSumTheory FiniteMassSubmoduleSystem
universe u

section BoundCondition
variable {L : Type*} [CompleteRankLattice L] {Z y : L2Filtration L} {ξ : ℝ}

theorem stepBoundInProof_46 (hy : y.LowStepFtopData ξ) (b : ℝ) : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := L2Filtration.stepBoundInProof_3 Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem stepBoundInProof_49 (hy : y.LowStepFtopData ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  refine L2Filtration.stepBoundInProof_5 (z := Z.shift ξ) (fun a c => ?_) b
  rcases le_or_gt c ξ with h | h
  · exact inf_le_left.trans (Z.anti (by linarith))
  · rw [hy.high c h, inf_bot_eq]
    exact bot_le

def cardBound (z : L2Filtration L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem cardBoundNonneg (z : L2Filtration L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cardBound z g r :=
  sub_nonneg.2 (L2Filtration.strictMonotoneLe (z.anti (by linarith)))

theorem tendstoCardBound {z : L2Filtration L} {g : ℝ} (sumLeMul : z.rankMeasure {g} = 0) : Tendsto (cardBound z g) (𝓝 0) (𝓝 0) := by
  have cont := (z.continuousAtGtStep sumLeMul).tendsto
  have low : Tendsto (fun r : ℝ => g - r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (sub_zero g)
  have high : Tendsto (fun r : ℝ => g + r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (add_zero g)
  have lim := (cont.comp low).sub (cont.comp high)
  rwa [sub_self] at lim
end BoundCondition

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.SubAntiAntitoneCastSuccLeSuccData) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).LowStepFtopData ξ)
  {ϱ : ℝ≥0} (hLamBound_3 : ϱ ≠ 0)
include hg hy hLamBound_3

omit [Fintype κ] in
theorem stepBoundInProof_57 {b : ℝ} (j : Fin (C.n + 1)) (signIdentity : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have cut : z.step (g j) = (ϱ • z).step (ϱ * g j) := by
    rw [L2Filtration.stepBoundInProof hLamBound_3, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hLamBound_3)]
  rcases hg j with e | e | e <;> rw [e]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  rw [cut]
  rcases le_or_gt b (ϱ * g j - ξ) with h | h
  · exact .inl fun i => ((ϱ • z).anti (by linarith)).trans (stepBoundInProof_46 (hy i) b)
  · have h' : ϱ * g j + ξ ≤ b := not_lt.1 fun l => signIdentity ⟨h, l⟩
    exact .inr fun i => (stepBoundInProof_49 (hy i) b).trans ((ϱ • z).anti (by linarith))

theorem stepLeIoo (hvImpl : GaussianRealCondition v) (hξ : 0 ≤ ξ) (b : ℝ) :
    rank (columnSpan v fun i => (ϱ • z ⊞₂ y i).step b) - rank (columnSpan v fun i => C.subInProof_32 Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := NNReal.coe_pos.2 hLamBound_3.bot_lt
  have nonneg : ∀ j, 0 ≤ (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      (fun _ => Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ)) b := fun j =>
    indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (cardBoundNonneg z _ (by positivity))) b
  by_cases isOpenMemTarget : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := isOpenMemTarget
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    refine subLeCard_2 hvImpl C (fun i => le_trans ?_ (stepBoundInProof_46 (hy i) b))
      (fun i => (stepBoundInProof_49 (hy i) b).trans ?_) fun k => ?_
    · rw [L2Filtration.stepBoundInProof hLamBound_3]
      refine z.anti ?_
      rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
    · rw [L2Filtration.stepBoundInProof hLamBound_3]
      refine z.anti ?_
      rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rcases hg k with e | e | e <;> rw [e]
      exacts [.inr le_top, .inl bot_le, (le_total _ _).imp (z.anti ·) (z.anti ·)]
  · rw [leAntisymmImageGt hvImpl C fun j => stepBoundInProof_57 C hg hy hLamBound_3 j fun hj => isOpenMemTarget ⟨j, hj⟩, sub_self]
    exact Finset.sum_nonneg fun j _ => nonneg j

theorem stepConditionLeCard (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (hξ : 0 ≤ ξ) :
    jd v (fun i => ϱ • z ⊞₂ y i) 0 - jd v (fun i => C.stepCondition_4 (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ)) := by
  have int := integrableInProof_2 hm hvImpl (fun i => ϱ • z ⊞₂ y i) 0
  have isIntegralIff := integrableInProof_2 (C.valueNonnegPolynomialLe.eNNRealLeMetric.trans hm) hvImpl (fun i => C.stepCondition_4 (ϱ • z ⊞₂ y i)) 0
  have contDiffEqFderiv : ∀ j, Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ)) := fun j =>
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [jd, jd, ← integral_sub int isIntegralIff]
  refine le_of_le_of_eq (integral_mono (int.sub isIntegralIff) (integrable_finsetSum Finset.univ fun j _ => contDiffEqFderiv j)
    fun b => ?_) ?_
  · refine (sub_sub_sub_cancel_right _ _ _).trans_le ?_
    simp only [Pi.zero_apply, sub_zero]
    exact stepLeIoo C hg hy hLamBound_3 hvImpl hξ b
  · rw [integral_finsetSum _ fun j _ => contDiffEqFderiv j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring

omit hg hy hLamBound_3 [Fintype ρ] [DecidableEq ρ] in
theorem tendstoGeCard (sumLeMul : ∀ a, z.rankMeasure {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have radius : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / ϱ) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).const_div_atTop _
  simpa using tendsto_finsetSum Finset.univ fun j _ =>
    (((tendstoCardBound (sumLeMul (g j))).comp radius).const_mul (Fintype.card κ : ℝ)).const_mul (2 * ξ)

end ArithmeticProofFramework.VolumeRealIooOfLeIInfTheory

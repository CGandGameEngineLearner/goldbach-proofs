module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepConst2

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace OfLeAddMulLipschitzWithTheory

variable (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F) (x : submonoidEnd_2 Λ M)

section Density
@[reducible] local instance instMetricSpaceSubmonoidEnd : MetricSpace (submonoidEnd_2 Λ M) := RealValuedLattice.metricSpaceInProof

private theorem continuousInProof_37 {Y : Type*} [PseudoMetricSpace Y] {F : submonoidEnd_2 Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(rankDistance x y)) : Continuous F := continuous_iff_continuousAt.2 fun y => by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun x => h x y) ?_)
  have lim : Tendsto (fun x => rankDistance x y) (𝓝 y) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  simpa using lim.sqrt.const_mul C

private theorem continuousSubmonoidEnd : Continuous (submonoidEnd_2.isIntegralToSubring s z : submonoidEnd_2 Λ M → ℝ) := continuousInProof_37 (radius z) fun x y =>
  abs_sub_le_iff.2 ⟨submonoidEnd_2.subLeMatrix s z x y, supCommInfCommEq x y ▸ submonoidEnd_2.subLeMatrix s z y x⟩

private theorem continuousSubmonoidEnd_2 : Continuous (L2Filtration.ofLatticeElement : submonoidEnd_2 Λ M → submonoidEnd Λ M) := continuousInProof_37 1 fun x y => by
  rw [← L2Filtration.distIdentity_19, Real.sqrt_sq dist_nonneg, one_mul]

private theorem isClosedLeClosureSubsetLe {F G : submonoidEnd_2 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : SaturatedFiltration M), c.submonoidEnd_3 Λ f = L2Filtration.ofLatticeElement x → F x ≤ G x) (x : submonoidEnd_2 Λ M) : F x ≤ G x := by
  refine (isClosed_le hF hG).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔟, -, fin, -, isOpenMemTarget, -⟩ := submonoidEnd_2.genBound_4 x x (half_pos hε)
  exact ⟨_, h _ f _ (stepConstEqSubmonoidEnd 𝔟 fin f), isOpenMemTarget.trans_lt (half_lt_self hε)⟩

theorem matrixLeSubmonoidEnd_3 : conePairing (L2Filtration.ofLatticeElement x) (submonoidEnd.coeffEqSupport Λ z) ≤ submonoidEnd_2.isIntegralToSubring s z x := by
  refine isClosedLeClosureSubsetLe (continuousGtMatrix.comp (continuousSubmonoidEnd_2.prodMk continuous_const)) (continuousSubmonoidEnd s z)
    (fun x f c e => ?_) x
  have := piFiniteIccLe (Λ := Λ) c f s 0 z
  rwa [e, xIdentity, submonoidEndIdentity, submonoidEndIdentity, submonoidEnd_2.isConstructibleMemAsIdeal, zero_add, matrixIdentity] at this

theorem submonoidEndLeMatrix_4 : submonoidEnd_2.isIntegralToSubring s z x ≤ conePairing (L2Filtration.ofLatticeElement (x.1 s)) z := by
  have fib : ∀ x : submonoidEnd_2 Λ M, submonoidEnd.ringHomBound (L2Filtration.ofLatticeElement x) s = L2Filtration.ofLatticeElement (x.1 s) := fun x => L2Filtration.stepIdentityApplyIteEq ..
  have cont : Continuous fun x : submonoidEnd_2 Λ M => submonoidEnd.ringHomBound (L2Filtration.ofLatticeElement x) s :=
    (L2Filtration.lipschitzWithInProof (submonoidEnd_2.ev s) (submonoidEnd_2.aevalEqEval_2 s) (submonoidEnd_2.submonoidEndEqTop s)).continuous.comp continuousSubmonoidEnd_2
  rw [← fib]
  refine isClosedLeClosureSubsetLe (continuousSubmonoidEnd s z) (continuousGtMatrix.comp (cont.prodMk continuous_const)) (fun x f c e => ?_) x
  have := matrixBound_46 (Λ := Λ) c f s z
  rwa [e, submonoidEndIdentity, matrixIdentity] at this

theorem submonoidEndLeDist : submonoidEnd_2.isIntegralToSubring s z x - submonoidEnd_2.isIntegralToSubring s z' x ≤ dist z z' * radius (L2Filtration.ofLatticeElement x) := by
  refine isClosedLeClosureSubsetLe ((continuousSubmonoidEnd s z).sub (continuousSubmonoidEnd s z'))
    ((continuousSubmonoidEnd_2.dist continuous_const).const_mul _) (fun x f c e => ?_) x
  have := subLeDist_17 (Λ := Λ) c f s z z'
  rwa [e, submonoidEndIdentity, submonoidEndIdentity] at this
end Density

theorem continuousGtSubmonoidEnd : Continuous fun z : M.F => submonoidEnd_2.isIntegralToSubring s z x := by
  refine (LipschitzWith.of_le_add_mul' (radius (L2Filtration.ofLatticeElement x)) fun z z' => ?_).continuous
  linarith [submonoidEndLeDist s z z' x]

theorem measurableGtStep : Measurable fun a => submonoidEnd_2.isIntegralToSubring s z (ξ.step a) := by
  have botValBotGt : ∀ {y y' : M.F}, y ≤ y' → Measurable fun a => submonoidEnd_2.isIntegralToSubring s y' (ξ.step a) - submonoidEnd_2.isIntegralToSubring s y (ξ.step a) :=
    fun h => Antitone.measurable fun a b hab => by linarith [submonoidEnd_2.subBound_11 s (ξ.anti hab) h]
  simpa [submonoidEnd_2.isConstructibleMemAsIdeal] using (botValBotGt (le_sup_right : 0 ≤ z ⊔ 0)).fun_sub (botValBotGt (le_sup_left : z ≤ z ⊔ 0))

theorem integrableStep_2 : Integrable (L2Filtration.stepInProof_9 (submonoidEnd_2.isIntegralToSubring s z) ξ) := by
  refine L2Filtration.integrableStep (measurableGtStep ξ s z) ?_ ?_
    fun a => ⟨matrixLeSubmonoidEnd_3 s z _, submonoidEndLeMatrix_4 s z _⟩
  · simpa only [submonoidEndIdentity_2, submonoidEnd.coeffEqSupport, L2Filtration.measurableSndEq] using L2Filtration.integrableGtStep_2 ξ (submonoidEnd.coeffEqSupport Λ z)
  · simpa only [submonoidEndIdentity_2] using! L2Filtration.integrableGtStep_2 (ξ.ringHomBound s) z

private theorem stepSubmonoidEnd {z₁ z z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |L2Filtration.stepInProof_9 (submonoidEnd_2.isIntegralToSubring s z) ξ a| ≤ |L2Filtration.stepInProof_9 (submonoidEnd_2.isIntegralToSubring s z₁) ξ a| + |L2Filtration.stepInProof_9 (submonoidEnd_2.isIntegralToSubring s z₂) ξ a| := by
  simp only [L2Filtration.stepInProof_9]
  split_ifs
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      |>.trans_eq (add_comm _ _)
    · linarith [submonoidEnd_2.subBound_11 s (le_top : ξ.step a ≤ ⊤) h₂]
    · linarith [submonoidEnd_2.subBound_11 s (le_top : ξ.step a ≤ ⊤) h₁]
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [submonoidEndEqZero] using submonoidEnd_2.subBound_11 s (bot_le : ⊥ ≤ ξ.step a) h₁
    · simpa only [submonoidEndEqZero] using submonoidEnd_2.subBound_11 s (bot_le : ⊥ ≤ ξ.step a) h₂

theorem tendstoGtAtTop_13 : Tendsto (fun A : ℝ≥0 => submonoidEnd.isIntegralToSubring s (z.truncate A) ξ) atTop (𝓝 (submonoidEnd.isIntegralToSubring s z ξ)) := by
  simp only [submonoidEnd.isIntegralToSubring, L2Filtration.stepIdentity_30 (integrableStep_2 ξ s _)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun A => (integrableStep_2 ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => stepSubmonoidEnd ξ s (z.iccMembership_6 A).1 (z.iccMembership_6 A).2 a)
    ((integrableStep_2 ξ s _).abs.add (integrableStep_2 ξ s _).abs) (.of_forall fun a => ?_)
  have lim : ∀ x : submonoidEnd_2 Λ M, Tendsto (fun A : ℝ≥0 => submonoidEnd_2.isIntegralToSubring s (z.truncate A) x) atTop (𝓝 (submonoidEnd_2.isIntegralToSubring s z x)) := fun x =>
    ((continuousGtSubmonoidEnd s x).tendsto z).comp z.tendstoGeAtTop
  simp only [L2Filtration.stepInProof_9]
  split_ifs
  exacts [(lim _).sub (lim _), (lim _).sub_const 0]

private theorem submonoidEndConst {R : ℝ} (hz : z.LowStepFtopData R) (x y : submonoidEnd_2 Λ M) (h : y ≤ x) :
    |submonoidEnd_2.isIntegralToSubring s z x - submonoidEnd_2.isIntegralToSubring s z y| ≤ R * (val x - val y) := by
  have const : ∀ c (x : submonoidEnd_2 Λ M), submonoidEnd_2.isIntegralToSubring s (L2Filtration.const c : M.F) x = c * val x := fun c x => by
    rw [← L2Filtration.natAbsEqConst, submonoidEnd_2.natAbsEqAdd_2, submonoidEnd_2.isConstructibleMemAsIdeal, zero_add]
  have low := submonoidEnd_2.subBound_11 s h (z := L2Filtration.const (-R)) (z' := z) fun a => by
    rw [L2Filtration.constEqBot]
    split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have high := submonoidEnd_2.subBound_11 s h (z := z) (z' := L2Filtration.const R) fun a => by
    rw [L2Filtration.constEqBot]
    split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  rw [const, const] at low high
  rw [abs_le]
  constructor <;> linarith

theorem continuousInProof_16 (A : ℝ≥0) : Continuous (submonoidEnd.isIntegralToSubring s (z.truncate A) : submonoidEnd Λ M → ℝ) := by
  refine (LipschitzWith.of_le_add_mul' (A * √(totalRank (submonoidEnd_2 Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (L2Filtration.subLeDist_25 A.coe_nonneg
    (subLeMul_3 (submonoidEndConst s _ (z.lowIteEqLeft A))) (integrableStep_2 ξ s _) (integrableStep_2 η s _))

end OfLeAddMulLipschitzWithTheory
end BinaryForms
end ArithmeticProofFramework

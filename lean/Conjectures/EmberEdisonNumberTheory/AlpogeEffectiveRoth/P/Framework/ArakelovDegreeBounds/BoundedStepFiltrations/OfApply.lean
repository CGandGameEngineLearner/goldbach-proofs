module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L] {s s' : ℝ → L} {x y : L2Filtration L}

structure AntiAntitoneLowAntiData (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem LowStepFtopData.of_applyInProof {R : ℝ} (h : LowStepFtopData x R) : AntiAntitoneLowAntiData x.step :=
  ⟨x.anti, ⟨_, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by simp)⟩⟩

theorem stepInProof_2 (h : (range x.step).Finite) : AntiAntitoneLowAntiData x.step :=
  let ⟨_, hR⟩ := existsHxStep h
  hR.of_applyInProof

theorem AntiAntitoneLowAntiData.filterLePow (h : AntiAntitoneLowAntiData s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  refine ⟨|a| + |b|, by positivity, fun c hc => top_le_iff.1 (ha ▸ h.anti ?_),
    fun c hc => le_bot_iff.1 (hb ▸ h.anti ?_)⟩
  · linarith [neg_abs_le a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]

theorem AntiAntitoneLowAntiData.intermediateFieldGt (h : AntiAntitoneLowAntiData s) (c : ℝ) : AntiAntitoneLowAntiData fun a => s (a - c) := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  exact ⟨fun _ _ e => h.anti (sub_le_sub_right e c), ⟨a + c, by simpa⟩, ⟨b + c, by simpa⟩⟩

theorem AntiAntitoneLowAntiData.degreeOfLeN (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') : AntiAntitoneLowAntiData fun a => s a ⊓ s' a := by
  obtain ⟨R, -, low, high⟩ := h.filterLePow
  obtain ⟨R', -, optionEquivLeftNeAeval, -⟩ := h'.filterLePow
  refine ⟨h.anti.inf h'.anti, ⟨min (-R) (-R'), ?_⟩, ⟨R, by rw [high R le_rfl, bot_inf_eq]⟩⟩
  rw [low _ (min_le_left _ _), optionEquivLeftNeAeval _ (min_le_right _ _), inf_idem]

theorem AntiAntitoneLowAntiData.submoduleEqTop (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') : AntiAntitoneLowAntiData fun a => s a ⊔ s' a := by
  obtain ⟨R, -, low, high⟩ := h.filterLePow
  obtain ⟨R', -, -, hAnti⟩ := h'.filterLePow
  refine ⟨h.anti.sup h'.anti, ⟨-R, by rw [low _ le_rfl, top_sup_eq]⟩, ⟨max R R', ?_⟩⟩
  rw [high _ (le_max_left _ _), hAnti _ (le_max_right _ _), sup_idem]

def subMembership (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then totalRank L else 0

theorem AntiAntitoneLowAntiData.integrableSubMembership (h : AntiAntitoneLowAntiData s) : Integrable (subMembership s) := by
  obtain ⟨R, hR, low, high⟩ := h.filterLePow
  have h₁ : Antitone fun a => val (s a) := fun a b e => RealValuedLattice.strictMonotoneLe (h.anti e)
  have h₂ : Antitone fun a : ℝ => if a < 0 then totalRank L else 0 := fun a b e => by
    dsimp only
    split_ifs with hb ha ha
    exacts [le_rfl, absurd (e.trans_lt hb) ha, CompleteRankLattice.ordNonneg, le_rfl]
  have int : IntegrableOn (subMembership s) (Icc (-R) R) := ((h₁.antitoneOn _).integrableOn_isCompact isCompact_Icc).sub
    ((h₂.antitoneOn _).integrableOn_isCompact isCompact_Icc)
  refine int.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [subMembership, low a (not_le.1 h).le, ite_eq_left (by linarith), totalRank, sub_self]
  · rw [subMembership, high a (not_le.1 h).le, ite_eq_right (by linarith), CompleteRankLattice.val_bot, sub_self]

theorem relEqSubMembership_4 (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = subMembership s a - subMembership (fun a => s a ⊓ s' a) a := by
  rw [rel, subMembership, subMembership]; ring

theorem relEqSubMembership_3 (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = subMembership (fun a => s a ⊔ s' a) a - subMembership s' a := by
  rw [relEqSub_2, subMembership, subMembership]; ring

theorem AntiAntitoneLowAntiData.integrableGtRel (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') : Integrable fun a => rel (s a) (s' a) := by
  simp only [relEqSubMembership_4 s s']
  exact h.integrableSubMembership.sub (h.degreeOfLeN h').integrableSubMembership

theorem AntiAntitoneLowAntiData.relEqSubMembership (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') :
    ∫ a, rel (s a) (s' a) = (∫ a, subMembership s a) - ∫ a, subMembership (fun a => s a ⊓ s' a) a := by
  simp only [relEqSubMembership_4 s s']
  exact integral_sub h.integrableSubMembership (h.degreeOfLeN h').integrableSubMembership

theorem AntiAntitoneLowAntiData.relEqSubMembership_2 (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') :
    ∫ a, rel (s a) (s' a) = (∫ a, subMembership (fun a => s a ⊔ s' a) a) - ∫ a, subMembership s' a := by
  simp only [relEqSubMembership_3 s s']
  exact integral_sub (h.submoduleEqTop h').integrableSubMembership h'.integrableSubMembership

theorem antiInProof : LowStepFtopData (0 : L2Filtration L) 0 :=
  ⟨fun a ha => constEqTop_2 (by simpa using ha), fun _ ha => constEqBot_3 ha⟩

theorem subMembershipEqZero_4 : ∫ a, subMembership (0 : L2Filtration L).step a = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
  · rw [subMembership, stepEqBot, ite_eq_left h.le, ite_eq_left h, totalRank, sub_self, Pi.zero_apply]
  · rw [subMembership, stepEqBot, ite_eq_right h.not_ge, ite_eq_right h.not_gt, CompleteRankLattice.val_bot, sub_self, Pi.zero_apply]

theorem AntiAntitoneLowAntiData.addEqRange (h : AntiAntitoneLowAntiData x.step) : x.firstMoment = ∫ a, subMembership x.step a := by
  have h₀ : AntiAntitoneLowAntiData (0 : L2Filtration L).step := antiInProof.of_applyInProof
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (jointRankMeasure x 0) := (integrableGt_2 x 0).sub (integrableGtMeasure_2 x 0)
  have pos := maxEqRel x 0
  have neg := maxEqRel 0 x
  rw [measureIdentity_8 x 0, integral_map measurable_swap.aemeasurable (by fun_prop), h₀.relEqSubMembership h,
    subMembershipEqZero_4] at neg
  rw [h.relEqSubMembership h₀] at pos
  have diff : ∫ p, (max (p.1 - p.2) 0 - max (-(p.1 - p.2)) 0) ∂jointRankMeasure x 0 = x.firstMoment := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
    rw [integral_sub (integrableGt_2 x 0) (integrableGtMeasure_2 x 0), ← measureIdentity_7, ← measureIdentity_6, valueEqZero_6, sub_zero]
  have isIntegralIff : Integrable (fun p : ℝ × ℝ => max (-(p.1 - p.2)) 0) (jointRankMeasure x 0) := int.neg.pos_part
  rw [integral_sub int.pos_part isIntegralIff, pos] at diff
  simp only [Prod.fst_swap, Prod.snd_swap, inf_comm ((0 : L2Filtration L).step _)] at neg
  simp only [neg_sub, neg] at diff
  linarith

theorem AntiAntitoneLowAntiData.integrableOnIoi (hx : AntiAntitoneLowAntiData x.step) (hy : AntiAntitoneLowAntiData y.step) : IntegrableOn (integratedRelativeRank x y) (Ioi 0) := by
  obtain ⟨R, hR, low, high⟩ := hx.filterLePow
  obtain ⟨R', hR', optionEquivLeftNeAeval, hAnti⟩ := hy.filterLePow
  have wxImpl : LowStepFtopData x (R + R') := ⟨fun a ha => low a (by linarith), fun a ha => high a (by linarith)⟩
  have wyImpl : LowStepFtopData y (R + R') := ⟨fun a ha => optionEquivLeftNeAeval a (by linarith), fun a ha => hAnti a (by linarith)⟩
  have anti : Antitone (integratedRelativeRank x y) := fun r r' e =>
    integral_mono (hx.integrableGtRel (hy.intermediateFieldGt r')) (hx.integrableGtRel (hy.intermediateFieldGt r)) fun a =>
      relBound _ (y.anti (sub_le_sub_left e a))
  refine Integrable.mono' (g := (Ioc 0 (2 * (R + R'))).indicator fun _ => 2 * (R + R') * totalRank L)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
    anti.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  rw [Real.norm_of_nonneg (valueNonneg_34 x y r)]
  refine iocBound_4 wxImpl wyImpl (fun a => ?_) hr
  rw [rel]
  linarith [CompleteRankLattice.leTopOrdNonnegLe (x.step a), CompleteRankLattice.padicValRatNonneg (x.step a ⊓ y.step a)]

theorem stepIdentity_51 (hx : (range x.step).Finite) : ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  have anti : Antitone fun a => val (x.step a) := fun a b e => RealValuedLattice.strictMonotoneLe (x.anti e)
  filter_upwards [compl_mem_ae_iff.2 (anti.countable_not_continuousAt.measure_zero volume)] with a ha
  have cont : ContinuousAt (fun a => val (x.step a)) a := not_not.1 ha
  have fin : ((val '' range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  filter_upwards [cont.eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with b hb
  have e : val (x.step b) = val (x.step a) := by
    by_contra ne
    exact hb ⟨mem_image_of_mem _ (mem_range_self b), ne⟩
  rcases le_total a b with h | h
  · exact aEqB_3 (x.anti h) e.ge
  · exact (aEqB_3 (x.anti h) e.le).symm

theorem denseRangeInProof : Dense {y : L2Filtration L | (range y.step).Finite} :=
  Metric.dense_iff.2 fun x _ hε =>
    let ⟨y, _, hy, _, h⟩ := rangeStrictBound x hε
    ⟨y, by rwa [Metric.mem_ball, dist_comm], hy⟩

theorem rangeNatAbs (hx : (range x.step).Finite) (c : ℝ) : (range (x.shift c).step).Finite :=
  hx.subset (range_subset_iff.2 fun a => mem_range_self (a - c))

theorem rangeStep_2 : (range (0 : L2Filtration L).step).Finite :=
  (toFinite {⊤, ⊥}).subset (range_subset_iff.2 fun a => by rw [stepEqBot]; split_ifs <;> simp)

theorem rangeStep_3 (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.valueEqZero_3]; exact rangeStep_2
  · exact hx.subset (range_subset_iff.2 fun a => ⟨a / t, (stepBoundInProof ht x a).symm⟩)

theorem isometryGtNatAbs (c : ℝ) : Isometry fun x : L2Filtration L => x.shift c :=
  Isometry.of_dist_eq fun x y => distIdentity_17 x y c

theorem continuousInProof_7 : Continuous (firstMoment : L2Filtration L → ℝ) := by
  have e : (firstMoment : L2Filtration L → ℝ) = fun x => conePairing (const 1) x := funext fun x => by rw [matrixEqMul, one_mul]
  rw [e]
  exact continuousGtMatrix.comp (Continuous.prodMk_right _)

theorem valueEqZero_42 : (0 : L2Filtration L).shiftByNegFirstMoment = 0 := by rw [shiftByNegFirstMoment, valueEqZero_6, neg_zero, natAbsEqX]

theorem eqOrNeFieldSimpEq (t : ℝ≥0) (x : L2Filtration L) : (t • x).shiftByNegFirstMoment = t • x.shiftByNegFirstMoment := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.valueEqZero_3, RadialMetricAction.valueEqZero_3, valueEqZero_42]
  · ext a
    rw [shiftByNegFirstMoment, shiftByNegFirstMoment, natAbsEqStep, stepBoundInProof ht, stepBoundInProof ht, natAbsEqStep, mulIdentity_2]
    congr 1
    field_simp

end L2Filtration
end ArithmeticProofFramework

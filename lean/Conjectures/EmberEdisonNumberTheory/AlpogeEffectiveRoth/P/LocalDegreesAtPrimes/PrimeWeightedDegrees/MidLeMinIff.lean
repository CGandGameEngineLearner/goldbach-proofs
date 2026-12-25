module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Length
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AddIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DiracOneAddOneEqTwo

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
open RadialMetricAction L2Filtration
variable {L : Type*} [CompleteRankLattice L] {a : ℝ} {k : ℝ≥0} {y u v : L2Filtration L}

def minMax_10 (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := min (max (t - a) 0) k

def maxMin_9 (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := max (min t a) (t + -k)

theorem minMaxNonneg (t : ℝ) : 0 ≤ minMax_10 a k t ∧ minMax_10 a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩

theorem maxMinEqId : maxMin_9 a k + minMax_10 a k = id := by
  funext t
  have := k.coe_nonneg
  simp only [Pi.add_apply, maxMin_9, minMax_10, id, min_def, max_def]
  split_ifs <;> linarith

theorem monotoneId : PrimesPminLogPminData id := ⟨monotone_id, 1, fun t => by simp⟩

theorem minMax_8 (a : ℝ) (k : ℝ≥0) : PrimesPminLogPminData (minMax_10 a k) := by
  refine ⟨fun s t h => by unfold minMax_10; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (minMaxNonneg t).1]
  exact (minMaxNonneg t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))

theorem maxMin_8 (a : ℝ) (k : ℝ≥0) : PrimesPminLogPminData (maxMin_9 a k) := by
  refine ⟨fun s t h => by unfold maxMin_9; gcongr, 1 + k, fun t => ?_⟩
  have sum : maxMin_9 a k t + minMax_10 a k t = t := congrFun maxMinEqId t
  obtain ⟨h₀, h₁⟩ := minMaxNonneg (a := a) (k := k) t
  have := mul_nonneg k.coe_nonneg (abs_nonneg t)
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t]

theorem lipschitzWithMaxMin (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (maxMin_9 a k) := by
  have evalBoundInProof := (LipschitzWith.id.min_const a).max (isometry_add_right (-(k : ℝ))).lipschitzWith
  rwa [max_self] at evalBoundInProof

def mid (a : ℝ) (k : ℝ≥0) (y : L2Filtration L) : L2Filtration L := comp (minMax_10 a k) (minMax_8 a k) y

def sumMemSubmodule_2 (a : ℝ) (k : ℝ≥0) (y : L2Filtration L) : L2Filtration L := comp (maxMin_9 a k) (maxMin_8 a k) y

theorem midEqY (a : ℝ) (k : ℝ≥0) (y : L2Filtration L) : sumMemSubmodule_2 a k y ⊞₂ mid a k y = y := by
  rw [sumMemSubmodule_2, mid, addIdentity_330 _ _ _ _ (maxMinEqId ▸ monotoneId)]
  simpa only [maxMinEqId] using monotoneIdEqX monotoneId y

theorem midEqStep (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact IntegralMapAemeasurableTheory.stepEqTop_4 _ _ fun b => h₀.trans (minMaxNonneg b).1
  · refine IntegralMapAemeasurableTheory.stepIdentity_21 _ _ fun b => ?_
    simp only [minMax_10, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact IntegralMapAemeasurableTheory.stepEqBot_4 _ _ fun b => (minMaxNonneg b).2.trans_lt (not_le.1 h₁)

theorem stepIdentity_10 (c : ℝ) : (sumMemSubmodule_2 a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  have := k.coe_nonneg
  split_ifs with h
  · refine IntegralMapAemeasurableTheory.stepIdentity_21 _ _ fun b => ?_
    simp only [maxMin_9, le_min_iff, le_max_iff, h, and_true, or_iff_left_iff_imp]
    exact fun _ => by linarith
  · refine IntegralMapAemeasurableTheory.stepIdentity_21 _ _ fun b => ?_
    simp only [maxMin_9, le_min_iff, le_max_iff, h, and_false, false_or, le_add_neg_iff_add_le]

theorem stepEqBot_9 (T : L) (c : ℝ) : (k • ofLatticeElement T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [RadialMetricAction.valueEqZero_3, stepEqBot]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [stepBoundInProof hk, stepEqBot_2, div_le_iff₀ pos, zero_mul, one_mul]

theorem midInProof : (mid a k y).LowStepFtopData k where
  low c hc := by rw [midEqStep, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [midEqStep, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]

theorem lowStepIdentity {r : ℝ} (h : y.LowStepFtopData r) : (sumMemSubmodule_2 a k y).LowStepFtopData (r + k) where
  low c hc := by
    rw [stepIdentity_10]
    split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by
    rw [stepIdentity_10]
    split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem natAbsInProof_9 {r c s : ℝ} (h : y.LowStepFtopData r) (hc : |c| ≤ s) : (y.shift c).LowStepFtopData (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩

theorem distBound_62 (u v : L2Filtration L) : dist (sumMemSubmodule_2 a k u) (sumMemSubmodule_2 a k v) ≤ dist u v := by
  simpa only [sumMemSubmodule_2, NNReal.coe_one, one_mul] using
    (lipschitzWithInProof_4 (maxMin_8 a k) (lipschitzWithMaxMin a k)).dist_le_mul u v

theorem distLeStep_2 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • ofLatticeElement (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have subMembership : PrimesPminLogPminData fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have jumpImpl : k • ofLatticeElement (y.step j) = comp _ subMembership y := by
    ext c
    rw [stepEqBot_9]
    split_ifs with c₀ c₁
    · exact (IntegralMapAemeasurableTheory.stepEqTop_4 _ _ fun b => by split_ifs <;> linarith).symm
    · exact (IntegralMapAemeasurableTheory.stepIdentity_21 _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (IntegralMapAemeasurableTheory.stepEqBot_4 _ _ fun b => by split_ifs <;> linarith).symm
  rw [jumpImpl, mid, distEqIntegral, ← ResidueGeometry.DiracSFiniteTheory.realEqStep_3 y (by linarith), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := minMaxNonneg (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [minMax_10, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [minMax_10, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]

def StepCondition_12 (y u : L2Filtration L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem stepConditionMid : StepCondition_12 y (mid a k y) := fun c => by
  rw [midEqStep]
  split_ifs <;> simp

theorem stepCondition_5 : StepCondition_12 y (sumMemSubmodule_2 a k y) := fun c => by
  rw [stepIdentity_10]
  split_ifs <;> simp

theorem StepCondition_12.natAbsInProof (h : StepCondition_12 y u) (c : ℝ) : StepCondition_12 y (u.shift c) := fun _ => h _

theorem StepCondition_12.stepCondition_7 (h : StepCondition_12 y u) (h' : StepCondition_12 y v) : StepCondition_4 u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l

theorem distBound_41 {r : ℝ≥0} (h : v.LowStepFtopData r) (u : L2Filtration L) : dist u (u.truncate r) ≤ 2 * dist u v := by
  have short := (lipschitzWithGtLam r).dist_le_mul u v
  rw [h.lamIdentity_2, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.truncate r) v]

end ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition

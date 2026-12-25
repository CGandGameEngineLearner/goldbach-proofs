module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.IocSubsetIoiSelfVolumeRealIocOfLeTheory
open RadialMetricAction RealValuedLattice L2Filtration
variable {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L']

private theorem iocBound_5 {x y : L2Filtration L} {x' y' : L2Filtration L'} {R δ : ℝ} (hx : x.LowStepFtopData R) (hy : y.LowStepFtopData R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    integratedRelativeRank x y r ≤ integratedRelativeRank x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have high : ∀ a, R < a → rel (x.step a) (y.step (a - r)) = 0 := fun a ha => relEqZero ((hx.high a ha).trans_le bot_le)
  have low : ∀ a, a - r ≤ -R → rel (x.step a) (y.step (a - r)) = 0 := fun a ha =>
    relEqZero (le_top.trans_eq (hy.low _ ha).symm)
  rcases le_or_gt r (2 * R) with h₂ | h₂
  · have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    have val : ∫ a, (Ioc (-R) R).indicator (fun _ : ℝ => δ) a = 2 * R * δ := by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, h₂⟩), ← val, integratedRelativeRank, integratedRelativeRank,
      ← integral_add (integrableGtRel x' y' r hr.le) int]
    refine integral_mono (integrableGtRel x y r hr.le) ((integrableGtRel x' y' r hr.le).add int) fun a => ?_
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a (a - r)
    · have zero : rel (x.step a) (y.step (a - r)) = 0 := by
        rcases not_and_or.1 ha with h' | h'
        exacts [low a (by linarith [not_lt.1 h']), high a (not_le.1 h')]
      simpa only [indicator_of_notMem ha, add_zero, zero] using relNonneg _ _
  · rw [indicator_of_notMem (fun (h' : r ∈ Ioc 0 (2 * R)) => h₂.not_ge h'.2), add_zero]
    refine integral_mono (integrableGtRel x y r hr.le) (integrableGtRel x' y' r hr.le) fun a => ?_
    have zero : rel (x.step a) (y.step (a - r)) = 0 := (lt_or_ge R a).elim (high a) fun h' => low a (by linarith)
    simpa only [zero] using relNonneg _ _

private theorem ioiBound_5 {x y : L2Filtration L} {x' y' : L2Filtration L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.LowStepFtopData R)
    (hy : y.LowStepFtopData R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, integratedRelativeRank x y r ≤ (∫ r in Ioi 0, integratedRelativeRank x' y' r) + 4 * R ^ 2 * δ := by
  have int : IntegrableOn ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) (Ioi 0) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have val : ∫ r in Ioi 0, (Ioc 0 (2 * R)).indicator (fun _ : ℝ => 2 * R * δ) r = 4 * R ^ 2 * δ := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  rw [← val, ← integral_add (integrableOnIoi x' y') int]
  exact setIntegral_mono_on (integrableOnIoi x y) ((integrableOnIoi x' y').add int) measurableSet_Ioi
    fun r hr => iocBound_5 hx hy h hr

private theorem distEqIoi_3 (x y : L2Filtration L) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, integratedRelativeRank x y r) + ∫ r in Ioi 0, integratedRelativeRank y x r) := by
  have nonneg : ∀ x y : L2Filtration L, 0 ≤ ∫ r in Ioi 0, integratedRelativeRank x y r := fun x y =>
    integral_nonneg fun r => integral_nonneg fun a => relNonneg _ _
  rw [distEqIoi, integral_add (integrableOnIoi x y) (integrableOnIoi y x),
    Real.sq_sqrt (by linarith [nonneg x y, nonneg y x])]

theorem distBound_193 {x y : L2Filtration L} {x' y' : L2Filtration L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.LowStepFtopData R)
    (hy : y.LowStepFtopData R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [distEqIoi_3, distEqIoi_3]
  linarith [ioiBound_5 hR hx hy h, ioiBound_5 hR hy hx h']

theorem relBound_69 (O S T : L) : rel S T ≤ rel (isLocalRingResidueField O ⊤ S) (isLocalRingResidueField O ⊤ T) + val O := by
  have e : rel (isLocalRingResidueField O ⊤ S) (isLocalRingResidueField O ⊤ T) = rel (S ⊔ O) (T ⊔ O) := by
    change val (S ⊓ ⊤ ⊔ O) - val O - (val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) - val O) = _
    rw [inf_top_eq, inf_top_eq, rel]
    ring
  have h₁ := relBound_2 S (T ⊔ O) T
  have h₂ := relBound_3 (le_sup_left : S ≤ S ⊔ O) (T ⊔ O)
  have h₃ := relBound_13 T O T
  have h₄ := CompleteRankLattice.padicValRatNonneg (O ⊓ T)
  rw [relEqZero le_rfl, zero_add] at h₃
  rw [e]
  linarith [show rel O T = val O - val (O ⊓ T) from rfl]

theorem distBound_110 (x y : L2Filtration L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (finrankBound O ⊤ x) (finrankBound O ⊤ y) + ε := by
  have isOpenMemTarget : ∀ z : L2Filtration L, ∀ᶠ R : ℝ≥0 in atTop, dist (truncate R z) z < ε / 5 := fun z =>
    Metric.tendsto_nhds.1 (tendstoGeAtTop z) _ (by positivity)
  obtain ⟨R, hx, hy⟩ := ((isOpenMemTarget x).and (isOpenMemTarget y)).exists
  refine ⟨(ε / 5) ^ 2 / (16 * R ^ 2 + 1), by positivity, fun O hO => ?_⟩
  have small : 16 * (R : ℝ) ^ 2 * val O ≤ (ε / 5) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hO
    nlinarith [CompleteRankLattice.padicValRatNonneg O]
  have sq := distBound_193 (x' := finrankBound O ⊤ (truncate R x)) (y' := finrankBound O ⊤ (truncate R y)) R.coe_nonneg
    (lowIteEqLeft x R) (lowIteEqLeft y R) (fun _ _ => relBound_69 O _ _) fun _ _ => relBound_69 O _ _
  have bounded : dist (truncate R x) (truncate R y) ≤ dist (finrankBound O ⊤ (truncate R x)) (finrankBound O ⊤ (truncate R y)) + ε / 5 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_nonneg (dist_nonneg (x := finrankBound O ⊤ (truncate R x)) (y := finrankBound O ⊤ (truncate R y))) hε.le
    linarith [add_sq (dist (finrankBound O ⊤ (truncate R x)) (finrankBound O ⊤ (truncate R y))) (ε / 5)]
  have evalBoundInProof : ∀ z z' : L2Filtration L, dist (finrankBound O ⊤ z) (finrankBound O ⊤ z') ≤ dist z z' := fun z z' => by
    simpa using (lipschitzWithFinrankBound O ⊤).dist_le_mul z z'
  have h₁ := dist_triangle4 x (truncate R x) (truncate R y) y
  have h₂ := dist_triangle4 (finrankBound O ⊤ (truncate R x)) (finrankBound O ⊤ x) (finrankBound O ⊤ y) (finrankBound O ⊤ (truncate R y))
  have h₃ := evalBoundInProof y (truncate R y)
  rw [dist_comm x (truncate R x)] at h₁
  rw [dist_comm y (truncate R y)] at h₃
  linarith [evalBoundInProof (truncate R x) x]

theorem distBound_111 {X Y : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [MetricSpace Y] [RadialMetricAction Y]
    [IsCompleteCAT0 Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have mulMemOfReal : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ := (hf _ _).trans_eq ((dist_comm _ _).trans (IsCompleteCAT0.distIdentity_13 x y mulMemOfReal))
  have h₂ := (hf _ _).trans_eq (IsCompleteCAT0.distIdentity_16 x y mulMemOfReal)
  have cn := IsCompleteCAT0.distBound_20 (f x) (f y) (f (IsCompleteCAT0.geodesicPoint x y (1 / 2)))
  have s₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have s₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [box, box, hs, RadialMetricAction.distIdentity, IsCompleteCAT0.mid, NNReal.coe_ofNat]
  nlinarith

end ArithmeticProofFramework.IocSubsetIoiSelfVolumeRealIocOfLeTheory

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem measureIdentity_19 (x y : L2Filtration L) (c : ℝ) :
    jointRankMeasure (x.shift c) y = (jointRankMeasure x y).map fun p => (p.1 + c, p.2) :=
  measureIdentity _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), natAbsEqStep, ← jointRankMeasure_Ici_prod_Ici]
    congr 1
    ext p
    simp [Prod.le_def]

private theorem measurableGt (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem measureIdentity_41 (x y : L2Filtration L) (a : ℝ) :
    jointRankMeasure (ofLatticeElement (x.step a)) y = (jointRankMeasure x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
  measureIdentity _ _ fun c b => by
    rw [map_measureReal_apply ((measurableGt a measurable_const measurable_const).prodMk measurable_snd)
      (measurableSet_Ici.prod measurableSet_Ici)]
    rcases le_or_gt c 0 with h₀ | h₀
    · rw [stepEqTop _ h₀, top_inf_eq, ← measureEqStep_3 x y]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
    rcases le_or_gt c 1 with h₁ | h₁
    · rw [stepEqS _ h₀ h₁, ← jointRankMeasure_Ici_prod_Ici]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
    · rw [stepEqBot_3 _ h₁, bot_inf_eq, CompleteRankLattice.val_bot, ← measureReal_empty (μ := jointRankMeasure x y)]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]

theorem measureIdentity_7 (x y : L2Filtration L) : x.firstMoment = ∫ p, p.1 ∂jointRankMeasure x y := by
  rw [firstMoment, ← map_fst_jointRankMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem measureIdentity_6 (x y : L2Filtration L) : y.firstMoment = ∫ p, p.2 ∂jointRankMeasure x y := by
  rw [firstMoment, ← map_snd_jointRankMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrableGt_2 (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1) (jointRankMeasure x y) :=
  (memLpGtMeasure x y).integrable one_le_two
theorem integrableGtMeasure_2 (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.2) (jointRankMeasure x y) :=
  (memLpGtMeasure_2 x y).integrable one_le_two
theorem integrableGtMeasure_4 (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointRankMeasure x y) :=
  (memLpGtMeasure x y).integrable_mul (memLpGtMeasure_2 x y)

theorem matrixIdentity_33 (x y : L2Filtration L) (c : ℝ) : conePairing (x.shift c) y = conePairing x y + c * y.firstMoment := by
  rw [lowIdentity, lowIdentity, measureIdentity_19, integral_map (by fun_prop) (by fun_prop), measureIdentity_6 x y, ← integral_const_mul,
    ← integral_add (integrableGtMeasure_4 x y) ((integrableGtMeasure_2 x y).const_mul c)]
  simp only [add_mul]

theorem matrixIdentity_26 (x y : L2Filtration L) (c : ℝ) : conePairing x (y.shift c) = conePairing x y + c * x.firstMoment := by
  rw [matrixIdentity, matrixIdentity_33, matrixIdentity]

theorem natAbsEqConst (c : ℝ) : (0 : L2Filtration L).shift c = const c := by
  ext a; simp [stepEqBot, constEqBot]

theorem matrixEqMul (c : ℝ) (y : L2Filtration L) : conePairing (const c) y = c * y.firstMoment := by
  rw [← natAbsEqConst, matrixIdentity_33, matrixEqZero_2, zero_add]

theorem natAbsEqAdd (x : L2Filtration L) (c : ℝ) : (x.shift c).firstMoment = x.firstMoment + c * totalRank L := by
  rw [measureIdentity_7 _ x, measureIdentity_19, integral_map (by fun_prop) (by fun_prop), measureIdentity_7 x x,
    integral_add (integrableGt_2 x x) (integrable_const c), integral_const, measureIdentity_5, smul_eq_mul, mul_comm]

theorem valueEqZero_6 : (0 : L2Filtration L).firstMoment = 0 := by
  simpa [matrixEqZero] using (matrixEqMul (L := L) 1 0).symm

theorem cardEqC (c : ℝ) : (const c : L2Filtration L).firstMoment = c * totalRank L := by
  rw [← natAbsEqConst, natAbsEqAdd, valueEqZero_6, zero_add]

theorem mulIdentity_2 (t : ℝ≥0) (x : L2Filtration L) : (t • x).firstMoment = t * x.firstMoment := by
  simpa [matrixEqMul] using matrixIdentity_2 t (const 1) x

theorem matrixEqMeasure_2 (x y : L2Filtration L) (a : ℝ) : conePairing (ofLatticeElement (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂jointRankMeasure x y := by
  rw [lowIdentity, measureIdentity_41, integral_map
    ((measurableGt a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem stepEqS_2 (S : L) : (ofLatticeElement S).step 1 = S := stepEqS S one_pos le_rfl

theorem matrixEqStep_2 (x y : L2Filtration L) (a b : ℝ) :
    conePairing (ofLatticeElement (x.step a)) (ofLatticeElement (y.step b)) = val (x.step a ⊓ y.step b) := by
  have hm : Measurable fun p : ℝ × ℝ => (p.2, if a ≤ p.1 then (1 : ℝ) else 0) :=
    measurable_snd.prodMk (measurableGt a measurable_const measurable_const)
  have law : jointRankMeasure y (ofLatticeElement (x.step a)) = (jointRankMeasure x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
    rw [measureIdentity_8, measureIdentity_41, Measure.map_map measurable_swap
      ((measurableGt a measurable_const measurable_const).prodMk measurable_snd)]
    rfl
  rw [matrixIdentity, matrixEqMeasure_2, law, integral_map hm.aemeasurable
    (measurableGt b measurable_snd measurable_const).aestronglyMeasurable, ← jointRankMeasure_Ici_prod_Ici,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext p
  by_cases h : a ≤ p.1 <;> by_cases h' : b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]

theorem matrixIdentity_29 (S T : L) : conePairing (ofLatticeElement S) (ofLatticeElement T) = val (S ⊓ T) := by
  simpa only [stepEqS_2] using matrixEqStep_2 (ofLatticeElement S) (ofLatticeElement T) 1 1

theorem topEqConst : ofLatticeElement (⊤ : L) = const 1 := by
  ext a; simp only [stepEqBot_2, constEqBot]; split_ifs with h h' <;> first | rfl | linarith

theorem botEqZero : ofLatticeElement (⊥ : L) = 0 := by
  ext a; simp only [stepEqBot_2, stepEqBot, ite_self]

theorem matrixIdentityEq (S : L) : (ofLatticeElement S).firstMoment = val S := by
  simpa [topEqConst, matrixEqMul] using matrixIdentity_29 ⊤ S

theorem powIdentity_5 (S : L) : radius (ofLatticeElement S) ^ 2 = val S := by rw [← matrixEqPow, matrixIdentity_29, inf_idem]

theorem powEqIntegral (x : L2Filtration L) : radius x ^ 2 = ∫ a, a ^ 2 ∂x.rankMeasure := by
  have diag : jointRankMeasure x x = x.rankMeasure.map fun a => (a, a) := measureIdentity _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← rankMeasure_Ici_eq_val_step]
    congr 1
    ext p
    simp
  rw [← matrixEqPow, lowIdentity, diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem stepIdentityEq {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) (x : L2Filtration L) : (mapRankPreserving f hvImpl ht x).rankMeasure = x.rankMeasure :=
  measureExtOfIciEq _ fun a => by rw [rankMeasure_Ici_eq_val_step, stepIdentity_2, hvImpl]

theorem measurableSndEq {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) (x : L2Filtration L) :
    (mapRankPreserving f hvImpl ht x).firstMoment = x.firstMoment := by rw [firstMoment, stepIdentityEq, firstMoment]

theorem distIdentity_30 {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : L2Filtration L) : dist (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = dist x y := by
  simp only [distEqIoi, integratedRelativeRank, RealValuedLattice.rel, stepIdentity_2, ← hi, hvImpl]

theorem distIdentity_17 (x y : L2Filtration L) (c : ℝ) : dist (x.shift c) (y.shift c) = dist x y := by
  have shift : ∀ (x y : L2Filtration L) r, integratedRelativeRank (x.shift c) (y.shift c) r = integratedRelativeRank x y r := fun x y r => by
    rw [integratedRelativeRank, integratedRelativeRank, ← integral_sub_right_eq_self (fun a => RealValuedLattice.rel (x.step a) (y.step (a - r))) c]
    simp only [natAbsEqStep, sub_right_comm]
  simp only [distEqIoi, shift]

theorem aMemIcc {x : L2Filtration L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.rankMeasure, a ∈ Icc (-R) R := by
  have low : ∀ᵐ a ∂x.rankMeasure, a ∉ Iio (-R) := by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [realEqStep_2, h₁, totalRank, sub_self]
  have high : ∀ᵐ a ∂x.rankMeasure, ∀ q : ℚ, R < q → a ∉ Ici (q : ℝ) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : R < q
    · have : x.rankMeasure (Ici (q : ℝ)) = 0 := (measureReal_eq_zero_iff).1 (by rw [rankMeasure_Ici_eq_val_step, h₂ _ hq, CompleteRankLattice.val_bot])
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hq
  filter_upwards [low, high] with a ha hb
  refine ⟨not_lt.1 ha, not_lt.1 fun h => ?_⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
  exact hb q h₁ h₂.le

theorem powBoundInProof_60 {x : L2Filtration L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    radius x ^ 2 ≤ R ^ 2 * totalRank L := by
  rw [powEqIntegral, ← rankMeasure_univ x, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (memLpInProof x).integrable_sq (integrable_const _) ?_
  filter_upwards [aMemIcc h₁ h₂] with a ha using sq_le_sq' ha.1 ha.2

private theorem integrableGtVolume (x y : L2Filtration L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (jointRankMeasure x y)) := by
  have bound : Integrable (fun q : ℝ × ℝ × ℝ => q.2.2) ((volume.restrict (Ioc a b)).prod (jointRankMeasure x y)) :=
    (integrableGtMeasure_2 x y).comp_snd _
  refine bound.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
  · split_ifs <;> simp

theorem intervalIntegrableGtMatrix (x y : L2Filtration L) (a b : ℝ) :
    IntervalIntegrable (fun c => conePairing (ofLatticeElement (x.step c)) y) volume a b := by
  simp only [matrixEqMeasure_2]
  exact ⟨(integrableGtVolume x y a b).integral_prod_left, (integrableGtVolume x y b a).integral_prod_left⟩

theorem matrixIdentity_60 {x : L2Filtration L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥)
    (y : L2Filtration L) : conePairing x y = -R * y.firstMoment + ∫ a in -R..R, conePairing (ofLatticeElement (x.step a)) y := by
  have range : ∀ᵐ p ∂jointRankMeasure x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [map_fst_jointRankMeasure]; exact aMemIcc h₁ h₂)
  have inner : ∀ᵐ p ∂jointRankMeasure x y, ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    filter_upwards [range] with p hp
    have : (fun a => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      ext a; simp [indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hp.2, setIntegral_const,
      Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  simp only [matrixEqMeasure_2]
  rw [intervalIntegral.integral_of_le (by linarith), integral_integral_swap (integrableGtVolume x y (-R) R),
    integral_congr_ae inner, integral_add (integrableGtMeasure_4 x y) ((integrableGtMeasure_2 x y).const_mul R),
    integral_const_mul, ← measureIdentity_6, ← lowIdentity]
  ring

end L2Filtration

end ArithmeticProofFramework

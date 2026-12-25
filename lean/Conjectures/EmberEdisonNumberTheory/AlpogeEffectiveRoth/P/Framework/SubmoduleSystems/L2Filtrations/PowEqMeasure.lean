module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.IntegrableSqMeasureTheory
open RealValuedLattice L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem measureEqENNReal (x y : L2Filtration L) (a b : ℝ) :
    jointRankMeasure x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have h := measureReal_union (μ := jointRankMeasure x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, measureEqStep_2, jointRankMeasure_Ici_prod_Ici] at h
  rw [rel, h, add_sub_cancel_right, ofReal_measureReal]

theorem measurableGtRel (x y : L2Filtration L) (r : ℝ) : Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => RealValuedLattice.strictMonotoneLe (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step (a - r)) := fun a b h =>
    RealValuedLattice.strictMonotoneLe (inf_le_inf (x.anti h) (y.anti (sub_le_sub_right h r)))
  exact m₁.measurable.sub m₂.measurable

theorem eNNRealIdentity_7 (x y : L2Filtration L) (r : ℝ) : ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointRankMeasure x y := by
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ q.2.1 ∧ q.2.2 < q.1 - r} := by measurability
  have swap := (Measure.prod_apply (μ := volume) (ν := jointRankMeasure x y) hs).symm.trans (Measure.prod_apply_symm hs)
  simp only [← measureEqENNReal]
  refine swap.trans (lintegral_congr fun p => ?_)
  rw [show p.1 - p.2 - r = p.1 - (p.2 + r) by ring, ← Real.volume_Ioc]
  congr 1
  ext a
  simp [and_comm, lt_sub_iff_add_lt]

theorem memLpGtMeasure_3 (x y : L2Filtration L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (jointRankMeasure x y) :=
  (memLpGtMeasure x y).sub (memLpGtMeasure_2 x y)

theorem integrableGtMax_2 (x y : L2Filtration L) (r : ℝ) : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (jointRankMeasure x y) :=
  (((memLpGtMeasure_3 x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem eNNRealIdentity_10 (x y : L2Filtration L) (r : ℝ) : ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂jointRankMeasure x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointRankMeasure x y := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrableGtMax_2 x y r) (.of_forall fun p => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]

theorem integrableGtRel (x y : L2Filtration L) (r : ℝ) : Integrable fun a => rel (x.step a) (y.step (a - r)) := by
  refine ⟨(measurableGtRel x y r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun a => relNonneg _ _), eNNRealIdentity_7, ← eNNRealIdentity_10]
  exact ENNReal.ofReal_lt_top

theorem valueNonneg_34 (x y : L2Filtration L) (r : ℝ) : 0 ≤ integratedRelativeRank x y r := integral_nonneg fun _ => relNonneg _ _

theorem eNNRealIdentity_3 (x y : L2Filtration L) (r : ℝ) :
    ENNReal.ofReal (integratedRelativeRank x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrableGtRel x y r) (.of_forall fun _ => relNonneg _ _)

theorem maxIdentity_2 (x y : L2Filtration L) (r : ℝ) : integratedRelativeRank x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointRankMeasure x y := by
  refine (ENNReal.ofReal_eq_ofReal_iff (valueNonneg_34 x y r) (integral_nonneg fun p => le_max_right _ _)).1 ?_
  rw [eNNRealIdentity_3, eNNRealIdentity_7]
  exact (eNNRealIdentity_10 x y r).symm

theorem antitoneInProof_3 (x y : L2Filtration L) : Antitone (integratedRelativeRank x y) := fun r r' h =>
  integral_mono (integrableGtRel x y r') (integrableGtRel x y r) fun a =>
    relBound _ (y.anti (sub_le_sub_left h a))

theorem ioiEqENNReal_4 (u : ℝ) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  have cut : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ∫⁻ r in Ioc (0:ℝ) (max u 0), ENNReal.ofReal (u - r) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right u 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    exact fun r hr => ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((le_max_left u 0).trans (le_of_lt hr)))
  rcases le_total u 0 with h | h
  · simp [cut, h]
  · rw [cut, max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
      ← intervalIntegral.integral_of_le h]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring

theorem integrableGtMax_3 (x y : L2Filtration L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (jointRankMeasure x y) :=
  (memLpGtMeasure_3 x y).pos_part.integrable_sq.div_const 2

theorem ioiEqENNReal_5 (x y : L2Filtration L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (integratedRelativeRank x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointRankMeasure x y) := by
  simp only [eNNRealIdentity_3, eNNRealIdentity_7]
  rw [lintegral_lintegral_swap (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (integrableGtMax_3 x y) (.of_forall fun p => by positivity)]
  simp only [ioiEqENNReal_4]

theorem integrableOnIoi (x y : L2Filtration L) : IntegrableOn (integratedRelativeRank x y) (Ioi 0) := by
  refine ⟨(antitoneInProof_3 x y).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (valueNonneg_34 x y)), ioiEqENNReal_5]
  exact ENNReal.ofReal_lt_top

theorem ioiEqMax_2 (x y : L2Filtration L) :
    ∫ r in Ioi (0:ℝ), integratedRelativeRank x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointRankMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (valueNonneg_34 x y)) (integral_nonneg fun p => by positivity),
    ← ioiEqENNReal_5, ofReal_integral_eq_lintegral_ofReal (integrableOnIoi x y) (.of_forall (valueNonneg_34 x y))]

theorem powEqIoi (x y : L2Filtration L) :
    l2Dist x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), integratedRelativeRank x y r) + ∫ r in Ioi (0:ℝ), integratedRelativeRank y x r) := by
  rw [l2Dist, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (valueNonneg_34 _ _ _) (valueNonneg_34 _ _ _))),
    integral_add (integrableOnIoi x y) (integrableOnIoi y x)]

theorem powEqMeasure (x y : L2Filtration L) : l2Dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointRankMeasure x y := by
  have int := integrableGtMax_3 y x
  rw [measureIdentity_8 x y] at int
  have isIntegralIff : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (jointRankMeasure x y) := int.comp_measurable measurable_swap
  rw [powEqIoi, ioiEqMax_2, ioiEqMax_2, measureIdentity_8 x y, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrableGtMax_3 x y) isIntegralIff, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rcases le_total p.1 p.2 with h | h
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

end ArithmeticProofFramework.IntegrableSqMeasureTheory

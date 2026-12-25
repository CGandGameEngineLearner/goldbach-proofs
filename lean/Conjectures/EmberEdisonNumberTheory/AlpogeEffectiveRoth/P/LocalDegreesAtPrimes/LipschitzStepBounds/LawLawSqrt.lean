import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.SqrtConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups

open scoped NNReal

noncomputable section

namespace ExplicitBounds.AtomToRealNonnegTheory
open ArithmeticProofFramework RealValuedLattice

open MeasureTheory ProbabilityTheory Set

private theorem gaussianRealLeENNReal (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]

private theorem sqrtIci {d b b' : ℝ} (hd : 0 < d) (h : b ≤ b') :
    |gaussianRealReal d b - gaussianRealReal d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have hsetImpl : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have hbdImpl : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) =
      gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Ico_union_Ici_eq_Ici hbdImpl]
    exact measure_union (disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : gaussianRealReal d b - gaussianRealReal d b' = (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [gaussianRealReal, hsetImpl, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) :=
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sub_nonneg.2 hbdImpl)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (gaussianRealLeENNReal _ _)).trans (le_of_eq ?_)
  field_simp

theorem leTotalAbsSubComm_2 : SqrtCondition_16 := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci hd h

theorem lawScale : GaussianRealStepCondition := by
  intro L _ y v _ law c
  have scale : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
    convert gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v) using 2
    · simp
    · ext
      simp
  rw [← L2Filtration.rankMeasure_Ici_eq_val_step, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
    gaussianRealReal]
  rfl

theorem lawSqrt_3 : GaussianRealDistCondition_2 := by
  intro L _ x w v e r b hvImpl hr law hd
  have hsvImpl : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hvImpl)
  have hvalImpl := lawScale L w v hvImpl law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul v.coe_nonneg]
  have completionIdentity : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    rw [rel, inf_eq_right.2 (w.anti (by linarith)), hvalImpl, hvalImpl, e1]
    have h := leTotalAbsSubComm_2 (Real.sqrt v) (a - r) a hsvImpl
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have traceBound_2 : ∀ (p q : L2Filtration L) (a : ℝ), dist p q ≤ e →
      rel (p.step a) (q.step (a - r)) ≤ (e / r) ^ 2 := by
    intro p q a h
    have c := L2Filtration.relLeDist p q a hr
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 := (relBound_2 _ (w.step (b - r)) _).trans (add_le_add (traceBound_2 x w b hd) (completionIdentity b))
  have t := relBound_2 (w.step b) (w.step (b + r)) (x.step b)
  have c2 := traceBound_2 w x (b + r) (by rwa [dist_comm])
  have g2 := completionIdentity (b + r)
  rw [add_sub_cancel_right] at c2 g2
  rw [relIdentity_2, mul_div_assoc]
  linarith

theorem lawLawSqrt : PrimesResCondition_3 :=
  fun A P y w v e r b hvImpl hr law hd =>
    lawSqrt_3 _ (A.reduceFiltration P y) w v e r b hvImpl hr law hd

end ExplicitBounds.AtomToRealNonnegTheory

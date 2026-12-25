module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.AddBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntegralLeReal

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace L2Point
open RealValuedLattice ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

structure MeasureMassUnivIntegrableData (F G : L2Point L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.integralIdentity - G.integralIdentity
  maxIdentity_2 : ∀ r, shiftedRelativeRank F G r = ∫ a, max (a - r) 0 ∂μ

theorem existsMassInt (F G : L2Point L) : ∃ μ, MeasureMassUnivIntegrableData F G μ := by
  obtain ⟨μ, mass, int, mean, eq⟩ :=
    IntegrableConstIsFiniteMeasureTheory.univEqENNReal_2 (convexOnIci F G) (tendstoAtTop_11 F G) (tendstoGtRank F G)
  exact ⟨μ, mass, int, mean, fun r => (eq r).symm⟩

namespace MeasureMassUnivIntegrableData
variable {F G : L2Point L} {μ : Measure ℝ} (h : MeasureMassUnivIntegrableData F G μ)
include h

theorem isFiniteMeasureInProof_2 : IsFiniteMeasure μ := ⟨h.mass ▸ ENNReal.ofReal_lt_top⟩

theorem realEqRank : μ.real univ = rank L := by rw [Measure.real, h.mass, ENNReal.toReal_ofReal rankNonneg]

theorem maxIdentity_15 (r : ℝ) : shiftedRelativeRank G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.isFiniteMeasureInProof_2
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := funext fun a => by
    rw [← max_sub_sub_right, max_comm]
    congr 1 <;> ring
  have lin : Integrable (fun a => a + r) μ := h.integrable.add (integrable_const r)
  rw [e, integral_sub (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume h.integrable _) lin, ← h.maxIdentity_2,
    integral_add h.integrable (integrable_const r), integral_const, h.mean, h.realEqRank, integralIdentityIdentity_17, smul_eq_mul]
  ring

theorem integrableEqIntegral_2 (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ l2Dist (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.isFiniteMeasureInProof_2
  have e₁ : ∀ r, shiftedRelativeRank (F.shift s) G r = ∫ a, max (a + s - r) 0 ∂μ := fun r => by
    have : shiftedRelativeRank (F.shift s) G r = shiftedRelativeRank F G (r - s) := by
      rw [shiftedRelativeRank, shiftedRelativeRank, ← relIdentity_14 s F.pt, ← shift_add, add_sub_cancel, shiftIdentity_2]
    simp only [this, h.maxIdentity_2, sub_sub_eq_add_sub]
  have e₂ : ∀ r, shiftedRelativeRank G (F.shift s) r = ∫ a, max (-(a + s) - r) 0 ∂μ := fun r => by
    have : shiftedRelativeRank G (F.shift s) r = shiftedRelativeRank G F (s + r) := by rw [shiftedRelativeRank, shiftedRelativeRank, shiftIdentity_2, ← shift_add, add_comm]
    simp only [this, h.maxIdentity_15, neg_add', sub_sub]
  have key := IntegrableConstIsFiniteMeasureTheory.integrableEqIoi (X := fun a => a + s) (by fun_prop) (h.integrable.add (integrable_const s))
  simp only [← e₁, ← e₂] at key
  rw [powEqIoi_2]
  exact (key ((integrableOnIoi_2 _ _).add (integrableOnIoi_2 _ _))).imp_right .symm

theorem integrableGtMeasure_5 : Integrable (fun a => a ^ 2) μ := by simpa only [add_zero] using (h.integrableEqIntegral_2 0).1

theorem powEqIoi_2 : l2Dist F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have zero : F.shift 0 = F := L2Point.ext (shiftEqA _)
  simpa only [add_zero, zero] using (h.integrableEqIntegral_2 0).2

end MeasureMassUnivIntegrableData

theorem shiftEqIntegralIdentity (s : ℝ) (F G : L2Point L) :
    l2Dist (F.shift s) G ^ 2 = l2Dist F G ^ 2 + 2 * s * (F.integralIdentity - G.integralIdentity) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := existsMassInt F G
  have := h.isFiniteMeasureInProof_2
  have e : (fun a : ℝ => (a + s) ^ 2) = fun a => a ^ 2 + 2 * s * a + s ^ 2 := funext fun a => by ring
  have lin := h.integrable.const_mul (2 * s)
  have distBound_4 : Integrable (fun a => a ^ 2 + 2 * s * a) μ := h.integrableGtMeasure_5.add lin
  rw [(h.integrableEqIntegral_2 s).2, e, integral_add distBound_4 (integrable_const _), integral_add h.integrableGtMeasure_5 lin,
    integral_const_mul, integral_const, h.mean, h.realEqRank, h.powEqIoi_2, smul_eq_mul, mul_comm (rank L)]

theorem rankBound_4 (F G : L2Point L) : rankDistance F.pt G.pt ≤ √(rank L) * l2Dist F G := by
  obtain ⟨μ, h⟩ := existsMassInt F G
  have := h.isFiniteMeasureInProof_2
  have e : rankDistance F.pt G.pt = ∫ a, |a| ∂μ := by
    have : rankDistance F.pt G.pt = shiftedRelativeRank F G 0 + shiftedRelativeRank G F 0 := by simp only [shiftedRelativeRank, shiftEqA, relIdentity_2]
    rw [this, h.maxIdentity_2, h.maxIdentity_15, ← integral_add (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume h.integrable 0)
      (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume (X := fun a => -a) h.integrable.neg 0)]
    simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  have cs := IntegrableConstIsFiniteMeasureTheory.integralLeReal h.integrable h.integrableGtMeasure_5
  rwa [← e, h.realEqRank, ← h.powEqIoi_2, Real.sqrt_sq (valueNonneg_85 F G)] at cs

theorem rankBound_6 {F G : L2Point L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : shiftedRelativeRank F G δ = 0) (h₂ : shiftedRelativeRank G F δ = 0) :
    l2Dist F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := existsMassInt F G
  have := h.isFiniteMeasureInProof_2
  replace h₁ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume h.integrable δ)).1 ((h.maxIdentity_2 δ).symm.trans h₁)
  replace h₂ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume (X := fun a => -a) h.integrable.neg δ)).1 ((h.maxIdentity_15 δ).symm.trans h₂)
  have bound : ∫ a, a ^ 2 ∂μ ≤ ∫ _, δ ^ 2 ∂μ := by
    refine integral_mono_ae h.integrableGtMeasure_5 (integrable_const _) ?_
    filter_upwards [h₁, h₂] with a up down
    have up : a - δ ≤ 0 := max_eq_right_iff.1 up
    have down : -a - δ ≤ 0 := max_eq_right_iff.1 down
    exact sq_le_sq' (by linarith) (by linarith)
  rw [integral_const, h.realEqRank, ← h.powEqIoi_2, smul_eq_mul] at bound
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt rankNonneg, mul_comm]

end L2Point
end ArithmeticProofFramework

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LogFinrankBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.PsiLeSupp

open scoped NNReal
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

section
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A}

private theorem ceilNonposCastOne (U : A.M.Sub Unit) : BinaryForms.IsIntegerStepWithin (L2Filtration.ofLatticeElement U : A.M.F) 1 := by
  refine ⟨fun a => ?_, L2Filtration.stepEqTop U (by norm_num),
    L2Filtration.stepEqBot_3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_nonpos
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2Filtration.stepEqBot_2, h₀, h₁]

private theorem mulIdentity_918 (N : ℕ) (y : A.M.F) :
    d.D ((N : ℝ≥0) • y) = N * d.D y := by
  simpa using d.natAbsEqMul_2 (N : ℝ≥0) 0 y

private theorem degBoundInProof_13 {y : A.M.F} {R : ℕ} (xEqZero : A.IsFiniteStepGenerated y) (hy : BinaryForms.IsIntegerStepWithin y R)
    (l : ℤ) : -d.deg (y.step l) ≤ d.D y := by
  have hsum := d.iocIdentity_2 (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv A) xEqZero hy
  simp only [d.trivIdentity, d.trivEqDeg] at hsum
  have nonneg : ∀ i : ℤ, 0 ≤ -d.deg (y.step i) := fun i => neg_nonneg.2 (d.nonpos _ (xEqZero.2 _))
  rw [hsum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (fun i _ => nonneg i) hl
  · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun i _ => nonneg i)
    rcases le_or_gt l (-(R : ℤ)) with hle | hgt
    · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
      rw [hy.2.1, top_le_iff] at mono
      rw [mono, d.degEqZero_2, neg_zero]
    · have hR : (R : ℤ) + 1 ≤ l := by
        by_contra hc
        exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
      have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
      rw [hy.2.2, le_bot_iff] at mono
      rw [mono, d.degEqZero, neg_zero]

private theorem logBound_705 {C : ℝ} (hC : d.LogPrimesLogCondition C) {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : BinaryForms.IsIntegerStepWithin y R) (hz : BinaryForms.IsIntegerStepWithin z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  simpa only [d.trivIdentity] using d.logBound_30 (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv A) hC one_pos
    (by exact_mod_cast hR) xEqZero subringInProof_8 (supportMonomialIff.2 hy) (supportMonomialIff.2 hz)

end

namespace LevelLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n}

namespace AddBoundPowBoundLevelLamLevelData
variable (h : K.AddBoundPowBoundLevelLamLevelData)
include h

private theorem levelBound :
    K.level.rootAck * K.level.dimCondition * Real.log (2 * K.level.dimCondition / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.level.rootAck := K.level.finrankFinrankPos_2.nonneg
  have R1Impl : (1 : ℝ) ≤ K.level.dimCondition := by exact_mod_cast K.level.hOneLeDimCondition
  have logLeNatAbs : Real.log (2 * K.level.dimCondition / 1) ≤ 2 * K.level.dimCondition := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc K.level.rootAck * K.level.dimCondition * Real.log (2 * K.level.dimCondition / 1)
      ≤ K.level.rootAck * K.level.dimCondition * (2 * K.level.dimCondition) := by gcongr
    _ = 2 * K.level.rootAck * (K.level.dimCondition : ℝ) ^ 2 := by ring
    _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.powLeAdd
    _ ≤ K.J := div_le_self h.valuePos_3.le (h.powBoundInProof_51 60)
    _ ≤ K.D₀ := h.low.2.2.1

private theorem supportMonomialLevel {y : A.M.F} {c : ℕ} (hy : BinaryForms.IsIntegerStepWithin y (c * K.ρ))
    (hc : c ≤ K.Q ^ 60) : BinaryForms.IsIntegerStepWithin y K.level.dimCondition :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

private theorem mulLePow_119 {c : ℝ} {i : ℕ} (hc : c ≤ (K.Q : ℝ) ^ i) :
    c * K.D₀ ≤ (K.Q : ℝ) ^ i * K.ρ * K.D₀ := by
  have realInProof_37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  exact mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right (h.powStrictBound_3 i).le realInProof_37))
    h.valuePos_12.le

private theorem powBoundInProof_1007 {i j : ℕ} (hij : i ≤ j) :
    (K.Q : ℝ) ^ i * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ j * K.ρ * K.D₀ := by
  have := h.valuePos_12
  gcongr
  exact h.leTransOnePosLe_2

end AddBoundPowBoundLevelLamLevelData

theorem SupportMonomialCondition_6.low (h : K.AddBoundPowBoundLevelLamLevelData) {c : ℕ} {y : A.M.F} (hy : K.SupportMonomialCondition_6 c y)
    (hc : c ≤ K.Q ^ 60) : K.level.NumberFieldLogHeightCondition_3 y :=
  ⟨hy.1, h.supportMonomialLevel hy.2.1 hc,
    hy.2.2.trans ((h.mulLePow_119 (by exact_mod_cast hc)).trans h.low.2.1)⟩

theorem SupportMonomialCondition_6.monoMulLeMulRight (h : K.AddBoundPowBoundLevelLamLevelData) {c : ℕ} {y : A.M.F} (hy : K.SupportMonomialCondition_6 c y)
    (hc : c ≤ K.Q ^ 10) : K.ArithmeticHyperbolicCondition_9 y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (h.mulLePow_119 (by exact_mod_cast hc))⟩

theorem ArithmeticHyperbolicCondition_9.low (h : K.AddBoundPowBoundLevelLamLevelData) {y : A.M.F} (hy : K.ArithmeticHyperbolicCondition_9 y) : K.level.NumberFieldLogHeightCondition_3 y :=
  ⟨hy.1, h.supportMonomialLevel hy.2.1 (Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)),
    hy.2.2.trans ((h.powBoundInProof_1007 (by norm_num : 10 ≤ 60)).trans h.low.2.1)⟩

theorem SupportMonomialCondition_6.mono (h : K.AddBoundPowBoundLevelLamLevelData) {c c' : ℕ} {y : A.M.F} (hy : K.SupportMonomialCondition_6 c y)
    (hc : c ≤ c') : K.SupportMonomialCondition_6 c' y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.valuePos_12.le)⟩

theorem levelEq_3 (g : subgroupEquiv) {y : A.M.F} (hy : A.IsFiniteStepGenerated y) : d.D (g • y) = d.D y :=
  d.actNatAbsEq g hy

theorem levelEq_2 (g : subgroupEquiv) {y : A.M.F} (hy : A.IsFiniteStepGenerated y) : radius (g • y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment :=
  CastRingHomSeparableCondition.isometryDistEqEq_3 g y

theorem SupportMonomialCondition_6.smul (h : K.AddBoundPowBoundLevelLamLevelData) (g : subgroupEquiv) {c : ℕ} {y : A.M.F} (hy : K.SupportMonomialCondition_6 c y) :
    K.SupportMonomialCondition_6 c (g • y) :=
  ⟨hy.1.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hy.2.1 g, (d.actNatAbsEq g hy.1).trans_le hy.2.2⟩

theorem SupportMonomialCondition_5.smul (h : K.AddBoundPowBoundLevelLamLevelData) (g : subgroupEquiv) {y : A.M.F} (hf : A.IsFiniteStepGenerated y) (hy : K.SupportMonomialCondition_5 y) :
    K.SupportMonomialCondition_5 (g • y) :=
  ⟨TransIsBigOCeilLtAddOneTheory.mapTopMapBot hy.1 g, (d.actNatAbsEq g hf).trans_le hy.2⟩

theorem ArithmeticHyperbolicCondition_9.smul (h : K.AddBoundPowBoundLevelLamLevelData) (g : subgroupEquiv) {y : A.M.F} (hy : K.ArithmeticHyperbolicCondition_9 y) :
    K.ArithmeticHyperbolicCondition_9 (g • y) :=
  ⟨hy.1.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hy.2.1 g, (d.actNatAbsEq g hy.1).trans_le hy.2.2⟩

theorem SupportMonomialCondition_6.succBoxMem (h : K.AddBoundPowBoundLevelLamLevelData) {c c' : ℕ} {y y' : A.M.F} (hy : K.SupportMonomialCondition_6 c y)
    (hy' : K.SupportMonomialCondition_6 c' y') (hc : c + c' ≤ K.Q ^ 60) : K.SupportMonomialCondition_6 (c + c' + 1) (y ⊞₂ y') := by
  obtain ⟨xEqZero, hI, hD⟩ := hy
  obtain ⟨closeInProof, hI', hD'⟩ := hy'
  have hB := logBound_705 K.level.finrankFinrankPos_2.box K.level.hOneLeDimCondition xEqZero closeInProof
    (h.supportMonomialLevel hI ((Nat.le_add_right _ _).trans hc))
    (h.supportMonomialLevel hI' ((Nat.le_add_left _ _).trans hc))
  have lamBinEntropy := h.levelBound
  have hR : c * K.ρ + c' * K.ρ ≤ (c + c' + 1) * K.ρ := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨xEqZero.box closeInProof, (hI.box hI').mono hR, ?_⟩
  push_cast
  linarith

theorem SupportMonomialCondition_6.valuationLeSize (h : K.AddBoundPowBoundLevelLamLevelData) (N : ℕ) {c : ℕ} {y : A.M.F} (hy : K.SupportMonomialCondition_6 c y) :
    K.SupportMonomialCondition_6 (N * c) ((N : ℝ≥0) • y) := by
  refine ⟨hy.1.smul _, by rw [mul_assoc]; exact hy.2.1.smul N, ?_⟩
  rw [mulIdentity_918, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hy.2.2 (Nat.cast_nonneg N)

theorem SupportMonomialCondition_5.smulMonoGe (h : K.AddBoundPowBoundLevelLamLevelData) {y : A.M.F} (hf : A.IsFiniteStepGenerated y)
    (hy : K.SupportMonomialCondition_5 y) : K.SupportMonomialCondition_6 1 ((K.k : ℝ≥0) • y) := by
  refine ⟨hf.smul _, (hy.1.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
  rw [Nat.cast_one, one_mul, mulIdentity_918]
  exact (mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)).trans h.nodes.2.2

theorem SupportMonomialCondition_6.polynomialIdentity_2 (h : K.AddBoundPowBoundLevelLamLevelData) {c : ℕ} {y : A.M.F} (hy : K.SupportMonomialCondition_6 c y) (l : ℤ) :
    A.IsStepGenerated (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀ :=
  ⟨hy.1.2 l, (degBoundInProof_13 hy.1 hy.2.1 l).trans hy.2.2⟩

theorem valuePosPrimeGe (h : K.AddBoundPowBoundLevelLamLevelData) (N : ℕ) {T : A.M.Sub Unit} {x : A.M.F}
    (hT : A.IsStepGenerated T) (hdegImpl : -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀) (hN : N ≤ K.ρ) (hx : K.SupportMonomialCondition_6 1 x) :
    K.ArithmeticHyperbolicCondition_9 ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) ∧ K.ArithmeticHyperbolicCondition_9 (x ⊞₂ (N : ℝ≥0) • L2Filtration.ofLatticeElement T) := by
  obtain ⟨fx, hIdealDistinct, hDx⟩ := hx
  have D0Impl := h.valuePos_12
  have realInProof_37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  have primeInProof : A.IsFiniteStepGenerated ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) := (ArithmeticGaussianGeometry.IsFiniteStepGenerated.adjoinEqTop hT).smul _
  have hSupportMonomialIdentity : BinaryForms.IsIntegerStepWithin ((N : ℝ≥0) • L2Filtration.ofLatticeElement T : A.M.F) (N * 1) := (ceilNonposCastOne T).smul N
  have hValuationEqOne : d.D ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have := h.powStrictBound_3 9
    have := neg_nonneg.2 (d.nonpos _ hT)
    rw [mulIdentity_918, d.degIdentity]
    calc (N : ℝ) * -d.deg T ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
  have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (h.powBoundInProof_56 (i := 0) (j := 10) (by norm_num))
  have hPowEqLeMulOfPosLeft_2 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨⟨primeInProof, hSupportMonomialIdentity.mono (by rw [mul_one]; exact hN.trans hPowEqLeMulOfPosLeft_2),
    hValuationEqOne.trans (h.powBoundInProof_1007 (by norm_num))⟩, ?_⟩
  have hLeTransIdentity_117 : K.ρ ≤ K.level.dimCondition :=
    (Nat.le_mul_of_pos_left _ (h.oneLePow_3 60)).trans h.low.1
  have hB := logBound_705 K.level.finrankFinrankPos_2.box K.level.hOneLeDimCondition fx primeInProof
    (hIdealDistinct.mono (by rw [one_mul]; exact hLeTransIdentity_117)) (hSupportMonomialIdentity.mono (by rw [mul_one]; exact hN.trans hLeTransIdentity_117))
  have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hAevalNeZero_4
  refine ⟨fx.box primeInProof, (hIdealDistinct.box hSupportMonomialIdentity).mono (by omega), ?_⟩
  have lamBinEntropy := h.levelBound
  have colIdentityMemValuationSubring : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left D0Impl.le (one_le_mul_of_one_le_of_one_le (h.powBoundInProof_51 9) realInProof_37)
  have hPowEqBy_90 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
    have e := h.powBoundInProof_37 (i := 9) (j := 10) (by norm_num)
    calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by gcongr
  rw [Nat.cast_one, one_mul] at hDx
  linarith

theorem aevalIffZeroMul (h : K.AddBoundPowBoundLevelLamLevelData) : K.SupportMonomialCondition_6 0 0 :=
  ⟨ArithmeticGaussianGeometry.IsFiniteStepGenerated.aevalIff, by rw [zero_mul]; exact BinaryForms.IsIntegerStepWithin.aevalIff,
    by rw [d.depEqOne, Nat.cast_zero, zero_mul]⟩

end LevelLevelData

end ExplicitBounds.PrimeLevels

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.DepLeLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelHZ
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.SumCongrMatrixBound

open scoped NNReal BigOperators
noncomputable section

set_option maxRecDepth 100000
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace DepPrimesMatrixDepData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ)

theorem infinitePlaceBound_7 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (N : ℕ)
    (s t : FamElimInrDepNilData dep → ℝ≥0) (y : A.M.F) (hN : 0 < N) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hy : K.LevelCondition a.frame ((N : ℝ≥0) • G.wt dep s t) y (N * K.logFinrank_3 50) 10 (K.Q ^ 10)) :
    N * (K.logHeightFinrank_2 a.infinitePlaceInProof_3 (G.wt dep s t) - 3 * K.logFinrank_3 9 * K.levelLam * K.J) ≤
      d.D y := by
  have hSphereMembership := a.mvPolynomialInProof_4 N s t y hN hst hy
  have hLevelFrame : DependsOnRenamingTheory.NatDegreeBoundedDegreeCondition_2 K.level a.frame y (N * K.logFinrank_3 50) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    simpa using hy.levelInProof h
  have htop := a.top y _ (hy.1.monoMulLeMulRight h le_rfl)
    (mul_nonneg N.cast_nonneg (h.logFinrankPos 50).le) hLevelFrame
  unfold PrimesStepTheory.logInProof_34 at htop
  have hfam := (LevelLevelData.levelInProof_3 (Z' := a.frame) h 1 a.hElimGt (fun α => (a.size α).2)
    (cardBound_13 h hs).2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.powBoundInProof_56 (show 10 < 59 by norm_num)
    omega
  have sqrtLog_7 := (abs_le.1 (hy.distLevel h hfam hy le_rfl le_rfl hc).2.2.1).2
  have hgd := (depLeLam h hs N s t hst).1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hJImpl := h.valuePos_3
  have hlam := h.oneLeLevelLam
  have hP : 0 ≤ (N : ℝ) * K.J * K.levelLam := by positivity
  have intermediateFieldIndepConditionMap : K.Q * K.logFinrank_3 10 = K.logFinrank_3 9 := h.logFinrankIdentity_4 9
  have hFrame_63 := h.logFinrankIdentity (a := 11) (i := 39) (j := 50) rfl
  have hZeroLeIdentity_3 : K.logFinrank_3 50 ≤ K.levelLam := h.logFinrankBound_2 (Nat.zero_le 50) |>.trans_eq
    K.logFinrankEqLevelLam_2
  have valuePosOneNeZero := h.logFinrankBound (show 9 < 10 by norm_num)
  have hMulBoundIdentity_4 := h.logFinrankBound (show 9 < 39 by norm_num)
  have hMulBoundIdentity_3 := h.logFinrankBound (show 9 < 40 by norm_num)
  have hLowerIdentity := h.logFinrankPos 10
  have hValuePosIdentity_3 := h.logFinrankPos 40
  have a1 : K.logFinrank_3 10 * K.J * radius y.shiftByNegFirstMoment ≤
      9 / 10 * K.logFinrank_3 9 * (N * K.J * K.levelLam) +
        K.logFinrank_3 10 * (N * K.J * K.levelLam) :=
    calc K.logFinrank_3 10 * K.J * radius y.shiftByNegFirstMoment
        ≤ K.logFinrank_3 10 * K.J * (N * (9 / 10 * K.Q * K.levelLam) + N * K.levelLam) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_left hZeroLeIdentity_3 (N.cast_nonneg (α := ℝ))]
      _ = 9 / 10 * (K.Q * K.logFinrank_3 10) * (N * K.J * K.levelLam) +
          K.logFinrank_3 10 * (N * K.J * K.levelLam) := by ring
      _ = _ := by rw [intermediateFieldIndepConditionMap]
  have a2 : (K.Q : ℝ) ^ 11 * K.levelLam * K.J * (N * K.logFinrank_3 50) =
      K.logFinrank_3 39 * (N * K.J * K.levelLam) := by
    rw [← hFrame_63]; ring
  have a3 : K.logFinrank_3 40 * K.J ≤ K.logFinrank_3 40 * (N * K.J * K.levelLam) :=
    mul_le_mul_of_nonneg_left (by nlinarith [one_le_mul_of_one_le_of_one_le hN1 hlam]) hValuePosIdentity_3.le
  nlinarith [mul_le_mul_of_nonneg_right valuePosOneNeZero hP, mul_le_mul_of_nonneg_right hMulBoundIdentity_4 hP,
    mul_le_mul_of_nonneg_right hMulBoundIdentity_3 hP, mul_nonneg (h.logFinrankPos 9).le hP]

theorem bLeLogFinrank (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (w : matrixInProof_2 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ)
    (hx : K.LevelCondition a.frame w x (K.logFinrank_3 60) 100 1) (hn : radius x.shiftByNegFirstMoment ≤ K.Q * K.levelLam)
    (hD : PrimesStepTheory.logInProof_34 d a.q a.Λ x ≤ 2 * K.logFinrank_3 9 * K.levelLam * K.J) :
    ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.logFinrank_3 4 ∧
      -(K.logFinrank_3 4 * K.J) ≤ PrimesStepTheory.degLog d a.q a.Λ (x.step l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, primesCondition_5, hComp⟩ :=
    DependsOnRenamingTheory.lawLocSubMass submoduleConditionLocMeasure maxConditionCardCondition SubalgebraDifferentiableOnCondition.leRflHyPrimes
  obtain ⟨hLe, hL2, hAbsPosIdentity, hLinearCombinationIdentity_3⟩ := h.logFinrankBound_3
  set L : ℕ := ⌈K.logFinrank_3 4⌉₊
  obtain ⟨hfin, hlab, hDx⟩ := hx.1
  obtain ⟨hrf, hrlImpl, hRangeIdentity_4, hrn, -, c, hc1, hc2Impl, hCutEqMin⟩ :=
    PrimesStepTheory.sumCongrMatrixBound.stepIdentityDeg A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.integralIdentity hfin hlab hAbsPosIdentity
  set r := AddMonoidAlgebraCondition.sumMemSubmodule_2 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr : K.SupportMonomialCondition_6 2 r :=
    ⟨hrf, hrlImpl.mono (by omega), by push_cast at hDx ⊢; linarith [h.valuePos_12]⟩
  have hLevelFrame : DependsOnRenamingTheory.NatDegreeBoundedDegreeCondition_2 K.level a.frame r (K.logFinrank_3 60) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine primesCondition_5 K.level a.frame r _ _ _ _ _ _ (hComp K.level a.frame x _ _ _ _
      (AddMonoidAlgebraCondition.maxMin_8 _ _) (AddMonoidAlgebraCondition.lipschitzWithMaxMin _ _) (hx.levelInProof h)) le_rfl ?_ ?_
    · push_cast; linarith [h.arithmeticOrder.1]
    · push_cast; nlinarith [h.valueNonneg_10, h.powBoundInProof_51 10]
  have htop := a.top r _ (hr.monoMulLeMulRight h
    (le_trans (by norm_num) (h.hLe_4.trans (Nat.le_self_pow (by norm_num) _))))
    (h.logFinrankPos 60).le hLevelFrame
  have hJImpl := h.valuePos_3
  have hlam := h.oneLeLevelLam
  have hP : 0 ≤ K.levelLam * K.J := by positivity
  have intermediateFieldIndepConditionMap : K.Q * K.logFinrank_3 10 = K.logFinrank_3 9 := h.logFinrankIdentity_4 9
  have hPowEqPowIdentity_3 := h.logFinrankIdentity (a := 11) (i := 49) (j := 60) rfl
  have e8 : K.logFinrank_3 4 * K.logFinrank_3 4 = K.logFinrank_3 8 * K.levelLam :=
    K.logFinrankIdentity_3 4 4
  have t1 : K.logFinrank_3 10 * K.J * radius r.shiftByNegFirstMoment ≤ K.logFinrank_3 9 * (K.levelLam * K.J) :=
    calc K.logFinrank_3 10 * K.J * radius r.shiftByNegFirstMoment ≤ K.logFinrank_3 10 * K.J * (K.Q * K.levelLam) := by
          gcongr
          · exact mul_nonneg (h.logFinrankPos 10).le hJImpl.le
          · exact hrn.trans hn
      _ = K.logFinrank_3 9 * (K.levelLam * K.J) := by rw [← intermediateFieldIndepConditionMap]; ring
  have t2 : (K.Q : ℝ) ^ 11 * K.levelLam * K.J * K.logFinrank_3 60 =
      K.logFinrank_3 49 * (K.levelLam * K.J) := by
    rw [← hPowEqPowIdentity_3]; ring
  have t3Impl : K.logFinrank_3 40 * K.J ≤ K.logFinrank_3 40 * (K.levelLam * K.J) := by
    nlinarith [mul_le_mul_of_nonneg_left hlam (mul_nonneg (h.logFinrankPos 40).le hJImpl.le)]
  have univPiFinset := mul_le_mul_of_nonneg_right (h.logFinrankBound (show 9 < 49 by norm_num)) hP
  have ltOfLeOfNeSubAddCancel := mul_le_mul_of_nonneg_right (h.logFinrankBound (show 9 < 40 by norm_num)) hP
  have powBoundInProof_10 := mul_le_mul_of_nonneg_right (h.logFinrankBound (show 8 < 9 by norm_num)) hP
  refine ⟨c, ?_, ?_, ?_⟩
  · have : (⌊b⌋ : ℝ) + 1 ≤ c := by exact_mod_cast hc1
    linarith [Int.lt_floor_add_one b]
  · have : (c : ℝ) ≤ ⌊b⌋ + L := by exact_mod_cast hc2Impl
    linarith [Int.floor_le b]
  · by_contra hlt
    push Not at hlt
    have hL0Impl : (0 : ℝ) < L := by exact_mod_cast hAbsPosIdentity
    have h1 : (L : ℝ) * PrimesStepTheory.degLog d a.q a.Λ (x.step c) ≤ -(K.logFinrank_3 8 * (K.levelLam
        * K.J)) :=
      calc (L : ℝ) * PrimesStepTheory.degLog d a.q a.Λ (x.step c) ≤ L * -(K.logFinrank_3 4 * K.J) :=
          by gcongr
        _ ≤ K.logFinrank_3 4 * -(K.logFinrank_3 4 * K.J) :=
          mul_le_mul_of_nonpos_right hLe (by nlinarith [h.logFinrankPos 4])
        _ = -(K.logFinrank_3 4 * K.logFinrank_3 4 * K.J) := by ring
        _ = _ := by rw [e8]; ring
    unfold PrimesStepTheory.logInProof_34 at htop hD hCutEqMin
    linarith [mul_pos (h.logFinrankPos 9) (mul_pos h.levelLamPos hJImpl)]

private theorem idealBound_2 (h : K.BaseAlgebraMapCondition) (hs : DepCardDepData K dep τ) (s t : FamElimInrDepNilData dep → ℝ≥0) :
    ∃ y : A.M.F, A.IsFiniteStepGenerated y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SupportMonomialCondition_5 y ∧
      K.LevelCondition a.frame (G.wt dep s t) y (K.logFinrank_3 60) 100 1 ∧
      d.D y ≤ K.logHeightFinrank_2 a.infinitePlaceInProof_3 (G.wt dep s t) + K.logFinrank_3 60 * K.levelLam * K.J ∧
      radius y.shiftByNegFirstMoment ≤ K.Q * K.levelLam ∧
      PrimesStepTheory.logInProof_34 d a.q a.Λ y ≤ 2 * K.logFinrank_3 9 * K.levelLam * K.J) := by
  have hK := h.levelInProof_4
  by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
  swap
  · exact ⟨0, (LevelLevelData.aevalIffZeroMul hK).1, fun h' => absurd h' hst⟩
  have hw := depLeLam hK hs 1 s t hst
  have hENNRealGt : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have := hK.powBoundInProof_37 (show 1 < 28 by norm_num)
    rw [pow_one] at this
    linarith [hw.2, hK.starPos]
  have hcard := (cardBound_13 hK hs).2.2
  obtain ⟨y, hFilterGt, hy, hD⟩ := h.levelInProof_7 a.frame a.infinitePlaceInProof_3 (G.wt dep s t)
    (fun α => ⟨(a.size α).1, submoduleConditionLocMeasure.2.1 a.frame a.infinitePlaceInProof_3 0 a.hElimGt α⟩) hcard hENNRealGt
  have hfam := (LevelLevelData.levelInProof_3 (Z' := a.frame) hK 1 a.hElimGt (fun α => (a.size α).2)
    hcard).2.1
  have hc : 1 + 1 ≤ K.Q ^ 59 := by
    have := hK.powBoundInProof_56 (show 0 < 59 by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have sqrtLog_7 := (abs_le.1 (hy.distLevel hK hfam hy (by norm_num) (by norm_num) hc).2.2.1).2
  have hgd : SubalgebraDifferentiableOnCondition.extIffInProof K.level (G.wt dep s t) 0 ≤ 9 / 10 * K.Q * K.levelLam :=
      by simpa using hw.1
  have hy' : K.LevelCondition a.frame (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.logFinrank_3 50) 10
      (K.Q ^ 10) := by
    simpa using hy.mono hK (hK.logFinrankBound_2 (show 50 ≤ 60 by norm_num)) (by norm_num)
      (hK.oneLePow_3 10)
  have hSphereMembership := a.mvPolynomialInProof_4 1 s t y one_pos hst hy'
  simp only [Nat.cast_one, one_mul] at hSphereMembership
  have hZeroLeIdentity : K.logFinrank_3 60 ≤ K.levelLam :=
    (hK.logFinrankBound_2 (Nat.zero_le 60)).trans_eq K.logFinrankEqLevelLam_2
  have hLogFinrankEqBy_5 : K.logFinrank_3 60 * K.levelLam * K.J ≤ K.logFinrank_3 9 * K.levelLam * K.J := by
    gcongr
    · exact hK.valuePos_3.le
    · exact hK.levelLamPos.le
    · exact hK.logFinrankBound_2 (by norm_num)
  refine ⟨y, hy.1.1, fun _ => ⟨hFilterGt, hy, hD, ?_, ?_⟩⟩
  · nlinarith [hK.starPosAddBoundLe, hK.levelLamPos]
  · unfold PrimesStepTheory.logInProof_34
    linarith

theorem idealBoundLevel (h : K.BaseAlgebraMapCondition) (hs : DepCardDepData K dep τ) : Nonempty a.IterateClass := by
  choose x hxf hxr using a.idealBound_2 h hs
  have hl : ∀ s t (b : ℝ), ∃ l : ℤ, b * K.levelInProof_5 ≤ l ∧
      l ≤ b * K.levelInProof_5 + 2 * K.logFinrank_3 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.logFinrank_3 4 * K.J) ≤ PrimesStepTheory.degLog d a.q a.Λ ((x s
          t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hy, -, hn, hD⟩ := hxr s t hst
      obtain ⟨l, hl⟩ := a.bLeLogFinrank h.levelInProof_4 hs _ _ (b * K.levelInProof_5) hy hn hD
      exact ⟨l, hl.1, hl.2.1, fun _ => hl.2.2⟩
    · refine ⟨⌈b * K.levelInProof_5⌉, Int.le_ceil _, ?_, fun h' => absurd h' hst⟩
      linarith [Int.ceil_lt_add_one (b * K.levelInProof_5),
        h.levelInProof_4.oneLeLogFinrank (show 4 ≤ 60 by norm_num)]
  choose level levelInProof_21 levelInProof_22 depCondition_7 using hl
  exact ⟨⟨x, level, hxf, hxr, fun s t b => ⟨levelInProof_21 s t b, levelInProof_22 s t b⟩, depCondition_7⟩⟩

end DepPrimesMatrixDepData

end ExplicitBounds.PrimeLevels

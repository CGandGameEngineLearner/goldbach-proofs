import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.DepLeLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelHZ
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.SumCongrMatrixBound

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem mulLePow_29 {a b m c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hc : 2 * c ≤ 2 * m * a ^ 2 + m ^ 2 * b ^ 2) : √(2 * c) ≤ m * (2 * a + b) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg m),
    mul_nonneg (sq_nonneg a) (sub_nonneg.2 hm)]

namespace ValuationCondition_4
variable {R : DepSubmoduleDisjointSpanDepData K dep τ} {q : Nat.Primes} {m : ℕ}

theorem fieldIdentity_15 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m)
    (ω : ι → ℝ≥0) (hω : ∀ l, ω l = τ l ∨ ω l = 0) (hc : R.ScalarColumnImageLevelCondition q ω) :
    LevelConditionDepCondition K q (R.iffLinearIndependentSubmodule q m) R.fieldIdentity ω (R.depInProof_68 q m ω) := by
  intro x hx
  have evalEqZero_3 := (LevelLevelData.levelInProof_3 h (Z' := R.fieldIdentity) 1 R.depFilter (fun α => (depBound_10 h _).2)
    (cardBound_13 h hs).2.2).2.1
  have hOneDistinct_2 : ∀ β : FamElimInrDepNilData dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.FamElimInrDepNilData.submatrixIdentity β) ≤ 1 := fun β =>
    ⟨zero_le_one, by rcases hω (G.FamElimInrDepNilData.submatrixIdentity β) with e | e <;> simp [e, hs.hOneBound_13]⟩
  have hPowEqBy_395 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.powBoundInProof_56 (show 23 < 59 by norm_num)
    have := h.oneLePow_3 10
    have : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [h.hLe_4]) (by norm_num)
    have : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    linarith
  have valuePosOneNeZero : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.powBoundInProof_56 (show 10 < 59 by norm_num)
    omega
  have hSingleIdentity_5 := ((R.depMatrix ω).distLevel h evalEqZero_3 (hx.valuationLeSize h (K.Q ^ 13)) (by norm_num) le_rfl hPowEqBy_395).1
  have hxx := (hx.distLevel h evalEqZero_3 hx le_rfl le_rfl valuePosOneNeZero).2.2.1
  have hCutEqMin := levelLeLevelLam_3 h hs ω hω
  have hwt := (depLeLam h hs 1 0 _ hOneDistinct_2).1
  simp only [Nat.cast_one, one_smul, one_mul] at hwt
  have hJImpl := h.valuePos_3
  have hlam := h.oneLeLevelLam
  have hL := h.valuePos_36
  have hQl {i : ℕ} (hi : 0 < i) : 100 * K.levelLam ≤ (K.Q : ℝ) ^ i * K.levelLam := by
    have := h.powBoundInProof_37 hi
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have erImpl (i : ℕ) : K.logFinrank_3 i ≤ K.levelLam :=
    (h.logFinrankBound_2 (Nat.zero_le i)).trans_eq K.logFinrankEqLevelLam_2
  have hZeroLeIdentity_4 : ((K.Q ^ 13 : ℕ) : ℝ) * K.logFinrank_3 50 = K.logFinrank_3 37 := by
    rw [Nat.cast_pow]; exact h.logFinrankIdentity rfl
  have e11 : K.levelInProof_2 * ((K.Q : ℝ) ^ 2 * K.levelLam) = K.logFinrank_3 11 * K.J := by
    simp only [LevelLevelData.levelInProof_2, LevelLevelData.logFinrankEqLevelLam]; field_simp
  have subNeZero : 100 * K.logFinrank_3 11 ≤ K.logFinrank_3 10 := h.logFinrankBound (by norm_num)
  have hValuePosIdentity := h.logFinrankPos 11
  have ha : radius x.shiftByNegFirstMoment ≤ K.Q * K.levelLam := by
    linarith [(abs_le.1 hxx).2, erImpl 50, pow_one (K.Q : ℝ) ▸ hQl one_pos]
  have hδ : dist (R.Θ ω).shiftByNegFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment) ≤ (K.Q : ℝ) ^ 2 * K.levelLam := by
    rw [← L2Filtration.eqOrNeFieldSimpEq]
    refine (L2Filtration.distBound_2 (show ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 from A.mass) _ _).trans ?_
    linarith [(abs_le.1 hSingleIdentity_5).2, erImpl 60, erImpl 37, hQl two_pos]
  have ht : radius (R.Θ ω).shiftByNegFirstMoment ≤ (K.Q : ℝ) ^ 13 * radius x.shiftByNegFirstMoment + (K.Q : ℝ) ^ 2 * K.levelLam := by
    have h₁ : radius (R.Θ ω).shiftByNegFirstMoment ≤ dist (R.Θ ω).shiftByNegFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment) +
        radius (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment) := dist_triangle _ _ _
    rw [RadialMetricAction.valuationIdentity_3, NNReal.coe_natCast] at h₁
    push_cast at h₁ hδ
    linarith
  have differentiableOnEqExp : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have hIntegrableIdentity : (m : ℝ) * Real.log (q : ℕ) ≤ K.levelInProof_2 :=
    hg.hi.trans (sub_le_self _ h.powLeLog.1)
  have fieldRangeInProof_3 : (K.Q : ℝ) ^ 13 * K.levelInProof_2 = K.J := h.powIdentity_81
  have hLam_3 : K.logFinrank_3 11 * K.J ≤ K.logFinrank_3 10 * K.J :=
    mul_le_mul_of_nonneg_right (by linarith) hJImpl.le
  constructor
  ·
    have hd : dist (R.depInProof_68 q m ω) (R.iffLinearIndependentSubmodule q m) ≤ m * radius (R.Θ ω).shiftByNegFirstMoment := by
      unfold DepSubmoduleDisjointSpanDepData.depInProof_68 DepSubmoduleDisjointSpanDepData.iffLinearIndependentSubmodule
      rw [RadialMetricAction.boxIdentity]
      refine ((A.pl q).integralIdentityIdentity _ _).1.trans_eq ?_
      rw [← NegAddRevTheory.addIdentityNegAddRevEq_2, dist_comm, RadialMetricAction.distIdentity_4, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3,
        NNReal.coe_natCast]
    calc Real.log (q : ℕ) * dist (R.depInProof_68 q m ω) (R.iffLinearIndependentSubmodule q m)
        ≤ m * Real.log (q : ℕ) * radius (R.Θ ω).shiftByNegFirstMoment := by
          rw [mul_comm (m : ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hd differentiableOnEqExp.le
      _ ≤ K.levelInProof_2 * ((K.Q : ℝ) ^ 13 * radius x.shiftByNegFirstMoment + (K.Q : ℝ) ^ 2 * K.levelLam) :=
          mul_le_mul hIntegrableIdentity ht (valueNonneg _) hL.le
      _ = K.J * radius x.shiftByNegFirstMoment + K.logFinrank_3 11 * K.J := by rw [mul_add, e11, ← fieldRangeInProof_3]; ring
      _ ≤ K.J * (radius x.shiftByNegFirstMoment + K.logFinrank_3 10) := by linarith
  ·
    intro v
    have hvImpl := valueNonneg v.shiftByNegFirstMoment
    unfold DepSubmoduleDisjointSpanDepData.depInProof_68 DepSubmoduleDisjointSpanDepData.iffLinearIndependentSubmodule
    rw [RadialMetricAction.boxIdentity]
    have g1 := PrimesStepTheory.sumCongrMatrixBound.mvPolynomialEqLam A q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.matrixIdentity_2, NNReal.coe_natCast] at g1
    have g2 := PrimesStepTheory.sumCongrMatrixBound.matrixSupportMonomial A d q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0)
        R.inlDep.1.1
      (R.depMatrix ω).1.1 R.inlDep.1.2.1 (R.depMatrix ω).1.2.1 (h.oneLePow_3 24)
    push_cast at g2
    have hcol : A.scalarColumnImage q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ (1 / (K.Q : ℝ) ^ 30) ^ 2 := by
      refine hc.trans (h.trace.2.trans_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    push_cast at hcol
    have hcd : 2 * PrimesStepTheory.matrixSupportMonomial q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hcol
        ((m : ℝ) * radius (R.Θ ω).shiftByNegFirstMoment ^ 2 / (2 * (K.Q : ℝ) ^ 24))) (Nat.cast_nonneg (α := ℝ) m)
      have e : 2 * ((m : ℝ) * ((1 / (K.Q : ℝ) ^ 30) ^ 2 +
          m * radius (R.Θ ω).shiftByNegFirstMoment ^ 2 / (2 * (K.Q : ℝ) ^ 24))) =
          2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12) ^ 2 := by
        field_simp
      linarith
    have hFrameIdentity_4 := valueNonneg (R.Θ ω).shiftByNegFirstMoment
    have hsq := mulLePow_29 (by positivity) (by positivity) hm1 hcd
    have hb : 2 * (1 / (K.Q : ℝ) ^ 30) + radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12 ≤
        3 * ((K.Q : ℝ) ^ 2 * K.levelLam) := by
      have hPowBound_74 : 1 / (K.Q : ℝ) ^ 30 ≤ 1 := (div_le_one (h.powStrictBound_3 30)).2 (h.powBoundInProof_51 30)
      have h12 : radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12 ≤ 2 * ((K.Q : ℝ) ^ 2 * K.levelLam) := by
        rw [div_le_iff₀ (h.powStrictBound_3 12)]
        have := mul_le_mul_of_nonneg_left ha (h.powStrictBound_3 13).le
        have := mul_le_mul_of_nonneg_right (h.powBoundInProof_81 (show 2 ≤ 14 by norm_num))
          (show 0 ≤ K.levelLam by linarith)
        linarith
      linarith [hQl two_pos]
    have hPowIdentity_9 :
        Real.log (q : ℕ) * (radius v.shiftByNegFirstMoment * √(2 * PrimesStepTheory.matrixSupportMonomial q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0)
            • R.y₀))) ≤
          3 * (radius v.shiftByNegFirstMoment * (K.logFinrank_3 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg differentiableOnEqExp.le hvImpl)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hIntegrableIdentity hb (by positivity) hL.le) hvImpl
      rw [← e11]
      linarith
    have hip := RadialMetricAction.matrixLeDist v.shiftByNegFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment) (R.Θ ω).shiftByNegFirstMoment
    rw [RadialMetricAction.matrixIdentity_2, NNReal.coe_natCast, dist_comm] at hip
    have hMulLeMulOfNonnegLeftIdentity_49 := mul_le_mul_of_nonneg_left hip hu0
    have hdist := (mul_le_mul hIntegrableIdentity (mul_le_mul_of_nonneg_left hδ hvImpl) (mul_nonneg hvImpl dist_nonneg)
      hL.le).trans_eq (show _ = radius v.shiftByNegFirstMoment * (K.logFinrank_3 11 * K.J) by rw [← e11]; ring)
    have hN : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 := by
      have e : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
        h.powIdentity_64 _ rfl
      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.powStrictBound_3 13).le
      have h₂ := mul_le_mul_of_nonneg_left hIntegrableIdentity (h.powStrictBound_3 13).le
      rw [mul_sub] at h₁
      rw [abs_le]; constructor <;> linarith
    have hε : K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.levelLam) ≤ K.logFinrank_3 11 * K.J := by
      calc _ = K.logFinrank_3 46 * K.J := by rw [LevelLevelData.logFinrankEqLevelLam]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.logFinrankBound_2 (by norm_num)) hJImpl.le
    have hMatrixIdentity_19 : -(radius v.shiftByNegFirstMoment * (K.logFinrank_3 11 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * conePairing v.shiftByNegFirstMoment x.shiftByNegFirstMoment := by
      refine neg_le_of_abs_le ((abs_mul _ _).trans_le ?_)
      calc _ ≤ K.J / (K.Q : ℝ) ^ 47 * (radius v.shiftByNegFirstMoment * (K.Q * K.levelLam)) :=
            mul_le_mul hN ((RadialMetricAction.matrixLeMul _ _).trans (mul_le_mul_of_nonneg_left ha hvImpl))
              (abs_nonneg _) (by positivity)
        _ = radius v.shiftByNegFirstMoment * (K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.levelLam)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε hvImpl
    have hMulLeMulOfNonnegLeftIdentity_6 := mul_le_mul_of_nonneg_left subNeZero (mul_nonneg hvImpl hJImpl.le)
    have subalgebraCoreCondition := mul_le_mul_of_nonneg_left g1 differentiableOnEqExp.le
    have hMulNonnegIdentity_12 := mul_nonneg hvImpl (mul_pos hValuePosIdentity hJImpl).le
    push_cast at hMulLeMulOfNonnegLeftIdentity_49 hdist
    linarith

end ValuationCondition_4

end ExplicitBounds.PrimeLevels

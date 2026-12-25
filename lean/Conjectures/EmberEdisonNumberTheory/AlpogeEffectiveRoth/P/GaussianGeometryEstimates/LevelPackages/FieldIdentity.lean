import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ValuationIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.RelativeInequalityAtGtInl

open scoped NNReal BigOperators
noncomputable section

set_option maxRecDepth 100000
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

namespace ValuationCondition_4
variable {R : DepSubmoduleDisjointSpanDepData K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem powLeLog_30 (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two Q).le 19

private theorem logLePow_69 {Q : ℕ} (hQ : 16 ≤ Q) :
    2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h₁ : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h₂ : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [← pow_mul]; ring_nf
    _ ≤ (2 * Q) ^ 38 * 2 := by gcongr
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := by gcongr
    _ = Q ^ 50 := by ring

theorem fieldIdentity_11 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (hg : ValuationCondition_4 R q m) :
    LevelLogCondition K q (R.iffLinearIndependentSubmodule q m) R.fieldIdentity := by
  intro y e hy he hLevelFrame
  set Λ := R.iffLinearIndependentSubmodule q m
  obtain ⟨g, hoff, hdist⟩ := hg.locCastNonneg h hs
  obtain ⟨-, -, -, -, finishInProof_7, -, -, leRflZMod_2, -⟩ := DependsOnRenamingTheory.lawLocSubMass submoduleConditionLocMeasure
      maxConditionCardCondition SubalgebraDifferentiableOnCondition.leRflHyPrimes
  have hsym : DependsOnRenamingTheory.SubmoduleResCondition K.level R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    simpa using leRflZMod_2 K.level R.I R.fieldIdentity g⁻¹ y e _ _ 1 hLevelFrame
      (levelFieldIdentity h hs R q m g hoff)
  have hgy := hy.smul h g
  have hnorm : radius (g • y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := LevelLevelData.levelEq_2 g hy.1
  have hY : 0 ≤ radius y.shiftByNegFirstMoment := valueNonneg _
  have hQ : 16 ≤ K.Q := le_trans (by norm_num) h.hLe_4
  have hk₁ := powLeLog_30 K.Q
  have hk₂ := logLePow_69 hQ
  have hk₃ : 2 * (19 * (Nat.log 2 K.Q + 1)) ≤ 38 * K.Q := by
    have := Nat.log_lt_self 2 (show K.Q ≠ 0 by omega)
    omega
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk₁ hk₂ hk₃
  have hAlgebraMapNeHinj : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast hk₁
  have hTotalDegree : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hk₂
  have hMulIdentity_467 : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast hk₃
  have hNNRealEqBy : √2 ^ (2 * k) = 2 ^ k := by rw [pow_mul, Real.sq_sqrt zero_le_two]
  have isLtInProof_6 : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.level.dimCondition :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
        Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ two_pos).trans hk₂)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.level.dimCondition := h.low.1
  have hD := h.valuePos_12
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  have hX : (1 : ℝ) ≤ (K.Q : ℝ) ^ 10 * K.ρ :=
    one_le_mul_of_one_le_of_one_le (h.powBoundInProof_51 10) hρ
  have hc : 2 * K.level.rootAck * (K.level.dimCondition : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ *
      K.D₀ :=
    calc _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.powLeAdd
      _ ≤ K.J := div_le_self h.valuePos_3.le (h.powBoundInProof_51 60)
      _ ≤ K.D₀ := h.low.2.2.1
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := le_mul_of_one_le_left hD.le hX
  have hMaxBound_2 : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ +
      2 * K.level.rootAck * (K.level.dimCondition : ℝ) ^ 2) ≤ K.level.ackCondition :=
    calc _ ≤ (2 : ℝ) ^ (2 * k) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) := by gcongr; linarith
      _ = (2 : ℝ) ^ (2 * k) * 2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.level.ackCondition := h.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.level.rootAck_2 <
      K.level.idealNeZero.card := by
    apply h.xLtLevel
    have e₁ := h.powBoundInProof_37 (i := 1) (j := 10) (by norm_num)
    have e₂ := h.powBoundInProof_37 (i := 10) (j := 60) (by norm_num)
    have e₃ : 2 * ((2 * k : ℕ) : ℝ) * K.level.rootAck_2 ≤ 2 * (38 * K.Q) * K.μ := by
      gcongr
      exacts [h.lamBinEntropy_2.1, h.lamBinEntropy_2.2.1]
    rw [pow_one] at e₁
    nlinarith [h.powBoundInProof_51 10, h.oneBound_22, h.starPos]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.levelLam * K.J := by
    have := h.levelLamPos; have := h.valuePos_3; positivity
  have ha' : 0 ≤ K.logFinrank_3 60 * K.J := mul_nonneg (h.logFinrankPos 60).le h.valuePos_3.le
  have main := finishInProof_7 K.level R.I _ _ _ _ (hg.valuationIdentity_5 h hs) ha ha'
    (div_nonneg h.valuePos_3.le (h.powStrictBound_3 60).le) h.lamBinEntropy_2.1 (2 * k) (g • y) _ _ e _
    hgy.1 hgy.2.1 hgy.2.2 isLtInProof_6 hMaxBound_2 hsym he hcard
  rw [hNNRealEqBy, hnorm] at main
  have hvol : (A.pl q).integralIdentity Λ = 0 := ((A.pl q).integralIdentityIdentity ((m : ℝ≥0) • R.y₀) 0).2.1
  have hIntegralIdentityIdentity_2 : (A.pl q).integralIdentity (g • Λ) = 0 := (A.integralIdentityIdentity_3 q g _).1.trans hvol
  have hinv : PrimesStepTheory.logInProof_34 d q (g • Λ) (g • y) = PrimesStepTheory.logInProof_34 d q Λ y :=
    (PrimesStepTheory.degLogAct A d q g Λ).2.2.1 y hy.1
  have hlip := (abs_le.1 ((PrimesStepTheory.hnPolynomialLog A d q _ _ hIntegralIdentityIdentity_2 hvol).2.1 (g • y))).1
  rw [hinv, hnorm] at hlip
  have homogeneousComponentMemMove : Real.log (q : ℕ) * (radius y.shiftByNegFirstMoment * dist (g • Λ) Λ) ≤
      2 * K.logFinrank_3 11 * K.J * radius y.shiftByNegFirstMoment :=
    calc _ ≤ Real.log (q : ℕ) * (radius y.shiftByNegFirstMoment * (m * (2 * (K.Q : ℝ) ^ 2 * K.levelLam))) := by
          gcongr
      _ = (m * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.levelLam) * radius y.shiftByNegFirstMoment := by ring
      _ ≤ K.levelInProof_2 * (2 * (K.Q : ℝ) ^ 2 * K.levelLam) * radius y.shiftByNegFirstMoment := by
          have := h.levelLamPos
          gcongr
          linarith [hg.hi, h.powLeLog.1]
      _ = 2 * K.logFinrank_3 11 * K.J * radius y.shiftByNegFirstMoment := by
          have h₁ := K.logFinrankIdentity_2 0
          rw [zero_add, K.logFinrankEqLevelLam_2] at h₁
          rw [← h.logFinrankIdentity (a := 2) (i := 11) (j := 13) rfl]
          linear_combination (2 * (K.Q : ℝ) ^ 2 * radius y.shiftByNegFirstMoment) * h₁
  have hJImpl := h.valuePos_3
  have hE : ∀ {i j : ℕ}, i ≤ j → K.logFinrank_3 j * K.J ≤ K.logFinrank_3 i * K.J :=
    fun hij => mul_le_mul_of_nonneg_right (h.logFinrankBound_2 hij) hJImpl.le
  have hEImpl : ∀ {i j : ℕ}, i < j → 100 * (K.logFinrank_3 j * K.J) ≤ K.logFinrank_3 i * K.J :=
    fun hij => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.logFinrankBound hij) hJImpl.le
  have c₀ : (K.Q : ℝ) ^ 8 * K.levelLam * K.J / 2 ^ k ≤ K.logFinrank_3 11 * K.J :=
    calc _ ≤ (K.Q : ℝ) ^ 8 * K.levelLam * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (h.powStrictBound_3 19) hAlgebraMapNeHinj
      _ = K.logFinrank_3 11 * K.J := by
          have := h.starPos.ne'
          rw [K.logFinrankEqLevelLam]
          field_simp
  have c₁ : ((K.Q : ℝ) ^ 8 * K.levelLam * K.J / 2 ^ k + 2 * (K.logFinrank_3 60 * K.J) +
      2 * K.logFinrank_3 11 * K.J) * radius y.shiftByNegFirstMoment ≤ K.logFinrank_3 10 * K.J * radius y.shiftByNegFirstMoment := by
    gcongr
    linarith [hE (i := 11) (j := 60) (by norm_num), hEImpl (i := 10) (j := 11) (by norm_num),
      mul_pos (h.logFinrankPos 11) hJImpl]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.levelLam * K.J +
      2 * (K.logFinrank_3 60 * K.J)) ≤ (K.Q : ℝ) ^ 11 * K.levelLam * K.J := by
    have hP : 0 < K.levelLam * K.J := mul_pos h.levelLamPos hJImpl
    have b₁ : K.logFinrank_3 60 * K.J ≤ (K.Q : ℝ) ^ 8 * K.levelLam * K.J := by
      have := hE (Nat.zero_le 60)
      rw [K.logFinrankEqLevelLam_2] at this
      exact (this.trans (le_mul_of_one_le_left hP.le (h.powBoundInProof_51 8))).trans_eq (by ring)
    have b₂ := h.powBoundInProof_37 (i := 9) (j := 10) (by norm_num)
    have b₃ := h.powBoundInProof_37 (i := 10) (j := 11) (by norm_num)
    calc _ ≤ (152 * K.Q) * (3 * ((K.Q : ℝ) ^ 8 * K.levelLam * K.J)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.levelLam * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.levelLam * K.J) := by
          gcongr
          linarith [h.powStrictBound_3 9]
      _ = (K.Q : ℝ) ^ 11 * K.levelLam * K.J := by ring
  have c₂ : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.levelLam * K.J +
      2 * (K.logFinrank_3 60 * K.J)) * K.level.dimCondition_2 ≤ K.logFinrank_3 49 * K.J :=
    calc _ ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.levelLam * K.J +
          2 * (K.logFinrank_3 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left h.trace.1 (mul_nonneg (by positivity) (by linarith))
      _ ≤ (K.Q : ℝ) ^ 11 * K.levelLam * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.logFinrank_3 49 * K.J := by
          have := h.starPos.ne'
          rw [K.logFinrankEqLevelLam]
          field_simp
  have c₃ : K.logFinrank_3 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.logFinrank_3 40 * K.J := by
    have f : K.J / (K.Q : ℝ) ^ 60 ≤ K.logFinrank_3 60 * K.J := by
      rw [K.logFinrankEqLevelLam, div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left hJImpl.le h.oneLeLevelLam
    linarith [hE (i := 41) (j := 49) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
      hEImpl (i := 40) (j := 41) (by norm_num), mul_pos (h.logFinrankPos 41) hJImpl]
  linarith [mul_le_mul_of_nonneg_right hB he]

end ValuationCondition_4

end ExplicitBounds.PrimeLevels

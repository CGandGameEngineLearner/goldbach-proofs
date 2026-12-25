import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.NumFactorialBoundRootAckLevelData

noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework

namespace LevelLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : LevelLevelData d n)

theorem logFinrankEqLevelLam (i : ℕ) : K.logFinrank_3 i = K.levelLam / (K.Q : ℝ) ^ i := rfl

theorem logFinrankEqLevelLam_2 : K.logFinrank_3 0 = K.levelLam := by
  rw [logFinrankEqLevelLam, pow_zero, div_one]

theorem logFinrankIdentity_3 (i j : ℕ) :
    K.logFinrank_3 i * K.logFinrank_3 j = K.logFinrank_3 (i + j) * K.levelLam := by
  simp only [logFinrankEqLevelLam, pow_add]
  ring

theorem logFinrankIdentity_2 (i : ℕ) :
    K.levelInProof_2 * K.logFinrank_3 i = K.logFinrank_3 (i + 13) * K.J := by
  simp only [logFinrankEqLevelLam, levelInProof_2, pow_add]
  ring

end LevelLevelData

namespace LevelLevelData.AddBoundPowBoundLevelLamLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n} (h : K.AddBoundPowBoundLevelLamLevelData)
include h

theorem starPosAddBoundLe : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.hLe_4
theorem leTransOnePosLe_2 : (1 : ℝ) ≤ K.Q := by linarith [h.starPosAddBoundLe]
theorem starPos : (0 : ℝ) < K.Q := by linarith [h.starPosAddBoundLe]
theorem addBoundPowPosLe_2 : (n : ℝ) ≤ K.Q := by exact_mod_cast h.addBound_6
theorem powStrictBound_3 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.starPos i
theorem powBoundInProof_51 (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.leTransOnePosLe_2
theorem powBoundInProof_81 {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.leTransOnePosLe_2 hij
theorem powBoundInProof_37 {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.starPosAddBoundLe (h.powStrictBound_3 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.powBoundInProof_81 hij
theorem powBoundInProof_56 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.powBoundInProof_37 hij
theorem oneLePow_3 (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.powBoundInProof_51 i
theorem oneBound_6 : 1 ≤ K.J := (h.powBoundInProof_51 60).trans h.powBoundInProof_9
theorem valuePos_3 : 0 < K.J := one_pos.trans_le h.oneBound_6
theorem oneLeLevelLam : 1 ≤ K.levelLam := (h.powBoundInProof_51 60).trans h.hPowLeLevelLam
theorem levelLamPos : 0 < K.levelLam := one_pos.trans_le h.oneLeLevelLam
theorem powBoundInProof_113 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) :
    100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.powStrictBound_3 j) (h.powStrictBound_3 i), mul_right_comm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.powBoundInProof_37 hij) hx |>.trans_eq' (by ring)
theorem powIdentity_64 (x : ℝ) {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have := (h.powStrictBound_3 a).ne'
  have := (h.powStrictBound_3 i).ne'
  rw [e, pow_add]
  field_simp
theorem logFinrankPos (i : ℕ) : 0 < K.logFinrank_3 i := div_pos h.levelLamPos (h.powStrictBound_3 i)
theorem logFinrankBound_2 {i j : ℕ} (hij : i ≤ j) : K.logFinrank_3 j ≤ K.logFinrank_3 i :=
  div_le_div_of_nonneg_left h.levelLamPos.le (h.powStrictBound_3 i) (h.powBoundInProof_81 hij)
theorem logFinrankBound {i j : ℕ} (hij : i < j) :
    100 * K.logFinrank_3 j ≤ K.logFinrank_3 i :=
  h.powBoundInProof_113 h.levelLamPos.le hij
theorem logFinrankIdentity {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * K.logFinrank_3 j = K.logFinrank_3 i :=
  h.powIdentity_64 _ e
theorem logFinrankIdentity_4 (i : ℕ) : K.Q * K.logFinrank_3 (i + 1) = K.logFinrank_3 i := by
  simpa using h.logFinrankIdentity (a := 1) (i := i) rfl
theorem oneLeLogFinrank {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.logFinrank_3 i :=
  ((one_le_div (h.powStrictBound_3 60)).2 h.hPowLeLevelLam).trans (h.logFinrankBound_2 hi)
theorem valuePos_36 : 0 < K.levelInProof_2 := div_pos h.valuePos_3 (h.powStrictBound_3 13)
theorem powIdentity_81 : (K.Q : ℝ) ^ 13 * K.levelInProof_2 = K.J :=
  mul_div_cancel₀ _ (h.powStrictBound_3 13).ne'
theorem levelLeOne_2 : K.level.dimCondition_2 ≤ 1 :=
  h.trace.1.trans ((div_le_one (h.powStrictBound_3 60)).2 (h.powBoundInProof_51 60))
theorem levelLeOne : K.level.η ≤ 1 :=
  h.trace.2.trans ((div_le_one (h.powStrictBound_3 60)).2 (h.powBoundInProof_51 60))
theorem valuePos_12 : 0 < K.D₀ := h.valuePos_3.trans_le h.low.2.2.1
theorem valueNonneg_10 : 0 ≤ K.μ := h.lamBinEntropy_2.1.trans h.lamBinEntropy_2.2.1
theorem powBoundInProof_403 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.powStrictBound_3 20).le).trans h.lamBinEntropy_2.2.2).trans
    (mul_le_of_le_one_left h.valueNonneg_10 h.levelLeOne)
theorem oneBound_22 : 1 ≤ K.μ :=
  (one_le_mul_of_one_le_of_one_le (h.powBoundInProof_51 20) h.oneBound_6).trans h.powBoundInProof_403
theorem xLtLevel {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.level.idealNeZero.card :=
  hx.trans_lt h.logBound
theorem matrixZModEqPow : 1 ≤ K.ρ := by exact_mod_cast h.oneLeLevelLam.trans h.low.2.2.2
theorem levelIdentity_2 : K.levelInProof_5 ^ 2 = K.level.κ' :=
  Real.sq_sqrt (K.level.hValueNonneg_3.trans h.toFunToLex.2.1)
theorem levelLamLeLevel :
    57 / 100 * K.levelLam ≤ K.levelInProof_5 ∧ K.levelInProof_5 ≤ 64 / 100 * K.levelLam := by
  have := h.levelLamPos
  obtain ⟨h₁, h₂, h₃⟩ := h.toFunToLex
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem levelPos : 0 < K.levelInProof_5 :=
  lt_of_lt_of_le (by linarith [h.levelLamPos]) h.levelLamLeLevel.1
theorem levelLeLevelLam : n * K.level.κ ≤ 2 / 5 * K.Q * K.levelLam ^ 2 :=
  calc n * K.level.κ ≤ K.Q * (2 / 5 * K.levelLam ^ 2) :=
        mul_le_mul h.addBoundPowPosLe_2 (h.toFunToLex.2.1.trans h.toFunToLex.2.2) K.level.hValueNonneg_3 h.starPos.le
    _ = _ := by ring
theorem logFinrankBound_3 :
    K.logFinrank_3 4 ≤ (⌈K.logFinrank_3 4⌉₊ : ℝ) ∧ (⌈K.logFinrank_3 4⌉₊ : ℝ) ≤ 2 * K.logFinrank_3 4 ∧
      0 < ⌈K.logFinrank_3 4⌉₊ ∧ ⌈K.logFinrank_3 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.logFinrankPos 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.logFinrankPos 4).le, h.oneLeLogFinrank (i := 4) (by norm_num)]
  · exact ((h.logFinrankBound_2 (Nat.zero_le 4)).trans_eq K.logFinrankEqLevelLam_2).trans h.low.2.2.2

end LevelLevelData.AddBoundPowBoundLevelLamLevelData

end ExplicitBounds.PrimeLevels

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.ExplicitBoundsCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.ExplicitBoundsCondition3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LogTpos2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.HzErr2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LogPowBound2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PowBoundLog2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.CastNonnegLog2

noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction E E.LeFloorIffPrimesTheory E.WidthExponentTheory

theorem containsSpecialLinearMax {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((ExplicitBounds.maxInProof_18 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJImpl : t ^ (maxInProof_5 n * 530) ≤ J)
    (differentiableOnEqExp : Real.log J ≤ t) : ExplicitBounds.LogBoundLogScaleData n (maxInProof_5 n) (maxInProof_5 n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ ExplicitBounds.maxInProof_18 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ ExplicitBounds.maxInProof_18 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have prodEqMul : 2000 ≤ ExplicitBounds.maxInProof_18 2000 n := le_max_right _ _
  have expIdentity : (ExplicitBounds.maxInProof_18 2000 n : ℝ) + 1 ≤ ((ExplicitBounds.maxInProof_18 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((ExplicitBounds.maxInProof_18 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have finrankEqSubmodule : ∀ k ≤ maxInProof_5 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJImpl
  have fromRowsEqMul : t ≤ J := by simpa using finrankEqSubmodule 1 (by unfold maxInProof_5; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (maxInProof_5 n * 530) ≤ J := hJImpl
  have MvPolynomialTotalDegreeCondition : ((maxInProof_5 n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((maxInProof_5 n * 530 : ℕ) : ℝ) ≤ (maxInProof_5 n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (maxInProof_5 n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := differentiableOnEqExp
  exact ⟨differentiableOnEqExp, by linarith, by unfold maxInProof_5; omega, ⟨MvPolynomialTotalDegreeCondition, by linarith, by nlinarith⟩, hC,
    finrankEqSubmodule _ (by unfold maxInProof_5; omega)⟩

theorem logLeT_2 {n K : ℕ} {J t : ℝ} (hn : 0 < n) (hT : 10 ^ 6 * ((ExplicitBounds.maxInProof_18 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJImpl : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ ExplicitBounds.maxInProof_18 2000 n := Nat.cast_nonneg _
  have expIdentity : (1 : ℝ) ≤ ((ExplicitBounds.maxInProof_18 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have analyticAtInProof : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans hJImpl)
  have finrankEqSubmodule : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem arithmeticCondition_10 : ArithmeticCondition_94 := by
  intro hL A d hc n J t 𝔖 hn hT hJImpl hDepPos_3 h𝔖 card
  have hB := containsSpecialLinearMax hT hJImpl (logLeT_2 hn hT hJImpl hDepPos_3)
  have hTBound_5 : (20 : ℝ) ≤ t := by linarith [hB.hPowBound_14.2.1, Nat.cast_nonneg (α := ℝ) n]
  have finrankEqSubmodule : ∀ k ≤ maxInProof_5 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJImpl
  have lifts := hL d hc n J t hn hT hB.hPowLeJ_4 hDepPos_3
  have small : 3 * LeFloorIffPrimesTheory.subringMembership t < 1 - 1 / 2 := by
    have : LeFloorIffPrimesTheory.subringMembership t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hTBound_5) 2
    linarith
  obtain ⟨ζ, ζ', logInProof_11, comapSubmodule_3⟩ := primesRes (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.hBBound_2])
    (by linarith) small (finrankEqSubmodule _ (by unfold maxInProof_5; omega)) (by linarith [hB.hJBound]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := LeFloorIffPrimesTheory.PairMemDomUpperData.castNonnegLog (ExplicitBounds.leTransPrimes ExplicitBounds.oneLePowLeTrans_2)
    (LeFloorIffPrimesTheory.PairMemDomUpperData.hzErr LeFloorIffPrimesTheory.PairMemDomUpperData.hzCastNonneg) (LeFloorIffPrimesTheory.PairMemDomUpperData.logPowBound ExplicitBounds.partsDep_2)
    LeFloorIffPrimesTheory.PairMemDomUpperData.powBoundLog LeFloorIffPrimesTheory.PairMemDomUpperData.ZetaCarrier.logTpos
    ⟨maxInProof_5 n, maxInProof_5 n * 530, 2000, J, t, hc, hB, ζ, ζ', logInProof_11, comapSubmodule_3⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end Arithmetic.AbcPolynomialMethod

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.Level2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.SumCongrMatrixBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ExplicitBoundsCondition

set_option maxRecDepth 4096

open scoped NNReal
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

private theorem expLePow_18 {J t k x : ℝ} (hJImpl : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (hexpImpl : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have e0 := (Real.exp_pos (-t)).le
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) e0
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJImpl
  have hi0Impl : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hJImpl (by norm_num)
  calc k * Real.exp x ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) :=
        mul_le_mul hk h1 (Real.exp_pos x).le (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul hexpImpl hexpImpl e0 hi0Impl) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

private theorem powBoundInProof_870 {J : ℝ} (hJImpl : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by linarith)
  rw [e, h32]
  nlinarith

private theorem logLeJ {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (hk1Impl : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (hPowBound_74 : t ^ 30 ≤ J ^ (1 / 10 : ℝ))
    (hexpImpl : Real.exp (-t) ≤ J⁻¹) (hJImpl : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have hJ0Impl : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have hValuePos_35 : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl.le]
    norm_num
  have ht1Impl : 1 ≤ t := by linarith
  have ht2Impl : t ^ 2 ≤ w := (pow_le_pow_right₀ ht1Impl (by norm_num)).trans hPowBound_74
  have hw1 : 1 ≤ w := (one_le_pow₀ ht1Impl).trans ht2Impl
  have hLogIdentity_9 : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp hJ0Impl]
    rw [Real.exp_neg] at hexpImpl
    exact (inv_le_inv₀ (Real.exp_pos t) hJ0Impl).1 hexpImpl
  rcases Nat.eq_zero_or_pos X with rfl | hXPos
  · simpa using hJ0Impl.le
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hXPos
  have hargImpl : 2 * (k : ℝ) * X ≤ w ^ 10 := by
    have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul (by nlinarith) hX (by positivity)
      (by positivity)
    have a4Impl : w ^ 2 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
    nlinarith
  have differentiableOnEqExp : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by positivity) (hValuePos_35 ▸ hargImpl)).trans hLogIdentity_9
  have hLogNonneg : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg (by nlinarith)
  have hPowEqPowLePowLeft_27 : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  have hPowIdentity_11 : w ^ 3 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ t * w ^ 2 * t :=
        mul_le_mul (mul_le_mul ht hPowEqPowLePowLeft_27 (by positivity) (by linarith)) differentiableOnEqExp hLogNonneg (by positivity)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right ht2Impl (sq_nonneg w)
    _ = w ^ 3 := by ring
    _ ≤ J := hValuePos_35 ▸ hPowIdentity_11

namespace LevelLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n}

private theorem logFinrankBound_5 (h : K.AddBoundPowBoundLevelLamLevelData) (hlam : (K.Q : ℝ) ^ 61 ≤ K.levelLam)
    (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.logFinrank_3 60 + 1 + K.level.lam * √(n / K.k) ≤ 2 * K.logFinrank_3 60 := by
  have hOneLeDivIdentity : 1 ≤ K.logFinrank_3 61 := (one_le_div (h.powStrictBound_3 61)).2 hlam
  have m := h.logFinrankBound (i := 60) (j := 61) (by norm_num)
  have hQ := h.powStrictBound_3 120
  have relIndexInProof_2 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) :=
    div_pos one_pos (mul_pos (by norm_num) (h.powStrictBound_3 60))
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [show (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) by ring, hk,
      div_le_div_iff₀ (h.powStrictBound_3 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.addBoundPowPosLe_2 (mul_le_mul_of_nonneg_right h.starPosAddBoundLe hQ.le)
            (mul_pos (by norm_num) hQ).le h.starPos.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq relIndexInProof_2.le)
  have hl : K.level.lam * √((n : ℝ) / K.k) ≤ K.logFinrank_3 60 / 10 := by
    calc K.level.lam * √((n : ℝ) / K.k) ≤ K.level.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.levelLamPos.le
      _ = K.logFinrank_3 60 / 10 := by simp only [logFinrank_3]; ring
  linarith

end LevelLevelData

namespace NumFactorialBoundRootAckLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {S : RootAckPrimesLogSizesData d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem levelInProof_10 (h : NumFactorialBoundRootAckLevelData S b C J t Q) :
    (levelInProof_6 S b J t Q).ExpLevelConditionCondition_2 := by
  obtain ⟨-, -, hDsimpZMod, onePointInfty_2, onePointData, -⟩ := TranslationMassTheory.dsimpZMod_3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, primesCondition_5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarArithmeticIdentity,
    -⟩ := SubalgebraDifferentiableOnCondition.leRflHyPrimes
  have hN := h.levelInProof_4
  obtain ⟨hCasesm_2, hCasesm_3, -, htJ, hexpImpl⟩ := h.normLeEval
  set K := levelInProof_6 S b J t Q
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) h.hLe_4 : 1 ≤ Q)
  have elimInProof_170 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ hQ1Impl hi).trans h.hLe_6
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have hValueEqZero_15 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, levelInProof_6]
  have zeroLeCardDistinct : (K.k : ℝ) ≤ t := hValueEqZero_15 ▸ elimInProof_170 122 (by norm_num)
  have hk2Impl : 2 ≤ K.k := hN.nodes.1
  have hkInProof : 0 < K.k := by omega
  have hJ1 : (1 : ℝ) ≤ J := hN.oneBound_6
  have hByIdentity_76 : (9 : ℝ) ≤ J := by
    have := hN.powBoundInProof_9
    have := pow_le_pow_right₀ hQ1Impl (by norm_num : 1 ≤ 60)
    have : (100 : ℝ) ≤ Q := by exact_mod_cast h.hLe_4
    simp only [K, levelInProof_6] at *
    linarith
  have hLamIdentity_32 : (K.Q : ℝ) ^ 61 ≤ K.levelLam :=
    (elimInProof_170 61 (by norm_num)).trans ((le_self_pow₀ ht1Impl (by norm_num)).trans hCasesm_3)
  intro σ _ _ Z z α γ a y hinImpl
  have hfin : A.IsFiniteStepGenerated y := hinImpl.rep.1.1
  obtain ⟨F⟩ := hDsimpZMod Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 hinImpl.hElimGt
    hinImpl.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_of_nonneg (by positivity)]; omega)
    hkInProof hfin hinImpl.cardGt_2.1
  have hok : ∀ s : ℕ, F.NatAbsMinCondition (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.subringInProof_68 (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have hMatrixBound : z γ + t ^ 2 ≤ z α := hinImpl.completionIdentity
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π :=
      expLePow_18 hJ1 (by linarith) zeroLeCardDistinct hexpImpl (by linarith)
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      hinImpl.sum_le.trans ((elimInProof_170 28 (by norm_num)).trans (le_self_pow₀ ht1Impl (by norm_num)))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    have hKBound_5 : (K.k : ℝ) ≤ t ^ 9 := zeroLeCardDistinct.trans (le_self_pow₀ ht1Impl (by norm_num))
    have hPowEqLeSelfPow_5 : (K.k : ℝ) ≤ t ^ 10 := zeroLeCardDistinct.trans (le_self_pow₀ ht1Impl (by norm_num))
    obtain ⟨-, hD, -, hrep⟩ := TranslationMassTheory.castNonneg F S b C J t a _ _ _ (-(s : ℤ), 1) h.num h.factorialBound
        h.nStrictBound
      hinImpl.ne hinImpl.hElimGt.1 hfin hinImpl.rep.2 hsum hinImpl.lamBound_6
      ⟨hkInProof, hKBound_5⟩ hPowEqLeSelfPow_5 hρ hinImpl.cardGt_2.2 (hok s) (powBoundInProof_870 hByIdentity_76 s hs)
    have fib := onePointData F S (-(s : ℤ), 1) hfin (hok s)
    have hFibreIdentity := hVarArithmeticIdentity S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast hkInProof.ne' : (K.k : ℝ≥0) ≠ 0)] at hFibreIdentity
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine primesCondition_5 S _ _ _ _ _ _ _ _ _ hFibreIdentity ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left
          (LevelLevelData.logFinrankBound_5 hN hLamIdentity_32 hValueEqZero_15) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · have starIdentitySubEqAddNeg : F.dataExtIff.subalgebraMvPolynomial (0, 1) := by simpa [atTopElim] using onePointInfty_2 F (0, 1) (by simpa using hok 0)
    have hMap_291 : F.dataExtIff.subalgebraMvPolynomial (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [atTopElim] using onePointInfty_2 F _ (hok s)
    obtain ⟨c, hc1, hc2Impl, hc3⟩ := PrimesStepTheory.sumCongrMatrixBound.stepCondition_20 A d K.k F.dataExtIff (-(s : ℤ)) u G
        L a₀ hk2Impl (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2        hu)) starIdentitySubEqAddNeg hMap_291 hL
    refine ⟨c, hc1, hc2Impl, ?_⟩
    have e0 : F.subringInProof_68 (-((0 : ℕ) : ℤ), 1)        = F.dataExtIff.ringHomBound (0, 1) :=
        by simp [TranslationMassTheory.SubmoduleTranslationSubgroupEquiv.subringInProof_68,          atTopElim]
    have mvPolynomialSubring : F.subringInProof_68 (-(s : ℤ), 1) = F.dataExtIff.ringHomBound (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [TranslationMassTheory.SubmoduleTranslationSubgroupEquiv.subringInProof_68,          atTopElim, Int.cast_one]
    dsimp only
    rw [e0, mvPolynomialSubring]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.dataExtIff.z v) = d.D y := fun v => by
      rw [F.hTranslationIdentity v]
      exact d.actNatAbsEq (F.translation v) hfin
    have hCardLeR : F.dataExtIff.sumR = K.k * K.ρ₀ := by
      simp only [BinaryForms.Data.sumR, F.arrIdentityIdentity, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      (Nat.cast_le.2 hN.nodes.2.1).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    have hPowBound_74 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ ht1Impl (by omega)).trans htJ
    have htail := logLeJ (by linarith) hkInProof zeroLeCardDistinct hX hPowBound_74 hexpImpl hJ1
    have hMulNonneg_4 : K.J = J := rfl
    unfold PrimesStepTheory.logInProof_69
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR,
      F.diteEqLeftConstEq, hMulNonneg_4]
    linarith

end NumFactorialBoundRootAckLevelData

end ExplicitBounds.PrimeLevels

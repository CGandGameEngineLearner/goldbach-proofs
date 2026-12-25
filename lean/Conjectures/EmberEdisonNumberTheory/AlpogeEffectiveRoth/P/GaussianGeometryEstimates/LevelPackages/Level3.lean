import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.Level2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ExplicitBoundsCondition

set_option maxRecDepth 4096

open scoped NNReal
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

private theorem ordNonneg {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    0 ≤ Ultralimits.eNNRealLeMetric n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) hκ

private theorem sumBound_57 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Ultralimits.eNNRealLeMetric n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  rw [Ultralimits.eNNRealLeMetric, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

namespace LevelLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : LevelLevelData d n)

private theorem levelNonneg {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0)
    {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.logHeightFinrank_2 z a ∧ K.logHeightFinrank_2 z a ≤ B * (n * K.level.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.level.hValueNonneg_3
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (ordNonneg hκ _) (hz α).1, ?_⟩
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hs : 0 ≤ ∑ j, (a (α, j) : ℝ) := Finset.sum_nonneg fun j _ => (a (α, j)).2
  calc Ultralimits.eNNRealLeMetric n K.level.κ (fun j => a (α, j)) * z α
      ≤ (n * K.level.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        mul_le_mul (sumBound_57 hκ _) (hz α).2 (hz α).1 (by positivity)
    _ = B * (n * K.level.κ) * ∑ j, (a (α, j) : ℝ) := by ring

end LevelLevelData

namespace NumFactorialBoundRootAckLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {S : RootAckPrimesLogSizesData d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem levelInProof_7 (h : NumFactorialBoundRootAckLevelData S b C J t Q) :
    (levelInProof_6 S b J t Q).LevelSizesCondition := by
  intro σ _ _ Z z a hz hcard hsum
  have hU := h.levelInProof_4
  obtain ⟨hCasesm_2, -, hlt, htbImpl, -⟩ := h.normLeEval
  obtain ⟨-, transferInProof_9⟩ := SubalgebraDifferentiableOnCondition.explicitBounds_84
  obtain ⟨_, _, _, _, _, _, _, _, _, _, primesCondition_5, _⟩ := SubalgebraDifferentiableOnCondition.leRflHyPrimes
  have hPowEqRpowPosOfPos_3 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hU.powStrictBound_3
  have hPowEqPowBound_43 : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hU.powBoundInProof_51
  have hParIdentity_2 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hU.powBoundInProof_37
  have hPowIdentity_662 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hU.powBoundInProof_113 hx hij
  have hJEqAdd : ∀ (x : ℝ) {a i j : ℕ}, j = i + a →
      (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hU.powIdentity_64 x e
  have elimInProof_170 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (hU.powBoundInProof_81 hi).trans h.hLe_6
  have ht1Impl : 1 ≤ t := (hPowEqPowBound_43 0).trans (elimInProof_170 0 (by norm_num))
  have htposImpl : 0 < t := by linarith
  have hJ1 : 1 ≤ J := hU.oneBound_6
  have hIdealEqBy : 0 < J := by linarith
  set L : ℝ := (S.lam : ℝ)
  have hL0Impl : 0 ≤ L := S.lam.2
  set s : ℝ := ∑ x, (a x : ℝ)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have hSMemQ : s ≤ (Q : ℝ) ^ 28 := hsum
  have hcnImpl : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := calc
    (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
        mul_le_mul (by exact_mod_cast hcard) hU.addBoundPowPosLe_2 (Nat.cast_nonneg n) (hPowEqRpowPosOfPos_3 15).le
    _ = (Q : ℝ) ^ 16 := by ring
    _ ≤ t ^ 7 := (elimInProof_170 16 (by norm_num)).trans (le_self_pow₀ ht1Impl (by norm_num))
  have hst : s ≤ t ^ 3 :=
    hSMemQ.trans ((elimInProof_170 28 (by norm_num)).trans (le_self_pow₀ ht1Impl (by norm_num)))
  obtain ⟨y, onePointData, cInProof_3, -, hD, hunitInProof_4⟩ :=
    transferInProof_9 S b C J t Z z 0 a h.num h.factorialBound hz (Real.rpow_nonneg hIdealEqBy.le _) hcnImpl hst
  have hErrBound : 4 * s / t ^ 3 + (1 + s) / t ^ 4 ≤ 1 / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * s / t :=
      div_le_div_of_nonneg_left (by positivity) htposImpl (le_self_pow₀ ht1Impl (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ (1 + s) / t :=
      div_le_div_of_nonneg_left (by positivity) htposImpl (le_self_pow₀ ht1Impl (by norm_num))
    have h3 : (4 * s + (1 + s)) / t ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ htposImpl (hPowEqRpowPosOfPos_3 60)]
      calc (4 * s + (1 + s)) * (Q : ℝ) ^ 60 ≤ 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 := by
            gcongr; linarith [hPowEqPowBound_43 28]
        _ = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ (Q : ℝ) ^ 89 := by linarith [hParIdentity_2 (by norm_num : 88 < 89), hPowEqRpowPosOfPos_3 88]
        _ ≤ 1 * t := by rw [one_mul]; exact elimInProof_170 89 (by norm_num)
    rw [add_div] at h3
    linarith
  have hPowEqBy_220 : 100 * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : 100 ≤ J ^ (1 / 6 : ℝ) := calc
      (100 : ℝ) ≤ t := by linarith
      _ ≤ t ^ (b + 30) := le_self_pow₀ ht1Impl (by omega)
      _ ≤ J ^ (1 / 10 : ℝ) := htbImpl
      _ ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h2 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hIdealEqBy]; norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hIdealEqBy.le _)
  set K := levelInProof_6 S b J t Q
  have hBBound_8 : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.hZNonneg _ (hz α).1, (h.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := K.levelNonneg z a hBBound_8
  set X : ℝ := L ^ 2 * J with hX
  have hClosedBallMembership : 0 ≤ X := by positivity
  have hSubmoduleSubfieldIdentity_2 : K.logHeightFinrank_2 z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hU.levelLeLevelLam
    calc K.logHeightFinrank_2 z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) hSMemQ hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by ring
      _ ≤ (Q : ℝ) ^ 29 * X := by nlinarith [hPowEqRpowPosOfPos_3 29]
  have hAffineHeightEqBy : d.D y ≤ K.logHeightFinrank_2 z a + X / (Q : ℝ) ^ 60 := by
    have hNNRealEqBy : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h.hLe_6)
    have e1 : 3 / √t * K.logHeightFinrank_2 z a ≤ 3 * (X / (Q : ℝ) ^ 71) := calc
      3 / √t * K.logHeightFinrank_2 z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (hPowEqRpowPosOfPos_3 100) hNNRealEqBy) hSubmoduleSubfieldIdentity_2 hg0
            (by positivity)
      _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
      _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [hJEqAdd X (by norm_num : 100 = 71 + 29)]
    have e2 : X / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left hClosedBallMembership (hPowEqRpowPosOfPos_3 71)
        ((elimInProof_170 71 (by norm_num)).trans (le_self_pow₀ ht1Impl (by norm_num)))
    have e3Impl : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 :=
      hPowIdentity_662 hClosedBallMembership (by norm_num)
    have e4 : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg hClosedBallMembership (hPowEqRpowPosOfPos_3 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * K.logHeightFinrank_2 z a + X / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have fieldRangeInProof_3 : L ≤ J ^ (1 / 10 : ℝ) :=
      (le_mul_of_one_le_right hL0Impl (one_le_pow₀ ht1Impl)).trans hlt
    have hMulLeQ_2 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := calc
      2 * (Q : ℝ) ^ 29 ≤ (Q : ℝ) ^ 30 := by
          linarith [hParIdentity_2 (by norm_num : 29 < 30), hPowEqRpowPosOfPos_3 29]
      _ ≤ t ^ 29 := (elimInProof_170 30 (by norm_num)).trans (le_self_pow₀ ht1Impl (by norm_num))
    have finsuppSingle_53 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X :=
      (div_le_self hClosedBallMembership (hPowEqPowBound_43 60)).trans (le_mul_of_one_le_left hClosedBallMembership (hPowEqPowBound_43 29))
    calc d.D y ≤ 2 * (Q : ℝ) ^ 29 * L * L * J := by rw [hX] at hSubmoduleSubfieldIdentity_2 finsuppSingle_53 hAffineHeightEqBy; nlinarith
      _ ≤ t ^ 29 * L * L * J := by gcongr
      _ = (L * t ^ 29) * L * J := by ring
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J := by gcongr
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add hIdealEqBy, ← Real.rpow_add_one hIdealEqBy.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  refine ⟨y, ⟨cInProof_3, hD1⟩, ⟨⟨onePointData, cInProof_3.mono ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ ht1Impl (by omega)).trans htbImpl)
  · change d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul, ← Real.rpow_two]
    exact hD1.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  · refine primesCondition_5 S Z _ y _ _ _ _ _ _ hunitInProof_4 ?_ ?_ ?_
    · rw [← Finset.sum_div, ← mul_div_assoc]
      calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) :=
            mul_le_mul_of_nonneg_left hErrBound hL0Impl
        _ = L / (Q : ℝ) ^ 60 := mul_one_div L _
    · change ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast hPowEqBy_220
    · change J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · change d.D y ≤ K.logHeightFinrank_2 z a + L / (Q : ℝ) ^ 60 * L * J
    calc d.D y ≤ K.logHeightFinrank_2 z a + X / (Q : ℝ) ^ 60 := hAffineHeightEqBy
      _ = K.logHeightFinrank_2 z a + L / (Q : ℝ) ^ 60 * L * J := by rw [hX]; ring

end NumFactorialBoundRootAckLevelData

end ExplicitBounds.PrimeLevels

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.Level2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ExplicitBoundsCondition

set_option maxRecDepth 4096

open scoped NNReal
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

private theorem addLeLam_3 {t lam P R : ℝ} {b : ℕ} (hb : 20 ≤ b) (hP : 1 ≤ P)
    (ht : 8 * P ≤ t) (hlam : t ^ b ≤ lam) (hR : R ≤ t ^ (b + 16)) :
    2 + √(12 * R + 8) ≤ lam / P := by
  have ht1Impl : 1 ≤ t := by linarith
  have hP0 : 0 < P := by linarith
  have htbImpl : 0 ≤ t ^ b := by positivity
  have expInProof_148 : 1 ≤ t ^ (b + 16) := one_le_pow₀ ht1Impl
  have hsq : t ^ (b + 16) * t ^ 4 ≤ t ^ b * t ^ b := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ ht1Impl (by omega)
  have h2 : (8 * P) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
  have h4 : 80 * P ^ 2 ≤ t ^ 4 := by
    nlinarith [mul_le_mul h2 h2 (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ hP : 1 ≤ P ^ 2) (sq_nonneg P)]
  have hbig : (12 * R + 8) * (2 * P) ^ 2 ≤ lam ^ 2 := by
    have h5 : t ^ b * t ^ b ≤ lam * lam := mul_le_mul hlam hlam htbImpl (htbImpl.trans hlam)
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ t ^ (b + 16))]
  have hs : √(12 * R + 8) ≤ lam / (2 * P) :=
    Real.sqrt_le_iff.2 ⟨by have := htbImpl.trans hlam; positivity,
      by rw [div_pow, le_div_iff₀ (by positivity)]; exact hbig⟩
  have hl : 2 ≤ lam / (2 * P) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [le_self_pow₀ ht1Impl (by omega : b ≠ 0)]
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem lamBound_36 {lam P n k : ℝ} (hP : 0 < P) (hk : 0 < k)
    (hnk : n * (4 * P ^ 2) ≤ k) (hlam : 2 * P ≤ lam) : 1 + lam * √(n / k) ≤ lam / P := by
  have hs : √(n / k) ≤ 1 / (2 * P) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have h1 : lam * √(n / k) ≤ lam / (2 * P) :=
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans_eq (mul_one_div _ _)
  have h2 : 1 ≤ lam / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem powLeMul_23 {m X k R τ e : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hX : X / k ≤ R)
    (hR : 0 ≤ R) (hτ : τ ≤ 1) (he : 2 + √(12 * R + 8) ≤ e) :
    2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * e := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : 4 * m * (R + 1) * τ / k ≤ 4 * m ^ 2 * (R + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have a : 0 ≤ 4 * m * (R + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hτ a, mul_le_mul_of_nonneg_left hm a,
      mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 4 * m ^ 2 * (R + 1))]
  have h2 : m ^ 2 * (8 * (X / k) + 4) ≤ m ^ 2 * (8 * R + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have hsq : √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * √(12 * R + 8) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith⟩
  nlinarith

private theorem expLePow_5 {t J H x : ℝ} (ht : 4000 ≤ t) (hJImpl : 1 ≤ J)
    (hexpImpl : Real.exp (-t) ≤ J⁻¹) (hH : H ≤ t) (hx : x ≤ -t ^ 2) :
    H * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h1 : H * Real.exp x ≤ Real.exp t * Real.exp (-t ^ 2) :=
    mul_le_mul (hH.trans (by linarith [Real.add_one_le_exp t])) (Real.exp_le_exp.2 hx)
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h2 : Real.exp t * Real.exp (-t ^ 2) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hJImpl (by norm_num)
  linarith

private theorem powBoundInProof_400 {u : ℕ} {J : ℝ} (hJImpl : 1 ≤ J) (hu : (u : ℝ) ≤ Real.exp J) :
    ht ((u : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h1 : ht ((u : ℤ), 1) ≤ J := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    exact max_le hu (Real.one_le_exp (by linarith))
  calc ht ((u : ℤ), 1) ≤ J := h1
    _ = J ^ (1 : ℝ) := (Real.rpow_one J).symm
    _ ≤ J ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJImpl (by norm_num)

namespace NumFactorialBoundRootAckLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {S : RootAckPrimesLogSizesData d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem levelInProof_9 (h : NumFactorialBoundRootAckLevelData S b C J t Q) :
    (levelInProof_6 S b J t Q).ExpLevelConditionCondition := by
  obtain ⟨-, -, hDsimpZMod, -, onePointData, -, -, stepsInProof, -⟩ := TranslationMassTheory.dsimpZMod_3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, primesCondition_5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarArithmeticIdentity,
    -⟩ := SubalgebraDifferentiableOnCondition.leRflHyPrimes
  obtain ⟨-, -, -, -, -, -, -, hLam_56, -, -, -, -, hLam_55, -⟩ := maxConditionCardCondition
  have hN := h.levelInProof_4
  obtain ⟨hCasesm_2, -, -, -, hexpImpl⟩ := h.normLeEval
  set K := levelInProof_6 S b J t Q
  have hParIdentity_2 : (100 : ℝ) ≤ Q := hN.starPosAddBoundLe
  have hQ1Impl : (1 : ℝ) ≤ Q := by linarith
  have hPowIdentity_494 : (0 : ℝ) < (Q : ℝ) ^ 60 := by positivity
  have elimInProof_170 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ hQ1Impl hi).trans h.hLe_6
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have hValueEqZero_15 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, levelInProof_6]
  have zeroLeCardDistinct : (K.k : ℝ) ≤ t := hValueEqZero_15 ▸ elimInProof_170 122 (by norm_num)
  have hk2Impl : 2 ≤ K.k := hN.nodes.1
  have hkInProof : 0 < K.k := by omega
  have hk1Impl : (1 : ℝ) ≤ K.k := by exact_mod_cast hkInProof
  have hJ1 : (1 : ℝ) ≤ J := hN.oneBound_6
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have hlam : t ^ b ≤ K.levelLam := by
    change t ^ b ≤ (S.lam : ℝ)
    rw [h.num.lam]
    exact Nat.le_ceil _
  have hE : K.logFinrank_3 60 = K.levelLam / (Q : ℝ) ^ 60 := rfl
  have h8Impl : 8 * (Q : ℝ) ^ 60 ≤ t := by
    have e : (Q : ℝ) ^ 61 = (Q : ℝ) ^ 60 * Q := by ring
    nlinarith [elimInProof_170 61 (by norm_num)]
  have hkeyImpl : 2 + √(12 * (K.ρ₀ : ℝ) + 8) ≤ K.logFinrank_3 60 :=
    hE ▸ addLeLam_3 h.factorialBound.hBBound_2 (one_le_pow₀ hQ1Impl) h8Impl hlam hρ
  have hErrBound : K.logFinrank_3 60 + 1 + K.levelLam * √(n / K.k) ≤ 2 * K.logFinrank_3 60 := by
    have hnk : (n : ℝ) * (4 * ((Q : ℝ) ^ 60) ^ 2) ≤ K.k := by
      have hn : (n : ℝ) ≤ Q := hN.addBoundPowPosLe_2
      have hPowIdentity_588 : (0 : ℝ) < (Q : ℝ) ^ 120 := by positivity
      rw [hValueEqZero_15, show ((Q : ℝ) ^ 60) ^ 2 = (Q : ℝ) ^ 120 by ring,
        show (Q : ℝ) ^ 122 = (Q : ℝ) ^ 120 * (Q * Q) by ring]
      nlinarith [mul_le_mul hn (by linarith : (4 : ℝ) ≤ Q) (by norm_num) (by linarith)]
    have htbImpl : t ≤ t ^ b := le_self_pow₀ ht1Impl (by have := h.factorialBound.hBBound_2; omega)
    have h2 : 2 * (Q : ℝ) ^ 60 ≤ K.levelLam := by linarith
    have := lamBound_36 hPowIdentity_494 (by positivity) hnk h2
    rw [hE]
    linarith
  intro σ _ _ Z z α γ a y hinImpl
  have hfin : A.IsFiniteStepGenerated y := hinImpl.rep.1.1
  obtain ⟨F⟩ := hDsimpZMod Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => -((v : ℕ) : ℤ) - 1) 0 hinImpl.hElimGt
    hinImpl.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_le]; constructor <;> omega) hkInProof hfin hinImpl.cardGt_2.1
  have hok : ∀ u : ℕ, F.NatAbsMinCondition ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    hinImpl.sum_le.trans ((elimInProof_170 28 (by norm_num)).trans (le_self_pow₀ ht1Impl (by norm_num)))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    TranslationMassTheory.castNonneg F S b C J t a _ _ _ ((u : ℤ), 1) h.num h.factorialBound h.nStrictBound hinImpl.ne hinImpl.hElimGt.1 hfin
      hinImpl.rep.2 hsum hinImpl.lamBound_6 ⟨hkInProof, zeroLeCardDistinct.trans (le_self_pow₀ ht1Impl (by norm_num))⟩
      (zeroLeCardDistinct.trans (le_self_pow₀ ht1Impl (by norm_num))) hρ hinImpl.cardGt_2.2 (hok u) (powBoundInProof_400 hJ1 hu)
  refine ⟨fun u => F.subringInProof_68 ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  · have hMatrixBound : z γ - z α ≤ -t ^ 2 := by
      have := hinImpl.completionIdentity
      change z γ + t ^ 2 ≤ z α at this
      linarith
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := expLePow_5 hCasesm_2 hJ1 hexpImpl zeroLeCardDistinct hMatrixBound
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have fib := onePointData F S ((u : ℤ), 1) hfin (hok u)
    have hFibreIdentity := hVarArithmeticIdentity S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast hkInProof.ne' : (K.k : ℝ≥0) ≠ 0)] at hFibreIdentity
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine primesCondition_5 S _ _ _ _ _ _ _ _ _ hFibreIdentity ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left hErrBound (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · obtain ⟨τ₀, inlInProof_57, hCasesm_4, hMon_2⟩ := stepsInProof F S hfin hk2Impl fun v => by omega
    have coeffInProof_52 : F.rootAckLog S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simpa               using (Real.exp_pos J).le)).1
    have hDepGtIdentity := hLam_55 S τ₀ (J ^ (3 / 2 : ℝ)) 1 inlInProof_57 one_pos fun s          => (hCasesm_4 s).trans coeffInProof_52
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ K.μ := by
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 :=
        le_trans (by linarith [h.factorialBound.hJBound]) (le_self_pow₀ hJ1                (by norm_num))
      change _ ≤ J ^ 6
      rw [div_one, show J ^ 6 = J ^ 2 * J ^ 4 by ring]
      nlinarith [sq_nonneg J]
    have hX : radius (F.subringInProof_68 (0, 1)).shiftByNegFirstMoment / K.k ≤ K.ρ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have := FromColsSubTheory.rBound_2 (onePointData F S (0, 1) hfin (hok 0)).2.1
      push_cast at this
      linarith
    refine hLam_56 S _ _ _ _ hDepGtIdentity hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hvImpl : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        have := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := hMon_2 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [hvImpl, NNReal.coe_natCast] at hs
      exact hs.trans (powLeMul_23 (Nat.one_le_cast.2 hm) hk1Impl hX                     (Nat.cast_nonneg _) hq hkeyImpl)

end NumFactorialBoundRootAckLevelData

end ExplicitBounds.PrimeLevels

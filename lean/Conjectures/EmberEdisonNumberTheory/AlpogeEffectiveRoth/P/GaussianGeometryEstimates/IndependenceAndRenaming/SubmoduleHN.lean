import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.StepConditionEvalIdentityLipschitz
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.AddIdentityNegAddRevEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.StepBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.HstTendstoCoeAtTop

open scoped NNReal
open Filter Topology
noncomputable section
namespace ExplicitBounds.PrimesStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction IsCompleteCAT0 ExplicitBounds.NegAddRevTheory

private theorem powLeMul_72 {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hN : 1 ≤ N) (cardInProof_126 : c ≤ N * r ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ r) (hb0Impl : 0 ≤ b)
    (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (hcmp : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) :
    d ^ 2 ≤ 2 * c := by
  have inlInr : 0 < N := by linarith
  have ht0Impl : 0 ≤ 1 / N := by positivity
  have hs : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one inlInr]; exact hN
  have hDl : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by rw [le_div_iff₀ hr]; nlinarith
    linarith
  have hMulEqSubNonneg : 0 ≤ N * r - c / r := by rw [sub_nonneg, div_le_iff₀ hr]; nlinarith
  have hD2Impl := pow_le_pow_left₀ hMulEqSubNonneg hDl 2
  have ha2Impl := pow_le_pow_left₀ ha0 ha 2
  have hb2 := pow_le_pow_left₀ hb0Impl hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2
      - 1 / N * (1 - 1 / N) * (N * r - c / r) ^ 2 =
        (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left ha2Impl hs
  have h2 := mul_le_mul_of_nonneg_left hb2 ht0Impl
  have h3 := mul_le_mul_of_nonneg_left hD2Impl (mul_nonneg ht0Impl hs)
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

private theorem mulLePow_26 {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) : W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  refine le_of_mul_le_mul_left ?_ hN
  have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
  rw [mul_add, mul_add, e]
  nlinarith [sq_nonneg (N * W - B)]

section PlaceImpl

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

private theorem subLeDist_10 (y : L2Filtration 𝔏) (n n' : v.T.toLatticeSystem.X) :
    |v.b y n - v.b y n'| ≤ radius y.shiftByNegFirstMoment * dist n n' :=
  (v.integralIdentityIdentity y y).2.2.1.subLeDist_11 n n'

private theorem distBound_93 (x Θ : L2Filtration 𝔏) : dist (v.isUnitIffEval (x ⊞₂ Θ)) (v.isUnitIffEval x) ≤ radius Θ.shiftByNegFirstMoment := by
  refine (v.integralIdentityIdentity _ _).1.trans_eq ?_
  rw [← addIdentityNegAddRevEq_2, dist_comm, distIdentity_4]

private theorem matrixBound_52 (x Θ T : L2Filtration 𝔏) :
    v.b T (v.isUnitIffEval x) + conePairing T.shiftByNegFirstMoment Θ.shiftByNegFirstMoment - radius T.shiftByNegFirstMoment * √(2 * (v.b Θ (v.isUnitIffEval x) - conePairing x.shiftByNegFirstMoment Θ.shiftByNegFirstMoment)) ≤
      v.b T (v.isUnitIffEval (x ⊞₂ Θ)) := by
  set r := radius Θ.shiftByNegFirstMoment with aevalCoeff_6
  set c := v.b Θ (v.isUnitIffEval x) - conePairing x.shiftByNegFirstMoment Θ.shiftByNegFirstMoment
  have hc : 0 ≤ c := by
    have := (v.matrixEqDist Θ x).1
    rw [matrixIdentity] at this
    linarith
  have hT0Impl : 0 ≤ radius T.shiftByNegFirstMoment := dist_nonneg
  have h01Impl := distBound_93 v x Θ
  have hCoeNatCast_3 := subLeDist_10 v T (v.isUnitIffEval (x ⊞₂ Θ)) (v.isUnitIffEval x)
  have hCoeNatCast := matrixLeMul T.shiftByNegFirstMoment Θ.shiftByNegFirstMoment
  rw [← aevalCoeff_6] at h01Impl hCoeNatCast
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at h01Impl hCoeNatCast
    rw [le_antisymm h01Impl dist_nonneg, mul_zero] at hCoeNatCast_3
    rw [mul_zero] at hCoeNatCast
    have := abs_le.1 hCoeNatCast_3
    have := abs_le.1 hCoeNatCast
    have : 0 ≤ radius T.shiftByNegFirstMoment * √(2 * c) := mul_nonneg hT0Impl (Real.sqrt_nonneg _)
    linarith
  set K := v.b T (v.isUnitIffEval x) - conePairing T.shiftByNegFirstMoment x.shiftByNegFirstMoment
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.isUnitIffEval x) + conePairing T.shiftByNegFirstMoment Θ.shiftByNegFirstMoment - radius T.shiftByNegFirstMoment * √(2 * c) - K / N ≤ v.b T (v.isUnitIffEval (x ⊞₂ Θ)) := by
    intro N hN cardInProof_126
    have inlInr : (0 : ℝ) < N := by linarith
    set p₀ := v.isUnitIffEval x
    set p₁ := v.isUnitIffEval (x ⊞₂ Θ)
    set filterIdentity := v.isUnitIffEval (x ⊞₂ (N : ℝ≥0) • Θ)
    have hCoeNatCast_2 : (x ⊞₂ (N : ℝ≥0) • Θ).shiftByNegFirstMoment = x.shiftByNegFirstMoment ⊞₂ (N : ℝ≥0) • Θ.shiftByNegFirstMoment := by
      rw [← addIdentityNegAddRevEq_2, L2Filtration.eqOrNeFieldSimpEq]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one inlInr]; exact hN⟩
    set m := geodesicPoint p₀ filterIdentity (1 / N)
    have hLogEqBy_13 : dist p₁ filterIdentity ≤ (N - 1) * r := by
      refine (v.integralIdentityIdentity _ _).1.trans ?_
      rw [hCoeNatCast_2, ← addIdentityNegAddRevEq_2]
      refine (distBound _ _ _ _).trans ?_
      have mvPolynomialEqLam : dist Θ.shiftByNegFirstMoment ((N : ℝ≥0) • Θ.shiftByNegFirstMoment) = radius Θ.shiftByNegFirstMoment * ((N : ℝ) - 1) := by
        have h := mulCommMatrixGe Θ.shiftByNegFirstMoment 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, mvPolynomialEqLam, mul_comm]
    have hSqrtEqBy : conePairing Θ.shiftByNegFirstMoment x.shiftByNegFirstMoment + N * r ^ 2 ≤ v.b Θ filterIdentity := by
      refine le_trans ?_ (v.matrixEqDist Θ _).1
      rw [hCoeNatCast_2]
      refine le_trans ?_ (matrixBound _ _ _)
      rw [matrixIdentity_2, matrixEqPow, NNReal.coe_natCast]
    have hLtOfLeOfLtIdentity_2 : N * r ^ 2 - c ≤ r * dist p₀ filterIdentity := by
      have := abs_le.1 (subLeDist_10 v Θ filterIdentity p₀)
      rw [matrixIdentity] at hSqrtEqBy
      rw [dist_comm]
      linarith
    have hm : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le <|
      powLeMul_72 hr hc hN cardInProof_126 dist_nonneg h01Impl dist_nonneg hLogEqBy_13 hLtOfLeOfLtIdentity_2
        (dist_sq_geodesicPoint_le p₀ filterIdentity p₁ ht)
    have matrixInProof_170 := v.distSubZero T p₀ filterIdentity (1 / N) ht
    have hadmImpl : conePairing T.shiftByNegFirstMoment x.shiftByNegFirstMoment + N * conePairing T.shiftByNegFirstMoment Θ.shiftByNegFirstMoment ≤ v.b T filterIdentity := by
      refine le_trans ?_ (v.matrixEqDist T _).1
      rw [hCoeNatCast_2]
      refine le_trans ?_ (matrixBound _ _ _)
      rw [matrixIdentity_2, NNReal.coe_natCast]
    have hlip := abs_le.1 (subLeDist_10 v T m p₁)
    have hMulLeT : radius T.shiftByNegFirstMoment * dist m p₁ ≤ radius T.shiftByNegFirstMoment * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm hT0Impl
    have hMulLeMulOfNonnegLeftIdentity_14 := mul_le_mul_of_nonneg_left hadmImpl ht.1
    have e1 : 1 / N * (conePairing T.shiftByNegFirstMoment x.shiftByNegFirstMoment + N * conePairing T.shiftByNegFirstMoment Θ.shiftByNegFirstMoment) =
        conePairing T.shiftByNegFirstMoment x.shiftByNegFirstMoment / N + conePairing T.shiftByNegFirstMoment Θ.shiftByNegFirstMoment := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - conePairing T.shiftByNegFirstMoment x.shiftByNegFirstMoment / N := by simp only [K]; ring
    rw [e1] at hMulLeMulOfNonnegLeftIdentity_14
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ ↦ v.b T (v.isUnitIffEval x) + conePairing T.shiftByNegFirstMoment Θ.shiftByNegFirstMoment - radius T.shiftByNegFirstMoment * √(2 * c) - K / N)
      atTop (𝓝 (v.b T (v.isUnitIffEval x) + conePairing T.shiftByNegFirstMoment Θ.shiftByNegFirstMoment - radius T.shiftByNegFirstMoment * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN ↦ ?_⟩
  have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  refine bound N (by linarith [le_max_left 1 (c / r ^ 2)]) ?_
  have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans hN')
  rwa [div_le_iff₀ (by positivity)] at h

end PlaceImpl

theorem matrixBound_148 : PrimesMatrixCondition_12 := fun A q x Θ T ↦ matrixBound_52 (A.pl q) x Θ T

theorem submoduleHN_4 : PrimesSupportMonomialCondition_8 := by
  intro A d q w Θ R N m submoduleInProof_37 hMvPolynomialIdentity_24 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).integralIdentity ((A.pl q).isUnitIffEval (m • w)) = 0 :=
    ((A.pl q).integralIdentityIdentity (m • w) (m • w)).2.1
  have toSubmoduleInProof_3 : StepLogCondition ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) :=
    supportMonomialIff.2 (by simpa using hw.smul N)
  have mΘ : StepLogCondition Θ 1 ((N * R : ℕ) : ℝ) :=
    (supportMonomialIff.2 hΘ).lowNegLeNeg (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.scalarColumnImageBound_3 one_pos (submoduleInProof_37.smul _) hMvPolynomialIdentity_24 toSubmoduleInProof_3 mΘ q _ hvol
  have h1 := ((A.pl q).matrixEqDist ((N : ℝ≥0) • w) (m • w)).1
  rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, matrixIdentity_9, matrixEqPow] at h1
  have h2 := (abs_le.1 ((A.pl q).distBound_13 ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).isUnitIffEval (m • w)))).2
  rw [(A.pl q).distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3] at h2
  have h3 := (A.pl q).natAbsEqMul m 0 Θ ((A.pl q).isUnitIffEval (m • w))
  rw [L2Filtration.natAbsEqX] at h3
  have hsq := powEqMatrix ((N : ℝ≥0) • w.shiftByNegFirstMoment) Θ.shiftByNegFirstMoment
  rw [← L2Filtration.eqOrNeFieldSimpEq, addIdentityNegAddRevEq_2, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3, matrixIdentity_4] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hMatrixIdentity_28 := mulLePow_26 (W := radius w.shiftByNegFirstMoment) (B := radius ((N : ℝ≥0) • w ⊞₂ Θ).shiftByNegFirstMoment)
    (I := conePairing w.shiftByNegFirstMoment Θ.shiftByNegFirstMoment) (T := radius Θ.shiftByNegFirstMoment) hN' hsq
  unfold matrixSupportMonomial
  rw [h3, L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, matrixIdentity_9]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).isUnitIffEval (m • w)) ≤ A.scalarColumnImage q ((N : ℝ≥0) • w) Θ
      + m * radius w.shiftByNegFirstMoment * radius ((N : ℝ≥0) • w ⊞₂ Θ).shiftByNegFirstMoment - N * m * radius w.shiftByNegFirstMoment ^ 2 := by
    nlinarith
  have hm2Impl := mul_le_mul_of_nonneg_left hMatrixIdentity_28 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * radius Θ.shiftByNegFirstMoment ^ 2 / (2 * N)) = m * m * (radius Θ.shiftByNegFirstMoment ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end ExplicitBounds.PrimesStepTheory

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleSubringCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.LatticeSystem

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.TranslationMassTheory

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ExplicitBounds.SubalgebraDifferentiableOnCondition

def SubmodulePrimesCondition_6 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_63} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ}
        (S : RootAckPrimesLogSizesData d n),
    A.IsFiniteStepGenerated y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.rootAckLog S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.subringInProof_68 (0, 1)))
            ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.subringInProof_68 ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (radius (F.subringInProof_68 (0, 1)).shiftByNegFirstMoment / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

private theorem distLePow_59 {L : Type} [CompleteRankLattice L] (v : GeometryPlace L) (x₀ x₁ z : L2Filtration L)
    (m : ℝ≥0) (X c : ℝ) (hValuationIdentity_3 : radius x₀.shiftByNegFirstMoment = X) (hX₁ : radius x₁.shiftByNegFirstMoment = X) (hz : dist z x₀ ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x₁ (v.isUnitIffEval (m • z))) :
    dist (v.isUnitIffEval (m • x₀)) (v.isUnitIffEval (m • x₁)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have hX : 0 ≤ X := hValuationIdentity_3 ▸ valueNonneg _
  have hm : (0 : ℝ) ≤ m := m.2
  have isOpenMemTarget : dist (v.isUnitIffEval (m • x₀)) (v.isUnitIffEval (m • z)) ≤ 2 * m := by
    refine (v.integralIdentityIdentity _ _).1.trans ?_
    rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.distIdentity]
    have h : dist x₀.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ 2 :=
      (L2Filtration.distBound_2 v.totalRank_eq_one x₀ z).trans ((dist_comm x₀ z).le.trans hz)
    nlinarith
  have e₀ : dist (v.isUnitIffEval (m • x₀)) L2Point.o = m * X := by
    rw [v.distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, hValuationIdentity_3]
  have ho : dist (v.isUnitIffEval (m • z)) L2Point.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x₀)) L2Point.o,
      dist_comm (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x₀))]
  have limUnderAtTop := (v.matrixEqDist (m • x₁) (m • z)).2 _ (v.integralIdentityIdentity (m • z) (m • z)).2.1
  have bs : v.b (m • x₁) (v.isUnitIffEval (m • z)) = m * v.b x₁ (v.isUnitIffEval (m • z)) := by
    simpa [L2Filtration.natAbsEqX] using v.natAbsEqMul m 0 x₁ (v.isUnitIffEval (m • z))
  rw [bs, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, hX₁] at limUnderAtTop
  have sq : dist (v.isUnitIffEval (m • z)) L2Point.o ^ 2 ≤ (m * (X + 2)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ho 2
  have key : dist (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x₁)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb hm]
  linarith [dist_triangle (v.isUnitIffEval (m • x₀)) (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x₁))]

theorem kposAdm : SubmodulePrimesCondition_6 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have adm : ∀ u : ℤ, 0 ≤ u → F.NatAbsMinCondition (u, 1) := fun u hu =>
    ⟨isCoprime_one_right, one_ne_zero, fun v h => by have := hN v; rw [mul_one] at h; omega⟩
  have hAdmIdentity := submoduleCondition_14 F (0, 1) (adm 0 le_rfl)
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.finrankFinrankPos_2.stepBoundInProof_2 F.dataExtIff (by simpa [atTopElim] using hAdmIdentity)
  have hCardLeR : F.dataExtIff.sumR = k * ρ := by simp [BinaryForms.Data.sumR, F.arrIdentityIdentity]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.dataExtIff.z v) = d.D y := fun v => by
      rw [F.hTranslationIdentity]; exact d.actNatAbsEq _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR,
      F.diteEqLeftConstEq, SubmoduleTranslationSubgroupEquiv.rootAckLog]
    push_cast
    ring
  dsimp only
  obtain ⟨hStepSubDistinct, revInProof_3, -, -⟩ := submoduleConditionSupportMonomial F S (0, 1) hy (adm 0 le_rfl)
  obtain ⟨z, subringInProof_8, -, totalDegreeEqElim, isIntegralInProof⟩ := TransIsBigOCeilLtAddOneTheory.existsAlgebraMapRange d hStepSubDistinct ((k : ℝ≥0)⁻¹)
  have hSupportMonomialEqBy : BinaryForms.IsIntegerStepWithin z (ρ + 1) := by
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    have h := isIntegralInProof _ revInProof_3
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne')
    (by simpa [atTopElim] using submoduleCondition_14 F _ (adm u u.cast_nonneg)) subringInProof_8 hSupportMonomialEqBy
  have addBound_2 := BinaryForms.addBound_2 A.mass F.dataExtIff.toData hk 1 (by simp) (by simpa [atTopElim] using hAdmIdentity) k (by simp)
    (by positivity) z (ρ + 1) hSupportMonomialEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    neg_zero, NNReal.coe_natCast] at addBound_2
  have short := L2Filtration.distBound_2 (A.pl ℓ).totalRank_eq_one z ((k : ℝ≥0)⁻¹ • F.subringInProof_68 (0, 1))
  rw [L2Filtration.eqOrNeFieldSimpEq] at short
  have e₀ : F.subringInProof_68 (0, 1) = F.dataExtIff.ringHomBound (0, 1) := by
    simp only [SubmoduleTranslationSubgroupEquiv.subringInProof_68, atTopElim, Int.cast_zero, Int.cast_one]
  have e₁ : F.subringInProof_68 ((u : ℤ), 1) = F.dataExtIff.ringHomBound (((u : ℤ) : ℚ), 1) := by
    simp only [SubmoduleTranslationSubgroupEquiv.subringInProof_68, atTopElim, Int.cast_one]
  rw [← e₀] at addBound_2
  set X := radius (F.subringInProof_68 (0, 1)).shiftByNegFirstMoment with hX
  have hValuationIdentity_3 : 0 ≤ X := valueNonneg _
  clear_value X
  have hQ : X ^ 2 / k - 2 * X ≤
      (F.dataExtIff.h A.mass).matrixLimUnder 1 z (ρ + 1) - z.firstMoment * ∑ v, (F.dataExtIff.z v).firstMoment := by
    nlinarith [addBound_2, mul_le_mul_of_nonneg_right (short.trans totalDegreeEqElim) hValuationIdentity_3]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((X / k) ^ 2 - 2 * (X / k)) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤
      (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.subringInProof_68 ((u : ℤ), 1)) ((A.pl ℓ).isUnitIffEval (m • z)) := by
    have h := (A.pl ℓ).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (F.subringInProof_68 ((u : ℤ), 1)) ((A.pl ℓ).isUnitIffEval (m • z))
    rw [L2Filtration.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e₁]
    rw [← mm] at G
    have hG := (sub_le_sub_right (mul_le_mul_of_nonneg_left hQ m.coe_nonneg)
      (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le))
    field_simp
  have hZModIdentity_21 : radius ((k : ℝ≥0)⁻¹ • F.subringInProof_68 (0, 1)).shiftByNegFirstMoment = X / k := by
    rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, ← hX, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX₁ : radius ((k : ℝ≥0)⁻¹ • F.subringInProof_68 ((u : ℤ), 1)).shiftByNegFirstMoment = X / k := by
    rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3,
      hsSubring F _ _ (adm u u.cast_nonneg) (adm 0 le_rfl), ← hX,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (distLePow_59 (A.pl ℓ) _ _ z m _ _ hZModIdentity_21 hX₁ totalDegreeEqElim hb).trans (le_of_eq ?_)
  congr 2
  ring

end ExplicitBounds.TranslationMassTheory

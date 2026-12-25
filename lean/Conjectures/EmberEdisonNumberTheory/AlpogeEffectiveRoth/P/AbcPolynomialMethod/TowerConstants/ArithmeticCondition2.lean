import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.SubmoduleRelativeInequalityAt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.PowBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.DegLog3

noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits E E.WidthExponentTheory

theorem maxIdentity_39 (scale : LogArithmeticCondition) (hL : LogCardCondition_4) {T : FinDecDepRulesData} {maxIdentity : T.V → ℝ}
    {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m Q₀ : ℕ} {J : ℝ} (hyp : AtomRulesTheory.OrderReductionHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k)
    (hJImpl : arithmeticInProof_7 T.n m ≤ J) (inrInProof_38 : (100 * m ^ 3) ^ 12 ≤ Q₀) : PrimeNeZeroCondition_39 T maxIdentity s m Q₀ J := by
  obtain ⟨finsuppAntidiagIffDegree⟩ := G.nonempty_binaryGaussianModel
  obtain ⟨A⟩ := nonempty_arithmeticGaussianGeometry_of_binaryModel finsuppAntidiagIffDegree
  obtain ⟨d⟩ := nonempty_arakelovDegree A
  obtain ⟨-, n0, hQ, hMulLeQ⟩ := ExplicitBounds.PrimeLevels.powBoundInProof_74 hyp
  have expIdentity : 10 ^ 6 * (ExplicitBounds.maxInProof_18 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ hMulLeQ
    have h₁ : ExplicitBounds.maxInProof_18 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold ExplicitBounds.maxInProof_18; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (ExplicitBounds.maxInProof_18 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, elimInProof_170, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [arithmeticInProof_7, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) hJImpl)
  have hT : 10 ^ 6 * ((ExplicitBounds.maxInProof_18 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ elimInProof_170
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 expIdentity)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := ExplicitBounds.PrimeLevels.insertRangeLePow (containsSpecialLinearMax hT hK (logLeT_2 n0 hT hK depth)) hQ hMulLeQ elimInProof_170
  obtain ⟨S, num, factorialBound, sizes⟩ := hL d (ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.degLog_2 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact preTol ⟨num, factorialBound, hQ, n0, hMulLeQ, elimInProof_170, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans hJImpl) inrInProof_38

theorem arithmeticCondition_19 : ArithmeticCondition_125 := fun scale hL T _ _ m _ hyp hl hJImpl =>
  have hQ := (ExplicitBounds.PrimeLevels.powBoundInProof_74 hyp).2.2.1
  maxIdentity_39 scale @hL hyp hl hJImpl
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow (by unfold maxInProof_5; omega) _))

end Arithmetic.AbcPolynomialMethod

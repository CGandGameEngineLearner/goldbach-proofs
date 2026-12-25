import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ExplicitBoundsCondition

namespace ExplicitBounds.DepSmallCondition

theorem arithmeticNonneg_3 (T : Arithmetic.FinDecDepRulesData) (Q : ℕ) (J : ℝ) (q : ℕ)
    (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (hT : T.ArithmeticBoundConditionCondition) (hJImpl : 0 < J)
    (hV : Arithmetic.E.AdmLogSmallRulesData T Q J q y e) (r : Arithmetic.SubmoduleAtomRulesData T.ι T.V) (hr : r ∈ T.rules)
    (f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V) (hf : f ∈ r.pl) :
    0 ≤ Arithmetic.intLogHeight (y r.z f.ϖ) / J ∧ Arithmetic.intLogHeight (y r.z f.ϖ) / J ≤ 1 := by
  have hlpImpl : 0 ≤ Arithmetic.intLogHeight (y r.z f.ϖ) := Real.log_nonneg (le_max_left _ _)
  have hOverBound := ((hV.mvPolynomialIffValuation r hr).1 f hf).2.2
  have hτ := (hT.tau f.ϖ).2
  have hk : (0 : ℝ) ≤ 1 / T.k := by positivity
  refine ⟨div_nonneg hlpImpl hJImpl.le, (div_le_one hJImpl).2 ?_⟩
  nlinarith

end ExplicitBounds.DepSmallCondition

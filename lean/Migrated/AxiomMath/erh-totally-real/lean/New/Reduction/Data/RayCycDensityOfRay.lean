import New.Reduction.Zeros.RayCycDensityEq
import New.Reduction.Data.SplitTentEqIdealSum
import New.Reduction.Data.RayCyclotomicDegreeOne

/-!
# The density of the ray-cyclotomic count is the reciprocal of the relative degree

For a totally complex Galois number field `B`, a ray modulus `q` and a cyclotomic level `M`, let
`J = H_q(μ_M)` with `H_q = localRayFixedField B q`. Then
`rayCycDensity B _ M · [J : ℚ] = [B : ℚ]`.
The density is defined by counting principal pairs of characters; the identity with the field
degree follows from two asymptotic formulas for the same sum
(`rayCycDensity_mul_finrank_eq`), the identification of the split-prime tent sum of `J` with the
ideal-theoretic sum over `B` (`levelSplitTent_eq_t14SplitPrimeIdealSum`) and the fact that one
unramified prime of degree one of `J` over `p` forces `p` to split completely
(`splitsCompletely_rayCyclotomic_of_exists_degree_one`).
-/

noncomputable section

open Real Set Filter NumberField Finset Topology
open scoped Classical

namespace New

/-- The modulus `q 𝓞_B` is nonzero. -/
lemma span_natCast_ne_bot (B : Type) [Field B] [NumberField B] (q : ℕ) [NeZero q] :
    Ideal.span {((q : ℕ) : 𝓞 B)} ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact Nat.cast_ne_zero.mpr (NeZero.ne q)

/-- **The density of the ray-cyclotomic count is the reciprocal of the relative degree.** -/
theorem rayCycDensity_mul_finrank_rayCyclotomic (B : Type) [Field B] [NumberField B]
    [IsGalois ℚ B] [IsTotallyComplex B] [Algebra B Ω] (q : ℕ) [NeZero q] (M : ℕ) [NeZero M] :
    rayCycDensity B (span_natCast_ne_bot B q) M *
        (Module.finrank ℚ (CyclotomicField M (localRayFixedField B q)) : ℝ) =
      (Module.finrank ℚ B : ℝ) := by
  refine rayCycDensity_mul_finrank_eq B (span_natCast_ne_bot B q) M
    (CyclotomicField M (localRayFixedField B q)) (q * M) ?_ ?_
  · intro p hp hlt h
    have hq1 : 1 ≤ q := NeZero.one_le
    have hM1 : 1 ≤ M := NeZero.one_le
    have hpq : ¬ p ∣ q := fun hd ↦ by
      have := Nat.le_of_dvd hq1 hd
      nlinarith
    have hpM : ¬ p ∣ M := fun hd ↦ by
      have := Nat.le_of_dvd hM1 hd
      nlinarith
    exact splitsCompletely_rayCyclotomic_of_exists_degree_one B q M hp hpq hpM h
  · have h1 : ∀ᶠ V : ℝ in atTop, (q : ℝ) ≤ Real.exp V :=
      Real.tendsto_exp_atTop.eventually_ge_atTop _
    have h2 : ∀ᶠ V : ℝ in atTop, (M : ℝ) ≤ Real.exp V :=
      Real.tendsto_exp_atTop.eventually_ge_atTop _
    have h3 : ∀ᶠ V : ℝ in atTop, ((NumberField.discr B).natAbs : ℝ) ≤ Real.exp V :=
      Real.tendsto_exp_atTop.eventually_ge_atTop _
    filter_upwards [h1, h2, h3] with V hq hM hd
    exact levelSplitTent_eq_t14SplitPrimeIdealSum B q M hq hM hd (span_natCast_ne_bot B q)

end New

end

import New.Derivatives.Sharpness.H1PrimeSum
import New.Derivatives.Field.FrobeniusPatternAverage

/-!
# Unconditional all-prime inertia-averaged exit fraction (`IsExitWeight P P.exitFraction`)

The core Frobenius-coset and inertia-averaged exit fraction definitions (`decompSubgroup`,
`inertiaSubgroup`, `frobCoset`, `frobCoset_inter_fixing_card`, `frobCoset_eq_of_placeOfEmb_maxReal_eq`,
`exitFractionAt`, `exitFraction`, and `avgOverPrimesAbove_exitFractionAt_mul`) now live upstream in
`New.Derivatives.Field.FrobeniusPatternAverage`, unifying `P.frobPartnerWeight := P.exitFractionAt`
across all primes (including `p ∣ discr k`). This module attaches `New.Data.IsExitWeight P P.exitFraction`
and the prime-sum bound for `H1PrimeSum.lean` / `H1FromCharts.lean`.
-/

noncomputable section

namespace New.Data

open NumberField Finset

variable {kBase : Type} [Field kBase] [NumberField kBase] [IsTotallyReal kBase]

/-- **Unconditional all-prime exit weight (`IsExitWeight P P.exitFraction`):**
the inertia-averaged Frobenius exit fraction `P.exitFraction` satisfies `New.Data.IsExitWeight`
at EVERY rational prime `p` (including `p ∣ discr kBase`, `p = 2`, and `p = P.d`)! -/
theorem isExitWeight_exitFraction (P : Parameters kBase) :
    IsExitWeight P P.exitFraction := by
  refine ⟨P.exitFraction_nonneg, fun p e G _ ↦ ?_⟩
  rw [P.avgOverPrimesAbove_frobPartnerWeight_mul p e P.basePlace G]
  exact P.avgOverPrimesAbove_exitFractionAt_mul p e P.basePlace G

/-- Direct unconditional prime-sum bound for `D.exitSum P.exitFraction`, requiring ZERO external
`IsExitWeight` hypothesis. -/
theorem two_mul_sum_avg_exitSum_exitFraction_le {P : Parameters kBase} (D : Data P)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    2 * ∑ p ∈ T, avgOverPrimesAbove (galoisClosureC P.F) p (D.exitSum P.exitFraction) *
        Real.log (p : ℝ) ≤
      ∑ τ : P.Φ D.towerExp, D.primeSum (D.weight τ) τ :=
  D.two_mul_sum_avg_exitSum_le (isExitWeight_exitFraction P) T hT

end New.Data

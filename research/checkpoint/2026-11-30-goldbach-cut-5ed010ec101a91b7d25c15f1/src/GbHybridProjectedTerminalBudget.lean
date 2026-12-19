import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace GoldbachHybridProjectedTerminalBudget

noncomputable def poissonPrefactorExponent (k y j x c η : ℝ) : ℝ :=
  k - 2 * y + j + (x - c) / 6 + η

noncomputable def sixthRootRadiusExponent (σ y j t c : ℝ) : ℝ :=
  ((1 + σ) * (y - j) - (t + c)) / 6

noncomputable def projectedDetectorOffset (ε p w v s u : ℝ) : ℝ :=
  p + (s + (w + v)) * ε + (1 + 2 * ε) * (w + v) - 2 * u

/-- At the unit-mask terminal frequency, these are the first and last
exponents in the damped projected envelope, with all auxiliary losses set
to zero. Balancing the averaging radius cannot bring both below this value. -/
theorem optimistic_unit_terminal_minimax (k σ : ℝ) :
    1 + 5 * k / 42 ≤ max ((5 * k + 1 + 5 * σ) / 6) ((8 - k - 2 * σ) / 6) := by
  by_cases h : σ ≤ 1 - 6 * k / 7
  · exact (show 1 + 5 * k / 42 ≤ (8 - k - 2 * σ) / 6 by linarith only [h]).trans (le_max_right _ _)
  · exact (show 1 + 5 * k / 42 ≤ (5 * k + 1 + 5 * σ) / 6 by linarith only [lt_of_not_ge h]).trans
      (le_max_left _ _)

theorem optimistic_unit_terminal_exceeds_hybrid_target (σ : ℝ) :
    (11 / 10 : ℝ) <
      max ((5 * (2803 / 3000) + 1 + 5 * σ) / 6) ((8 - (2803 / 3000) - 2 * σ) / 6) := by
  exact (show (11 / 10 : ℝ) < 1 + 5 * (2803 / 3000) / 42 by norm_num).trans_le
    (optimistic_unit_terminal_minimax (2803 / 3000) σ)

set_option maxHeartbeats 1200000 in
/-- A retuning of the sixth-root averaging exponent gives a power margin for
the first three components of the projected detector throughout the
hybrid critical range with a moderate secondary divisor. The fourth
component also fits outside the last 9/100 of the logarithmic dual range. -/
theorem critical_projected_exponents {k y r ν j x c t w η : ℝ}
    (hr : 0 ≤ r) (hν : 0 ≤ ν)
    (hrow : k + 3 * r / 2 ≤ 2803 / 3000) (hcol : y + ν + r ≤ 1)
    (hcritical : 137 / 125 ≤ k / 6 + y + r)
    (hj : 0 ≤ j) (hj' : j ≤ 3 / 100)
    (hx : x ≤ 2 * y - k + 1 / 1000) (hcx : c ≤ x)
    (ht : t ≤ 2 * ν + 1 / 500) (hw : w ≤ 1 / 100000) (hη : η ≤ 1 / 1000) :
    let σ : ℝ := 9 / 50
    let ε : ℝ := 1 / 1000000
    let v := y - j
    let s := t + c
    let p := poissonPrefactorExponent k y j x c η
    let u := sixthRootRadiusExponent σ y j t c
    let e := projectedDetectorOffset ε p w v s u
    let B : ℝ := 1 - r + 1999 / 20000
    p + (2 + σ + ε) * v - u ≤ B ∧
      e + s ≤ B ∧ e + s / 6 + (w + v) ≤ B ∧
      e + 5 * s / 6 + (w + v) / 3 - 9 / 100 ≤ B ∧
      (c ≤ 2 * y - k - 9 / 100 → e + 5 * s / 6 + (w + v) / 3 ≤ B) := by
  intro σ ε v s p u e B
  have hkMin : 72 / 125 ≤ k := by linarith only [hcritical, hcol, hν]
  have hνMax : ν ≤ k / 6 - 12 / 125 := by linarith only [hcritical, hcol]
  have hyMax : y ≤ 1 := by linarith only [hcol, hr, hν]
  have hkMax : k ≤ 2803 / 3000 := by linarith only [hrow, hr]
  have hνTop : ν ≤ 3 / 50 := by linarith only [hνMax, hkMax]
  have hTiny : (s + 3 * (w + v)) * ε ≤ 1 / 100000 := by
    dsimp only [s, v, ε]
    linarith only [ht, hνTop, hcx, hx, hkMin, hw, hj, hyMax]
  have hFirstTiny : ε * v ≤ 1 / 1000000 := by
    dsimp only [ε, v]
    linarith only [hj, hyMax]
  constructor
  · dsimp only [p, u, v, σ, ε, B, poissonPrefactorExponent, sixthRootRadiusExponent] at *
    linarith only [hrow, hcol, hr, hνTop, hj, hx, ht, hη]
  constructor
  · dsimp only [p, u, v, s, e, σ, ε, B, poissonPrefactorExponent, sixthRootRadiusExponent,
      projectedDetectorOffset] at *
    linarith only [hTiny, hkMin, hνMax, hcol, hr, hj', hx, hcx, ht, hw, hη]
  constructor
  · dsimp only [p, u, v, s, e, σ, ε, B, poissonPrefactorExponent, sixthRootRadiusExponent,
      projectedDetectorOffset] at *
    linarith only [hTiny, hrow, hcol, hνMax, hr, hj, hx, hcx, ht, hw, hη]
  constructor
  · dsimp only [p, u, v, s, e, σ, ε, B, poissonPrefactorExponent, sixthRootRadiusExponent,
      projectedDetectorOffset] at *
    linarith only [hTiny, hkMax, hνMax, hcol, hr, hj', hx, hcx, ht, hw, hη]
  · intro hTerminal
    dsimp only [p, u, v, s, e, σ, ε, B, poissonPrefactorExponent, sixthRootRadiusExponent,
      projectedDetectorOffset] at *
    linarith only [hTiny, hkMax, hνMax, hcol, hr, hj', hx, hTerminal, ht, hw, hη]

theorem unit_terminal_fourth_saving_needed {σ γ : ℝ}
    (hProbe : (5 * (2803 / 3000 : ℝ) + 1 + 5 * σ) / 6 ≤ 11 / 10)
    (hMixed : (8 - (2803 / 3000 : ℝ) - 2 * σ) / 6 - γ ≤ 11 / 10) :
    (283 / 18000 : ℝ) ≤ γ := by
  linarith only [hProbe, hMixed]

#print axioms optimistic_unit_terminal_exceeds_hybrid_target
#print axioms unit_terminal_fourth_saving_needed
#print axioms critical_projected_exponents

end GoldbachHybridProjectedTerminalBudget


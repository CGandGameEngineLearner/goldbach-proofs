import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace GoldbachRelaxedPoissonScales

set_option maxHeartbeats 1000000 in
/-- The main probe retains its true shifted-radius restriction. The three
remainder terms use the physical sixth-free row radius c. All four powers
fit at the end of the projected frequency range. -/
theorem relaxed_moderate_inverse_common_exponents {k y r ν g e d x c t w η : ℝ}
    (hr : 0 ≤ r) (hν : 0 ≤ ν) (hν' : ν ≤ 7 / 100)
    (hrow : k + 2 * r ≤ 991 / 1000) (hk : 7 / 8 ≤ k)
    (hcol : y + g + ν + r ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 3 / 100) (he : 0 ≤ e) (heg : e ≤ g)
    (hd : 0 ≤ d) (hd' : d ≤ 13 / 200)
    (hx : x ≤ 2 * y - k + e + 1 / 500) (hcx : c ≤ x)
    (ht : t ≤ 2 * ν + 2 * g + 1 / 4000) (hw : w ≤ 1 / 100000)
    (hη : η ≤ 7 / 2000) :
    let σ : ℝ := 9 / 50
    let ε : ℝ := 1 / 1000000
    let v := y - d
    let ell := w + v
    let p := k - e - 2 * y - g + (x - c) / 6 + d + η
    let u := ((1 + σ) * v - (t + c)) / 6
    let q := p + (c + 3 * ell) * ε + ell - 2 * u
    let B : ℝ := 1 - r + 2999 / 20000 - g
    p + (2 + σ + ε) * v - u ≤ B ∧
      q + c ≤ B ∧ q + c / 6 + ell ≤ B ∧ q + 5 * c / 6 + ell / 3 ≤ B := by
  intro σ ε v ell p u q B
  have hTiny : (c + 3 * ell) * ε ≤ 1 / 100000 := by
    dsimp only [ell, v, ε]
    linarith only [hcol, hg, hν, hr, hx, hcx, hk, heg, hw, hd]
  have hProbeTiny : ε * v ≤ 1 / 1000000 := by
    dsimp only [ε, v]
    linarith only [hcol, hg, hν, hr, hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [p, u, v, σ, ε, B] at *
    linarith only [hProbeTiny, hrow, hr, hcol, hg, hg', he, hν, hν', hx, ht, hd, hη]
  · dsimp only [p, u, v, ell, q, σ, ε, B] at *
    linarith only [hTiny, hk, hr, hcol, hg, hg', he, heg, hν, hx, hcx, ht, hw, hd', hη]
  · dsimp only [p, u, v, ell, q, σ, ε, B] at *
    linarith only [hTiny, hrow, hr, hcol, hg, hg', he, hν, hν', hx, hcx, ht, hw, hd, hη]
  · dsimp only [p, u, v, ell, q, σ, ε, B] at *
    linarith only [hTiny, hk, hr, hcol, hg, hg', he, heg, hν, hx, hcx, ht, hw, hd', hη]

theorem relaxed_broad_inverse_common_exponents {k y r ν g e d x c w η : ℝ}
    (hr : 0 ≤ r) (hν : 0 ≤ ν) (hrow : k + 2 * r ≤ 991 / 1000) (hk : 0 ≤ k)
    (hcol : y + g + ν + r ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 3 / 100) (he : 0 ≤ e) (heg : e ≤ g)
    (hd : 8 / 125 ≤ d) (hx : x ≤ 2 * y - k + e + 1 / 500) (hcx : c ≤ x)
    (hw : w ≤ 1 / 100000) (hη : η ≤ 7 / 2000) :
    let ell := w + y - d
    let p := k - e - 2 * y - g + (x - c) / 6 + d + η
    let q := p + (c + ell) / 1000000 + ell
    let B : ℝ := 1 - r + 2999 / 20000 - g
    q + c ≤ B ∧ q + c / 6 + ell ≤ B ∧ q + 5 * c / 6 + ell / 3 ≤ B := by
  intro ell p q B
  have hTiny : (c + ell) / 1000000 ≤ 1 / 100000 := by
    dsimp only [ell]
    linarith only [hcol, hg, hν, hr, hx, hcx, hk, heg, hw, hd]
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [p, ell, q, B] at *
  · linarith only [hTiny, hcol, hg, hν, hx, hcx, hw, hη]
  · linarith only [hTiny, hrow, hr, hcol, hg, hg', he, hν, hx, hw, hd, hη]
  · linarith only [hTiny, hrow, hr, hcol, hg, hg', he, hν, hx, hcx, hw, hd, hη]


#print axioms relaxed_moderate_inverse_common_exponents
#print axioms relaxed_broad_inverse_common_exponents

end GoldbachRelaxedPoissonScales


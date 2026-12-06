import GbFarPoissonScale
import GbRelaxedInverseCommonExponents

namespace GoldbachRelaxedPoissonScales

open GoldbachDampedMovingL2Scale GoldbachFarPoissonScale GoldbachSexticDirectDetector

theorem relaxed_moderate_inverse_common_power {Z k y r ν g e d x c t w s δ : ℝ}
    (hZ : 1 ≤ Z) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hν' : ν ≤ 7 / 100)
    (hrow : k + 2 * r ≤ 991 / 1000) (hk : 7 / 8 ≤ k)
    (hcol : y + g + ν + r ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 3 / 100) (he : 0 ≤ e) (heg : e ≤ g)
    (hd : 0 ≤ d) (hd' : d ≤ 13 / 200)
    (hx : x ≤ 2 * y - k + e + 1 / 500) (hcx : c ≤ x)
    (ht : t ≤ 2 * ν + 2 * g + 1 / 4000) (hw : w ≤ 1 / 100000)
    (hs : s + δ ≤ k - e - 2 * y - g + d + 7 / 2000) :
    Z ^ (s + (x - c) / 6 + δ) * dampedSixthEnvelope (9 / 50) (1 / 1000000)
      (Z ^ c) (Z ^ w) (Z ^ (y - d)) (Z ^ (((1 + 9 / 50) * (y - d) - (t + c)) / 6)) ≤
      4 * Z ^ (1 - r + 2999 / 20000 - g) := by
  let η := s + δ - (k - e - 2 * y - g + d)
  have hη : η ≤ 7 / 2000 := by dsimp only [η]; linarith only [hs]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := relaxed_moderate_inverse_common_exponents
    hr hν hν' hrow hk hcol hg hg' he heg hd hd' hx hcx ht hw hη
  let p := k - e - 2 * y - g + (x - c) / 6 + d + η
  let v := y - d
  let u := ((1 + (9 / 50 : ℝ)) * v - (t + c)) / 6
  have hp : s + (x - c) / 6 + δ = p := by dsimp [p, η]; ring
  rw [hp]
  change Z ^ p * dampedSixthEnvelope (9 / 50) (1 / 1000000)
    (Z ^ c) (Z ^ w) (Z ^ v) (Z ^ u) ≤ 4 * Z ^ (1 - r + 2999 / 20000 - g)
  have hl : (c + (w + v)) * (1 / 1000000) + (1 + 2 * (1 / 1000000 : ℝ)) * (w + v) =
      (c + 3 * (w + v)) * (1 / 1000000) + (w + v) := by ring
  apply envelope_of_exponents (s := c) (w := w) hZ h₀
  · convert h₁ using 1 <;> linarith only [hl]
  · convert h₂ using 1 <;> linarith only [hl]
  · convert h₃ using 1 <;> linarith only [hl]

theorem relaxed_broad_inverse_common_power {Z k y r ν g e d x c w η : ℝ}
    (hZ : 1 ≤ Z) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hrow : k + 2 * r ≤ 991 / 1000) (hk : 0 ≤ k)
    (hcol : y + g + ν + r ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 3 / 100) (he : 0 ≤ e) (heg : e ≤ g)
    (hd : 8 / 125 ≤ d) (hx : x ≤ 2 * y - k + e + 1 / 500) (hcx : c ≤ x)
    (hw : w ≤ 1 / 100000) (hη : η ≤ 7 / 2000) :
    let ell := w + y - d
    let p := k - e - 2 * y - g + (x - c) / 6 + d + η
    Z ^ p * directDetectorEnvelope (1 / 1000000) (Z ^ c) (Z ^ ell) * Z ^ ell ≤
      3 * Z ^ (1 - r + 2999 / 20000 - g) := by
  obtain ⟨h₁, h₂, h₃⟩ := relaxed_broad_inverse_common_exponents hr hν hrow hk hcol hg hg' he heg hd hx hcx hw hη
  intro ell p
  let u := p + (c + ell) / 1000000 + ell
  have hz := zero_lt_one.trans_le hZ
  have hE : Z ^ p * directDetectorEnvelope (1 / 1000000) (Z ^ c) (Z ^ ell) * Z ^ ell =
      Z ^ (u + c) + Z ^ (u + c / 6 + ell) + Z ^ (u + 5 * c / 6 + ell / 3) := by
    unfold directDetectorEnvelope
    simp only [mul_add, add_mul, ← Real.rpow_add hz, ← Real.rpow_mul hz.le]
    dsimp only [u]
    ring_nf
  rw [hE]
  linarith only [Real.rpow_le_rpow_of_exponent_le hZ h₁,
    Real.rpow_le_rpow_of_exponent_le hZ h₂, Real.rpow_le_rpow_of_exponent_le hZ h₃]

#print axioms relaxed_moderate_inverse_common_power
#print axioms relaxed_broad_inverse_common_power

end GoldbachRelaxedPoissonScales


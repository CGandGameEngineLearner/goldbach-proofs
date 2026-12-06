import GbFarPoissonScale

namespace GoldbachFarPoissonScale

open GoldbachSexticDirectDetector

/-- On a large secondary common divisor, the undamped direct detector
fits the original Poisson normalization and the full divisor-shell count.
Here y is the column exponent after G, e is the row Möbius exponent,
and d is the secondary common divisor exponent. -/
theorem large_secondary_divisor_direct_budget
    {Z k y g e ν x c t w d η r : ℝ} (hZ : 1 ≤ Z)
    (hk : 497 / 500 ≤ k) (hr : 0 ≤ r) (hrow : k + 2 * r ≤ 99901 / 100000)
    (hcol : y + g + ν + r ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 17 / 20000) (he : 0 ≤ e) (he' : e ≤ g)
    (hν : 0 ≤ ν) (hν' : ν ≤ 77 / 100000)
    (hx : x ≤ 2 * y - k + e + 1 / 500) (hcx : c ≤ x)
    (ht : t ≤ 2 * ν + 2 * g + 1 / 4000) (hw : w ≤ 1 / 100000)
    (hd : 1 / 40 ≤ d) (hη : η ≤ 1 / 250) :
    let ell := w + y - d
    let p := k - e - 2 * y - g + (x - c) / 6 + d + η
    Z ^ p * directDetectorEnvelope (1 / 1000000) (Z ^ (t + c)) (Z ^ ell) * Z ^ ell ≤
      3 * Z ^ (1 - r + 663 / 4000) := by
  let ell := w + y - d
  let p := k - e - 2 * y - g + (x - c) / 6 + d + η
  let u := p + (t + c + ell) / 1000000 + ell
  let b := 1 - r + 663 / 4000
  have hz := zero_lt_one.trans_le hZ
  have hErr : (t + c + ell) / 1000000 ≤ 1 / 400000 := by
    dsimp only [ell]
    linarith only [hk, hr, hcol, hg, hg', he', hν, hν', hx, hcx, ht, hw, hd]
  have h₁ : u + (t + c) ≤ b := by
    dsimp only [u, p, ell, b]
    linarith only [hErr, hr, hrow, hcol, hg, he, hν, hν', hx, hcx, ht, hw, hη]
  have h₂ : u + (t + c) / 6 + ell ≤ b := by
    dsimp only [u, p, ell, b]
    linarith only [hErr, hr, hrow, hcol, hg, he, hν, hν', hx, ht, hw, hd, hη]
  have h₃ : u + 5 * (t + c) / 6 + ell / 3 ≤ b := by
    dsimp only [u, p, ell, b]
    linarith only [hErr, hr, hrow, hcol, hg, he, hν, hν', hx, hcx, ht, hw, hd, hη]
  change Z ^ p * directDetectorEnvelope _ (Z ^ (t + c)) (Z ^ ell) * Z ^ ell ≤ 3 * Z ^ b
  have hE : Z ^ p * directDetectorEnvelope (1 / 1000000) (Z ^ (t + c)) (Z ^ ell) * Z ^ ell =
      Z ^ (u + (t + c)) + Z ^ (u + (t + c) / 6 + ell) + Z ^ (u + 5 * (t + c) / 6 + ell / 3) := by
    unfold directDetectorEnvelope
    simp only [mul_add, add_mul, ← Real.rpow_add hz, ← Real.rpow_mul hz.le]
    dsimp only [u]
    ring_nf
  rw [hE]
  linarith only [Real.rpow_le_rpow_of_exponent_le hZ h₁,
    Real.rpow_le_rpow_of_exponent_le hZ h₂, Real.rpow_le_rpow_of_exponent_le hZ h₃]

#print axioms large_secondary_divisor_direct_budget

end GoldbachFarPoissonScale

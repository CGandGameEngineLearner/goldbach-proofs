import GbDampedMovingL2Scale

namespace GoldbachFarPoissonScale

open GoldbachSexticDirectDetector GoldbachDampedMovingL2Scale

/-- Failure of the retuned direct bounds leaves a narrow range for the row
and column scales, and in particular for the fourth power of the label. -/
theorem residual_constraints {k y r ν w : ℝ}
    (hr : 0 ≤ r) (hν : 0 ≤ ν) (hw : w ≤ 1 / 100000)
    (hrow : k + 2 * r ≤ 99901 / 100000) (hcol : y + ν + r ≤ 1)
    (hfar : 1 - r + 663 / 4000 < k / 6 + (w + y) + 1 / 500000 ∨
      1 - r + 663 / 4000 < 5 * k / 6 + (w + y) / 3 + 1 / 500000) :
    497 / 500 ≤ k ∧ 249 / 250 ≤ y ∧ r ≤ 23 / 10000 ∧ ν ≤ 77 / 100000 := by
  have hk : k ≤ 99901 / 100000 := by linarith only [hr, hrow]
  rcases hfar with h | h
  · have hr' : r ≤ 23 / 10000 := by linarith only [h, hrow, hcol, hν, hw]
    exact ⟨by linarith only [h, hν, hcol, hw],
      by linarith only [h, hk, hr', hw], hr',
      by linarith only [h, hν, hr, hrow, hcol, hw]⟩
  · have hr' : r ≤ 23 / 10000 := by linarith only [h, hrow, hcol, hν, hw]
    exact ⟨by linarith only [h, hν, hcol, hw, hr'],
      by linarith only [h, hrow, hr, hw], hr',
      by linarith only [h, hν, hr, hrow, hcol, hw]⟩

private theorem large_exponents {k y x c t w η r : ℝ}
    (hk : 497 / 500 ≤ k) (hk' : k ≤ 99901 / 100000) (hy : 497 / 500 ≤ y)
    (hy' : y ≤ 1) (hx : x ≤ 2 * y - k + 1 / 200) (hcx : c ≤ x)
    (ht : t ≤ 3 / 500) (hw : w ≤ 1 / 100000) (hη : η ≤ 3 / 500)
    (hJoint : 7 * (x - 2 * y + k + t) / 6 + η ≤ 23 / 1500)
    (hr : r ≤ 23 / 10000) :
    let σ : ℝ := 1 / 16
    let ε : ℝ := 1 / 1000000
    let u := ((1 + σ) * y - (t + c)) / 6
    let p := k - 2 * y + (x - c) / 6 + η
    let e := p + (t + c + (w + y)) * ε + (1 + 2 * ε) * (w + y) - 2 * u
    let b := 1 - r + 663 / 4000
    p + (2 + σ + ε) * y - u ≤ b ∧
      e + (t + c) ≤ b ∧
      e + (t + c) / 6 + (w + y) ≤ b ∧
      e + 5 * (t + c) / 6 + (w + y) / 3 ≤ b := by
  have hx' : x ≤ 1011 / 1000 := by linarith only [hk, hy', hx]
  dsimp only
  constructor
  · linarith only [hk', hy, hx', ht, hη, hr]
  constructor
  · linarith only [hk', hy, hy', hx', hcx, ht, hw, hη, hr]
  constructor
  · linarith only [hk, hk', hy, hy', hx, hx', hcx, ht, hw, hη, hr]
  · linarith only [hk, hy', hx', hcx, ht, hw, hJoint, hr]

set_option maxHeartbeats 1500000 in
theorem envelope_of_exponents {Z σ ε s w y u p b : ℝ} (hZ : 1 ≤ Z)
    (h₀ : p + (2 + σ + ε) * y - u ≤ b) :
    let e := p + (s + (w + y)) * ε + (1 + 2 * ε) * (w + y) - 2 * u
    e + s ≤ b →
    e + s / 6 + (w + y) ≤ b →
    e + 5 * s / 6 + (w + y) / 3 ≤ b →
    Z ^ p * dampedSixthEnvelope σ ε (Z ^ s) (Z ^ w) (Z ^ y) (Z ^ u) ≤ 4 * Z ^ b := by
  let e := p + (s + (w + y)) * ε + (1 + 2 * ε) * (w + y) - 2 * u
  change e + s ≤ b → e + s / 6 + (w + y) ≤ b → e + 5 * s / 6 + (w + y) / 3 ≤ b →
    Z ^ p * dampedSixthEnvelope σ ε (Z ^ s) (Z ^ w) (Z ^ y) (Z ^ u) ≤ 4 * Z ^ b
  intro h₁ h₂ h₃
  have hz := zero_lt_one.trans_le hZ
  have hPow (v : ℝ) : ((Z ^ v) ^ 2 : ℝ) = Z ^ (2 * v) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    congr 1
    push_cast
    ring
  have hExpand :
      Z ^ p * dampedSixthEnvelope σ ε (Z ^ s) (Z ^ w) (Z ^ y) (Z ^ u) =
        Z ^ (p + (2 + σ + ε) * y - u) + Z ^ (e + s) +
        Z ^ (e + s / 6 + (w + y)) + Z ^ (e + 5 * s / 6 + (w + y) / 3) := by
    unfold dampedSixthEnvelope directDetectorEnvelope
    simp only [hPow, mul_add, add_mul, div_eq_mul_inv, ← Real.rpow_neg hz.le,
      ← Real.rpow_add hz, ← Real.rpow_mul hz.le]
    dsimp only [e]
    ring_nf
  rw [hExpand]
  calc
    _ ≤ Z ^ b + Z ^ b + Z ^ b + Z ^ b := by
      exact add_le_add (add_le_add (add_le_add (Real.rpow_le_rpow_of_exponent_le hZ h₀)
        (Real.rpow_le_rpow_of_exponent_le hZ h₁)) (Real.rpow_le_rpow_of_exponent_le hZ h₂))
        (Real.rpow_le_rpow_of_exponent_le hZ h₃)
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
/-- The actual averaged energy envelope on a band of sixth-free residuals.
The factor accounts for the normalized Poisson weight, the sixth-part count,
and a power allowance for the masks and the shell sums. -/
theorem large_residual_energy_adjusted {Z k y x c t w η r : ℝ} (hZ : 1 ≤ Z)
    (hk : 497 / 500 ≤ k) (hk' : k ≤ 99901 / 100000) (hy : 497 / 500 ≤ y)
    (hy' : y ≤ 1) (hx : x ≤ 2 * y - k + 1 / 200) (hcx : c ≤ x)
    (ht : t ≤ 3 / 500) (hw : w ≤ 1 / 100000) (hη : η ≤ 3 / 500)
    (hJoint : 7 * (x - 2 * y + k + t) / 6 + η ≤ 23 / 1500)
    (hr : r ≤ 23 / 10000) :
    let σ : ℝ := 1 / 16
    let ε : ℝ := 1 / 1000000
    let u := ((1 + σ) * y - (t + c)) / 6
    let p := k - 2 * y + (x - c) / 6 + η
    Z ^ p * dampedSixthEnvelope σ ε (Z ^ (t + c)) (Z ^ w) (Z ^ y) (Z ^ u) ≤
      4 * Z ^ (1 - r + 663 / 4000) := by
  let σ : ℝ := 1 / 16
  let ε : ℝ := 1 / 1000000
  let u := ((1 + σ) * y - (t + c)) / 6
  let p := k - 2 * y + (x - c) / 6 + η
  let e := p + (t + c + (w + y)) * ε + (1 + 2 * ε) * (w + y) - 2 * u
  let b := 1 - r + 663 / 4000
  have h := large_exponents hk hk' hy hy' hx hcx ht hw hη hJoint hr
  change p + (2 + σ + ε) * y - u ≤ b ∧ e + (t + c) ≤ b ∧
    e + (t + c) / 6 + (w + y) ≤ b ∧ e + 5 * (t + c) / 6 + (w + y) / 3 ≤ b at h
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  change Z ^ p * dampedSixthEnvelope σ ε (Z ^ (t + c)) (Z ^ w) (Z ^ y) (Z ^ u) ≤ 4 * Z ^ b
  exact envelope_of_exponents hZ h₀ h₁ h₂ h₃

theorem large_residual_energy {Z k y x c t w η r : ℝ} (hZ : 1 ≤ Z)
    (hk : 497 / 500 ≤ k) (hk' : k ≤ 99901 / 100000) (hy : 249 / 250 ≤ y)
    (hy' : y ≤ 1) (hx : x ≤ 2 * y - k + 1 / 500) (hcx : c ≤ x)
    (ht : t ≤ 3 / 500) (hw : w ≤ 1 / 100000) (hη : η ≤ 3 / 500)
    (hr : r ≤ 23 / 10000) :
    let σ : ℝ := 1 / 16
    let ε : ℝ := 1 / 1000000
    let u := ((1 + σ) * y - (t + c)) / 6
    let p := k - 2 * y + (x - c) / 6 + η
    Z ^ p * dampedSixthEnvelope σ ε (Z ^ (t + c)) (Z ^ w) (Z ^ y) (Z ^ u) ≤
      4 * Z ^ (1 - r + 663 / 4000) :=
  large_residual_energy_adjusted hZ hk hk' (by linarith only [hy]) hy'
    (by linarith only [hx]) hcx ht hw hη (by linarith only [hx, ht, hη]) hr

/-- The pointwise sector has weighted sixth-frequency mass of order
`X^(1/6) R^(17/6)`. This bound includes both column norms and both label losses. -/
theorem small_residual_energy_adjusted {Z k y x a t η r : ℝ} (hZ : 1 ≤ Z)
    (hk : 497 / 500 ≤ k) (hk' : k ≤ 99901 / 100000) (hy : 497 / 500 ≤ y)
    (hy' : y ≤ 1) (hx : x ≤ 2 * y - k + 1 / 200) (ha : a ≤ 1 / 40)
    (ht : t ≤ 3 / 500) (hη : η ≤ 3 / 500) (hr : r ≤ 23 / 10000) :
    Z ^ (k - 2 * y + x / 6 + 17 * a / 6 + 2 * t +
      2 * (71 / 75 + 1 / 1000) * y + η) ≤ Z ^ (1 - r + 663 / 4000) := by
  have hx' : x ≤ 1011 / 1000 := by linarith only [hk, hy', hx]
  exact Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hk', hy, hx', ha, ht, hη, hr])

theorem small_residual_energy {Z k y x a t η r : ℝ} (hZ : 1 ≤ Z)
    (hk : 497 / 500 ≤ k) (hk' : k ≤ 99901 / 100000) (hy : 249 / 250 ≤ y)
    (hy' : y ≤ 1) (hx : x ≤ 2 * y - k + 1 / 500) (ha : a ≤ 1 / 40)
    (ht : t ≤ 3 / 500) (hη : η ≤ 3 / 500) (hr : r ≤ 23 / 10000) :
    Z ^ (k - 2 * y + x / 6 + 17 * a / 6 + 2 * t +
      2 * (71 / 75 + 1 / 1000) * y + η) ≤ Z ^ (1 - r + 663 / 4000) :=
  small_residual_energy_adjusted hZ hk hk' (by linarith only [hy]) hy'
    (by linarith only [hx]) ha ht hη hr

/-- Common column factors lower the scale used by the two column estimates.
The finite dual cap and shifted label still fit the joint exponent budget. -/
theorem small_common_scale {k y g d e ν x t η : ℝ}
    (hy : 249 / 250 ≤ y) (hy' : y ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 17 / 20000) (hd : 0 ≤ d) (hd' : d ≤ 17 / 20000)
    (he : e ≤ g) (hν : ν ≤ 77 / 100000)
    (hx : x ≤ 2 * (y - g) - k + e + 1 / 500)
    (ht : t ≤ 2 * ν + 2 * g + 1 / 4000) (hη : η ≤ 1 / 250) :
    let y' := y - g - d
    497 / 500 ≤ y' ∧ y' ≤ 1 ∧ x ≤ 2 * y' - k + 1 / 200 ∧ t ≤ 3 / 500 ∧
      7 * (x - 2 * y' + k + t) / 6 + η ≤ 23 / 1500 := by
  dsimp only
  exact ⟨by linarith only [hy, hg', hd'], by linarith only [hy', hg, hd],
    by linarith only [hx, he, hg', hd'], by linarith only [ht, hν, hg'],
    by linarith only [hx, ht, he, hg', hd', hν, hη]⟩

/-- The Möbius divisor band contributes its counting power d. The Fourier
argument retains the original column scale y, while the column energies
use y-d after removing the common divisor. -/
theorem moderate_common_divisor_energy {Z k y d x c t w η r : ℝ} (hZ : 1 ≤ Z)
    (hk : 497 / 500 ≤ k) (hk' : k ≤ 99901 / 100000)
    (hy : 199 / 200 ≤ y) (hy' : y ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 3 / 100)
    (hx : x ≤ 2 * y - k + 3 / 1000) (hcx : c ≤ x) (ht : t ≤ 7 / 2000)
    (hw : w ≤ 1 / 100000) (hη : η ≤ 1 / 200) (hr : r ≤ 23 / 10000) :
    let σ : ℝ := 1 / 16
    let ε : ℝ := 1 / 1000000
    let v := y - d
    let u := ((1 + σ) * v - (t + c)) / 6
    let p := k - 2 * y + d + (x - c) / 6 + η
    Z ^ p * dampedSixthEnvelope σ ε (Z ^ (t + c)) (Z ^ w) (Z ^ v) (Z ^ u) ≤
      4 * Z ^ (1 - r + 663 / 4000) := by
  let σ : ℝ := 1 / 16
  let ε : ℝ := 1 / 1000000
  let v := y - d
  let u := ((1 + σ) * v - (t + c)) / 6
  let p := k - 2 * y + d + (x - c) / 6 + η
  let e := p + (t + c + (w + v)) * ε + (1 + 2 * ε) * (w + v) - 2 * u
  let b := 1 - r + 663 / 4000
  change Z ^ p * dampedSixthEnvelope σ ε (Z ^ (t + c)) (Z ^ w) (Z ^ v) (Z ^ u) ≤ 4 * Z ^ b
  have hx' : x ≤ 1009 / 1000 := by linarith only [hk, hy', hx]
  have h₀ : p + (2 + σ + ε) * v - u ≤ b := by
    dsimp only [p, b, u, v, σ, ε]
    linarith only [hk', hy, hd, hx', ht, hη, hr]
  have h₁ : e + (t + c) ≤ b := by
    dsimp only [p, b, u, v, σ, ε, e]
    linarith only [hk', hy, hy', hd, hd', hx', hcx, ht, hw, hη, hr]
  have h₂ : e + (t + c) / 6 + (w + v) ≤ b := by
    dsimp only [p, b, u, v, σ, ε, e]
    linarith only [hk, hk', hy, hy', hd, hd', hx, hx', hcx, ht, hw, hη, hr]
  have h₃ : e + 5 * (t + c) / 6 + (w + v) / 3 ≤ b := by
    dsimp only [p, b, u, v, σ, ε, e]
    linarith only [hk, hk', hy, hy', hd, hd', hx, hx', hcx, ht, hw, hη, hr]
  exact envelope_of_exponents hZ h₀ h₁ h₂ h₃

theorem moderate_common_small_residual {Z k y d x a t η r : ℝ} (hZ : 1 ≤ Z)
    (hk : 497 / 500 ≤ k) (hk' : k ≤ 99901 / 100000) (hy : 199 / 200 ≤ y)
    (hy' : y ≤ 1) (hd : 0 ≤ d) (hx : x ≤ 2 * y - k + 3 / 1000) (ha : a ≤ 1 / 40)
    (ht : t ≤ 7 / 2000) (hη : η ≤ 1 / 200) (hr : r ≤ 23 / 10000) :
    Z ^ (k - 2 * y + d + x / 6 + 17 * a / 6 + 2 * t +
      2 * (71 / 75 + 1 / 1000) * (y - d) + η) ≤ Z ^ (1 - r + 663 / 4000) := by
  have hx' : x ≤ 1009 / 1000 := by linarith only [hk, hy', hx]
  exact Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hk', hy, hd, hx', ha, ht, hη, hr])

#print axioms residual_constraints
#print axioms large_residual_energy_adjusted
#print axioms large_residual_energy
#print axioms small_residual_energy
#print axioms small_common_scale
#print axioms moderate_common_divisor_energy
#print axioms moderate_common_small_residual

end GoldbachFarPoissonScale

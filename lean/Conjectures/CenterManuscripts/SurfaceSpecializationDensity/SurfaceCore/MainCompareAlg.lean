import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LinesDefs

/-!
The comparison of (readnorm24) with (sub24) at one place, pure algebra in `ℚ[T]`.

At a place `f` (with `F = f g`, `g` coprime to `f`), the readings `X = D^k ρ p(P)`,
`Y = D^(k+1) ρ q(P)` modulo `f` and the interpolation congruences give:
`f^(2k) ∣ E ↔ test value = 0` at a linear test, `f^(2k+1) ∣ E ↔ test value = 0` at a square test.
-/

namespace SurfaceCore

open Polynomial

/-- The test value from the two readings. -/
def Test.valv (τ : Test) (pv qv : ℚ) (e : ℕ) : ℚ :=
  (if τ.sq then pv ^ 2 else 0) + τ.α * pv + τ.β * qv + τ.c0 + τ.c1 * e

theorem dvd_cancel_pow {f g Z : Polynomial ℚ} (hf : f ≠ 0) (hcop : IsCoprime f g) (a : ℕ) :
    f ^ (a + 1) ∣ (f * g) ^ a * Z ↔ f ∣ Z := by
  rw [mul_pow, mul_assoc, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero a hf)]
  constructor
  · intro h; exact (IsCoprime.pow_right hcop).dvd_of_dvd_mul_left h
  · intro h; exact dvd_mul_of_dvd_right h _

theorem dvd_C_mul_iff {f Z : Polynomial ℚ} {c : ℚ} (hc : c ≠ 0) : f ∣ C c * Z ↔ f ∣ Z := by
  constructor
  · intro h
    have : f ∣ C c⁻¹ * (C c * Z) := dvd_mul_of_dvd_right h _
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at this
  · intro h; exact dvd_mul_of_dvd_right h _

theorem dvd_iff_of_dvd_sub {f Z Z' : Polynomial ℚ} (h : f ∣ Z - Z') : f ∣ Z ↔ f ∣ Z' := by
  constructor
  · intro hZ; have := dvd_sub hZ h; rwa [sub_sub_cancel] at this
  · intro hZ; have := dvd_add hZ h; rwa [add_sub_cancel] at this

/-- Linear test. -/
theorem compare_lin (f g ρ X Y E A0 A1 A2 A3 B0 B1 B2 B3 : Polynomial ℚ) (k : ℕ) (hk : 2 ≤ k)
    (hfC : ∀ x : ℚ, f ∣ C x → x = 0) (hf : f ≠ 0) (hcop : IsCoprime f g)
    (r Dq e2 pv qv : ℚ) (hr : r ≠ 0) (hD : Dq ≠ 0) (he : e2 ≠ 0)
    (hρ2 : f ∣ ρ ^ 2 - C r) (hX : f ∣ X - C (Dq ^ k * pv) * ρ)
    (hY : f ∣ Y - C (Dq ^ (k + 1) * qv) * ρ) (τ : Test) (e : ℕ) (hsq : τ.sq = false)
    (hE : (f * g) ^ (2 * k + 1) ∣ E + C e2 * (f * g) ^ (2 * k) * X ^ 2
      + (f * g) ^ (2 * k - 1) * (A0 + C (e : ℚ) * A1 + A2 * X + A3 * Y)
      + (f * g) ^ (2 * k) * (B0 + C (e : ℚ) * B1 + B2 * X + B3 * Y))
    (h0 : f ∣ A0 - C (2 * e2 * τ.c0)) (h1 : f ∣ A1 - C (2 * e2 * τ.c1))
    (h2 : f ∣ C (r * Dq ^ k) * A2 - C (2 * e2 * τ.α) * ρ)
    (h3 : f ∣ C (r * Dq ^ (k + 1)) * A3 - C (2 * e2 * τ.β) * ρ) :
    f ^ (2 * k) ∣ E ↔ τ.valv pv qv e = 0 := by
  set A := A0 + C (e : ℚ) * A1 + A2 * X + A3 * Y with hA
  set L := τ.α * pv + τ.β * qv + τ.c0 + τ.c1 * e with hL
  have hv : τ.valv pv qv e = L := by simp [Test.valv, hsq, hL]
  rw [hv]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [e1] at hE
  have s1 : f ^ (2 * (j + 1)) ∣ E ↔ f ^ (2 * (j + 1)) ∣ (f * g) ^ (2 * j + 1) * A := by
    have hE' : f ^ (2 * (j + 1)) ∣ (E + (f * g) ^ (2 * j + 1) * A) := by
      have h1' : f ^ (2 * (j + 1)) ∣ C e2 * (f * g) ^ (2 * (j + 1)) * X ^ 2 +
          (f * g) ^ (2 * (j + 1)) * (B0 + C (e : ℚ) * B1 + B2 * X + B3 * Y) := by
        rw [mul_pow]
        exact dvd_add (Dvd.intro (C e2 * g ^ (2 * (j + 1)) * X ^ 2) (by ring))
          (Dvd.intro (g ^ (2 * (j + 1)) * (B0 + C (e : ℚ) * B1 + B2 * X + B3 * Y)) (by ring))
      have h2' := (pow_dvd_pow f (show 2 * (j + 1) ≤ 2 * (j + 1) + 1 by omega)).trans
        ((pow_dvd_pow_of_dvd (dvd_mul_right f g) _).trans hE)
      have := dvd_sub h2' h1'
      convert this using 1; rw [hA]; ring
    constructor
    · intro h; have := dvd_sub hE' h; rwa [add_sub_cancel_left] at this
    · intro h; have := dvd_sub hE' h; rwa [add_sub_cancel_right] at this
  rw [s1, show 2 * (j + 1) = (2 * j + 1) + 1 by ring, dvd_cancel_pow hf hcop]
  have hc : r * Dq ^ (j + 1 + 1) ≠ 0 := mul_ne_zero hr (pow_ne_zero _ hD)
  have key : f ∣ C (r * Dq ^ (j + 1 + 1)) * A - C (2 * e2 * r * Dq ^ (j + 1 + 1) * L) := by
    obtain ⟨u0, hu0⟩ := h0
    obtain ⟨u1, hu1⟩ := h1
    obtain ⟨u2, hu2⟩ := h2
    obtain ⟨u3, hu3⟩ := h3
    obtain ⟨uX, huX⟩ := hX
    obtain ⟨uY, huY⟩ := hY
    obtain ⟨uρ, huρ⟩ := hρ2
    refine ⟨C (r * Dq ^ (j + 1 + 1)) * u0 + C (r * Dq ^ (j + 1 + 1)) * C (e : ℚ) * u1
      + C Dq * X * u2 + Y * u3 + C (2 * e2) * (C (τ.α * Dq) * ρ * uX + C τ.β * ρ * uY
        + C (τ.α * Dq ^ (j + 1 + 1) * pv + τ.β * Dq ^ (j + 1 + 1) * qv) * uρ), ?_⟩
    rw [hA, hL]
    simp only [map_mul, map_add, map_pow, map_sub, map_natCast, map_ofNat] at hu0 hu1 hu2 hu3 huX huY huρ ⊢
    linear_combination (C r * C Dq ^ (j + 1 + 1)) * hu0 + (C r * C Dq ^ (j + 1 + 1)) * (e : Polynomial ℚ) * hu1
      + C Dq * X * hu2 + Y * hu3 + 2 * C e2 * (C τ.α * C Dq * ρ * huX + C τ.β * ρ * huY
        + (C τ.α * C Dq ^ (j + 1 + 1) * C pv + C τ.β * C Dq ^ (j + 1 + 1) * C qv) * huρ)
  rw [← dvd_C_mul_iff hc, dvd_iff_of_dvd_sub key]
  constructor
  · intro h
    have := hfC _ h
    have h2e : (2 * e2 * r * Dq ^ (j + 1 + 1)) ≠ 0 := by
      have : (2 : ℚ) ≠ 0 := by norm_num
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero this he) hr) (pow_ne_zero _ hD)
    exact (mul_eq_zero.mp this).resolve_left h2e
  · intro h; rw [h, mul_zero, C_0]; exact dvd_zero _

/-- Square test. -/
theorem compare_sq (f g ρ X Y E A0 A1 A2 A3 B0 B1 B2 B3 : Polynomial ℚ) (k : ℕ) (hk : 2 ≤ k)
    (hfC : ∀ x : ℚ, f ∣ C x → x = 0) (hf : f ≠ 0) (hcop : IsCoprime f g)
    (r Dq e2 pv qv : ℚ) (hr : r ≠ 0) (hD : Dq ≠ 0) (he : e2 ≠ 0)
    (hρ2 : f ∣ ρ ^ 2 - C r) (hX : f ∣ X - C (Dq ^ k * pv) * ρ)
    (hY : f ∣ Y - C (Dq ^ (k + 1) * qv) * ρ) (τ : Test) (e : ℕ) (hsq : τ.sq = true)
    (hE : (f * g) ^ (2 * k + 1) ∣ E + C e2 * (f * g) ^ (2 * k) * X ^ 2
      + (f * g) ^ (2 * k - 1) * (A0 + C (e : ℚ) * A1 + A2 * X + A3 * Y)
      + (f * g) ^ (2 * k) * (B0 + C (e : ℚ) * B1 + B2 * X + B3 * Y))
    (hA0 : f ^ 2 ∣ A0) (hA1 : f ^ 2 ∣ A1) (hA2 : f ^ 2 ∣ A2) (hA3 : f ^ 2 ∣ A3)
    (h0 : f ∣ B0 - C (e2 * r * Dq ^ (2 * k) * τ.c0))
    (h1 : f ∣ B1 - C (e2 * r * Dq ^ (2 * k) * τ.c1))
    (h2 : f ∣ B2 - C (e2 * Dq ^ k * τ.α) * ρ)
    (h3 : f ∣ B3 - C (e2 * Dq ^ (k - 1) * τ.β) * ρ) :
    f ^ (2 * k + 1) ∣ E ↔ τ.valv pv qv e = 0 := by
  set B := B0 + C (e : ℚ) * B1 + B2 * X + B3 * Y with hB
  set V := pv ^ 2 + τ.α * pv + τ.β * qv + τ.c0 + τ.c1 * e with hV
  have hv : τ.valv pv qv e = V := by simp [Test.valv, hsq, hV]
  rw [hv]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  have e2' : j + 1 - 1 = j := by omega
  rw [e1] at hE
  rw [e2'] at h3
  have hAd : f ^ 2 ∣ A0 + C (e : ℚ) * A1 + A2 * X + A3 * Y :=
    dvd_add (dvd_add (dvd_add hA0 (dvd_mul_of_dvd_right hA1 _)) (dvd_mul_of_dvd_left hA2 _))
      (dvd_mul_of_dvd_left hA3 _)
  have s1 : f ^ (2 * (j + 1) + 1) ∣ E ↔
      f ^ (2 * (j + 1) + 1) ∣ (f * g) ^ (2 * (j + 1)) * (C e2 * X ^ 2 + B) := by
    have hA' : f ^ (2 * (j + 1) + 1) ∣
        (f * g) ^ (2 * j + 1) * (A0 + C (e : ℚ) * A1 + A2 * X + A3 * Y) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, pow_add, mul_pow, mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hAd _)
    have hE' : f ^ (2 * (j + 1) + 1) ∣ E + (f * g) ^ (2 * (j + 1)) * (C e2 * X ^ 2 + B) := by
      have h2' := (pow_dvd_pow_of_dvd (dvd_mul_right f g) _).trans hE
      have := dvd_sub h2' hA'
      convert this using 1; rw [hB]; ring
    constructor
    · intro h; have := dvd_sub hE' h; rwa [add_sub_cancel_left] at this
    · intro h; have := dvd_sub hE' h; rwa [add_sub_cancel_right] at this
  rw [s1, dvd_cancel_pow hf hcop]
  have key : f ∣ C Dq * (C e2 * X ^ 2 + B) - C (e2 * r * Dq ^ (2 * (j + 1) + 1) * V) := by
    obtain ⟨u0, hu0⟩ := h0
    obtain ⟨u1, hu1⟩ := h1
    obtain ⟨u2, hu2⟩ := h2
    obtain ⟨u3, hu3⟩ := h3
    obtain ⟨uX, huX⟩ := hX
    obtain ⟨uY, huY⟩ := hY
    obtain ⟨uρ, huρ⟩ := hρ2
    refine ⟨C Dq * u0 + C Dq * C (e : ℚ) * u1 + C Dq * X * u2 + C Dq * Y * u3
      + C (Dq * e2) * (X + C (Dq ^ (j + 1) * pv) * ρ) * uX
      + C (e2 * Dq ^ (j + 1 + 1) * τ.α) * ρ * uX
      + C (e2 * Dq ^ (j + 1) * τ.β) * ρ * uY
      + C (Dq * e2 * Dq ^ (2 * (j + 1)) * pv ^ 2 + e2 * Dq ^ (2 * (j + 1) + 1) * τ.α * pv
        + e2 * Dq ^ (2 * (j + 1) + 1) * τ.β * qv) * uρ, ?_⟩
    rw [hB, hV]
    simp only [map_mul, map_add, map_pow, map_sub, map_natCast, map_ofNat] at hu0 hu1 hu2 hu3 huX huY huρ ⊢
    linear_combination C Dq * hu0 + C Dq * (e : Polynomial ℚ) * hu1 + C Dq * X * hu2 + C Dq * Y * hu3
      + C Dq * C e2 * (X + C Dq ^ (j + 1) * C pv * ρ) * huX
      + C e2 * C Dq ^ (j + 1 + 1) * C τ.α * ρ * huX
      + C e2 * C Dq ^ (j + 1) * C τ.β * ρ * huY
      + (C Dq * C e2 * C Dq ^ (2 * (j + 1)) * C pv ^ 2 + C e2 * C Dq ^ (2 * (j + 1) + 1) * C τ.α * C pv
        + C e2 * C Dq ^ (2 * (j + 1) + 1) * C τ.β * C qv) * huρ
  rw [← dvd_C_mul_iff hD, dvd_iff_of_dvd_sub key]
  constructor
  · intro h
    have := hfC _ h
    have h2e : (e2 * r * Dq ^ (2 * (j + 1) + 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero he hr) (pow_ne_zero _ hD)
    exact (mul_eq_zero.mp this).resolve_left h2e
  · intro h; rw [h, mul_zero, C_0]; exact dvd_zero _

end SurfaceCore

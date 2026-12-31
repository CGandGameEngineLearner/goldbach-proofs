import Mathlib

namespace LCTen

/-- Product of the consecutive integers from x+1 through x+2^k. -/
def cover : ℕ → ℕ → ℕ
  | 0, x => x+1
  | k+1, x => cover k x * cover k (x+2^k)

theorem cover_dvd {k x p : ℕ} (hl : x < p) (hu : p ≤ x+2^k) : p ∣ cover k x := by
  induction k generalizing x with
  | zero =>
    rw [cover]
    exact dvd_of_eq (by omega)
  | succ k ih =>
    rw [cover]
    rw [pow_succ] at hu
    by_cases h : p ≤ x+2^k
    · exact dvd_mul_of_dvd_left (ih hl h) _
    · exact dvd_mul_of_dvd_right (ih (lt_of_not_ge h) (by omega)) _

theorem prime_of_cover {r M : ℕ} (h : 2 ≤ r) (hu : r ≤ 2^36) (hd : r ∣ M)
    (hc : Nat.Coprime M (cover 18 0)) : r.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h, ?_⟩
  intro p hp hpr hpd
  have hr : r ≤ (2^18)^2 := by rw [← pow_mul]; exact hu
  have hp' := hpr.trans (Nat.sqrt_le_sqrt hr)
  rw [Nat.sqrt_eq'] at hp'
  have hpc : p ∣ cover 18 0 := cover_dvd (by omega) (by simpa using hp')
  have he := Nat.eq_one_of_dvd_coprimes hc (hpd.trans hd) hpc
  omega

/-- The exact product from 1 through the cube-root cutoff. -/
def low : ℕ := cover 12 0 * cover 8 4096 * cover 3 4352 * 4361

theorem low_dvd {p : ℕ} (hp : 0 < p) (hu : p ≤ 4361) : p ∣ low := by
  unfold low
  by_cases h : p ≤ 4096
  · have h₁ : p ∣ cover 12 0 := cover_dvd hp (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h₁ _) _) _
  by_cases h' : p ≤ 4352
  · have h₂ : p ∣ cover 8 4096 := cover_dvd (by omega) (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₂ _) _) _
  by_cases h'' : p ≤ 4360
  · have h₃ : p ∣ cover 3 4352 := cover_dvd (by omega) (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₃ _) _
  exact dvd_mul_of_dvd_right (dvd_of_eq (by omega)) _

theorem rough_of_low {x M : ℕ} (hx : 1 < x) (hd : x ∣ M) (hc : Nat.Coprime M low) :
    82990547640 < x.minFac^3 := by
  have h := (Nat.minFac_prime hx.ne').two_le
  have hl : 4362 ≤ x.minFac := by
    by_contra! hb
    have he := Nat.eq_one_of_dvd_coprimes hc ((Nat.minFac_dvd x).trans hd)
      (low_dvd (by omega) (by omega))
    omega
  exact lt_of_lt_of_le (by decide : 82990547640 < 4362^3) (Nat.pow_le_pow_left hl 3)

theorem prime_of_small {x p : ℕ} (hp : 2 ≤ p) (hu : p ≤ 9218586) (hd : p ∣ x)
    (hx : 82990547640 < x.minFac^3) (hx' : 1 < x) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro q hq hqp hqd
  have hm : x.minFac ≤ q := Nat.minFac_le_of_dvd hq (hqd.trans hd)
  have hpu : p ≤ 4361^2 := hu.trans (by decide)
  have hl := hm.trans (hqp.trans (Nat.sqrt_le_sqrt hpu))
  rw [Nat.sqrt_eq'] at hl
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hl 3).trans (by decide))) hx

end LCTen

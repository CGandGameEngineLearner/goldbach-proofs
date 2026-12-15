import Conjectures.Goldbach.PoleLong.PrimeNonzero
import Conjectures.Goldbach.PoleLong.RadialRational

/-! The odd exponent 11 makes the absolute normalised labels distinct when
both integer coefficients are nonzero. -/
noncomputable section
namespace HeckeShadow.Jacobi

theorem square_obstruction {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a^2*q^11 = b^2*p^11) : p = q := by
  by_contra hn
  have hv : q.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp hn)
  have he := congrArg (fun u : ℕ => u.factorization p) h
  change (a^2*q^11).factorization p = (b^2*p^11).factorization p at he
  rw [Nat.factorization_mul (pow_ne_zero _ ha) (pow_ne_zero _ hq.ne_zero),
    Nat.factorization_mul (pow_ne_zero _ hb) (pow_ne_zero _ hp.ne_zero)] at he
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    hp.factorization_self,hv] at he
  omega

theorem prime_square_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : coeffTau p ≠ 0) (hb : coeffTau q ≠ 0) (h : value p ^ 2 = value q ^ 2) :
    p = q := by
  rw [← Radial.squareLabel_eq,← Radial.squareLabel_eq] at h
  have he : Radial.squareLabel p = Radial.squareLabel q := by exact_mod_cast h
  have hp' := hp.pos
  have hq' := hq.pos
  unfold Radial.squareLabel at he
  have he' := (div_eq_div_iff (by positivity) (by positivity)).mp he
  have hcross : (coeffTau p:ℚ)^2 * q^11 = (coeffTau q:ℚ)^2 * p^11 := by linarith
  have hz : coeffTau p ^ 2 * (q:ℤ)^11 = coeffTau q ^ 2 * (p:ℤ)^11 := by exact_mod_cast hcross
  have hnat := congrArg Int.natAbs hz
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hnat
  exact square_obstruction hp hq (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb) hnat

theorem progression_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hu : p%4 = 1) (hv : q%4 = 1) (he : value p = value q) : p=q :=
  prime_square_injective hp hq (prime_nonzero hp hu) (prime_nonzero hq hv)
    (congrArg (fun x : ℝ => x^2) he)

end HeckeShadow.Jacobi

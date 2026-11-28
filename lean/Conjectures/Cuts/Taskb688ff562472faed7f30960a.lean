import Mathlib

private theorem unique_large_prime_divisor :
    ∀ n p q : ℕ, 0 < n → p.Prime → q.Prime → p ∣ n → q ∣ n →
      n ≤ p^2 → n ≤ q^2 → p = q := by
  intro n p q hn hp hq hpn hqn hsp hsq
  by_contra hne
  have hcop := (Nat.coprime_primes hp hq).mpr hne
  have hpq : p*q ≤ n := Nat.le_of_dvd hn (hcop.mul_dvd_of_dvd_of_dvd hpn hqn)
  rcases lt_or_gt_of_ne hne with h | h
  · have hlt := Nat.mul_lt_mul_of_pos_left h hp.pos
    nlinarith only [hpq,hsp,hlt]
  · have hlt := Nat.mul_lt_mul_of_pos_right h hq.pos
    nlinarith only [hpq,hsq,hlt]

private theorem bad_summand_square {n p r v : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hv : v.Prime) (hlt : r < v) (hrn : ¬r ∣ n) (hsum : n = p+r*v)
    (hpn : p ∣ n) : n ≤ p^2 := by
  have hd : p ∣ r*v := by
    have hd' := Nat.dvd_sub hpn (dvd_refl p)
    rwa [hsum, Nat.add_sub_cancel_left] at hd'
  rcases hp.dvd_mul.mp hd with h | h
  · exact False.elim (hrn ((Nat.prime_dvd_prime_iff_eq hp hr).mp h ▸ hpn))
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hv).mp h
    calc n = (r+1)*p := by rw [hsum]; ring
         _ ≤ p*p := Nat.mul_le_mul_right p hlt
         _ = p^2 := (pow_two p).symm

private theorem unique_bad_semiprime_summand :
    ∀ n p r v p' r' v' : ℕ, p.Prime → r.Prime → v.Prime → r < v → ¬r∣n →
      n = p+r*v → p∣n → p'.Prime → r'.Prime → v'.Prime → r' < v' → ¬r'∣n →
      n = p'+r'*v' → p'∣n → p = p' := by
  intro n p r v p' r' v' hp hr hv hlt hrn hsum hpn hp' hr' hv' hlt' hrn' hsum' hpn'
  have hn : 0 < n := hsum ▸ Nat.add_pos_left hp.pos _
  exact unique_large_prime_divisor n p p' hn hp hp' hpn hpn'
    (bad_summand_square hp hr hv hlt hrn hsum hpn)
    (bad_summand_square hp' hr' hv' hlt' hrn' hsum' hpn')

theorem Conjectures.Cuts.Taskb688ff562472faed7f30960a : (∀ (x1 x2 x3 x4 x5 x6 x7 : ℕ), Nat.Prime x2 → Nat.Prime x3 → Nat.Prime x4 → x3 < x4 → ¬x3 ∣ x1 → x1 = x2 + x3 * x4 → x2 ∣ x1 → Nat.Prime x5 → Nat.Prime x6 → Nat.Prime x7 → x6 < x7 → ¬x6 ∣ x1 → x1 = x5 + x6 * x7 → x5 ∣ x1 → x2 = x5) := by
  exact unique_bad_semiprime_summand

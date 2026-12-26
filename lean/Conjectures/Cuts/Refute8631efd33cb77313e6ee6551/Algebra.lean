import Mathlib
import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band05

/-!
This argument for fifth roots of unity is inspired by §6.9 of Joseph M. Shunia,
*Infinitely many Williams numbers*, Hexagon 2612.04961v2. The CRT calculation
strengthens the bridge in Conjectures.ArxivProblems.HoweOrderTwo.
-/

namespace FiveCycle
open NeighbourFullNeighbours

/-- The odd parts of p - 1 and p + 1 are coprime to each other and to 80. -/
theorem congruence {n p : ℕ} (hn : 1 ≤ n) (hp : p % 16 = 5) (hn16 : n % 16 = 5)
    (hp5 : p % 5 = 2) (hn5 : n % 5 = 2)
    (hpred : p - 1 ∣ n - 1) (hsucc : p + 1 ∣ n + 1) :
    n ≡ p [MOD 10 * (p^2 - 1)] := by
  have hpPos : 1 ≤ p := by omega
  have hd1 : n ≡ p [MOD p - 1] :=
    ((Nat.modEq_iff_dvd' hn).mpr hpred).symm.trans
      ((Nat.modEq_iff_dvd' hpPos).mpr dvd_rfl)
  have hd2 : n ≡ p [MOD p + 1] := by
    apply (Nat.ModEq.add_iff_right (c := 1) (d := 1) Nat.ModEq.rfl).mp
    exact (Nat.modEq_zero_iff_dvd.mpr hsucc).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  let a := 4 * (p / 16) + 1
  let b := 2 * a + 1
  have ha : p - 1 = 4 * a := by dsimp [a]; omega
  have hb : p + 1 = 2 * b := by dsimp [b, a]; omega
  have haodd : Odd a := ⟨2 * (p / 16), by dsimp [a]; omega⟩
  have hbodd : Odd b := ⟨a, rfl⟩
  have hab : a.Coprime b :=
    (Nat.coprime_mul_right_add_right a 1 2).mpr (Nat.coprime_one_right _)
  have h5 : (5 : ℕ).Prime := by decide
  have h5a : (5 : ℕ).Coprime a := h5.coprime_iff_not_dvd.mpr (by omega)
  have h5b : (5 : ℕ).Coprime b := h5.coprime_iff_not_dvd.mpr (by omega)
  have h16ab : (16 : ℕ).Coprime (a * b) :=
    ((Nat.coprime_two_left.mpr haodd).mul_right (Nat.coprime_two_left.mpr hbodd)).pow_left 4
  have h80ab : (80 : ℕ).Coprime (a * b) := h16ab.mul_left (h5a.mul_right h5b)
  have hdab : n ≡ p [MOD a * b] := by
    rw [← hab.lcm_eq_mul]
    exact Nat.mod_lcm (hd1.of_dvd (ha ▸ dvd_mul_left a 4))
      (hd2.of_dvd (hb ▸ dvd_mul_left b 2))
  have h80 : n ≡ p [MOD 80] :=
    Nat.mod_lcm (show n ≡ p [MOD 16] from hn16.trans hp.symm)
      (show n ≡ p [MOD 5] from hn5.trans hp5.symm)
  rw [show p^2 - 1 = (p - 1) * (p + 1) by
    apply Nat.sub_eq_of_eq_add
    have h : p - 1 + 1 = p := Nat.sub_add_cancel hpPos
    nlinarith, ha, hb, show 10 * (4 * a * (2 * b)) = 80 * (a * b) by ring,
    ← h80ab.lcm_eq_mul]
  exact Nat.mod_lcm h80 hdab

variable {R : Type*} [CommRing R]

/-- Iterating a twisted periodicity. Keeping a positive initial exponent
avoids any cancellation, so the lemma also works in rings with zero divisors. -/
theorem shift {y z : R} {e : ℕ} (h : y^(e+1) = z*y) (m t : ℕ) :
    y^(m+1+e*t) = z^t*y^(m+1) := by
  have one_step (j : ℕ) : y^(j+1+e) = z*y^(j+1) := by
    rw [show j+1+e = j+(e+1) by omega, pow_add, h, pow_succ]
    ring
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show m+1+e*(t+1) = m+e*t+1+e by ring, one_step,
        show m+e*t+1 = m+1+e*t by omega, ih, pow_succ]
    ring

theorem identity_prime {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n)
    (hp5 : p % 5 = 2) (hn5 : n % 5 = 2) (h : n ≡ p [MOD 10 * (p^2 - 1)])
    (hp0 : (p : R) = 0) (x : R) (hx : x^5 = 1) :
    (x - 1)^n = x^n - 1 := by
  nontriviality R
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
  have h4 : p^2 ≡ 4 [MOD 5] := (show p ≡ 2 [MOD 5] from hp5).pow 2
  have hy : (x - 1)^(p^2-1+1) = -(x^4)*(x - 1) := by
    rw [Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.pos), sub_pow_char_pow (p := p),
      one_pow, pow_eq_pow_of_modEq h4 hx]
    linear_combination hx
  have hz : (-(x^4))^10 = 1 := by
    rw [Even.neg_pow (by decide : Even 10), ← pow_mul,
        show 4 * 10 = 5 * 8 by decide, pow_mul, hx, one_pow]
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hpn).mp h.symm
  have hh := shift hy (p - 1) (10 * k)
  rw [Nat.sub_add_cancel hp.pos, pow_mul _ 10, hz, one_pow, one_mul,
    show p + (p^2-1)*(10*k) = n by
      rw [show (p^2-1)*(10*k) = 10*(p^2-1)*k by ring, ← hk]; omega] at hh
  rw [hh, sub_pow_char (p := p), one_pow, pow_eq_pow_of_modEq
    (show n ≡ p [MOD 5] from hn5.trans hp5.symm) hx]

/-- Reduce to the quotients by the prime divisors of n. Squarefreeness then
combines the resulting divisibilities in the original commutative ring. -/
theorem identity {n : ℕ} (hn : 1 ≤ n) (w : FullNeighbourWitness n) (hn0 : (n : R) = 0)
    (x : R) (hx : x^5 = 1) : (x - 1)^n = x^n - 1 := by
  have hd : (∏ p ∈ n.primeFactors, (p : R)) ∣ (x - 1)^n - (x^n - 1) := by
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hne => ?_) (fun p h => ?_)
    · exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hne).cast
    have hp := Nat.prime_of_mem_primeFactors h
    have hpn := (Nat.mem_primeFactors.mp h).2.1
    have hp' := w.prime_residues p hp hpn
    have hc := congruence hn hp'.1 w.residues.1 hp'.2.2.1 w.residues.2.2.1
      (w.predecessors p hp hpn) (w.successors p hp hpn)
    let I : Ideal R := Ideal.span ({(p : R)} : Set R)
    let f := Ideal.Quotient.mk I
    have hp0 : (p : R ⧸ I) = 0 := by
      rw [← map_natCast f]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hx' : (f x)^5 = 1 := by rw [← map_pow, hx, map_one]
    have he := identity_prime hp (Nat.le_of_dvd hn hpn) hp'.2.2.1 w.residues.2.2.1
      hc hp0 (f x) hx'
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    change f _ = 0
    rw [map_sub, map_pow, map_sub, map_one, map_sub, map_pow, map_one, he, sub_self]
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree w.squarefree, hn0, zero_dvd_iff] at hd
  exact sub_eq_zero.mp hd

theorem polynomial {n : ℕ} (hn : 1 ≤ n) (w : FullNeighbourWitness n) :
    let X : Polynomial (ZMod n) := Polynomial.X
    let f := Ideal.Quotient.mk (Ideal.span ({X^5 - 1} : Set (Polynomial (ZMod n))))
    f ((X-1)^n) = f (X^n-1) := by
  intro X f
  have hx : (f X)^5 = 1 := by
    apply sub_eq_zero.mp
    rw [← map_pow, ← map_one f, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hn0 : (n : Polynomial (ZMod n)) = 0 := by
    rw [← map_natCast (Polynomial.C : ZMod n →+* Polynomial (ZMod n)), ZMod.natCast_self, map_zero]
  rw [map_pow, map_sub, map_one, map_sub, map_pow, map_one]
  apply identity hn w _ (f X) hx
  rw [← map_natCast f, hn0, map_zero]

end FiveCycle

import Mathlib

/-!
# An effective search region for the fixed points in A245211

For the prime obstruction and earlier bounded results see M. A. P. Sugui,
aiXiv 2611.02431, formal archive version 1.1.0. Compare also the two-prime
finite reduction in sections 7 and 8 of
https://github.com/umaia1234/agentic-conjectures/blob/96ea0039d9dc3a1940b9d5ec1cbe616ed58d1da2/problems/oeis-a245211/DETAILS.md .

The symbolic cancellation in the pair argument avoids enumeration. The
general support bound uses two strict approximations at each prime.
ProductHeight.bound controls the denominator across all changes by
assigning three weights to each factor. The least prime then controls
the total multiplicity.
-/

namespace OeisAltTwo

open Finset

/-- The full weighted sum, including the top divisor. -/
def moment (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d * d.divisors.card

theorem moment_mul {m n : ℕ} (hc : m.Coprime n) :
    moment (m * n) = moment m * moment n := by
  unfold moment
  rw [hc.divisors_mul, sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    (x.val.1 * x.val.2) * (x.val.1 * x.val.2).divisors.card) = _
  rw [sum_attach (m.divisors ×ˢ n.divisors)
    (fun x => x.1 * x.2 * (x.1 * x.2).divisors.card), sum_product, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hde := hc.of_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)
  rw [hde.card_divisors_mul]
  ring

theorem fixed_iff_moment {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.properDivisors, d * d.divisors.card) = n ↔
    moment n = (n.divisors.card + 1) * n := by
  unfold moment
  rw [← Nat.insert_self_properDivisors hn.ne', sum_insert Nat.self_notMem_properDivisors]
  rw [Nat.insert_self_properDivisors hn.ne']
  rw [add_mul, one_mul, mul_comm n]
  exact Nat.add_left_cancel_iff.symm

/-- Polynomial giving the full sum on a prime power. -/
def H (p a : ℕ) : ℕ := ∑ i ∈ range (a+1), (i+1) * p^i

theorem tau_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p^a).divisors.card = a + 1 := by
  rw [Nat.divisors_prime_pow hp, card_map, card_range]

theorem moment_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    moment (p^a) = H p a := by
  unfold moment H
  rw [Nat.sum_divisors_prime_pow hp]
  exact sum_congr rfl fun i _ => by rw [tau_prime_pow hp, mul_comm]

theorem H_zero (p : ℕ) : H p 0 = 1 := by simp [H]

theorem H_succ (p a : ℕ) : H p (a+1) = H p a + (a+2) * p^(a+1) := by
  unfold H
  rw [sum_range_succ]

theorem H_ge_top (p a : ℕ) : (a+1) * p^a ≤ H p a := by
  cases a with
  | zero => simp [H_zero]
  | succ a => rw [H_succ]; exact Nat.le_add_left _ _

theorem H_gt_top {p a : ℕ} (hp : 0 < p) (ha : 0 < a) :
    (a+1) * p^a < H p a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [H_succ]
  exact Nat.lt_add_of_pos_left (lt_of_lt_of_le (by positivity) (H_ge_top p k))

theorem H_upper {p a : ℕ} (hp : a+1 < p) : H p a < (a+2) * p^a := by
  induction a with
  | zero => simp [H_zero]
  | succ a ih =>
    have ht := (ih (by omega)).trans_le
      (Nat.mul_le_mul_right (p^a) (show a+2 ≤ p by omega))
    rw [← pow_succ'] at ht
    rw [H_succ]
    rw [show a.succ + 2 = a+2+1 by omega, add_mul (a+2) 1, one_mul]
    omega

/-- The quotient after clearing the two geometric denominators. -/
def W (p a : ℕ) : ℕ := p * ((a+1)*(p-1)-1)

theorem W_eq {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    W p a + (a+2) * p = (a+1) * p^2 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hp
  unfold W
  rw [show 2 + x - 1 = x+1 by omega, mul_add, mul_one,
    show (a+1)*x + (a+1) - 1 = (a+1)*x+a by omega]
  ring

theorem W_pos {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) : 0 < W p a := by
  unfold W
  have hl := Nat.mul_le_mul (show 2 ≤ a+1 by omega) (show 1 ≤ p-1 by omega)
  exact Nat.mul_pos (by omega) (by omega)

theorem H_identity {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    (p-1)^2 * H p a = 1 + p^a * W p a := by
  have hp' : p-1+1 = p := by omega
  have he : (p-1)^2 + 2*p = p^2+1 := by
    nlinarith [congrArg (fun x : ℕ => x^2) hp']
  induction a with
  | zero =>
    rw [H_zero, mul_one, pow_zero, one_mul]
    nlinarith [W_eq hp 0]
  | succ a ih =>
    rw [H_succ, mul_add, ih, pow_succ]
    have step : W p a + (p-1)^2 * ((a+2)*p) = p * W p (a+1) := by
      linear_combination (W_eq hp a) - p * (W_eq hp (a+1)) + ((a+2)*p) * he
    linear_combination p^a * step

theorem H_coprime {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : (p^a).Coprime (H p a) := by
  apply Nat.Coprime.of_dvd_right (dvd_mul_left (H p a) ((p-1)^2))
  rw [H_identity hp, mul_comm (p^a), Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right _

/-- The arithmetic equation after splitting a fixed point over two primes. -/
structure Pair (p q a b : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  cop : p.Coprime q
  ha : 0 < a
  hb : 0 < b
  eqn : H p a * H q b = ((a+1)*(b+1)+1) * (p^a*q^b)

namespace Pair

variable {p q a b : ℕ}

theorem swap (h : Pair p q a b) : Pair q p b a where
  hp := h.hq
  hq := h.hp
  cop := h.cop.symm
  ha := h.hb
  hb := h.ha
  eqn := by rw [mul_comm (H q b), mul_comm (b+1), mul_comm (q^b), h.eqn]

/-- The first two terms at p already force p to exceed a(b+1). -/
theorem size (h : Pair p q a b) : a*(b+1) < p := by
  have ha := h.ha
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hp := h.hp.pos
  have hq := h.hq.pos
  have hl : (a+1)*p^a + (a+2)*p^(a+1) ≤ H p (a+1) := by
    rw [H_succ]
    exact Nat.add_le_add_right (H_ge_top p a) _
  have hv := Nat.mul_lt_mul_of_le_of_lt hl (H_gt_top hq h.hb)
    (lt_of_lt_of_le (by positivity) hl)
  rw [h.eqn, pow_succ] at hv
  apply Nat.lt_of_mul_lt_mul_right (a := p^a*q^b)
  linarith only [hv]

theorem odd_left (h : Pair p q a b) : Odd p := by
  have hc := Nat.mul_le_mul h.ha (show 2 ≤ b+1 from Nat.succ_le_succ h.hb)
  exact h.hp.odd_of_ne_two (by have := h.size; omega)

theorem split_factors (h : Pair p q a b) :
    ∃ U V : ℕ, H p a = U*q^b ∧ H q b = V*p^a ∧
      U*V = (a+1)*(b+1)+1 ∧ 0 < U ∧ 0 < V := by
  have d1 : q^b ∣ H p a := by
    apply (H_coprime h.hq.two_le b).dvd_of_dvd_mul_right
    rw [h.eqn]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have d2 : p^a ∣ H q b := by
    apply (H_coprime h.hp.two_le a).dvd_of_dvd_mul_left
    rw [h.eqn]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨U, hU⟩ := d1
  obtain ⟨V, hV⟩ := d2
  rw [mul_comm] at hU hV
  have hp := h.hp.pos
  have hq := h.hq.pos
  have huv : U*V = (a+1)*(b+1)+1 := by
    apply Nat.eq_of_mul_eq_mul_right (m := p^a * q^b) (by positivity)
    rw [← h.eqn, hU, hV]
    ring
  have pos : 0 < U*V := by rw [huv]; omega
  exact ⟨U, V, hU, hV, huv, Nat.pos_of_mul_pos_right pos, Nat.pos_of_mul_pos_left pos⟩

/-- Eliminate p^a from the two geometric identities to obtain a small
positive multiple of q^b. -/
theorem cross_dvd (h : Pair p q a b) {U V : ℕ}
    (hU : H p a = U*q^b) (hV : H q b = V*p^a) :
    q^b ∣ W p a + V*(q-1)^2 := by
  have hp := H_identity h.hp.two_le a
  have hq := H_identity h.hq.two_le b
  rw [hU] at hp
  rw [hV] at hq
  apply (h.cop.symm.pow b a).dvd_of_dvd_mul_left
  refine ⟨(p-1)^2*U + W q b, ?_⟩
  linear_combination hq - hp

theorem power_bound (h : Pair p q a b) : p^a < (b+2) * q^b := by
  obtain ⟨U,V,_,hV,_,_,hv⟩ := h.split_factors
  have hq : b+1 < q := by
    have h₁ := Nat.mul_le_mul_left b (show 2 ≤ a+1 from Nat.succ_le_succ h.ha)
    have h₂ := h.swap.size
    have h₃ := h.hb
    omega
  apply lt_of_le_of_lt _ (H_upper hq)
  rw [hV]
  exact Nat.le_mul_of_pos_left _ hv

/-- The two terms in the cross divisibility bound are each smaller than
half of the required prime power. -/
theorem not_large (h : Pair p q a b) (ha : 4 ≤ a) (hb : 4 ≤ b) : False := by
  obtain ⟨U,V,hU,hV,huv,hu,_⟩ := h.split_factors
  have hp := h.hp.pos
  have hq := h.hq.pos
  have hp1 : 2*(a+1) < p := by nlinarith [h.size]
  have hp2 : b+2 < p := by nlinarith [h.size]
  have hq1 : 2*(a+1) < q := by nlinarith [h.swap.size]
  have hq2 : b+2 < q := by nlinarith [h.swap.size]
  have smallW : 2 * W p a < q^b := by
    apply Nat.lt_of_mul_lt_mul_right (a := b+2)
    calc
      2 * W p a * (b+2) ≤ 2 * ((a+1)*p^2) * (b+2) := by
        gcongr
        exact (Nat.le_add_right _ _).trans_eq (W_eq h.hp.two_le a)
      _ = (2*(a+1)*(b+2))*p^2 := by ring
      _ < (p*p)*p^2 := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_lt_of_lt hp1 hp2) (by positivity)
      _ = p^4 := by ring
      _ ≤ p^a := Nat.pow_le_pow_right hp ha
      _ < q^b * (b+2) := by rw [mul_comm]; exact h.power_bound
  have smallV : 2 * (V*(q-1)^2) < q^b := by
    have hv : V ≤ (a+1)*(b+1)+1 := by rw [← huv]; exact Nat.le_mul_of_pos_left _ hu
    have h2 : 2*V < q^2 := by
      rw [sq]
      exact lt_of_le_of_lt (by nlinarith only [hv]) (Nat.mul_lt_mul_of_lt_of_lt hq1 hq2)
    calc
      2 * (V*(q-1)^2) ≤ 2 * (V*q^2) := by gcongr; omega
      _ = 2*V*q^2 := by ring
      _ < q^2*q^2 := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = q^4 := by ring
      _ ≤ q^b := Nat.pow_le_pow_right hq hb
  have hlo := Nat.le_of_dvd (Nat.add_pos_left (W_pos h.hp.two_le h.ha) _)
    (h.cross_dvd hU hV)
  omega

/-- With b = 2 and a ≥ 6 even the reduction modulo q is impossible. -/
theorem not_two_large (h : Pair p q a 2) (ha : 6 ≤ a) : False := by
  obtain ⟨U,V,hU,hV,huv,hu,hv⟩ := h.split_factors
  have hp := h.hp.pos
  have hq := h.hq.pos
  have hl : 2*(a+1) < p := by have := h.size; omega
  have hbig : p^3 < 2*q := by
    have hh := (Nat.pow_le_pow_right hp ha).trans_lt h.power_bound
    by_contra! hle
    have hh' := Nat.pow_le_pow_left hle 2
    linarith only [hh, hh']
  have hupp : W p a + V < q := by
    have h1 : V ≤ (a+1)*(2+1)+1 := by rw [← huv]; exact Nat.le_mul_of_pos_left _ hu
    have h2 : V < (a+2)*p := by nlinarith only [h1, hl, ha]
    have h3 : W p a + V < (a+1)*p^2 := by
      rw [← W_eq h.hp.two_le]
      exact Nat.add_lt_add_left h2 _
    have h4 := Nat.mul_lt_mul_of_pos_right hl (show 0 < p^2 by positivity)
    linarith only [h3, h4, hbig]
  have hd : q ∣ W p a + V*(q-1)^2 := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    (h.cross_dvd hU hV)
  have he : (q-1)^2 + 2*q = 1 + q*q := by
    nlinarith [show q-1+1 = q by omega, congrArg (fun x : ℕ => x^2)
      (show q-1+1 = q by omega)]
  have hd' : q ∣ W p a + V := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right q (q*V))).mpr
    rw [show W p a + V + q*(q*V) = W p a + V*(q-1)^2 + q*(2*V) by
      symm; linear_combination V * he]
    exact Nat.dvd_add hd (dvd_mul_right _ _)
  exact (Nat.le_of_dvd (Nat.add_pos_right _ hv) hd').not_gt hupp

/-- The single-prime tail forces an excessively large complementary factor. -/
theorem not_one_large (h : Pair p q a 1) (ha : 3 ≤ a) : False := by
  obtain ⟨U,V,hU,hV,huv,hu,hv⟩ := h.split_factors
  have hp := h.hp.pos
  have hp' : 2*a+1 ≤ p := by have := h.size; omega
  have hU' : U ≤ 2*a+3 := by
    have h1 := Nat.le_mul_of_pos_right U hv
    omega
  have h1 : 2*H p a + U = (2*a+3)*p^a := by
    rw [H_succ, H_zero, pow_one] at hV
    rw [pow_one] at hU
    linear_combination 2*hU + U*hV + p^a*huv
  have h2 : (p-1)^2 * U + 2 =
      p^a * ((p-1)^2 * (2*a+3)) - p^a * (2 * W p a) := by
    apply Nat.eq_sub_of_add_eq
    linear_combination (p-1)^2*h1 - 2*(H_identity h.hp.two_le a)
  have h3 : 2*W p a + 2 ≤ (p-1)^2 * (2*a+3) := by
    have he : (p-1)^2+2*p = p^2+1 := by
      have hp1 : p-1+1 = p := by omega
      nlinarith [congrArg (fun x : ℕ => x^2) hp1]
    have hh := Nat.mul_le_mul_right (p-1) (show 2*a ≤ p-1 by omega)
    nlinarith only [hh, W_eq h.hp.two_le a, he, congrArg (fun x : ℕ => x*a) he,
      congrArg (fun x : ℕ => x*a) (show p-1+1 = p by omega), show p-1+1 = p by omega]
  have h4 : p^a * 2 ≤ (p-1)^2 * U + 2 := by
    rw [h2]
    have hh := Nat.mul_le_mul_left (p^a) h3
    rw [mul_add] at hh
    omega
  have h5 : (p-1)^2 * U + 2 < p^3 * 2 := by
    calc
      (p-1)^2 * U + 2 ≤ p^2 * (2*a+3) + 2 := by gcongr; omega
      _ < p^3 * 2 := by
        have hle := Nat.mul_le_mul_left (p^2) (show 2*a+4 ≤ 2*p by omega)
        nlinarith only [hle, hp', ha]
  exact (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right hp ha)).not_gt (h4.trans_lt h5)

/-- A congruence for the first exceptional exponent. -/
theorem H_two_form (hp : Odd p) : ∃ m : ℕ, H p 2 = 4*m+2 := by
  obtain ⟨x,rfl⟩ := hp
  refine ⟨3*x^2 + 4*x + 1, ?_⟩
  rw [H_succ, H_succ, H_zero]
  ring

theorem H_two_even (hp : Odd p) : Even (H p 2) := by
  obtain ⟨m,hm⟩ := H_two_form hp
  rw [Nat.even_iff, hm]
  omega

theorem H_three_even (hp : Odd p) : Even (H p 3) := by
  rw [H_succ]
  exact (H_two_even hp).add ((show Even (2+2 : ℕ) by decide).mul_right _)

theorem H_four_odd (hp : Odd p) : Odd (H p 4) := by
  rw [H_succ]
  exact (H_three_even hp).add_odd ((show Odd (3+2 : ℕ) by decide).mul hp.pow)

/-- An odd exponent forces both full sums to be odd. -/
theorem excludes_even (h : Pair p q a b) (ha : Odd a) (hq : Even (H q b)) : False := by
  have he : Even ((a+1)*(b+1)) :=
    (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ha)).mul_right _
  have ho := (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr he)).mul
    (h.odd_left.pow.mul h.swap.odd_left.pow : Odd (p^a*q^b))
  rw [← h.eqn] at ho
  exact (Nat.not_even_iff_odd.mpr ho) (hq.mul_left _)

theorem not_three (h : Pair p q a 3) : False := by
  have hq := H_three_even h.swap.odd_left
  have he : Even ((a+1)*(3+1)) := (show Even (3+1 : ℕ) by decide).mul_left _
  have ho := (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr he)).mul
    (h.odd_left.pow.mul h.swap.odd_left.pow : Odd (p^a*q^3))
  rw [← h.eqn] at ho
  exact (Nat.not_even_iff_odd.mpr ho) (hq.mul_left _)

theorem not_two (h : Pair p q a 2) : False := by
  by_cases ha : 6 ≤ a
  · exact h.not_two_large ha
  by_cases ho : Odd a
  · exact h.excludes_even ho (H_two_even h.swap.odd_left)
  have he := Nat.not_odd_iff_even.mp ho
  rw [Nat.even_iff] at he
  have hpos := h.ha
  have hsmall : a = 2 ∨ a = 4 := by omega
  have eq := h.eqn
  obtain ⟨v,hv⟩ := H_two_form h.swap.odd_left
  rcases hsmall with rfl | rfl
  · obtain ⟨u,hu⟩ := H_two_form h.odd_left
    obtain ⟨w,hw⟩ := (h.odd_left.pow.mul h.swap.odd_left.pow : Odd (p^2*q^2))
    rw [hu,hv,hw] at eq
    ring_nf at eq
    omega
  · obtain ⟨u,hu⟩ := H_four_odd h.odd_left
    rw [hu,hv] at eq
    ring_nf at eq
    omega

theorem semiprime (h : Pair p q 1 1) : p*q = 21 := by
  have he := h.eqn
  rw [H_succ, H_succ, H_zero, H_zero, pow_one, pow_one] at he
  have eq : p*q = 1+2*p+2*q := by linarith only [he]
  have hp := h.size
  have hq := h.swap.size
  have op := Nat.odd_iff.mp h.odd_left
  have oq := Nat.odd_iff.mp h.swap.odd_left
  by_cases h3 : p = 3
  · subst p; omega
  by_cases h3' : q = 3
  · subst q; omega
  have h5 : 5 ≤ p := by omega
  have h5' : 5 ≤ q := by omega
  nlinarith

theorem classify_ordered (h : Pair p q a b) (hba : b ≤ a) : p^a*q^b = 21 := by
  have hpos := h.hb
  have cases : b = 1 ∨ b = 2 ∨ b = 3 ∨ 4 ≤ b := by omega
  rcases cases with rfl | rfl | rfl | hb
  · have cases : a = 1 ∨ a = 2 ∨ 3 ≤ a := by omega
    rcases cases with rfl | rfl | ha
    · simpa using h.semiprime
    · exact (h.swap.excludes_even (by decide) (H_two_even h.odd_left)).elim
    · exact (h.not_one_large ha).elim
  · exact h.not_two.elim
  · exact h.not_three.elim
  · exact (h.not_large (hb.trans hba) hb).elim

theorem classify (h : Pair p q a b) : p^a*q^b = 21 := by
  rcases le_total b a with hba | hab
  · exact h.classify_ordered hba
  · rw [mul_comm]; exact h.swap.classify_ordered hab

end Pair

theorem exponent_pos {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact Nat.pos_of_ne_zero hp

theorem fixed_on_two_primes :
    ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ 2 →
      ((∑ d ∈ n.properDivisors, d * d.divisors.card) = n ↔ n = 21) := by
  intro n hn hcard
  constructor
  · intro hfix
    rw [fixed_iff_moment hn] at hfix
    have hfac := Nat.prod_primeFactors_pow_factorization hn.ne'
    have cases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
        n.primeFactors.card = 2 := by omega
    rcases cases with h | h | h
    · rw [card_eq_zero.mp h, prod_empty] at hfac
      rw [hfac] at hfix
      exact (show moment 1 ≠ ((1 : ℕ).divisors.card + 1) * 1 by decide) hfix |>.elim
    · obtain ⟨p,hs⟩ := card_eq_one.mp h
      have hm : p ∈ n.primeFactors := by simp [hs]
      have hp := (Nat.mem_primeFactors.mp hm).1
      rw [hs, prod_singleton] at hfac
      rw [hfac, moment_prime_pow hp] at hfix
      have hd : p^n.factorization p ∣ H p (n.factorization p) := by
        rw [hfix]
        exact dvd_mul_left _ _
      have he := (H_coprime hp.two_le _).eq_one_of_dvd hd
      exact ((Nat.one_lt_pow (exponent_pos hm).ne' hp.one_lt).ne he.symm).elim
    · obtain ⟨p,q,hpq,hs⟩ := card_eq_two.mp h
      have hm : p ∈ n.primeFactors := by simp [hs]
      have hk : q ∈ n.primeFactors := by simp [hs]
      have hp := (Nat.mem_primeFactors.mp hm).1
      have hq := (Nat.mem_primeFactors.mp hk).1
      have hc := (Nat.coprime_primes hp hq).mpr hpq
      have hpow := hc.pow (n.factorization p) (n.factorization q)
      rw [hs, prod_pair hpq] at hfac
      rw [hfac, moment_mul hpow, hpow.card_divisors_mul, moment_prime_pow hp,
        moment_prime_pow hq, tau_prime_pow hp, tau_prime_pow hq] at hfix
      rw [hfac]
      exact Pair.classify ⟨hp, hq, hc, exponent_pos hm, exponent_pos hk, hfix⟩
  · rintro rfl
    decide

end OeisAltTwo

/-!
# The fixed-point equation on arbitrary prime support

For A245211, separating a prime `p` of exponent `a` gives a lower bound on `p`.
Keep the two leading terms of its local moment and only the leading term at
each other prime. The latter estimate is strict as soon as the support has
at least two elements.
-/

namespace OeisSupportSplit

open OeisAltTwo Finset

theorem moment_expansion {n : ℕ} (hn : 0 < n) :
    moment n = ∏ p ∈ n.primeFactors, H p (n.factorization p) := by
  rw [Nat.multiplicative_factorization moment (fun _ _ => moment_mul) (by decide) hn.ne']
  exact prod_congr n.support_factorization fun _ hp =>
    moment_prime_pow (Nat.prime_of_mem_primeFactors hp) _

theorem tau_expansion {n : ℕ} (hn : 0 < n) :
    n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
  Nat.card_divisors hn.ne'

theorem fixed_expansion {n : ℕ} (hn : 0 < n)
    (h : moment n = n * (n.divisors.card + 1)) :
    (∏ p ∈ n.primeFactors, H p (n.factorization p)) =
      (∏ p ∈ n.primeFactors, p ^ n.factorization p) *
        ((∏ p ∈ n.primeFactors, (n.factorization p + 1)) + 1) := by
  rw [← moment_expansion hn, ← Nat.prod_primeFactors_pow_factorization hn.ne',
    ← tau_expansion hn, h]

/-- Here `Q`, `D`, and `M` are the number, divisor count, and moment left
after removing the full power of `p`. -/
private theorem local_size {p a Q D M : ℕ} (hp : 0 < p) (ha : 0 < a)
    (ht : D * Q < M) (he : H p a * M = p ^ a * Q * ((a + 1) * D + 1)) :
    a * D < p := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hl : (a + 1) * p ^ a + (a + 2) * p ^ (a + 1) ≤ H p (a + 1) := by
    rw [H_succ]
    exact Nat.add_le_add_right (H_ge_top p a) _
  have hv := Nat.mul_lt_mul_of_le_of_lt hl ht (lt_of_lt_of_le (by positivity) hl)
  rw [he, pow_succ] at hv
  apply Nat.lt_of_mul_lt_mul_right (a := p ^ a * Q)
  linarith only [hv]

/-- Every prime divisor exceeds the divisor count of `n / p`. -/
theorem prime_lower_sharp {n p : ℕ} (hn : 0 < n)
    (h : moment n = n * (n.divisors.card + 1)) (hr : 2 ≤ n.primeFactors.card)
    (hp : p ∈ n.primeFactors) :
    n.factorization p * (∏ q ∈ n.primeFactors.erase p, (n.factorization q + 1)) < p := by
  have he := fixed_expansion hn h
  rw [← mul_prod_erase _ _ hp, ← mul_prod_erase _ _ hp, ← mul_prod_erase _ _ hp] at he
  refine local_size (Nat.prime_of_mem_primeFactors hp).pos (exponent_pos hp) ?_ he
  rw [← prod_mul_distrib]
  refine prod_lt_prod_of_nonempty₀ ?_ ?_ (one_lt_card_iff_nontrivial.mp hr).erase_nonempty
  · intro q hq
    have hpos := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).pos
    positivity
  · intro q hq
    exact H_gt_top (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).pos
      (exponent_pos (mem_of_mem_erase hq))

theorem prime_lower {n p : ℕ} (hn : 0 < n)
    (h : moment n = n * (n.divisors.card + 1)) (hr : 2 ≤ n.primeFactors.card)
    (hp : p ∈ n.primeFactors) :
    (∏ q ∈ n.primeFactors, (n.factorization q + 1)) < 2 * p := by
  rw [← mul_prod_erase _ _ hp]
  have ha := exponent_pos hp
  have hle : n.factorization p + 1 ≤ 2 * n.factorization p := by omega
  exact (Nat.mul_le_mul_right _ hle).trans_lt (by
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (prime_lower_sharp hn h hr hp) (by decide))

end OeisSupportSplit

/-!
# Effective height bounds from finite chains of lower approximations

Suppose a product of positive fractions is a positive integer L. Approximate
each fraction from below. Unless the product is exact, its absolute error
is at least the reciprocal of the current product of denominators. Thus one
factor has relative error at least 1 / (r * L * D). Use this coordinate
to improve the approximations at controlled cost.

Everything is stated over natural numbers, with all denominators displayed.
The application to OEIS A245211 uses three approximations per prime power.
-/

namespace ProductHeight

open Finset

variable {ι : Type*}

/-- Relative errors of products are at most the sum of the relative errors,
after clearing denominators. Strict hypotheses preserve strictness for a
nonempty family. -/
theorem product_error {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℕ} {x : ℕ}
    (hle : ∀ i ∈ s, f i ≤ g i)
    (h : ∀ i ∈ s, x * g i < x * f i + g i) :
    x * (∏ i ∈ s, g i) < x * (∏ i ∈ s, f i) + s.card * (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    have hi' := h i (mem_insert_self i s)
    have hle' : ∀ j ∈ s, f j ≤ g j := fun j hj => hle j (mem_insert_of_mem hj)
    have h' : ∀ j ∈ s, x * g j < x * f j + g j := fun j hj => h j (mem_insert_of_mem hj)
    have hrest : x * (∏ j ∈ s, g j) ≤
        x * (∏ j ∈ s, f j) + s.card * (∏ j ∈ s, g j) := by
      rcases s.eq_empty_or_nonempty with he | hn
      · simp [he]
      · exact (ih hn hle' h').le
    have hpos : 0 < ∏ j ∈ s, g j := by
      apply prod_pos
      intro j hj
      by_contra! he
      have h0 := h' j hj
      simp [Nat.eq_zero_of_le_zero he, Nat.eq_zero_of_le_zero ((hle' j hj).trans he)] at h0
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    calc
      _ = (x * g i) * (∏ j ∈ s, g j) := by ring
      _ < (x * f i + g i) * (∏ j ∈ s, g j) :=
        Nat.mul_lt_mul_of_pos_right hi' hpos
      _ = f i * (x * (∏ j ∈ s, g j)) + g i * (∏ j ∈ s, g j) := by ring
      _ ≤ f i * (x * (∏ j ∈ s, f j) + s.card * (∏ j ∈ s, g j)) +
          g i * (∏ j ∈ s, g j) := Nat.add_le_add_right (Nat.mul_le_mul_left _ hrest) _
      _ = x * (f i * ∏ j ∈ s, f j) +
          (s.card * f i + g i) * (∏ j ∈ s, g j) := by ring
      _ ≤ x * (f i * ∏ j ∈ s, f j) +
          (s.card * g i + g i) * (∏ j ∈ s, g j) := by
            gcongr
            exact hle i (mem_insert_self i s)
      _ = _ := by ring

/-- A factor with large relative error exists once the product of lower
bounds is known to be strictly less than the exact integer. -/
theorem large_error {s : Finset ι} {f g : ι → ℕ} {a b D : ℕ}
    (hf : (∏ i ∈ s, f i) = a * D)
    (hg : (∏ i ∈ s, g i) = b * D)
    (hp : ∀ i ∈ s, 0 < g i) (hle : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i ∈ s, f i < g i) :
    ∃ i ∈ s, (s.card * b) * f i + g i ≤ (s.card * b) * g i := by
  classical
  obtain ⟨j,hj,hj'⟩ := hlt
  have hab : a < b := by
    apply Nat.lt_of_mul_lt_mul_right (a := D)
    rw [← hf, ← hg, ← prod_erase_mul s f hj, ← prod_erase_mul s g hj]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _
      (prod_le_prod (fun i hi => hle i (mem_of_mem_erase hi))))
      (Nat.mul_lt_mul_of_pos_left hj' (prod_pos (fun i hi => hp i (mem_of_mem_erase hi))))
  by_contra! h
  have ht := product_error ⟨j,hj⟩ hle h
  rw [hf,hg] at ht
  apply ht.not_ge
  calc
    _ = s.card * b * ((a+1) * D) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hab)


/-- A rational approximation and the integer weight remaining to reach
the final denominator. -/
structure Cell where
  num : ℕ
  den : ℕ
  weight : ℕ

/-- An admissible system of approximations to A/B. A relative error ≥ 1/x
must allow an advance costing at most a factor x^k in the denominator and
reducing the weight by at least a factor k+1. -/
structure Chain (A B : ℕ) (allowed : Cell → Prop) : Prop where
  pos : 0 < A
  den : ∀ u, allowed u → 0 < u.den
  weight : ∀ u, allowed u → 0 < u.weight
  lower : ∀ u, allowed u → u.num * B ≤ u.den * A
  strict : ∀ u, allowed u → u.den ≠ B → u.num * B < u.den * A
  advance : ∀ u, allowed u → ∀ x : ℕ,
    x * (u.num * B) + u.den * A ≤ x * (u.den * A) →
    ∃ v, allowed v ∧ ∃ k : ℕ, 0 < k ∧ v.den ≤ u.den * x^k ∧
      (k+1) * v.weight ≤ u.weight

theorem updated_prod [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s)
    (f : Cell → ℕ) (u : ι → Cell) (v : Cell) :
    (∏ j ∈ s, f (Function.update u i v j)) =
      f v * ∏ j ∈ s.erase i, f (u j) := by
  rw [← mul_prod_erase s (fun j => f (Function.update u i v j)) hi,
    Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Height descent. The statement allows the individual fractions to be
unreduced and the approximation schemes to differ between coordinates. -/
theorem bound {s : Finset ι} (hs : s.Nonempty)
    {A B : ι → ℕ} {L : ℕ} (hL : 0 < L)
    (heq : (∏ i ∈ s, A i) = L * (∏ i ∈ s, B i))
    {P : ι → Cell → Prop}
    (hP : ∀ i ∈ s, Chain (A i) (B i) (P i))
    (u : ι → Cell) (hu : ∀ i ∈ s, P i (u i)) :
    s.card * L * (∏ i ∈ s, B i) ≤
      (s.card * L * (∏ i ∈ s, (u i).den)) ^ (∏ i ∈ s, (u i).weight) := by
  classical
  generalize hw : (∏ i ∈ s, (u i).weight) = w
  induction w using Nat.strong_induction_on generalizing u with
  | ind w ih =>
    have hw0 : 0 < w := hw ▸ prod_pos (fun i hi => (hP i hi).weight _ (hu i hi))
    by_cases hd : ∀ i ∈ s, (u i).den = B i
    · rw [prod_congr rfl hd]
      exact Nat.le_pow hw0
    push Not at hd
    let D := ∏ i ∈ s, (u i).den
    let x := s.card * L * D
    have hd0 : 0 < D := prod_pos (fun i hi => (hP i hi).den _ (hu i hi))
    have hx : 0 < x := Nat.mul_pos (Nat.mul_pos hs.card_pos hL) hd0
    have step : ∃ i ∈ s, x * ((u i).num * B i) + (u i).den * A i ≤
        x * ((u i).den * A i) := by
      dsimp [x]
      rw [mul_assoc s.card]
      apply large_error (f := fun i => (u i).num * B i)
        (g := fun i => (u i).den * A i)
        (a := ∏ i ∈ s, (u i).num) (D := ∏ i ∈ s, B i)
      · exact prod_mul_distrib
      · rw [prod_mul_distrib, heq]
        unfold D
        ring
      · exact fun i hi => Nat.mul_pos ((hP i hi).den _ (hu i hi)) (hP i hi).pos
      · exact fun i hi => (hP i hi).lower _ (hu i hi)
      · obtain ⟨i,hi,hi'⟩ := hd
        exact ⟨i,hi,(hP i hi).strict _ (hu i hi) hi'⟩
    obtain ⟨i,hi,hstep⟩ := step
    obtain ⟨v, hv, k, hk, hvd, hvw⟩ := (hP i hi).advance _ (hu i hi) x hstep
    let t := Function.update u i v
    have ht : ∀ j ∈ s, P j (t j) := by
      intro j hj
      by_cases hj' : j = i
      · simpa [t, hj'] using hv
      · simpa [t, hj'] using hu j hj
    let w' := ∏ j ∈ s, (t j).weight
    have hw' : 0 < w' := prod_pos fun j hj => (hP j hj).weight _ (ht j hj)
    have red : (k+1)*w' ≤ w := by
      unfold w' t
      rw [updated_prod hi Cell.weight, ← mul_assoc, ← hw,
        ← mul_prod_erase s (fun j => (u j).weight) hi]
      exact Nat.mul_le_mul_right _ hvw
    have small : w' < w :=
      lt_of_lt_of_le (by rw [add_mul, one_mul]; exact Nat.lt_add_of_pos_left (Nat.mul_pos hk hw')) red
    have cost : s.card * L * (∏ j ∈ s, (t j).den) ≤ x^(k+1) := by
      unfold t
      rw [updated_prod hi Cell.den, pow_succ]
      calc
        _ ≤ s.card * L * (((u i).den * x^k) * ∏ j ∈ s.erase i, (u j).den) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hvd)
        _ = x^k * x := by
          conv_rhs =>
            rhs
            unfold x D
            rw [← mul_prod_erase s (fun j => (u j).den) hi]
          ring
    calc
      _ ≤ _ := ih w' small t ht rfl
      _ ≤ (x^(k+1))^w' := Nat.pow_le_pow_left cost _
      _ = x^((k+1)*w') := (pow_mul _ _ _).symm
      _ ≤ x^w := Nat.pow_le_pow_right hx red

end ProductHeight


namespace OeisFixedSupport

open OeisAltTwo Finset ProductHeight

/-- Increasing the length by one more than compensates for a shift. -/
theorem H_shift (p a : ℕ) : p * H p a < H p (a+1) := by
  induction a with
  | zero => rw [H_zero, H_succ, H_zero]; simp; omega
  | succ a ih =>
    calc
      p * H p (a+1) = p * H p a + (a+2) * p^(a+2) := by
        rw [H_succ p a, pow_succ p (a+1)]
        ring
      _ < H p (a+1) + (a+3) * p^(a+2) :=
        Nat.add_lt_add_of_lt_of_le ih (Nat.mul_le_mul_right _ (by omega))
      _ = H p (a+2) := (H_succ p (a+1)).symm

/-- The approximation weights are 6, 2 and 1. -/
def allowed (p a : ℕ) (u : Cell) : Prop :=
  u = ⟨a+1,1,6⟩ ∨ u = ⟨W p a,(p-1)^2,2⟩ ∨ u = ⟨H p a,p^a,1⟩

theorem prime_chain {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) :
    Chain (H p a) (p^a) (allowed p a) := by
  have hp0 : 0 < p := by omega
  have ht := H_gt_top hp0 ha
  have hw : W p a * p^a + 1 = (p-1)^2 * H p a := by
    rw [H_identity hp, mul_comm (W p a), add_comm]
  have hm : 0 < p-1 := by omega
  have hpos : 0 < H p a := lt_of_le_of_lt (Nat.zero_le _) ht
  refine ⟨hpos, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl) <;> dsimp <;> positivity
  · rintro _ (rfl | rfl | rfl) <;> dsimp <;> decide
  · rintro _ (rfl | rfl | rfl) <;> dsimp
    · simpa using ht.le
    · exact Nat.le_of_succ_le hw.le
    · exact (mul_comm _ _).le
  · rintro _ (rfl | rfl | rfl) hn <;> dsimp at *
    · simpa using ht
    · exact Nat.lt_of_succ_le hw.le
    · exact False.elim (hn rfl)
  · rintro _ (rfl | rfl | rfl) x hx <;> dsimp at hx
    · have hxp : p < x := by
        obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
        by_contra! hx'
        have h1 := (Nat.mul_le_mul_right (H p b) hx').trans_lt (H_shift p b)
        rw [one_mul, H_succ, mul_add] at hx
        change x * ((b+2)*p^(b+1)) + (H p b + (b+2)*p^(b+1)) ≤ _ at hx
        rw [add_comm (x * H p b), ← H_succ] at hx
        exact h1.not_ge (Nat.le_of_add_le_add_left hx)
      exact ⟨⟨W p a,(p-1)^2,2⟩, Or.inr (Or.inl rfl), 2, by decide,
        by dsimp; rw [one_mul]; exact Nat.pow_le_pow_left (by omega) _, by dsimp; decide⟩
    · have hxp : p^a < x := by
        have ht' := (Nat.mul_le_mul_right (p^a) (show 1 ≤ a+1 by omega)).trans_lt ht
        rw [one_mul] at ht'
        have hlow := Nat.mul_le_mul_right (H p a) (show 1 ≤ (p-1)^2 from pow_pos hm 2)
        rw [one_mul] at hlow
        rw [← hw, mul_add x _ 1, mul_one] at hx
        omega
      exact ⟨⟨H p a,p^a,1⟩, Or.inr (Or.inr rfl), 1, by decide,
        by dsimp; rw [pow_one]; exact hxp.le.trans (Nat.le_mul_of_pos_left _ (by positivity)),
        by dsimp; decide⟩
    · rw [mul_comm (H p a) (p^a)] at hx
      exact False.elim ((Nat.not_le_of_gt
        (Nat.lt_add_of_pos_right (Nat.mul_pos (pow_pos hp0 a) hpos))) hx)


open OeisSupportSplit

/-- Bound the height of any integral product of normalized moments. This
does not use primality, pairwise coprimality, or the fixed-point equation. -/
theorem integral_product {s : Finset ℕ} (hs : s.Nonempty)
    {e : ℕ → ℕ} {L : ℕ} (hL : 0 < L)
    (hp : ∀ p ∈ s, 2 ≤ p) (he : ∀ p ∈ s, 0 < e p)
    (hm : (∏ p ∈ s, H p (e p)) = L * (∏ p ∈ s, p ^ e p)) :
    (∏ p ∈ s, p ^ e p) ≤ (s.card * L)^(6^s.card-1) := by
  have ht := ProductHeight.bound hs hL hm
    (P := fun p => allowed p (e p)) (fun p h => prime_chain (hp p h) (he p h))
    (fun p => ⟨e p + 1,1,6⟩) (fun _ _ => Or.inl rfl)
  simp only [prod_const_one, mul_one, prod_const] at ht
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hs.card_pos hL)
  rwa [← pow_succ', Nat.sub_add_cancel (show 1 ≤ 6^s.card from pow_pos (by decide : 0 < (6 : ℕ)) _)]

theorem fixed_height {n : ℕ} (hn : 0 < n) (hr : 2 ≤ n.primeFactors.card)
    (h : moment n = n * (n.divisors.card + 1)) :
    n ≤ (n.primeFactors.card * (n.divisors.card+1)) ^ (6^n.primeFactors.card-1) := by
  have heq := fixed_expansion hn h
  rw [mul_comm, ← tau_expansion hn] at heq
  have hp : ∀ p ∈ n.primeFactors, 2 ≤ p :=
    fun _ hmem => (Nat.prime_of_mem_primeFactors hmem).two_le
  have hh := integral_product (card_pos.mp (by omega)) (Nat.succ_pos _) hp
    (fun _ hmem => exponent_pos hmem) heq
  rwa [← Nat.prod_primeFactors_pow_factorization hn.ne'] at hh

theorem rank_lt_min {n : ℕ} {p : ℕ} (hn : 0 < n)
    (hr : 2 ≤ n.primeFactors.card)
    (h : moment n = n * (n.divisors.card + 1))
    (hp : p ∈ n.primeFactors) :
    n.primeFactors.card < p ∧ n.divisors.card + 1 ≤ 2*p := by
  have hl := prime_lower hn h hr hp
  rw [← tau_expansion hn] at hl
  have hprod : 2^n.primeFactors.card ≤ n.divisors.card := by
    rw [tau_expansion hn, ← Finset.prod_const]
    exact prod_le_prod (fun q hq => Nat.succ_le_succ (exponent_pos hq))
  have hpow : n.primeFactors.card - 1 < 2^(n.primeFactors.card-1) := Nat.lt_two_pow_self
  have hmul := Nat.two_pow_succ (n.primeFactors.card-1)
  rw [Nat.sub_add_cancel (by omega)] at hmul
  omega

end OeisFixedSupport

/-!
# The exponent bound with coefficient two

A small divisor count can be handled directly. For a large divisor count
the least prime gives a stronger comparison with the height bound.
-/

namespace OeisFixedSupport

open OeisAltTwo Finset

theorem sum_succ_le_prod {ι : Type*} (s : Finset ι) (e : ι → ℕ) :
    (∑ i ∈ s, e i) + 1 ≤ ∏ i ∈ s, (e i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    apply le_trans _ (Nat.mul_le_mul_left (e i + 1) ih)
    rw [add_mul, mul_add, mul_one, one_mul]
    omega

theorem exponent_sum_sharp {n : ℕ} (hn : 0 < n) (hr : 2 ≤ n.primeFactors.card)
    (h : moment n = n * (n.divisors.card + 1)) :
    (∑ p ∈ n.primeFactors, n.factorization p) < 2 * (6^n.primeFactors.card-1) := by
  have hs : n.primeFactors.Nonempty := card_pos.mp (by omega)
  let m := n.primeFactors.min' hs
  have hm : m ∈ n.primeFactors := min'_mem _ _
  obtain ⟨hrm, hdm⟩ := rank_lt_min hn hr h hm
  have hm0 : 0 < m := by omega
  by_cases hsmall : m ≤ 2 * n.primeFactors.card
  · have hl := sum_succ_le_prod n.primeFactors n.factorization
    rw [← OeisSupportSplit.tau_expansion hn] at hl
    have hx : n.primeFactors.card - 1 < 2^(n.primeFactors.card-1) := Nat.lt_two_pow_self
    have hu := Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 6) (n.primeFactors.card-1)
    have he := pow_succ' (6:ℕ) (n.primeFactors.card-1)
    rw [Nat.sub_add_cancel (by omega)] at he
    omega
  have hbase : n.primeFactors.card * (n.divisors.card+1) < m^2 := by
    calc
      _ ≤ n.primeFactors.card * (2*m) := Nat.mul_le_mul_left _ hdm
      _ = 2 * n.primeFactors.card * m := by ring
      _ < m*m := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hsmall) hm0
      _ = m^2 := (sq m).symm
  have hm' : m ^ (∑ p ∈ n.primeFactors, n.factorization p) ≤ n := by
    rw [← prod_pow_eq_pow_sum]
    refine (prod_le_prod (g := fun p => p ^ n.factorization p) ?_).trans_eq
      (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    exact fun p hp => Nat.pow_le_pow_left (min'_le _ _ hp) _
  have hex : 1 < 6^n.primeFactors.card :=
    lt_of_lt_of_le (by decide : 1 < 6) (Nat.le_pow (by omega))
  have hh := (hm'.trans (fixed_height hn hr h)).trans_lt
    (Nat.pow_lt_pow_left hbase (by omega))
  rw [← pow_mul] at hh
  exact lt_of_not_ge fun hle => hh.not_ge (Nat.pow_le_pow_right hm0 hle)

end OeisFixedSupport

theorem Conjectures.Oeis.A245211SupportRegion :
    (by
  classical
  exact ∀ n : ℕ, 0 < n → n ≠ 21 →
    (∑ d ∈ n.properDivisors, d * d.divisors.card) = n →
    let r := n.primeFactors.card
    3 ≤ r ∧ (∑ p ∈ n.primeFactors, n.factorization p) < 2 * (6 ^ r - 1) ∧
      n ≤ (r * (n.divisors.card + 1)) ^ (6 ^ r - 1)) := by
  intro n hn h21 he
  have hr : 3 ≤ n.primeFactors.card := by
    by_contra! h
    exact h21 ((OeisAltTwo.fixed_on_two_primes n hn (by omega)).mp he)
  have hm := (OeisAltTwo.fixed_iff_moment hn).mp he
  rw [mul_comm] at hm
  exact ⟨hr, OeisFixedSupport.exponent_sum_sharp hn (by omega) hm,
    OeisFixedSupport.fixed_height hn (by omega) hm⟩

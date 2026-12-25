import Mathlib

/- SPDX-License-Identifier: Apache-2.0
   Counterexample n = 37581 reported by Ryan Opatka, SunOEIS,
   https://github.com/ryan-opatka/settled-conjectures/tree/main/SunOEIS
   Adapted from the A234361 checker by chorispora in goldbach-proofs,
   cd6088b4dfe97b8fefd49c88b1a91b13b423ef6b, itself adapted from the
   kernel certificate by tictaqqn, Left to Solve, pull request 334867.
   Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Apache License 2.0, see LICENSE.
   Changes: the sum of two powers, both totient divisors equal to two,
   new algebraic and Sophie Germain factors, independent range proofs
   and a fresh certificate for all 37580 possible splits. -/

namespace Sum37581

/-- force x f = f x, but the kernel must evaluate x to a literal before it continues with f. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) x (f 0) (fun y => f (Nat.succ y))

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-! ### Totient -/

/-- All primes below 317. -/
def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]

/-- The product of all primes below 317. -/
def primorial : ℕ := 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210

theorem small_primes : ∀ q < 19, q.Prime → q ∈ [2, 3, 5, 7, 11, 13, 17] := by
  decide +kernel

theorem prime_small {p : ℕ} (h2 : 2 ≤ p) (h3 : p < 361)
    (h : ∀ d ∈ [2, 3, 5, 7, 11, 13, 17], d ∣ p → d = p) : p.Prime := by
  by_contra hnp
  have hmf : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 19 := by
    by_contra hge
    have h19 : 19 ≤ p.minFac := by omega
    have h4 : 19 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left h19 2
    norm_num at h4
    omega
  have heq : p.minFac = p := h _ (small_primes _ hlt hmf) (Nat.minFac_dvd p)
  rw [heq] at hmf
  exact hnp hmf

theorem primes_check : ∀ p ∈ primes,
    2 ≤ p ∧ p < 361 ∧ ∀ d ∈ [2, 3, 5, 7, 11, 13, 17], d ∣ p → d = p := by
  decide +kernel

theorem primes_prime : ∀ p ∈ primes, p.Prime := fun p hp =>
  prime_small (primes_check p hp).1 (primes_check p hp).2.1 (primes_check p hp).2.2

theorem primorial_sieve : ∀ q < 317, q ∣ primorial ∨ q < 2 ∨
    ∃ d ∈ [2, 3, 5, 7, 11, 13, 17], d < q ∧ d ∣ q := by
  decide +kernel

theorem primorial_dvd (q : ℕ) (hq : q < 317) (hp : q.Prime) : q ∣ primorial := by
  rcases primorial_sieve q hq with h | h | ⟨d, hd, hlt, hdvd⟩
  · exact h
  · exact absurd hp.two_le (by omega)
  · rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
    · rw [h1] at hd
      exact absurd hd (by decide)
    · omega

theorem prime_of_gcd {m : ℕ} (h1 : 1 < m) (h2 : m < 100489) (hg : Nat.gcd m primorial = 1) :
    m.Prime := by
  by_contra hnp
  have hmf : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : m.minFac < 317 := by
    by_contra hge
    have h317 : 317 ≤ m.minFac := by omega
    have h3 : 317 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h317 2
    norm_num at h3
    omega
  have hd : m.minFac ∣ Nat.gcd m primorial :=
    Nat.dvd_gcd (Nat.minFac_dvd m) (primorial_dvd _ hlt hmf)
  rw [hg] at hd
  exact hmf.one_lt.ne' (Nat.dvd_one.mp hd)

/-- Bit number p of primeMask is set exactly when p is a prime below 317. -/
def primeMask : ℕ := 21120004936653797289958996836891782508097199337656493839345182062015381233175407211930446342316

theorem primeMask_check : ∀ m < 317, Nat.land (Nat.shiftRight primeMask m) 1 = 1 →
    2 ≤ m ∧ m < 361 ∧ ∀ d ∈ [2, 3, 5, 7, 11, 13, 17], d ∣ m → d = m := by
  decide +kernel

/-- The totient of m if m = 1 or m is recognised as a prime (either no prime factor below 317 and
m < 317 ^ 2, or m < 317 and its bit in primeMask is set), and 0 otherwise.  (Written with cond,
Nat.beq, Nat.ble and the bare Nat operations: the kernel evaluates these directly; an if on a
decidable proposition is several times slower.) -/
def totBase (m : ℕ) : ℕ :=
  cond (Nat.beq m 1) 1
    (cond (Nat.beq (Nat.gcd m primorial) 1) (cond (Nat.ble 100489 m) 0 (Nat.sub m 1))
      (cond (Nat.ble m 316)
        (cond (Nat.beq (Nat.land (Nat.shiftRight primeMask m) 1) 1) (Nat.sub m 1) 0) 0))

theorem totBase_sound (m : ℕ) (h : totBase m ≠ 0) : Nat.totient m = totBase m := by
  unfold totBase at h ⊢
  cases h1 : Nat.beq m 1 with
  | true =>
    rw [Nat.eq_of_beq_eq_true h1]
    exact Nat.totient_one
  | false =>
    rw [h1, cond_false] at h
    rw [cond_false]
    cases h2 : Nat.beq (Nat.gcd m primorial) 1 with
    | false =>
      rw [h2, cond_false] at h
      rw [cond_false]
      cases h5 : Nat.ble m 316 with
      | false => rw [h5] at h; exact absurd rfl h
      | true =>
        rw [h5, cond_true] at h
        rw [cond_true]
        cases h6 : Nat.beq (Nat.land (Nat.shiftRight primeMask m) 1) 1 with
        | false => rw [h6] at h; exact absurd rfl h
        | true =>
          rw [cond_true]
          have hle : m ≤ 316 := Nat.le_of_ble_eq_true h5
          obtain ⟨h7, h8, h9⟩ := primeMask_check m (by omega) (Nat.eq_of_beq_eq_true h6)
          exact Nat.totient_prime (prime_small h7 h8 h9)
    | true =>
      rw [h2, cond_true] at h
      rw [cond_true]
      cases h3 : Nat.ble 100489 m with
      | true => rw [h3] at h; exact absurd rfl h
      | false =>
        rw [cond_false]
        have hg : Nat.gcd m primorial = 1 := Nat.eq_of_beq_eq_true h2
        have hm1 : m ≠ 1 := Nat.ne_of_beq_eq_false h1
        have hlt : m < 100489 := by
          have h4 : ¬ (100489 ≤ m) := fun hle => by
            rw [Nat.ble_eq_true_of_le hle] at h3
            exact Bool.noConfusion h3
          omega
        have hm : 1 < m := by
          rcases Nat.lt_or_ge 1 m with h' | h'
          · exact h'
          · have h0 : m = 0 := by omega
            rw [h0, Nat.gcd_zero_left] at hg
            exact absurd hg (by decide)
        exact Nat.totient_prime (prime_of_gcd hm hlt hg)

/-- pe - pe / p is the totient of pe when pe divides a power of the prime p. -/
theorem totient_of_dvd_prime_pow {p pe j : ℕ} (hp : p.Prime) (h : pe ∣ p ^ j) :
    Nat.totient pe = pe - pe / p := by
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp h
  cases i with
  | zero => rw [pow_zero, Nat.totient_one, Nat.div_eq_of_lt hp.one_lt, Nat.sub_zero]
  | succ i =>
    rw [Nat.totient_prime_pow_succ hp, pow_succ, Nat.mul_div_cancel _ hp.pos, Nat.mul_sub_one]

/-- Splits m = pe * q, where pe (a power of the prime p) must be coprime to q, multiplies acc by
the totient of pe and finishes with totBase q or continues with k on q.  0 means failure. -/
def strip (p pe m acc : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  force (Nat.div m pe) fun q =>
    cond (Nat.beq (Nat.gcd pe q) 1)
      (force (Nat.mul acc (Nat.sub pe (Nat.div pe p))) fun acc' =>
        force (totBase q) fun t => cond (Nat.ble 1 t) (Nat.mul acc' t) (k q acc'))
      0

/-- totA ps m acc = acc * totient m, by trial division by the primes of the list ps (structural
recursion on the list); the value 0 means failure. -/
def totA : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | p :: rest, m, acc =>
    force (Nat.gcd m (Nat.pow p 17)) fun pe =>
      cond (Nat.beq pe 1) (totA rest m acc) (strip p pe m acc (totA rest))

theorem totA_sound : ∀ (ps : List ℕ) (m acc : ℕ), (∀ p ∈ ps, p.Prime) → totA ps m acc ≠ 0 →
    totA ps m acc = acc * Nat.totient m := by
  intro ps
  induction ps with
  | nil => intro m acc _ h; exact absurd rfl h
  | cons p rest ih =>
    intro m acc hps h
    have hp : p.Prime := hps p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.Prime := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    rw [totA, force_eq] at h ⊢
    cases h1 : Nat.beq (Nat.gcd m (Nat.pow p 17)) 1 with
    | true =>
      rw [h1] at h
      exact ih m acc hrest h
    | false =>
      rw [h1] at h
      have hpe : Nat.totient (Nat.gcd m (Nat.pow p 17)) =
          Nat.gcd m (Nat.pow p 17) - Nat.gcd m (Nat.pow p 17) / p :=
        totient_of_dvd_prime_pow hp (Nat.gcd_dvd_right m (p ^ 17))
      have hm : Nat.gcd m (Nat.pow p 17) * (m / Nat.gcd m (Nat.pow p 17)) = m :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left m _)
      generalize Nat.gcd m (Nat.pow p 17) = pe at h hpe hm ⊢
      show strip p pe m acc (totA rest) = _
      have h' : strip p pe m acc (totA rest) ≠ 0 := h
      unfold strip at h' ⊢
      rw [force_eq] at h' ⊢
      cases h2 : Nat.beq (Nat.gcd pe (Nat.div m pe)) 1 with
      | false => rw [h2] at h'; exact absurd rfl h'
      | true =>
        rw [h2, cond_true, force_eq, force_eq] at h'
        rw [cond_true, force_eq, force_eq]
        have hcop : Nat.Coprime pe (m / pe) := Nat.eq_of_beq_eq_true h2
        have hphi : Nat.totient m = (pe - pe / p) * Nat.totient (m / pe) := by
          conv_lhs => rw [← hm]
          rw [Nat.totient_mul hcop, hpe]
        rw [hphi, ← Nat.mul_assoc]
        cases h3 : Nat.ble 1 (totBase (Nat.div m pe)) with
        | true =>
          have h0 : totBase (m / pe) ≠ 0 := by
            have h4 : 1 ≤ totBase (m / pe) := Nat.le_of_ble_eq_true h3
            omega
          rw [cond_true]
          show acc * (pe - pe / p) * totBase (m / pe) = acc * (pe - pe / p) * Nat.totient (m / pe)
          rw [totBase_sound _ h0]
        | false =>
          rw [h3, cond_false] at h'
          rw [cond_false]
          exact ih _ _ hrest h'

/-- Kernel-friendly totient: phi m = Nat.totient m unless phi m = 0. -/
def phi (m : ℕ) : ℕ :=
  force (totBase m) fun t => cond (Nat.ble 1 t) t (totA primes m 1)

theorem phi_sound (m : ℕ) (h : phi m ≠ 0) : Nat.totient m = phi m := by
  unfold phi at h ⊢
  rw [force_eq] at h ⊢
  cases h1 : Nat.ble 1 (totBase m) with
  | true =>
    have h0 : totBase m ≠ 0 := by
      have := Nat.le_of_ble_eq_true h1
      omega
    exact totBase_sound m h0
  | false =>
    rw [h1] at h
    show _ = totA primes m 1
    rw [totA_sound primes m 1 primes_prime h, Nat.one_mul]

/-! ### Modular exponentiation (left to right, windows of 8 bits, 64 bits in each step) -/

/-- x ^ 256 % N as eight nested squarings. -/
def sq8 (x N : ℕ) : ℕ :=
  Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
    (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow x 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2)
    N) 2) N

theorem sq8_eq (x N : ℕ) : sq8 x N = x ^ 256 % N := by
  have h : ∀ y k : ℕ, Nat.mod (Nat.pow (y ^ k % N) 2) N = y ^ (k * 2) % N := by
    intro y k
    show (y ^ k % N) ^ 2 % N = y ^ (k * 2) % N
    rw [← Nat.pow_mod, ← pow_mul]
  have h0 : Nat.mod (Nat.pow x 2) N = x ^ 2 % N := rfl
  unfold sq8
  rw [h0, h, h, h, h, h, h, h]

/-- One window: x ^ 256 * w ^ d % N, where d is the base 256 digit of e at bit position s. -/
def powStep (w e N s x : ℕ) : ℕ :=
  Nat.mod (Nat.mul (sq8 x N) (Nat.pow w (Nat.mod (Nat.shiftRight e s) 256))) N

theorem powStep_eq (w e N i x : ℕ) :
    powStep w e N (8 * i) x = x ^ 256 * w ^ (e / 256 ^ i % 256) % N := by
  have hs : Nat.shiftRight e (8 * i) = e / 256 ^ i := by
    show e >>> (8 * i) = e / 256 ^ i
    rw [Nat.shiftRight_eq_div_pow, pow_mul]
    norm_num
  show sq8 x N * w ^ (Nat.shiftRight e (8 * i) % 256) % N = _
  rw [hs, sq8_eq]
  exact (Nat.mod_modEq (x ^ 256) N).mul_right _

/-- The invariant of the left to right exponentiation across one window. -/
theorem powStep_modEq (w e N i i' s x : ℕ) (hs : s = 8 * i) (hi : i' = i + 1) :
    powStep w e N s x ^ 256 ^ i * w ^ (e % 256 ^ i) ≡ x ^ 256 ^ i' * w ^ (e % 256 ^ i') [MOD N] := by
  subst hs hi
  rw [powStep_eq]
  have h1 : (x ^ 256 * w ^ (e / 256 ^ i % 256) % N) ^ 256 ^ i ≡
      (x ^ 256 * w ^ (e / 256 ^ i % 256)) ^ 256 ^ i [MOD N] := (Nat.mod_modEq _ _).pow _
  refine (h1.mul_right _).trans ?_
  rw [Nat.mod_pow_succ]
  have h2 : (x ^ 256 * w ^ (e / 256 ^ i % 256)) ^ 256 ^ i * w ^ (e % 256 ^ i) =
      x ^ 256 ^ (i + 1) * w ^ (e % 256 ^ i + 256 ^ i * (e / 256 ^ i % 256)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ, pow_add, mul_assoc,
      Nat.mul_comm (256 ^ i) 256, Nat.mul_comm (e / 256 ^ i % 256) (256 ^ i),
      Nat.mul_comm (w ^ (256 ^ i * (e / 256 ^ i % 256)))]
  rw [h2]

/-- Eight windows (64 bits of the exponent, from bit 64 * j + 63 down to bit 64 * j), written
out with the bare Nat operations so that the kernel evaluates one step without unfolding any
definition.  It equals eight nested powStep, see powStep8_eq. -/
def powStep8 (w e N j acc : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.mul
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.mul (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.mul
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.mul (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
  (Nat.mod (Nat.pow (Nat.mod (Nat.pow acc 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) (Nat.pow
  w (Nat.mod (Nat.shiftRight e (Nat.add (Nat.mul 64 j) 56)) 256))) N) 2) N) 2) N) 2) N) 2) N) 2)
  N) 2) N) 2) N) 2) N) (Nat.pow w (Nat.mod (Nat.shiftRight e (Nat.add (Nat.mul 64 j) 48)) 256)))
  N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) (Nat.pow w (Nat.mod (Nat.shiftRight e
  (Nat.add (Nat.mul 64 j) 40)) 256))) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) (Nat.pow
  w (Nat.mod (Nat.shiftRight e (Nat.add (Nat.mul 64 j) 32)) 256))) N) 2) N) 2) N) 2) N) 2) N) 2)
  N) 2) N) 2) N) 2) N) (Nat.pow w (Nat.mod (Nat.shiftRight e (Nat.add (Nat.mul 64 j) 24)) 256)))
  N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) (Nat.pow w (Nat.mod (Nat.shiftRight e
  (Nat.add (Nat.mul 64 j) 16)) 256))) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) 2) N) (Nat.pow
  w (Nat.mod (Nat.shiftRight e (Nat.add (Nat.mul 64 j) 8)) 256))) N) 2) N) 2) N) 2) N) 2) N) 2) N)
  2) N) 2) N) 2) N) (Nat.pow w (Nat.mod (Nat.shiftRight e (Nat.mul 64 j)) 256))) N

theorem powStep8_eq (w e N j acc : ℕ) :
    powStep8 w e N j acc =
      powStep w e N (Nat.mul 64 j) (powStep w e N (Nat.add (Nat.mul 64 j) 8) (powStep w e N
      (Nat.add (Nat.mul 64 j) 16) (powStep w e N (Nat.add (Nat.mul 64 j) 24) (powStep w e N
      (Nat.add (Nat.mul 64 j) 32) (powStep w e N (Nat.add (Nat.mul 64 j) 40) (powStep w e N
      (Nat.add (Nat.mul 64 j) 48) (powStep w e N (Nat.add (Nat.mul 64 j) 56) acc))))))) := rfl

/-- powLoop w e N j acc = acc ^ 256 ^ (8 * j) * w ^ (e % 256 ^ (8 * j)) modulo N: the lowest
64 * j bits of the exponent e, processed from the top, 64 bits in each step.  The accumulator is
forced to a literal after every step. -/
def powLoop (w e N : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc => force (powStep8 w e N j acc) (powLoop w e N j)

theorem powLoop_modEq (w e N : ℕ) :
    ∀ j acc, powLoop w e N j acc ≡ acc ^ 256 ^ (8 * j) * w ^ (e % 256 ^ (8 * j)) [MOD N] := by
  intro j
  induction j with
  | zero =>
    intro acc
    rw [powLoop, Nat.mul_zero, pow_zero, pow_one, Nat.mod_one, pow_zero, mul_one]
  | succ j ih =>
    intro acc
    rw [powLoop, force_eq]
    refine (ih _).trans ?_
    rw [powStep8_eq]
    have e0 : Nat.mul 64 j = 8 * (8 * j) := by show 64 * j = _; omega
    have e1 : Nat.add (Nat.mul 64 j) 8 = 8 * (8 * j + 1) := by show 64 * j + 8 = _; omega
    have e2 : Nat.add (Nat.mul 64 j) 16 = 8 * (8 * j + 2) := by show 64 * j + 16 = _; omega
    have e3 : Nat.add (Nat.mul 64 j) 24 = 8 * (8 * j + 3) := by show 64 * j + 24 = _; omega
    have e4 : Nat.add (Nat.mul 64 j) 32 = 8 * (8 * j + 4) := by show 64 * j + 32 = _; omega
    have e5 : Nat.add (Nat.mul 64 j) 40 = 8 * (8 * j + 5) := by show 64 * j + 40 = _; omega
    have e6 : Nat.add (Nat.mul 64 j) 48 = 8 * (8 * j + 6) := by show 64 * j + 48 = _; omega
    have e7 : Nat.add (Nat.mul 64 j) 56 = 8 * (8 * j + 7) := by show 64 * j + 56 = _; omega
    refine (powStep_modEq w e N (8 * j) (8 * j + 1) _ _ e0 rfl).trans ?_
    refine (powStep_modEq w e N (8 * j + 1) (8 * j + 2) _ _ e1 rfl).trans ?_
    refine (powStep_modEq w e N (8 * j + 2) (8 * j + 3) _ _ e2 rfl).trans ?_
    refine (powStep_modEq w e N (8 * j + 3) (8 * j + 4) _ _ e3 rfl).trans ?_
    refine (powStep_modEq w e N (8 * j + 4) (8 * j + 5) _ _ e4 rfl).trans ?_
    refine (powStep_modEq w e N (8 * j + 5) (8 * j + 6) _ _ e5 rfl).trans ?_
    refine (powStep_modEq w e N (8 * j + 6) (8 * j + 7) _ _ e6 rfl).trans ?_
    exact powStep_modEq w e N (8 * j + 7) (8 * (j + 1)) _ _ e7 (by omega)

/-- w ^ e % N, computed with J steps of 64 bits; correct when e < 256 ^ (8 * J). -/
def powMod (w e N J : ℕ) : ℕ := Nat.mod (powLoop w e N J 1) N

theorem powMod_eq (w e N J : ℕ) (h : e < 256 ^ (8 * J)) : powMod w e N J = w ^ e % N := by
  have h1 := powLoop_modEq w e N J 1
  rw [Nat.mod_eq_of_lt h, one_pow, one_mul] at h1
  exact h1

theorem not_prime_of_fermat {N w : ℕ} (h0 : 0 < w) (h1 : w < N) (h : w ^ (N - 1) % N ≠ 1) :
    ¬ N.Prime := by
  intro hp
  have hc : Nat.Coprime w N :=
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt h0 h1)).symm
  have h2 : w ^ (N - 1) ≡ 1 [MOD N] := by
    have h3 := Nat.ModEq.pow_totient hc
    rwa [Nat.totient_prime hp] at h3
  have h4 : w ^ (N - 1) % N = 1 % N := h2
  rw [Nat.mod_eq_of_lt hp.one_lt] at h4
  exact h h4


def nOf (a b : ℕ) : ℕ := Nat.add (Nat.pow 2 a) (Nat.pow 3 b)

theorem nOf_eq (a b : ℕ) : nOf a b = 2 ^ a + 3 ^ b := rfl

/-- Fermat test: true means that w is a Fermat witness for N, hence N is not prime.  J is the
number of 64 bit steps used for the exponent N - 1, which must be below 2 ^ (64 * J). -/
def fermatWit (w N J : ℕ) : Bool :=
  Nat.ble 1 w && (Nat.blt w N && (Nat.blt (Nat.sub N 1) (Nat.pow 256 (Nat.mul 8 J)) &&
    !(Nat.beq (powMod w (Nat.sub N 1) N J) 1)))

theorem fermatWit_sound (w N J : ℕ) (h : fermatWit w N J = true) : ¬ N.Prime := by
  unfold fermatWit at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' : 1 ≤ w := Nat.le_of_ble_eq_true h1
  have h2' : w < N := Nat.le_of_ble_eq_true h2
  have h3' : N - 1 < 256 ^ (8 * J) := Nat.le_of_ble_eq_true h3
  have h4' : powMod w (N - 1) N J ≠ 1 := Nat.ne_of_beq_eq_false h4
  rw [powMod_eq _ _ _ _ h3'] at h4'
  exact not_prime_of_fermat h1' h2' h4'


/-- For 4 x^4 + y^4 take the larger of the Sophie Germain factors. -/
def facAur (a b : ℕ) : ℕ :=
  let x := Nat.pow 2 (Nat.div (Nat.sub a 2) 4)
  let y := Nat.pow 3 (Nat.div b 4)
  Nat.add (Nat.pow (Nat.add x y) 2) (Nat.pow x 2)

def facAlg (a b d : ℕ) : ℕ :=
  Nat.add (Nat.pow 2 (Nat.div a d)) (Nat.pow 3 (Nat.div b d))

/-- The candidate factor named by the witness w (the checker tests that it really is a factor):
w = 1: facAur a b;  w even and w > 2: facAlg a b (w - 1);  otherwise w itself. -/
def facOf (a b w : ℕ) : ℕ :=
  cond (Nat.beq w 1) (facAur a b)
    (cond (Nat.beq (Nat.mod w 2) 0 && Nat.ble 3 w) (facAlg a b (Nat.sub w 1)) w)

/-- cert a b w = true certifies that 2 ^ a + 3 ^ b is not prime: either the candidate factor
is a proper divisor, or w is a Fermat witness. -/
def cert (a b w : ℕ) : Bool :=
  (Nat.ble 2 (facOf a b w) && (Nat.blt (facOf a b w) (nOf a b) &&
    Nat.beq (Nat.mod (nOf a b) (facOf a b w)) 0)) ||
  fermatWit w (nOf a b) (Nat.add (Nat.add (Nat.div a 64) (Nat.div b 40)) 2)

theorem cert_sound (a b w : ℕ) (h : cert a b w = true) : ¬ (2 ^ a + 3 ^ b).Prime := by
  unfold cert at h
  rw [← nOf_eq]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · have h1' : 2 ≤ facOf a b w := Nat.le_of_ble_eq_true h1
    have h2' : facOf a b w < nOf a b := Nat.le_of_ble_eq_true h2
    have h3' : nOf a b % facOf a b w = 0 := Nat.eq_of_beq_eq_true h3
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h3') h1' h2'
  · exact fermatWit_sound _ _ _ h

/-! ### The checker -/

/-- k is not a good value for n. -/
def Good (n k : ℕ) : Prop :=
  ∀ a b : ℕ, Nat.totient k = 2 * a → Nat.totient (n - k) = 2 * b → ¬ (2 ^ a + 3 ^ b).Prime

/-- Check of one k with witness w.  w = 0: the divisibility conditions fail;
otherwise w is a witness for cert. -/
def checkOne (n k w : ℕ) : Bool :=
  force (phi k) fun tk =>
    force (phi (Nat.sub n k)) fun tn =>
      Nat.ble 1 tk && (Nat.ble 1 tn &&
        cond (Nat.beq w 0)
          (!(Nat.beq (Nat.mod tk 2) 0 && Nat.beq (Nat.mod tn 2) 0))
          (cert (Nat.div tk 2) (Nat.div tn 2) w))

theorem checkOne_sound (n k w : ℕ) (h : checkOne n k w = true) : Good n k := by
  unfold checkOne at h
  rw [force_eq, force_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hk, hn, h⟩ := h
  have hk' : phi k ≠ 0 := by
    have h1 : 1 ≤ phi k := Nat.le_of_ble_eq_true hk
    omega
  have hn' : phi (n - k) ≠ 0 := by
    have h1 : 1 ≤ phi (n - k) := Nat.le_of_ble_eq_true hn
    omega
  intro a b ha hb
  rw [phi_sound k hk'] at ha
  rw [phi_sound (n - k) hn'] at hb
  cases hw : Nat.beq w 0 with
  | true =>
    rw [hw, cond_true] at h
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h
    rcases h with h | h
    · have h1 : phi k % 2 ≠ 0 := Nat.ne_of_beq_eq_false h
      omega
    · have h1 : phi (n - k) % 2 ≠ 0 := Nat.ne_of_beq_eq_false h
      omega
  | false =>
    rw [hw, cond_false] at h
    have ha' : Nat.div (phi k) 2 = a := by
      show phi k / 2 = a
      omega
    have hb' : Nat.div (phi (Nat.sub n k)) 2 = b := by
      show phi (n - k) / 2 = b
      omega
    rw [ha', hb'] at h
    exact cert_sound a b w h

/-- Checks k = lo, lo + 1, ... against the witness list and that the list ends exactly at hi. -/
def checkRange (n hi : ℕ) : ℕ → List ℕ → Bool
  | k, [] => Nat.beq k hi
  | k, w :: ws => checkOne n k w && checkRange n hi (Nat.succ k) ws

theorem checkRange_sound (n hi : ℕ) : ∀ (ws : List ℕ) (lo : ℕ), checkRange n hi lo ws = true →
    ∀ k, lo ≤ k → k < hi → Good n k := by
  intro ws
  induction ws with
  | nil =>
    intro lo h k h1 h2
    have h3 : lo = hi := Nat.eq_of_beq_eq_true h
    omega
  | cons w ws ih =>
    intro lo h k h1 h2
    rw [checkRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · rw [← h3]; exact checkOne_sound n lo w h.1
    · exact ih (Nat.succ lo) h.2 k h3 h2


structure Span (lo hi : ℕ) : Type where
  valid : ∀ k, lo ≤ k → k < hi → Good 37581 k

def Span.start (lo : ℕ) : Span lo lo := ⟨fun _ hl hh => (Nat.not_lt_of_ge hl hh).elim⟩

def Span.step {lo mid hi : ℕ} (c : Span lo mid) (ws : List ℕ)
    (h : checkRange 37581 hi mid ws = true) : Span lo hi :=
  ⟨fun k hl hh => if ht : k < mid then c.valid k hl ht
    else checkRange_sound 37581 hi ws mid h k (Nat.le_of_not_lt ht) hh⟩

def Span.merge {lo mid hi : ℕ} (s : Span lo mid) (t : Span mid hi) : Span lo hi :=
  ⟨fun k hl hh => if ht : k < mid then s.valid k hl ht else t.valid k (Nat.le_of_not_lt ht) hh⟩

end Sum37581

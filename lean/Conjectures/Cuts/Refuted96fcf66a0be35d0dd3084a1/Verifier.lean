import Mathlib
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Verifier

/-
A234309. Counterexample, certificate data and Fermat lemma by Dev Pratap Singh.
https://github.com/DevSingh05/oeis-a234309
Adapted the modular powering loop, totient evaluation and interval proof.
MIT License

Copyright (c) 2026 Dev Pratap Singh

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace Cut43295

/-- `force f x = f x`, but written so that the kernel evaluates `x` to a numeral before
calling `f`. -/
def force {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | t + 1 => f (t + 1)

theorem force_eq {α : Type} (f : ℕ → α) (x : ℕ) : force f x = f x := by cases x <;> rfl

/- ## Repeated squaring -/

/-- `a ↦ a^2 % m`, `i` times. -/
def sqTail (m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | i + 1, a => force (sqTail m i) (a * a % m)

theorem sqTail_modEq (m : ℕ) : ∀ i a, sqTail m i a ≡ a ^ 2 ^ i [MOD m] := by
  intro i
  induction i with
  | zero => intro a; simp [sqTail, Nat.ModEq]
  | succ i ih =>
    intro a
    rw [sqTail, force_eq]
    refine (ih _).trans ?_
    have h : a * a % m ≡ a * a [MOD m] := Nat.mod_modEq _ _
    calc (a * a % m) ^ 2 ^ i ≡ (a * a) ^ 2 ^ i [MOD m] := h.pow _
      _ = a ^ 2 ^ (i + 1) := by rw [← pow_two, ← pow_mul, pow_succ, mul_comm]


def batches (m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | i + 1, a => force (batches m i) (Sum37581.sq8 a m)

theorem batches_spec (m : ℕ) : ∀ i a, batches m i a ≡ a ^ 2 ^ (8 * i) [MOD m] := by
  intro i
  induction i with
  | zero => intro a; simp [batches, Nat.ModEq]
  | succ i ih =>
    intro a
    rw [batches, force_eq, Sum37581.sq8_eq]
    refine (ih _).trans ?_
    have hh : a ^ 256 % m ≡ a ^ 256 [MOD m] := Nat.mod_modEq _ _
    refine (hh.pow (2 ^ (8 * i))).trans ?_
    rw [← pow_mul, show 8 * (i + 1) = 8 + 8 * i by omega, pow_add] <;> rfl

def sqLoop (m i a : ℕ) : ℕ :=
  force (sqTail m (i % 8)) (batches m (i / 8) a)

theorem sqLoop_modEq (m i a : ℕ) : sqLoop m i a ≡ a ^ 2 ^ i [MOD m] := by
  rw [sqLoop, force_eq]
  refine (sqTail_modEq _ _ _).trans ?_
  refine ((batches_spec m (i / 8) a).pow (2 ^ (i % 8))).trans ?_
  rw [← pow_mul, ← pow_add, Nat.div_add_mod] <;> rfl

/- ## The Fermat test for `2^(lo+d) + 2^lo - 1` -/

/-- `true` means: `N = 2^(lo+d) + 2^lo - 1` is greater than `b > 0` and `b^(N+1)` is not `b^2`
mod `N`. Here `b^(N+1) = b^(2^lo) * b^(2^(lo+d))` is computed by `lo + d` squarings. -/
def fermatBad (b lo d : ℕ) : Bool :=
  force (fun N =>
    force (fun a =>
      force (fun c => decide (0 < b) && decide (b < N) && (a * c % N != b * b % N)) (sqLoop N d a))
      (sqLoop N lo b))
    (2 ^ (lo + d) + 2 ^ lo - 1)

theorem not_prime_of_fermatBad {b lo d : ℕ} (h : fermatBad b lo d = true) :
    ¬ (2 ^ (lo + d) + 2 ^ lo - 1).Prime := by
  intro hp
  simp only [fermatBad, force_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hb0, hbN⟩, hne⟩ := h
  set N := 2 ^ (lo + d) + 2 ^ lo - 1 with hN
  have hpos1 : 0 < 2 ^ (lo + d) := Nat.pow_pos (by norm_num)
  have hpos2 : 0 < 2 ^ lo := Nat.pow_pos (by norm_num)
  have hN1 : N + 1 = 2 ^ lo + 2 ^ (lo + d) := by omega
  have ha : sqLoop N lo b ≡ b ^ 2 ^ lo [MOD N] := sqLoop_modEq N lo b
  have hc : sqLoop N d (sqLoop N lo b) ≡ b ^ 2 ^ (lo + d) [MOD N] := by
    refine (sqLoop_modEq N d _).trans ?_
    calc sqLoop N lo b ^ 2 ^ d ≡ (b ^ 2 ^ lo) ^ 2 ^ d [MOD N] := ha.pow _
      _ = b ^ 2 ^ (lo + d) := by rw [← pow_mul, ← pow_add]
  have hprod : sqLoop N lo b * sqLoop N d (sqLoop N lo b) ≡ b ^ (N + 1) [MOD N] := by
    rw [hN1, pow_add]; exact ha.mul hc
  have hf : b ^ (N + 1) ≡ b * b [MOD N] := by
    have hcop : Nat.Coprime b N :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => by
        have := Nat.le_of_dvd hb0 hd; omega).symm
    have h1 : b ^ (N - 1) ≡ 1 [MOD N] := by
      have := Nat.ModEq.pow_totient hcop
      rwa [Nat.totient_prime hp] at this
    have h3 : b ^ (N + 1) = b ^ (N - 1) * (b * b) := by
      rw [show N + 1 = (N - 1) + 2 by omega, pow_add, pow_two]
    rw [h3]
    simpa using h1.mul_right (b * b)
  exact hne (hprod.trans hf)

/- ## Compositeness certificates for `2^x + 2^y - 1` -/

/-- The Fermat test to base `b` for `2^x + 2^y - 1`, whichever of `x`, `y` is larger. -/
def fermatXY (b x y : ℕ) : Bool :=
  if y ≤ x then fermatBad b y (x - y) else fermatBad b x (y - x)

theorem not_prime_of_fermatXY {b x y : ℕ} (h : fermatXY b x y = true) :
    ¬ (2 ^ x + 2 ^ y - 1).Prime := by
  unfold fermatXY at h
  split_ifs at h with hxy
  · have := not_prime_of_fermatBad h
    rwa [show y + (x - y) = x by omega] at this
  · have := not_prime_of_fermatBad h
    rwa [show x + (y - x) = y by omega, add_comm (2 ^ y)] at this

/-- Certificate check for `2^x + 2^y - 1` is not prime: `q = 0` asks for the Fermat test to
base 2, `q = 1` to base 3 (needed when `x = y`: a Mersenne number `2^(x+1) - 1` with `x + 1` prime
passes the base-2 test), and any other `q` must be a nontrivial divisor. -/
def certOK (x y q : ℕ) : Bool :=
  if q = 0 then fermatXY 2 x y
  else if q = 1 then fermatXY 3 x y
  else force (fun N => decide (q < N) && (N % q == 0)) (2 ^ x + 2 ^ y - 1)

theorem not_prime_of_certOK {x y q : ℕ} (h : certOK x y q = true) :
    ¬ (2 ^ x + 2 ^ y - 1).Prime := by
  unfold certOK at h
  split_ifs at h with hq0 hq1
  · exact not_prime_of_fermatXY h
  · exact not_prime_of_fermatXY h
  · intro hp
    simp only [force_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨h2, h3⟩ := h
    have hdvd : q ∣ 2 ^ x + 2 ^ y - 1 := Nat.dvd_of_mod_eq_zero h3
    rcases (Nat.dvd_prime hp).1 hdvd with h | h <;> omega


def Good (n k : ℕ) : Prop :=
  ¬ (2 ^ Nat.totient k + 2 ^ Nat.totient (n - k) - 1).Prime

def checkOne (n k w : ℕ) : Bool :=
  Sum37581.force (Sum37581.phi k) fun tk =>
    Sum37581.force (Sum37581.phi (Nat.sub n k)) fun tn =>
      Nat.ble 1 tk && (Nat.ble 1 tn && certOK tk tn w)

theorem checkOne_sound (n k w : ℕ) (h : checkOne n k w = true) : Good n k := by
  unfold checkOne at h
  rw [Sum37581.force_eq, Sum37581.force_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hk, hn, h⟩ := h
  have hk' : Sum37581.phi k ≠ 0 := Nat.ne_of_gt (Nat.le_of_ble_eq_true hk)
  have hn' : Sum37581.phi (n - k) ≠ 0 := Nat.ne_of_gt (Nat.le_of_ble_eq_true hn)
  unfold Good
  rw [Sum37581.phi_sound k hk', Sum37581.phi_sound (n-k) hn']
  exact not_prime_of_certOK h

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
  valid : ∀ k, lo ≤ k → k < hi → Good 43295 k

def Span.start (lo : ℕ) : Span lo lo := ⟨fun _ hl hh => (Nat.not_lt_of_ge hl hh).elim⟩

def Span.step {lo mid hi : ℕ} (c : Span lo mid) (ws : List ℕ)
    (h : checkRange 43295 hi mid ws = true) : Span lo hi :=
  ⟨fun k hl hh => if ht : k < mid then c.valid k hl ht
    else checkRange_sound 43295 hi ws mid h k (Nat.le_of_not_lt ht) hh⟩

def Span.merge {lo mid hi : ℕ} (s : Span lo mid) (t : Span mid hi) : Span lo hi :=
  ⟨fun k hl hh => if ht : k < mid then s.valid k hl ht else t.valid k (Nat.le_of_not_lt ht) hh⟩

end Cut43295

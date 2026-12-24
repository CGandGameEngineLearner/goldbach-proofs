import Mathlib

/- In any commutative ring where Fₙ = 1 for an odd n, the Lucas trace s at n
is an involution. Consequently stepping through Fibonacci numbers in strides of
n preserves every odd term. This yields a Euclidean algorithm on exponents. -/
namespace FibonacciStride
open Nat
variable {R : Type*} [CommRing R]

lemma determinant (n : ℕ) :
    (fib (n+1) : R)^2 - fib n * (fib (n+1) : R) - (fib n : R)^2 = (-1 : R)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ + 1 = n + 2 from rfl, fib_add_two, Nat.cast_add, pow_succ (-1 : R), ← ih]
    ring

lemma step {n : ℕ} (h : (fib n : R) = 1) (u : ℕ) :
    (fib (u+n) : R) = fib (u+1) + ((fib (n+1) : R) - 1) * fib u := by
  have a : (fib (u+n+1) : R) = fib u + (fib (u+1) : R) * fib (n+1) := by
    rw [fib_add]; push_cast; rw [h, mul_one]
  have b := congrArg (Nat.cast : ℕ → R) (fib_add (u+1) n)
  rw [show u+1+n+1 = u+n+2 by omega, fib_add_two, fib_add_two] at b
  push_cast at b
  rw [h, a] at b
  linear_combination b

lemma idem {n : ℕ} (ho : Odd n) (h : (fib n : R) = 1) :
    (fib (n+1) : R)^2 - fib (n+1) = 0 := by
  have d := determinant (R := R) n
  rw [ho.neg_one_pow,h] at d
  linear_combination d

theorem stride {n : ℕ} (ho : Odd n) (h : (fib n : R) = 1) (m : ℕ) :
    (fib (m*n) : R) = (2 * (fib (n+1) : R) - 1)^(m+1) * fib m := by
  let b : R := fib (n+1)
  let s := 2 * b - 1
  have hb := idem ho h
  have hs : s^2 = 1 := by unfold s b; linear_combination 4 * hb
  have recu (u : ℕ) : (fib (u+n+n) : R) = s * fib (u+n) + fib u := by
    rw [step h (u+n),fib_add,step h u]
    push_cast
    rw [h]
    unfold s b at *
    linear_combination -(fib u : R) * hb
  change _ = s^(m+1) * _
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [h,hs]
  | more m h₀ h₁ =>
    rw [show (m+2)*n = m*n+n+n by ring, recu, ← Nat.succ_mul, h₁, h₀, fib_add_two,
      Nat.cast_add,show m+2+1 = m+1+2 by omega, pow_add s (m+1) 2, hs, mul_one]
    rw [pow_succ s (m+1)]
    calc
      _ = s^(m+1) * (fib m : R) + s^(m+1) * s^2 * (fib (m+1) : R) := by ring
      _ = _ := by rw [hs]; ring


theorem odd_stride {m n : ℕ} (hm : Odd m) (hn : Odd n) (h : (fib n : R) = 1) :
    (fib (m*n) : R) = fib m := by
  have h2 : (2 * (fib (n+1) : R) - 1)^2 = 1 := by
    linear_combination 4 * idem hn h
  obtain ⟨r,rfl⟩ := hm
  rw [stride hn h, show 2*r+1+1 = 2*(r+1) by omega, pow_mul, h2, one_pow, one_mul]

theorem period {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    fib (m*n) - 1 ≡ fib m - 1 [MOD fib n - 1] := by
  have pos {i : ℕ} (h : Odd i) : 0 < i := by obtain ⟨k,rfl⟩ := h; omega
  let d := fib n - 1
  have h : (fib n : ZMod d) = 1 := by
    have he : ((fib n - 1 : ℕ) : ZMod d) = 0 := ZMod.natCast_self d
    rw [Nat.cast_sub (fib_pos.mpr (show 0 < n from pos hn)), Nat.cast_one] at he
    exact sub_eq_zero.mp he
  apply Nat.ModEq.sub_right (fib_pos.mpr (pos (hm.mul hn)))
    (fib_pos.mpr (pos hm))
  exact (ZMod.natCast_eq_natCast_iff _ _ d).mp (odd_stride hm hn h)

/-- A reduction principle for strong divisibility sequences. -/
theorem euclid (f : ℕ → ℕ) (zero : f 0 = 0)
    (step : ∀ a b, f (a+b) ≡ f a [MOD f b]) (m n : ℕ) :
    Nat.gcd (f m) (f n) = f (Nat.gcd m n) := by
  have mult (a b t : ℕ) : f (a + b*t) ≡ f a [MOD f b] := by
    induction t with
    | zero => simp only [Nat.mul_zero,Nat.add_zero]; exact Nat.ModEq.refl _
    | succ t ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (step _ b).trans ih
  induction m, n using Nat.gcd.induction with
  | H0 n => simp [zero]
  | H1 m n _ ih =>
    have key := mult (n % m) m (n / m)
    rw [Nat.mod_add_div] at key
    rw [Nat.gcd_rec m n, Nat.gcd_comm (f m), key.gcd_eq, ih]

theorem powers {k : ℕ} (hk : Odd k) (n m : ℕ) :
    Nat.gcd (fib (k^n) - 1) (fib (k^m) - 1) = fib (k^(Nat.gcd n m)) - 1 := by
  apply euclid (fun i => fib (k^i) - 1) (by simp)
  intro a b
  rw [pow_add]
  exact period hk.pow hk.pow

end FibonacciStride

theorem Conjectures.Oeis.A000071 : (let a (n : ℕ) : ℕ := Nat.fib n - 1;
∀ k n m : ℕ, Odd k → n ≥ 1 → m ≥ 1 →
  Nat.gcd (a (k ^ n)) (a (k ^ m)) = a (k ^ Nat.gcd n m)) := by
  intro a k n m hk _ _
  exact FibonacciStride.powers hk n m

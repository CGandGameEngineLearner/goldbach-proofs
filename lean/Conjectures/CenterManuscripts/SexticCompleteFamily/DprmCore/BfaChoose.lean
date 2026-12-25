import Mathlib.NumberTheory.Dioph
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Binomial coefficients, factorials and falling factorials are Diophantine.
Binomial coefficients are read off as base `2 ^ r + 1` digits of `(2 ^ r + 2) ^ r`;
factorials use the classical formula `n ! = r ^ n / choose r n` for large `r`.
-/

namespace DprmCore

open Dioph

open scoped Nat

theorem digit_extract (U : ℕ) (hU : 0 < U) :
    ∀ (L : ℕ) (c : ℕ → ℕ), (∀ i, c i < U) → ∀ n,
      (∑ i ∈ Finset.range L, c i * U ^ i) / U ^ n % U = if n < L then c n else 0 := by
  intro L
  induction L with
  | zero => intro c hc n; simp
  | succ L ih =>
    intro c hc n
    rw [Finset.sum_range_succ']
    have hsplit : (∑ i ∈ Finset.range L, c (i + 1) * U ^ (i + 1)) + c 0 * U ^ 0
        = c 0 + U * ∑ i ∈ Finset.range L, c (i + 1) * U ^ i := by
      rw [Finset.mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsplit]
    cases n with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0)]
      simp
    | succ n =>
      have h1 : (c 0 + U * ∑ i ∈ Finset.range L, c (i + 1) * U ^ i) / U ^ (n + 1)
          = (∑ i ∈ Finset.range L, c (i + 1) * U ^ i) / U ^ n := by
        rw [pow_succ, mul_comm (U ^ n) U, ← Nat.div_div_eq_div_mul]
        congr 1
        rw [Nat.add_mul_div_left _ _ hU, Nat.div_eq_of_lt (hc 0), zero_add]
      rw [h1, ih (fun i => c (i + 1)) (fun i => hc (i + 1)) n]
      simp

theorem choose_eq_digit (r k : ℕ) :
    Nat.choose r k = (2 ^ r + 1 + 1) ^ r / (2 ^ r + 1) ^ k % (2 ^ r + 1) := by
  have hU : 0 < 2 ^ r + 1 := Nat.succ_pos _
  have hc : ∀ i, Nat.choose r i < 2 ^ r + 1 :=
    fun i => Nat.lt_succ_of_le (Nat.choose_le_two_pow r i)
  have hexp : (2 ^ r + 1 + 1) ^ r
      = ∑ i ∈ Finset.range (r + 1), Nat.choose r i * (2 ^ r + 1) ^ i := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_pow, mul_one, mul_comm, Nat.cast_id]
  rw [hexp, digit_extract _ hU (r + 1) (fun i => Nat.choose r i) hc k]
  split_ifs with h
  · rfl
  · exact Nat.choose_eq_zero_of_lt (by omega)

theorem choose_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.choose (f v) (g v) := by
  have dU : DiophFn fun v => 2 ^ f v + 1 :=
    Dioph.add_dioph (pow_dioph (const_dioph 2) df) (const_dioph 1)
  have h := mod_dioph (div_dioph (pow_dioph (add_dioph dU (const_dioph 1)) df)
    (pow_dioph dU dg)) dU
  have e : (fun v => Nat.choose (f v) (g v))
      = fun v => (2 ^ f v + 1 + 1) ^ f v / (2 ^ f v + 1) ^ g v % (2 ^ f v + 1) :=
    funext fun v => choose_eq_digit _ _
  rw [e]
  exact h

theorem descFactorial_key : ∀ n r : ℕ, n * n ≤ r →
    (r : ℤ) ^ n * ((r : ℤ) - (n : ℤ) * n) ≤ (r : ℤ) * (r.descFactorial n : ℤ) := by
  intro n
  induction n with
  | zero => intro r _; simp
  | succ n ih =>
    intro r h
    have hn : n * n ≤ r := le_trans (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)) h
    have hnr : n ≤ r := by nlinarith
    have ih' := ih r hn
    rw [Nat.descFactorial_succ]
    push_cast [Nat.cast_sub hnr]
    have hnrZ : (n : ℤ) ≤ r := by exact_mod_cast hnr
    have hP : (0 : ℤ) ≤ (r : ℤ) ^ n := by positivity
    have hq : (0 : ℤ) ≤ (r : ℤ) * n + r + (n : ℤ) ^ 3 := by positivity
    have h3 := mul_le_mul_of_nonneg_right ih' (sub_nonneg.2 hnrZ)
    calc (r : ℤ) ^ (n + 1) * ((r : ℤ) - ((n : ℤ) + 1) * ((n : ℤ) + 1))
        = (r : ℤ) ^ n * ((r : ℤ) - (n : ℤ) * n) * ((r : ℤ) - n)
          - (r : ℤ) ^ n * ((r : ℤ) * n + r + (n : ℤ) ^ 3) := by ring
      _ ≤ (r : ℤ) ^ n * ((r : ℤ) - (n : ℤ) * n) * ((r : ℤ) - n) := by
          nlinarith [mul_nonneg hP hq]
      _ ≤ (r : ℤ) * (r.descFactorial n : ℤ) * ((r : ℤ) - n) := h3
      _ = (r : ℤ) * (((r : ℤ) - n) * (r.descFactorial n : ℤ)) := by ring

theorem factorial_eq_div (n : ℕ) :
    n ! = ((n + 1) ^ (n + 3)) ^ n / Nat.choose ((n + 1) ^ (n + 3)) n := by
  set r := (n + 1) ^ (n + 3) with hr
  have hF1 : 1 ≤ n ! := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
  have hFle : n ! ≤ (n + 1) ^ n :=
    le_trans (Nat.factorial_le_pow n) (Nat.pow_le_pow_left (Nat.le_succ n) n)
  have hpos : 0 < (n + 1) ^ n := pow_pos (Nat.succ_pos n) n
  have h3 : 2 * (n * n) < (n + 1) ^ 3 := by nlinarith
  have hbig : (n ! + 1) * (n * n) < r := by
    have e : r = (n + 1) ^ n * (n + 1) ^ 3 := by rw [hr, pow_add]
    rw [e]
    calc (n ! + 1) * (n * n) ≤ (2 * (n + 1) ^ n) * (n * n) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (n + 1) ^ n * (2 * (n * n)) := by ring
      _ < (n + 1) ^ n * (n + 1) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 hpos
  have hnr : n * n ≤ r := by nlinarith
  have hnle : n ≤ r := by nlinarith
  have hC : 0 < Nat.choose r n := Nat.choose_pos hnle
  have hD : r.descFactorial n = n ! * Nat.choose r n := Nat.descFactorial_eq_factorial_mul_choose r n
  have key := descFactorial_key n r hnr
  symm
  apply Nat.div_eq_of_lt_le
  · rw [← hD]; exact Nat.descFactorial_le_pow r n
  · by_contra hcon
    replace hcon := not_lt.mp hcon
    have hconZ : ((n ! : ℤ) + 1) * (Nat.choose r n : ℤ) ≤ (r : ℤ) ^ n := by exact_mod_cast hcon
    have hbigZ : ((n ! : ℤ) + 1) * ((n : ℤ) * n) < r := by exact_mod_cast hbig
    rw [hD] at key
    push_cast at key
    have hPpos : (0 : ℤ) < (r : ℤ) ^ n := by
      have : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (lt_of_le_of_lt (Nat.zero_le _) hbig)
      positivity
    have hFr : (0 : ℤ) ≤ (n ! : ℤ) * r := by positivity
    have hF1Z : (0 : ℤ) ≤ (n ! : ℤ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left key hF1Z, mul_le_mul_of_nonneg_left hconZ hFr,
      mul_pos hPpos (sub_pos.2 hbigZ)]

theorem factorial_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v)! := by
  have dr : DiophFn fun v => (f v + 1) ^ (f v + 3) :=
    pow_dioph (add_dioph df (const_dioph 1)) (add_dioph df (const_dioph 3))
  have h := div_dioph (pow_dioph dr df) (choose_dioph dr df)
  have e : (fun v => (f v)!)
      = fun v => ((f v + 1) ^ (f v + 3)) ^ f v / Nat.choose ((f v + 1) ^ (f v + 3)) (f v) :=
    funext fun v => factorial_eq_div _
  rw [e]
  exact h

theorem descFactorial_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).descFactorial (g v) := by
  have h := mul_dioph (factorial_dioph dg) (choose_dioph df dg)
  have e : (fun v => (f v).descFactorial (g v)) = fun v => (g v)! * Nat.choose (f v) (g v) :=
    funext fun v => Nat.descFactorial_eq_factorial_mul_choose _ _
  rw [e]
  exact h

end DprmCore

import Conjectures.Collatz.FourthCutLift.Base
import Conjectures.Collatz.ReturnUnits

open Finset
open scoped Classical

namespace FourthLift

private lemma all_even (x n : ℕ) (hk : K n x = 0) : 2^n * R n x = x := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [visits] at hk
    have he : R n x % 2 = 0 := by split at hk <;> omega
    have step : 2 * R (n+1) x = R n x := by
      rw [next, T, ite_eq_left he]
      omega
    rw [pow_succ, mul_assoc, step, ih (by omega)]

private lemma one_odd (x n : ℕ) (hk : K n x = 1) :
    ∃ e < n, 2^n * R n x = 3*x + 2^e := by
  induction n with
  | zero => simp [K] at hk
  | succ n ih =>
    rw [visits] at hk
    rw [pow_succ, mul_assoc]
    by_cases he : R n x % 2 = 1
    · rw [ite_eq_left he] at hk
      have step : 2 * R (n+1) x = 3 * R n x + 1 := by
        rw [next, T, ite_eq_right (by omega)]
        omega
      refine ⟨n, Nat.lt_succ_self n, ?_⟩
      rw [step, mul_add, mul_left_comm, all_even x n (by omega), mul_one]
    · rw [ite_eq_right he] at hk
      have step : 2 * R (n+1) x = R n x := by
        rw [next, T, ite_eq_left (by omega)]
        omega
      obtain ⟨e, h, eq⟩ := ih (by omega)
      exact ⟨e, Nat.lt_succ_of_lt h, by rw [step, eq]⟩

/-- With one odd input, its position is fixed modulo the order of two.
The quotient of that position by the order therefore distinguishes the starts. -/
theorem last_bound (i u n z : ℕ) (hi : 0 < i) :
    q (i+1) * size (S i u) 1 n z ≤ n + q (i+1) := by
  let e (x : ℕ) := Nat.log 2 (2^n * z - 3*x)
  have data {x : ℕ} (hx : x ∈ fiber (S i u) 1 n z) :
      e x < n ∧ 2^n * z = 3*x + 2^(e x) := by
    obtain ⟨_, _, hk, hz⟩ := mem.mp hx
    obtain ⟨j, hj, eq⟩ := one_odd x n hk
    rw [hz] at eq
    have ex : e x = j := by
      unfold e
      rw [eq, Nat.add_sub_cancel_left, Nat.log_pow (by decide)]
    rw [ex]
    exact ⟨hj, eq⟩
  have bound : size (S i u) 1 n z ≤ n / q (i+1) + 1 := by
    apply le_trans _ (card_range _).le
    refine card_le_card_of_injOn (fun x => e x / q (i+1)) ?_ ?_
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (data hx).1.le))
    · intro x hx y hy hdiv
      have hxy : x ≡ y [MOD 3^i] := (mem.mp hx).2.1.trans (mem.mp hy).2.1.symm
      have hpow : 2^(e x) ≡ 2^(e y) [MOD 3^(i+1)] := by
        rw [pow_succ']
        apply (hxy.mul_left' 3).add_left_cancel
        rw [← (data hx).2, ← (data hy).2]
      have unit : 2^(e y) % 3 ≠ 0 := by
        intro h
        have h' : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h)
        exact (by decide : ¬ (3 : ℕ) ∣ 2) h'
      obtain ⟨a, _, ha⟩ := Conjectures.Collatz.ReturnUnits (i+1) (2^(e y))
        (Nat.lt_succ_of_lt hi) unit
      have he : e x = e y := (Nat.modEq_iff_eq_of_div_eq hdiv).mp
        (((ha (e x)).mp hpow).trans ((ha (e y)).mp Nat.ModEq.rfl).symm)
      have h := (data hx).2
      rw [he, (data hy).2] at h
      omega
  apply le_trans (Nat.mul_le_mul_left _ bound)
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.mul_div_le n _) _

end FourthLift

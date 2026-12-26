import Conjectures.Collatz.InverseWindowCriterion.Base

namespace InvWin
open Finset Function
open scoped Classical

private lemma run_iterate (n x : ℕ) : R n x = T^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step, ih, iterate_succ_apply']

private lemma cycle_peak (hb : ¬ Bounded) (N : ℕ) :
    ∃ M p : ℕ, N < M ∧ 0 < p ∧ p ≤ M ∧ IsPeriodicPt T p M ∧
      M % 2 = 0 ∧ M % 3 ≠ 0 := by
  unfold Bounded at hb
  push Not at hb
  obtain ⟨x, a, hx, ha, hr, hn⟩ := hb N
  rw [run_iterate] at hr
  let p := minimalPeriod T x
  have hp : 0 < p := IsPeriodicPt.minimalPeriod_pos ha hr
  have hper : IsPeriodicPt T p x := isPeriodicPt_minimalPeriod T x
  obtain ⟨j, _, hmax⟩ := exists_max_image (range p) (fun i => T^[i] x)
    ⟨0, mem_range.mpr hp⟩
  let M := T^[j] x
  have all (i : ℕ) : T^[i] x ≤ M := by
    rw [← hper.iterate_mod_apply i]
    exact hmax _ (mem_range.mpr (Nat.mod_lt _ hp))
  have hM : N < M := hn.trans_le (all 0)
  have hcycle : IsPeriodicPt T p M := hper.apply_iterate j
  have inside (i : ℕ) : T^[i] M ≤ M := by
    change T^[i] (T^[j] x) ≤ M
    rw [← iterate_add_apply]
    exact all _
  have hcount : p ≤ M := by
    have pos (i : ℕ) : 0 < T^[i] x := by
      induction i with
      | zero => exact hx
      | succ i ih =>
        rw [iterate_succ_apply']
        generalize T^[i] x = y at ih ⊢
        unfold T
        split <;> omega
    have hc : (range p).card ≤ (Icc 1 M).card := by
      apply card_le_card_of_injOn (fun i => T^[i] x)
      · exact fun i _ => mem_Icc.mpr ⟨pos i, all i⟩
      · exact fun _ h _ h' eq => iterate_injOn_Iio_minimalPeriod
          (mem_range.mp h) (mem_range.mp h') eq
    simpa using hc
  have even : M % 2 = 0 := by
    have h : T M ≤ M := inside 1
    unfold T at h
    split at h <;> omega
  have unit : M % 3 ≠ 0 := by
    have prev : T (T^[p-1] M) = M := by
      rw [← iterate_succ_apply' T, show (p-1).succ = p by omega]
      exact hcycle
    have hprev := inside (p-1)
    generalize T^[p-1] M = y at prev hprev
    unfold T at prev
    split at prev <;> omega
  exact ⟨M, p, hM, hp, hcount, hcycle, even, unit⟩

/-- The maximum of a large cycle, or its first halving, lies strictly inside
the desired ternary band. Both endpoints have the same return time. -/
theorem large_cycle (hb : ¬Bounded) (L : ℕ) :
    ∃ k y : ℕ, L ≤ k ∧ 3^k < y ∧ y < 2*3^k ∧ y % 3 ≠ 0 ∧ P (2^(7*k)) y := by
  obtain ⟨M, p, hM, hp, hcount, hcycle, even, unit⟩ := cycle_peak hb (3^(L+1))
  let k := Nat.log 3 M
  have hk : L+1 ≤ k := Nat.le_log_of_pow_le (by decide) hM.le
  have lt : M < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide) M
  have bound : p ≤ 2^(7*k) := by
    calc
      p ≤ 3^(k+1) := hcount.trans lt.le
      _ ≤ (2^2)^(k+1) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(2*(k+1)) := (pow_mul _ _ _).symm
      _ ≤ 2^(7*k) := Nat.pow_le_pow_right (by decide) (by omega)
  have div : 3 ∣ 3^k := dvd_pow_self 3 (by omega)
  have md : 3^k % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp div
  have lo : 3^k ≤ M := Nat.pow_log_le_self 3 (by omega)
  have per (y : ℕ) (hy : 0 < y) (h : IsPeriodicPt T p y) : P (2^(7*k)) y :=
    ⟨hy, p, hp, bound, by rw [run_iterate]; exact h⟩
  by_cases h : M < 2*3^k
  · exact ⟨k, M, by omega, by omega, h, unit, per M (by omega) hcycle⟩
  · rw [pow_succ] at lt
    have hhalf : IsPeriodicPt T p (M/2) := by
      rw [show M/2 = T M by rw [T, ite_eq_left even]]
      exact hcycle.apply
    exact ⟨k, M/2, by omega, by omega, by omega, by omega, per _ (by omega) hhalf⟩

end InvWin

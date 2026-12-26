import Conjectures.Collatz.InverseWindowCriterion.Growth
import Conjectures.Collatz.InverseWindowCriterion.Window

namespace InvWin

theorem fail_window (k y n : ℕ) (hk : 20 ≤ k) (hl : 3^k < y) (hu : y < 2*3^k)
    (hy : y % 3 ≠ 0) (hp : P (2^(7*k)) y) (hn : 2^(7*k) ≤ n) (hn' : n ≤ 2^(9*k)) :
    ∃ a : ℕ, n < W n a ^ 5 := by
  let m := Nat.log 2 n
  have hm : 2^m ≤ n := Nat.pow_log_le_self 2 (by have := Nat.two_pow_pos (7*k); omega)
  have hlm : 7*k ≤ m := Nat.le_log_of_pow_le (by decide) hn
  have hum : m ≤ 9*k := (Nat.log_mono_right (b:=2) hn').trans_eq (Nat.log_pow (by decide) _)
  have hp' : P n y := by
    obtain ⟨hpos,p,hp0,hp1,hp2⟩ := hp
    exact ⟨hpos,p,hp0,hp1.trans hn,hp2⟩
  obtain ⟨a,ha⟩ := one_window k n m y (by omega) hl hu hy hp' hm
  refine ⟨a, ?_⟩
  have h := (grows k m hk hlm hum).trans_le (Nat.pow_le_pow_left ha 5)
  rw [mul_pow (2*3^(k-1)) (W n a), mul_comm ((2*3^(k-1))^5)] at h
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans (Nat.lt_of_mul_lt_mul_right h)

end InvWin

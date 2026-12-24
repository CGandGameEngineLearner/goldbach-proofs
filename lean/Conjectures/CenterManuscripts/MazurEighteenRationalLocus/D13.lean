import Mathlib

/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/ForMathlib/PadicValNat.lean`).
/- Adapted from Vilin97/MazurTheorem 9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source EllipticCurves/Mathlib/Chabauty/PadicValNat.lean
   Original EllipticCurves sources by Michael Stoll at
   3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f.
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port revises the dependencies, visibility, names and proofs for 4.36. -/

section

open Filter

theorem Nat.log_succ_le (b n : ℕ) : Nat.log b (n + 1) ≤ Nat.log b n + 1 := by
  by_cases hb : 1 < b
  · rcases Nat.eq_zero_or_pos (Nat.log b (n + 1)) with h0 | hL
    · lia
    set L := Nat.log b (n + 1) with hLdef
    have hpL : b ^ L ≤ n + 1 := Nat.pow_log_le_self b (Nat.succ_ne_zero n)
    have hone : 1 ≤ b ^ (L - 1) := Nat.one_le_pow _ _ (by lia)
    have h2 : 2 * b ^ (L - 1) ≤ b ^ L := by
      have he : b ^ L = b ^ (L - 1) * b := by rw [← pow_succ]; congr 1; lia
      rw [he, mul_comm]
      exact Nat.mul_le_mul_left _ hb
    have h4 : b ^ (L - 1) ≤ n := by lia
    have := Nat.le_log_of_pow_le hb h4
    lia
  · simp [Nat.log_of_left_le_one (by lia : b ≤ 1)]

theorem tendsto_sub_log_atTop {p : ℕ} (hp : 1 < p) :
    Tendsto (fun n ↦ n - Nat.log p n) atTop atTop := by
  apply tendsto_atTop_atTop_of_monotone
  · refine monotone_nat_of_le_succ fun n ↦ ?_
    have h1 : Nat.log p (n + 1) ≤ Nat.log p n + 1 := Nat.log_succ_le p n
    have h2 : Nat.log p n ≤ Nat.log p (n + 1) := Nat.log_mono_right (Nat.le_succ n)
    lia
  · intro B
    refine ⟨p ^ (B + 1), ?_⟩
    rw [Nat.log_pow hp]
    have hk : B + 1 ≤ 2 ^ B := Nat.lt_two_pow_self
    have h2 : 2 ^ (B + 1) ≤ p ^ (B + 1) := Nat.pow_le_pow_left (by lia) (B + 1)
    have h3 : 2 * (B + 1) ≤ 2 ^ (B + 1) := by rw [pow_succ]; lia
    lia

theorem tendsto_sub_padicValNat_atTop {p : ℕ} (hp : 1 < p) :
    Tendsto (fun n ↦ n - multiplicity p n) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.sub_le_sub_left (multiplicity_le_nat_log n) n)
    (tendsto_sub_log_atTop hp)

end

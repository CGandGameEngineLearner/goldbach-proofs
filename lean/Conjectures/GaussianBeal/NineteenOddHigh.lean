import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Conjectures.GaussianBeal.NineteenOddHigh.DCover

/-
SPDX-License-Identifier: Apache-2.0
Gaussian Beal upper-range elimination via the Refute0a4b PN spectral profile
and Goldbach.FctBalanced local charts.
-/

theorem Conjectures.GaussianBeal.NineteenOddHigh : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N c ∈ ([7865, 7921, 7925, 7929, 7957, 7993, 8045, 8065, 8069, 8101, 8109, 8125, 8209, 8245, 8281, 8333, 8361, 8369, 8389, 8425, 8461, 8497, 8513, 8585, 8605, 8621, 8677, 8749, 8941, 8945, 9089, 9125, 9197, 9217, 9265, 9305, 9325, 9377, 9413, 9457, 9469, 9577, 9593, 9665, 9673, 9677, 9685, 9701, 9809, 9865, 9901, 9953, 9973, 10025, 10081, 10145, 10169, 10205, 10225, 10313, 10333, 10369, 10405, 10453, 10457, 10477, 10513, 10565, 10585, 10601, 10625, 10645, 10657, 10673, 10693, 10729, 10805, 10837, 10853, 10861, 10909, 11065, 11141, 11197, 11225, 11245, 11285, 11357] : List ℕ) →
    N b ≤ 48031534909157162039797 →
    2 ∣ N b → Squarefree b → ¬ 4 ∣ N b →
    (∀ r : ℕ, 2 ≤ r → ¬ r ^ 3 ∣ N b) →
    a ^ 3 + b ^ 5 ≠ c ^ 19) := by
  intro a b c N ha hb hc hab hac hbc hmem _ _ _ _ _ heqn
  let L0 : List ℕ := [7865, 7921, 7925, 7929, 7957, 7993, 8045, 8065, 8069, 8101, 8109, 8125, 8209, 8245, 8281, 8333, 8361, 8369, 8389, 8425, 8461, 8497, 8513, 8585, 8605, 8621, 8677, 8749, 8941, 8945, 9089, 9125]
  let L1 : List ℕ := [9197, 9217, 9265, 9305, 9325, 9377, 9413, 9457, 9469, 9577, 9593, 9665, 9673, 9677, 9685, 9701, 9809, 9865, 9901, 9953, 9973, 10025, 10081, 10145, 10169, 10205, 10225, 10313, 10333, 10369, 10405, 10453]
  let L2 : List ℕ := [10457, 10477, 10513, 10565, 10585, 10601, 10625, 10645, 10657, 10673, 10693, 10729, 10805, 10837, 10853, 10861, 10909, 11065, 11141, 11197, 11225, 11245, 11285, 11357]
  have hL0 : ∀ x ∈ L0, 7865 ≤ x ∧ x % 2 = 1 := by decide
  have hL1 : ∀ x ∈ L1, 7865 ≤ x ∧ x % 2 = 1 := by decide
  have hL2 : ∀ x ∈ L2, 7865 ≤ x ∧ x % 2 = 1 := by decide
  have hmem_split : NineteenOddHighMaster.gN c ∈ L0 ++ (L1 ++ L2) := hmem
  have hNc_both : 7865 ≤ NineteenOddHighMaster.gN c ∧ NineteenOddHighMaster.gN c % 2 = 1 := by
    have hmem' := hmem_split
    rcases List.mem_append.mp hmem' with h | hmem'
    · exact hL0 _ h
    rcases List.mem_append.mp hmem' with h | hmem'
    · exact hL1 _ h
    exact hL2 _ hmem'
  have hNc_ge : 7865 ≤ NineteenOddHighMaster.gN c := hNc_both.1
  have hNc_odd : ¬ 2 ∣ NineteenOddHighMaster.gN c := by have := hNc_both.2; omega
  have hbd := NineteenOddHighMaster.master_bound a b c 19 (by decide) ha hb hc hab hac hbc hNc_odd heqn
  have hlt : NineteenOddHighMaster.gN c ^ 19 < 2 ^ 196 := (le_max_right _ _).trans_lt hbd
  have hge : 2 ^ 196 ≤ NineteenOddHighMaster.gN c ^ 19 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hNc_ge 19)
  omega

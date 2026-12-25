import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Conjectures.GaussianBeal.UpperGap.DCover

/-
SPDX-License-Identifier: Apache-2.0
Gaussian Beal upper-range elimination via the Refute0a4b PN spectral profile
and Goldbach.FctBalanced local charts.
-/

theorem Conjectures.GaussianBeal.UpperGap : (by
  classical
  exact ∀ a b c : GaussianInt, ∀ n : ℕ,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    ((n = 17 ∧ 23702 ≤ N c) ∨ (n = 19 ∧ 7840 ≤ N c)) →
    N b ≤ 48031534909157162039797 →
    2 ∣ N b → Squarefree b → ¬ 4 ∣ N b →
    (∀ r : ℕ, 2 ≤ r → ¬ r ^ 3 ∣ N b) →
    a ^ 3 + b ^ 5 = c ^ n →
    2 ^ 128 * N c ^ n ≤ N b ^ 5) := by
  intro a b c n N ha hb hc hab hac hbc hnc _ hb2 _ _ _ heqn
  have hNc_odd : ¬ 2 ∣ UpperGapMaster.gN c := UpperGapMaster.not_two_dvd_both hbc hb2
  have hn17 : 17 ≤ n := by rcases hnc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hbd := UpperGapMaster.master_bound a b c n hn17 ha hb hc hab hac hbc hNc_odd heqn
  have hlt : UpperGapMaster.gN c ^ n < 2 ^ 196 := (le_max_right _ _).trans_lt hbd
  have hge : 2 ^ 196 ≤ UpperGapMaster.gN c ^ n := by
    rcases hnc with ⟨rfl, hcl⟩ | ⟨rfl, hcl⟩
    · exact le_trans (by norm_num) (Nat.pow_le_pow_left hcl 17)
    · exact le_trans (by norm_num) (Nat.pow_le_pow_left hcl 19)
  omega

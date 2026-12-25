import Mathlib
import Conjectures.GaussianBeal.SeventeenThreeHigh.DCover

theorem Conjectures.GaussianBeal.UpperHeight : (by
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
    N b ^ 5 < 2 ^ 370) := by
  intro a b c n N ha hb hc hab hac hbc hn _ hb2 _ _ _ heq
  have hn17 : 17 ≤ n := by omega
  have hc2 := SeventeenThreeHighMaster.not_two_dvd_both hbc hb2
  have hbound := SeventeenThreeHighMaster.master_bound a b c n hn17 ha hb hc hab hac hbc hc2 heq
  exact ((le_max_left _ _).trans_lt hbound).trans (pow_lt_pow_right₀ (by decide) (by decide))

import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Conjectures.GaussianBeal.SeventeenThreeHigh.DCover

theorem Conjectures.GaussianBeal.SeventeenThreeHigh : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N c ∈ ([23733, 23805, 23913, 23985, 24021, 24093, 24201, 24237, 24309, 24345, 24417, 24525, 24561, 24669, 24705, 24741, 24777, 24993, 25065, 25101, 25173, 25209, 25281, 25317, 25353, 25425, 25497, 25533, 25605, 25677, 25713, 25749, 25857, 25965, 26073, 26181, 26253, 26325, 26361, 26469, 26577] : List ℕ) →
    N b ≤ 48031534909157162039797 →
    2 ∣ N b → Squarefree b → ¬ 4 ∣ N b →
    (∀ r : ℕ, 2 ≤ r → ¬ r ^ 3 ∣ N b) →
    a ^ 3 + b ^ 5 ≠ c ^ 17) := by
  intro a b c N ha hb hc hab hac hbc hmem _ _ _ _ _ heqn
  have hNc_ge : 23733 ≤ SeventeenThreeHighMaster.gN c := by
    have hmem' : SeventeenThreeHighMaster.gN c ∈ ([23733, 23805, 23913, 23985, 24021, 24093, 24201, 24237, 24309, 24345, 24417, 24525, 24561, 24669, 24705, 24741, 24777, 24993, 25065, 25101, 25173, 25209, 25281, 25317, 25353, 25425, 25497, 25533, 25605, 25677, 25713, 25749, 25857, 25965, 26073, 26181, 26253, 26325, 26361, 26469, 26577] : List ℕ) := hmem
    have hall : ∀ x ∈ ([23733, 23805, 23913, 23985, 24021, 24093, 24201, 24237, 24309, 24345, 24417, 24525, 24561, 24669, 24705, 24741, 24777, 24993, 25065, 25101, 25173, 25209, 25281, 25317, 25353, 25425, 25497, 25533, 25605, 25677, 25713, 25749, 25857, 25965, 26073, 26181, 26253, 26325, 26361, 26469, 26577] : List ℕ), 23733 ≤ x := by decide
    exact hall _ hmem'
  have hNc_odd : ¬ 2 ∣ SeventeenThreeHighMaster.gN c := by
    have hmem' : SeventeenThreeHighMaster.gN c ∈ ([23733, 23805, 23913, 23985, 24021, 24093, 24201, 24237, 24309, 24345, 24417, 24525, 24561, 24669, 24705, 24741, 24777, 24993, 25065, 25101, 25173, 25209, 25281, 25317, 25353, 25425, 25497, 25533, 25605, 25677, 25713, 25749, 25857, 25965, 26073, 26181, 26253, 26325, 26361, 26469, 26577] : List ℕ) := hmem
    have hall : ∀ x ∈ ([23733, 23805, 23913, 23985, 24021, 24093, 24201, 24237, 24309, 24345, 24417, 24525, 24561, 24669, 24705, 24741, 24777, 24993, 25065, 25101, 25173, 25209, 25281, 25317, 25353, 25425, 25497, 25533, 25605, 25677, 25713, 25749, 25857, 25965, 26073, 26181, 26253, 26325, 26361, 26469, 26577] : List ℕ), x % 2 = 1 := by decide
    have h1 := hall _ hmem'
    omega
  have hbd := SeventeenThreeHighMaster.master_bound a b c 17 le_rfl ha hb hc hab hac hbc hNc_odd heqn
  have hlt : SeventeenThreeHighMaster.gN c ^ 17 < 2 ^ 196 := (le_max_right _ _).trans_lt hbd
  have hge : 2 ^ 196 ≤ SeventeenThreeHighMaster.gN c ^ 17 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hNc_ge 17)
  omega

import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Conjectures.GaussianBeal.NineteenOddLow.DCover

theorem Conjectures.GaussianBeal.NineteenOddLow : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N c ∈ ([3077, 3125, 3133, 3185, 3205, 3229, 3257, 3277, 3293, 3329, 3349, 3365, 3541, 3545, 3557, 3625, 3645, 3653, 3697, 3725, 3761, 3785, 3865, 3925, 3961, 3977, 4033, 4069, 4105, 4121, 4141, 4177, 4229, 4285, 4321, 4369, 4481, 4513, 4517, 4553, 4573, 4625, 4645, 4657, 4693, 4717, 4753, 4825, 4877, 4905, 4949, 4985, 5021, 5041, 5101, 5125, 5165, 5185, 5329, 5345, 5365, 5381, 5473, 5501, 5525, 5545, 5597, 5625, 5653, 5669, 5725, 5741, 5869, 5905, 5917, 5941, 6001, 6085, 6101, 6121, 6125, 6197, 6205, 6245, 6317, 6337, 6401, 6409, 6425, 6481, 6485, 6497, 6553, 6605, 6625, 6641, 6661, 6689, 6709, 6749, 6781, 6805, 6857, 6889, 6893, 6929, 7025, 7109, 7129, 7145, 7237, 7289, 7325, 7333, 7345, 7361, 7397, 7453, 7537, 7577, 7625, 7685, 7713, 7741, 7745, 7793, 7813] : List ℕ) →
    N b ≤ 48031534909157162039797 →
    a ^ 3 + b ^ 5 ≠ c ^ 19) := by
  intro a b c N ha hb hc hab hac hbc hmem _ heqn
  let L0 : List ℕ := [3077, 3125, 3133, 3185, 3205, 3229, 3257, 3277, 3293, 3329, 3349, 3365, 3541, 3545, 3557, 3625, 3645, 3653, 3697, 3725, 3761, 3785, 3865, 3925, 3961, 3977, 4033, 4069, 4105, 4121, 4141, 4177]
  let L1 : List ℕ := [4229, 4285, 4321, 4369, 4481, 4513, 4517, 4553, 4573, 4625, 4645, 4657, 4693, 4717, 4753, 4825, 4877, 4905, 4949, 4985, 5021, 5041, 5101, 5125, 5165, 5185, 5329, 5345, 5365, 5381, 5473, 5501]
  let L2 : List ℕ := [5525, 5545, 5597, 5625, 5653, 5669, 5725, 5741, 5869, 5905, 5917, 5941, 6001, 6085, 6101, 6121, 6125, 6197, 6205, 6245, 6317, 6337, 6401, 6409, 6425, 6481, 6485, 6497, 6553, 6605, 6625, 6641]
  let L3 : List ℕ := [6661, 6689, 6709, 6749, 6781, 6805, 6857, 6889, 6893, 6929, 7025, 7109, 7129, 7145, 7237, 7289, 7325, 7333, 7345, 7361, 7397, 7453, 7537, 7577, 7625, 7685, 7713, 7741, 7745, 7793, 7813]
  have hL0 : ∀ x ∈ L0, 3077 ≤ x ∧ x % 2 = 1 := by decide
  have hL1 : ∀ x ∈ L1, 3077 ≤ x ∧ x % 2 = 1 := by decide
  have hL2 : ∀ x ∈ L2, 3077 ≤ x ∧ x % 2 = 1 := by decide
  have hL3 : ∀ x ∈ L3, 3077 ≤ x ∧ x % 2 = 1 := by decide
  have hmem_split : NineteenOddLowMaster.gN c ∈ L0 ++ (L1 ++ (L2 ++ (L3))) := hmem
  have hNc_both : 3077 ≤ NineteenOddLowMaster.gN c ∧ NineteenOddLowMaster.gN c % 2 = 1 := by
    have hmem' := hmem_split
    rcases List.mem_append.mp hmem' with h | hmem'
    · exact hL0 _ h
    rcases List.mem_append.mp hmem' with h | hmem'
    · exact hL1 _ h
    rcases List.mem_append.mp hmem' with h | hmem'
    · exact hL2 _ h
    exact hL3 _ hmem'
  have hNc_ge : 3077 ≤ NineteenOddLowMaster.gN c := hNc_both.1
  have hNc_odd : ¬ 2 ∣ NineteenOddLowMaster.gN c := by have := hNc_both.2; omega
  have hbd := NineteenOddLowMaster.master_bound a b c 19 (by decide) ha hb hc hab hac hbc hNc_odd heqn
  have hlt : NineteenOddLowMaster.gN c ^ 19 < 2 ^ 196 := (le_max_right _ _).trans_lt hbd
  have hge : 2 ^ 196 ≤ NineteenOddLowMaster.gN c ^ 19 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hNc_ge 19)
  omega

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open scoped BigOperators

namespace EHP

theorem hasSum_quartic_coarse_row (j N : ℕ) :
    HasSum (fun k : ℕ => (6+2*((j:ℝ)+(k+N:ℕ)))*(4/5:ℝ)^(j+(k+N)))
      ((70+10*(j+N:ℕ))*(4/5:ℝ)^(j+N)) := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤4/5) (by norm_num : (4/5:ℝ)<1)
  have hk := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(4/5:ℝ)‖<1)
  have hh := ((hg.mul_left (6+2*((j+N:ℕ):ℝ))).add (hk.mul_left 2)).mul_left ((4/5:ℝ)^(j+N))
  convert! hh using 1
  · ext k
    rw [show j+(k+N) = j+N+k by omega, pow_add]
    push_cast
    ring
  · norm_num
    ring

theorem quartic_coarse_row_antitone :
    Antitone (fun m : ℕ => (70+10*(m:ℝ))*(4/5:ℝ)^m) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [pow_succ]
  push_cast
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hpow : 0 ≤ (4/5:ℝ)^m := by positivity
  nlinarith

end EHP


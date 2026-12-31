import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.PairDoubling
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossFirstBox
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxImprovement
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.PairFinish
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorDegree

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, and the Goldbach port for 4.36.0.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Apply the two-colour initial box, descent, and terminal count to the bipartite minimum.
-/

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89
open Progress.CrossHeight Rotation.Signal.Wide.Terminal.Rebox

theorem pair_start : PairIteration.Begin (exponent / 2) := by
  have h := cross_first_box_fixed bi_degree_bound (Growth.pair_doubling bi_degree_bound)
    (δ := exponent / 2 / 2) (by norm_num [exponent]) (by norm_num [exponent])
  filter_upwards [h,eventually_ge_atTop 1] with n hb hn A B he hd hq hc
  apply hb (A ∪ B) A B he ⟨rfl,hd,hq⟩
  have hp : 0 < ((A ∪ B).card:ℝ) := by rw [he]; positivity
  rw [score,div_le_iff₀ hp,Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  unfold PairIteration.cost at hc
  rw [he] at hc ⊢
  linarith only [hc]

theorem refute_661 : ¬ Cross661.Small := by
  apply PairIteration.refute (δ := exponent / 2) (by norm_num [exponent]) pair_start
  · rw [show 2 * (exponent / 2) = exponent by ring]
    exact cross_box_improvement
  · rw [show 2 * (exponent / 2) = exponent by ring]
    exact pair_finish

end Erdos89
end

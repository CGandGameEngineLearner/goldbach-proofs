import Conjectures.ArxivProblems.BalancedDenseHalf.State

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
namespace State

def parameter (t i : ℕ) := ((part t (15*i) 15:ℝ) - 10000) / 10000
def lastParameter (t : ℕ) := (Nat.shiftRight t 30:ℝ) / 10000

def EqualRow (i : ℕ) : Prop := ∀ (z : State) (t : ℕ), z.Pass i → 0 ≤ (formula i).value (feed z.vec t)

theorem lastNonneg (t : ℕ) : 0 ≤ lastParameter t := by
  unfold lastParameter
  positivity

theorem in0 (z : State) (t : ℕ) : feed z.vec t 0 = 1000000*z.s := by rfl
theorem in1 (z : State) (t : ℕ) : feed z.vec t 1 = 1000000*z.p := by rfl
theorem in2 (z : State) (t : ℕ) : feed z.vec t 2 = 1000000*z.f := by rfl
theorem in3 (z : State) (t : ℕ) : feed z.vec t 3 = 1000000*z.t := by rfl
theorem in4 (z : State) (t : ℕ) : feed z.vec t 4 = 1000000*z.e := by rfl
theorem in5 (z : State) (t : ℕ) : feed z.vec t 5 = 1000000*z.H := by rfl
theorem in6 (z : State) (t : ℕ) : feed z.vec t 6 = 1000000*z.xi := by rfl
theorem in7 (z : State) (t : ℕ) : feed z.vec t 7 = 1000000*z.S := by rfl
theorem in8 (z : State) (t : ℕ) : feed z.vec t 8 = 1000000*z.m := by rfl
theorem in9 (z : State) (t : ℕ) : feed z.vec t 9 = 1000000*z.J := by rfl
theorem in10 (z : State) (t : ℕ) : feed z.vec t 10 = ((part t 0 15:ℝ)-10000) := by rfl
theorem in11 (z : State) (t : ℕ) : feed z.vec t 11 = ((part t 15 15:ℝ)-10000) := by rfl
theorem in12 (z : State) (t : ℕ) : feed z.vec t 12 = (Nat.shiftRight t 30:ℝ) := by rfl

end State
end

end BDH

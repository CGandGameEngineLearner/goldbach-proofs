import Conjectures.TriangleLogSaving.Dc04.Scale

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

open scoped Topology

structure World (T Y : ℕ) : Prop where
  big : 1024 ≤ T
  size : (T:ℝ)^50000 ≤ Y
  logs : Real.log (128*(Y:ℝ)) ≤ T

def pop (Y : ℕ) := (Ico Y (2*Y)).filter Even
def mild (T n : ℕ) := |series (T^400) n - full n| * (T:ℝ)^10 ≤ 1 ∧ 0 ≤ full n ∧ full n ≤ (T:ℝ)^5
end DR

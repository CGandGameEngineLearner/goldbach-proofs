import Conjectures.TriangleLogSaving.Gj08.Base

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

def rad (x : ℕ) := max (15999943-x) (x-8000001)
def skip (x : ℕ) := if x = 15708537 ∨ x = 14670873 ∨ x = 15760333 ∨ x = 14571951 then 18 else 0
def distAt (x : ℕ) := rad x - skip x
def pivot (x : ℕ) : Prop :=
  ∃ y ∈ V, y % 1048576 = x % 1048576 ∧ rad y < rad x
def W := V.filter pivot
def F := W.image distAt

end JG8
end

import Conjectures.TriangleLogSaving.Oy01.Base
namespace OY1
open F Finset
open scoped Classical
noncomputable section
def board (k : ℕ) (q : State) := B ∪ (couple k ∪ dry q)
def block (k i j : ℕ) := couple k ∪ {r i,r j}
end
end OY1

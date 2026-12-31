import Conjectures.TriangleLogSaving.Gj08.Fibres
import Conjectures.TriangleLogSaving.Gj08.Frontier
import Conjectures.TriangleLogSaving.Gj08.Shift
import Conjectures.TriangleLogSaving.Gj08.Checked

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

/-- A largest-radius disagreement gives a strictly unequal two-point
    count, after the endpoint adjustment at tied radii. -/
lemma recover (S T : Finset ℕ) (hs : legal S) (ht : legal T)
    (h : ∀ d ∈ F, R S d = R T d) : S = T := by
  by_contra hn
  exact checked.separates (frame hs checked.interiorV) (frame ht checked.interiorV)
    h (pick hs ht hn)

end JG8
end

import Conjectures.TriangleLogSaving.Nx06.BothRecover
import Conjectures.TriangleLogSaving.Nx06.BothRoots
import Conjectures.TriangleLogSaving.Nx06.BothTape
import Conjectures.TriangleLogSaving.Nx06.Tape
import Conjectures.TriangleLogSaving.Nx06.Adaptive

namespace XFour
open Finset

private lemma strictGood (a : ℕ → ℝ) (h : ∀ x ∈ D, 0 < a x) : XCut.Good a := by
  refine ⟨fun i hi => (h i hi).le,?_⟩
  rw [filter_true_of_mem (show ∀ x ∈ XCut.D, 0 < a x from h)]
  exact show 3 ≤ (range 171).card by rw [card_range]; decide

/-- The two-cut theorem uses nonnegative inputs with at least three positive
coordinates. Its source modules are included in modules named Both…. -/
lemma together (a b : ℕ → ℝ) (ab : duo a b)
    (h : sc a {48,49} ^ 2 = sc b {48,49} ^ 2)
    (k : sc a {48,67} ^ 2 = sc b {48,67} ^ 2) : False := by
  apply ab.ne
  refine XCut.recover XCut.roots a b (strictGood a ab.1) (strictGood b ab.2.1)
    (XCut.liftTapeAgree ?_ ?_)
  · intro i hi
    change sc a (tapeRow i) ^ 2 = sc b (tapeRow i) ^ 2
    rw [tapeOK i hi]
    exact ab.2.2.1 i hi
  · intro C hc
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact h
    · exact k
end XFour

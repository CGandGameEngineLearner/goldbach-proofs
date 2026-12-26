import Conjectures.TriangleLogSaving.Ol02.Cases
import Conjectures.TriangleLogSaving.Ol02.Gather
import Conjectures.TriangleLogSaving.Ol02.Together
import Conjectures.TriangleLogSaving.Ol02.Border00
import Conjectures.TriangleLogSaving.Ol02.Border01
import Conjectures.TriangleLogSaving.Ol02.Border02
import Conjectures.TriangleLogSaving.Ol02.Border03
import Conjectures.TriangleLogSaving.Ol02.Border04
import Conjectures.TriangleLogSaving.Ol02.Border05
import Conjectures.TriangleLogSaving.Ol02.Border06
import Conjectures.TriangleLogSaving.Ol02.Border07
import Conjectures.TriangleLogSaving.Ol02.Border08
import Conjectures.TriangleLogSaving.Ol02.Border09
import Conjectures.TriangleLogSaving.Ol02.Border10

namespace Paired

lemma next4 {w : Job4} {s : List Job4} (h : valid4 w) (u : ∀ v ∈ s, valid4 v) :
    ∀ v ∈ w :: s, valid4 v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|g
  · exact h
  exact u _ g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
lemma checkedLong : allLong := by
  refine ⟨slabs,slabs_ok,?_⟩
  unfold slabs
  refine next4 wide0 ?_
  refine next4 wide1 ?_
  refine next4 widePart2 ?_
  refine next4 widePart3 ?_
  refine next4 widePart4 ?_
  refine next4 widePart5 ?_
  refine next4 widePart6 ?_
  refine next4 widePart7 ?_
  refine next4 widePart8 ?_
  refine next4 widePart9 ?_
  refine next4 widePart10 ?_
  refine next4 widePart11 ?_
  refine next4 widePart12 ?_
  refine next4 widePart13 ?_
  refine next4 widePart14 ?_
  refine next4 widePart15 ?_
  refine next4 widePart16 ?_
  refine next4 widePart17 ?_
  refine next4 widePart18 ?_
  refine next4 widePart19 ?_
  refine next4 widePart20 ?_
  refine next4 widePart21 ?_
  refine next4 widePart22 ?_
  refine next4 widePart23 ?_
  refine next4 widePart24 ?_
  refine next4 widePart25 ?_
  refine next4 widePart26 ?_
  refine next4 widePart27 ?_
  refine next4 widePart28 ?_
  refine next4 widePart29 ?_
  refine next4 widePart30 ?_
  refine next4 widePart31 ?_
  refine next4 widePart32 ?_
  refine next4 widePart33 ?_
  refine next4 widePart34 ?_
  refine next4 widePart35 ?_
  refine next4 widePart36 ?_
  refine next4 widePart37 ?_
  refine next4 widePart38 ?_
  refine next4 widePart39 ?_
  refine next4 widePart40 ?_
  refine next4 widePart41 ?_
  refine next4 widePart42 ?_
  simp
end Paired

namespace Paired
open OE Slice

lemma throughTwo (q : nextCases) : remaining := by
  intro U h low high h1
  by_cases e : PairFree U
  · exact q _ h low high e
  exact rank_two gathered together checkedLong h h1 high e
end Paired

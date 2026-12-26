import Conjectures.TriangleLogSaving.Ol02.Regions00
import Conjectures.TriangleLogSaving.Ol02.Regions01
import Conjectures.TriangleLogSaving.Ol02.Regions02
import Conjectures.TriangleLogSaving.Ol02.Regions03
import Conjectures.TriangleLogSaving.Ol02.Regions04
import Conjectures.TriangleLogSaving.Ol02.Regions05
import Conjectures.TriangleLogSaving.Ol02.Regions06
import Conjectures.TriangleLogSaving.Ol02.Regions07
import Conjectures.TriangleLogSaving.Ol02.Regions08
import Conjectures.TriangleLogSaving.Ol02.Regions09
import Conjectures.TriangleLogSaving.Ol02.Regions10
import Conjectures.TriangleLogSaving.Ol02.Regions11
import Conjectures.TriangleLogSaving.Ol02.Regions12
import Conjectures.TriangleLogSaving.Ol02.Regions13
import Conjectures.TriangleLogSaving.Ol02.Regions14
import Conjectures.TriangleLogSaving.Ol02.Regions15
import Conjectures.TriangleLogSaving.Ol02.Regions16
import Conjectures.TriangleLogSaving.Ol02.Regions17
import Conjectures.TriangleLogSaving.Ol02.Regions18
import Conjectures.TriangleLogSaving.Ol02.Regions19
import Conjectures.TriangleLogSaving.Ol02.Regions20
import Conjectures.TriangleLogSaving.Ol02.Regions21
import Conjectures.TriangleLogSaving.Ol02.Regions22
import Conjectures.TriangleLogSaving.Ol02.Regions23
import Conjectures.TriangleLogSaving.Ol02.Regions24
import Conjectures.TriangleLogSaving.Ol02.Regions25

namespace Slice
open Finset

def jobs : List Job := [(0, 0, 2, 20),(0, 0, 20, 27),(0, 0, 27, 32),(0, 0, 32, 36),(0, 0, 36, 39),(0, 0, 39, 42),(0, 0, 42, 43),(0, 1, 43, 49),(0, 1, 49, 50),(0, 2, 50, 57),(0, 3, 57, 61),(0, 3, 61, 65),(0, 3, 65, 68),(0, 3, 68, 71),(0, 3, 71, 74),(0, 3, 74, 77),(0, 3, 77, 80),(0, 3, 80, 83),(0, 3, 83, 86),(0, 3, 86, 88),(0, 3, 88, 90),(0, 3, 90, 92),(1, 0, 44, 50),(1, 2, 57, 75),(1, 2, 75, 90),(1, 2, 90, 92),(1, 3, 50, 57),(2, 0, 51, 57),(2, 1, 57, 75),(2, 1, 75, 90),(2, 1, 90, 92),(3, 0, 57, 67),(3, 0, 67, 72),(3, 0, 72, 76),(3, 0, 76, 79),(3, 0, 79, 82),(3, 0, 82, 85),(3, 0, 85, 88),(3, 0, 88, 90),(3, 0, 90, 92),(3, 1, 51, 57),(4, 0, 93, 106),(4, 0, 106, 114),(4, 0, 114, 121),(4, 0, 121, 127),(4, 0, 127, 128),(4, 1, 128, 134),(5, 0, 128, 134),(5, 1, 93, 126),(5, 1, 126, 128),(6, 0, 134, 140),(6, 2, 93, 126),(6, 2, 126, 128),(6, 3, 128, 133),(7, 0, 140, 147),(7, 0, 147, 159),(7, 0, 159, 169),(7, 1, 134, 139),(7, 2, 128, 133),(7, 3, 93, 107),(7, 3, 107, 117),(7, 3, 117, 128)]

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 30000 in
lemma gaps : scheduled jobs := by decide +kernel

lemma pick {P : Job → Prop} {a : Job} {l : List Job} (h : P a) (u : ∀ j ∈ l, P j) :
    ∀ j ∈ a::l, P j := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|g
  · exact h
  exact u j g

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
lemma scan : actual := by
  apply all_done gaps
  unfold jobs
  refine pick segment0 ?_
  refine pick segment1 ?_
  refine pick segment2 ?_
  refine pick segment3 ?_
  refine pick segment4 ?_
  refine pick segment5 ?_
  refine pick segment6 ?_
  refine pick segment7 ?_
  refine pick segment8 ?_
  refine pick segment9 ?_
  refine pick segment10 ?_
  refine pick segment11 ?_
  refine pick segment12 ?_
  refine pick segment13 ?_
  refine pick segment14 ?_
  refine pick segment15 ?_
  refine pick segment16 ?_
  refine pick segment17 ?_
  refine pick segment18 ?_
  refine pick segment19 ?_
  refine pick segment20 ?_
  refine pick segment21 ?_
  refine pick segment22 ?_
  refine pick segment23 ?_
  refine pick segment24 ?_
  refine pick segment25 ?_
  refine pick segment26 ?_
  refine pick segment27 ?_
  refine pick segment28 ?_
  refine pick segment29 ?_
  refine pick segment30 ?_
  refine pick segment31 ?_
  refine pick segment32 ?_
  refine pick segment33 ?_
  refine pick segment34 ?_
  refine pick segment35 ?_
  refine pick segment36 ?_
  refine pick segment37 ?_
  refine pick segment38 ?_
  refine pick segment39 ?_
  refine pick segment40 ?_
  refine pick segment41 ?_
  refine pick segment42 ?_
  refine pick segment43 ?_
  refine pick segment44 ?_
  refine pick segment45 ?_
  refine pick segment46 ?_
  refine pick segment47 ?_
  refine pick segment48 ?_
  refine pick segment49 ?_
  refine pick segment50 ?_
  refine pick segment51 ?_
  refine pick segment52 ?_
  refine pick segment53 ?_
  refine pick segment54 ?_
  refine pick segment55 ?_
  refine pick segment56 ?_
  refine pick segment57 ?_
  refine pick segment58 ?_
  refine pick segment59 ?_
  refine pick segment60 ?_
  refine pick segment61 ?_
  simp
end Slice

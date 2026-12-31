import Conjectures.TriangleLogSaving.Lc06.ColRows1
import Conjectures.TriangleLogSaving.Lc06.ColRows2
import Conjectures.TriangleLogSaving.Lc06.ColRows3
import Conjectures.TriangleLogSaving.Lc06.ColRows4
import Conjectures.TriangleLogSaving.Lc06.ColRows5
import Conjectures.TriangleLogSaving.Lc06.ColRows6
import Conjectures.TriangleLogSaving.Lc06.ColRows7
import Conjectures.TriangleLogSaving.Lc06.ColRows8
import Conjectures.TriangleLogSaving.Lc06.ColRows9

namespace LC06

theorem segments : Segment 0 1743392200 162159 :=
  (Segment.join (Segment.join (Segment.join segment1 segment2) (Segment.join segment3 segment4)) (Segment.join (Segment.join segment5 segment6) (Segment.join segment7 (Segment.join segment8 segment9))))

end LC06

import Conjectures.TriangleLogSaving.Ol02.Outer

namespace Four

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma triList : firstThree fan1 trios = true := by decide +kernel

end Four

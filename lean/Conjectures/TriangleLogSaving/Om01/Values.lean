import Conjectures.TriangleLogSaving.Om01.Basic

namespace OM01
open OF04 OF03 OF05 OA07Frame
def fastProfile (t : Bool) (x : Edge) := preProfBoth (rb 105) t x (patterns.map prePat)
def exceptional (x : Edge) := x == a || x == b || x == c || x == d
def unchanged (x : Edge) := exceptional x || (fastProfile true x == fastProfile false x)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 240000000 in
lemma values : (candidates true).all unchanged = true ∧
    [a,b,c,d].all (fun x => allow true x) = true ∧
    (fastList a).length = 489 ∧ (fastList b).length = 741 ∧
    (fastList c).length = 1073 ∧ (fastList d).length = 1073 := by decide +kernel

end OM01

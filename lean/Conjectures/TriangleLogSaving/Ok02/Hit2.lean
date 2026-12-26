import Conjectures.TriangleLogSaving.Ok02.Link
namespace OK2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 85000000 in
lemma hit2 : watch {19,22,30,37,41,47,55,103,121,163,173} 11984313426113406587736348402907092440176613086724096 := by decide +kernel
end OK2

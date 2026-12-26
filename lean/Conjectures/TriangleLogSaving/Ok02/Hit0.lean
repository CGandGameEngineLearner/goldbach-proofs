import Conjectures.TriangleLogSaving.Ok02.Link
namespace OK2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 85000000 in
lemma hit0 : watch {7,19,22,30,37,47,55,103,121,163,173} 11984313426113406587736348402907092440174414063468672 := by decide +kernel
end OK2

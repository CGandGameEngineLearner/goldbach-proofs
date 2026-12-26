import Conjectures.TriangleLogSaving.Ok02.Link
namespace OK2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 85000000 in
lemma hit1 : watch {3,4,7,30,37,47,60,103,121,134,173} 11972621413036537435873658985907019267785507351822488 := by decide +kernel
end OK2

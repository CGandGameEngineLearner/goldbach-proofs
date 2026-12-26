import Conjectures.TriangleLogSaving.Ok02.Link
namespace OK2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 85000000 in
lemma hit3 : watch {0,1,2,30,37,47,103,119,125,173,175} 59863107065073826729542934962626647694189305698189319 := by decide +kernel
end OK2

import Conjectures.TriangleLogSaving.Ok02.Link
namespace OK2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 85000000 in
lemma hit4 : watch {18,19,21,30,37,47,103,121,155,161,175} 47893454327259857878717078607897188580936243871481856 := by decide +kernel
end OK2

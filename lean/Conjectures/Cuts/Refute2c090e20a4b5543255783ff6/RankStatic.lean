import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankEval

open Finset
namespace OA09Rank

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
lemma network : (List.range 179).all static = true := by decide +kernel

end OA09Rank

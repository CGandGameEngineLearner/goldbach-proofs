import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Table17

open OA09Flags
namespace OA09Search

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 260000 in
theorem section17Q2 : (((sections 2 17 g17).drop 49).take 21).flatten = ((out17.drop 192).take 136) := by
  decide +kernel

end OA09Search

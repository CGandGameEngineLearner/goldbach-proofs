import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Memo

open OA09Flags
namespace OA09Search

set_option maxHeartbeats 950000000 in
set_option maxRecDepth 260000 in
theorem checkedG : blockZone17G.all probe = true := by
  apply compactAll
  decide +kernel

end OA09Search

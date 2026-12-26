import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Memo
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.ScanZero

namespace OA09Search

/- Exactly one choice in this block uses no edits in group 17.
Use the separate six-edit check for that choice. -/
set_option maxHeartbeats 950000000 in
set_option maxRecDepth 520000 in
private theorem beforeZero : (blockZone17F.take 350).all probe = true := by
  apply compactAll
  decide +kernel

set_option maxHeartbeats 950000000 in
set_option maxRecDepth 260000 in
private theorem afterZero : (blockZone17F.drop 351).all probe = true := by
  apply compactAll
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 65536 in
theorem checkedF : blockZone17F.all probe = true := by
  have cut : blockZone17F.drop 350 = base17 :: blockZone17F.drop 351 := by
    decide +kernel
  calc
    _ = (blockZone17F.take 350 ++ blockZone17F.drop 350).all probe := by
      rw [List.take_append_drop]
    _ = true := by
      rw [List.all_append, beforeZero, cut, List.all_cons, checkedZero, afterZero]
      rfl

end OA09Search

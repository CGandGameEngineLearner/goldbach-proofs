import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.StageZero

namespace OA09Search

set_option maxHeartbeats 950000000 in
set_option maxRecDepth 620000 in
private theorem partL0 : ((blockZone27A.take 203).take 68).all subprobe = true := by
  decide +kernel

set_option maxHeartbeats 950000000 in
set_option maxRecDepth 620000 in
private theorem partL1 : (((blockZone27A.take 203).drop 68).take 68).all subprobe = true := by
  decide +kernel

set_option maxHeartbeats 950000000 in
set_option maxRecDepth 620000 in
private theorem partL2 : ((blockZone27A.take 203).drop 136).all subprobe = true := by
  decide +kernel

private lemma pullL {k : ℕ} (ha : (((blockZone27A.take 203).drop k).take 68).all subprobe = true)
    (hb : ((blockZone27A.take 203).drop (k+68)).all subprobe = true) : ((blockZone27A.take 203).drop k).all subprobe = true := by
  rw [← List.drop_drop] at hb
  calc
    _ = ((((blockZone27A.take 203).drop k).take 68) ++ ((blockZone27A.take 203).drop k).drop 68).all subprobe := by rw [List.take_append_drop]
    _ = true := by rw [List.all_append, ha, hb]; rfl

theorem stageL : (blockZone27A.take 203).all subprobe = true := by
  exact pullL (k := 0) partL0
    (pullL (k := 68) partL1 partL2)

end OA09Search

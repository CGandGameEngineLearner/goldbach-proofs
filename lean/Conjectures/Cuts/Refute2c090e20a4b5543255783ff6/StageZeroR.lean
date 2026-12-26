import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.StageZero

namespace OA09Search

set_option maxHeartbeats 950000000 in
set_option maxRecDepth 620000 in
private theorem partR0 : ((blockZone27A.drop 204).take 81).all subprobe = true := by
  decide +kernel

set_option maxHeartbeats 950000000 in
set_option maxRecDepth 620000 in
private theorem partR1 : ((blockZone27A.drop 204).drop 81).all subprobe = true := by
  decide +kernel

private lemma pullR {k : ℕ} (ha : (((blockZone27A.drop 204).drop k).take 81).all subprobe = true)
    (hb : ((blockZone27A.drop 204).drop (k+81)).all subprobe = true) : ((blockZone27A.drop 204).drop k).all subprobe = true := by
  rw [← List.drop_drop] at hb
  calc
    _ = ((((blockZone27A.drop 204).drop k).take 81) ++ ((blockZone27A.drop 204).drop k).drop 81).all subprobe := by rw [List.take_append_drop]
    _ = true := by rw [List.all_append, ha, hb]; rfl

theorem stageR : (blockZone27A.drop 204).all subprobe = true := by
  exact pullR (k := 0) partR0 partR1

end OA09Search

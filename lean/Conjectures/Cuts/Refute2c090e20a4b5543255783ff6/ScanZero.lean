import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.StageZeroL
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.StageZeroM
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.StageZeroR
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.StageZeroB
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.StageZeroC

namespace OA09Search

theorem checkedZero : probe base17 = true := by
  have split : blockZone27A =
      (blockZone27A.take 203) ++ ((blockZone27A.drop 203).take 1) ++
        (blockZone27A.drop 204) := by
    rw [List.append_assoc,
      show blockZone27A.drop 204 = (blockZone27A.drop 203).drop 1 from
        (List.drop_drop (i := 1) (j := 203) (l := blockZone27A)).symm, List.take_append_drop, List.take_append_drop]
  apply combineProbe
  rw [out27, split]
  simp only [List.all_append, stageL, stageM, stageR, stageB, stageC, Bool.and_self]

end OA09Search

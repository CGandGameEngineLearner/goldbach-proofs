import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Valid17
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice17Q00
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice17Q01
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice17Q02
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice17Q03
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice17Q04
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice17Q05
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice17Q06
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice17Q07
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice17Q08

open OA09Flags
namespace OA09Search

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 260000 in
theorem run17 : runBoard 17 g17 = out17 := by
  rw [← sections_spec 2]
  refine join_sections (i := 31) (j := 96) section17Q0 ?_
  refine join_sections (i := 18) (j := 96) section17Q1 ?_
  rw [List.drop_drop, List.drop_drop]
  refine join_sections (i := 21) (j := 136) section17Q2 ?_
  rw [List.drop_drop, List.drop_drop]
  refine join_sections (i := 18) (j := 184) section17Q3 ?_
  rw [List.drop_drop, List.drop_drop]
  refine join_sections (i := 15) (j := 128) section17Q4 ?_
  rw [List.drop_drop, List.drop_drop]
  refine join_sections (i := 1) (j := 320) section17Q5 ?_
  rw [List.drop_drop, List.drop_drop]
  refine join_sections (i := 1) (j := 320) section17Q6 ?_
  rw [List.drop_drop, List.drop_drop]
  refine join_sections (i := 1) (j := 384) section17Q7 ?_
  rw [List.drop_drop, List.drop_drop]
  exact section17Q8

end OA09Search

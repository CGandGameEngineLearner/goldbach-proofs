import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Valid27
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice27Q00
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice27Q01
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice27Q02
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice27Q03
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice27Q04
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice27Q05
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice27Q06
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Slice27Q07

open OA09Flags
namespace OA09Search

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 260000 in
theorem run27 : runBoard 27 g27 = out27 := by
  rw [← sections_spec 1]
  refine join_sections (i := 3) (j := 48) section27Q0 ?_
  refine join_sections (i := 4) (j := 32) section27Q1 ?_
  rw [List.drop_drop, List.drop_drop]
  refine join_sections (i := 4) (j := 106) section27Q2 ?_
  rw [List.drop_drop, List.drop_drop]
  refine join_sections (i := 4) (j := 106) section27Q3 ?_
  rw [List.drop_drop, List.drop_drop]
  refine join_sections (i := 3) (j := 70) section27Q4 ?_
  rw [List.drop_drop, List.drop_drop]
  refine join_sections (i := 3) (j := 174) section27Q5 ?_
  rw [List.drop_drop, List.drop_drop]
  refine join_sections (i := 3) (j := 200) section27Q6 ?_
  rw [List.drop_drop, List.drop_drop]
  exact section27Q7

end OA09Search

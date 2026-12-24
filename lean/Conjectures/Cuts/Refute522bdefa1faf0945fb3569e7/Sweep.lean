import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.SweepPart0
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.SweepPart1
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.SweepPart2
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.SweepPart3
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.SweepPart4
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.SweepPart5
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.SweepPart6

namespace KAO.SweepCert
lemma splitList : indices = ([0, 1, 2, 3] ++
      [4, 5, 6, 7] ++
      [8, 9, 10, 11] ++
      [12, 13, 14, 15] ++
      [16, 17, 18, 19] ++
      [20, 21, 22, 23] ++
      [24, 25, 26, 27] : List ℕ) := by rfl

set_option maxHeartbeats 4000000 in
lemma allSafe : indices.all safeRow = true := by
  simp only [splitList,List.all_append,block0,block1,block2,block3,block4,block5,block6,Bool.and_self]
end KAO.SweepCert

namespace KAO
open SweepCert

theorem sweepDone : sweepOK := by
  apply sweep_all
  intro p hp
  apply List.all_eq_true.mp allSafe
  rw [← List.mem_toFinset,indices_ok.1]
  exact hp

end KAO

import Conjectures.TriangleLogSaving.Kt02.SweepPart0
import Conjectures.TriangleLogSaving.Kt02.SweepPart1
import Conjectures.TriangleLogSaving.Kt02.SweepPart2
import Conjectures.TriangleLogSaving.Kt02.SweepPart3
import Conjectures.TriangleLogSaving.Kt02.SweepPart4
import Conjectures.TriangleLogSaving.Kt02.SweepPart5
import Conjectures.TriangleLogSaving.Kt02.SweepPart6

/- 本文件依据 Amaori 在哥德巴赫研究台的 KT04 证明修改，原作采用 Apache-2.0。
   原作校验值 5394c9a96cee7b92aa8119e86c703789545c412e83e8fc5b54ef4b7bbaf620f6。
   本题改用三组偶交的构造，重新计算见证及其有限证书，并调整模块及命名空间。 -/

namespace KTTwo.SweepCert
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
end KTTwo.SweepCert

namespace KTTwo
open SweepCert

theorem sweepDone : sweepOK := by
  apply sweep_all
  intro p hp
  apply List.all_eq_true.mp allSafe
  rw [← List.mem_toFinset,indices_ok.1]
  exact hp

end KTTwo

import Conjectures.TriangleLogSaving.Jg13.SweepPart0
import Conjectures.TriangleLogSaving.Jg13.SweepPart1
import Conjectures.TriangleLogSaving.Jg13.SweepPart2
import Conjectures.TriangleLogSaving.Jg13.SweepPart3
import Conjectures.TriangleLogSaving.Jg13.SweepPart4
import Conjectures.TriangleLogSaving.Jg13.SweepPart5
import Conjectures.TriangleLogSaving.Jg13.SweepPart6

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K.SweepCert
lemma splitList : indices = ([0, 1, 2, 3] ++
      [4, 5, 6, 7] ++
      [8, 9, 10, 11] ++
      [12, 13, 14, 15] ++
      [16, 17, 18, 19] ++
      [20, 21, 22, 23] ++
      [24, 25] : List ℕ) := by rfl

set_option maxHeartbeats 4000000 in
lemma allSafe : indices.all safeRow = true := by
  simp only [splitList, List.all_append, block0, block1, block2, block3, block4, block5, block6, Bool.and_self]
end JG13K.SweepCert

namespace JG13K
open SweepCert
theorem sweepDone : sweepOK := by
  apply sweep_all
  intro p hp
  apply List.all_eq_true.mp allSafe
  rw [← List.mem_toFinset, indices_ok.1]
  exact hp
end JG13K

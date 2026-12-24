import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.SweepData

namespace KAO.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow4 : safeRow 4 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow5 : safeRow 5 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow6 : safeRow 6 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow7 : safeRow 7 = true := by decide +kernel

lemma block1 : ([4, 5, 6, 7] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow4
  · exact sweepRow5
  · exact sweepRow6
  · exact sweepRow7

end KAO.SweepCert

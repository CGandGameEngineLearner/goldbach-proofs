import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.SweepData

namespace KAO.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow16 : safeRow 16 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow17 : safeRow 17 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow18 : safeRow 18 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow19 : safeRow 19 = true := by decide +kernel

lemma block4 : ([16, 17, 18, 19] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow16
  · exact sweepRow17
  · exact sweepRow18
  · exact sweepRow19

end KAO.SweepCert

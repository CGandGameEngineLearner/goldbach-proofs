import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.SweepData

namespace KAO.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow24 : safeRow 24 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow25 : safeRow 25 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow26 : safeRow 26 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow27 : safeRow 27 = true := by decide +kernel

lemma block6 : ([24, 25, 26, 27] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow24
  · exact sweepRow25
  · exact sweepRow26
  · exact sweepRow27

end KAO.SweepCert

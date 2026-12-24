import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.SweepData

namespace KAO.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow12 : safeRow 12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow13 : safeRow 13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow14 : safeRow 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow15 : safeRow 15 = true := by decide +kernel

lemma block3 : ([12, 13, 14, 15] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow12
  · exact sweepRow13
  · exact sweepRow14
  · exact sweepRow15

end KAO.SweepCert

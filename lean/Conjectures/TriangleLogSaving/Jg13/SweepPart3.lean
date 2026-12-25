import Conjectures.TriangleLogSaving.Jg13.SweepData

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow12 : safeRow 12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow13 : safeRow 13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow14 : safeRow 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow15 : safeRow 15 = true := by decide +kernel

lemma block3 : ([12, 13, 14, 15] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow12
  · exact sweepRow13
  · exact sweepRow14
  · exact sweepRow15

end JG13K.SweepCert

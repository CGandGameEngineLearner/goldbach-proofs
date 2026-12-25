import Conjectures.TriangleLogSaving.Jg13.SweepData

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow4 : safeRow 4 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow5 : safeRow 5 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow6 : safeRow 6 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow7 : safeRow 7 = true := by decide +kernel

lemma block1 : ([4, 5, 6, 7] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow4
  · exact sweepRow5
  · exact sweepRow6
  · exact sweepRow7

end JG13K.SweepCert

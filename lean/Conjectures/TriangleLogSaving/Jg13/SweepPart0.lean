import Conjectures.TriangleLogSaving.Jg13.SweepData

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow0 : safeRow 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow1 : safeRow 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow2 : safeRow 2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow3 : safeRow 3 = true := by decide +kernel

lemma block0 : ([0, 1, 2, 3] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow0
  · exact sweepRow1
  · exact sweepRow2
  · exact sweepRow3

end JG13K.SweepCert

import Conjectures.TriangleLogSaving.Jg13.SweepData

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow20 : safeRow 20 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow21 : safeRow 21 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow22 : safeRow 22 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
lemma sweepRow23 : safeRow 23 = true := by decide +kernel

lemma block5 : ([20, 21, 22, 23] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow20
  · exact sweepRow21
  · exact sweepRow22
  · exact sweepRow23

end JG13K.SweepCert

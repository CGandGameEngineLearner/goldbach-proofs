import Conjectures.TriangleLogSaving.Kt03.SweepData

/- SPDX-License-Identifier: Apache-2.0
   Modified for KT03 from xc01, Kc05.SweepPart0 (goldbach-proofs f805fa5b39). -/

namespace KTThree.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma sweepRow0 : safeRow 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma sweepRow1 : safeRow 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma sweepRow2 : safeRow 2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma sweepRow3 : safeRow 3 = true := by decide +kernel

lemma block0 : ([0, 1, 2, 3] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow0
  · exact sweepRow1
  · exact sweepRow2
  · exact sweepRow3

end KTThree.SweepCert

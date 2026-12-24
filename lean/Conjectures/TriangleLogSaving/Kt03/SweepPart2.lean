import Conjectures.TriangleLogSaving.Kt03.SweepData

/- SPDX-License-Identifier: Apache-2.0
   Modified for KT03 from xc01, Kc05.SweepPart2 (goldbach-proofs f805fa5b39). -/

namespace KTThree.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma sweepRow8 : safeRow 8 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma sweepRow9 : safeRow 9 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma sweepRow10 : safeRow 10 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma sweepRow11 : safeRow 11 = true := by decide +kernel

lemma block2 : ([8, 9, 10, 11] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow8
  · exact sweepRow9
  · exact sweepRow10
  · exact sweepRow11

end KTThree.SweepCert

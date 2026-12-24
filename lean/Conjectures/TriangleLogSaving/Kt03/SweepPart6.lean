import Conjectures.TriangleLogSaving.Kt03.SweepData

/- SPDX-License-Identifier: Apache-2.0
   Modified for KT03 from xc01, Kc05.SweepPart6 (goldbach-proofs f805fa5b39). -/

namespace KTThree.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma sweepRow24 : safeRow 24 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma sweepRow25 : safeRow 25 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma sweepRow26 : safeRow 26 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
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

end KTThree.SweepCert

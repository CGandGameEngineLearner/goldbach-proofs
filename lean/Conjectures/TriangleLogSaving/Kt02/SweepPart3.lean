import Conjectures.TriangleLogSaving.Kt02.SweepData

/- 本文件依据 Amaori 在哥德巴赫研究台的 KT04 证明修改，原作采用 Apache-2.0。
   原作校验值 5394c9a96cee7b92aa8119e86c703789545c412e83e8fc5b54ef4b7bbaf620f6。
   本题改用三组偶交的构造，重新计算见证及其有限证书，并调整模块及命名空间。 -/

namespace KTTwo.SweepCert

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

end KTTwo.SweepCert

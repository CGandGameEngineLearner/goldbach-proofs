import Conjectures.TriangleLogSaving.Oe03.HiGraph

namespace O3.Hi
def lineBatch (n : ℕ) := ((nearZ.drop n).take 1).all lineGood

private lemma step (n : ℕ) (hf : lineBatch n = true)
    (ht : (nearZ.drop (n + 1)).all lineGood = true) :
    (nearZ.drop n).all lineGood = true := by
  let l := nearZ.drop n
  have h : (l.take 1 ++ l.drop 1).all lineGood = true := by
    rw [List.all_append]
    dsimp only [l]
    unfold lineBatch at hf
    rw [List.drop_drop, hf, ht]
    rfl
  rwa [List.take_append_drop] at h

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem tail : (nearZ.drop 10).all lineGood = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p0 : lineBatch 0 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p1 : lineBatch 1 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p2 : lineBatch 2 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p3 : lineBatch 3 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p4 : lineBatch 4 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p5 : lineBatch 5 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p6 : lineBatch 6 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p7 : lineBatch 7 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p8 : lineBatch 8 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p9 : lineBatch 9 = true := by decide +kernel

theorem line_ok : nearZ.all lineGood = true := by
  have t : (nearZ.drop 0).all lineGood = true :=
    step 0 p0 (
      step 1 p1 (
      step 2 p2 (
      step 3 p3 (
      step 4 p4 (
      step 5 p5 (
      step 6 p6 (
      step 7 p7 (
      step 8 p8 (
      step 9 p9 (
      tail))))))))))
  simpa using t

end O3.Hi

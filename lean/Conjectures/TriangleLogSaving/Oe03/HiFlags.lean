import Conjectures.TriangleLogSaving.Oe03.HiGraph

namespace O3.Hi
private lemma step (n : ℕ) (hf : batch n = true)
    (ht : (table.drop (n + 540)).all flagged = true) :
    (table.drop n).all flagged = true := by
  let l := table.drop n
  have h : (l.take 540 ++ l.drop 540).all flagged = true := by
    rw [List.all_append]
    dsimp only [l]
    unfold batch at hf
    rw [List.drop_drop, hf, ht]
    rfl
  rwa [List.take_append_drop] at h

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem tail : (table.drop 4860).all flagged = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p0 : batch 0 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p1 : batch 540 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p2 : batch 1080 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p3 : batch 1620 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p4 : batch 2160 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p5 : batch 2700 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p6 : batch 3240 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p7 : batch 3780 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p8 : batch 4320 = true := by decide +kernel

theorem flags_ok : table.all flagged = true := by
  have t : (table.drop 0).all flagged = true :=
    step 0 p0 (
      step 540 p1 (
      step 1080 p2 (
      step 1620 p3 (
      step 2160 p4 (
      step 2700 p5 (
      step 3240 p6 (
      step 3780 p7 (
      step 4320 p8 (
      tail)))))))))
  simpa using t

end O3.Hi

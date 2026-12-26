import Conjectures.TriangleLogSaving.Oe02.HiPlaneDefs

namespace OE.Hi

private lemma join_listed (n : ℕ) (hf : group n = true)
    (ht : ((triples 0).drop (n + 768)).all listed = true) :
    ((triples 0).drop n).all listed = true := by
  let l := (triples 0).drop n
  have h : (l.take 768 ++ l.drop 768).all listed = true := by
    rw [List.all_append]
    dsimp only [l]
    unfold group at hf
    rw [List.drop_drop, hf, ht]
    rfl
  rwa [List.take_append_drop] at h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma remainder : ((triples 0).drop 5376).all listed = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block0 : group 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block1 : group 768 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block2 : group 1536 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block3 : group 2304 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block4 : group 3072 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block5 : group 3840 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block6 : group 4608 = true := by decide +kernel

theorem patterns_ok : (triples 0).all listed = true := by
  have h : ((triples 0).drop 0).all listed = true :=
    join_listed 0 block0 (
      join_listed 768 block1 (
      join_listed 1536 block2 (
      join_listed 2304 block3 (
      join_listed 3072 block4 (
      join_listed 3840 block5 (
      join_listed 4608 block6 (remainder)))))))
  simpa using h

end OE.Hi

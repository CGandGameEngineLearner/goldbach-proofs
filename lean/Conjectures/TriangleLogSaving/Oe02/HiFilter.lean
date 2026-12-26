import Conjectures.TriangleLogSaving.Oe02.HiClique

namespace OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
private theorem group0 : front ((ss.drop 0).take 64) = true := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
private theorem group1 : front ((ss.drop 64).take 64) = true := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
private theorem group2 : front ((ss.drop 128).take 64) = true := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
private theorem group3 : front ((ss.drop 192).take 64) = true := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
private theorem group4 : front ((ss.drop 256).take 64) = true := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
private theorem group5 : front ((ss.drop 320).take 64) = true := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
private theorem group6 : front ((ss.drop 384).take 64) = true := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
private theorem group7 : front ((ss.drop 448).take 64) = true := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
private theorem group8 : front ((ss.drop 512).take 64) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
private theorem tail_true : front (ss.drop 576) = true := by decide +kernel
lemma full : front ss = true := by
  have h : front (ss.drop 0) = true :=
    join 0 group0 (
      join 64 group1 (
      join 128 group2 (
      join 192 group3 (
      join 256 group4 (
      join 320 group5 (
      join 384 group6 (
      join 448 group7 (
      join 512 group8 (tail_true)))))))))
  simpa using h

lemma few_two_bound (h : Model U Y S) : (few Y 2).card ≤ 4 := by
  have hs : avoids 5 ss = true := by
    rw [avoids]
    exact full
  exact Nat.le_of_lt_succ (size_lt h 5 ss (few Y 2) hs fun i hi =>
    ⟨(few_elem h hi).1, ss_mem h hi⟩)

end OE.Hi

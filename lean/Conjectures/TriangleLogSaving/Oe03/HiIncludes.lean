import Conjectures.TriangleLogSaving.Oe03.HiQData

namespace O3.Hi
def rowKeys (i : ℕ) : Bool :=
  (List.range 175).all fun j => !decide (i < j) ||
    includes 117 (packed (code i ^^^ code j)) (256*i+j)

def keyBatch (n : ℕ) : Bool := (((List.range 175).drop n).take 24).all rowKeys

private lemma step (n : ℕ) (hf : keyBatch n = true)
    (ht : ((List.range 175).drop (n + 24)).all rowKeys = true) :
    ((List.range 175).drop n).all rowKeys = true := by
  let l := (List.range 175).drop n
  have h : (l.take 24 ++ l.drop 24).all rowKeys = true := by
    rw [List.all_append]
    dsimp only [l]
    unfold keyBatch at hf
    rw [List.drop_drop, hf, ht]
    rfl
  rwa [List.take_append_drop] at h

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem tail : ((List.range 175).drop 168).all rowKeys = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p0 : keyBatch 0 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p1 : keyBatch 24 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p2 : keyBatch 48 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p3 : keyBatch 72 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p4 : keyBatch 96 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p5 : keyBatch 120 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
private theorem p6 : keyBatch 144 = true := by decide +kernel

theorem contains_all : (List.range 175).all rowKeys = true := by
  have t : ((List.range 175).drop 0).all rowKeys = true :=
    step 0 p0 (
      step 24 p1 (
      step 48 p2 (
      step 72 p3 (
      step 96 p4 (
      step 120 p5 (
      step 144 p6 (
      tail)))))))
  simpa using t

end O3.Hi

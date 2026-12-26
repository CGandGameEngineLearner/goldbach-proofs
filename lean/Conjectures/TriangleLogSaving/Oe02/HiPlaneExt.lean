import Conjectures.TriangleLogSaving.Oe02.HiPlaneDefs

namespace OE.Hi


set_option maxHeartbeats 3500000 in
set_option maxRecDepth 40000 in
theorem small_extensions : noTwo = true := by decide +kernel

theorem unique_short : ∀ l ∈ patterns, l.length ≤ 2 → l = [27,116] := by decide +kernel

def quadBases : List ((Atom × Atom) × Atom) :=
  bases.flatMap fun p =>
    ((cells [27,116]).filter fun e => pref p.1 p.2 e.t && fits p.1 p.2 e).map fun a => (p,a)

def quad (l : List ℕ) : Bool :=
  !(l.length == 3) || quadBases.all fun p =>
    finalRow p.1.1 p.1.2 p.2 (27 :: l) && finalRow p.1.1 p.1.2 p.2 (116 :: l)

def quadBlock (n : ℕ) : Bool := (((triples (ep 27)).drop n).take 640).all quad


private lemma join_quad (n : ℕ) (hf : quadBlock n = true)
    (ht : ((triples (ep 27)).drop (n + 640)).all quad = true) :
    ((triples (ep 27)).drop n).all quad = true := by
  let l := (triples (ep 27)).drop n
  have h : (l.take 640 ++ l.drop 640).all quad = true := by
    rw [List.all_append]
    dsimp only [l]
    unfold quadBlock at hf
    rw [List.drop_drop, hf, ht]
    rfl
  rwa [List.take_append_drop] at h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma remainder : ((triples (ep 27)).drop 5120).all quad = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block0 : quadBlock 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block1 : quadBlock 640 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block2 : quadBlock 1280 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block3 : quadBlock 1920 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block4 : quadBlock 2560 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block5 : quadBlock 3200 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block6 : quadBlock 3840 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private lemma block7 : quadBlock 4480 = true := by decide +kernel

theorem fourth_extensions : (triples (ep 27)).all quad = true := by
  have h : ((triples (ep 27)).drop 0).all quad = true :=
    join_quad 0 block0 (
      join_quad 640 block1 (
      join_quad 1280 block2 (
      join_quad 1920 block3 (
      join_quad 2560 block4 (
      join_quad 3200 block5 (
      join_quad 3840 block6 (
      join_quad 4480 block7 (remainder))))))))
  simpa using h

end OE.Hi

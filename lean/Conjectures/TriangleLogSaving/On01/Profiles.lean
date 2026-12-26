import Conjectures.TriangleLogSaving.On01.Light
import Conjectures.TriangleLogSaving.Of03.Fast

/-!
Use the pattern preprocessing of OF04.Values and the bucket count of OF03.Fast.
Each missed pattern contributes a single bit. The packed table has one
five-bit entry for each erasure, taken from the first position of that
erasure in OF05.patterns. The two repeated erasures 86 and 177 occupy a
second bit for the finer comparison. The lemma tag_iff checks both codings.
-/

namespace ON01
open OA07Frame OF02Frame OF05 OF04 OF03 Finset

private def tag (same : Bool) (p : Pattern) : ℕ :=
  if same && p.er == 86 && p.flips.length == 3 then 8 else
  if same && p.er == 177 && p.flips.length == 3 then 9 else
  (528294531266356099308220949959171575531221856976880550020413946742039603217164012645507440574184298482696606566237994284111581329240934589851894052290486586254001062458338146380941146596677870018153281755205983899036187724548778914949367928544493649727031993950982373376 >>> (5 * p.er)) % 32

private def prepared (same : Bool) : List (ℕ × PrePat) :=
  patterns.map fun p => (2 ^ tag same p, prePat p)

private def marks (c : Edge) : List (ℕ × PrePat) → ℕ
  | [] => 0
  | (b,pp) :: rest =>
    let fl := ((pp.vec >>> (20 * c.1)) % 1048576) + ((pp.vec >>> (20 * c.2)) % 1048576) == 1048576
    let lost := fl || !preBlocks pp.flipsData c.1 c.2
    (if lost then b else 0) ||| marks c rest

def failureProfile (same : Bool) (c : Edge) : ℕ × ℕ :=
  let m := marks c (prepared same)
  (m,m)

set_option maxHeartbeats 8000000 in
private lemma tag_iff (same : Bool) {p q : Pattern} (hp : p ∈ patterns) (hq : q ∈ patterns) :
    tag same p = tag same q ↔ (if same then OF05.key p = OF05.key q else p.er = q.er) := by
  have h : ∀ t : Bool, ∀ a ∈ patterns, ∀ b ∈ patterns,
      tag t a = tag t b ↔ (if t then OF05.key a = OF05.key b else a.er = b.er) := by
    decide +kernel
  exact h same _ hp _ hq

private lemma marked (same : Bool) (c : Edge) (i : ℕ) (ps : List Pattern) :
    (marks c (ps.map fun p => (2 ^ tag same p, prePat p))).testBit i = true ↔
      ∃ p ∈ ps, tag same p = i ∧ miss false p c = true := by
  induction ps with
  | nil => simp [marks]
  | cons p ps ih =>
    have needed : ((((prePat p).vec >>> (20 * c.1)) % 1048576 +
        ((prePat p).vec >>> (20 * c.2)) % 1048576 == 1048576) ||
        !preBlocks (prePat p).flipsData c.1 c.2) = miss false p c := by
      rw [preBlocks_eq,natFlat_eq]
      simp [miss,flat,prePat,Pattern.d]
    rw [List.map_cons, marks]
    simp only [needed, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    cases hx : miss false p c <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_two_pow,
        decide_eq_true_eq, Nat.zero_testBit] <;> grind

def Clash (same : Bool) (x y : Edge) : Prop :=
  ∃ p ∈ patterns, ∃ q ∈ patterns,
    (if same then OF05.key p = OF05.key q else p.er = q.er) ∧
    miss false p x = true ∧ miss false q y = true

lemma compatible_iff (same : Bool) (x y : Edge) :
    compatible (failureProfile same x) (failureProfile same y) = true ↔ ¬ Clash same x y := by
  suffices (marks x (prepared same) &&& marks y (prepared same)) = 0 ↔ ¬ Clash same x y by
    simp only [compatible, failureProfile, Bool.and_eq_true, beq_iff_eq]
    rw [Nat.and_comm (marks y (prepared same)), and_self, this]
  constructor
  · rintro zero ⟨p,hp,q,hq,eq,px,qy⟩
    have u := (marked same x (tag same p) patterns).mpr ⟨p,hp,rfl,px⟩
    have v := (marked same y (tag same p) patterns).mpr
      ⟨q,hq,((tag_iff same hp hq).mpr eq).symm,qy⟩
    have h := congrArg (fun n : ℕ => n.testBit (tag same p)) zero
    simp [prepared, Nat.testBit_and, u, v] at h
  · intro h
    by_contra ne
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero ne
    rw [Nat.testBit_and] at hi
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp hi
    obtain ⟨p,hp,ep,px⟩ := (marked same x i patterns).mp u
    obtain ⟨q,hq,eq,qy⟩ := (marked same y i patterns).mp v
    exact h ⟨p,hp,q,hq,(tag_iff same hp hq).mp (ep.trans eq.symm),px,qy⟩

end ON01

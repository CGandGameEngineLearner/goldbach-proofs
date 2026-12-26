import Conjectures.TriangleLogSaving.Ot01.Probes

namespace OT01
open Finset

def part (i : ℕ) : ℕ := if i < 6 then i else if i < 8 then 6 else if i < 10 then 7 else 8

def block (m : ℕ) : ℕ :=
  match (List.range 14).find? (flag m) with
  | none => 9
  | some i => part i

def opposite (m : ℕ) := m ^^^ (2^171 - 1)
def rep (m : ℕ) := min m (opposite m)

def matchesColor (w : ℕ) (z : ℤ) (p : ℕ × ℕ) : Bool :=
  w == rep p.1 && z.natAbs == (stripe p.2).natAbs

def quiet (f : ℕ → Bool) (l h : ℕ) : Bool := ((List.range h).drop l).all fun i => !f i

def shape (f : ℕ → Bool) (m b : ℕ) (z : ℤ) : Bool :=
  if b = 9 then true else
  if b < 6 then z == 0 && quiet f 14 35 else
  if z = 0 then
    if b = 6 then !(f 6 && f 7) || quiet f 20 35 else
    if b = 7 then !(f 8 && f 9) || (quiet f 14 20 && quiet f 25 35) else
    if b = 8 then !(f 10 && f 11 && f 12 && f 13) || !f 26 else true
  else (catalogue b).any (matchesColor m z)

def allowed (m : ℕ) (z : ℤ) : Bool :=
  let b := block m
  ((List.range 14).all fun i => !(flag m i) || part i == b) &&
    shape (flag m) (rep m) b z

lemma opp_mark {C : Finset ℕ} (hs : C ⊆ D) :
    mark (D \ C) = opposite (mark C) := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [mem_mark,mem_sdiff,opposite,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  by_cases hx : x < 171
  · simp [hx,Bool.eq_false_iff,mem_mark]
    exact fun _ => mem_range.mpr hx
  · have h : x ∉ C := fun e => hx (mem_range.mp (hs e))
    simp [hx,(show x ∉ D from fun a => hx (mem_range.mp a)),mem_mark,h]

private lemma flags_change (m : ℕ) : flag (opposite m) = flag m := by
  funext i
  have hi : ∀ j ∈ range 35, (probe j).1 < 171 ∧ (probe j).2.1 < 171 ∧
      (probe j).2.2.1 < 171 ∧ (probe j).2.2.2 < 171 := by decide +kernel
  have hh : (probe i).1 < 171 ∧ (probe i).2.1 < 171 ∧ (probe i).2.2.1 < 171 ∧
      (probe i).2.2.2 < 171 := by
    by_cases h : i < 35
    · exact hi i (mem_range.mpr h)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [Nat.add_comm]
      change 0 < 171 ∧ 0 < 171 ∧ 0 < 171 ∧ 0 < 171
      decide
  unfold flag
  generalize probe i = q at hh ⊢
  obtain ⟨x,y,t,z⟩ := q
  obtain ⟨a,b,d,c⟩ := hh
  change x < 171 at a
  change y < 171 at b
  change t < 171 at d
  change z < 171 at c
  simp only [opposite,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true a,
    decide_eq_true b,decide_eq_true c,decide_eq_true d]
  split <;> cases m.testBit x <;> cases m.testBit y <;> cases m.testBit t <;>
    cases m.testBit z <;> rfl

private lemma change_sign (f : ℕ → Bool) (m b : ℕ) (z : ℤ) :
    shape f m b (-z) = shape f m b z := by
  simp only [shape,neg_eq_zero,show (-z == 0) = (z == 0) by apply Bool.eq_iff_iff.mpr; simp]
  have e : matchesColor m (-z) = matchesColor m z := by
    funext p
    simp [matchesColor]
  rw [e]

set_option maxRecDepth 8192 in
private lemma all_zero : ∑ x ∈ D, coeff x = 0 := by
  have h : ((List.range 171).map coeff).sum = 0 := by decide +kernel
  rw [← List.sum_toFinset coeff List.nodup_range,List.toFinset_range] at h
  exact h

theorem flip_ok {C : Finset ℕ} (hs : C ⊆ D) :
    allowed (mark (D \ C)) (total (D \ C)) = allowed (mark C) (total C) := by
  have ht : total (D \ C) = -total C := by
    have h := all_zero
    rw [← sum_sdiff hs] at h
    exact eq_neg_of_add_eq_zero_left h
  have hp : rep (opposite (mark C)) = rep (mark C) := by
    simp only [rep,opposite,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,min_comm]
  rw [opp_mark hs,ht]
  simp only [allowed,block,flags_change,hp,change_sign]

end OT01

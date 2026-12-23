import Conjectures.TriangleLogSaving.Jd03.Rows

open Finset
open JRSeven (D I)
namespace JD03

-- Two rows suffice exactly when a witness survives every single erasure.
def Survives (x y z w : ℕ) : Prop :=
  ∀ e : ℕ, ∃ i ∈ I, i ≠ e ∧ side i x ≠ side i y ∧ side i z = side i w

lemma swap_left {x y z w : ℕ} (h : Survives x y z w) : Survives y x z w := by
  intro e
  obtain ⟨i,hi,ne,a,b⟩ := h e
  exact ⟨i,hi,ne,Ne.symm a,b⟩

lemma swap_right {x y z w : ℕ} (h : Survives x y z w) : Survives x y w z := by
  intro e
  obtain ⟨i,hi,ne,a,b⟩ := h e
  exact ⟨i,hi,ne,a,b.symm⟩

-- These are the new point and all endpoints of the nine old pairs.
def touched : List ℕ :=
  [81,8,23,25,28,30,31,32,42,49,60,63,64,69,73,77,108,140,150]

def ground := Puncture.mask (List.range 171)

lemma in_ground {w : ℕ} (hw : w ∈ D) : ground.testBit w = true :=
  (Puncture.mark _ _).mpr (List.mem_range.mpr (mem_range.mp hw))

def agrees (i : ℕ) :=
  if (bits i).testBit 81 then bits i else ground ^^^ bits i

lemma agrees_iff {i w : ℕ} (hi : i ∈ I) (hw : w ∈ D) :
    (agrees i).testBit w = true ↔ side i 81 = side i w := by
  rw [side_bit hi (by decide : 81 ∈ D), side_bit hi hw]
  unfold agrees
  cases (bits i).testBit 81 <;> cases h : (bits i).testBit w <;>
    simp [Nat.testBit_xor, in_ground hw, h]

-- Use one bit per possible fourth point. The first word records at
-- least one witness, the second at least two distinct witnesses.
def cover : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | i :: l =>
    let a := cover l
    if i ∈ l then a else (a.1 ||| agrees i, a.2 ||| (a.1 &&& agrees i))

lemma cover_sound (l : List ℕ) (w : ℕ) :
    ((cover l).1.testBit w = true → ∃ i ∈ l, (agrees i).testBit w = true) ∧
    ((cover l).2.testBit w = true → ∀ e : ℕ, ∃ i ∈ l, i ≠ e ∧ (agrees i).testBit w = true) := by
  induction l with
  | nil => simp [cover]
  | cons i l ih =>
    simp only [cover]
    split
    · constructor
      · intro h
        obtain ⟨j,hj,hb⟩ := ih.1 h
        exact ⟨j,List.mem_cons_of_mem _ hj,hb⟩
      · intro h e
        obtain ⟨j,hj,hb⟩ := ih.2 h e
        exact ⟨j,List.mem_cons_of_mem _ hj,hb⟩
    · rename_i fresh
      simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
      constructor
      · rintro (h|h)
        · obtain ⟨j,hj,hb⟩ := ih.1 h
          exact ⟨j,List.mem_cons_of_mem _ hj,hb⟩
        · exact ⟨i,List.mem_cons_self,h⟩
      · rintro (h|⟨h,g⟩) e
        · obtain ⟨j,hj,hb⟩ := ih.2 h e
          exact ⟨j,List.mem_cons_of_mem _ hj,hb⟩
        · by_cases he : i = e
          · subst e
            obtain ⟨j,hj,hb⟩ := ih.1 h
            exact ⟨j,List.mem_cons_of_mem _ hj,fun eq => fresh (eq ▸ hj),hb⟩
          · exact ⟨i,List.mem_cons_self,he,g⟩

-- The lists are only hints. Each row used by the checker must really
-- separate x and y and have a valid index.
def incident (x : ℕ) :=
  if x = 81 then [8,9,10,37,92,94,28,29,30,31,33,35,52,75,78] else C28.cols x

def candidates (x y : ℕ) :=
  (incident x ++ incident y).filter fun i =>
    decide (i < 175) && ((bits i).testBit x != (bits i).testBit y)

def exceptPair (x y : ℕ) : ℕ :=
  if x = 81 then 2^y else if y = 81 then 2^x else 0

def passed (x y : ℕ) :=
  decide (x = y) || (((cover (candidates x y)).2 ||| exceptPair x y) == ground)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 210000000 in
lemma passed_all : touched.all (fun x => (List.range 171).all (passed x)) = true := by
  decide +kernel

lemma special {x y w : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hw : w ∈ D)
    (hne : x ≠ y) (ht : x ∈ touched)
    (h₁ : x = 81 → y ≠ w) (h₂ : y = 81 → x ≠ w) :
    Survives x y 81 w := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp passed_all _ ht) y
    (List.mem_range.mpr (mem_range.mp hy))
  have hc : (cover (candidates x y)).2 ||| exceptPair x y = ground := by
    simpa only [passed, hne, decide_false, Bool.false_or, beq_iff_eq] using h
  have hw' := in_ground hw
  rw [← hc, Nat.testBit_or, Bool.or_eq_true] at hw'
  have ho : (exceptPair x y).testBit w ≠ true := by
    unfold exceptPair
    split
    · rename_i h
      simp [h₁ h]
    split
    · rename_i h
      simp [h₂ h]
    · simp
  intro e
  obtain ⟨i,hi,ne,ha⟩ := (cover_sound _ _).2 (hw'.resolve_right ho) e
  have test := Bool.and_eq_true_iff.mp (List.mem_filter.mp hi).2
  have hI : i ∈ I := mem_range.mpr (of_decide_eq_true test.1)
  refine ⟨i,hI,ne,?_,(agrees_iff hI hw).mp ha⟩
  rw [side_bit hI hx, side_bit hI hy]
  exact bne_iff_ne.mp test.2

end JD03

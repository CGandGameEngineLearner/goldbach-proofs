import Conjectures.TriangleLogSaving.Of04.Sets

namespace OF04
open OF05

def risk (t s : Bool) (p : Pattern) (c : Edge) : Bool :=
  if s then flat p c else miss t p c && !special p c

def bits (f : Pattern → Bool) : List Pattern → ℕ
  | [] => 0
  | p :: ps => Nat.bit (f p) (bits f ps)

lemma bits_at (f : Pattern → Bool) (ps : List Pattern) (i : ℕ) :
    (bits f ps).testBit i = (ps[i]?.map f).getD false := by
  induction ps generalizing i with
  | nil => simp [bits]
  | cons a l ih =>
    cases i with
    | zero => simp [bits]
    | succ j => simp [bits, Nat.testBit_bit_succ, ih]

lemma no_common (f g : Pattern → Bool) :
    (bits f patterns &&& bits g patterns) = 0 ↔
      ∀ p ∈ patterns, f p = true → g p = true → False := by
  constructor
  · intro h p hp hf hg
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
    have ht := congrArg (fun n : ℕ => n.testBit i) h
    simp [Nat.testBit_and,bits_at,hi,hf,hg] at ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, bits_at, bits_at]
    cases he : patterns[i]? with
    | none => simp
    | some p =>
      have hh := h p (List.mem_of_getElem? he)
      cases hf : f p
      · simp [hf]
      · have hg : g p = false := Bool.eq_false_iff.mpr (hh hf)
        simp [hg]

def profile (t s : Bool) (c : Edge) : ℕ × ℕ :=
  (bits (fun p => risk t s p c) patterns, bits (fun p => miss t p c) patterns)

def compatible (a b : ℕ × ℕ) : Bool := (a.1 &&& b.2) == 0 && (b.1 &&& a.2) == 0

def test (t s : Bool) (c d : Edge) : Bool :=
  compatible (profile t s c) (profile t s d)

lemma test_iff {t s : Bool} {c d : Edge} :
    test t s c d = true ↔
      (∀ p ∈ patterns, risk t s p c = true → miss t p d = true → False) ∧
      (∀ p ∈ patterns, risk t s p d = true → miss t p c = true → False) := by
  simp only [test,compatible,profile,Bool.and_eq_true,beq_iff_eq,no_common]

lemma flat_miss {p : Pattern} {c : Edge} (t : Bool) (h : flat p c = true) :
    miss t p c = true := by simp [miss,h]

lemma flat_risk {p : Pattern} {c : Edge} (t s : Bool) (h : flat p c = true) :
    risk t s p c = true := by simp [risk,miss,special,h]

end OF04

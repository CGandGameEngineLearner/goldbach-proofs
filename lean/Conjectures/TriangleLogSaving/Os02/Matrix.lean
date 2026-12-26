import Conjectures.TriangleLogSaving.Os02.Plan
import Conjectures.TriangleLogSaving.Os02.Row

namespace OS02.Cert
open Finset

def code (i : ℕ) : ℕ :=
  if i < 175 then K.code false i else mark (cand (i-175))

theorem code_iff {t : ℕ} {i x : ℕ} (hi : i ∈ heavy t) (hx : x ∈ D) :
    (code i).testBit x = true ↔ x ∈ r' i := by
  by_cases h : i < 175
  · have hi' : i ∈ I \ L := by
      rcases mem_union.mp hi with old | added
      · exact old
      · obtain ⟨j,_,hj⟩ := mem_image.mp added
        change 175 + j = i at hj
        omega
    rw [code,r',ite_eq_left h,ite_eq_left h,row_eq hi',K.R,mem_filter,and_iff_right hx]
  · rw [code,r',ite_eq_right h,ite_eq_right h,mem_mark]

/- As in Nx08.Base, store the full separation relation in one bit matrix.
   Each block contains one row or its complement, indexed by the first point.
   The block calculation follows Oj04.Pairs. -/
private def block (n v : ℕ) := (v % 2^171) <<< (171*n)

private def stripes (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    stripes a n ||| block n (if a.testBit n then a ^^^ (2^171-1) else a)

def separating (i : ℕ) := stripes (code i) 171

private lemma block_iff {x y : ℕ} (hy : y < 171) (n v : ℕ) :
    (block n v).testBit (171*x+y) = true ↔ x = n ∧ v.testBit y = true := by
  rw [block, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨lo,hi,hv⟩
    have he : x = n := by omega
    subst n
    exact ⟨rfl,by simpa using hv⟩
  · rintro ⟨rfl,hv⟩
    exact ⟨by omega,by omega,by simpa using hv⟩

private lemma stripes_iff {x y : ℕ} (hy : y < 171) (a n : ℕ) :
    (stripes a n).testBit (171*x+y) = true ↔
      x < n ∧ (a.testBit x = true ↔ ¬ a.testBit y = true) := by
  induction n with
  | zero => simp [stripes]
  | succ n ih =>
    rw [stripes,Nat.testBit_or,Bool.or_eq_true,ih,block_iff hy]
    by_cases he : x = n
    · subst n
      have hbit := (Nat.testBit_two_pow_sub_one 171 y).trans (decide_eq_true hy)
      cases a.testBit x <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.testBit_xor,hbit] <;>
        cases a.testBit y <;> simp
    · have hlt : x < n+1 ↔ x < n := by omega
      simp only [he,false_and,or_false,hlt]

theorem sep_iff {t : ℕ} {i x y : ℕ} (hi : i ∈ heavy t) (hx : x ∈ D) (hy : y ∈ D) :
    (separating i).testBit (171*x+y) = true ↔ (x ∈ r' i ↔ y ∉ r' i) := by
  rw [separating,stripes_iff (mem_range.mp hy),and_iff_right (mem_range.mp hx),
    code_iff hi hx,code_iff hi hy]

end OS02.Cert

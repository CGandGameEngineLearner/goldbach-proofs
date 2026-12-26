import Conjectures.TriangleLogSaving.Ov03.Base

namespace OV03
open PairErasure Finset OV01

/- Adapt the parity certificate of Ov01.Overlap to two original rows
   and one additional cut. -/
def maskC (C : Finset ℕ) (b : Bool) : ℕ :=
  if b then OU02.mark C else (2^171-1) ^^^ OU02.mark C

def mix (i j : ℕ) (C : Finset ℕ) (a b c : Bool) : Bool :=
  ((mask i a &&& mask j b &&& maskC C c) != 0)

def balanced (C : Finset ℕ) (p : ℕ × ℕ) : Bool :=
  (mix p.1 p.2 C false false false && mix p.1 p.2 C false true true &&
    mix p.1 p.2 C true false true && mix p.1 p.2 C true true false) ||
  (mix p.1 p.2 C false false true && mix p.1 p.2 C false true false &&
    mix p.1 p.2 C true false false && mix p.1 p.2 C true true true)

private lemma high {i x : ℕ} (hx : ¬ x < 171) :
    (code i).testBit x = false := by
  by_cases hi : i ∈ I
  · exact Nat.testBit_eq_false_of_lt ((codes_ok.2 i hi).1.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hx)))
  · have hn : codes.length ≤ i := by
      rw [show codes.length = 181 by decide +kernel]
      exact le_of_not_gt fun h => hi (mem_range.mpr h)
    rw [PairErasure.code,List.getD_eq_default codes 0 hn]
    simp

private lemma test_mask (i x : ℕ) (a : Bool) :
    (mask i a).testBit x = true ↔ x ∈ D ∧ (x ∈ row i ↔ a = true) := by
  cases a
  · simp only [mask, Bool.false_eq_true, ite_false, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases h : x < 171
    · simp [mem_row,D,h]
    · simp [D,h,high (i := i) h]
  · by_cases h : x < 171
    · simp [mask,mem_row,D,h]
    · simp [mask,D,h,high (i := i) h]

private lemma test_maskC (C : Finset ℕ) {x : ℕ} (hx : x ∈ D) (b : Bool) :
    (maskC C b).testBit x = true ↔ (x ∈ C ↔ b = true) := by
  cases b
  · simp only [maskC, Bool.false_eq_true, ite_false, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, decide_eq_true (mem_range.mp hx)]
    simp [← OU02.mem_mark]
  · simp [maskC,OU02.mem_mark]

private lemma hit {n : ℕ} (hn : n ≠ 0) : ∃ x, n.testBit x = true := by
  by_contra! h
  apply hn
  apply Nat.eq_of_testBit_eq
  intro x
  simpa using h x

private lemma triple {i j : ℕ} {C : Finset ℕ} {a b c : Bool}
    (e : mix i j C a b c = true) :
    ∃ x ∈ D, (x ∈ row i ↔ a = true) ∧ (x ∈ row j ↔ b = true) ∧ (x ∈ C ↔ c = true) := by
  unfold mix at e
  obtain ⟨x,hx⟩ := hit (bne_iff_ne.mp e)
  simp only [Nat.testBit_and, Bool.and_eq_true, test_mask] at hx
  exact ⟨x,hx.1.1.1,hx.1.1.2,hx.1.2.2,(test_maskC C hx.1.1.1 c).mp hx.2⟩

lemma balanced_bits {C : Finset ℕ} {p : ℕ × ℕ} (h : balanced C p = true) :
    ∃ b : Bool, ∀ i j k : Bool, (i ^^ j ^^ k) = b →
      ∃ x ∈ D, (x ∈ row p.1 ↔ i = true) ∧ (x ∈ row p.2 ↔ j = true) ∧
        (x ∈ C ↔ k = true) := by
  simp only [balanced, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨a₁,a₂⟩,a₃⟩,a₄⟩ | ⟨⟨⟨a₁,a₂⟩,a₃⟩,a₄⟩
  · refine ⟨false, fun i j k e => triple ?_⟩
    cases i <;> cases j <;> cases k <;> first | contradiction | assumption
  · refine ⟨true, fun i j k e => triple ?_⟩
    cases i <;> cases j <;> cases k <;> first | contradiction | assumption

end OV03

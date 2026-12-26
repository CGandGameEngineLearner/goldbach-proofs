import Conjectures.TriangleLogSaving.Ow02.Base

namespace OW02
open PairErasure Finset OV01 OV03

/- Adapt the bit tests from Ov03.Balance and the concentrated
   mass corrections of Ov01.Centers to a four-row configuration. -/
def pattern (C E : Finset ℕ) (i j : ℕ) (a b c e : Bool) : Bool :=
  ((mask i a &&& mask j b &&& maskC C c &&& maskC E e) != 0)

def ready (C E : Finset ℕ) (i j : ℕ) : Bool :=
  pattern C E i j true false false false && pattern C E i j false true false false &&
  pattern C E i j false false true false && pattern C E i j false false false true &&
  pattern C E i j true true true true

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

private lemma someBit {n : ℕ} (hn : n ≠ 0) : ∃ x, n.testBit x = true := by
  by_contra! h
  apply hn
  apply Nat.eq_of_testBit_eq
  intro x
  simpa using h x

private lemma pattern_point {C E : Finset ℕ} {i j : ℕ} {a b c e : Bool}
    (h : pattern C E i j a b c e = true) :
    ∃ x ∈ D, (x ∈ row i ↔ a = true) ∧ (x ∈ row j ↔ b = true) ∧
      (x ∈ C ↔ c = true) ∧ (x ∈ E ↔ e = true) := by
  unfold pattern at h
  obtain ⟨x,hx⟩ := someBit (bne_iff_ne.mp h)
  simp only [Nat.testBit_and, Bool.and_eq_true, test_mask] at hx
  obtain ⟨⟨⟨⟨hd,ha⟩,_,hb⟩,hc⟩,he⟩ := hx
  exact ⟨x,hd,ha,hb,(test_maskC C hd c).mp hc,(test_maskC E hd e).mp he⟩

private noncomputable def bump (x : ℕ) (t : ℝ) (y : ℕ) := if y = x then t else 0

private lemma bump_nonneg (x y : ℕ) {t : ℝ} (h : 0 ≤ t) : 0 ≤ bump x t y := by
  unfold bump
  split
  · exact h
  · exact le_rfl

private lemma obs_bump (U : Finset ℕ) {x : ℕ} (hx : x ∈ D) (t : ℝ) :
    obs U (bump x t) = if x ∈ U then -t else t := by
  unfold obs
  rw [sum_eq_single_of_mem x hx]
  · simp [bump]
  · intro y _ ne
    simp [bump,ne]

/- The four singleton cells and one common cell give five adjustable
   weights. The parameter T keeps all five corrections nonnegative. -/
theorem ready_balanced {C E : Finset ℕ} {i j : ℕ} (h : ready C E i j = true) :
    Balanced C E i j := by
  simp only [ready,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  obtain ⟨x,hx,ax,bx,cx,ex⟩ := pattern_point h₁
  obtain ⟨y,hy,ay,by',cy,ey⟩ := pattern_point h₂
  obtain ⟨z,hz,az,bz,cz,ez⟩ := pattern_point h₃
  obtain ⟨w,hw,aw,bw,cw,ew⟩ := pattern_point h₄
  obtain ⟨q,hq,aq,bq,cq,eq⟩ := pattern_point h₅
  intro d
  let u (v : ℕ) := |d v| + 1
  let a := obs (row i) u
  let b := obs (row j) u
  let c := obs C u
  let e := obs E u
  let T := |a| + |b| + |c| + |e|
  let X := T + a/2
  let Y := T + b/2
  let Z := T + c/2
  let W := T + e/2
  let Q := X + Y + Z + W - 2*T
  refine ⟨fun r => u r + bump x X r + bump y Y r + bump z Z r + bump w W r +
    bump q Q r, ?_, ?_, ?_, ?_, ?_⟩
  · intro r _
    have hX : T/2 ≤ X := by
      unfold X T
      linarith only [neg_le_abs a,abs_nonneg b,abs_nonneg c,abs_nonneg e]
    have hY : T/2 ≤ Y := by
      unfold Y T
      linarith only [abs_nonneg a,neg_le_abs b,abs_nonneg c,abs_nonneg e]
    have hZ : T/2 ≤ Z := by
      unfold Z T
      linarith only [abs_nonneg a,abs_nonneg b,neg_le_abs c,abs_nonneg e]
    have hW : T/2 ≤ W := by
      unfold W T
      linarith only [abs_nonneg a,abs_nonneg b,abs_nonneg c,neg_le_abs e]
    have hQ : 0 ≤ Q := by unfold Q; linarith only [hX,hY,hZ,hW]
    have t : 0 ≤ T/2 := by unfold T; positivity
    unfold u
    linarith only [bump_nonneg x r (t.trans hX),bump_nonneg y r (t.trans hY),
      bump_nonneg z r (t.trans hZ),bump_nonneg w r (t.trans hW),bump_nonneg q r hQ]
  · simp only [obs_plus,obs_bump (row i) hx,obs_bump (row i) hy,obs_bump (row i) hz,
      obs_bump (row i) hw,obs_bump (row i) hq,ax,ay,az,aw,aq,Bool.false_eq_true,ite_false,ite_true]
    unfold Q X Y Z W a
    ring
  · simp only [obs_plus,obs_bump (row j) hx,obs_bump (row j) hy,obs_bump (row j) hz,
      obs_bump (row j) hw,obs_bump (row j) hq,bx,by',bz,bw,bq,Bool.false_eq_true,ite_false,ite_true]
    unfold Q X Y Z W b
    ring
  · simp only [obs_plus,obs_bump (C) hx,obs_bump (C) hy,obs_bump (C) hz,
      obs_bump (C) hw,obs_bump (C) hq,cx,cy,cz,cw,cq,Bool.false_eq_true,ite_false,ite_true]
    unfold Q X Y Z W c
    ring
  · simp only [obs_plus,obs_bump (E) hx,obs_bump (E) hy,obs_bump (E) hz,
      obs_bump (E) hw,obs_bump (E) hq,ex,ey,ez,ew,eq,Bool.false_eq_true,ite_false,ite_true]
    unfold Q X Y Z W e
    ring

end OW02

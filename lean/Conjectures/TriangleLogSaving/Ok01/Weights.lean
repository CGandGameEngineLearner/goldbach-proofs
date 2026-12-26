import Mathlib
import Conjectures.TriangleLogSaving.Ok01.Tables

namespace K
open Finset
open scoped Classical

def bmFlip (a : ℕ) (b : Bool) : ℕ :=
  if b then a ^^^ (2 ^ 171 - 1) else a

def bmCell (a b c d : ℕ) (s t u v : Bool) : Bool :=
  ((2 ^ 171 - 1) &&& bmFlip a (!s) &&& bmFlip b (!t) &&&
    bmFlip c (!u) &&& bmFlip d (!v)) != 0

def bmCheck (a b c d : ℕ) : Bool :=
  bmCell a b c d true false false false &&
  bmCell a b c d false true false false &&
  bmCell a b c d false false true false &&
  bmCell a b c d false false false true &&
  bmCell a b c d true true true true

def bal (v : Bool) (a b c d t : ℕ) : Bool :=
  bmCheck (bmFlip (code v a) (t.testBit 0)) (bmFlip (code v b) (t.testBit 1))
    (bmFlip (code v c) (t.testBit 2)) (bmFlip (code v d) (t.testBit 3))

noncomputable def bmSign (a i : ℕ) : ℝ := if a.testBit i then -1 else 1

theorem bmBit {i a : ℕ} (hi : i < 171) (s : Bool)
    (h : (bmFlip a (!s)).testBit i = true) :
    bmSign a i = if s then -1 else 1 := by
  cases s
  · change (a ^^^ (2 ^ 171 - 1)).testBit i = true at h
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.xor_true] at h
    simp at h
    simp [bmSign, h]
  · change a.testBit i = true at h
    simp [bmSign, h]

theorem bmWitness {a b c d : ℕ} {s t u v : Bool}
    (h : bmCell a b c d s t u v = true) :
    ∃ i ∈ D, bmSign a i = (if s then -1 else 1) ∧
      bmSign b i = (if t then -1 else 1) ∧ bmSign c i = (if u then -1 else 1) ∧
      bmSign d i = (if v then -1 else 1) := by
  unfold bmCell at h
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.mp h)
  simp only [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at hi
  obtain ⟨⟨⟨⟨hi, ha⟩, hb⟩, hc⟩, hd⟩ := hi
  exact ⟨i, mem_range.mpr hi, bmBit hi s ha, bmBit hi t hb, bmBit hi u hc, bmBit hi v hd⟩

theorem bmLin {v : Bool} {i : ℕ} {s : Bool} {m : ℕ → ℝ}
    (h : ∑ x ∈ D, bmSign (bmFlip (code v i) s) x * m x = 0) : lin (R v i) m = 0 := by
  cases s
  · unfold lin
    rw [← h]
    refine sum_congr rfl fun x hx => ?_
    simp [R, hx, bmSign, bmFlip, ite_mul]
  · have hh : lin (R v i) m = -(∑ x ∈ D, bmSign (bmFlip (code v i) true) x * m x) := by
      unfold lin
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x hx => ?_
      have hx' : x < 171 := mem_range.mp hx
      have ht : (bmFlip (code v i) true).testBit x = !((code v i).testBit x) := by
        change (code v i ^^^ (2 ^ 171 - 1)).testBit x = _
        rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hx', Bool.xor_true]
      cases hb : (code v i).testBit x <;> simp [R, hx, hb, bmSign, ht]
    rw [hh, h, neg_zero]

noncomputable def bmWeight (i j k l n : ℕ) (u a b c d : ℝ) (x : ℕ) : ℝ :=
  2 + (if x = i then u + a else 0) + (if x = j then u + b else 0) +
    (if x = k then u + c else 0) + (if x = l then u + d else 0) +
    (if x = n then 2*u + a + b + c + d else 0)

theorem bmSum {i j k l n : ℕ} (hi : i ∈ D) (hj : j ∈ D) (hk : k ∈ D)
    (hl : l ∈ D) (hn : n ∈ D) (u a b c d : ℝ) (f : ℕ → ℝ) :
    ∑ x ∈ D, f x * bmWeight i j k l n u a b c d x =
      (∑ x ∈ D, f x) * 2 + f i * (u + a) + f j * (u + b) + f k * (u + c) +
        f l * (u + d) + f n * (2*u + a + b + c + d) := by
  simp only [bmWeight, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
    ite_eq_left hi, ite_eq_left hj, ite_eq_left hk, ite_eq_left hl, ite_eq_left hn, sum_mul]

theorem bmPos (i j k l n : ℕ) (a b c d : ℝ) (x : ℕ) :
    0 < bmWeight i j k l n (1 + |a| + |b| + |c| + |d|) a b c d x := by
  let u := 1 + |a| + |b| + |c| + |d|
  have ha := neg_le_abs a
  have hb := neg_le_abs b
  have hc := neg_le_abs c
  have hd := neg_le_abs d
  have ha' := abs_nonneg a
  have hb' := abs_nonneg b
  have hc' := abs_nonneg c
  have hd' := abs_nonneg d
  have h₁ : 0 ≤ u + a := by dsimp [u]; linarith
  have h₂ : 0 ≤ u + b := by dsimp [u]; linarith
  have h₃ : 0 ≤ u + c := by dsimp [u]; linarith
  have h₄ : 0 ≤ u + d := by dsimp [u]; linarith
  have h₅ : 0 ≤ 2*u + a + b + c + d := by dsimp [u]; linarith
  have nn {p : Prop} [Decidable p] {t : ℝ} (h : 0 ≤ t) : 0 ≤ if p then t else 0 := by
    split
    · exact h
    · exact le_rfl
  unfold bmWeight
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (by norm_num) (nn h₁))
      (nn h₂)) (nn h₃))
    (nn h₄)) (nn h₅)

set_option maxHeartbeats 1600000 in
theorem bmBalanced {a b c d : ℕ} (h : bmCheck a b c d = true) :
    ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
      (∑ x ∈ D, bmSign a x * m x) = 0 ∧ (∑ x ∈ D, bmSign b x * m x) = 0 ∧
      (∑ x ∈ D, bmSign c x * m x) = 0 ∧ (∑ x ∈ D, bmSign d x * m x) = 0 := by
  simp only [bmCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  obtain ⟨i, hi, ai, bi, ci, di⟩ := bmWitness h₁
  obtain ⟨j, hj, aj, bj, cj, dj⟩ := bmWitness h₂
  obtain ⟨k, hk, ak, bk, ck, dk⟩ := bmWitness h₃
  obtain ⟨l, hl, al, bl, cl, dl⟩ := bmWitness h₄
  obtain ⟨n, hn, an, bn, cn, dn⟩ := bmWitness h₅
  let A := ∑ x ∈ D, bmSign a x
  let B := ∑ x ∈ D, bmSign b x
  let C := ∑ x ∈ D, bmSign c x
  let F := ∑ x ∈ D, bmSign d x
  let u := 1 + |A| + |B| + |C| + |F|
  refine ⟨bmWeight i j k l n u A B C F, fun x _ => bmPos i j k l n A B C F x,
    ?_, ?_, ?_, ?_⟩
  · rw [bmSum hi hj hk hl hn, ai, aj, ak, al, an]
    simp only [ite_true, ite_false, Bool.false_eq_true, A]
    ring
  · rw [bmSum hi hj hk hl hn, bi, bj, bk, bl, bn]
    simp only [ite_true, ite_false, Bool.false_eq_true, B]
    ring
  · rw [bmSum hi hj hk hl hn, ci, cj, ck, cl, cn]
    simp only [ite_true, ite_false, Bool.false_eq_true, C]
    ring
  · rw [bmSum hi hj hk hl hn, di, dj, dk, dl, dn]
    simp only [ite_true, ite_false, Bool.false_eq_true, F]
    ring

theorem bal_good {v : Bool} {a b c d t : ℕ} (h : bal v a b c d t = true) :
    good v [a,b,c,d].toFinset := by
  unfold bal at h
  obtain ⟨m, hm, ha, hb, hc, hd⟩ := bmBalanced h
  refine ⟨m, hm, fun i hi => ?_⟩
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact bmLin ha
  · exact bmLin hb
  · exact bmLin hc
  · exact bmLin hd

def valid (v : Bool) : List ℕ → Bool
  | [a,b,c,d] => (decide (a < b ∧ b < c ∧ c < d ∧ d < 176)) &&
      ((List.range 16).any fun t => bal v a b c d t)
  | _ => false

theorem valid_quad {v : Bool} {q : List ℕ} (h : valid v q = true) : q.toFinset ∈ Q v := by
  match q with
  | [a,b,c,d] =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hab,hbc,hcd,hd⟩,t,_,ht⟩ := h
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, bal_good ht⟩
    · intro i hi
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hi
      change i ∈ range 176
      rw [mem_range]
      omega
    · have hac := lt_trans hab hbc
      have had := lt_trans hac hcd
      have hbd := lt_trans hbc hcd
      simp [hab.ne,hac.ne,had.ne,hbc.ne,hbd.ne,hcd.ne]
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp [valid] at h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem valid_data (t : Bool) : (pack t).all (valid t) = true := by
  cases t <;> decide +kernel

theorem usable (t : Bool) : deck t ⊆ Q t := by
  intro q hq
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact valid_quad (List.all_eq_true.mp (valid_data t) l hl)

end K

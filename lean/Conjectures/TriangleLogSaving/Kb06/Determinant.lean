import Conjectures.TriangleLogSaving.Kb06.Inverse

/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's JR06 (goldbach-proofs, 8be4850a7), in turn
based on JE02 and carl-joseph-lee's JE01. The supplementary row
is omitted before testing the three retained groups and any erasure. -/

namespace KB06
open Finset
open Puncture (V pos width high high_eq upper_bit bil small normal vol)
open C28 (bundle token choices later)

-- Allocate a separate base-2^128 digit to every possible erasure.
def steps : ℕ := (2^(128*176)-1)/(2^128-1)
def heads : ℕ := steps * 2^127
def bias : ℤ := ↑(heads + steps)

def lanes (t : Fin 11) (l : Fin 4) : ℤ :=
  (List.range 176).foldr (fun r acc => vec t r l + 2^128*acc) 0

def upper (t : Fin 11) (r : ℕ) (l : Fin 4) : ℤ := (lanes t l + high r)/(2*high r)
def tailD (t : Fin 11) (r : ℕ) (l : Fin 4) : ℤ :=
  lanes t l - 2*high r * upper t r l - width r * vec t r l

def digitOK (t : Fin 11) (r : ℕ) : Prop :=
  heads.testBit (pos r) = true ∧
  high r + width r ≤ bias % (2*high r) ∧
  bias % (2*high r) ≤ high r + 2*width r ∧
  ∀ l : Fin 4, |tailD t r l| * 2^90 ≤ width r
instance (t : Fin 11) (r : ℕ) : Decidable (digitOK t r) := by unfold digitOK;infer_instance

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 8192 in
lemma digit_valid : ∀ t : Fin 11, ∀ r : Fin 176, digitOK t r := by decide +kernel

def both (t : Fin 11) (a : V) : ℕ :=
  (bias + 2*bil a (lanes t)).toNat &&& (bias - 2*bil a (lanes t)).toNat &&& heads
def signedOK (t : Fin 11) (a : V) : Prop :=
  small a ∧ 0 ≤ bias + 2*bil a (lanes t) ∧ 0 ≤ bias - 2*bil a (lanes t)
instance (t : Fin 11) (a : V) : Decidable (signedOK t a) := by unfold signedOK;infer_instance

lemma no_carry (t : Fin 11) {r : ℕ} (h : digitOK t r) {a : V} (ha : small a) :
    |2*bil a (tailD t r)| ≤ width r := by
  have he (i) : |a i * tailD t r i| * 8 ≤ width r := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_right (ha i) (abs_nonneg (tailD t r i))
    linarith [h.2.2.2 i,abs_nonneg (tailD t r i)]
  have hb (i) := abs_le.mp (show |a i*tailD t r i| ≤ width r / 8 from
    (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<8)).mpr (he i))
  unfold bil
  rw [abs_le]
  constructor <;> linarith [hb 0,hb 1,hb 2,hb 3,Int.emod_nonneg (width r) (by decide : (8:ℤ) ≠ 0),
    Int.emod_add_mul_ediv (width r) 8]

-- The two packed integers use the same positive bias. If the dot
-- product in lane r vanishes, the signed lower digits can move the
-- residue by at most one unit of that lane, so both high bits are set.
-- Only this implication is required for a certificate of independence.
lemma zero_bit (t : Fin 11) {r : ℕ} (hr : r ∈ I) {a : V} (ha : signedOK t a)
    (hz : bil a (vec t r) = 0) : (both t a).testBit (pos r) = true := by
  have h : digitOK t r := digit_valid t ⟨_,mem_range.mp hr⟩
  have eq : bil a (lanes t) = bil a (tailD t r) + 2*high r*bil a (upper t r) := by
    calc
      _ = bil a (tailD t r) + 2*high r*bil a (upper t r) + width r*bil a (vec t r) := by
        unfold bil tailD; ring
      _ = _ := by rw [hz,mul_zero,add_zero]
  have hq := Int.emod_add_mul_ediv bias (2*high r)
  have hd := abs_le.mp (no_carry t h ha.1)
  have hh : 3*width r < high r := by
    rw [high_eq]
    exact mul_lt_mul_of_pos_right (by decide) (by unfold width; positivity)
  have hp : high r = 2^(pos r) := rfl
  have L : (bias + 2*bil a (lanes t)).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) + 2*bil a (tailD t r))
      (h:=bias/(2*high r)+2*bil a (upper t r)) ha.2.1
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  have M : (bias - 2*bil a (lanes t)).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) - 2*bil a (tailD t r))
      (h:=bias/(2*high r)-2*bil a (upper t r)) ha.2.2
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  rw [both,Nat.testBit_and,Nat.testBit_and,L,M,h.1]
  rfl


def bv (t : Fin 11) (i : ℕ) (u : Bool) : V := if u then vec t i + vec t (i % 28) else vec t i
def lineOK (t : Fin 11) (a : V) (z : ℕ) := decide (signedOK t a) && ((both t a ||| z) == z)
def tcheck (t : Fin 11) (i j k : ℕ) :=
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    lineOK t (normal (bv t i u) (bv t j v) (bv t k w))
      (token i u ||| token j v ||| token k w ||| 2^pos (skip t))

-- If no supplementary row is active, use t = 0 without restrictions.
-- Otherwise active children must meet the designated supplementary
-- row. All parents stay available to extend smaller families.
def Eligible (t : Fin 11) (i : ℕ) := i ∈ K ∧ (t = 0 ∨ i < 28 ∨ touch i (skip t))

def test (t : Fin 11) (i : ℕ) :=
  !special.contains i && (t == 0 || decide (i < 28) || (rb i &&& rb (skip t)) != 0)

def candidates (t : Fin 11) := (List.range 175).filter (test t)

lemma listed {t : Fin 11} {i : ℕ} (hi : Eligible t i) : i ∈ candidates t := by
  obtain ⟨hi,h⟩ := hi
  obtain ⟨hI,hn⟩ := mem_sdiff.mp hi
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hI),?_⟩
  unfold test
  refine Bool.and_eq_true_iff.mpr ⟨by simpa using hn,?_⟩
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne]
  rcases h with h|h|h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  right
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  have b : (rb i &&& rb (skip t)).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit (in_I hi),bit (skipped t).1]
    exact ⟨hx,hy⟩
  intro e
  simp [e] at b

def rootTest (t : Fin 11) (i : ℕ) : Bool :=
  let a := (candidates t).filter (later i)
  a.all fun j => a.all fun k => !(later j k) || tcheck t i j k

def passes (t : Fin 11) := (candidates t).all (rootTest t) = true
instance (t : Fin 11) : Decidable (passes t) := by unfold passes; infer_instance

-- Even if the erased row is in one of the three groups, one can
-- instead use any unused, non-omitted column as the fourth pivot.
lemma nonsing (t : Fin 11) (ok : passes t) {i j k r : ℕ} {u v w : Bool}
    (hi : Eligible t i) (hj : Eligible t j) (hk : Eligible t k)
    (ij : i % 28 < j % 28) (jk : j % 28 < k % 28)
    (p : C28.touch i j) (q : C28.touch i k) (s : C28.touch j k)
    (hu : u = true → 28 ≤ i) (hv : v = true → 28 ≤ j) (hw : w = true → 28 ≤ k)
    (hr : r ∈ I) (hne : r ≠ skip t) (ho : r ∉ bundle i u ∪ bundle j v ∪ bundle k w) :
    vol (bv t i u) (bv t j v) (bv t k w) (vec t r) ≠ 0 := by
  have hi' := (mem_sdiff.mp hi.1).1
  have hj' := (mem_sdiff.mp hj.1).1
  have hk' := (mem_sdiff.mp hk.1).1
  have p1 := C28.later_ok hi' hj' ij p
  have p2 := C28.later_ok hi' hk' (ij.trans jk) q
  have p3 := C28.later_ok hj' hk' jk s
  have h : tcheck t i j k = true := by
    have ha : rootTest t i = true := List.all_eq_true.mp ok i (listed hi)
    unfold rootTest at ha
    have e := List.all_eq_true.mp (List.all_eq_true.mp ha j
      (List.mem_filter.mpr ⟨listed hj,p1⟩)) k
      (List.mem_filter.mpr ⟨listed hk,p2⟩)
    simpa [p3] using e
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u
    (C28.choice hu)) v (C28.choice hv)) w (C28.choice hw)
  simp only [lineOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  intro he
  have h0 := zero_bit t hr e.1 he
  have bit := congrArg (fun z : ℕ => z.testBit (pos r) = true) e.2
  have ne : pos r ≠ pos (skip t) := by unfold pos;omega
  simp only [Nat.testBit_or,Bool.or_eq_true,h0,C28.token_ok,true_or,
    Nat.testBit_two_pow_of_ne (Ne.symm ne), Bool.false_eq_true, or_false] at bit
  exact ho (by simpa only [mem_union] using (Iff.of_eq bit).mp trivial)

end KB06

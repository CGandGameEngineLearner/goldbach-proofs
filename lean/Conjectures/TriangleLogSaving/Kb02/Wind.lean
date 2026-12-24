import Conjectures.TriangleLogSaving.Kb02.Pad
import Conjectures.TriangleLogSaving.Kb02.Lanes
/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's Jr06 in goldbach-proofs. The design, supports
and group labelling here pertain to the modified supports of Kb02. -/
namespace Extra
open Finset
open JRSeven (D)

def fourth (t : ℕ) : GVec := if t = 176 then ![1,11,121,1331,14641] else vec t
def tagBits (t : ℕ) : ℕ := if t = 176 then 0 else 2^pos t
def bv (i : ℕ) (u : Bool) : GVec := if u then vec i + vec (label i) else vec i
def token (i : ℕ) (u : Bool) : ℕ := if u then 2^pos i ||| 2^pos (label i) else 2^pos i
def lineOK (a : GVec) (z : ℕ) := decide (signedOK a) && ((both a ||| z) == z)

def choices (i : ℕ) := if 28 ≤ i ∧ label i < 28 then [false,true] else [false]
def later (i j : ℕ) : Bool := decide (label i < label j) && ((rb i &&& rb j) != 0)
def fourths (i j k : ℕ) := 176 :: fresh.filter (fun t => later i t && later j t && later k t)
def tcheck (i j k : ℕ) :=
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    (fourths i j k).all fun t =>
      lineOK (normal (bv i u) (bv j v) (bv k w) (fourth t))
        (token i u ||| token j v ||| token k w ||| tagBits t)
def rootTest (i : ℕ) : Bool :=
  let a := (List.range 176).filter (later i)
  a.all fun j => a.all fun k => !(later j k) || tcheck i j k

lemma token_ok {i r : ℕ} {u : Bool} :
    (token i u).testBit (pos r) = true ↔ r ∈ bundle i u := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h;omega
  cases u <;> simp only [token,bundle,Nat.testBit_two_pow,Nat.testBit_or,inj.eq_iff,
    Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,Bool.or_eq_true,mem_insert,mem_singleton] <;> omega

lemma later_ok {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (hs : label i < label j) (hm : ¬ Disjoint (R i) (R j)) : later i j = true := by
  obtain ⟨x,hi',hj'⟩ := not_disjoint_iff.mp hm
  have he : (rb i &&& rb j).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj]
    exact ⟨hi',hj'⟩
  have hn : rb i &&& rb j ≠ 0 := by intro h; simp [h] at he
  simp [later,hs,hn]


lemma seal_ok {r t : ℕ} : (tagBits t).testBit (pos r) = true ↔ r ∈ stub t := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h;omega
  by_cases e : t = 176
  · simp [tagBits,stub,e]
  · simp only [tagBits,stub,ite_eq_right e,Nat.testBit_two_pow,inj.eq_iff,decide_eq_true_eq,mem_singleton]
    omega

lemma choice {i : ℕ} {u : Bool} (hu : u = true → 28 ≤ i ∧ label i < 28) :
    u ∈ choices i := by
  cases u
  · unfold choices;split <;> simp
  · simp [choices,hu rfl]

lemma in_fourths {i j k t : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : label i < label j) (jk : label j < label k)
    (ht : fitsTail i j k t) : t ∈ fourths i j k := by
  rcases ht with rfl | ⟨ft,lt,h1,h2,h3⟩
  · exact List.mem_cons_self
  have th : t ∈ I := mem_range.mpr (fresh_range _ ft).2
  exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ft,by
    rw [later_ok hi th (ij.trans (jk.trans lt)) h1,later_ok hj th (jk.trans lt) h2,
      later_ok hk th lt h3];rfl⟩)
end Extra

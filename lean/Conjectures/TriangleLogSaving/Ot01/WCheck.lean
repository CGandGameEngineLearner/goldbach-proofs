import Conjectures.TriangleLogSaving.Ot01.Pairs
import Conjectures.TriangleLogSaving.Ot01.WDefs

namespace OT01
open Finset

namespace Catalog

def two (a b l r : ℕ) : Bool :=
  (List.range (r-l)).all fun i => flag a (l+i) || flag b (l+i)

def three (a b c l r : ℕ) : Bool :=
  (List.range (r-l)).all fun i => flag a (l+i) || flag b (l+i) || flag c (l+i)

theorem test_two {a b l r : ℕ} (h : coversTwo a b l r) : two a b l r = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have := List.mem_range.mp hi
  rw [Bool.or_eq_true]
  exact h (l+i) (by omega) (by omega)

theorem test_three {a b c l r : ℕ} (h : coversThree a b c l r) : three a b c l r = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have := List.mem_range.mp hi
  rw [Bool.or_eq_true,Bool.or_eq_true,or_assoc]
  exact h (l+i) (by omega) (by omega)

/- First restrict to compatible neighbours. Only neighbours of distinct
   colors enter the final search for triples. -/
def neighbors (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  special.filter fun q => compatible p.1 q.1

def others (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  (neighbors p).filter fun q => p.2 != q.2

def pairCheck (p q : ℕ × ℕ) : Bool :=
  !two p.1 q.1 10 14 ||
    (p.2 == q.2 && (!two p.1 q.1 25 35 || decide (({p.1,q.1} : Finset ℕ) ∈ wPairs)))

def triCheck (p q s : ℕ × ℕ) : Bool :=
  q.2 == s.2 || !three p.1 q.1 s.1 10 14 || !three p.1 q.1 s.1 25 35 ||
    !compatible q.1 s.1 || decide (({p.1,q.1,s.1} : Finset ℕ) = wTriple)

def check (p : ℕ × ℕ) : Bool :=
  (neighbors p).all (pairCheck p) &&
    (others p).all fun q => (others p).all (triCheck p q)

set_option maxHeartbeats 210000000 in
set_option maxRecDepth 16384 in
theorem checked : special.all check = true := by decide +kernel

theorem pair {p q : ℕ × ℕ} (hp : p ∈ special) (hq : q ∈ special)
    (ok : compatible p.1 q.1 = true) (cv : coversTwo p.1 q.1 10 14) :
    p.2 = q.2 ∧ (!two p.1 q.1 25 35 || decide (({p.1,q.1} : Finset ℕ) ∈ wPairs)) = true := by
  have h := List.all_eq_true.mp checked _ hp
  unfold check at h
  have u : q ∈ neighbors p := List.mem_filter.mpr ⟨hq,ok⟩
  have h' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 q u
  simpa only [pairCheck,test_two cv,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] using h'

end Catalog

open Catalog

lemma w_color {p q : ℕ × ℕ} (hp : p ∈ special) (hq : q ∈ special)
    (ok : compatible p.1 q.1 = true) (cv : coversTwo p.1 q.1 10 14) :
    p.2 = q.2 := (pair hp hq ok cv).1

lemma w_pair {p q : ℕ × ℕ} (hp : p ∈ special) (hq : q ∈ special)
    (ok : compatible p.1 q.1 = true) (cv : coversTwo p.1 q.1 10 14)
    (ex : coversTwo p.1 q.1 25 35) :
    ({p.1,q.1} : Finset ℕ) ∈ wPairs := by
  simpa only [test_two ex,Bool.not_true,Bool.false_or,decide_eq_true_eq] using
    (pair hp hq ok cv).2

lemma w_three {p q s : ℕ × ℕ} (hp : p ∈ special) (hq : q ∈ special) (hs : s ∈ special)
    (pq : compatible p.1 q.1 = true) (ps : compatible p.1 s.1 = true)
    (qs : compatible q.1 s.1 = true) (d : p.2 ≠ q.2) (e : p.2 ≠ s.2) (f : q.2 ≠ s.2)
    (cv : coversThree p.1 q.1 s.1 10 14) (ex : coversThree p.1 q.1 s.1 25 35) :
    ({p.1,q.1,s.1} : Finset ℕ) = wTriple := by
  have h := List.all_eq_true.mp checked _ hp
  unfold check at h
  have x : q ∈ others p := List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨hq,pq⟩,bne_iff_ne.mpr d⟩
  have y : s ∈ others p := List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨hs,ps⟩,bne_iff_ne.mpr e⟩
  have t := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 q x) s y
  simpa only [triCheck,beq_eq_false_iff_ne.mpr f,test_three cv,test_three ex,qs,
    Bool.not_true,Bool.false_or,decide_eq_true_eq] using t

end OT01

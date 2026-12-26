import Conjectures.TriangleLogSaving.Oz05.OGLift
import Conjectures.TriangleLogSaving.Oz04.Zp1Gale
import Conjectures.TriangleLogSaving.Oz04.Zp2Gale

namespace OZG
open Finset

/- The first 183 columns are precisely the verified Oz04 projections.
   At 183 we put a nonzero column with a necessarily zero reading. -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem comp0 : ∀ i ∈ range 183, onRow 0 i = RowZ0.code i ∧
    ∀ k : Fin 5, (base 0 i).get k = (RowZ0.Gale.g i).get k := by decide +kernel

private theorem sums0 (d : ℕ → ℝ) : faithful (base 0) (sig 0 d) := by
  intro k
  rw [sum_range_succ]
  have h : term (sig 0 d) (base 0) k 183 = 0 := by simp [term,sig]
  rw [h,add_zero]
  refine Eq.trans ?_ (RowZ0.Gale.balance d k)
  apply sum_congr rfl
  intro i hi
  have e : row (label 0 i) = RowZ0.row i := by
    unfold row
    rw [show code (label 0 i) = RowZ0.code i from (comp0 _ hi).1]
    rfl
  rw [term,sig,ite_eq_left (mem_range.mp hi),lin,e,(comp0 _ hi).2 k]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem comp1 : ∀ i ∈ range 183, onRow 1 i = RowZ1.code i ∧
    ∀ k : Fin 5, (base 1 i).get k = (RowZ1.Gale.g i).get k := by decide +kernel

private theorem sums1 (d : ℕ → ℝ) : faithful (base 1) (sig 1 d) := by
  intro k
  rw [sum_range_succ]
  have h : term (sig 1 d) (base 1) k 183 = 0 := by simp [term,sig]
  rw [h,add_zero]
  refine Eq.trans ?_ (RowZ1.Gale.balance d k)
  apply sum_congr rfl
  intro i hi
  have e : row (label 1 i) = RowZ1.row i := by
    unfold row
    rw [show code (label 1 i) = RowZ1.code i from (comp1 _ hi).1]
    rfl
  rw [term,sig,ite_eq_left (mem_range.mp hi),lin,e,(comp1 _ hi).2 k]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem comp2 : ∀ i ∈ range 183, onRow 2 i = RowZ2.code i ∧
    ∀ k : Fin 5, (base 2 i).get k = (RowZ2.Gale.g i).get k := by decide +kernel

private theorem sums2 (d : ℕ → ℝ) : faithful (base 2) (sig 2 d) := by
  intro k
  rw [sum_range_succ]
  have h : term (sig 2 d) (base 2) k 183 = 0 := by simp [term,sig]
  rw [h,add_zero]
  refine Eq.trans ?_ (RowZ2.Gale.balance d k)
  apply sum_congr rfl
  intro i hi
  have e : row (label 2 i) = RowZ2.row i := by
    unfold row
    rw [show code (label 2 i) = RowZ2.code i from (comp2 _ hi).1]
    rfl
  rw [term,sig,ite_eq_left (mem_range.mp hi),lin,e,(comp2 _ hi).2 k]
  rfl

theorem faithful_base {b : ℕ} (hb : b ∈ range 3) (d : ℕ → ℝ) :
    faithful (base b) (sig b d) := by
  rw [mem_range] at hb
  interval_cases b
  · exact sums0 d
  · exact sums1 d
  · exact sums2 d

end OZG

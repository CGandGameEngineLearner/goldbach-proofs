import Conjectures.TriangleLogSaving.On05.Scan
import Conjectures.TriangleLogSaving.On05.Bound

namespace ON05
open Finset OA07Frame OF04 OF05 OF03

private theorem sample (t : Bool) (h : extraTest t = true)
    (x : Edge) (hx : x ∈ extra t) :
    x ∈ pool t ∧ clearEdge t x = false ∧
      ∀ y ∈ extra t, x ≠ y → agrees t x y = true := by
  unfold extraTest at h
  have e := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at e
  obtain ⟨⟨⟨⟨xl,xr⟩,xa⟩,xc⟩,xy⟩ := e
  refine ⟨List.mem_toFinset.mpr (in_list.mpr
    ⟨mem_range.mpr xl,mem_range.mpr xr,xa⟩),xc,?_⟩
  intro y hy hn
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp xy y hy)).resolve_left
    (mt eq_of_beq hn)

theorem lower (t : Bool) (count : (core t).card = freeCount t) (checked : extraTest t = true) :
    ∃ V : Finset Edge, V ⊆ pool t ∧ V.card = freeCount t + 19 ∧
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y → agrees t x y = true := by
  let E := (extra t).toFinset
  have spec (x : Edge) (hx : x ∈ E) := sample t checked x (List.mem_toFinset.mp hx)
  have dis : Disjoint (core t) E := by
    refine disjoint_left.mpr fun x hx he => ?_
    exact Bool.eq_false_iff.mp (spec x he).2.1 (mem_filter.mp hx).2
  refine ⟨core t ∪ E,union_subset (filter_subset _ _) (fun {x} hx => (spec x hx).1),?_,?_⟩
  · have n : E.card = 19 := by unfold E; cases t <;> decide +kernel
    rw [card_union_of_disjoint dis,count,n]
  · intro x hx y hy ne
    rcases mem_union.mp hx with x0 | xe
    · exact (universal x0 y).1
    rcases mem_union.mp hy with y0 | ye
    · exact (universal y0 x).2
    exact (spec x xe).2.2 y (List.mem_toFinset.mp ye) ne

theorem upper (t : Bool) (checked : scan t = (freeCount t,true))
    (V : Finset Edge) (h : V ⊆ pool t)
    (ok : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → agrees t x y = true) :
    V.card ≤ freeCount t + 19 := by
  obtain ⟨size,inc⟩ := interpret t checked
  rw [← size]
  refine capacity V (pool t) slots (clearEdge t) (takes t) h (by decide +kernel) inc ?_
  intro q x hx y hy ne xq yq
  exact Bool.eq_false_iff.mp (conflict t q ne xq yq) (ok x hx y hy ne)

end ON05

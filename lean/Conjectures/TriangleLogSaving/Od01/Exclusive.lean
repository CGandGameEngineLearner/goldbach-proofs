import Mathlib
import Conjectures.TriangleLogSaving.Od01.Check
import Conjectures.TriangleLogSaving.Od01.Design
import Conjectures.TriangleLogSaving.Od01.Fault

namespace Reed.Fence
open Finset

theorem findPlan {i j : ℕ} (hi : i ∈ K) (hj : j ∈ K) (lt : i < j)
    (eq : own i = own j) : ∃ p ∈ plans, p.i = i ∧ p.j = j := by
  have h : (i,j) ∈ indexPairs := by
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr (mem_Ico.mp hi).2, ?_⟩
    refine List.mem_filterMap.mpr ⟨j,List.mem_range.mpr (mem_Ico.mp hj).2, ?_⟩
    simp [(mem_Ico.mp hi).1,lt,eq]
  rw [← lookupM] at h
  obtain ⟨p,v,e⟩ := List.mem_map.mp h
  exact ⟨p,v,(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩

theorem filterStep {p : Plan} (hp : p ∈ plans) {C : Finset ℕ} (hf : fits p.i p.j C) :
    p.i = 110 ∧ p.j = 112 ∧ C = {69,73,120,130} := by
  have law := List.all_eq_true.mp passedM p hp
  rw [Plan.review,Bool.and_eq_true] at law
  obtain ⟨u,hu,rfl,first⟩ := representM p law.1 hf
  have guards := law.1
  simp only [Plan.valid, Bool.and_eq_true] at guards
  have present : (p.gates.all fun g =>
      g.hold u (dropBits (together p.i p.j) u)) = true := by
    apply List.all_eq_true.mpr
    intro g h
    exact force hf (List.all_eq_true.mp guards.2 g h)
  have good := List.all_eq_true.mp law.2 u hu
  have left : u ≠ code 0 p.i := by
    intro e
    exact hf.2.2.2.2.2.1 (by rw [old_cell p.i hf.1,e])
  have right : u ≠ code 0 p.j := by
    intro e
    exact hf.2.2.2.2.2.2.1 (by rw [old_cell p.j hf.2.1,e])
  simp only [Plan.screenM, first, present, Bool.not_true, Bool.or_eq_true, beq_iff_eq,
    left, right, Bool.false_eq_true, false_or, List.contains_iff_mem] at good
  exact bad_rank hf (trimM hf good)

theorem exclusive {i j : ℕ} {C : Finset ℕ} (hf : fits i j C) :
    i = 110 ∧ j = 112 ∧ C = {69,73,120,130} := by
  obtain ⟨p,hp,rfl,rfl⟩ := findPlan hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1
  exact filterStep hp hf
end Reed.Fence

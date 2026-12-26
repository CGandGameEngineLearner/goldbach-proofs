import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Core

namespace F
open Finset
open scoped Classical
namespace WQ

def rows : List ℕ :=
  ((List.range 175).filter fun i => decide (i ∉ L)).map code ++
    (List.range 12).map addMask

theorem rep : ∀ C ∈ M0, ∃ x ∈ rows, paint x = C := by
  intro C hC
  rcases mem_union.mp hC with hb | hi
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    obtain ⟨hd,hl⟩ := mem_sdiff.mp hi
    exact ⟨code i,List.mem_append.mpr (Or.inl (List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hd),decide_eq_true hl⟩,rfl⟩)),rfl⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨addMask j,List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨j,List.mem_range.mpr (mem_range.mp hj),rfl⟩)),rfl⟩

def extRows : List ℕ := [2685403136,1125900443713536,9007336693694464] ++ rows

set_option maxHeartbeats 1000000 in
theorem ext_rep : ∀ C ∈ M0 ∪ fixedThree, ∃ x ∈ extRows, paint x = C := by
  intro C h
  rcases mem_union.mp h with old | new
  · obtain ⟨x,hx,hC⟩ := rep C old
    exact ⟨x,List.mem_append.mpr (Or.inr hx),hC⟩
  · simp only [fixedThree,mem_insert,mem_singleton] at new
    rcases new with rfl | rfl | rfl
    · exact ⟨2685403136,by simp [extRows],by decide +kernel⟩
    · exact ⟨1125900443713536,by simp [extRows],by decide +kernel⟩
    · exact ⟨9007336693694464,by simp [extRows],by decide +kernel⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem no_clique : TQuad.four extRows = false := by decide +kernel

end WQ

theorem newfree : free (M0 ∪ fixedThree) := TQuad.safe WQ.ext_rep WQ.no_clique

theorem onefree (C : Finset ℕ) (h : C ∈ fixedThree) : free (insert C M0) := by
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  obtain ⟨hS,hm⟩ := mem_filter.mp hs
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
  apply (eq_empty_iff_forall_notMem.mp newfree) S
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hcard⟩,hm⟩
  intro T hT
  rcases mem_insert.mp (hsub hT) with rfl | old
  · exact mem_union.mpr (Or.inr h)
  · exact mem_union.mpr (Or.inl old)

end F

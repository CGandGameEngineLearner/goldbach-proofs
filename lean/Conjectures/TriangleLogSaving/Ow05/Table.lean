import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Core
import Conjectures.TriangleLogSaving.Ow05.Rank
import Conjectures.TriangleLogSaving.Ow05.Weights

namespace F.Twin
open Finset
open scoped Classical

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem deck : (range 169).image idx = I \ L := by decide +kernel

theorem assemble :
    board.image (row main) = M0 := by
  unfold M0 inserted
  rw [B,← deck,image_image]
  ext C
  simp only [mem_union,mem_image,board,mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases h : i < 169
    · left
      exact ⟨i,h,by rw [row,main,ite_eq_left h] <;> rfl⟩
    right
    exact ⟨i-169,by omega,by rw [row,main,ite_eq_right h]⟩
  · rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨i,by omega,by rw [row,main,ite_eq_left hi] <;> rfl⟩
    exact ⟨j+169,by omega,by rw [row,main,ite_eq_right (by omega),Nat.add_sub_cancel]⟩

end F.Twin

namespace F
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem fixed_index : fixedThree = {fixRow 0,fixRow 1,fixRow 2} := by
  decide +kernel

end F
namespace F.Run
open Finset
theorem table : (range 184).image row = M0 ∪ fixedThree := by
  rw [← Twin.assemble,fixed_index]
  ext X
  simp only [mem_image,mem_union,mem_insert,mem_singleton]
  have top (i : ℕ) (hi : i < 181) : row i = Twin.row main i := by
    rw [row,sig,ite_eq_left hi]; rfl
  have bot (i : ℕ) (hi : 181 ≤ i) : row i = fixRow (i-181) := by
    rw [row,sig,ite_eq_right (not_lt.mpr hi)]; rfl
  constructor
  · rintro ⟨i,hi,rfl⟩
    have him := mem_range.mp hi
    by_cases hc : i < 181
    · exact Or.inl ⟨i,mem_range.mpr hc,(top i hc).symm⟩
    right
    rw [bot i (by omega)]
    rcases (show i-181 = 0 ∨ i-181 = 1 ∨ i-181 = 2 by omega) with h|h|h
    · exact Or.inl (congrArg fixRow h)
    · exact Or.inr (Or.inl (congrArg fixRow h))
    exact Or.inr (Or.inr (congrArg fixRow h))
  rintro (⟨i,hi,rfl⟩|rfl|rfl|rfl)
  · have hi' := mem_range.mp hi
    exact ⟨i,mem_range.mpr (by omega),top i hi'⟩
  · exact ⟨181,mem_range.mpr (by decide),bot 181 le_rfl⟩
  · exact ⟨182,mem_range.mpr (by decide),bot 182 (by decide)⟩
  exact ⟨183,mem_range.mpr (by decide),bot 183 (by decide)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
theorem row_ne : ∀ i ∈ range 184, ∀ j ∈ range 184, i ≠ j → row i ≠ row j := by
  have h : pool.all (fun i => (List.range i).all fun j =>
      sig i % 2^171 != sig j % 2^171) = true := by decide +kernel
  intro i hi j hj hn he
  have go {x y : ℕ} (hx : x ∈ range 184) (hlt : y < x) : row x ≠ row y := by
    intro eq
    exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp h x
      (List.mem_range.mpr (mem_range.mp hx))) y (List.mem_range.mpr hlt)) (Twin.same eq)
  rcases lt_or_gt_of_ne hn with lt | lt
  · exact go hj lt he.symm
  exact go hi lt he

theorem sum_lin (f g : ℕ → ℝ) (C : Finset ℕ) : lin C (fun x => f x + g x) = lin C f + lin C g := by
  unfold lin
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split <;> ring
theorem sub_lin (f g : ℕ → ℝ) (C : Finset ℕ) : lin C (fun x => f x - g x) = lin C f - lin C g := by
  unfold lin
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by split <;> ring

end F.Run

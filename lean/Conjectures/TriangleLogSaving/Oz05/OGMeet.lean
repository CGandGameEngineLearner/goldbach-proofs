import Conjectures.TriangleLogSaving.Oz05.OGApart
import Conjectures.TriangleLogSaving.Oz05.OGProto

namespace OZG
open Finset
variable {e b i j x : ℕ} {m d : ℕ → ℝ}

theorem Scene.common (h : Scene e m d) (he : e ∈ I)
    {p q : ℕ} (hp : p ∈ active e m d) (hq : q ∈ active e m d) :
    ¬ Disjoint (row p) (row q) := by
  intro hd
  have hz := sum_zero he h hp hq hd
  obtain ⟨x,hx⟩ := h.hits hp hz
  obtain ⟨y,hy⟩ := h.hits hq hz
  have hne : x ≠ y := by
    rintro rfl
    exact disjoint_left.mp hd (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have lo : 2 ≤ (support d).card := by
    rw [← card_pair hne]
    exact card_le_card (insert_subset (mem_inter.mp hx).1
      (singleton_subset_iff.mpr (mem_inter.mp hy).1))
  rcases lo.eq_or_lt with htwo|hmore
  · exact (no_two he h hp hq hd hz htwo.symm).elim
  exact (large_impossible he h hp hq hd hz hmore).elim

theorem Scene.wall (h : Scene e m d) (hi : i ∈ active e m d) (hj : j ∈ active e m d)
    (sub : row i ⊆ row j) (hx : x ∈ row j) (hn : x ∉ row i) : d x = 0 := by
  have im := active_label hi
  have jm := active_label hj
  have pi' := h.bisects hi
  have pj := h.bisects hj
  rw [lin_eq _ im] at pi'
  rw [lin_eq _ jm] at pj
  by_contra hd
  have t := sum_le_sum_of_subset_of_nonneg (f := m) (insert_subset hx sub)
    (fun y hy _ => h.hm.1 y (row_sub _ jm hy))
  rw [sum_insert hn] at t
  linarith only [h.supp x (row_sub _ jm hx) hd, t, pi', pj]

theorem touch_of_meet (h : ¬Disjoint (row i) (row j)) : touch (code i) (code j) = true := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  have hx' := (mem_row.mp hx).2
  have hy' := (mem_row.mp hy).2
  simp only [touch,bne_iff_ne]
  intro hz
  have := congrArg (fun n => Nat.testBit n x) hz
  simp [Nat.testBit_and,hx',hy'] at this

theorem sub_code (h : code i &&& code j = code i) : row i ⊆ row j := by
  intro x hx
  obtain ⟨hD,ht⟩ := mem_row.mp hx
  apply mem_row.mpr
  refine ⟨hD,?_⟩
  have hh := congrArg (fun n => Nat.testBit n x) h
  simpa [Nat.testBit_and,ht] using hh

theorem tied_of_link (h : Scene e m d) (hi : label b i ∈ active e m d)
    (hj : label b j ∈ active e m d) (hl : linked b i j = true) :
    lin d (label b i) = lin d (label b j) := by
  simp only [linked, onRow, Bool.or_eq_true,beq_iff_eq] at hl
  rcases hl with hab|hab
  · exact h.tied hi hj (sub_code hab)
  · rw [Nat.and_comm] at hab
    exact (h.tied hj hi (sub_code hab)).symm

end OZG

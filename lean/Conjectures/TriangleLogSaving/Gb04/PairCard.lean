import Conjectures.TriangleLogSaving.Gb04.PairAux

-- Adapted from our GB03 with original credits.
open Finset
open scoped Classical
noncomputable section
namespace ReedK.PairAux

variable {N m : ℕ} {v : V} {U : USet} {t : Picks}

private theorem distinct (h : Ready N m v U t) : y1 v t ≠ y2 v t := by
  have hit (i : Fin 5) (hi : i ≠ 0) (hj : 0 ∈ offs v.k (Fin.natAdd 5 i)) :
      (t i:ℤ) ∈ board v U t := by
    refine mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,mem_image.mpr ⟨0,hj,?_⟩⟩))
    simp
  intro he
  have hd : D v 4 = D v 3 + 2*B v := by
    norm_num [B,D,ds]
    ring
  unfold y1 y2 at he
  rw [hd] at he
  have hn := ((scatter h.toDry).2.1 _ (hit 1 (by decide) (by simp [offs,Fin.natAdd]))
    (-B v) (by simp [wings]) _ (hit 2 (by decide) (by simp [offs,Fin.natAdd]))
    (B v) (by simp [wings]) (by omega)).2
  unfold B at hn
  have := h.ds
  omega

private theorem double (h : Ready N m v U t) (y : ℤ) :
    y-midR v ∈ wide v (board v U t) ∧ y+midR v ∈ wide v (board v U t) ↔
      y = y1 v t ∨ y = y2 v t := by
  constructor
  · rintro ⟨hl,hr⟩
    apply ((scatter h.toDry).2.2.2.2.1 y).2
    rw [← readWide h, ite_eq_left hl, ite_eq_left hr]
    norm_num
  have hit (i : Fin 5) (hi : i ≠ 0) (j : ℤ) (hj : j ∈ offs v.k (Fin.natAdd 5 i)) :
      (t i:ℤ)+j*R v ∈ board v U t :=
    mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,mem_image_of_mem _ hj⟩))
  simp only [inWide,B,y1,y2]
  rintro (rfl|rfl)
  · constructor
    · right
      convert hit 1 (by decide) 0 (by simp [offs,Fin.natAdd]) using 1
      norm_num [midR,D,ds]
      ring
    · left
      convert hit 1 (by decide) (2*ds v.k 3) (by simp [offs,Fin.natAdd]) using 1
      norm_num [midR,D,ds]
      ring
  · constructor
    · left
      convert hit 2 (by decide) 0 (by simp [offs,Fin.natAdd]) using 1
      norm_num [midR,D,ds]
      ring
    · right
      convert hit 2 (by decide) (2*ds v.k 4) (by simp [offs,Fin.natAdd]) using 1
      norm_num [midR,D,ds]
      ring

theorem two (h : Ready N m v U t) (n : ℤ) (F : Finset ℤ)
    (hf : ∀ z : ℤ, z ∈ F ↔ n-z-midR v ∈ wide v (board v U t) ∧
      n-z+midR v ∈ wide v (board v U t)) : F.card = 2 := by
  have he : F = {n-y1 v t,n-y2 v t} := by
    ext z
    rw [hf,double h,mem_insert,mem_singleton]
    omega
  rw [he,card_insert_of_notMem,card_singleton]
  simp only [mem_singleton]
  have := distinct h
  omega

end ReedK.PairAux

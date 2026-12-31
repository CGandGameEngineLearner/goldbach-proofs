import Conjectures.TriangleLogSaving.Gb03.PairAux

open Finset
open scoped Classical
noncomputable section
namespace TideB.PairAux

variable {N m : ℕ} {v : V} {U : USet} {t : Picks}

private theorem distinct (h : Ready N m v U t) : y1 v t ≠ y2 v t := by
  have key (i : Fin 5) : D v i ∈ keys v := by
    have hd : D v i ∈ rest v := mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    exact mem_biUnion.mpr ⟨0,by simp [extra],mem_image.mpr ⟨_,hd,by simp⟩⟩
  intro he
  have ht := h.separate (t 1) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (t 2) (mem_union_right _ (mem_image_of_mem _ (mem_univ _))) _ (key 3) _ (key 4) he
  exact (by decide : (1:Fin 5) ≠ 2) (h.inj ht)

private theorem double (h : Ready N m v U t) (y : ℤ) :
    y-1100*R v ∈ wide v (board v U t) ∧ y+1100*R v ∈ wide v (board v U t) ↔
      y = y1 v t ∨ y = y2 v t := by
  constructor
  · rintro ⟨hl,hr⟩
    apply ((scatter h.toDry).2.2.2.2.1 y).2
    rw [← readWide h, ite_eq_left hl, ite_eq_left hr]
    norm_num
  have hit (i : Fin 5) (hi : i ≠ 0) (j : ℤ) (hj : j ∈ offs (Fin.natAdd 4 i)) :
      (t i:ℤ)+j*R v ∈ board v U t :=
    mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,mem_image_of_mem _ hj⟩))
  simp only [inWide,B,y1,y2]
  rintro (rfl|rfl)
  · constructor
    · right
      convert hit 1 (by decide) 0 (by decide) using 1
      ring
    · left
      convert hit 1 (by decide) 2000 (by decide) using 1
      ring
  · constructor
    · left
      convert hit 2 (by decide) 0 (by decide) using 1
      ring
    · right
      convert hit 2 (by decide) 2400 (by decide) using 1
      ring

theorem two (h : Ready N m v U t) (n : ℤ) (F : Finset ℤ)
    (hf : ∀ z : ℤ, z ∈ F ↔ n-z-1100*R v ∈ wide v (board v U t) ∧
      n-z+1100*R v ∈ wide v (board v U t)) : F.card = 2 := by
  have he : F = {n-y1 v t,n-y2 v t} := by
    ext z
    rw [hf,double h,mem_insert,mem_singleton]
    omega
  rw [he,card_insert_of_notMem,card_singleton]
  simp only [mem_singleton]
  have := distinct h
  omega

end TideB.PairAux

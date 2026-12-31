import Conjectures.TriangleLogSaving.Gq03.Board

-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our private GL06 Values and Revenue, using the GR05 arena.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace StarAP
open Crown

private lemma shiftCount {n : ℕ} {E : Finset ℕ} {Z : Finset ℤ} (d : ℤ) :
    (∑ x ∈ E, if (n:ℤ)-x-d ∈ Z then (1:ℝ) else 0) =
      ((Z.filter fun y => y+d ∈ mirror n E).card:ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  apply card_bij (fun (x : ℕ) _ => (n:ℤ)-x-d)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,x,(mem_filter.mp hx).1,by omega⟩
  · intro x _ y _ e
    omega
  intro y hy
  obtain ⟨hz,x,hx,he⟩ := mem_filter.mp hy
  have hf : (n:ℤ)-x-d = y := by omega
  exact ⟨x,mem_filter.mpr ⟨hx,hf.symm ▸ hz⟩,hf⟩

theorem size {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Dry N m v U t) :
    4*m ≤ (board v U t).card := by
  have hm : mainSet U ⊆ board v U t := fun _ hx => mem_insert_of_mem (mem_union_left _ hx)
  refine le_trans ?_ (card_le_card hm)
  unfold mainSet
  rw [card_image_of_injective _ (Nat.cast_injective (R:=ℤ)),
    card_biUnion (fun i _ j _ hij => h.apart i j hij)]
  simp [h.size]

theorem revenue {n : ℕ} {v : V} {Z : Finset ℤ} {E : Finset ℕ}
    (hh : ∀ x ∈ Z, ∀ d ∈ arms v, x+d ∈ mirror n E) (i : Fin 4) :
    (∑ x ∈ E, panel n v Z i x) = if i=0 then (Z.card:ℝ) else 2*Z.card := by
  have count (d : ℤ) (hd : d ∈ arms v) :
      (∑ x ∈ E, if (n:ℤ)-x-d ∈ Z then (1:ℝ) else 0) = (Z.card:ℝ) := by
    rw [shiftCount,filter_eq_self.mpr (fun x hx => hh x hx d hd)]
  have h1 : D v i ∈ arms v := mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have h2 : -D v i ∈ arms v := mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  by_cases hi : i=0
  · subst i
    simpa [panel, mark,show D v 0 = 0 from rfl] using count _ h1
  simp only [panel,mark,hi,↓reduceIte,col,sum_add_distrib,count _ h1]
  have hneg := count _ h2
  simp only [sub_neg_eq_add] at hneg
  rw [hneg,two_mul]

end StarAP

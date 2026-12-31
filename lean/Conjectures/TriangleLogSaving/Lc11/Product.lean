import Conjectures.TriangleLogSaving.Lc11.Defs

open Finset
namespace LCbl

private theorem mulSparse {D s t : ℕ} {f g : F → ℝ}
    (hf : Sparse D f s) (hg : Sparse D g t) :
    Sparse D (fun T => f T * g T) (s*t) := by
  obtain ⟨A,a,ha,hf⟩ := hf
  obtain ⟨B,b,hb,hg⟩ := hg
  let u : F × F → F := fun p => p.1 ∪ p.2
  let C := A ×ˢ B
  refine ⟨C.image u, fun U => ∑ p ∈ C.filter (fun p => u p = U), a p.1 * b p.2,
    card_image_le.trans ?_, ?_⟩
  · rw [show C = A ×ˢ B from rfl, card_product]
    exact Nat.mul_le_mul ha hb
  intro T hT
  dsimp only
  rw [hf T hT, hg T hT, sum_mul_sum, ← sum_product']
  let w : F × F → ℝ := fun p =>
    (if p.1 ⊆ T then a p.1 else 0) * (if p.2 ⊆ T then b p.2 else 0)
  change ∑ p ∈ C, w p = _
  rw [← sum_fiberwise_of_maps_to (s := C) (t := C.image u) (g := u)
    (fun p hp => mem_image_of_mem u hp) w]
  apply sum_congr rfl
  intro U _
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro p hp
  rw [← (mem_filter.mp hp).2]
  simp only [u, w, union_subset_iff]
  by_cases h : p.1 ⊆ T <;> by_cases j : p.2 ⊆ T <;> simp [h,j]

theorem product (D l s : ℕ) (f : Fin l → F → ℝ) (hf : ∀ i, Sparse D (f i) s) :
    Sparse D (fun T => ∏ i, f i T) (s^l) := by
  induction l with
  | zero =>
    refine ⟨{∅}, fun _ => 1, by simp, ?_⟩
    intro T _
    dsimp only
    rw [sum_singleton, ite_eq_left (empty_subset T)]
    simp
  | succ l ih =>
    simp only [Fin.prod_univ_succ, pow_succ']
    exact mulSparse (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

end LCbl

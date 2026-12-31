import Conjectures.TriangleLogSaving.Db03.Defs

open Finset
namespace Dble

theorem make (R A C : Finset ℕ) (hu : R = A ∪ C) (hd : Disjoint A C)
    (w : ℕ → ℝ) (hw : ∀ x ∈ C, w x ∈ ({-1,-1/2,0,1/2,1} : Set ℝ))
    (k : ℕ) (hk : k ≤ 2*A.card) (he : (∑ x ∈ C, w x) = (k:ℝ)/2) :
    ∃ u v : ℕ → ℝ, (∀ x ∈ R, u x ∈ Set.Icc (0:ℝ) 1 ∧ v x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x ∈ R, okHalf (u x) ∧ okHalf (v x)) ∧
      (∀ x ∈ C, u x - v x = w x) ∧ (∑ x ∈ R, (u x - v x)) = 0 ∧
      2 * |(∑ x ∈ A, u x) - ∑ x ∈ A, v x| = k := by
  obtain ⟨B, hB, b⟩ := exists_subset_card_eq (s := A) (min_le_right k A.card)
  obtain ⟨D, hD, d⟩ := exists_subset_card_eq (s := A) (show k - A.card ≤ A.card by omega)
  let f := fun (S : Finset ℕ) (x : ℕ) => if x ∈ S then (1:ℝ)/2 else 0
  have sf (S : Finset ℕ) (hs : S ⊆ A) : ∑ x ∈ A, f S x = (S.card:ℝ)/2 := by
    simp [f, Finset.inter_eq_right.mpr hs, div_eq_mul_inv]
  let u := fun x => if x ∈ A then (0:ℝ) else max (w x) 0
  let v := fun x => if x ∈ A then f B x + f D x else max (-w x) 0
  have good (x) (hx : x ∈ R) : okHalf (u x) ∧ okHalf (v x) := by
    by_cases ha : x ∈ A
    · by_cases hb : x ∈ B <;> by_cases hD' : x ∈ D <;>
        norm_num [u, v, ha, f, hb, hD', okHalf]
    · have hc := hw x ((mem_union.mp (hu ▸ hx : x ∈ A ∪ C)).resolve_left ha)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with h|h|h|h|h <;> norm_num [u, v, ha, h, okHalf, max_def]
  have bounds (z : ℝ) (hz : okHalf z) : z ∈ Set.Icc (0:ℝ) 1 := by
    simp only [okHalf, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl <;> norm_num
  have wc (x) (hx : x ∈ C) : u x - v x = w x := by
    simp only [u, v, show x ∉ A from disjoint_left.mp hd.symm hx, ↓reduceIte, max_def]
    split_ifs <;> linarith
  have sa : (∑ x ∈ A, u x) - ∑ x ∈ A, v x = -((k:ℝ)/2) := by
    have hc : (B.card:ℝ) + D.card = k := by exact_mod_cast (show B.card + D.card = k by omega)
    rw [← sum_sub_distrib, sum_congr rfl (show ∀ x ∈ A, u x - v x = -(f B x + f D x) by
      intro x hx; simp [u, v, hx]), sum_neg_distrib, sum_add_distrib, sf B hB, sf D hD]
    linarith
  refine ⟨u, v, fun x hx => ⟨bounds _ (good x hx).1, bounds _ (good x hx).2⟩, good, wc, ?_, ?_⟩
  · rw [hu, sum_union hd, sum_congr (rfl : C = C) wc, sum_sub_distrib, sa, he, neg_add_cancel]
  · rw [sa, abs_neg, abs_of_nonneg (by positivity)]
    ring

end Dble

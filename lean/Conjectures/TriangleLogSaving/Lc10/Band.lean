import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Tree
import Conjectures.TriangleLogSaving.Lc10.Cuts
namespace LCTen
open Finset

noncomputable def band (r b : ℕ) := wrap (∑ t ∈ range (184000*b), bill (r + 1155*t))

theorem band_join {r a b m n : ℕ} (h : band r a ≤ m)
    (g : band (r + 1155*(184000*a)) b ≤ n) : band r (a+b) ≤ m+n := by
  simp only [band, unwrap] at h g ⊢
  rw [Nat.mul_add 184000, sum_range_add]
  apply Nat.add_le_add h
  simp only [Nat.mul_add, ← Nat.add_assoc]
  exact g

noncomputable def account (l : List ℕ) := (l.map (fun r => band r 16)).sum

theorem account_one {r m : ℕ} (h : band r 16 ≤ m) : account [r] ≤ m := by
  simpa only [account, List.map_singleton, List.sum_singleton]

theorem account_join {l k : List ℕ} {m n : ℕ} (h : account l ≤ m)
    (g : account k ≤ n) : account (l++k) ≤ m+n := by
  unfold account at *
  rw [List.map_append, List.sum_append]
  exact Nat.add_le_add h g

private theorem global_aux (U : Finset ℕ) (m : ℕ)
    (hp : ∀ j ∈ A, j % 1155 ∈ U) (hb : ∀ j ∈ A, j / 1155 < m) :
    ∑ j ∈ A, bill j ≤ ∑ r ∈ U, ∑ t ∈ range m, bill (r + 1155*t) := by
  let T := U ×ˢ range m
  let f := fun p : ℕ × ℕ => p.1 + 1155 * p.2
  have hsub : A ⊆ T.image f := by
    intro j hj
    exact mem_image.mpr ⟨(j % 1155, j / 1155),
      mem_product.mpr ⟨hp j hj, mem_range.mpr (hb j hj)⟩, Nat.mod_add_div _ _⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans ?_
  unfold T
  rw [sum_product]

theorem global_bill (h : account slotList ≤ 209861) : ∑ j ∈ A, bill j ≤ 209861 := by
  have hb : ∀ j ∈ A, j / 1155 < 184000*16 := by
    intro j hj
    have := col_limit hj
    omega
  refine (global_aux slots _ (fun _ hj => slots_ok hj) hb).trans ?_
  unfold slots
  have hl : slotList.Nodup := List.nodup_range.filter wheelTest
  rw [List.sum_toFinset _ hl]
  simpa only [account, band, unwrap] using h

private theorem charge (r m : ℕ) :
    ∑ t ∈ range m, bill (r + 1155*t) =
    ∑ t ∈ (range m).filter (fun t => r + 1155*t ∈ A), bill (r + 1155*t) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro t ht hn
  exact if_neg (fun h => hn (mem_filter.mpr ⟨ht, h⟩))

theorem tile_bound {a : Cut} (ga : a.ready = true) {r h n z b : ℕ}
    (hf : fills (a.mask r) (marks h n z) = true)
    (hv : valid r h n z = true)
    (hp : Nat.Coprime (total r h n z) (cover 18 0))
    (hc : cost h n z = b) : band r 1 ≤ b := by
  rw [band, unwrap, mul_one, charge, ← hc]
  refine tree_bound hv (dvd_refl _) hp _ ?_
  intro t ht
  obtain ⟨hh, hj⟩ := mem_filter.mp ht
  exact from_fills hf (Cut.sound ga hj (mem_range.mp hh)) (mem_range.mp hh)

end LCTen

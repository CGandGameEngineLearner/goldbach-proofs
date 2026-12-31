import Mathlib

open Finset
namespace PairG

theorem bind_rows (Z : Finset ℕ) (Y : ℕ → Finset ℕ) (Q m d : ℕ)
    (he : ∀ z ∈ Z, ∀ w ∈ Z, z % Q = w % Q → Y z = Y w)
    (hc : ∀ z ∈ Z, ∀ y ∈ Y z, y % Q = (z+d) % Q)
    (h1 : ∀ z ∈ Z, (Z.filter (fun w => w % Q = z % Q)).card ≤ 8*(Y z).card)
    (h2 : ∀ z ∈ Z, 2*((Y z).filter (fun y => y % m = (z+d) % m)).card ≤ (Y z).card) :
    ∃ X ⊆ Z, ∃ f : ℕ → ℕ, Z.card ≤ 20*X.card ∧ Set.InjOn f (X : Set ℕ) ∧
      ∀ z ∈ X, f z ∈ Y z ∧ (z+d) % m ≠ f z % m := by
  classical
  let Good (X : Finset ℕ) := ∃ f : ℕ → ℕ, Set.InjOn f (X : Set ℕ) ∧
      ∀ z ∈ X, f z ∈ Y z ∧ (z+d) % m ≠ f z % m
  have h0 : (Z.powerset.filter Good).Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), id, ?_, ?_⟩⟩ <;> simp
  obtain ⟨X, hX, hmax⟩ := exists_max_image _ Finset.card h0
  obtain ⟨hsub, f, hf, hgood⟩ := mem_filter.mp hX
  have hx := mem_powerset.mp hsub
  refine ⟨X, hx, f, ?_, hf, hgood⟩
  have full (w : ℕ) (hw : w ∈ Z) (hn : w ∉ X) (y : ℕ)
      (hy : y ∈ Y w) (hne : (w+d) % m ≠ y % m) : y ∈ X.image f := by
    by_contra hmiss
    let g := Function.update f w y
    have gw : g w = y := Function.update_self _ _ _
    have gx (x : ℕ) (ha : x ∈ X) : g x = f x :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    have hG : Good (insert w X) := by
      refine ⟨g, ?_, ?_⟩
      · rw [coe_insert, Set.injOn_insert (show w ∉ (X : Set ℕ) from hn)]
        constructor
        · intro a ha b hb hab
          rw [gx a ha, gx b hb] at hab
          exact hf ha hb hab
        · rintro ⟨x, ha, heq⟩
          rw [gw, gx x ha] at heq
          exact hmiss (mem_image.mpr ⟨x, ha, heq⟩)
      · intro x ha
        rcases mem_insert.mp ha with rfl | h
        · rw [gw]
          exact ⟨hy, hne⟩
        · rw [gx x h]
          exact hgood x h
    have hh := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw hx), hG⟩)
    rw [card_insert_of_notMem hn] at hh
    omega
  let tag := fun x : ℕ => x % Q
  let T := Z.image tag
  have bound (r : ℕ) (hr : r ∈ T) :
      (Z.filter (fun x => tag x = r)).card ≤ 20 * (X.filter (fun x => tag x = r)).card := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
    by_cases hs : Z.filter (fun x => tag x = tag z) ⊆ X
    · have hs' : Z.filter (fun x => tag x = tag z) ⊆ X.filter (fun x => tag x = tag z) :=
        fun x h => mem_filter.mpr ⟨hs h, (mem_filter.mp h).2⟩
      have := card_le_card hs'
      omega
    obtain ⟨w, hw, hn⟩ := not_subset.mp hs
    obtain ⟨hwz, hwq⟩ := mem_filter.mp hw
    let P := fun y : ℕ => y % m = (w+d) % m
    have hi : (Y w).filter (fun y => ¬ P y) ⊆ (X.filter (fun x => tag x = tag z)).image f := by
      intro y hy
      obtain ⟨hy', hne⟩ := mem_filter.mp hy
      obtain ⟨x, ha, rfl⟩ := mem_image.mp (full w hwz hn y hy' (Ne.symm hne))
      have hq : tag x = tag w := Nat.ModEq.add_right_cancel' d
        ((hc x (hx ha) _ (hgood x ha).1).symm.trans (hc w hwz _ hy'))
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨ha, hq.trans hwq⟩, rfl⟩
    have hh := (card_le_card hi).trans card_image_le
    have hpart := card_filter_add_card_filter_not (s := Y w) P
    have hlow : 2*((Y w).filter P).card ≤ (Y w).card := h2 w hwz
    have hup : (Z.filter (fun x => tag x = tag z)).card ≤ 8*(Y z).card := h1 z hz
    rw [← he w hwz z hz hwq] at hup
    omega
  have sum (S : Finset ℕ) (hs : S ⊆ Z) :
      ∑ r ∈ T, (S.filter (fun x => tag x = r)).card = S.card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    exact fun x ha => mem_image_of_mem tag (hs ha)
  calc
    Z.card = _ := (sum Z (Subset.refl _)).symm
    _ ≤ ∑ r ∈ T, 20 * (X.filter (fun x => tag x = r)).card := sum_le_sum bound
    _ = 20*X.card := by rw [← mul_sum, sum X hx]

end PairG

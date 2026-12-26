import Conjectures.TriangleLogSaving.Oj02.Counts
namespace OJ.Alg
open Finset Cover
open scoped Classical
noncomputable section

theorem starting_eq {x : ℕ} (hx : x ∈ D) :
    ((ordinary.map bitsView).toFinset.filter fun t => x ∈ t) =
      ((starting x).map bitsView).toFinset := by
  ext t
  rw [mem_filter,List.mem_toFinset,List.mem_map,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨m,hm,rfl⟩,ht⟩
    exact ⟨m,List.mem_filter.mpr ⟨hm,(mem_filter.mp ht).2⟩,rfl⟩
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨h,hx'⟩ := List.mem_filter.mp hm
    exact ⟨⟨m,h,rfl⟩,mem_filter.mpr ⟨hx,hx'⟩⟩

theorem starting_nodup (x : ℕ) : ((starting x).map bitsView).Nodup := by
  have h : (ordinary.map bitsView).Nodup := choices_nodup 30 (by decide)
  exact h.sublist ((List.filter_sublist (p := fun m : ℕ => m.testBit x)
    (l := ordinary)).map _)

/- Once the pivot point is fixed, every cover has a unique slot containing
   that point. All slots other than 175 have the same choices, so their
   contributions to the sum depend only on the number of remaining slots. -/
theorem normals_correct (n : ℕ) (A : Finset ℕ) (v : ℕ)
    (hA : A ⊆ G.erase 175) (ha : A.card = n)
    (hv : bitsView v ⊆ X) (hc : (bitsView v).card = 3 * n) :
    (fam (rules false) A (bitsView v)).card = normals n v := by
  induction n generalizing A v with
  | zero =>
    have hz : bitsView v = ∅ := card_eq_zero.mp (by omega)
    rw [card_eq_zero.mp ha, empty_card, ite_eq_left hz, normals]
  | succ n ih =>
    have hp := pivot_in hv (card_pos.mp (by omega))
    have hd : pivot v ∈ D := (mem_filter.mp hp).1
    have hs : ∀ i ∈ A, (∑ t ∈ rules false i, if t ⊆ bitsView v ∧ pivot v ∈ t then
        (fam (rules false) (A.erase i) (bitsView v \ t)).card else 0) =
        walk (normals n) v (starting (pivot v)) := by
      intro i hi
      obtain ⟨hne,hg⟩ := mem_erase.mp (hA hi)
      rw [rules_base i hg,choices,ite_eq_right hne]
      let F := fun V => (fam (rules false) (A.erase i) V).card
      calc
        _ = ∑ t ∈ (ordinary.map bitsView).toFinset.filter (fun t => pivot v ∈ t),
              if t ⊆ bitsView v then F (bitsView v \ t) else 0 := by
            rw [sum_filter]
            refine sum_congr rfl ?_
            intro t _
            by_cases ht : pivot v ∈ t <;> simp [ht,F]
        _ = _ := by
            rw [starting_eq hd]
            refine walk_eq _ _ _ (starting_nodup _) F ?_
            intro m hm hfit
            have h3 := (normal_shape m (List.mem_filter.mp hm).1).2
            rw [← xor_eq m v hfit]
            apply ih (A.erase i) (v ^^^ m) ((erase_subset i A).trans hA)
            · rw [card_erase_of_mem hi,ha]
              omega
            · rw [xor_eq m v hfit]
              exact sdiff_subset.trans hv
            · rw [xor_eq m v hfit,card_sdiff_of_subset hfit,h3,hc]
              omega
    rw [Cover.point hp, sum_const_nat hs, ha, normals]

theorem full_correct (m : ℕ) (hm : m ∈ last) :
    (Cover.fam (rules false) (G.erase 175) (X \ bitsView m)).card = fullCount m := by
  obtain ⟨hs,h3⟩ := last_shape m hm
  have he : bitsView (xMask ^^^ m) = X \ bitsView m := by
    rw [xor_eq m xMask (by rw [xMask_eq]; exact hs),xMask_eq]
  rw [← he,fullCount]
  apply normals_correct _ _ _ (Subset.refl _) (by decide)
  · rw [he]; exact sdiff_subset
  · have hx : X.card = 21 := by decide +kernel
    rw [he,card_sdiff_of_subset hs,hx,h3]

end
end OJ.Alg

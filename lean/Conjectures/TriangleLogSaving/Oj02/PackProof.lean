import Conjectures.TriangleLogSaving.Oj02.Counts
import Conjectures.TriangleLogSaving.Oj02.Hist

namespace OJ.Pack
open Finset Alg Cover
open scoped Classical
noncomputable section

private theorem get_choice (i : ℕ) (hi : i ∈ L) : choices i = ordinary := by
  have hn : i ≠ 175 := by
    intro e
    subst i
    exact (by decide +kernel : 175 ∉ L) hi
  rw [choices,ite_eq_right hn]

private theorem ordinary_nd : (ordinary.map bitsView).Nodup := by
  have hi : 30 ∈ L := by decide +kernel
  rw [← get_choice 30 hi]
  exact choices_nodup 30 (mem_insert_of_mem hi)

private theorem by_point {v : ℕ} (hp : pivot v ∈ bitsView v)
    {i : ℕ} (hi : i ∈ L) :
    ((rules true i).filter fun t => t ⊆ bitsView v ∧ pivot v ∈ t) =
    (((starting (pivot v)).filter (fun m => fits m v && keep i m)).map bitsView).toFinset := by
  have hD := (mem_filter.mp hp).1
  ext t
  rw [rules_good i (mem_insert_of_mem hi),good,get_choice i hi,mem_filter,List.mem_toFinset,
      List.mem_toFinset]
  simp only [starting,List.mem_map,List.mem_filter, Bool.and_eq_true,fits_iff]
  constructor
  · rintro ⟨⟨m,⟨hm,hk⟩,rfl⟩,hs,hp'⟩
    exact ⟨m,⟨⟨hm,(mem_filter.mp hp').2⟩,hs,hk⟩,rfl⟩
  · rintro ⟨m,⟨⟨hm,hx'⟩,hs,hk⟩,rfl⟩
    exact ⟨⟨m,⟨hm,hk⟩,rfl⟩,hs, mem_filter.mpr ⟨hD,hx'⟩⟩

theorem family_count
    (hc : ∀ (n v : ℕ) (A : Finset ℕ), A ⊆ L → A.card = n+1 →
      (hist (n+1) v).count (target A) =
        ∑ i ∈ A, (((starting (pivot v)).filter (fun m => fits m v && keep i m)).map
          (fun m => (hist n (v ^^^ m)).count (target (A.erase i)))).sum)
    (n v : ℕ) (A : Finset ℕ) (ha : A ⊆ L) (hn : A.card = n)
    (hx : bitsView v ⊆ X) (hv : (bitsView v).card = 3*n) :
    (fam (rules true) A (bitsView v)).card = (hist n v).count (target A) := by
  induction n generalizing v A with
  | zero =>
    rw [card_eq_zero.mp hn,empty_card,card_eq_zero.mp (show (bitsView v).card = 0 from hv)]
    simp [hist,target]
  | succ n ih =>
    have hp := pivot_in hx (card_pos.mp (by omega))
    rw [point hp, hc n v A ha hn]
    refine sum_congr rfl ?_
    intro i hi
    let ms := (starting (pivot v)).filter (fun m => fits m v && keep i m)
    have hnd : (ms.map bitsView).Nodup :=
      ordinary_nd.sublist ((List.filter_sublist.trans List.filter_sublist).map _)
    rw [← sum_filter,by_point hp (ha hi),List.sum_toFinset _ hnd,List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left ?_
    intro m hm
    obtain ⟨hm',hfit⟩ := List.mem_filter.mp hm
    simp only [Bool.and_eq_true] at hfit
    have hs := (fits_iff m v).mp hfit.1
    have hd := (normal_shape m (List.mem_filter.mp hm').1).2
    simp only [Function.comp_apply]
    rw [← xor_eq m v hs]
    apply ih (v ^^^ m) (A.erase i) ((erase_subset i A).trans ha)
    · rw [card_erase_of_mem hi,hn,Nat.add_sub_cancel]
    · rw [xor_eq m v hs]
      exact sdiff_subset.trans hx
    · rw [xor_eq m v hs,card_sdiff_of_subset hs,hv,hd]
      omega

theorem result_correct
    (hc : ∀ (n v : ℕ) (A : Finset ℕ), A ⊆ L → A.card = n+1 →
      (hist (n+1) v).count (target A) =
        ∑ i ∈ A, (((starting (pivot v)).filter (fun m => fits m v && keep i m)).map
          (fun m => (hist n (v ^^^ m)).count (target (A.erase i)))).sum)
    (m : ℕ) (hm : m ∈ last) :
    (fam (rules true) (G.erase 175) (X \ bitsView m)).card = result m := by
  have he : G.erase 175 = L := erase_insert (by decide +kernel)
  obtain ⟨hs,hd⟩ := last_shape m hm
  have hb := xor_eq m xMask (xMask_eq.symm ▸ hs)
  rw [xMask_eq] at hb
  rw [he, ← hb,result,hist_digit,← target_all]
  apply family_count hc _ _ _ (Subset.refl _) (by decide +kernel)
  · rw [hb]; exact sdiff_subset
  · rw [hb,card_sdiff_of_subset hs,hd]
    decide +kernel
end
end OJ.Pack

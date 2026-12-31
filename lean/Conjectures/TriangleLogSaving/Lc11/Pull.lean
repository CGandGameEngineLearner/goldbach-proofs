import Conjectures.TriangleLogSaving.Lc11.Defs

open Finset
namespace LCbl

private theorem mono {D H : ℕ} {φ : F → F} (h : Subst D H φ)
    {X Y : F} (e : X ⊆ Y) : φ X ⊆ φ Y :=
  inter_eq_left.mp <| by rw [← h.2.2, inter_eq_left.mpr e]

private theorem key {D H : ℕ} {φ : F → F} (h : Subst D H φ) (U : F) :
    ∃ I : F, ∀ T ⊆ base D, U ⊆ φ T ↔ U ⊆ φ (base D) ∧ I ⊆ T := by
  by_cases hu : U ⊆ φ (base D)
  · let B := (base D).powerset.filter fun T => U ⊆ φ T
    have hn : B.Nonempty := ⟨base D, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hu⟩⟩
    obtain ⟨I,hi,hm⟩ := exists_min_image B card hn
    obtain ⟨hi',hiu⟩ := mem_filter.mp hi
    refine ⟨I, fun T _ => ⟨fun ht => ⟨hu, ?_⟩, fun hh => hiu.trans (mono h hh.2)⟩⟩
    have ht' : I ∩ T ∈ B := mem_filter.mpr
      ⟨mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp hi')), by
        rw [h.2.2]
        exact subset_inter hiu ht⟩
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (hm _ ht'))
  · exact ⟨∅, fun _ ht => iff_of_false (fun a => hu (a.trans (mono h ht))) (fun a => hu a.1)⟩

theorem pull {D H s : ℕ} {f : F → ℝ} {φ : F → F} (h : Subst D H φ)
    (hs : Sparse H f s) : Sparse D (fun T => f (φ T)) s := by
  classical
  choose k hk using key h
  obtain ⟨A,a,hA,ha⟩ := hs
  let b : F → ℝ := fun U => if U ⊆ φ (base D) then a U else 0
  refine ⟨A.image k, fun I => ∑ U ∈ A.filter (fun U => k U = I), b U,
    card_image_le.trans hA, fun T ht => ?_⟩
  dsimp only
  rw [ha _ (h.2.1 _ ht), ← sum_fiberwise_of_maps_to (s := A) (t := A.image k) (g := k)
    (fun U hu => mem_image_of_mem k hu)]
  refine sum_congr rfl fun I _ => ?_
  by_cases hi : I ⊆ T
  · rw [ite_eq_left hi]
    refine sum_congr rfl fun U hu => ?_
    have he := (mem_filter.mp hu).2
    simp [hk U T ht, he, hi, b]
  · rw [ite_eq_right hi]
    refine sum_eq_zero fun U hu => ?_
    have he := (mem_filter.mp hu).2
    simp [hk U T ht, he, hi]

end LCbl

import Conjectures.TriangleLogSaving.Ot01.Rank

namespace OT01
open Finset
open scoped Classical

lemma erase_new {X : Family} (v : valid X) {C : Finset ℕ} (hc : C ∈ X) :
    (B ∪ X).erase C = B ∪ X.erase C := by
  rw [erase_union_distrib,erase_eq_of_notMem (v C hc).1.2.1]

/- After erasing a new row, only the remaining active rows can impose
   constraints on the kernel of the original rows. -/
private lemma need_two {X : Family} (e : eleven X) {U : Finset ℕ} (hu : U ∈ X)
    {J : Family} (size : J.card ≤ 1)
    (ded : ∀ u, (∀ C ∈ J, lin C (loc u) = 0) →
      ∀ C ∈ (act X).erase U, lin C (loc u) = 0) : False := by
  have f := e.2.2.2 U hu
  rw [erase_new e.2.1 hu] at f
  refine low_rank size ?_ f
  intro u h C hc
  obtain ⟨ne,hx⟩ := mem_erase.mp hc
  have sub := (e.2.1 C hx).1.1
  by_cases z : total C = 0
  · exact blank sub z u
  exact ded u h C (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hx,(live_iff sub).mpr z⟩⟩)

lemma min_act {X : Family} (e : eleven X) : 3 ≤ (act X).card := by
  by_contra h
  have ex : ∃ U ∈ X, ((act X).erase U).card ≤ 1 := by
    by_cases ha : (act X).Nonempty
    · obtain ⟨U,hu⟩ := ha
      refine ⟨U,(mem_filter.mp hu).1,?_⟩
      rw [card_erase_of_mem hu]
      omega
    obtain ⟨U,hu⟩ := card_pos.mp (show 0 < X.card by rw [e.1]; decide)
    refine ⟨U,hu,?_⟩
    rw [not_nonempty_iff_eq_empty.mp ha]
    simp
  obtain ⟨U,hu,hsize⟩ := ex
  exact need_two e hu hsize (fun _ j => j)

lemma diff_color {X : Family} (e : eleven X) (n : (act X).card = 3)
    {C F : Finset ℕ} (hc : C ∈ act X) (hf : F ∈ act X) (ne : C ≠ F)
    {k : ℕ} (hk : k < 32) (a : color C k) (b : color F k) : False := by
  have sub : ({C,F} : Family) ⊆ act X := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hc,hf⟩
  have size : ({C,F} : Family).card = 2 := card_pair_eq_two_iff.mpr ne
  obtain ⟨U,hu⟩ := card_pos.mp (show 0 < (act X \ {C,F}).card by
    rw [card_sdiff_of_subset sub,n,size]
    decide)
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hu
  have eq : (act X).erase U = {C,F} := by
    symm
    apply eq_of_subset_of_card_le
    · intro V hv
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hv),sub hv⟩
    rw [card_erase_of_mem hm,n,size]
  refine need_two e (mem_filter.mp hm).1
    (show ({C} : Family).card ≤ 1 by simp) ?_
  intro u h V hv
  rw [eq,mem_insert,mem_singleton] at hv
  have cz := h C (mem_singleton_self _)
  rcases hv with rfl|rfl
  · exact cz
  exact same (e.2.1 _ (mem_filter.mp hf).1).1.1 (e.2.1 _ (mem_filter.mp hc).1).1.1
    hk b a u cz

end OT01

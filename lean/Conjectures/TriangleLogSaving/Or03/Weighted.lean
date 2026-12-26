import Conjectures.TriangleLogSaving.Or03.Orient
import Conjectures.TriangleLogSaving.Or03.Denied

namespace OR03
open Finset
open scoped Classical

private lemma extract {S : Finset Trial} {l : List Trial} {n : ℕ}
    (h : S ⊆ l.toFinset) (hl : l.Nodup) (hn : S.card = n) :
    ∃ g ∈ (List.sublistsLen n l).reverse, ∀ t, t ∈ g ↔ t ∈ S := by
  let g := l.filter fun t => decide (t ∈ S)
  have mem (t : Trial) : t ∈ g ↔ t ∈ S := by
    simp only [g,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun ht => ⟨List.mem_toFinset.mp (h ht),ht⟩⟩
  have eq : g.toFinset = S := by ext t; rw [List.mem_toFinset,mem]
  have nod : g.Nodup := hl.filter _
  exact ⟨g,List.mem_reverse.mpr (List.mem_sublistsLen.mpr
    ⟨List.filter_sublist,by rw [← List.toFinset_card_of_nodup nod,eq,hn]⟩),mem⟩

private lemma no_group {C : Finset ℕ} (hc : C ∈ E) (g : List Trial)
    (hg : g ∈ groups) (h : ∀ t ∈ g, hit C t) : False := by
  obtain ⟨p,hp,hv⟩ := can_lay_out h
  exact denied hc (law hc) p (enumerated ▸ (List.mem_flatMap.mpr ⟨g,hg,hp⟩ :
    p ∈ groups.flatMap layouts)) hv

theorem weighted (C : Finset ℕ) (hc : C ∈ E) :
    (P.filter fun t => hit C t).card + (W.filter fun t => hit C t).card ≤ 2 := by
  let S := P.filter fun t => hit C t
  let T := W.filter fun t => hit C t
  have p : P = trials.toFinset := by decide +kernel
  have w : W ⊆ P := by decide +kernel
  have nd : trials.Nodup := by decide +kernel
  have sub : T ⊆ S := filter_subset_filter _ w
  change S.card + T.card ≤ 2
  by_cases empty : T = ∅
  · rw [empty,card_empty,add_zero]
    by_contra! big
    obtain ⟨U,us,sz⟩ := exists_subset_card_eq (show 3 ≤ S.card from big)
    have u : U ⊆ (trials.filter fun t => decide (t ∉ W)).toFinset := by
      intro t ht
      obtain ⟨htp,hth⟩ := mem_filter.mp (us ht)
      rw [p] at htp
      refine List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_toFinset.mp htp,decide_eq_true fun hw => ?_⟩)
      have h : t ∈ T := mem_filter.mpr ⟨hw,hth⟩
      rw [empty] at h
      exact notMem_empty t h
    obtain ⟨g,hg,hm⟩ := extract u (nd.filter _) sz
    exact no_group hc g (List.mem_append_right _ hg) fun t ht =>
      (mem_filter.mp (us ((hm t).mp ht))).2
  · obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr empty
    have small : S.card ≤ 1 := by
      by_contra! big
      obtain ⟨u,hu,ne⟩ := exists_mem_ne big t
      have vs : ({u,t} : Finset Trial) ⊆ S :=
        insert_subset hu (singleton_subset_iff.mpr (sub ht))
      have v : ({u,t} : Finset Trial) ⊆ trials.toFinset := by
        rw [← p]
        exact vs.trans (filter_subset _ _)
      obtain ⟨g,hg,hm⟩ := extract v nd (card_pair ne)
      have hw := (mem_filter.mp ht).1
      apply no_group hc g
      · exact List.mem_append_left _ (List.mem_filter.mpr
          ⟨hg,List.any_eq_true.mpr ⟨t,(hm t).mpr (by simp),decide_eq_true hw⟩⟩)
      · exact fun x hx => (mem_filter.mp (vs ((hm x).mp hx))).2
    exact Nat.add_le_add small ((card_le_card sub).trans small)

end OR03

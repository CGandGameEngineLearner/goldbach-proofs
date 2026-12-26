import Conjectures.TriangleLogSaving.Or04.Charge

namespace OR04
open Finset
open scoped Classical

def demands (trials : List Trial) (W : Finset Trial) : List (List Trial) :=
  ((List.sublistsLen 2 trials).reverse.filter fun g => g.any fun t => decide (t ∈ W)) ++
  (List.sublistsLen 3 (trials.filter fun t => decide (t ∉ W))).reverse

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

theorem weigh {trials : List Trial} {P W : Finset Trial}
    (p : P = trials.toFinset) (nd : trials.Nodup) (w : W ⊆ P)
    (excluded : ∀ C ∈ E, ∀ g ∈ demands trials W, (∀ t ∈ g, hit C t) → False) :
    Capacity P W := by
  intro C hc
  let S := P.filter fun t => hit C t
  let T := W.filter fun t => hit C t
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
    exact excluded C hc g (List.mem_append_right _ hg) fun t ht =>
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
      apply excluded C hc g
      · exact List.mem_append_left _ (List.mem_filter.mpr
          ⟨hg,List.any_eq_true.mpr ⟨t,(hm t).mpr (by simp),decide_eq_true hw⟩⟩)
      · exact fun x hx => (mem_filter.mp (vs ((hm x).mp hx))).2
    exact Nat.add_le_add small ((card_le_card sub).trans small)

end OR04

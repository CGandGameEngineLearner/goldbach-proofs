import Conjectures.TriangleLogSaving.Or02.Orient
import Conjectures.TriangleLogSaving.Or02.Denied

import Conjectures.TriangleLogSaving.Or02.Baseline

namespace OR02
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

private lemma unique (C : Finset ℕ) (hc : C ∈ E) :
    (P.filter fun t => hit C t).card ≤ 1 := by
  by_contra! many
  obtain ⟨U,hs,h2⟩ := exists_subset_card_eq (show 2 ≤ _ from many)
  have p : P = trials.toFinset := by decide +kernel
  have nd : trials.Nodup := by decide +kernel
  have ht : U ⊆ trials.toFinset := by
    rw [← p]
    exact hs.trans (filter_subset _ _)
  obtain ⟨g,hg,hm⟩ := extract ht nd h2
  exact no_group hc g hg fun t h => (mem_filter.mp (hs ((hm t).mp h))).2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem optimal : ∃ R, pack R ∧ demand R = 9 := by
  refine ⟨P,⟨?_,unique⟩,?_⟩
  · intro t ht
    rw [gaps,mem_filter]
    exact ⟨(baseline t ht).1,by rw [(baseline t ht).2]; decide⟩
  · have h : P.card = 9 := by decide +kernel
    calc
      demand P = ∑ _t ∈ P, (1 : ℕ) :=
        sum_congr rfl (fun t ht => by rw [(baseline t ht).2])
      _ = 9 := by simp [h]

end OR02

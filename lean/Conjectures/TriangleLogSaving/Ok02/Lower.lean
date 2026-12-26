import Conjectures.TriangleLogSaving.Ok02.Packs
import Conjectures.TriangleLogSaving.Ok02.LowerRows

namespace OK2
open Finset

private lemma choose_pack (P : List (Finset ℕ)) (U : Finset ℕ)
    (pw : P.Pairwise (fun q r => Disjoint (q \ G) (r \ G)))
    (hm : ∀ q ∈ P, ∃ x ∈ q \ G, x ∈ N ∧ x ∈ U) :
    P.length ≤ U.card ∧ (U.card = P.length → U ∈ choices P) := by
  induction P generalizing U with
  | nil =>
    refine ⟨Nat.zero_le _, fun hu => ?_⟩
    have e : U = ∅ := card_eq_zero.mp hu
    simp [choices, e]
  | cons q P ih =>
    obtain ⟨x,hx,hn,hu⟩ := hm q (List.mem_cons_self ..)
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp pw
    have hs : ∀ r ∈ P, ∃ y ∈ r \ G, y ∈ N ∧ y ∈ U.erase x := by
      intro r hr
      obtain ⟨y,hy,hyn,hyu⟩ := hm r (List.mem_cons_of_mem _ hr)
      refine ⟨y,hy,hyn,mem_erase.mpr ⟨?_,hyu⟩⟩
      intro he
      subst y
      exact disjoint_left.mp (hd r hr) hx hy
    obtain ⟨le,eq⟩ := ih (U.erase x) ht hs
    have hcard := card_erase_of_mem hu
    have hpos := card_pos.mpr (show U.Nonempty from ⟨x,hu⟩)
    rw [List.length_cons]
    refine ⟨by omega,fun he => ?_⟩
    rw [choices]
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hn),decide_eq_true hx⟩,?_⟩
    exact List.mem_map.mpr ⟨U.erase x,eq (by omega),insert_erase hu⟩

set_option maxHeartbeats 1200000 in
lemma lower {E : Finset ℕ} (he : hitAll E) : 11 ≤ E.card ∧ (E.card = 11 → E ∈ wins) := by
  let A := G \ E
  have ha : A ∈ G.powerset := mem_powerset.mpr sdiff_subset
  have hn : A.Nonempty := by
    obtain ⟨x,hx,hxe⟩ := not_subset.mp he.1
    exact ⟨x,mem_sdiff.mpr ⟨hx,hxe⟩⟩
  obtain ⟨hsub,pw,hsize,hend⟩ := pack_checked A ha hn
  have htest : tested E := fun q hq => he.2 q (samples_ok hq)
  have hm : ∀ q ∈ packFor A, ∃ x ∈ q \ G, x ∈ N ∧ x ∈ E \ G := by
    intro q hq
    obtain ⟨hq',hqN,hqA⟩ := hsub q hq
    obtain ⟨x,hx⟩ := htest q hq'
    obtain ⟨hqx,hEx⟩ := mem_inter.mp hx
    have hng : x ∉ G := fun hg => (mem_sdiff.mp (hqA (mem_inter.mpr ⟨hqx,hg⟩))).2 hEx
    exact ⟨x,mem_sdiff.mpr ⟨hqx,hng⟩,hqN hqx,mem_sdiff.mpr ⟨hEx,hng⟩⟩
  obtain ⟨hlen,hchoices⟩ := choose_pack _ _ pw hm
  have hga : G \ A = E ∩ G := (sdiff_sdiff_self_left G E).trans (inter_comm G E)
  have hcard : (E \ G).card + (G \ A).card = E.card := by
    rw [hga,card_sdiff_add_card_inter]
  refine ⟨by omega,fun heq => ?_⟩
  have hh := hend (by omega) (E \ G) (hchoices (by omega))
  rw [hga,sdiff_union_inter] at hh
  exact hh htest

end OK2

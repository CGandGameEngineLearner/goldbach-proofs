import Conjectures.TriangleLogSaving.Ox02.Quads
import Conjectures.TriangleLogSaving.Ox02.Realize
import Conjectures.TriangleLogSaving.Ox02.Restrict
namespace OX2
open Finset F
open scoped Classical

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
lemma result : (best.Nonempty ∧ ∀ H ∈ best,
let G := B ∪ H
let J := (r 2, r 127)
let K := (r 11, r 146)
quads G = {act H ∪ {J.1,K.1}, act H ∪ {J.1,K.2}, act H ∪ {J.2,K.1}, act H ∪ {J.2,K.2}} ∧
∀ F ∈ quads G, ∀ S ∈ F.powerset, exactSet G S ↔ S.Nonempty ∧ S ⊆ insert (r 127) (act H)) := by
  constructor
  · obtain ⟨H,ht,hf,hq⟩ := F.result.1
    exact ⟨H,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht.1,ht.2.1⟩,ht,hf⟩,hq⟩⟩
  intro H hh G J K
  obtain ⟨ht,hf⟩ := (mem_filter.mp (mem_filter.mp hh).1).2
  have detect : detects := by
    intro C i h
    exact live_axis h
  have h2 := le_antisymm (upper_rows detect H ht).1 (live_min (full_active hf))
  refine ⟨classified hh,?_⟩
  intro T hT S hS
  have sub := mem_powerset.mp hS
  constructor
  · intro he
    refine ⟨?_,OX2.restrict hh hT sub he⟩
    obtain ⟨w,v,_,_,ne,_,hd⟩ := he
    by_contra hn
    have hz : ∀ U ∈ B ∪ H, lin U (fun x => w x - v x) = 0 := by
      intro U hu
      have eq : lin U w = lin U v := by
        by_contra h
        apply hn
        exact ⟨U,hd ▸ (show U ∈ OX2.diff G w v from mem_filter.mpr ⟨hu,h⟩)⟩
      have minus : lin U (fun x => w x - v x) = lin U w - lin U v := by
        unfold F.lin
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        split <;> ring
      exact minus.trans (sub_eq_zero.mpr eq)
    exact ne fun x hx => sub_eq_zero.mp (hf _ hz x hx)
  · rintro ⟨hn,hs⟩
    obtain ⟨m,hp,hm⟩ := (mem_filter.mp hT).2
    exact OX2.realize ht hf h2 (witness127 hh) ⟨m,hp,fun U hu => hm U (sub hu)⟩ hn hs
end OX2

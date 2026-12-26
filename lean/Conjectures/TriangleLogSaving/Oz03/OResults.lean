import Conjectures.TriangleLogSaving.Oz03.OBase

namespace Z3
open Finset OV03 PairErasure OW02 OZ01
open scoped Classical
noncomputable section

def cleared := (range 3).biUnion fun b =>
  ((OZ03Ext.pool b).filter fun k => OZ03Ext.failMask b k = 0).image (OZ03Ext.pack b)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
lemma ready_survivor {H : Rows} (h : H ∈ survive) : H ∈ OZ03Ext.ready3 := by
  obtain ⟨hm,hl⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hm,?_⟩
  intro P hp
  obtain ⟨ph,p2⟩ := mem_powersetCard.mp hp
  have h3 := (mem_powersetCard.mp (mem_filter.mp hm).1).2
  obtain ⟨C,hc,np⟩ := exists_mem_notMem_of_card_lt_card (show P.card < H.card by omega)
  have sub : (M ∪ H).erase C ⊆ M ∪ P := by
    have eq : P = H.erase C :=
      eq_of_subset_of_card_le (subset_erase.mpr ⟨ph,np⟩) (by rw [card_erase_of_mem hc,h3,p2])
    rw [eq,erase_union_distrib]
    exact union_subset_union (erase_subset _ _) (Subset.refl _)
  have u : OZ03Ext.uniqueOn ((M ∪ H).erase C) := by
    by_contra nh
    have bad : C ∈ OZ03Ext.lost H := mem_filter.mpr ⟨mem_union_right _ hc,nh⟩
    rw [hl] at bad
    exact notMem_empty _ bad
  intro w v pw pv hs
  exact u w v pw pv (fun U hu => hs U (sub hu))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma old_blocks (H : Rows) : base4 H ⊆ OU02.quads (M ∪ H) := by
  intro Q hQ
  obtain ⟨P,hp,hq⟩ := mem_biUnion.mp hQ
  obtain ⟨sp,sub⟩ := mem_filter.mp hp
  have win : P ∈ wins := by
    rw [winners_exact,key_table.1]
    exact sp
  rw [← all_four win] at hq
  obtain ⟨card,p⟩ := mem_filter.mp hq
  obtain ⟨sm,sz⟩ := mem_powersetCard.mp card
  exact mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨sm.trans (union_subset_union (Subset.refl M) sub),sz⟩,p⟩

def domain := stars ∪ leftRows ∪ rightRows

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
private lemma check_five :
    (∀ Q ∈ all4 stars, Q ⊆ domain) ∧
    (∀ Q ∈ domain.powersetCard 5, (∀ U ∈ Q, Q.erase U ∈ all4 stars) → Q ∈ extra5) ∧
    extra5.card = 6 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma five_count (up : OU02.quads (M ∪ stars) ⊆ all4 stars)
    (lo : extra5 ⊆ five) : five.card = 6 := by
  have rev : five ⊆ extra5 := by
    intro Q h
    obtain ⟨size,m,pos,zero⟩ := mem_filter.mp h
    obtain ⟨sub,num⟩ := mem_powersetCard.mp size
    have step (U : Finset ℕ) (hU : U ∈ Q) : Q.erase U ∈ all4 stars := by
      refine up (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans sub,?_⟩,
        m,pos,fun C hc => zero _ (mem_of_mem_erase hc)⟩)
      rw [card_erase_of_mem hU,num]
    have bound : Q ⊆ domain := by
      intro C hc
      obtain ⟨U,hU⟩ := card_pos.mp (show 0 < (Q.erase C).card by
        rw [card_erase_of_mem hc,num]; decide)
      obtain ⟨ne,mem⟩ := mem_erase.mp hU
      exact check_five.1 _ (step U mem) (mem_erase.mpr ⟨ne.symm,hc⟩)
    exact check_five.2.1 _ (mem_powersetCard.mpr ⟨bound,num⟩) step
  rw [Subset.antisymm rev lo,check_five.2.2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 65000000 in
lemma census :
    cleared.card = 84 ∧ (cleared.filter fun H => (all4 H).card = 6).card = 80 ∧
    (cleared.filter fun H => (all4 H).card = 9).card = 3 ∧
    (cleared.filter fun H => (all4 H).card = 23) = {stars} ∧ stars ∈ cleared := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
lemma zero_iff : ∀ b ∈ range 3, ∀ k ∈ OZ03Ext.pool b,
    (((range 181).filter fun e => (OZ03Ext.failMask b k).testBit e).image row = ∅ ↔
     OZ03Ext.failMask b k = 0) := by decide +kernel

end
end Z3

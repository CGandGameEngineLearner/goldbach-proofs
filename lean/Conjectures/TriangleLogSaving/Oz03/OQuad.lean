import Conjectures.TriangleLogSaving.Oz03.OBase
import Conjectures.TriangleLogSaving.Ow03.Free

/- Separate quartets using all three new cuts from those using at most two.
   The pair classification is Oz01.all_four and the necessary crossing
   conditions are Ow03.Free, both in goldbach-proofs under Apache-2.0. -/
namespace Z3
open Finset OV03 PairErasure OW02 OZ01
open scoped Classical

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem possible_old :
    ∀ b ∈ range 3, ∀ k ∈ OZ03Ext.pool b,
      let H := OZ03Ext.pack b k
      (∀ C ∈ H, ∀ E ∈ H, C ≠ E → cross C E = true) →
      ∀ i ∈ I, (∀ C ∈ H, joins C i = true) → row i ∈ adjRows H := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem used_all {H Q : Rows} (sub : H ⊆ OU02.fixes) (size : H.card = 3)
    (combo : H ∈ OZ03Ext.combos) (hq : Q ∈ OU02.quads (M ∪ H)) (used : H ⊆ Q) :
    Q ∈ extra4 H := by
  obtain ⟨hs,m,hm,hz⟩ := mem_filter.mp hq
  obtain ⟨sQ,cQ⟩ := mem_powersetCard.mp hs
  have z : ∀ U ∈ Q, obs U m = 0 := hz
  have one : (Q \ H).card = 1 := by rw [card_sdiff_of_subset used,cQ,size]
  obtain ⟨U,hU⟩ := card_eq_one.mp one
  have mem : U ∈ Q \ H := by rw [hU]; exact mem_singleton_self _
  obtain ⟨uq,out⟩ := mem_sdiff.mp mem
  have old := (mem_union.mp (sQ uq)).resolve_right out
  obtain ⟨i,hi,rfl⟩ := mem_image.mp old
  have adj : row i ∈ adjRows H := by
    obtain ⟨b,hb,im⟩ := mem_biUnion.mp combo
    obtain ⟨k,hk,rfl⟩ := mem_image.mp im
    refine possible_old b hb k hk ?_ i hi ?_
    · intro C hc E he ne
      exact OW03.new_cross (sub hc) (sub he) ne hm (z C (used hc)) (z E (used he))
    · intro C hc
      exact OW03.old_cross (sub hc) hi hm (z C (used hc)) (z _ uq)
  refine mem_image.mpr ⟨row i,adj,?_⟩
  have all := sdiff_union_of_subset used
  rw [hU,singleton_union] at all
  exact all

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem used_pair {H Q : Rows} (sub : H ⊆ OU02.fixes) (size : H.card = 3)
    (unique : ∀ P ∈ H.powersetCard 2, OW02.unique P)
    (hq : Q ∈ OU02.quads (M ∪ H)) (miss : ¬ H ⊆ Q) : Q ∈ base4 H := by
  obtain ⟨X,hx,nx⟩ := not_subset.mp miss
  let P := H.erase X
  have pp : P ∈ H.powersetCard 2 := by
    refine mem_powersetCard.mpr ⟨erase_subset _ _,?_⟩
    change (H.erase X).card = 2
    rw [card_erase_of_mem hx,size]
  have inP : Q ∈ OU02.quads (M ∪ P) := by
    obtain ⟨hs,w⟩ := mem_filter.mp hq
    obtain ⟨sQ,cQ⟩ := mem_powersetCard.mp hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,cQ⟩,w⟩
    intro Y hy
    rcases mem_union.mp (sQ hy) with old | fresh
    · exact mem_union_left _ old
    · exact mem_union_right _ (mem_erase.mpr ⟨fun e => nx (e ▸ hy),fresh⟩)
  have win : P ∈ wins := by
    have small : P ∈ OW02.sols := mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp pp).1.trans sub,(mem_powersetCard.mp pp).2⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨small,unique _ pp⟩,
      (show (OU02.quads (M ∪ P)).Nonempty from ⟨Q,inP⟩).ne_empty⟩
  have spec : P ∈ specials := by
    rw [winners_exact,key_table.1] at win
    exact win
  rw [all_four win] at inP
  exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨spec,(mem_powersetCard.mp pp).1⟩,inP⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem upper {H : Rows} (h : H ∈ OZ03Ext.ready3) (combo : H ∈ OZ03Ext.combos) :
    OU02.quads (M ∪ H) ⊆ all4 H := by
  obtain ⟨mixed,unique⟩ := mem_filter.mp h
  obtain ⟨sub,size⟩ := mem_powersetCard.mp (mem_filter.mp mixed).1
  intro Q hq
  by_cases used : H ⊆ Q
  · exact mem_union_right _ (used_all sub size combo hq used)
  · exact mem_union_left _ (used_pair sub size unique hq used)

end Z3

import Conjectures.TriangleLogSaving.Oz03.ZBase
import Conjectures.TriangleLogSaving.Oz03.ZMasks

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

namespace OZ03Ext
open OV03 OW02 PairErasure Finset
open scoped Classical

/- Erasing a new row leaves a pair certified by the defining condition
   of ready3. Hence a failed erasure must belong to the original table. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem old_only {H : Rows} (h : H ∈ ready3) : lost H ⊆ M := by
  obtain ⟨hm,recover⟩ := mem_filter.mp h
  have sz : H.card = 3 := (mem_powersetCard.mp (mem_filter.mp hm).1).2
  intro C hc
  obtain ⟨member,fail⟩ := mem_filter.mp hc
  by_contra absent
  have fresh := (mem_union.mp member).resolve_left absent
  have pairIn : H.erase C ∈ H.powersetCard 2 := by
    refine mem_powersetCard.mpr ⟨erase_subset _ _,?_⟩
    rw [card_erase_of_mem fresh,sz]
  have eq : (M ∪ H).erase C = M ∪ H.erase C := by
    rw [erase_union_distrib,erase_eq_of_notMem absent]
  apply fail
  rw [eq]
  exact recover _ pairIn

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem loss (hre : ready3 = combos)
    (lo : ∀ {b k e : ℕ}, b < 3 → k ∈ pool b → e < 181 →
      (failMask b k).testBit e = true → row e ∈ lost (pack b k))
    (hi : ∀ b < 3, ∀ k ∈ pool b, ∀ e < 181, (failMask b k).testBit e = false →
      uniqueOn ((M ∪ pack b k).erase (row e))) :
    ∀ b < 3, ∀ k ∈ pool b, lost (pack b k) =
      ((range 181).filter fun e => (failMask b k).testBit e).image row := by
  intro b hb k hk
  have hr : pack b k ∈ ready3 := by
    rw [hre]
    exact mem_biUnion.mpr ⟨b,mem_range.mpr hb,mem_image_of_mem _ hk⟩
  ext C
  constructor
  · intro hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp (old_only hr hc)
    have bound : e < 181 := mem_range.mp he
    refine mem_image.mpr ⟨e,mem_filter.mpr ⟨he,?_⟩,rfl⟩
    cases flag : (failMask b k).testBit e with
    | true => rfl
    | false => exact ((mem_filter.mp hc).2 (hi b hb k hk e bound flag)).elim
  · intro hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    obtain ⟨bound,flag⟩ := mem_filter.mp he
    exact lo hb hk (mem_range.mp bound) flag

end OZ03Ext

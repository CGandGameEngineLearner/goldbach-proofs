import Mathlib
import Conjectures.TriangleLogSaving.Os04.Combine
import Conjectures.TriangleLogSaving.Os04.Enough
import Conjectures.TriangleLogSaving.Os04.Need

namespace F
open Finset
open scoped Classical

theorem quads_mono {U V : Finset (Finset ℕ)} (h : U ⊆ V) :
    quads U ⊆ quads V := by
  intro t ht
  obtain ⟨hs,hp⟩ := mem_filter.mp ht
  obtain ⟨hw,hk⟩ := mem_powersetCard.mp hs
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hw.trans h,hk⟩,hp⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem unavoidable (H : Finset (Finset ℕ)) (hh : ten H) (hf : fullRank (B ∪ H)) :
    4 ≤ (quads (B ∪ H)).card := by
  have v : detects := by
    intro C i hc
    exact live_axis hc
  have f := full_active hf
  have u := upper_rows v H hh
  have eq := le_antisymm u.1 (live_min f)
  obtain ⟨k,hk,hk'⟩ := mem_image.mp (u.2 eq)
  have hs : couple k ⊆ H := hk'.symm ▸ (show act H ⊆ H from filter_subset _ _)
  rw [← hk'] at f
  exact (four_needed k hk f).trans (card_le_card (quads_mono (union_subset_union (Subset.refl _) hs)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem result : (∃ H, ten H ∧ fullRank (B ∪ H) ∧ (quads (B ∪ H)).card = 4) ∧
    ∀ H, ten H → fullRank (B ∪ H) → 4 ≤ (quads (B ∪ H)).card := by
  have hk : 5 < 12 := by decide
  have hs := sample_sub hk
  have ten5 : ten (sample 5) :=
    ⟨hs,(sample_checked 5 (List.mem_range.mpr hk)).1,sep_sample _ hk hs⟩
  have rank : fullRank (B ∪ sample 5) := by
    have f := (Probe.rank_sample 5 (mem_range.mpr hk)).mpr (by decide +kernel)
    intro d h
    apply f d
    intro C hc
    exact h _ (union_subset_union (Subset.refl B) (couple_sub 5) hc)
  exact ⟨⟨sample 5,ten5,rank,le_antisymm four_suffice (unavoidable _ ten5 rank)⟩,unavoidable⟩
end F

import Mathlib
import Conjectures.TriangleLogSaving.Os03.MapBack
import Conjectures.TriangleLogSaving.Os03.MaskCover
import Conjectures.TriangleLogSaving.Os03.Tested
import Conjectures.TriangleLogSaving.Os03.Upper

namespace F
open Finset
open scoped Classical

def detects := ∀ {C : Finset ℕ} {i : ℕ}, Axis C i → (live C ↔ alive i = true)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem active_image (r : detects) {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
    (ha : Encodes H a) : (act H).image a = (H.image a).filter fun i => alive i = true := by
  rw [filter_image]
  apply congrArg (Finset.image a)
  ext C
  simp only [act,mem_filter]
  exact and_congr_right fun h => r (ha.2 C h)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem upper_rows (r : detects) (H : Finset (Finset ℕ)) (h : ten H) :
    (act H).card ≤ 2 ∧ ((act H).card = 2 → act H ∈ book) := by
  obtain ⟨hs,hc,hp⟩ := h
  obtain ⟨a,ha⟩ := encode hs
  have hJ : (H.image a).card = 10 := (card_image_of_injOn ha.1).trans hc
  have b : ∀ j ∈ H.image a, j < 4777 := by
    intro j hj
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hj
    exact (ha.2 C hC).1
  have main := max_live hJ b (Request.coverage hp ha)
  have ss : act H ⊆ H := filter_subset _ _
  have ca : ((act H).image a).card = (act H).card := by
    apply card_image_of_injOn
    intro C hc U hu e
    exact ha.1 (ss hc) (ss hu) e
  rw [← active_image r ha,ca] at main
  exact ⟨main.1,fun he => choices_ok hs ha ss (main.2 he)⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem sample_act (r : detects) {k : ℕ} (hk : k < 12) : act (sample k) = couple k := by
  have q (j : ℕ) (hj : j < 10) : live (showrow k j) ↔ j < 2 := by
    have v := (sample_checked k (List.mem_range.mpr hk)).2.2 j (List.mem_range.mpr hj)
    exact (r v.1).trans v.2
  ext C
  constructor
  · intro h
    obtain ⟨hs,hl⟩ := mem_filter.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
    exact mem_image_of_mem _ (mem_range.mpr ((q _ (mem_range.mp hj)).mp hl))
  intro h
  refine mem_filter.mpr ⟨couple_sub k h,?_⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact (q j (by have := mem_range.mp hj; omega)).mpr (mem_range.mp hj)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem all_pairs (r : detects) : P = book := by
  ext A
  constructor
  · intro h
    obtain ⟨hp,H,hh,rfl⟩ := mem_filter.mp h
    exact (upper_rows r H hh).2 (mem_powersetCard.mp hp).2
  intro h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  have hk := mem_range.mp hk
  have he := sample_sub hk
  have u := sample_checked k (List.mem_range.mpr hk)
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(couple_sub k).trans he,u.2.1⟩,sample k,
    ⟨he,u.1,sep_sample k hk he⟩,sample_act r hk⟩
end F

import Conjectures.TriangleLogSaving.Ov03.Old
import Conjectures.TriangleLogSaving.Ov03.ExactLists

namespace OV03
open PairErasure Finset OV01
open scoped Classical

def common := shared.toFinset.image three

set_option maxRecDepth 8192 in
theorem common_size : common.card = 30 := by
  have nd : shared.Nodup := nd₃.filter _
  have inj : Set.InjOn three (↑shared.toFinset : Set (ℕ × ℕ × ℕ)) := by
    apply faithful3.mono
    intro t ht
    exact List.mem_toFinset.mpr (mem_t.mp (List.mem_filter.mp (List.mem_toFinset.mp ht)).1)
  rw [common,card_image_iff.mpr inj,List.toFinset_card_of_nodup nd,shared_size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem old_modes (detected : ∀ C ∈ OU02.fixes, ∀ t ∈ rest, minor C t.1 t.2.1 t.2.2 ≠ 0)
    {C : Finset ℕ} (hc : C ∈ OU02.fixes) {F : Rows} :
    F ∈ modes C ∧ F ⊆ M ↔ F ∈ common := by
  constructor
  · rintro ⟨hf,hs⟩
    obtain ⟨t,ht,hz,rfl⟩ := old_only hc hf hs
    have inside := mem_t.mpr ht
    have ok : isCore t = true := by
      by_contra hn
      have neg : (!isCore t) = true := by
        cases e : isCore t with
        | false => rfl
        | true => exact (hn e).elim
      exact detected C hc t (List.mem_filter.mpr ⟨inside,neg⟩) hz
    exact mem_image.mpr ⟨t,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨inside,ok⟩),rfl⟩
  · intro hf
    obtain ⟨⟨i,j,k⟩,mem,rfl⟩ := mem_image.mp hf
    obtain ⟨ht,hbits⟩ := List.mem_filter.mp (List.mem_toFinset.mp mem)
    have h := mem_t.mp ht
    have cert : certified i j k := count3.2 _ h
    obtain ⟨hi,hj,hk,_⟩ := mem3.mp h
    simp only [isCore,Bool.and_eq_true] at hbits
    exact ⟨old_gives hc h cert (mem_filter.mpr ⟨hi,hbits.1.1⟩)
      (mem_filter.mpr ⟨hj,hbits.1.2⟩) (mem_filter.mpr ⟨hk,hbits.2⟩),(gives3 h cert).1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem eq_core (detected : ∀ C ∈ OU02.fixes, ∀ t ∈ rest, minor C t.1 t.2.1 t.2.2 ≠ 0) :
    core = common := by
  have hw := fix_mem (show 0 ∈ range 42 by decide)
  ext F
  rw [core,mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,n⟩,hall⟩
    apply (old_modes detected hw).mp
    refine ⟨?_,hs⟩
    rw [modes,mem_filter,mem_powersetCard]
    exact ⟨⟨Subset.trans hs (subset_insert _ _),n⟩,hall _ hw⟩
  · intro hf
    obtain ⟨h,sub⟩ := (old_modes detected hw).mpr hf
    rw [modes,mem_filter,mem_powersetCard] at h
    refine ⟨⟨sub,h.1.2⟩,?_⟩
    intro C hc
    have m := ((old_modes detected hc).mpr hf).1
    rw [modes,mem_filter] at m
    exact m.2

end OV03

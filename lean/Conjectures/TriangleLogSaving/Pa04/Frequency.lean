import Conjectures.TriangleLogSaving.Pa04.Cast
import Conjectures.TriangleLogSaving.Pa04.Plans
import Conjectures.TriangleLogSaving.Pa04.Exceptional

namespace PA4
open Finset OV03

theorem dim_at {b : ℕ} (hb : b ∈ range 42) : dims (OU02.winner b) = goal b := by
  apply le_antisymm _ (lower_at hb fun _ h => parts_has hb h)
  by_cases e : b = 2
  · subst b
    exact exceptional
  rw [goal,ite_eq_right e]
  exact upper_fix hb

-- Label the fixes as in OV03.Result, counting dimensions in place of modes.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem num_eq (k : ℕ) : num k = tally k := by
  have inj : Set.InjOn OU02.winner (↑(range 42) : Set ℕ) := by
    apply card_image_iff.mp
    exact OU02.census.1.trans (card_range 42).symm
  have he : (OU02.fixes.filter fun C => dims C = k) =
      ((range 42).filter fun b => goal b = k).image OU02.winner := by
    ext C
    rw [mem_filter, fix_eq, OU02.winners,mem_image,mem_image]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,e⟩
      exact ⟨b,mem_filter.mpr ⟨hb,(dim_at hb).symm.trans e⟩,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨hbc,hbe⟩ := mem_filter.mp hb
      exact ⟨⟨b,hbc,rfl⟩,(dim_at hbc).trans hbe⟩
  unfold num tally
  rw [he,card_image_of_injOn (inj.mono (show _ ⊆ (↑(range 42) : Set ℕ) from
    fun _ h => (mem_filter.mp h).1))]

end PA4

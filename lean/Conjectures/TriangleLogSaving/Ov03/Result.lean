import Conjectures.TriangleLogSaving.Ov03.Frequencies
import Conjectures.TriangleLogSaving.Ov03.Detected

namespace OV03
open PairErasure Finset
open scoped Classical

/- A three-element support either avoids the added row, and hence
   belongs to the common core, or consists of that row and a pair
   from the intact table. The two types can never coincide. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem size_at {b : ℕ} (hb : b ∈ range 42) :
    (modes (OU02.winner b)).card = 30 + extraCount b := by
  let U := OU02.winner b
  have hu : U ∈ OU02.fixes := fix_mem hb
  have ha := inspected_all hb
  have classify := fun {F : Rows} => @new_modes U hu ha.2 F
  have same : modes U = common ∪ additions U := by
    ext F
    rw [mem_union,← old_modes detected hu,← classify]
    constructor
    · intro hf
      by_cases h : U ∈ F
      · exact Or.inr ⟨hf,h⟩
      · refine Or.inl ⟨hf,?_⟩
        have sub := (mem_powersetCard.mp (mem_filter.mp hf).1).1
        intro C hc
        exact (mem_insert.mp (sub hc)).resolve_left (fun e => h (e ▸ hc))
    · exact fun h => h.elim And.left And.left
  have dis : Disjoint common (additions U) := by
    apply disjoint_left.mpr
    intro F h₁ h₂
    exact fix_out hu (((old_modes detected hu).mpr h₁).2 ((classify.mpr h₂).2))
  change (modes U).card = _
  rw [same,card_union_of_disjoint dis,common_size,fresh_size hu,ha.1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem hist_eq (n : ℕ) : hist n = frequency n := by
  have inj : Set.InjOn OU02.winner (↑(range 42) : Set ℕ) := by
    apply card_image_iff.mp
    exact OU02.census.1.trans (card_range 42).symm
  have he : (OU02.fixes.filter fun C => (modes C).card = n) =
      ((range 42).filter fun b => 30 + extraCount b = n).image OU02.winner := by
    ext C
    rw [mem_filter, fix_eq, OU02.winners,mem_image,mem_image]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,e⟩
      exact ⟨b,mem_filter.mpr ⟨hb,(size_at hb).symm.trans e⟩,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨hbc,he⟩ := mem_filter.mp hb
      exact ⟨⟨b,hbc,rfl⟩,(size_at hbc).trans he⟩
  unfold hist frequency
  rw [he,card_image_of_injOn (inj.mono (show _ ⊆ (↑(range 42) : Set ℕ) from
    fun _ h => (mem_filter.mp h).1))]

theorem answer : core.card = 30 ∧ (∀ C ∈ OU02.fixes, ∀ F ∈ modes C, F ⊆ M → F ∈ core) ∧
    hist 30 = 8 ∧ hist 31 = 17 ∧ hist 32 = 17 := by
  rw [eq_core detected, hist_eq, hist_eq, hist_eq]
  exact ⟨common_size,fun _ hc _ hf hs => (old_modes detected hc).mp ⟨hf,hs⟩,frequency_table⟩

end OV03

import Conjectures.TriangleLogSaving.Ox04.Upper
import Conjectures.TriangleLogSaving.Ox04.Sep
namespace OX4
open F Finset
open scoped Classical

lemma stage_lt {k : ℕ} (hk : k ∈ stages) : k < 12 := by
  have h : stages ⊆ range 12 := by decide
  exact mem_range.mp (h hk)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
lemma lower {k : ℕ} {q : State} (hk : k ∈ stages) (hq : q ∈ stocks) :
    (couple k ∪ dry q) ∈ family ∧ act (couple k ∪ dry q) = couple k ∧
    (couple k ∪ dry q) \ act (couple k ∪ dry q) = dry q := by
  have lt := stage_lt hk
  have v : detects := by intro C i h; exact live_axis h
  have hl {U : Finset ℕ} (hu : U ∈ couple k) : live U := by
    rw [← sample_act v lt] at hu
    exact (mem_filter.mp hu).2
  have hn {U : Finset ℕ} (hu : U ∈ dry q) : ¬ live U := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact tile_inert (ids_sub hq hi)
  have disj : Disjoint (couple k) (dry q) := disjoint_left.mpr fun _ ha hb => hn hb (hl ha)
  have sub : couple k ∪ dry q ⊆ E := by
    refine union_subset (Subset.trans (couple_sub k) (sample_sub lt)) ?_
    intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact tile_E _ (ids_sub hq hi)
  have hd : Disjoint B (couple k ∪ dry q) :=
    disjoint_left.mpr fun _ ha hb => (mem_filter.mp (sub hb)).2.1.2.1 ha
  have countH : (couple k ∪ dry q).card = 10 := by
    rw [card_union_of_disjoint disj,(sample_checked k (List.mem_range.mpr lt)).2.1,dry_card hq]
  have ht : ten (couple k ∪ dry q) := ⟨sub,countH,separated hk hq hd⟩
  have full : fullRank (B ∪ (couple k ∪ dry q)) := by
    have f := (Probe.rank_sample k (mem_range.mpr lt)).mpr ((stage_ok k (mem_range.mpr lt)).mp hk)
    intro d h
    apply f d
    intro U hu
    exact h _ (union_subset_union (Subset.refl B) (show couple k ⊆ couple k ∪ dry q from
      fun _ hx => mem_union_left _ hx) hu)
  have active : act (couple k ∪ dry q) = couple k := by
    ext U
    rw [act,mem_filter,mem_union]
    constructor
    · rintro ⟨ha|ha,h⟩
      · exact ha
      · exact (hn ha h).elim
    · exact fun h => ⟨Or.inl h,hl h⟩
  refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,countH⟩,ht,full⟩,active,?_⟩
  rw [active]
  ext U
  rw [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,fun m => hn h (hl m)⟩⟩

end OX4

import Mathlib

namespace RankDescent

open Finset Submodule

variable {ι E : Type} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- The occupied projective lines, recorded as sets of indices. Images remove
duplicates arising from different pairs determining the same line. -/
noncomputable def lines (S : Finset ι) (v : ι → E) : Finset (Finset ι) := by
  classical
  exact S.offDiag.image fun p => S.filter fun k =>
    v k ∈ span ℝ ({v p.1, v p.2} : Set E)

private theorem line_endpoints {S : Finset ι} {v : ι → E} {L : Finset ι}
    (hL : L ∈ lines S v) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ∀ k, k ∈ L ↔ k ∈ S ∧ v k ∈ span ℝ ({v a, v b} : Set E) := by
  classical
  unfold lines at hL
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hL
  obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp hab
  exact ⟨a, ha, b, hb, hne, fun _ => mem_filter⟩

theorem line_subset {S : Finset ι} {v : ι → E} {L : Finset ι}
    (hL : L ∈ lines S v) : L ⊆ S := by
  obtain ⟨_, _, _, _, _, h⟩ := line_endpoints hL
  exact fun _ hk => ((h _).mp hk).1

theorem line_two {S : Finset ι} {v : ι → E} {L : Finset ι}
    (hL : L ∈ lines S v) : 2 ≤ L.card := by
  obtain ⟨a, ha, b, hb, hne, h⟩ := line_endpoints hL
  exact one_lt_card_iff.mpr ⟨a, b, (h a).mpr ⟨ha, subset_span (by simp)⟩,
    (h b).mpr ⟨hb, subset_span (by simp)⟩, hne⟩

private theorem pair_rank_le_two (x y : E) :
    Module.finrank ℝ (span ℝ ({x, y} : Set E)) ≤ 2 := by
  classical
  refine (finrank_span_le_card _).trans ?_
  have he : ({x, y} : Set E).toFinset = ({x, y} : Finset E) := by ext; simp
  rw [he]
  simpa using Finset.card_insert_le x ({y} : Finset E)

variable [FiniteDimensional ℝ E]

theorem line_plane {S : Finset ι} {v : ι → E} {L : Finset ι}
    (hL : L ∈ lines S v) :
    Module.finrank ℝ (span ℝ (v '' (L : Set ι))) ≤ 2 := by
  obtain ⟨a, _, b, _, _, h⟩ := line_endpoints hL
  refine le_trans (Submodule.finrank_mono ?_) (pair_rank_le_two (v a) (v b))
  exact span_le.mpr (Set.image_subset_iff.mpr (fun k hk => ((h k).mp hk).2))

/-- Under the simple projective configuration hypotheses, any two distinct
indices on the line recover its entire incidence set. -/
theorem line_iff {S : Finset ι} {v : ι → E}
    (hv : ∀ i ∈ S, v i ≠ 0)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v j ∉ ℝ ∙ v i)
    {L : Finset ι} {i j : ι} (hL : L ∈ lines S v)
    (hi : i ∈ L) (hj : j ∈ L) (hne : i ≠ j) (k : ι) :
    k ∈ L ↔ k ∈ S ∧ v k ∈ span ℝ ({v i, v j} : Set E) := by
  obtain ⟨a, _, b, _, _, h⟩ := line_endpoints hL
  obtain ⟨hiS, hiP⟩ := (h i).mp hi
  obtain ⟨hjS, hjP⟩ := (h j).mp hj
  have hlt : ℝ ∙ v i < span ℝ ({v i, v j} : Set E) := by
    refine lt_of_le_not_ge ((span_singleton_le_iff_mem _ _).2 (subset_span (by simp))) ?_
    exact fun hle => hp i hiS j hjS hne (hle (subset_span (by simp)))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton (hv i hiS)] at hr
  have heq : span ℝ ({v i, v j} : Set E) = span ℝ ({v a, v b} : Set E) :=
    Submodule.eq_of_le_of_finrank_le (span_le.mpr (Set.pair_subset_iff.mpr ⟨hiP, hjP⟩))
      ((pair_rank_le_two (v a) (v b)).trans hr)
  rw [heq]
  exact h k

theorem line_unique {S : Finset ι} {v : ι → E}
    (hv : ∀ i ∈ S, v i ≠ 0)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v j ∉ ℝ ∙ v i)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    ∃! L, L ∈ lines S v ∧ i ∈ L ∧ j ∈ L := by
  classical
  refine ⟨S.filter (fun k => v k ∈ span ℝ ({v i, v j} : Set E)), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact mem_image.mpr ⟨(i, j), mem_offDiag.mpr ⟨hi, hj, hne⟩, rfl⟩
  · exact mem_filter.mpr ⟨hi, subset_span (by simp)⟩
  · exact mem_filter.mpr ⟨hj, subset_span (by simp)⟩
  · rintro L ⟨hL, hiL, hjL⟩
    ext k
    rw [mem_filter]
    exact line_iff hv hp hL hiL hjL hne k

end RankDescent

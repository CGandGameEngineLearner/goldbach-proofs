import Conjectures.TriangleLogSaving.Ow04.MatchTable
import Conjectures.TriangleLogSaving.Ow04.ChainGale
import Conjectures.TriangleLogSaving.Ow04.ChainValid
import Conjectures.TriangleLogSaving.Ow04.ChainChecked
import Conjectures.TriangleLogSaving.Ow04.Large
import Conjectures.TriangleLogSaving.Ow04.Pairs

namespace OWFixed
open Finset

/- A single certified repair gives full rank even after two row losses.
   Restrict to that smaller system to establish injectivity here. -/
theorem full_rank {d : ℕ → ℝ} (h : ∀ i ∈ I, lin d i = 0) : ∀ x ∈ D, d x = 0 := by
  classical
  let A : Finset ℕ := {20,29,31}
  let B : Finset ℕ := {12,142}
  have hA : A ∈ OWBridge.three := by exact mem_insert_self ..
  have hB : B ∈ OU02.M₀ := mem_union_right _ (mem_insert_self ..)
  have hfix := (mem_filter.mp (OWBridge.winners hA)).2.2.2.2.2
  have hp : ({A,B} : Finset (Finset ℕ)) ∈ (insert A OU02.M₀).powersetCard 2 := by
    refine mem_powersetCard.mpr ⟨insert_subset (mem_insert_self ..)
      (singleton_subset_iff.mpr (mem_insert_of_mem hB)), ?_⟩
    exact card_pair (by decide : A ≠ B)
  apply hfix _ hp d
  intro U hu
  have hm : U ∈ OU02.M₀ ∪ OWBridge.three := by
    rcases mem_insert.mp (mem_sdiff.mp hu).1 with rfl | hm
    · exact mem_union_right _ hA
    · exact mem_union_left _ hm
  rw [OWBridge.table_eq] at hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  exact h i hi

/- A disjoint pair forces zero total and at least two distinct support
   points. Otherwise one of the certified chains covers all active rows. -/
theorem robust : Robust := by
  apply robust_of_scene
  intro e he m d h
  by_cases hit : ∀ i ∈ active e d, ∀ j ∈ active e d, ¬ Disjoint (row i) (row j)
  · obtain ⟨k,hk,hsub⟩ := Meet.cover_index (active e d) (fun _ hi => active_label hi) hit
    obtain ⟨valid,inc⟩ := Meet.valid_frame k hk
    exact full_rank (Gale.projected he h (hsub.trans inc) valid (Meet.checked k hk))
  push Not at hit
  obtain ⟨p,hp,q,hq,hd⟩ := hit
  have hz := sum_zero he h hp hq hd
  obtain ⟨x,hx⟩ := h.hits hp hz
  obtain ⟨y,hy⟩ := h.hits hq hz
  have hne : x ≠ y := by
    rintro rfl
    exact disjoint_left.mp hd (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have lo : 2 ≤ (support d).card := by
    rw [← card_pair hne]
    exact card_le_card (insert_subset (mem_inter.mp hx).1
      (singleton_subset_iff.mpr (mem_inter.mp hy).1))
  rcases lo.eq_or_lt with htwo|hmore
  · exact (no_two he h hp hq hd hz htwo.symm).elim
  exact (large_impossible he h hp hq hd hz hmore).elim

end OWFixed

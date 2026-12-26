import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Lines

namespace RankDescent

open Finset Submodule

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Members of the target set lying in the image of the plane spanned by `L`. -/
noncomputable def slice (B : Finset F) (f : E →ₗ[ℝ] F) (L : Finset E) : Finset F := by
  classical
  exact B.filter fun y => y ∈ span ℝ (f '' (L : Set E))

@[simp] theorem mem_slice {B : Finset F} {f : E →ₗ[ℝ] F} {L : Finset E} {y : F} :
    y ∈ slice B f L ↔ y ∈ B ∧ y ∈ span ℝ (f '' (L : Set E)) := by
  classical
  exact mem_filter

theorem slice_cover {B : Finset F} {f : E →ₗ[ℝ] F} {L : Finset E} {j a : E}
    (hj : j ∈ L) (ha : a ∈ ℝ ∙ j) (hB : f a ∈ B ∨ -f a ∈ B) :
    f a ∈ slice B f L ∨ -f a ∈ slice B f L := by
  have hm : f a ∈ span ℝ (f '' (L : Set E)) := by
    rw [← Submodule.map_span]
    exact mem_map_of_mem (((span_singleton_le_iff_mem j _).mpr (subset_span hj)) ha)
  exact hB.imp (fun h => mem_slice.mpr ⟨h, hm⟩) (fun h => mem_slice.mpr ⟨h, neg_mem hm⟩)

variable [FiniteDimensional ℝ E] [DecidableEq E]

/-- A line through the kernel direction projects onto the span of the image
of any of its other points. -/
private theorem slice_span {S L : Finset E} {f : E →ₗ[ℝ] F} {i j : E}
    (hv : ∀ a ∈ S, a ≠ 0) (hp : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → b ∉ ℝ ∙ a)
    (hfi : f i = 0) (hL : L ∈ lines S id) (hi : i ∈ L) (hj : j ∈ L) (hne : i ≠ j) :
    span ℝ (f '' (L : Set E)) = ℝ ∙ f j := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨k, hk, rfl⟩
    have hm : k ∈ span ℝ ({i, j} : Set E) :=
      ((line_iff hv hp hL hi hj hne k).mp hk).2
    obtain ⟨c, d, rfl⟩ := mem_span_pair.mp hm
    rw [map_add, map_smul, map_smul, hfi, smul_zero, zero_add]
    exact mem_span_singleton.mpr ⟨d, rfl⟩
  · exact (span_singleton_le_iff_mem _ _).mpr (subset_span ⟨j, hj, rfl⟩)

/-- Two distinct projective lines through the kernel direction have disjoint
slices in any target set avoiding zero. -/
theorem disjoint_slices (S : Finset E) (B : Finset F) (f : E →ₗ[ℝ] F) (i : E)
    (hi : i ∈ S) (hv : ∀ a ∈ S, a ≠ 0)
    (hp : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → b ∉ ℝ ∙ a)
    (hb : ∀ a ∈ B, a ≠ 0) (hf : LinearMap.ker f = ℝ ∙ i) :
    Set.PairwiseDisjoint (↑((lines S id).filter (fun L => i ∈ L)) : Set (Finset E))
      (slice B f) := by
  have hfi : f i = 0 := LinearMap.mem_ker.mp (by rw [hf]; exact subset_span (by simp))
  intro L hL M hM hne
  obtain ⟨hL, hiL⟩ := mem_filter.mp hL
  obtain ⟨hM, hiM⟩ := mem_filter.mp hM
  obtain ⟨j, hj⟩ := (erase_nonempty hiL).mpr (one_lt_card_iff_nontrivial.mp (line_two hL))
  obtain ⟨k, hk⟩ := (erase_nonempty hiM).mpr (one_lt_card_iff_nontrivial.mp (line_two hM))
  obtain ⟨hji, hjL⟩ := mem_erase.mp hj
  obtain ⟨hki, hkM⟩ := mem_erase.mp hk
  apply Finset.disjoint_left.mpr
  intro y hyL hyM
  obtain ⟨hyB, hyj⟩ := mem_slice.mp hyL
  have hyk := (mem_slice.mp hyM).2
  rw [slice_span hv hp hfi hL hiL hjL hji.symm] at hyj
  rw [slice_span hv hp hfi hM hiM hkM hki.symm] at hyk
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hyj
  obtain ⟨d, hd⟩ := mem_span_singleton.mp hyk
  have hc0 : c ≠ 0 := fun h => hb y hyB (by rw [← hc, h, zero_smul])
  -- The two lifts of y differ by a multiple of i.
  have hker : c • j - d • k ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, hc, hd, sub_self]
  rw [hf] at hker
  obtain ⟨t, ht⟩ := mem_span_singleton.mp hker
  have hjP : j ∈ span ℝ ({i, k} : Set E) := by
    apply (Submodule.smul_mem_iff _ hc0).mp
    exact mem_span_pair.mpr ⟨t, d, by rw [ht, sub_add_cancel]⟩
  have hjS := line_subset hL hjL
  have hjM := (line_iff hv hp hM hiM hkM hki.symm j).mpr ⟨hjS, hjP⟩
  exact hne ((line_unique (v := id) hv hp hi hjS hji.symm).unique
    ⟨hL, hiL, hjL⟩ ⟨hM, hiM, hjM⟩)

end RankDescent

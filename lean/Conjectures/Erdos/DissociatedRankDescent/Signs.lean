import Mathlib

open Finset Submodule

namespace RankDescent

variable {E : Type} [AddCommGroup E]

/-- Choose a single representative of each nonzero sign class meeting A.
A fixed auxiliary order breaks ties when both signs occur. -/
theorem sign_reps (A : Finset E) (hn : ∀ i : E, i = -i → i = 0) :
    ∃ B ⊆ A, (∀ i ∈ B, i ≠ 0) ∧ (∀ i ∈ B, ∀ j ∈ B, i ≠ -j) ∧
      (∀ i ∈ A, i ≠ 0 → i ∈ B ∨ -i ∈ B) := by
  classical
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  let B := A.filter fun i => i ≠ 0 ∧ (-i ∉ A ∨ i < -i)
  refine ⟨B, filter_subset _ _, fun i hi => (mem_filter.mp hi).2.1, ?_, ?_⟩
  · rintro _ hi j hj rfl
    obtain ⟨hneg, _, hlt⟩ := mem_filter.mp hi
    obtain ⟨hj, _, hgt⟩ := mem_filter.mp hj
    rw [neg_neg] at hlt
    exact (hlt.resolve_left (not_not.mpr hj)).not_ge (hgt.resolve_left (not_not.mpr hneg)).le
  · intro i hi hi0
    by_cases hneg : -i ∈ A
    · rcases lt_or_gt_of_ne (fun he => hi0 (hn i he)) with h | h
      · exact Or.inl (mem_filter.mpr ⟨hi, hi0, Or.inr h⟩)
      · exact Or.inr (mem_filter.mpr
          ⟨hneg, neg_ne_zero.mpr hi0, Or.inr (by rwa [neg_neg])⟩)
    · exact Or.inl (mem_filter.mpr ⟨hi, hi0, Or.inl hneg⟩)

/-- Dropping zeros and replacing vectors by their negatives preserves spanning. -/
theorem sign_span [Module ℝ E] {A B : Finset E} (ht : span ℝ (A : Set E) = ⊤)
    (hc : ∀ i ∈ A, i ≠ 0 → i ∈ B ∨ -i ∈ B) :
    span ℝ (B : Set E) = ⊤ := by
  apply top_unique
  rw [← ht, span_le]
  intro i hi
  by_cases hi0 : i = 0
  · rw [hi0]
    exact zero_mem _
  rcases hc i hi hi0 with h | h
  · exact subset_span h
  · exact neg_mem_iff.mp (subset_span h)

/-- Distinct images that are also distinct up to sign require at least
one representative each in B. -/
theorem sign_fiber {V : Type} [AddCommGroup V] (B : Finset E) (C : Finset V)
    (f : V → E) (hc : ∀ a ∈ C, f a ∈ B ∨ -f a ∈ B)
    (hi : ∀ a ∈ C, ∀ b ∈ C, f a = f b → a = b)
    (hn : ∀ a ∈ C, ∀ b ∈ C, f a ≠ -f b) : C.card ≤ B.card := by
  classical
  let g (a : V) := if f a ∈ B then f a else -f a
  apply card_le_card_of_injOn g
  · intro a ha
    change (if f a ∈ B then f a else -f a) ∈ B
    split_ifs with h
    · exact h
    · exact (hc a ha).resolve_left h
  · intro a ha b hb he
    unfold g at he
    split_ifs at he
    · exact hi a ha b hb he
    · exact (hn a ha b hb he).elim
    · exact (hn b hb a ha he.symm).elim
    · exact hi a ha b hb (neg_injective he)

theorem no_fixed_neg [Module ℝ E] (i : E) (hi : i = -i) : i = 0 := by
  have h : (2 : ℝ) • i = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg]
    exact hi
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

end RankDescent

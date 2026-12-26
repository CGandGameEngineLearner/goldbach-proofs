import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Independent

open Finset Submodule

namespace RankDescent

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- All members of A on the line through i. -/
noncomputable def fiber (A : Finset E) (i : E) : Finset E := by
  classical
  exact A.filter fun a => a ∈ ℝ ∙ i

@[simp] theorem mem_fiber {A : Finset E} {i a : E} :
    a ∈ fiber A i ↔ a ∈ A ∧ a ∈ ℝ ∙ i := by
  classical
  exact mem_filter

/-- Choose one point on each occupied line, preserving the span and
recording the cardinality of each line as a weight. -/
theorem directions [DecidableEq E] (A : Finset E) (hv : ∀ i ∈ A, i ≠ 0) :
    ∃ S ⊆ A, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → j ∉ ℝ ∙ i) ∧
      span ℝ (id '' (S : Set E)) = span ℝ (A : Set E) ∧
      (∑ i ∈ S, (fiber A i).card) = A.card := by
  classical
  let P (x : E) := ℝ ∙ x
  have hex (L : Submodule ℝ E) (hL : L ∈ A.image P) :
      ∃ x ∈ A, P x = L := mem_image.mp hL
  choose! rep hr hrep using hex
  let g := rep ∘ P
  let S := A.image g
  have hmaps : Set.MapsTo g ↑A ↑S := fun _ hx => mem_image_of_mem g hx
  have hline (a : E) (ha : a ∈ A) : P (g a) = P a :=
    hrep _ (mem_image_of_mem P ha)
  have hS : S ⊆ A := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    exact hr _ (mem_image_of_mem P ha)
  have hfixed (i : E) (hi : i ∈ S) : g i = i := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    exact congrArg rep (hline a ha)
  have hkey (a : E) (ha : a ∈ A) (i : E) (hi : i ∈ S) : g a = i ↔ a ∈ ℝ ∙ i := by
    constructor
    · rintro rfl
      change a ∈ P (g a)
      rw [hline a ha]
      exact mem_span_singleton_self a
    · intro h
      have he : P a = P i := eq_of_le_of_finrank_eq
        ((span_singleton_le_iff_mem _ _).mpr h)
        ((finrank_span_singleton (hv a ha)).trans (finrank_span_singleton (hv i (hS hi))).symm)
      exact (congrArg rep he).trans (hfixed i hi)
  refine ⟨S, hS, ?_, ?_, ?_⟩
  · intro i hi j hj hne hjmem
    exact hne (((hkey j (hS hj) i hi).mpr hjmem).symm.trans (hfixed j hj))
  · rw [Set.image_id]
    refine le_antisymm (span_mono (coe_subset.mpr hS)) (span_le.mpr ?_)
    intro a ha
    have hga : g a ∈ S := hmaps ha
    have hle : ℝ ∙ g a ≤ span ℝ (S : Set E) :=
      (span_singleton_le_iff_mem _ _).mpr (subset_span hga)
    exact hle ((hkey a ha _ hga).mp rfl)
  · refine (sum_congr rfl ?_).trans (card_eq_sum_card_fiberwise hmaps).symm
    intro i hi
    congr 1
    ext a
    rw [mem_fiber, mem_filter]
    exact and_congr_right fun ha => (hkey a ha i hi).symm

private theorem ternary_power (j : ℕ) : 3 ^ (j + 1) ≤ 2 * (2 ^ j) ^ 2 + 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hpos : 0 < (2 ^ j) ^ 2 := by positivity
    rw [pow_succ 3 (j+1), pow_succ 2 j, mul_pow]
    omega

/-- The ternary bound controls each line weight by the square of
the gain associated with its dissociative dimension. -/
theorem fiber_small (A : Finset E) (hv : ∀ i ∈ A, i ≠ 0)
    (hp : ∀ i ∈ A, ∀ j ∈ A, i ≠ -j) {i : E} (hi : i ∈ A) :
    0 < dim (fiber A i) ∧ (fiber A i).card ≤ (2 ^ (dim (fiber A i) - 1)) ^ 2 := by
  have hsub : fiber A i ⊆ A := fun _ h => (mem_fiber.mp h).1
  have hdim := dim_pos (fiber A i)
    ⟨i, mem_fiber.mpr ⟨hi, mem_span_singleton_self i⟩, hv i hi⟩
  have ht := dim_ternary (fiber A i) (fun x hx => hv x (hsub hx))
    (fun x hx y hy => hp x (hsub hx) y (hsub hy))
  have hb := ternary_power (dim (fiber A i) - 1)
  rw [Nat.sub_add_cancel hdim] at hb
  exact ⟨hdim, by omega⟩

end RankDescent

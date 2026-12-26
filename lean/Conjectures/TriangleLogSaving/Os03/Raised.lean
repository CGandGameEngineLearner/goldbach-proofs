import Mathlib
import Conjectures.TriangleLogSaving.Os03.Gaps
import Conjectures.TriangleLogSaving.Os03.Guide

namespace F.Request
open Finset
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem requested {i : ℕ} (hi : i < needSize) : bad (wanted i) ∈ gaps := by
  have r : ∀ j ∈ List.range 27, wanted j < 784 := by decide +kernel
  rw [gaps_eq]
  exact mem_image_of_mem _ (mem_range.mpr (r _ (List.mem_range.mpr hi)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem scarce {H : Finset (Finset ℕ)} (h : sep (B ∪ H))
    {t : ℕ × ℕ × ℕ × ℕ} (ht : t ∈ gaps) : ∃ C ∈ H, hit C t := by
  obtain ⟨a,b⟩ := mem_filter.mp ht
  have hn : 2 ≤ count (B ∪ H) t := by
    by_cases e : t.1 = t.2.2.1
    · exact h.1 _ a e
    exact h.2 _ a e
  by_contra! he
  refine (not_lt_of_ge hn) (lt_of_le_of_lt (card_le_card ?_) b)
  intro C hC
  obtain ⟨hb|hh,ht⟩ := (show (C ∈ B ∨ C ∈ H) ∧ hit C t from by
    simpa only [mem_filter,mem_union] using hC)
  · exact mem_filter.mpr ⟨hb,ht⟩
  exact (he C hh ht).elim

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem flagged {C : Finset ℕ} {j : ℕ} (ha : Axis C j)
    {t : ℕ × ℕ × ℕ × ℕ} (ht : t ∈ gaps) (hc : hit C t) :
    check (extra j) t = true := by
  obtain ⟨x,y,z,w⟩ := t
  have ht' := (mem_filter.mp (mem_filter.mp ht).1).1
  simp only [mem_product] at ht'
  obtain ⟨hx,hy,hz,hw⟩ := ht'
  have diff (u v : Bool) : (u = true ↔ v ≠ true) → (u != v) = true := by
    cases u <;> cases v <;> decide
  have ds (u v : Bool) : (u ≠ true ↔ v = true) → (u != v) = true := by
    cases u <;> cases v <;> decide
  have se (u v : Bool) : (u = true ↔ v = true) → (u == v) = true := by
    cases u <;> cases v <;> decide
  simp only [check,Bool.and_eq_true]
  rcases ha.2 with rfl|rfl
  · simp only [hit,paint,mem_filter,hx,hy,hz,hw,true_and] at hc
    refine ⟨diff _ _ hc.1,?_⟩
    by_cases e : x = z
    · rw [ite_eq_left e] at hc ⊢
      exact diff _ _ hc.2
    rw [ite_eq_right e] at hc ⊢
    exact se _ _ hc.2
  simp only [hit,mem_sdiff,paint,mem_filter,hx,hy,hz,hw,true_and,not_not] at hc
  refine ⟨ds _ _ hc.1,?_⟩
  by_cases e : x = z
  · rw [ite_eq_left e] at hc ⊢
    exact ds _ _ hc.2
  rw [ite_eq_right e] at hc ⊢
  exact se _ _ (not_iff_not.mp hc.2)
end F.Request

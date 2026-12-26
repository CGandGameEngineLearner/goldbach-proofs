import Conjectures.TriangleLogSaving.Ot01.Choices
namespace OT01
open Finset

theorem ix_subset {n : ℕ} (hn : n ∈ budgets) : ix n ⊆ range 30 :=
  (by decide +kernel : ∀ m ∈ budgets, ix m ⊆ range 30) n hn

set_option maxRecDepth 8192 in
private lemma distinguished : ∀ i ∈ range 30, ∀ j ∈ range 30,
    mark (cand i) = mark (cand j) → i = j := by
  decide +kernel

theorem hinj {n : ℕ} (hn : n ∈ budgets) : Set.InjOn cand ↑(ix n) := by
  intro i hi j hj h
  exact distinguished i (ix_subset hn hi) j (ix_subset hn hj) (congrArg mark h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma distinct_old : ∀ i ∈ range 30, cand i ⊆ D ∧ (cand i).card ≤ 85 ∧
    ∀ j ∈ I \ L, mark (cand i) ≠ K.code false j := by
  decide +kernel

theorem basicH {n : ℕ} (hn : n ∈ budgets) : basic (H n) := by
  intro C hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨sub,sz,dis⟩ := distinct_old i (ix_subset hn hi)
  refine ⟨sub,?_,sz⟩
  intro h
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  apply dis j hj
  rw [← e,mark_row hj]

end OT01

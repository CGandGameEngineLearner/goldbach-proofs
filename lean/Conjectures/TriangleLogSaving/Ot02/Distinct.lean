import Conjectures.TriangleLogSaving.Ot02.Row
namespace OT02
open Finset

set_option maxRecDepth 8192 in
private lemma distinguished : ∀ n ∈ budgets, ∀ i ∈ ix n, ∀ j ∈ ix n,
    mark (cand i) = mark (cand j) → i = j := by
  decide +kernel

theorem hinj {n : ℕ} (hn : n ∈ budgets) : Set.InjOn cand ↑(ix n) := by
  intro i hi j hj h
  exact distinguished n hn i hi j hj (congrArg mark h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma distinct_old : ∀ i ∈ range 12, cand i ⊆ D ∧ (cand i).card ≤ 85 ∧
    ∀ j ∈ I \ L, mark (cand i) ≠ K.code false j := by
  decide +kernel

theorem ix_subset {n : ℕ} (hn : n ∈ budgets) : ix n ⊆ range 12 :=
  (by decide +kernel : ∀ m ∈ budgets, ix m ⊆ range 12) n hn

theorem basicH {n : ℕ} (hn : n ∈ budgets) : basic (H n) := by
  intro C hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨sub,sz,dis⟩ := distinct_old i (ix_subset hn hi)
  refine ⟨sub,?_,sz⟩
  intro h
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  apply dis j hj
  rw [← e,mark_row hj]

end OT02

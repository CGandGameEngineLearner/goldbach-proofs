import Conjectures.TriangleLogSaving.Ot01.Capacity
import Conjectures.TriangleLogSaving.Ot01.Distinct

namespace OT01
open Finset
open scoped Classical

/- Check the short index lists. For every possible erasure the surviving
   active list must contain two independent readings. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma index_check : ∀ n ∈ budgets,
    activeIx n ⊆ ix n ∧
    (∀ i ∈ ix n, total (cand i) ≠ 0 ↔ i ∈ activeIx n) ∧
    ∀ i ∈ ix n, ∃ j ∈ activeIx n, j ≠ i ∧
      ∃ k ∈ activeIx n, k ≠ i ∧ det (cand j) (cand k) ≠ 0 := by
  decide +kernel

lemma candidates {n : ℕ} (hn : n ∈ budgets) (v : valid (H n)) :
    act (H n) = A n ∧ ∀ C ∈ H n, full ((B ∪ H n).erase C) := by
  obtain ⟨sub,active,check⟩ := index_check n hn
  have mem {i : ℕ} (hi : i ∈ ix n) : cand i ∈ H n := mem_image_of_mem cand hi
  constructor
  · ext C
    rw [act,mem_filter]
    constructor
    · rintro ⟨hc,h⟩
      have ne := (live_iff (v C hc).1.1).mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      exact mem_image_of_mem cand ((active i hi).mp ne)
    · intro hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      have hm := mem (sub hi)
      exact ⟨hm,(live_iff (v _ hm).1.1).mpr ((active i (sub hi)).mpr hi)⟩
  intro C hc
  rw [erase_new v hc]
  apply (full_iff (X := (H n).erase C)
    (fun F hf => (v F (mem_erase.mp hf).2).1.1)).mpr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨j,hj,ji,k,hk,ki,detne⟩ := check i hi
  have keep (t : ℕ) (ht : t ∈ activeIx n) (ne : t ≠ i) :
      cand t ∈ (H n).erase (cand i) :=
    mem_erase.mpr ⟨fun eq => ne (hinj hn (sub ht) hi eq),mem (sub ht)⟩
  exact ⟨_,keep j hj ji,_,keep k hk ki,detne⟩

end OT01

import Conjectures.TriangleLogSaving.Ot02.Witness
import Conjectures.TriangleLogSaving.Ot02.Good
import Conjectures.TriangleLogSaving.Ot02.Discard

namespace OT02
open Finset
open scoped Classical

lemma free_one {M : Finset (Finset ℕ)} (f : free (B ∪ M))
    {C : Finset ℕ} (hc : C ∈ M) : free (insert C B) := by
  apply eq_empty_of_forall_notMem
  intro F hh
  obtain ⟨h,w⟩ := mem_filter.mp hh
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  have inc : insert C B ⊆ B ∪ M := by
    intro U hu
    exact (mem_insert.mp hu).elim (fun e => mem_union_right _ (e.symm ▸ hc))
      (mem_union_left _)
  have z : F ∈ quads (B ∪ M) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans inc,sz⟩,w⟩
  rw [show quads (B ∪ M) = ∅ from f] at z
  exact notMem_empty F z

variable (single : ∀ {C : Finset ℕ}, C ∈ E → allowed (mark C) (total C) = true)

include single in
theorem loss (H : Family) (v : valid H) (n : H.card ≤ 11) (s : both H) :
    ¬full ((B ∪ H).erase (r 27)) := by
  apply cannot v n s
  intro C hc
  obtain ⟨b,a⟩ := v C hc
  exact single (C := C) (mem_filter.mpr
    ⟨mem_powerset.mpr b.1,b,a,free_one s.1 hc⟩)

include single in
theorem result (separated : ∀ {n : ℕ}, n ∈ budgets → sep (B ∪ H n)) :
    (∃ X, eleven X) ∧ (∀ X, eleven X → ¬full ((B ∪ X).erase (r 27))) ∧
    sharp (fun X => valid X ∧ both X ∧ ∀ C ∈ B ∪ X, full ((B ∪ X).erase C)) 12 := by
  have a : 11 ∈ budgets := by decide
  have b : 12 ∈ budgets := by decide
  refine ⟨⟨H 11, size a, (good a).1, ⟨(good a).2, separated a⟩, eleven_rank⟩, ?_,
    ⟨H 12, ⟨(good b).1, ⟨(good b).2, separated b⟩, twelve_rank⟩, size b⟩, ?_⟩
  · rintro X ⟨n,v,h,_⟩
    exact loss single X v n.le h
  · rintro X ⟨v,h,w⟩
    by_contra! small
    have m : r 27 ∈ B := mem_image_of_mem _ (by decide : 27 ∈ I \ L)
    exact loss single X v (by omega) h (w _ (mem_union_left _ m))

end OT02

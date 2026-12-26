import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Single
import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Discard

namespace OT03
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

theorem refutation (H : Family) (v : valid H) (n : H.card = 12) (s : both H) :
    ¬double (B ∪ H) := by
  apply cannot v n s
  intro C hc
  obtain ⟨b,a⟩ := v C hc
  exact single (C := C) (mem_filter.mpr
    ⟨mem_powerset.mpr b.1,b,a,free_one s.1 hc⟩)

end OT03

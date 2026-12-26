import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.EndFacts

namespace OT03.Deduce
open Finset
open scoped Classical

theorem side_change {C : Finset ℕ} (m : ℕ → ℝ) (hm : lin (D \ C) m = 0) :
    lin C m = 0 := by
  have e : lin C m = -lin (D \ C) m := by
    unfold lin K.lin
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x hx
    by_cases u : x ∈ C <;> simp [hx, u]
  rw [e, hm, neg_zero]

theorem ok_change {C : Finset ℕ} (h : ok C) : ok (D \ C) := by
  intro W hW
  obtain ⟨hs,he,_⟩ := mem_filter.mp hW
  have sub := mem_powerset.mp hs
  have hw := h W hW
  have e : (D \ C) ∩ W = W \ (C ∩ W) := by
    ext x
    simp only [mem_inter, mem_sdiff]
    constructor
    · rintro ⟨⟨_,nc⟩,w⟩
      exact ⟨w,fun e => nc e.1⟩
    · rintro ⟨w,nc⟩
      exact ⟨⟨sub w,fun c => nc ⟨c,w⟩⟩,w⟩
  rw [e, card_sdiff_of_subset inter_subset_right]
  rw [Nat.even_iff] at he hw ⊢
  omega

end OT03.Deduce

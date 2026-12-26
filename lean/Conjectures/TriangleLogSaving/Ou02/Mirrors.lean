import Conjectures.TriangleLogSaving.Ou02.EndFacts

namespace OU02.Deduce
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

theorem obs_change {C : Finset ℕ} (hc : C ⊆ D)
    (obs : ∀ i : ℕ, i < 2 → ∑ x ∈ C, weight i x ≠ 0) :
    ∀ i : ℕ, i < 2 → ∑ x ∈ D \ C, weight i x ≠ 0 := by
  intro i hi hz
  have h := zeroes i hi
  rw [← sum_sdiff hc, hz, zero_add] at h
  exact obs i hi h

theorem not_change {C : Finset ℕ} (hc : C ⊆ D) (sz : C.card ≤ 85) :
    mark (D \ C) ∉ tops := by
  intro h
  have ht := tops_small (sdiff_subset (s := D) (t := C)) h
  rw [card_sdiff_of_subset hc, show D.card = 171 from card_range _] at ht
  omega

end OU02.Deduce

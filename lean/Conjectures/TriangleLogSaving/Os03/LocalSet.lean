import Mathlib
import Conjectures.TriangleLogSaving.Os03.Bound
import Conjectures.TriangleLogSaving.Os03.Join
import Conjectures.TriangleLogSaving.Os03.Label

namespace F
open Finset
open scoped Classical

theorem r_valid {V : Finset ℕ} (hv : V ∈ E) (hp : V.Nonempty) : Cert.Valid V := by
  obtain ⟨_,hs,hok,hq⟩ := mem_filter.mp hv
  obtain ⟨hD,ha,hc⟩ := hs
  have hh := flip_card hD
  refine ⟨hD,hok,ha,?_,(free_iff ⟨hD,ha,hc⟩).mp hq,hp,card_pos.mp (by omega)⟩
  intro he
  obtain ⟨i,hi,hi'⟩ := mem_image.mp he
  have ht := flip_bound i (List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hi).1))
  rw [← lawWt_eq] at ht
  change (r i).card ≤ 85 at ht
  rw [hi'] at ht
  omega

theorem listed (V : Finset ℕ) (hv : V ∈ E) : ∃ i, Axis V i := by
  by_cases hp : V.Nonempty
  · rcases Cert.complete (r_valid hv hp) with h|h
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      exact ⟨i,Nat.lt_succ_of_lt (mem_range.mp hi),Or.inl he.symm⟩
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      refine ⟨i,Nat.lt_succ_of_lt (mem_range.mp hi),Or.inr ?_⟩
      rw [he,flip_twice (mem_powerset.mp (mem_filter.mp hv).1)]
  have he : extra 4776 = 0 := by decide +kernel
  exact ⟨4776,by decide,Or.inl (by simp [he,not_nonempty_iff_eq_empty.mp hp,paint])⟩

theorem encode {H : Finset (Finset ℕ)} (hv : H ⊆ E) : ∃ a, Encodes H a := by
  have h (U : Finset ℕ) (hu : U ∈ H) : ∃ i, Axis U i := listed U (hv hu)
  choose! a ha using h
  refine ⟨a,?_,ha⟩
  intro V hV U hU eq
  have he := (ha V hV).2
  rw [eq] at he
  have hv' := (mem_filter.mp (hv hV)).2.1.2.2
  have hu' := (mem_filter.mp (hv hU)).2.1.2.2
  have hh := flip_card (V := paint (extra (a U))) (filter_subset _ _)
  rcases he with h1|h1 <;> rcases (ha U hU).2 with h2|h2
  · exact h1.trans h2.symm
  · rw [h1] at hv'
    rw [h2] at hu'
    omega
  · rw [h1] at hv'
    rw [h2] at hu'
    omega
  exact h1.trans h2.symm
end F

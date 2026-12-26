import Conjectures.TriangleLogSaving.Oh04.Needed

namespace OI
open Finset OE
open scoped Classical

theorem compel (force : ∀ {S : Finset (Finset ℕ)}, S ⊆ pool → S.card ≤ 6 →
    (∀ t ∈ queries, ∃ U ∈ S, sep U t.1 t.2.1 ∧ sep U t.1 t.2.2) → row 47 ∈ S)
    {H : Finset (Finset ℕ)} (sub : old ⊆ H) (size : H.card = 175)
    (small : ∀ U ∈ H, U.card ≤ 85) (hd : ∀ U ∈ H, U ⊆ D) (h : Recover H) :
    row 47 ∈ H := by
  obtain ⟨hc,hq⟩ := needed sub size small hd h
  exact (mem_inter.mp (force inter_subset_right hc hq)).1

end OI

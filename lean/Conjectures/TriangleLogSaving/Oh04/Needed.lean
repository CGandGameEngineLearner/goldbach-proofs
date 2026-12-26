import Conjectures.TriangleLogSaving.Oh04.Few
import Conjectures.TriangleLogSaving.Oh04.Necessary

namespace OI
open Finset OE
open scoped Classical

theorem needed {H : Finset (Finset ℕ)}
    (sub : old ⊆ H) (size : H.card = 175) (small : ∀ U ∈ H, U.card ≤ 85)
    (hd : ∀ U ∈ H, U ⊆ D) (h : Recover H) :
    (H ∩ pool).card ≤ 6 ∧
    ∀ t ∈ queries, ∃ U ∈ H ∩ pool, sep U t.1 t.2.1 ∧ sep U t.1 t.2.2 := by
  constructor
  · have i : H ∩ pool ⊆ H \ old := by
      intro U hu
      obtain ⟨a,b⟩ := mem_inter.mp hu
      exact mem_sdiff.mpr ⟨a,(mem_filter.mp b).2.2.2.1⟩
    exact (card_le_card i).trans (by rw [card_sdiff_of_subset sub,size,old_card])
  intro t ht
  obtain ⟨hx,hy,hz,hxy,hxz,hyz,_⟩ := counts t ht
  obtain ⟨U,hU,hp,hs⟩ := required sub size small hd h hx hy hz hxy hxz hyz (few ht)
  exact ⟨U,mem_inter.mpr ⟨hU,hp⟩,hs⟩
end OI

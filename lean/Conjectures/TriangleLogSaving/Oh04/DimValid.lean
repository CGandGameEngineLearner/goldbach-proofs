import Conjectures.TriangleLogSaving.Oh04.Dimension

namespace OI
open Finset OE

theorem Recover.valid {H : Finset (Finset ℕ)} (h : Recover H) (hc : H.card = 175) :
    OI.valid H := by
  rintro ⟨F,hF,m,hm,he⟩
  obtain ⟨hf,hc'⟩ := mem_powersetCard.mp hF
  have hr : (H \ F).card = 171 := by rw [card_sdiff_of_subset hf,hc,hc']
  obtain ⟨E,hE⟩ := card_pos.mp (show 0 < (H \ F).card by omega)
  refine obstruction (S := (H \ F).erase E) h ?_ hf
    ⟨E,(mem_sdiff.mp hE).1,?_⟩ ⟨m,hm,he⟩
  · rw [card_erase_of_mem hE,hr]
  · intro R hR hF d hd
    obtain ⟨hr',hR'⟩ := mem_erase.mp hR
    exact hd _ (mem_erase.mpr ⟨hr',mem_sdiff.mpr ⟨hR',hF⟩⟩)

lemma valid_weak {H G : Finset (Finset ℕ)} (h : valid H) (hg : G ⊆ H) : valid G := by
  rintro ⟨F,hF,h⟩
  obtain ⟨hf,he⟩ := mem_powersetCard.mp hF
  exact ‹valid H› ⟨F,mem_powersetCard.mpr ⟨hf.trans hg,he⟩,h⟩

end OI

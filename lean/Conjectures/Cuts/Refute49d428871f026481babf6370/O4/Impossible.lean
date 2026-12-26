import Conjectures.Cuts.Refute49d428871f026481babf6370.O4.Injective
import Conjectures.Cuts.Refute49d428871f026481babf6370.O4.Transfer
import Conjectures.TriangleLogSaving.Oh04.Compel
import Conjectures.TriangleLogSaving.Oh04.Force47

namespace O4
open Finset OE JG13KPrime

theorem impossible {f : ℕ → ℕ} (hf : bij f) (hmiss : miss f = OI.lost)
    {H : Finset (Finset ℕ)} (hh : H ⊆ firstCols.powerset) (hc : H.card = 175)
    (hitall : ∀ i ∈ I \ miss f, ∃ V ∈ H, hit f i V) (hr : readOK H) : False := by
  classical
  choose norm hn using small_exists hf
  have hi := inj hf hh hn
  have recov := pull hf hr (norm := norm) (fun U _ => (hn U).1) (fun U _ => (hn U).2.2) hi
  have sub : OI.old ⊆ H.image norm := by
    intro U hu
    obtain ⟨i,hK,rfl⟩ := mem_image.mp hu
    have hI := (mem_sdiff.mp hK).1
    have him : i ∈ I \ miss f := by rw [hmiss];exact hK
    obtain ⟨V,hV,eq⟩ := hitall _ him
    have hs : Small f V (row i) := ⟨row_sub i,small_row hI,eq⟩
    exact mem_image.mpr ⟨V,hV,small_unique hf (hn V) hs⟩
  have sz : (H.image norm).card = 175 := (card_image_of_injOn hi).trans hc
  have sm : ∀ U ∈ H.image norm, U.card ≤ 85 := by
    intro U hu
    obtain ⟨V,_,rfl⟩ := mem_image.mp hu
    exact (hn V).2.1
  have hd : ∀ U ∈ H.image norm, U ⊆ D := by
    intro U hu
    obtain ⟨V,_,rfl⟩ := mem_image.mp hu
    exact (hn V).1
  have mem := OI.compel (@OI.force47) sub sz sm hd recov
  obtain ⟨V,hV,he⟩ := mem_image.mp mem
  have he' := (hn V).2.2
  rw [he] at he'
  have h47 : 47 ∈ miss f := by rw [hmiss]; decide
  exact (mem_filter.mp h47).2 ⟨V,hh hV,he'⟩
end O4

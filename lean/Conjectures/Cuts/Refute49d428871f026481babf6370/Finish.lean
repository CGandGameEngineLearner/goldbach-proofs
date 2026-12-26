import Conjectures.Cuts.Refute49d428871f026481babf6370.Exclusive
import Conjectures.Cuts.Refute49d428871f026481babf6370.Choices
import Conjectures.Cuts.Refute49d428871f026481babf6370.O4.Impossible
import Conjectures.TriangleLogSaving.Oe02.Conclusion

namespace RH
open scoped Classical
open Finset OE JG13KPrime O4

theorem first {f : ℕ → ℕ} (hf : bij f) (hmiss : miss f = lost)
    (h0 : ∀ i < 8, relabel f (T (i*2)) = C i)
    (h1 : ∃ c < 8, relabel f (T 1) = lift0 ^^^ C c)
    {H : Finset (Finset ℕ)} (hh : H ⊆ firstCols.powerset) (hc : H.card = 175)
    (hitall : ∀ i ∈ I \ miss f, ∃ V ∈ H, hit f i V) (hr : readOK H) : False := by
  classical
  choose norm hn using small_exists hf
  have hi := inj hf hh hn
  have recov := pull hf hr (norm := norm) (fun U _ => (hn U).1) (fun U _ => (hn U).2.2) hi
  have sub : old ⊆ H.image norm := by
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
  have hu : ∀ U ∈ H.image norm, Clear U := by
    intro U hm
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hm
    exact clean hf h0 h1 (mem_powerset.mp (hh hv)) (hn V)
  exact no_recovery sub sz sm hd hu recov

theorem finish
    (high : ∀ {U Y : ℕ → ℕ} {S : Finset ℕ}, O3.Model U Y S →
      ∀ i < 16, ∀ j < 16, Y i ≠ 0 → Y j ≠ 0 → Y i = Y j)
    {f : ℕ → ℕ} (hf : bij f) {H : Finset (Finset ℕ)}
    (hh : H ⊆ firstCols.powerset) (hc : H.card = 175)
    (h169 : 169 ≤ (I.filter fun i => ∃ V ∈ H, hit f i V).card)
    (hr : readOK H) : False := by
  classical
  let J := I.filter fun i => ∃ V ∈ H, hit f i V
  have sub : J ⊆ I := filter_subset _ _
  have si : miss f ⊆ I := filter_subset _ _
  have sj : J ⊆ I \ miss f := by
    intro i hi
    obtain ⟨hi,V,hv,eq⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hi,fun hm => (mem_filter.mp hm).2 ⟨V,hh hv,eq⟩⟩
  have he : (I \ miss f).card = 175 - (miss f).card := by
    rw [card_sdiff_of_subset si,I,card_range]
  have hj : 169 ≤ J.card := h169
  have hm := card_le_card sj
  have hb := OE.lower f hf
  have eq : J = I \ miss f := Finset.eq_of_subset_of_card_le sj (by omega)
  have hall : ∀ i ∈ I \ miss f, ∃ V ∈ H, hit f i V := by
    rw [←eq]
    exact fun _ h => (mem_filter.mp h).2
  obtain ⟨Y,h⟩ := O3.model_of (relabel_profile hf) si (by omega) (relabel_supported hf)
  have h1 := high h
  rcases two_cases hf h h1 with ⟨hmiss,e⟩|hmiss
  · exact first hf hmiss (O3.fixC h h1) e hh hc hall hr
  · exact O4.impossible hf hmiss hh hc hall hr

end RH

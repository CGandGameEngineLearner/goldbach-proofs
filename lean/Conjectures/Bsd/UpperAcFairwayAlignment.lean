import Mathlib
import Conjectures.Bsd.ClosureUpperAirClutchV1

theorem Conjectures.Bsd.UpperAcFairwayAlignment : (Conjectures.Bsd.UpperAirClutchV1.TourRace.AcFairwayAlignment) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι δ₁ δ₂ siteErr headNorm lampNorm v₁ v₂ hδ hv h
    exact ⟨fun i => le_trans (h.clear_err i) hδ, le_trans h.head_fit hv,
      fun i => le_trans (h.lamp_fit i) hv⟩
  · intro ι a b c d δ f _ _ _ _ hf hs i
    exact le_trans (hf i) hs
  · intro ι _ height B h0 hB
    refine ⟨Finset.sum_nonneg (fun i _ => h0 i), ?_⟩
    have := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hB i)
    simpa [Finset.sum_const, nsmul_eq_mul] using this

import Mathlib
import Conjectures.Bsd.ClosureUpperAirClutchV1

theorem Conjectures.Bsd.UpperAcStadiumQuotaMono : (Conjectures.Bsd.UpperAirClutchV1.StadiumSink.AcStadiumQuotaMono) := by
  refine ⟨?_, ?_, ?_⟩
  · intro J prem k K g r t hp hk h
    have hm := mul_le_mul_of_nonneg_right hk hp
    exact ⟨fun j => (h.gate j).trans hm, fun j => (h.ramp j).trans hm,
      fun j => (h.jitter j).trans hm⟩
  · intro k w h K hK hh
    exact ⟨hK.trans (le_add_of_nonneg_right hh), le_max_left .., le_max_right ..⟩
  · intro a b l s h hl hs
    exact hs.trans (mul_le_mul_of_nonneg_right h hl)

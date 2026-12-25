import Mathlib
import Conjectures.Bsd.ClosureUpperAirClutchV1

open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.UpperAcTowRecourse :
    (Conjectures.Bsd.UpperAirClutchV1.BoxTowBank.AcTowRecourse) := by
  refine ⟨?_, ?_, ?_⟩
  · intro score tally rest h b hb cap limit ht hr
    rw [h, mul_add]
    exact add_le_add ht (mul_le_mul_of_nonneg_left hr hb)
  · intro r G d q fuel ℓ score hfalse hf hℓ hz
    simpa [hz, recipeEdge, hfalse] using mul_nonneg hf hℓ
  · intro q d edge fuel hor vol _ _ hmass
    rw [← hmass]
    ring

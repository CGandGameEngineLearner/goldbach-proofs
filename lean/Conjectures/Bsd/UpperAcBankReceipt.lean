import Mathlib
import Conjectures.Bsd.ClosureUpperAirClutchV1

open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.UpperAcBankReceipt :
    (Conjectures.Bsd.UpperAirClutchV1.BoxTowBank.AcBankReceipt) := by
  have absorb (K B X f : ℝ) (hk : 0 ≤ K) (hb : 0 ≤ B) (hx : 0 ≤ X) (hf : f ≤ K) :
      (1 / 4 : ℝ) * (K * B) + f * X ≤ K * (B + X) := by
    rw [mul_add K]
    exact add_le_add (mul_le_of_le_one_left (mul_nonneg hk hb) (by norm_num))
      (mul_le_mul_of_nonneg_right hf hx)
  refine ⟨?_, absorb⟩
  intro I E _ _ L r G K fuel i tally score hk hf hb hbuy hl ht hs hpos
  constructor
  dsimp only
  rw [mul_add]
  have hscaled := mul_le_mul_of_nonneg_left hs hbuy
  rw [mul_add, mul_neg, mul_div_cancel₀ _ hpos.ne', mul_left_comm (buy (L.slot i)) fuel] at hscaled
  have hbudget := absorb K _ _ fuel hk hb (mul_nonneg hbuy hl) hf
  rw [pulse] at ht
  linarith only [ht, hscaled, hbudget]

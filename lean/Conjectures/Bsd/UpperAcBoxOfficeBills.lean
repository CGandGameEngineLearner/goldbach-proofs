import Mathlib
import Conjectures.Bsd.ClosureUpperAirClutchV1

open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.UpperAcBoxOfficeBills :
    (Conjectures.Bsd.UpperAirClutchV1.BoxTowBank.AcBoxOfficeBills) := by
  have cap (p b h K q : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b)
      (hk : 1000 * h ≤ K) (hq : q ≤ h * b) :
      1000 * (p * q) ≤ p * (K * b) := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hp
    calc
      1000 * q ≤ 1000 * (h * b) := mul_le_mul_of_nonneg_left hq (by norm_num)
      _ = (1000 * h) * b := (mul_assoc ..).symm
      _ ≤ K * b := mul_le_mul_of_nonneg_right hk hb
  refine ⟨?_, ?_, ?_⟩
  · intro I E _ _ L j i h K q hp hb _ hk hq
    exact cap _ _ _ _ _ hp hb hk hq
  · intro I E _ _ L j h K q hp hb _ hk hq
    unfold layoutBlemish
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => cap _ _ _ _ _ hp (hb i) hk (hq i)
  · intro I E _ _ L θ j K he hk
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk he)

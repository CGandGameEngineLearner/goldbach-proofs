import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyCoreV1

theorem Conjectures.Bsd.UpperAsmCoreBankV1 : (Conjectures.Bsd.UpperAssemblyCoreV1.AsmCoreBankProp) := by
  intro I E _ _ L r G K fuel i t s hK hf he hb hl ht hs _
  refine ⟨?_⟩
  dsimp only
  have aux (b e l k f T S A C : ℝ) (hk : 0 ≤ k) (hf' : f ≤ k)
      (he' : 0 ≤ e) (hb' : 0 < b) (hl' : 0 ≤ l)
      (hT : b * T ≤ A + 3 / 4 * (k * e))
      (hS : S ≤ -(C / b) + f * l) :
      b * (T + S) ≤ A + k * (e + b * l) - C := by
    have h := mul_le_mul_of_nonneg_left hS hb'.le
    rw [mul_add, mul_neg, mul_comm b (C / b), div_mul_cancel₀ _ hb'.ne'] at h
    have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf' hl') hb'.le
    linarith only [hT, h, h', mul_nonneg hk he']
  have hk : 0 ≤ K := by linarith only [hK]
  exact aux _ _ _ _ _ _ _ _ _ hk hf he hb hl ht hs

import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyCoreV1

theorem Conjectures.Bsd.UpperAsmCoreHoardV1 : (Conjectures.Bsd.UpperAssemblyCoreV1.AsmCoreHoardProp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ X Y X' Y' δ₁ δ₂ _ _ hX hY
    have ha : 0 ≤ dist X Y := dist_nonneg
    have hb : 0 ≤ dist X' Y' := dist_nonneg
    have h1 : dist X Y ≤ dist X X' + dist X' Y' + dist Y' Y := dist_triangle4 X X' Y' Y
    have h2 : dist X' Y' ≤ dist X' X + dist X Y + dist Y Y' := dist_triangle4 X' X Y Y'
    rw [dist_comm Y' Y] at h1
    rw [dist_comm X' X] at h2
    have hab : |dist X Y - dist X' Y'| ≤ δ₁ + δ₂ := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have he : dist X Y ^ 2 - dist X' Y' ^ 2 =
        (dist X Y + dist X' Y') * (dist X Y - dist X' Y') := by ring
    rw [he, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
    exact mul_le_mul_of_nonneg_left hab (add_nonneg ha hb)
  · intro α Slow eps d _ h1 h2
    exact h1.and h2
  · intro opt rankR m ndSq err _ _ h
    linarith

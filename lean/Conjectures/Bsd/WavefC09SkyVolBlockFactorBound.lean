import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolBlockFactorBound :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G} {F' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges κ G}, E'.Lsc → F'.Lsc → ∀ (k : ι → ℝ) (l : κ → ℝ), S.vol (E'.block F') (Sum.elim k l) = S.vol E' k * S.vol F' l ∧ (0 ≤ S.vol E' k → 0 ≤ S.vol F' l → 0 ≤ S.vol (E'.block F') (Sum.elim k l)) ∧ (S.vol E' k = 0 ∨ S.vol F' l = 0 → S.vol (E'.block F') (Sum.elim k l) = 0) ∧ (∀ Bv : ℝ, 0 ≤ S.vol E' k → S.vol F' l ≤ Bv → S.vol (E'.block F') (Sum.elim k l) ≤ S.vol E' k * Bv) ∧ (∀ Av : ℝ, 0 ≤ S.vol F' l → S.vol E' k ≤ Av → S.vol (E'.block F') (Sum.elim k l) ≤ Av * S.vol F' l) ∧ (0 ≤ S.vol F' l → S.vol (E'.block F') (Sum.elim k l) ≤ (∏ i, max (k i) 0) * S.vol F' l) ∧ (0 ≤ S.vol E' k → S.vol (E'.block F') (Sum.elim k l) ≤ S.vol E' k * (∏ i, max (l i) 0))) := by
  classical
  intro G a S _ ι κ _ _ E' F' hE hF k l
  have hblock : S.vol (E'.block F') (Sum.elim k l) =
      S.vol E' k * S.vol F' l := Sky.Basic.block (S := S) hE hF k l
  have hboundE : S.vol E' k ≤ ∏ i, max (k i) 0 :=
    Sky.Basic.bound (S := S) hE k
  have hboundF : S.vol F' l ≤ ∏ i, max (l i) 0 :=
    Sky.Basic.bound (S := S) hF l
  refine ⟨hblock, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2
    rw [hblock]
    exact mul_nonneg h1 h2
  · intro hzero
    rw [hblock]
    rcases hzero with hzero | hzero <;> rw [hzero] <;> simp
  · intro Bv h1 h2
    rw [hblock]
    exact mul_le_mul_of_nonneg_left h2 h1
  · intro Av h2 h1
    rw [hblock]
    exact mul_le_mul_of_nonneg_right h1 h2
  · intro h2
    rw [hblock]
    exact mul_le_mul_of_nonneg_right hboundE h2
  · intro h1
    rw [hblock]
    exact mul_le_mul_of_nonneg_left hboundF h1

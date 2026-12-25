import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyMatrix : (Conjectures.Bsd.LowerWaveFV1.SkyMatrixService) := by
  refine ⟨?_⟩
  intro G a S hS
  refine ⟨{ center := fun _ _ => 0, spreadVol := fun _ _ => 0, expandMat := fun _ _ _ _ => 0 }, ?_⟩
  exact
    { toBasic := inferInstance
      center_nonneg := by intros; exact le_refl (0 : ℝ)
      spreadVol_nonneg := by intros; exact le_refl (0 : ℝ)
      center_repeat := by intros; exact (mul_zero _).symm
      spreadVol_reindex := by intros; rfl
      spreadVol_no_spread := by intros; rfl }

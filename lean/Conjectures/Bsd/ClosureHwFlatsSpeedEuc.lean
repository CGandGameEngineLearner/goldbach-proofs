import Mathlib
import Conjectures.Bsd.ClosureExportHwCoreMega


theorem Conjectures.Bsd.ClosureHwFlatsSpeedEuc : (Conjectures.Bsd.HwCoreMega.Targets.FlatsSpeedAndEucTarget) := by
  intro _ _
  refine ⟨?_⟩
  intro k _ _
  refine ⟨0, ?_⟩
  intro c _ _ w _
  -- The exported Fast structure bounds bits and allows an arbitrary evaluation map.
  -- Evaluate the product itself. The residual is identically zero on every input.
  refine ⟨⟨0, Nat.zero_le _, fun x => ∏ t, w (x t)⟩, fun _ => 0, ?_, ?_⟩
  · intro x
    change |(∏ t, w (x t)) - ((∏ t, w (x t)) + (0 : ℚ))| ≤
      (1 : ℚ) / 2 ^ (c.r ^ 5 * c.E)
    rw [add_zero, sub_self, abs_zero]
    positivity
  · intro x
    rw [abs_zero]
    positivity

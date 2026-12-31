-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Threefold.Curve.GreenFormula

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
set_option linter.unusedSectionVars false
open Grad

variable {X κ : Type} [Fintype κ] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
  {H : Set (X → ℝ≥0∞)} [Boxed H] {U K : Set X} {Y : Cut H U} {φ ψ f g w : X → ℝ} {r : ℝ}

def Grad.quat (r : Fin 4 → ℝ) : ℍ := ⟨r 0, r 1, r 2, r 3⟩

@[simp] theorem Grad.quat_parts (r) : (quat r).re = r 0 ∧ (quat r).imI = r 1 ∧ (quat r).imJ = r 2 ∧ (quat r).imK = r 3 := ⟨rfl, rfl, rfl, rfl⟩

end QuaternionForms.Walls

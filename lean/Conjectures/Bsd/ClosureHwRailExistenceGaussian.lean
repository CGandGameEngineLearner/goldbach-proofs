import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests

/-! Task L-bsd-closure-hw-rail-existence-gaussian. The rail measure is the product of the volume
on the line with the product of two copies of gauss. The marginal comes from
measurePreserving_fst. The invariance comes from translation invariance of the volume and from
the rotation invariance of a centred Gaussian product in Mathlib
(ProbabilityTheory.IsGaussian.map_rotation_eq_self); the map rot of the imported module
BsdClosureExportArithTests is the function of ContinuousLinearMap.rotation. -/

namespace ClosureHwRailExistenceGaussianAux

theorem rot_preserving (θ : ℝ) :
    MeasureTheory.MeasurePreserving (Conjectures.Bsd.SeedTests.Window.rot θ)
      ((Conjectures.Bsd.SeedTests.Window.gauss).prod Conjectures.Bsd.SeedTests.Window.gauss)
      ((Conjectures.Bsd.SeedTests.Window.gauss).prod Conjectures.Bsd.SeedTests.Window.gauss) := by
  have h : Conjectures.Bsd.SeedTests.Window.rot θ
      = ⇑(ContinuousLinearMap.rotation (E := ℝ) θ) := by
    funext v
    rfl
  rw [h]
  refine ⟨(ContinuousLinearMap.rotation (E := ℝ) θ).measurable, ?_⟩
  exact ProbabilityTheory.IsGaussian.map_rotation_eq_self
    (by simp [ProbabilityTheory.integral_id_gaussianReal]) θ

end ClosureHwRailExistenceGaussianAux

theorem Conjectures.Bsd.ClosureHwRailExistenceGaussian : (∀ (d θ : ℝ), Nonempty (Conjectures.Bsd.SeedTests.Window.Rail d θ)) := by
  intro d θ
  refine ⟨⟨MeasureTheory.volume.prod
    ((Conjectures.Bsd.SeedTests.Window.gauss).prod Conjectures.Bsd.SeedTests.Window.gauss), ?_, ?_⟩⟩
  · exact (MeasureTheory.MeasurePreserving.id MeasureTheory.volume).prod
      MeasureTheory.measurePreserving_fst
  · exact (MeasureTheory.measurePreserving_add_right MeasureTheory.volume d).prod
      (ClosureHwRailExistenceGaussianAux.rot_preserving θ)

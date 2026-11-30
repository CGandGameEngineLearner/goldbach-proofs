import New.Reduction.PhysicalArithmeticOriginAtlas
import New.Derivatives.Sharpness.H1OffLevelAttainment

/-! # First-exit attainment at the physical primitive axes -/

noncomputable section

open NumberField New New.Variety MvPowerSeries Tate.FormalInverse
open ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

namespace ERH.GeometricSuppliers

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {D : New.Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

/-- The unramified determinant of the primitive tangent lattice is the
determinant of the literal Jacobian in the receiver's coefficient field. -/
theorem JointStageRealization.physicalJacobianAt
    (J : ERH.JointStageRealization P D.towerExp)
    (axes : J.model.s_upper = (physicalPrimitiveCoordinates P D.towerExp).scale)
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hd : p ≠ P.d) :
    let M := jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))
    (∀ i j, ‖M i j‖ ≤ 1) ∧ ‖M.det‖ = 1 :=
  hX_of_hasPrimitiveJointAxesAt_of_coprime_ne_d J
    (J.hasPrimitiveAxes_of_physicalScales axes) hcop hd

/-- At every place, reducing the physical tangent columns gives the marked
primitivity hypothesis for the character in the receiver's origin chart. -/
theorem JointStageRealization.physicalPrimitiveMarkedJacobian {s : ℕ}
    (J : ERH.JointStageRealization P s)
    (axes : J.model.s_upper = (physicalPrimitiveCoordinates P s).scale)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] : IsPrimitiveMarkedJacobianAt J p :=
  isPrimitiveMarkedJacobianAt_of_hasPrimitiveJointAxesAt J
    (J.hasPrimitiveAxes_of_physicalScales axes) p

/-- The H1 bound on the specified joint realization with its physical period
axes. At bad support the all-prime character uses column primitivity. Away
from bad support the unit determinant and the two Raynaud row constructions
supply the exact masks in the small- and large-prime allocation theorems. -/
theorem allDataH1LocalFormalModuleBound_of_physicalAxes
    (R : ∀ s, ERH.JointStageRealization P s)
    (axes : ∀ s, (R s).model.s_upper = (physicalPrimitiveCoordinates P s).scale) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) :=
  allDataH1LocalFormalModuleBound_of_jointStageRealization_hasPrimitiveMarkedAxes_complete R
    (fun s ↦ by
      rw [axes s]
      exact ERH.canonicalCMStageOver_physicalMarkedAxes P s (R s).chartField (R s).le_chartField)

/-- The factory fixes the same axes and line on which the H1 bound is read. -/
theorem physical_allDataH1LocalFormalModuleBound (P : Parameters k) :
    AllDataH1LocalFormalModuleBound
      (fun s ↦ (ERH.JointStageRealization.exists_physical P s).choose.model) :=
  allDataH1LocalFormalModuleBound_of_physicalAxes
    (fun s ↦ (ERH.JointStageRealization.exists_physical P s).choose)
    (fun s ↦ (ERH.JointStageRealization.exists_physical P s).choose_spec.1)

end ERH.GeometricSuppliers

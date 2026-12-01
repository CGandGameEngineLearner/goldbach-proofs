import New.Reduction.PhysicalCMModel
import New.Derivatives.Vacuum.MarkedThetaPowersCube

/-! # Marked theta powers on the selected arithmetic CM stage -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.Space NumberField
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The marked isomorphism of an integral realization supplies the consecutive
theta powers on that same group's principal line and exponential. -/
theorem PhysicalCMFibre.IntegralModel.markedThetaPowers {P : Parameters k} {s : ℕ}
    {D : PhysicalCMFibre P s} (M : D.IntegralModel) :
    HasMarkedThetaPowers (E := P.E s) M.stage.principal M.stage.uniformisation := by
  apply M.stage.toMarkedPrincipalCMStage.hasMarkedThetaPowers_of_iso_cmVariety P s M.marking.symm
  intro z
  change (P.cmVarietyUniformisation s).expMap z ≫ M.marking.inv = M.stage.uniformisation.expMap z
  rw [← M.marked, Category.assoc, M.marking.hom_inv_id, Category.comp_id]

/-- Marked theta powers at the selected coefficient field. -/
theorem physicalIntegralModel_markedThetaPowers (P : Parameters k) (s : ℕ) :
    let G := (physicalIntegralModel P s).stage
    HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation :=
  (physicalIntegralModel P s).markedThetaPowers

/-- The endpoint chart chosen by the marked powers on the physical stage. -/
abbrev physicalIntegralModel_markedPowerChart (P : Parameters k) (s : ℕ) :=
  let M := physicalIntegralModel P s
  let G := M.stage
  let pow := physicalIntegralModel_markedThetaPowers P s
  let par := G.principal.parallelogramLaw_of_markedThetaPowers P s G.uniformisation G.lattice pow
  signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.F.val.toRingHom)
    (M := G.principal.model par) G.uniformisation G.lattice G.principal.isSection
    (pow.signedDivisor G.lattice par)

/-- The chart built from the consecutive powers reads the chosen section with
the endpoint vacuum scalar, independently of ordinary coordinates. -/
theorem physicalIntegralModel_markedPowersVacuum (P : Parameters k) (s : ℕ) :
    (physicalIntegralModel_markedPowerChart P s).sectionFunction
      (physicalIntegralModel P s).stage.principal.section =
        P.vacuumScale s • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem := by
  rw [← physicalIntegralModel_scalar]
  exact (physicalIntegralModel P s).stage.signedScalar.property.2.symm

/-- The theta model constructed on this stage satisfies the exact vacuum
comparison in the endpoint's marked-power chart. -/
theorem physicalIntegralModel_thetaStage_markedPowersVacuum (P : Parameters k) (s : ℕ)
    (coords : (physicalIntegralModel P s).stage.OrdinaryThetaCoordinates) :
    (physicalIntegralModel_markedPowerChart P s).sectionFunction
      (physicalIntegralModel P s).stage.principal.section =
        ((physicalIntegralModel P s).thetaStage coords).1.F_vac := by
  rw [ThetaModel.F_vac, physicalIntegralModel_thetaStage_scalar]
  exact physicalIntegralModel_markedPowersVacuum P s

end ERH.VacuumDescent.CubicalFibreModel

import New.Derivatives.Sharpness.FirstExitScaledExponential
import New.Derivatives.Divisibility.DivisibilityAssembly

/-!
# The scaled exponential at the Cartier scales, on the marked stage (node H1.A5)

The field `hXt` of the first-exit record `UnramifiedTateFirstExitData` — the formal parameters of
the theta model, as series in the Lie variables scaled by `actualVarpi`, have integral
coefficients — for a theta model read on a marked principal CM stage, from the inputs of the
divisibility lane on that stage: integral marked tangents and the good-prime marked-stage data.

## Main result

* `ERH.GeometricSuppliers.norm_coeff_rescale_actualVarpi_X_le_one_of_markedStage`: the field
  `hXt` from `MarkedPrincipalCMStage.HasIntegralMarkedTangents` and
  `ERH.DivisibilityAssembly.HasGoodPrimeMarkedStageData`, for a prime `p ≥ 3` prime to `q₁` and
  different from `d`.
-/

open MvPowerSeries ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

namespace ERH.GeometricSuppliers

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase} {D : New.Data P} {p : ℕ} [hp : Fact p.Prime]
  [New.PadicPlace p]

/-- **The field `hXt` of the first-exit record on a marked stage.** Let the theta model `TM` be
read on the marked principal CM stage `S`, with integral marked tangents and the good-prime
marked-stage data at a prime `p ≥ 3` prime to `q₁` and different from `d`. Then the formal
parameters of `TM`, as series in the Lie variables scaled by the Cartier scales `actualVarpi`,
have integral coefficients. -/
theorem norm_coeff_rescale_actualVarpi_X_le_one_of_markedStage
    {TM : ERH.ThetaModel P D.towerExp} {S : MarkedPrincipalCMStage P D.towerExp TM.K}
    {par : S.principal.line.picClass.ParallelogramLaw}
    {powers : HasMarkedThetaPowers (E := P.E D.towerExp) S.principal S.uniformisation}
    [New.Variety.HasProjEmbedding (S.principal.model par).group.hom]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) (hp3 : 3 ≤ p)
    (hinteg : S.HasIntegralMarkedTangents (T := TM))
    (h : ERH.DivisibilityAssembly.HasGoodPrimeMarkedStageData TM S par powers)
    (i : D.Φ) (a : D.Φ →₀ ℕ) :
    ‖coeff a (rescale (actualVarpi D p hcop hp_d)
      ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom)))‖ ≤ 1 :=
  norm_coeff_rescale_actualVarpi_X_le_one TM hcop hp_d
    (ERH.DivisibilityAssembly.HasGoodPrimeMarkedStageData.hasCMCartierBounds
      (hu := ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P
        (hp.out.coprime_iff_not_dvd.1 hcop) hp_d) hp3 hinteg h) i a

end ERH.GeometricSuppliers

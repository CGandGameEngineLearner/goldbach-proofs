import New.Derivatives.Sharpness.SmallPrimeChartConstructor
import New.Derivatives.Divisibility.CubicalOrigin

/-!
# The scaled exponential of the theta model is integral at the Cartier scales (node H1.A5)

The first-exit record `UnramifiedTateFirstExitData` of the lower witness has the field

    hXt : ∀ i a, ‖coeff a (rescale (actualVarpi D p hcop hp_d) (X i))‖ ≤ 1,

where `X i` is the `i`-th formal parameter of the theta model as a series in the Lie variables
(the exponential) and `actualVarpi` are the canonical Cartier scales: the scaled exponential has
integral coefficients.

This file shows that the field is the statement `CMRadiusIntegral` of the divisibility lane, read
at the scales `actualVarpi`, and supplies it from the Cartier bounds of the same theta model.

## Main results

* `ERH.GeometricSuppliers.norm_coeff_rescale_actualVarpi_le_one_iff`: for every series `A` in the
  Lie variables, `A (actualVarpi · Z)` has integral coefficients if and only if
  `CMRadiusIntegral D.E p A`.
* `ERH.GeometricSuppliers.norm_coeff_rescale_actualVarpi_X_le_one`: the field `hXt` from
  `ERH.ThetaModel.HasCMCartierBounds`.
* `ERH.GeometricSuppliers.norm_coeff_rescale_actualVarpi_X_le_one_of_cubicalChart`: the field
  `hXt` from `ERH.ThetaModel.HasGoodPrimeCubicalChart`, for `p ≥ 3`.
-/

open MvPowerSeries

namespace ERH.GeometricSuppliers

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase} {D : New.Data P} {p : ℕ} [hp : Fact p.Prime]
  [New.PadicPlace p]

/-- A series in the Lie variables has integral coefficients after scaling the variables by the
canonical Cartier scales `actualVarpi` if and only if its norm on the native polydisc of the CM
field is at most one. -/
theorem norm_coeff_rescale_actualVarpi_le_one_iff (hcop : p.Coprime (P.q₁ D.towerExp))
    (hp_d : p ≠ P.d) (A : MvPowerSeries D.Φ ℂ_[p]) :
    (∀ a, ‖coeff a (rescale (actualVarpi D p hcop hp_d) A)‖ ≤ 1) ↔
      ERH.CMRadiusIntegral D.E p A := by
  simp only [ERH.CMRadiusIntegral, coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow,
    norm_actualVarpi]

/-- **The field `hXt` of the first-exit record.** If the theta model has the Cartier bounds at
`p`, its formal parameters, as series in the Lie variables scaled by `actualVarpi`, have integral
coefficients. -/
theorem norm_coeff_rescale_actualVarpi_X_le_one (TM : ERH.ThetaModel P D.towerExp)
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    {hu : ∀ w : New.FinPlace (P.E D.towerExp),
      (p : NumberField.RingOfIntegers (P.E D.towerExp)) ∈ w.asIdeal →
        w.asIdeal.ramificationIdx ℤ = 1}
    (h : TM.HasCMCartierBounds hu) (i : D.Φ) (a : D.Φ →₀ ℕ) :
    ‖coeff a (rescale (actualVarpi D p hcop hp_d)
      ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom)))‖ ≤ 1 :=
  (norm_coeff_rescale_actualVarpi_le_one_iff hcop hp_d _).2 (h.2.2.2 i) a

/-- **The field `hXt` from the good-prime cubical chart.** For `p ≥ 3`, if the theta model has a
good-prime cubical chart at `p` and the constant term of its frame is integral, its formal
parameters, as series in the Lie variables scaled by `actualVarpi`, have integral
coefficients. -/
theorem norm_coeff_rescale_actualVarpi_X_le_one_of_cubicalChart
    (TM : ERH.ThetaModel P D.towerExp) (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hp3 : 3 ≤ p)
    {hu : ∀ w : New.FinPlace (P.E D.towerExp),
      (p : NumberField.RingOfIntegers (P.E D.towerExp)) ∈ w.asIdeal →
        w.asIdeal.ramificationIdx ℤ = 1}
    (hc : TM.HasGoodPrimeCubicalChart hu)
    (h₀ : ‖New.ιₚ (TM.K.val (constantCoeff TM.U))‖ ≤ 1) (i : D.Φ) (a : D.Φ →₀ ℕ) :
    ‖coeff a (rescale (actualVarpi D p hcop hp_d)
      ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom)))‖ ≤ 1 :=
  norm_coeff_rescale_actualVarpi_X_le_one TM hcop hp_d
    (ERH.ThetaModel.HasCMCartierBounds.of_cubicalChart TM hp3 hc h₀) i a

end ERH.GeometricSuppliers

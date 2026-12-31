
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.FourierInversion
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.FourierJacobian


/-!
# The matrix Fourier transform on the Schwartz space

The action used here is the pullback along X ↦ g X h. The order of the inverse
matrices in the frequency variable is forced by the cyclic property of the trace.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
open scoped MatrixFourier MatrixFourier.Data

namespace Data
variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

def changeVariables (g h : Mat F n) (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    Mat F n ≃ₜ Mat F n where
  toFun X := g * X * h
  invFun X := g⁻¹ * X * h⁻¹
  left_inv X := by
    change g⁻¹ * (g * X * h) * h⁻¹ = X
    rw [← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),
      one_mul, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh), mul_one]
  right_inv X := by
    change g * (g⁻¹ * X * h⁻¹) * h = X
    rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),
      one_mul, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hh), mul_one]
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

omit [MeasurableSpace F] in
theorem trace_adjoint (g h : Mat F n) (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X Y : Mat F n) :
    ((g * X * h) * (h⁻¹ * Y * g⁻¹)).trace = (X * Y).trace := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc (g * X) h,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh), mul_one,
    Matrix.trace_mul_cycle, ← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),
    one_mul]

variable [ProperSpace F] [IsUltrametricDist F]

theorem translate_mem (g h : Mat F n) (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) :
    (fun X => f (g * X * h)) ∈ D.schwartz := by
  obtain ⟨hl, hc⟩ := D.mem_iff.mp hf
  let e := changeVariables g h hg hh
  exact D.mem_of_locallyConstant (hl.comp_continuous e.continuous) (hc.comp_homeomorph e)

variable [BorelSpace F] [SecondCountableTopology F]

theorem substitute (g h : Mat F n) (hg : g.det ≠ 0) (hh : h.det ≠ 0) (f : Mat F n → ℂ) :
    (∫ X, f (g * X * h) ∂D.μ) =
      (‖(g * h).det‖ : ℂ) ^ (-(n : ℤ)) * ∫ X, f X ∂D.μ := by
  let e := (changeVariables g h hg hh).toMeasurableEquiv
  have hm : D.μ.map e = ENNReal.ofReal (‖(g * h).det‖⁻¹ ^ n) • D.μ := D.jacobian g h hg hh
  change (∫ X, f (e X) ∂D.μ) = _
  rw [← integral_map_equiv, hm, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv, inv_pow, zpow_neg, zpow_natCast]

theorem fourier_translate_matrix (g h : Mat F n) (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (f : Mat F n → ℂ) (Y : Mat F n) :
    D.fourier (fun X => f (g * X * h)) Y =
      (‖(g * h).det‖ : ℂ) ^ (-(n : ℤ)) * D.fourier f (h⁻¹ * Y * g⁻¹) := by
  unfold fourier
  rw [← D.substitute g h hg hh]
  simp only [trace_adjoint g h hg hh]

theorem equivariance (g h : Matrix.GeneralLinearGroup (Fin n) F)
    (f : Mat F n → ℂ) (Y : Mat F n) :
    D.fourier (fun X => f (g.val * X * h.val)) Y =
      (‖(g * h).val.det‖ : ℂ) ^ (-(n : ℤ)) * D.fourier f (h⁻¹.val * Y * g⁻¹.val) := by
  rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.GeneralLinearGroup.coe_inv]
  exact D.fourier_translate_matrix _ _ g.det_ne_zero h.det_ne_zero f Y

end Data
end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier

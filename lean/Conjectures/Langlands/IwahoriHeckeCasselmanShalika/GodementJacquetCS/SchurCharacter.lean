
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SchurDivision
import Mathlib.RingTheory.PowerSeries.Inverse


/-!
# Confluent specialization of the Schur character

Separate the columns of the Weyl matrix by deforming the parameters to
zⱼ + jX. The deformed denominator is a nonzero power series, so we can
cancel it without dividing by its possibly vanishing constant coefficient.
Specialization of the integral quotient also covers repeated parameters.
-/

noncomputable section
open Finset PowerSeries
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ} {z : Fin n → ℂ}

/-- The auxiliary variable separates all the Satake parameters. -/
def deform (z : Fin n → ℂ) (j : Fin n) : PowerSeries ℂ :=
  C (z j) + C (j.val : ℂ) * X

theorem deform_injective (z : Fin n → ℂ) : Function.Injective (deform z) := by
  intro i j h
  have hx := congrArg (coeff 1) h
  simpa [deform, coeff_C, Fin.ext_iff] using hx

theorem deform_spec (z : Fin n → ℂ) (j : Fin n) :
    constantCoeff (deform z j) = z j := by simp [deform]

theorem e_spec (z : Fin n → ℂ) (r : ℕ) :
    constantCoeff (e (deform z) r) = e z r := by
  simp [e, map_sum, map_prod, deform_spec]

theorem e_ne (hz : ∀ i, z i ≠ 0) : e z n ≠ 0 := by
  rw [e_top]
  exact prod_ne_zero_iff.mpr fun i _ => hz i

theorem deform_unit (hz : ∀ i, z i ≠ 0) (j : Fin n) : IsUnit (deform z j) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, deform_spec, isUnit_iff_ne_zero]
  exact hz j

theorem deform_top (hz : ∀ i, z i ≠ 0) : IsUnit (e (deform z) n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, e_spec, isUnit_iff_ne_zero]
  exact e_ne hz

open scoped Classical in
/-- Integer powers of the deformed Satake units. -/
def deformPow (z : Fin n → ℂ) (j : Fin n) (k : ℤ) : PowerSeries ℂ :=
  if h : IsUnit (deform z j) then ↑(h.unit ^ k) else 0

theorem deformPow_nat (hz : ∀ i, z i ≠ 0) (j : Fin n) (k : ℕ) :
    deformPow z j k = deform z j ^ k := by
  rw [deformPow, dite_eq_left (deform_unit hz j), zpow_natCast, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec]

theorem deformPow_step (hz : ∀ i, z i ≠ 0) (j : Fin n) (k : ℤ) :
    deformPow z j (k + 1) = deformPow z j k * deform z j := by
  simp only [deformPow, dite_eq_left (deform_unit hz j), zpow_add, zpow_one,
    Units.val_mul, IsUnit.unit_spec]

theorem deformPow_spec (hz : ∀ i, z i ≠ 0) (j : Fin n) (k : ℤ) :
    constantCoeff (deformPow z j k) = z j ^ k := by
  rw [deformPow, dite_eq_left (deform_unit hz j)]
  let F := (constantCoeff (R := ℂ)).toMonoidHom.comp (Units.coeHom _)
  change F ((deform_unit hz j).unit ^ k) = _
  rw [map_zpow]
  change constantCoeff (↑(deform_unit hz j).unit : PowerSeries ℂ) ^ k = _
  rw [IsUnit.unit_spec, deform_spec]

theorem chamber_ne (hz : ∀ i, z i ≠ 0) : chamber (deformPow z) 0 ≠ 0 := by
  rw [chamber_on _ (show Antitone (0 : Fin n → ℤ) from antitone_const)]
  exact alternant_zero_ne (deformPow_nat hz) (deform_injective z)

/-- Schur character on dominant integral coweights, extended by zero.
The division happens *before* taking the constant term. -/
def χ (z : Fin n → ℂ) (μ : Fin n → ℤ) : ℂ :=
  constantCoeff (divided (deformPow z) μ)

theorem χ_zero (hz : ∀ i, z i ≠ 0) : χ z 0 = 1 := by
  have h : divided (deformPow z) 0 = 1 := by
    apply mul_left_cancel₀ (chamber_ne hz)
    rw [divided_spec (deformPow_step hz) (deform_top hz), mul_one]
  rw [χ, h, map_one]

theorem χ_off (hz : ∀ i, z i ≠ 0) (μ : Fin n → ℤ) (hμ : ¬Antitone μ) :
    χ z μ = 0 := by
  have h : divided (deformPow z) μ = 0 := by
    apply mul_left_cancel₀ (chamber_ne hz)
    rw [divided_spec (deformPow_step hz) (deform_top hz), chamber_off _ hμ, mul_zero]
  rw [χ, h, map_zero]

/-- Exterior-power Pieri rule on the full Satake torus. -/
theorem pieri (hz : ∀ i, z i ≠ 0) (μ : Fin n → ℤ) (hμ : Antitone μ) (r : ℕ) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
      χ z (fun i => μ i + if i ∈ S then 1 else 0)) = e z r * χ z μ := by
  have h := congrArg constantCoeff
    (divided_pieri (deformPow_step hz) (deform_top hz) (chamber_ne hz) μ hμ r)
  simpa only [χ, map_sum, map_mul, e_spec] using h

/-- Classical Weyl numerator with possibly negative exponents. -/
def weyl (z : Fin n → ℂ) (μ : Fin n → ℤ) : ℂ :=
  (Matrix.of fun i j => z j ^ (μ i + (i.rev.val : ℤ))).det

theorem weyl_spec (hz : ∀ i, z i ≠ 0) (μ : Fin n → ℤ) :
    constantCoeff (alternant (deformPow z) μ) = weyl z μ := by
  rw [alternant, RingHom.map_det, weyl]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, weylMatrix, deformPow_spec hz]

theorem weyl_ne (hinj : Function.Injective z) : weyl z 0 ≠ 0 :=
  alternant_zero_ne (x := fun j k => z j ^ k) (fun j k => zpow_natCast (z j) k) hinj

theorem weyl_mul_χ (hz : ∀ i, z i ≠ 0) {μ : Fin n → ℤ} (hμ : Antitone μ) :
    weyl z 0 * χ z μ = weyl z μ := by
  have h := divided_spec (deformPow_step hz) (deform_top hz) μ
  rw [chamber_on _ hμ, chamber_on _ (show Antitone (0 : Fin n → ℤ) from antitone_const)] at h
  simpa only [χ, map_mul, weyl_spec hz] using congrArg constantCoeff h

/-- Ordinary quotient form of the Weyl character formula at regular parameters. -/
theorem weyl_formula (hz : ∀ i, z i ≠ 0) (hinj : Function.Injective z)
    {μ : Fin n → ℤ} (hμ : Antitone μ) : χ z μ = weyl z μ / weyl z 0 := by
  rw [eq_div_iff (weyl_ne hinj), mul_comm, weyl_mul_χ hz hμ]

end LanglandsAutomorphic.GodementJacquetCS.CS

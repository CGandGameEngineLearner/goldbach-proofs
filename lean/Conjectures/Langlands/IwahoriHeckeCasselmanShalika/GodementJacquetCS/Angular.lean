
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Triangular


/-!
# Shell measure

This is the product of the multiplicative probability measures on the
diagonal annuli and additive Haar measures above the diagonal. All
matrices seen by the integrand on this domain are nonsingular.
-/
noncomputable section
open Finset Filter MeasureTheory
open LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
namespace LanglandsAutomorphic.GodementJacquetCS.GJ
open scoped MatrixFourier MatrixFourier.Data

variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

def ballValue (a : F) (j : ℤ) : ℂ := if ‖a‖ ≤ ‖D.π‖ ^ j then 1 else 0

def annulus (m : Indices n) (X : Mat F n) : Prop :=
  lowerUnits X ∧ ∀ i, ‖D.π‖ ^ (m i + 1) < ‖X i i‖ ∧ ‖X i i‖ ≤ ‖D.π‖ ^ m i

def sampled (f : Mat F n → ℂ) (m : Indices n) (X : Mat F n) : ℂ := by
  classical
  exact if annulus D m X then f (upper X) else 0

def angular (f : Mat F n → ℂ) (m : Indices n) :=
  ((D.q : ℂ) ^ (∑ i, m i) / (1 - (D.q : ℂ)⁻¹) ^ n) *
    ∫ X, sampled D f m X ∂D.μ

theorem nonsingular {m : Indices n} {X : Mat F n} (h : annulus D m X) :
    (upper X).det ≠ 0 := by
  have he : (upper X).BlockTriangular id := by
    intro i j hij
    simp [upper, show j < i from hij]
  rw [Matrix.det_of_isUpperTriangular he]
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  simpa [upper] using norm_pos_iff.mp ((D.radius_pos _).trans (h.2 i).1)

theorem difference (a : F) (j : ℤ) :
    (∑ b : Bool, coeff 1 b * ballValue D a (j + step b)) =
      if ‖D.π‖ ^ (j+1) < ‖a‖ ∧ ‖a‖ ≤ ‖D.π‖ ^ j then 1 else 0 := by
  have he := shrink D (show j ≤ j+1 by omega)
  by_cases h : ‖a‖ ≤ ‖D.π‖ ^ (j+1)
  · simp [coeff, step, ballValue, h, h.not_gt, h.trans he]
  · simp [coeff, step, ballValue, h, lt_of_not_ge h]

def increment (m : Indices n) (b : Fin n → Bool) : Indices n :=
  fun i => m i + step (b i)

theorem sampled_expand (f : Mat F n → ℂ) (m : Indices n) (X : Mat F n) :
    sampled D f m X = ∑ b : Fin n → Bool,
      (∏ i, coeff 1 (b i)) * restrictBall D f (increment m b) X := by
  classical
  by_cases hx : lowerUnits X
  · have e (b : Fin n → Bool) : restrictBall D f (increment m b) X =
        (∏ i, ballValue D (X i i) (m i + step (b i))) * f (upper X) := by
      simp only [restrictBall, disc, hx, true_and, increment, ballValue,
        Fintype.prod_ite_zero, prod_const_one, ite_mul, one_mul, zero_mul]
    simp_rw [e, ← mul_assoc, ← prod_mul_distrib]
    rw [← sum_mul, ← Fintype.prod_sum (κ := fun _ => Bool)
      (fun i b => coeff 1 b * ballValue D (X i i) (m i + step b))]
    simp only [difference, Fintype.prod_ite_zero, prod_const_one, ite_mul, one_mul, zero_mul,
      sampled, annulus, hx, true_and]
  · simp [sampled, annulus, restrictBall, disc, hx]

theorem scale_increment (m : Indices n) (b : Fin n → Bool) :
    (∏ i, coeff (D.q : ℂ)⁻¹ (b i)) * (D.q : ℂ) ^ (∑ i, increment m b i) =
      (D.q : ℂ) ^ (∑ i, m i) * ∏ i, coeff 1 (b i) := by
  simp only [pow_sum D.q_ne, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [increment, zpow_add₀ D.q_ne]
  cases b i <;> simp [coeff, step]
  rw [mul_left_comm, inv_mul_cancel₀ D.q_ne, mul_one]

variable [IsUltrametricDist F] [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]
variable {f : Mat F n → ℂ}

theorem sampled_integrable (hf : f ∈ D.schwartz) (m : Indices n) :
    Integrable (sampled D f m) D.μ := by
  simp_rw [show sampled D f m = fun X => ∑ b : Fin n → Bool,
    (∏ i, coeff 1 (b i)) * restrictBall D f (increment m b) X from funext (sampled_expand D f m)]
  exact integrable_finsetSum _ fun b _ => (ball_integrable D hf _).const_mul _

theorem angular_eq (hf : f ∈ D.schwartz) (m : Indices n) :
    angular D f m = shell D f m := by
  unfold angular
  simp_rw [sampled_expand]
  rw [integral_finsetSum _ (fun b _ => (ball_integrable D hf _).const_mul _)]
  simp only [shell, shells, raise, average_raw D hf, integral_const_mul, ← mul_assoc]
  rw [div_mul_eq_mul_div, mul_sum]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← scale_increment D m b]
  rfl

end LanglandsAutomorphic.GodementJacquetCS.GJ

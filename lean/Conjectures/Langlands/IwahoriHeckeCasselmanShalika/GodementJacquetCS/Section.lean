
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Hermite
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.LocalField
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Whittaker


/-!
# Spherical section of the normalized principal series

The Iwasawa exponent is computed from the actual right coset, and hence
does not depend on a triangular factorization. With the compact-picture
pairing the section is averaged over the finite orbit of that coset.
-/
noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.GJ
open Whittaker


open MatrixFourier
open scoped MatrixFourier MatrixFourier.Data

variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  [IsUltrametricDist F] (D : Data F n) (U : Uniformizer F)

omit [IsUltrametricDist F] in
theorem annulus_norm (hp : D.π = U.π) {m : Indices n} {X : Mat F n}
    (h : annulus D m X) (i : Fin n) : ‖X i i‖ = ‖U.π‖ ^ m i := by
  have hi := h.2 i
  rw [hp] at hi
  obtain ⟨l,hl⟩ := U.discrete (X i i)
    (norm_pos_iff.mp ((zpow_pos U.norm_pos _).trans hi.1))
  rw [hl] at hi
  have hm := zpow_right_strictAnti₀ U.norm_pos U.norm_lt
  have h₁ := hm.lt_iff_gt.mp hi.1
  have h₂ := hm.le_iff_ge.mp hi.2
  rw [hl, show l = m i by omega]

omit [MeasurableSpace F] in
theorem unit_diag (a : Fin n → F) (ha : ∀ i, ‖a i‖ = 1) :
    ∃ k ∈ compact (integers F) n, k.val = Matrix.diagonal a := by
  have hn (i : Fin n) : a i ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  let k : GroupOf n F :=
    ⟨Matrix.diagonal a, Matrix.diagonal fun i => (a i)⁻¹,
      by rw [Matrix.diagonal_mul_diagonal]; simp [mul_inv_cancel₀ (hn _)],
      by rw [Matrix.diagonal_mul_diagonal]; simp [inv_mul_cancel₀ (hn _)]⟩
  refine ⟨k, ⟨?_, ?_⟩, rfl⟩
  · intro i j
    change ‖Matrix.diagonal a i j‖ ≤ 1
    by_cases h : i = j <;> simp [h, ha]
  · intro i j
    change ‖Matrix.diagonal (fun i => (a i)⁻¹) i j‖ ≤ 1
    by_cases h : i = j <;> simp [h, ha]

theorem section_sample (hp : D.π = U.π) {m : Indices n} {X : Mat F n}
    (h : annulus D m X) (b : ℂ) (z : Fin n → ℂ) :
    U.dvr.sectionOn b z (Matrix.GeneralLinearGroup.mkOfDetNeZero (upper X)
      (nonsingular D h)) = sectionValue U.q b z m := by
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero (upper X) (nonsingular D h)
  have hn (i : Fin n) : X i i ≠ 0 :=
    norm_pos_iff.mp ((D.radius_pos _).trans (h.2 i).1)
  obtain ⟨k,hk,he⟩ := unit_diag (fun i => X i i / U.π ^ m i) (by
    intro i
    rw [norm_div, norm_zpow, annulus_norm D U hp h, div_self (zpow_ne_zero _ U.norm_pos.ne')])
  let t := torus U.dvr.π_ne m
  let v := t * k
  have hv : v.val = Matrix.diagonal (fun i => X i i) := by
    change Matrix.diagonal (fun i => U.π ^ m i) * k.val = _
    rw [he, Matrix.diagonal_mul_diagonal]
    simp [mul_div_cancel₀ _ (zpow_ne_zero _ (norm_pos_iff.mp U.norm_pos))]
  have hi : v⁻¹.val = Matrix.diagonal (fun i => (X i i)⁻¹) := by
    calc
      _ = v⁻¹.val * (v.val * Matrix.diagonal (fun i => (X i i)⁻¹)) := by
        rw [hv, Matrix.diagonal_mul_diagonal]
        simp [mul_inv_cancel₀ (hn _)]
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hu : unipotent (g * v⁻¹) := by
    have eq (i j : Fin n) : (g * v⁻¹).val i j = (upper X) i j * (X j j)⁻¹ := by
      rw [Units.val_mul, hi, Matrix.mul_diagonal]
      rfl
    constructor
    · intro i
      simp [eq, upper, mul_inv_cancel₀ (hn i)]
    · intro i j hij
      simp [eq, upper, hij]
  have e : g = (g * v⁻¹) * t * k := by rw [mul_assoc, inv_mul_cancel_right]
  change U.dvr.sectionOn b z g = _
  rw [e]
  exact U.dvr.sectionOn_iwasawa b z hu m hk

omit [IsUltrametricDist F] in
theorem det_norm (hp : D.π = U.π) {m : Indices n} {X : Mat F n}
    (h : annulus D m X) : ‖(upper X).det‖ = ‖U.π‖ ^ (∑ i, m i) := by
  have ht : (upper X).IsUpperTriangular := by
    intro i j hij
    simp [upper, show j < i from hij]
  rw [Matrix.det_of_isUpperTriangular ht, norm_prod, ← Data.prod_int _ _ U.norm_pos.ne']
  exact prod_congr rfl fun i _ => by simpa [upper] using annulus_norm D U hp h i

/-- The compact-picture matrix coefficient is integrated by first
averaging the test over the compact variables. The remaining factor
is the induced section, evaluated at the matrix in the integral. -/
def integrand (b : ℂ) (z : Fin n → ℂ) (f : Mat F n → ℂ) (m : Indices n)
    (X : Mat F n) : ℂ := by
  classical
  exact if h : annulus D m X then
      U.dvr.sectionOn b z (Matrix.GeneralLinearGroup.mkOfDetNeZero (upper X)
        (nonsingular D h)) * D.project f (upper X)
    else 0

theorem integrand_eq (hp : D.π = U.π) (b : ℂ) (z : Fin n → ℂ)
    (f : Mat F n → ℂ) (m : Indices n) (X : Mat F n) :
    integrand D U b z f m X = sectionValue U.q b z m * sampled D (D.project f) m X := by
  classical
  by_cases h : annulus D m X
  · simp only [integrand, sampled, dite_eq_left h, ite_eq_left h, section_sample D U hp h]
  · simp [integrand, sampled, h]

variable [ProperSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem integrable_section (hp : D.π = U.π) (b : ℂ) (z : Fin n → ℂ)
    {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) (m : Indices n) :
    MeasureTheory.Integrable (integrand D U b z f m) D.μ := by
  rw [funext (integrand_eq D U hp b z f m)]
  exact (sampled_integrable D (D.project_mem hf) m).const_mul _

omit [ProperSpace F] [BorelSpace F] [SecondCountableTopology F] in
theorem pairing (hp : D.π = U.π) (hq : D.q = U.q) (b : ℂ) (z : Fin n → ℂ)
    (u : ℂ) (f : Mat F n → ℂ) (m : Indices n) :
    term D b z u f m = (D.q : ℂ) ^ upperDegree m *
      ((b ^ (n-1))⁻¹ * u) ^ (∑ i, m i) *
      ((D.q : ℂ) ^ (∑ i, m i) / (1 - (D.q : ℂ)⁻¹) ^ n) *
        ∫ X, integrand D U b z f m X ∂D.μ := by
  simp_rw [integrand_eq D U hp, MeasureTheory.integral_const_mul]
  rw [term, angular, hq]
  ring
end LanglandsAutomorphic.GodementJacquetCS.GJ

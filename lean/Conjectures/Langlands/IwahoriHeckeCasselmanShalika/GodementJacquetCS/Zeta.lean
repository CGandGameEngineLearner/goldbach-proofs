
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Angular
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Cartan
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SphericalProjector


/-!
# The unramified local zeta integral

Use compact-picture Iwasawa coordinates. Pairing the principal series
section with the spherical covector averages left translates of the test.
The compact factor in G = B K averages its right translates. The product
average is the finite K × K orbit mean. The unipotent coordinates are the
strictly upper entries themselves (not divided by the diagonal).

Here b is √q. Each power of b from the section cancels the corresponding
power from the complex determinant twist. The cancellation is algebraic
for every nonzero b.
-/
noncomputable section
open Finset Filter MeasureTheory
open LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
namespace LanglandsAutomorphic.GodementJacquetCS.GJ
open scoped MatrixFourier MatrixFourier.Data

variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

def upperDegree (m : Indices n) : ℤ := ∑ i, ((n - 1 - i.val : ℕ) : ℤ) * m i

def sectionValue (q b : ℂ) (z : Fin n → ℂ) (m : Indices n) :=
  ((b ^ (n - 1)) ^ (∑ i, m i) / q ^ upperDegree m) * weight z m

variable [IsUltrametricDist F]

def term (b : ℂ) (z : Fin n → ℂ) (u : ℂ) (f : Mat F n → ℂ) (m : Indices n) : ℂ :=
  (D.q : ℂ) ^ upperDegree m * sectionValue D.q b z m *
    ((b ^ (n - 1))⁻¹ * u) ^ (∑ i, m i) * angular D (D.project f) m

def zeta (b : ℂ) (z : Fin n → ℂ) (u : ℂ) (f : Mat F n → ℂ) :=
  ∑' m, term D b z u f m

/-- Regular even where the local factor has a pole. -/
def polynomial (z : Fin n → ℂ) (u : ℂ) (f : Mat F n → ℂ) :=
  normalized D (parameter z u) (D.project f)

def rationalZeta (z : Fin n → ℂ) (u : ℂ) (f : Mat F n → ℂ) :=
  polynomial D z u f * principal z u

def dualPoint (q u : ℂ) := q⁻¹ * u⁻¹

def regular (z : Fin n → ℂ) (u : ℂ) := ∀ i, z i * u ≠ 1

theorem factor_ne {z : Fin n → ℂ} {u : ℂ} (h : regular z u) : principal z u ≠ 0 := by
  unfold principal factor parameter
  exact prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (sub_ne_zero.mpr (h i).symm)

theorem dual_parameter (q : ℂ) (z : Fin n → ℂ) (u : ℂ) :
    parameter z⁻¹ (dualPoint q u) = star q (parameter z u) := by
  funext i
  simp only [parameter, Pi.inv_apply, dualPoint, star, mul_inv]
  ring

variable [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]
variable {b u : ℂ} {z : Fin n → ℂ} {f : Mat F n → ℂ}

theorem term_eq (hb : b ≠ 0) (hu : u ≠ 0) (hf : f ∈ D.schwartz) (m : Indices n) :
    term D b z u f m = weight (parameter z u) m * shell D (D.project f) m := by
  rw [term, angular_eq D (D.project_mem hf), sectionValue, mul_zpow, inv_zpow]
  have he : weight (parameter z u) m = weight z m * u ^ (∑ i, m i) := by
    simp only [weight, parameter, mul_zpow, prod_mul_distrib, pow_sum hu]
  rw [he]
  have hq := zpow_ne_zero (upperDegree m) D.q_ne
  have hn := zpow_ne_zero (∑ i, m i) (pow_ne_zero (n-1) hb)
  field_simp

theorem convergence (hb : b ≠ 0) (hz : ∀ i, z i ≠ 0) (hu : u ≠ 0)
    (hf : f ∈ D.schwartz) (h : ∀ i, ‖z i * u‖ < 1) :
    HasSum (term D b z u f) (rationalZeta D z u f) :=
  (hasIntegral D (D.project_mem hf) (parameter z u) (fun i => mul_ne_zero (hz i) hu) h).congr_fun
    (term_eq D hb hu hf)

theorem zeta_eq (hb : b ≠ 0) (hz : ∀ i, z i ≠ 0) (hu : u ≠ 0)
    (hf : f ∈ D.schwartz) (h : ∀ i, ‖z i * u‖ < 1) :
    zeta D b z u f = rationalZeta D z u f := (convergence D hb hz hu hf h).tsum_eq

theorem standard (z : Fin n → ℂ) (u : ℂ) :
    rationalZeta D z u D.standard = principal z u := by
  rw [rationalZeta, polynomial, D.project_standard, normalized_standard, one_mul]

theorem standard_integral (hb : b ≠ 0) (hz : ∀ i, z i ≠ 0) (hu : u ≠ 0)
    (h : ∀ i, ‖z i * u‖ < 1) :
    zeta D b z u D.standard = ∏ i, (1 - z i * u)⁻¹ := by
  rw [zeta_eq D hb hz hu D.standard_mem h, standard]
  rfl

theorem cartan_integral (c : Cartan n D.q) (hb : b ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hu : u ≠ 0) (h : ∀ i, ‖z i * u‖ < 1) :
    HasSum (fun d => cartanMass c b z d * ((b ^ (n - 1))⁻¹ * u) ^ d)
      (zeta D b z u D.standard) := by
  rw [zeta_eq D hb hz hu D.standard_mem h, standard]
  exact cartan_series c D.q_pos.ne' hb z u h

/-- The finite numerator also specifies the meaning at poles. -/
theorem laurent (hf : f ∈ D.schwartz) :
    ∃ s : Finset (Indices n), ∀ z u, polynomial D z u f =
      ∑ m ∈ s, weight (parameter z u) m * coefficients D (D.project f) m := by
  classical
  let he := finite_coefficients D (D.project_mem hf)
  refine ⟨he.toFinset, fun z u => ?_⟩
  rw [polynomial, ← (normalized_series D (D.project_mem hf) _).tsum_eq]
  refine tsum_eq_sum fun m hm => ?_
  rw [Set.Finite.mem_toFinset, Function.mem_support, not_ne_iff] at hm
  rw [hm, mul_zero]

/-- Unramified epsilon is one. No convergence or regularity assumption is
needed on the finite Laurent numerators. -/
theorem functional_equation (hf : f ∈ D.schwartz) (z : Fin n → ℂ) (u : ℂ) :
    polynomial D z⁻¹ (dualPoint D.q u) (D.fourier f) = polynomial D z u f := by
  rw [polynomial, ← D.fourier_project hf, dual_parameter]
  exact descent D (D.project_mem hf) _

theorem quotient_equation (hf : f ∈ D.schwartz) (h : regular z u)
    (h' : regular z⁻¹ (dualPoint D.q u)) :
    rationalZeta D z⁻¹ (dualPoint D.q u) (D.fourier f) / principal z⁻¹ (dualPoint D.q u) =
      rationalZeta D z u f / principal z u := by
  rw [rationalZeta, rationalZeta, mul_div_cancel_right₀ _ (factor_ne h'),
    mul_div_cancel_right₀ _ (factor_ne h), functional_equation D hf]

theorem regular_of_convergent (h : ∀ i, ‖z i * u‖ < 1) : regular z u := by
  intro i he
  have := h i
  rw [he, norm_one] at this
  exact lt_irrefl _ this

theorem integral_equation (hb : b ≠ 0) (hz : ∀ i, z i ≠ 0) (hu : u ≠ 0)
    (hf : f ∈ D.schwartz) (h : ∀ i, ‖z i * u‖ < 1)
    (h' : ∀ i, ‖z⁻¹ i * dualPoint D.q u‖ < 1) :
    zeta D b z⁻¹ (dualPoint D.q u) (D.fourier f) / principal z⁻¹ (dualPoint D.q u) =
      zeta D b z u f / principal z u := by
  have hd : dualPoint D.q u ≠ 0 := mul_ne_zero (inv_ne_zero D.q_ne) (inv_ne_zero hu)
  rw [zeta_eq D (z := z⁻¹) hb (fun i => inv_ne_zero (hz i)) hd (D.fourier_mem hf) h',
    zeta_eq D hb hz hu hf h]
  exact quotient_equation D hf (regular_of_convergent h) (regular_of_convergent h')

theorem standard_shell (m : Indices n) :
    shell D D.standard m = ∏ i, if 0 ≤ m i then (1 : ℂ) else 0 := by
  rw [Data.standard, shell_cell]
  have h : ‖(0 : F)‖ ≤ ‖D.π‖ ^ (0 : ℤ) := by simp
  simp [offDiagonal, pureTensor, inside D _ _ h]

/-- For the standard test negative degrees are absent. This includes u=0. -/
theorem standard_series (hb : b ≠ 0) (h : ∀ i, ‖z i * u‖ < 1) :
    HasSum (term D b z u D.standard) (principal z u) := by
  let c : (Fin n → ℕ) → Indices n := fun a i => a i
  have hi : Function.Injective c := by
    intro a b e
    funext i
    exact Int.ofNat_inj.mp (congrFun e i)
  apply (hi.hasSum_iff ?_).mp
  · refine (euler (parameter z u) h).congr_fun fun a => ?_
    change term D b z u D.standard (c a) = _
    have hm : (∑ i, c a i) = ((∑ i, a i : ℕ) : ℤ) := by simp [c]
    have hs : angular D (D.project D.standard) (c a) = 1 := by
      rw [D.project_standard, angular_eq D D.standard_mem, standard_shell]
      simp [c]
    rw [term, hs, sectionValue, hm]
    have hq := zpow_ne_zero (upperDegree (c a)) D.q_ne
    simp only [weight, monomial, parameter, c, zpow_natCast, mul_pow, prod_mul_distrib,
      prod_pow_eq_pow_sum, inv_pow]
    dsimp [c] at hq
    field_simp
  · intro m hm
    have he : ¬∀ i, 0 ≤ m i := fun h => hm ⟨fun i => (m i).toNat,
      funext fun i => Int.toNat_of_nonneg (h i)⟩
    obtain ⟨i, hi⟩ := not_forall.mp he
    rw [term, D.project_standard, angular_eq D D.standard_mem, standard_shell,
      prod_eq_zero (mem_univ i) (ite_eq_right hi), mul_zero]
end LanglandsAutomorphic.GodementJacquetCS.GJ

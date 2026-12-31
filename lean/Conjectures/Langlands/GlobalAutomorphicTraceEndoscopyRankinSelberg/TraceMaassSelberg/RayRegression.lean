
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.HalfLine
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.PointSpectrum


noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg.Examples
open scoped ComplexConjugate InnerProductSpace
open Complex Filter Topology

/-- The second fraction as printed in the proposed statement. -/
def proposed (a b m r : ℂ) (T : ℕ) : ℂ :=
  direct a b m r T / (a*b-1) +
    (m*(a⁻¹)^T*b^(T+1) - r*a^(T+1)*(b⁻¹)^T) / (b*a⁻¹-1)

def freeWave (z : ℂ) := series z (reflection z)

theorem wrong_mixed_denominator :
    Eisenstein dirichlet 2 (reflection 2) (freeWave 2) ∧
    Eisenstein dirichlet 3 (reflection 3) (freeWave 3) ∧
    (2 : ℂ) * conj 3 ≠ 1 ∧ (2 : ℂ) ≠ conj 3 ∧
    ⟪packet dirichlet.w 0 (freeWave 3), packet dirichlet.w 0 (freeWave 2)⟫_ℂ = 2/3 ∧
    proposed 2 (conj 3) (reflection 2) (conj (reflection 3)) 0 = 5/36 ∧
    (2 : ℂ)/3 ≠ 5/36 := by
  refine ⟨dirichlet_family (by norm_num), dirichlet_family (by norm_num),
    by norm_num [map_ofNat], by norm_num [map_ofNat], ?_, ?_, by norm_num⟩
  · rw [hilbert_pairing dirichlet.pos]
    norm_num [map_ofNat, pairing, basePair, dirichlet, half, freeWave, ray, series, plane, reflection]
  · norm_num [map_ofNat, proposed, direct, reflection]

theorem no_constant_rescaling :
    ¬ ∃ c : ℂ, ∀ T, pairing dirichlet.w T (freeWave 2) (freeWave 3) =
      c * proposed 2 (conj 3) (reflection 2) (conj (reflection 3)) T := by
  rintro ⟨c,h⟩
  have h₀ := h 0
  have h₁ := h 1
  norm_num [map_ofNat, pairing, basePair, dirichlet, half, freeWave, ray, series, plane, proposed,
    direct, reflection, Finset.sum_range_succ] at h₀ h₁
  have hc := (eq_div_iff (show (5 : ℂ)/36 ≠ 0 by norm_num)).mpr h₀.symm
  rw [hc] at h₁
  norm_num at h₁

def fixture := genusZero 3 (by norm_num)
def genusWave (q : ℝ) (u : ℂ) := series u (scattering q u)

theorem f₂ : Eisenstein fixture 2 (-1/5) (genusWave 3 2) := by
  have h : scattering 3 2 = -1/5 := by norm_num [scattering]
  rw [← h]
  exact genus_family (by norm_num) (by norm_num) (by norm_num)

theorem f₄ : Eisenstein fixture 4 (1/11) (genusWave 3 4) := by
  have h : scattering 3 4 = 1/11 := by norm_num [scattering]
  rw [← h]
  exact genus_family (by norm_num) (by norm_num) (by norm_num)

theorem exact_flux_regression :
    flux 2 (genusWave 3 2) (genusWave 3 4) = -1762257/14080 ∧
    pairing fixture.w 2 (genusWave 3 2) (genusWave 3 4) = 251751/3520 ∧
    maassSelberg 2 4 (-1/5) (1/11) 2 = 251751/3520 ∧
    (eigenvalue 2 - eigenvalue 4) * (251751/3520) = -1762257/14080 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [map_ofNat, flux, f₂.constant, f₄.constant, plane]
  · norm_num [map_ofNat, pairing, basePair, f₂.constant, f₄.constant, plane, fixture, genusZero, half,
      Finset.sum_range_succ]
  · norm_num [maassSelberg, direct, mixed]
  · norm_num [eigenvalue]

theorem phase_regression {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    ‖scattering q (Complex.exp (θ * I))‖ = 1 :=
  genus_unitary hq (Complex.norm_exp_ofReal_mul_I θ)

theorem genus_diagonal {q : ℝ} (hq : 1 < q) {u : ℂ} (hu : ‖u‖ = 1)
    (hne : u ≠ conj u) (T : ℕ) :
    ⟪packet (genusZero q hq).w T (genusWave q u),
      packet (genusZero q hq).w T (genusWave q u)⟫_ℂ =
    2*T + 1 - u * (((q : ℂ)^2 - 1) / (1 - q*u)^2) / scattering q u +
      mixed u (conj u) (scattering q u) (conj (scattering q u)) T / (conj u-u) := by
  have hn := left_ne_zero_of_mul_eq_one (unit_product hu)
  have hd := unit_regular hq hu
  have hdiff : DifferentiableAt ℂ (scattering q) u := by
    unfold scattering
    fun_prop (disch := assumption)
  have hf : ∀ᶠ z in 𝓝 u, Eisenstein (genusZero q hq) z (scattering q z) (genusWave q z) := by
    have hc : ContinuousAt (fun z : ℂ => 1 - q*z) u := by fun_prop
    filter_upwards [hc.tendsto.eventually_ne hd, (tendsto_id (x := 𝓝 u)).eventually_ne hn]
      with z hz hz'
    exact genus_family hq hz' hz
  rw [← genus_derivative q hd]
  apply diagonal_norm hf hu hne hdiff
  rintro (e | ⟨⟨⟩,n⟩)
  · exact e.elim
  · change ContinuousAt (fun z => z^n + scattering q z * (z⁻¹)^n) u
    have hm := hdiff.continuousAt
    fun_prop (disch := assumption)

theorem genus_non_l2 :
    ¬ Memℓp (fun x => density fixture.w x * genusWave 3 I x) 2 := by
  have h := genus_family (q := 3) (by norm_num) I_ne_zero (unit_regular (by norm_num) norm_I)
  exact h.not_l2 norm_I (Ne.symm (mt conj_eq_iff_im.mp (by simp)))

end LanglandsAutomorphic.TraceMaassSelberg.Examples

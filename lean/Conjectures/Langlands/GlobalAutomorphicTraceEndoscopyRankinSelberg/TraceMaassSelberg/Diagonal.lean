
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.MaassSelberg
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope


noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {C : Type} [Fintype C] {J : Jacobi C}
  {u : ℂ} {E : ℂ → Wave C} {M : ℂ → ℂ}

/-- Actual derivative of the numerator at the removable singularity.
Differentiation is in the first spectral variable. -/
theorem direct_derivative (T : ℕ) (hu : ‖u‖ = 1) (hm : M u * conj (M u) = 1)
    (hd : DifferentiableAt ℂ M u) :
    HasDerivAt (fun z => direct z (conj u) (M z) (conj (M u)) T)
      ((2 * T + 1 - u * deriv M u / M u) * conj u) u := by
  have hp := unit_product hu
  have h₁ := (hasDerivAt_id' u).mul_const (conj u)
  have h₂ := (h₁.fun_inv (by simp [hp])).fun_pow T
  have h := (h₁.fun_pow (T+1)).fun_sub ((hd.hasDerivAt.mul_const (conj (M u))).fun_mul h₂)
  convert h using 1 <;> try rfl
  simp only [hp, hm, inv_one, one_pow, one_mul, mul_one, div_one, Nat.cast_add, Nat.cast_one]
  have hne : M u ≠ 0 := left_ne_zero_of_mul_eq_one hm
  rw [show conj (M u) = (M u)⁻¹ from eq_inv_of_mul_eq_one_right hm]
  field_simp
  linear_combination -(deriv M u) * hp

theorem direct_limit (T : ℕ) (hu : ‖u‖ = 1) (hm : M u * conj (M u) = 1)
    (hd : DifferentiableAt ℂ M u) :
    Tendsto (fun z => direct z (conj u) (M z) (conj (M u)) T / (z*conj u-1))
      (𝓝[≠] u) (𝓝 (2 * T + 1 - u * deriv M u / M u)) := by
  have hp := unit_product hu
  have hn : conj u ≠ 0 := right_ne_zero_of_mul_eq_one hp
  let F := fun z => direct z (conj u) (M z) (conj (M u)) T
  have hz : F u = 0 := by simp only [F, direct, hp, hm, one_pow, inv_one, mul_one, sub_self]
  have h := (hasDerivAt_iff_tendsto_slope.mp (direct_derivative T hu hm hd)).div_const (conj u)
  rw [mul_div_cancel_right₀ _ hn] at h
  apply h.congr'
  filter_upwards with z
  change slope F u z / conj u = F z / _
  rw [slope_def_field, hz, sub_zero, div_div, sub_mul, hp]

theorem pairing_continuous (w : ℝ) (T : ℕ) (ψ : Wave C)
    (hc : ∀ x, ContinuousAt (fun z => E z x) u) :
    ContinuousAt (fun z => pairing w T (E z) ψ) u := by
  unfold pairing basePair core ray
  apply ContinuousAt.add
  · exact tendsto_finsetSum _ fun i _ => (hc _).tendsto.mul tendsto_const_nhds
  apply ContinuousAt.add
  · exact (continuousAt_const.mul (hc _)).mul continuousAt_const
  exact tendsto_finsetSum _ fun i _ => (hc _).tendsto.mul tendsto_const_nhds

theorem diagonal_norm (hf : ∀ᶠ z in 𝓝 u, Eisenstein J z (M z) (E z))
    (hu : ‖u‖ = 1) (hne : u ≠ conj u) (hd : DifferentiableAt ℂ M u)
    (hc : ∀ x, ContinuousAt (fun z => E z x) u) (T : ℕ) :
    ⟪packet J.w T (E u), packet J.w T (E u)⟫_ℂ =
      2 * T + 1 - u * deriv M u / M u +
      (M u * (u⁻¹)^T * (conj u)^(T+1) - conj (M u) * u^(T+1) * ((conj u)⁻¹)^T) /
        (conj u - u) := by
  have h := hf.self_of_nhds
  have hp := unit_product hu
  have hn := h.nonzero
  have hb := right_ne_zero_of_mul_eq_one hp
  have hm := hd.continuousAt
  have hmix : ContinuousAt (fun z =>
      mixed z (conj u) (M z) (conj (M u)) T / (conj u - z)) u := by
    unfold mixed
    apply ContinuousAt.div _ _ (sub_ne_zero.mpr hne.symm)
    · fun_prop (disch := assumption)
    · fun_prop
  have hdirect := direct_limit T hu (h.scattering_product hu hne) hd
  rw [hilbert_pairing J.pos]
  apply tendsto_nhds_unique_of_eventuallyEq
    (tendsto_nhdsWithin_of_tendsto_nhds (pairing_continuous J.w T (E u) hc).tendsto)
    (hdirect.add (tendsto_nhdsWithin_of_tendsto_nhds hmix.tendsto))
  have hz : Tendsto (fun z : ℂ => z) (𝓝[≠] u) (𝓝 u) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds, hz.eventually_ne hne,
    eventually_mem_nhdsWithin] with z hZ hne' hzu
  exact hZ.pair h (fun e => hzu (mul_right_cancel₀ hb (e.trans hp.symm))) hne' T

end LanglandsAutomorphic.TraceMaassSelberg

import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CarlemanUCP
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1Aux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosBarrier
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosCone
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroTaylor
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroWinding
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroLead

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

open EL IntProj

/-! ### Part 1: Finite vanishing order from Carleman UCP & harmonic leading term -/
lemma rotate_field_phase {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hU : okS U) (hel : LocalEL Ω k a s q H U)
    (α : ℝ) :
    let e : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let U₁ : Field := (fun z => e * U.1 z, U.2.1, U.2.2)
    okS U₁ ∧ LocalEL Ω k a s q H U₁ ∧
    (∀ z, ‖U₁.1 z‖ = ‖U.1 z‖) ∧ (∀ z, B U₁ z = B U z) ∧
    (∀ z, U₁.2.1 z = U.2.1 z) ∧ (∀ z, U₁.2.2 z = U.2.2 z) := by
  intro e U₁
  have he_n : ‖e‖ = 1 := by dsimp [e]; rw [Complex.norm_exp]; simp
  exact ⟨⟨contDiff_const.mul hU.1, hU.2.1, hU.2.2⟩, hel.rot_const hΩ.1 hU he_n,
    fun z => by dsimp [U₁]; rw [norm_mul, he_n, one_mul], fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private lemma b_pos_along_arc {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hel : LocalEL Ω k a s q H U)
    (hb_nn : ∀ z ∈ Ω, 0 ≤ a z * B U z)
    {O : Set ℂ} (hOo : IsOpen O) (hO_sub : O ⊆ Ω) (hO_ne : ∀ z ∈ O, U.1 z ≠ 0)
    (hO_conn : IsPreconnected O) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ O) (hz₂ : z₂ ∈ O)
    (hb₁ : 0 < a z₁ * B U z₁) : 0 < a z₂ * B U z₂ := by
  let b : ℂ → ℝ := fun z => a z * B U z
  let c₁ : ℂ → ℝ := fun z => -(dx k z / k z + 2 * (starRingEnd ℂ (U.1 z) * covX U z).re / ‖U.1 z‖ ^ 2)
  let c₂ : ℂ → ℝ := fun z => -(dy k z / k z + 2 * (starRingEnd ℂ (U.1 z) * covY U z).re / ‖U.1 z‖ ^ 2)
  let c₀ : ℂ → ℝ := fun z => k z / a z * ‖U.1 z‖ ^ 2
  have hcovX_c : Continuous (fun z => covX U z) := by
    have h1 : Continuous (fun z => fderiv ℝ U.1 z 1) := (hU.1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const
    exact (h1.congr fun z => (deriv_x_eq_fderiv (hU.1.differentiable smTop_ne_zero z)).symm).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.1.continuous)).mul hU.1.continuous)
  have hcovY_c : Continuous (fun z => covY U z) := by
    have h1 : Continuous (fun z => fderiv ℝ U.1 z Complex.I) := (hU.1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const
    exact (h1.congr fun z => (deriv_y_eq_fderiv (hU.1.differentiable smTop_ne_zero z)).symm).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.2.continuous)).mul hU.1.continuous)
  have hP2_ne : ∀ z ∈ O, ‖U.1 z‖ ^ 2 ≠ 0 := fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hO_ne z hz))
  have hc₁_c : ContinuousOn c₁ O :=
    (((contDiff_dx hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn
      fun z hz => (hc.2.2.2.2.2 z (subset_closure (hO_sub hz))).1.ne').add
     ((continuous_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp hU.1.continuous).mul hcovX_c))).continuousOn.div
       (hU.1.continuous.norm.pow 2).continuousOn hP2_ne)).neg
  have hc₂_c : ContinuousOn c₂ O :=
    (((contDiff_dy hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn
      fun z hz => (hc.2.2.2.2.2 z (subset_closure (hO_sub hz))).1.ne').add
     ((continuous_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp hU.1.continuous).mul hcovY_c))).continuousOn.div
       (hU.1.continuous.norm.pow 2).continuousOn hP2_ne)).neg
  have hc₀_c : ContinuousOn c₀ O :=
    (hc.1.continuous.continuousOn.div hc.2.1.continuous.continuousOn
      fun z hz => (hc.2.2.2.2.2 z (subset_closure (hO_sub hz))).2.1.ne').mul
      (hU.1.continuous.norm.pow 2).continuousOn
  have hc₀_pos : ∀ z ∈ O, 0 < c₀ z := fun z hz =>
    mul_pos (div_pos (hc.2.2.2.2.2 z (subset_closure (hO_sub hz))).1
      (hc.2.2.2.2.2 z (subset_closure (hO_sub hz))).2.1) (pow_pos (norm_pos_iff.mpr (hO_ne z hz)) 2)
  have hb_cd : ContDiff ℝ smTop b := hc.2.1.mul (contDiff_B hU)
  let Z : Set ℂ := {z ∈ O | b z = 0}
  let Pset : Set ℂ := {z ∈ O | 0 < b z}
  have hZ_open : IsOpen Z := isOpen_iff_mem_nhds.mpr fun z hz => by
    obtain ⟨r, hr, hr_sub, h0⟩ := hopf_strong_min_principle hOo hb_cd hc₁_c hc₂_c hc₀_c hc₀_pos
      (fun w hw => hb_nn w (hO_sub hw))
      (fun w hw => b_pde_where_P_ne hΩ hc hH hU hel (hO_sub hw) (hO_ne w hw)) hz.1 hz.2
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) fun w hw => ⟨hr_sub hw, h0 w hw⟩
  have hP_open : IsOpen Pset := hOo.inter (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) hb_cd.continuous)
  by_contra hle; push Not at hle
  have hz₂_Z : z₂ ∈ Z := ⟨hz₂, le_antisymm hle (hb_nn z₂ (hO_sub hz₂))⟩
  obtain ⟨w, _, hwZ, hwP⟩ := hO_conn Z Pset hZ_open hP_open
    (fun w hw => (lt_or_eq_of_le (hb_nn w (hO_sub hw))).elim (fun h => Or.inr ⟨hw, h⟩) (fun h => Or.inl ⟨hw, h.symm⟩))
    ⟨z₂, hz₂, hz₂_Z⟩ ⟨z₁, hz₁, hz₁, hb₁⟩
  linarith only [hwZ.2, hwP.2]

private lemma b_pde_rotate_trans {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hel : LocalEL Ω k a s q H U)
    (z₀ : ℂ) (θ₀ : ℝ) :
    let e : ℂ := Complex.exp (Complex.I * (θ₀ : ℂ))
    let T : ℂ → ℂ := fun z => z₀ + e * z
    let b : ℂ → ℝ := fun w => a w * B U w
    let bT : ℂ → ℝ := fun z => b (T z)
    let u1 : ℂ → ℝ := fun w => (starRingEnd ℂ (U.1 w) * covX U w).re
    let v1 : ℂ → ℝ := fun w => (starRingEnd ℂ (U.1 w) * covY U w).re
    let c₁ : ℂ → ℝ := fun w => -(dx k w / k w + 2 * u1 w / ‖U.1 w‖ ^ 2)
    let c₂ : ℂ → ℝ := fun w => -(dy k w / k w + 2 * v1 w / ‖U.1 w‖ ^ 2)
    let c₀ : ℂ → ℝ := fun w => k w / a w * ‖U.1 w‖ ^ 2
    let c₁T : ℂ → ℝ := fun z => e.re * c₁ (T z) + e.im * c₂ (T z)
    let c₂T : ℂ → ℝ := fun z => -e.im * c₁ (T z) + e.re * c₂ (T z)
    ContDiff ℝ smTop bT ∧
    (∀ z, c₁T z ^ 2 + c₂T z ^ 2 = c₁ (T z) ^ 2 + c₂ (T z) ^ 2) ∧
    (∀ z, T z ∈ Ω → U.1 (T z) ≠ 0 →
      dx (dx bT) z + dy (dy bT) z + c₁T z * dx bT z + c₂T z * dy bT z - c₀ (T z) * bT z = 0) := by
  intro e T b bT u1 v1 c₁ c₂ c₀ c₁T c₂T
  have hb_cd : ContDiff ℝ smTop b := hc.2.1.mul (contDiff_B hU)
  have hT_cd : ContDiff ℝ smTop T := contDiff_const.add (contDiff_const.mul contDiff_id)
  have he2 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have : ‖e‖ = 1 := by dsimp [e]; rw [Complex.norm_exp]; simp
    have hns : ‖e‖ ^ 2 = e.re ^ 2 + e.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith only [this, hns]
  have hchain : ∀ {g : ℂ → ℝ}, ContDiff ℝ smTop g → ∀ z : ℂ,
      dx (fun w => g (T w)) z = e.re * dx g (T z) + e.im * dy g (T z) ∧
      dy (fun w => g (T w)) z = -e.im * dx g (T z) + e.re * dy g (T z) := fun {g} hg z => by
    have hfd_T : HasFDerivAt T (e • ContinuousLinearMap.id ℝ ℂ) z := by
      have h1 : HasFDerivAt (fun w : ℂ => e * w) (e • ContinuousLinearMap.id ℝ ℂ) z :=
        ((hasFDerivAt_const e z).mul (hasFDerivAt_id z)).congr_fderiv (by ext w; simp [smul_eq_mul])
      exact h1.const_add z₀
    have hfd_g := (hg.differentiable smTop_ne_zero (T z)).hasFDerivAt
    have hcomp := hfd_g.comp z hfd_T
    have he1 : e * 1 = e.re • (1 : ℂ) + e.im • Complex.I := by apply Complex.ext <;> simp
    have heI : e * Complex.I = (-e.im) • (1 : ℂ) + e.re • Complex.I := by apply Complex.ext <;> simp
    constructor
    · rw [show dx (fun w => g (T w)) z = fderiv ℝ (g ∘ T) z 1 from dx_eq_fderiv hcomp.differentiableAt,
          hcomp.fderiv, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul, he1, map_add, map_smul, map_smul,
          ← dx_eq_fderiv hfd_g.differentiableAt, ← dy_eq_fderiv hfd_g.differentiableAt]; simp [smul_eq_mul]
    · rw [show dy (fun w => g (T w)) z = fderiv ℝ (g ∘ T) z Complex.I from dy_eq_fderiv hcomp.differentiableAt,
          hcomp.fderiv, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul, heI, map_add, map_smul, map_smul,
          ← dx_eq_fderiv hfd_g.differentiableAt, ← dy_eq_fderiv hfd_g.differentiableAt]; simp [smul_eq_mul]
  refine ⟨hb_cd.comp hT_cd, fun z => by dsimp [c₁T, c₂T]; linear_combination (c₁ (T z) ^ 2 + c₂ (T z) ^ 2) * he2,
    fun z hz hPz => ?_⟩
  have hdx_bT : dx bT = fun w => e.re * dx b (T w) + e.im * dy b (T w) := funext fun w => (hchain hb_cd w).1
  have hdy_bT : dy bT = fun w => -e.im * dx b (T w) + e.re * dy b (T w) := funext fun w => (hchain hb_cd w).2
  have hdx_lin : ∀ {f1 f2 : ℂ → ℝ} (α β : ℝ), ContDiff ℝ smTop f1 → ContDiff ℝ smTop f2 →
      dx (fun w => α * f1 w + β * f2 w) z = α * dx f1 z + β * dx f2 z := fun {f1 f2} α β hf1 hf2 => by
    have hfd := ((hf1.differentiable smTop_ne_zero z).hasFDerivAt.const_mul α).add
      ((hf2.differentiable smTop_ne_zero z).hasFDerivAt.const_mul β)
    have hfun : (fun w => α * f1 w + β * f2 w) = (fun y => α * f1 y) + (fun y => β * f2 y) := rfl
    rw [hfun, dx_eq_fderiv hfd.differentiableAt, hfd.fderiv, add_apply, smul_apply, smul_apply,
        ← dx_eq_fderiv (hf1.differentiable smTop_ne_zero z), ← dx_eq_fderiv (hf2.differentiable smTop_ne_zero z)]
    simp [smul_eq_mul]
  have hdy_lin : ∀ {f1 f2 : ℂ → ℝ} (α β : ℝ), ContDiff ℝ smTop f1 → ContDiff ℝ smTop f2 →
      dy (fun w => α * f1 w + β * f2 w) z = α * dy f1 z + β * dy f2 z := fun {f1 f2} α β hf1 hf2 => by
    have hfd := ((hf1.differentiable smTop_ne_zero z).hasFDerivAt.const_mul α).add
      ((hf2.differentiable smTop_ne_zero z).hasFDerivAt.const_mul β)
    have hfun : (fun w => α * f1 w + β * f2 w) = (fun y => α * f1 y) + (fun y => β * f2 y) := rfl
    rw [hfun, dy_eq_fderiv hfd.differentiableAt, hfd.fderiv, add_apply, smul_apply, smul_apply,
        ← dy_eq_fderiv (hf1.differentiable smTop_ne_zero z), ← dy_eq_fderiv (hf2.differentiable smTop_ne_zero z)]
    simp [smul_eq_mul]
  have hxx : dx (dx bT) z = e.re ^ 2 * dx (dx b) (T z) + e.re * e.im * dx (dy b) (T z) +
      e.im * e.re * dy (dx b) (T z) + e.im ^ 2 * dy (dy b) (T z) := by
    rw [hdx_bT, hdx_lin e.re e.im (f1 := fun w => dx b (T w)) (f2 := fun w => dy b (T w))
          ((contDiff_dx hb_cd).comp hT_cd) ((contDiff_dy hb_cd).comp hT_cd),
        (hchain (contDiff_dx hb_cd) z).1, (hchain (contDiff_dy hb_cd) z).1]; ring
  have hyy : dy (dy bT) z = e.im ^ 2 * dx (dx b) (T z) - e.im * e.re * dx (dy b) (T z) -
      e.re * e.im * dy (dx b) (T z) + e.re ^ 2 * dy (dy b) (T z) := by
    rw [hdy_bT, hdy_lin (-e.im) e.re (f1 := fun w => dx b (T w)) (f2 := fun w => dy b (T w))
          ((contDiff_dx hb_cd).comp hT_cd) ((contDiff_dy hb_cd).comp hT_cd),
        (hchain (contDiff_dx hb_cd) z).2, (hchain (contDiff_dy hb_cd) z).2]; ring
  have hcomm : dx (dy b) (T z) = dy (dx b) (T z) := IntProj.dx_dy_comm hb_cd (T z)
  have hdx0 := congrFun hdx_bT z; have hdy0 := congrFun hdy_bT z
  have hpde := b_pde_where_P_ne hΩ hc hH hU hel hz hPz
  rw [hxx, hyy, hcomm, hdx0, hdy0]; dsimp [c₁T, c₂T, c₁, c₂, c₀, u1, v1, bT]
  linear_combination (dx (dx b) (T z) + dy (dy b) (T z) +
    -(dx k (T z) / k (T z) + 2 * (starRingEnd ℂ (U.1 (T z)) * covX U (T z)).re / ‖U.1 (T z)‖ ^ 2) * dx b (T z) +
    -(dy k (T z) / k (T z) + 2 * (starRingEnd ℂ (U.1 (T z)) * covY U (T z)).re / ‖U.1 (T z)‖ ^ 2) * dy b (T z)) * he2 + hpde

/-- Final step of `cone_lower_bound_equal_mod`: apply `cone_lower_bound_origin` in rotated coordinates. -/
private lemma cone_equal_mod_finish {Ω U_sec : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hel : LocalEL Ω k a s q H U)
    (hb_nn : ∀ z ∈ Ω, 0 ≤ a z * B U z)
    {z₀ : ℂ} {m : ℕ} {c R θ_mid α_sec r₁ δ_θ Ku Kux Kuy Kv Kvx Kvy : ℝ}
    (hR : 0 < R) (hm : 1 ≤ m) (hc_pos : 0 < c) (hα_pos : 0 < α_sec)
    (hr₁_pos : 0 < r₁) (hr₁_le_R : r₁ ≤ R) (hδθ_pos : 0 < δ_θ) (hmδ_le : (m : ℝ) * δ_θ ≤ Real.pi / 8)
    (hKu : 0 ≤ Ku) (hKux : 0 ≤ Kux) (hKuy : 0 ≤ Kuy) (hKv : 0 ≤ Kv) (hKvx : 0 ≤ Kvx) (hKvy : 0 ≤ Kvy)
    (hcl_sub : Metric.closedBall z₀ R ⊆ Ω)
    (hO_u : ∀ w : ℂ, ‖w‖ ≤ R → |(U.1 (z₀ + w)).re| ≤ Ku * ‖w‖ ^ m)
    (hO_v : ∀ w : ℂ, ‖w‖ ≤ R → |(U.1 (z₀ + w)).im| ≤ Kv * ‖w‖ ^ m)
    (hO_ux : ∀ w : ℂ, ‖w‖ ≤ R → |dx (fun z => (U.1 z).re) (z₀ + w)| ≤ Kux * ‖w‖ ^ (m - 1))
    (hO_uy : ∀ w : ℂ, ‖w‖ ≤ R → |dy (fun z => (U.1 z).re) (z₀ + w)| ≤ Kuy * ‖w‖ ^ (m - 1))
    (hO_vx : ∀ w : ℂ, ‖w‖ ≤ R → |dx (fun z => (U.1 z).im) (z₀ + w)| ≤ Kvx * ‖w‖ ^ (m - 1))
    (hO_vy : ∀ w : ℂ, ‖w‖ ≤ R → |dy (fun z => (U.1 z).im) (z₀ + w)| ≤ Kvy * ‖w‖ ^ (m - 1))
    (hUsec_sub : U_sec ⊆ Ω)
    (hUsec_u : ∀ z ∈ U_sec, (c / 2 * Real.sin ((m : ℝ) * δ_θ / 2)) * ‖z - z₀‖ ^ m ≤ |(U.1 z).re|)
    (hUsec_ne : ∀ z ∈ U_sec, U.1 z ≠ 0)
    (hUsec_bpos : ∀ z ∈ U_sec, 0 < a z * B U z)
    (hP_to_Usec : ∀ r θ : ℝ, 0 < r → r < r₁ → θ_mid - α_sec < θ → θ < θ_mid + α_sec →
      z₀ + Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ) ∈ U_sec) :
    ∃ (θ : ℝ) (r₂ c_v : ℝ) (L : ℕ), 0 < r₂ ∧ 0 < c_v ∧ 1 ≤ L ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ r₂ → c_v * ρ ^ L ≤ a (z₀ + Complex.exp (Complex.I * (θ : ℂ)) * (ρ : ℂ)) *
        B U (z₀ + Complex.exp (Complex.I * (θ : ℂ)) * (ρ : ℂ))) := by
  let u : ℂ → ℝ := fun z => (U.1 z).re
  let v : ℂ → ℝ := fun z => (U.1 z).im
  have hu := contDiff_re hU.1; have hv := contDiff_im hU.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs_half_pos : 0 < Real.sin ((m : ℝ) * δ_θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith only [hmδ_le, Real.pi_pos])
  let δ_c : ℝ := min (α_sec / 2) (Real.pi / 8)
  have hδc_pos : 0 < δ_c := lt_min (half_pos hα_pos) (by positivity)
  have hδc_lt : δ_c < Real.pi / 4 := (min_le_right _ _).trans_lt (by linarith only [Real.pi_pos])
  have hδc_lt_α : δ_c < α_sec := (min_le_left _ _).trans_lt (half_lt_self hα_pos)
  let r₂ : ℝ := r₁ / 2
  have hr₂_pos : 0 < r₂ := half_pos hr₁_pos
  let e : ℂ := Complex.exp (Complex.I * (θ_mid : ℂ))
  let T : ℂ → ℂ := fun z => z₀ + e * z
  let u1 : ℂ → ℝ := fun w => (starRingEnd ℂ (U.1 w) * covX U w).re
  let v1 : ℂ → ℝ := fun w => (starRingEnd ℂ (U.1 w) * covY U w).re
  let c₁ : ℂ → ℝ := fun w => -(dx k w / k w + 2 * u1 w / ‖U.1 w‖ ^ 2)
  let c₂ : ℂ → ℝ := fun w => -(dy k w / k w + 2 * v1 w / ‖U.1 w‖ ^ 2)
  let c₀ : ℂ → ℝ := fun w => k w / a w * ‖U.1 w‖ ^ 2
  let c₁T : ℂ → ℝ := fun z => e.re * c₁ (T z) + e.im * c₂ (T z)
  let c₂T : ℂ → ℝ := fun z => -e.im * c₁ (T z) + e.re * c₂ (T z)
  obtain ⟨hbT_cd, hcd_eq, hpde_T⟩ := b_pde_rotate_trans hΩ hc hH hU hel z₀ θ_mid
  have hT_in_sec : ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ r₂ → |Real.arctan (z.im / z.re)| ≤ δ_c → T z ∈ U_sec := by
    intro z hre hnr hat
    let Δ : ℝ := Real.arctan (z.im / z.re)
    have hcos_p : 0 < Real.cos Δ := Real.cos_pos_of_mem_Ioo ⟨by linarith only [(abs_le.mp hat).1, hδc_lt, Real.pi_pos], by linarith only [(abs_le.mp hat).2, hδc_lt, Real.pi_pos]⟩
    have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 => by rw [h0] at hre; simp at hre
    have hz_eq : z = Complex.exp (Complex.I * (Δ : ℂ)) * (‖z‖ : ℂ) := by
      have hr_eq : ‖z‖ = z.re / Real.cos Δ := by
        dsimp [Δ]; rw [Real.cos_arctan]
        have hns : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
          have hsq' : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [← hsq', Real.sqrt_sq (norm_nonneg z)]
        have hsq : Real.sqrt (1 + (z.im / z.re) ^ 2) = Real.sqrt (z.re ^ 2 + z.im ^ 2) / z.re := by
          rw [show 1 + (z.im / z.re) ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.re ^ 2 by field_simp [hre.ne'],
              Real.sqrt_div (by positivity), Real.sqrt_sq hre.le]
        rw [hns, hsq]; field_simp [hre.ne']
      apply Complex.ext
      · simp only [show Complex.I * (Δ : ℂ) = (Δ : ℂ) * Complex.I by ring, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, hr_eq]
        field_simp [hcos_p.ne']
      · simp only [show Complex.I * (Δ : ℂ) = (Δ : ℂ) * Complex.I by ring, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.exp_ofReal_mul_I_im, hr_eq]
        symm
        calc Real.sin Δ * (z.re / Real.cos Δ) = z.re * Real.tan Δ := by rw [Real.tan_eq_sin_div_cos]; ring
          _ = z.re * (z.im / z.re) := by rw [Real.tan_arctan]
          _ = z.im := mul_div_cancel₀ _ hre.ne'
    have hmem := hP_to_Usec ‖z‖ (θ_mid + Δ) hr0
      (by dsimp [r₂] at hnr; linarith only [hnr, hr₁_pos])
      (by linarith only [(abs_le.mp hat).1, hδc_lt_α])
      (by linarith only [(abs_le.mp hat).2, hδc_lt_α])
    have heq_z : z₀ + Complex.exp (Complex.I * ((θ_mid + Δ : ℝ) : ℂ)) * (‖z‖ : ℂ) = T z := by
      dsimp [T, e]; conv_rhs => rw [hz_eq]
      rw [← mul_assoc, ← Complex.exp_add]
      have hsum : Complex.I * (θ_mid : ℂ) + Complex.I * (Δ : ℂ) = Complex.I * ((θ_mid + Δ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsum]
    rwa [heq_z] at hmem
  have hbd_on : ∀ {g : ℂ → ℝ}, ContinuousOn g (Metric.closedBall z₀ R) →
      ∃ M ≥ 0, ∀ w ∈ Metric.closedBall z₀ R, |g w| ≤ M := fun {g} hg => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hg
    exact ⟨max M 0, le_max_right _ _, fun w hw =>
      (by simpa [Real.norm_eq_abs] using hM w hw : |g w| ≤ M).trans (le_max_left _ _)⟩
  have hkc : ∀ w ∈ Metric.closedBall z₀ R, k w ≠ 0 := fun w hw => (hc.2.2.2.2.2 w (subset_closure (hcl_sub hw))).1.ne'
  have hac : ∀ w ∈ Metric.closedBall z₀ R, a w ≠ 0 := fun w hw => (hc.2.2.2.2.2 w (subset_closure (hcl_sub hw))).2.1.ne'
  obtain ⟨Mc0, hMc0_nn, hMc0⟩ := hbd_on ((hc.1.continuous.continuousOn.div hc.2.1.continuous.continuousOn hac).mul (hU.1.continuous.norm.pow 2).continuousOn)
  obtain ⟨Mkx, hMkx_nn, hMkx⟩ := hbd_on ((contDiff_dx hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn hkc)
  obtain ⟨Mky, hMky_nn, hMky⟩ := hbd_on ((contDiff_dy hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn hkc)
  let c_lo : ℝ := c / 2 * Real.sin ((m : ℝ) * δ_θ / 2)
  have hclo_pos : 0 < c_lo := mul_pos (half_pos hc_pos) hs_half_pos
  let C_0 : ℝ := Mc0 * R ^ 2
  let C_d : ℝ := (Mkx + Mky) * R + 2 * ((Ku * (Kux + Kuy) + Kv * (Kvx + Kvy)) / c_lo ^ 2)
  have hT_norm : ∀ z : ℂ, ‖T z - z₀‖ = ‖z‖ := fun z => by
    dsimp [T, e]; rw [add_sub_cancel_left, norm_mul, Complex.norm_exp]; simp
  have hT_cb : ∀ z : ℂ, ‖z‖ ≤ r₂ → T z ∈ Metric.closedBall z₀ R := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm, hT_norm]; dsimp [r₂] at hz; linarith only [hz, hr₁_pos, hr₁_le_R]
  have hu_deriv_bd : ∀ w : ℂ, ‖w‖ ≤ R →
      |u1 (z₀ + w)| ≤ (Ku * Kux + Kv * Kvx) * ‖w‖ ^ (2 * m - 1) ∧
      |v1 (z₀ + w)| ≤ (Ku * Kuy + Kv * Kvy) * ‖w‖ ^ (2 * m - 1) := by
    intro w hw
    have hpow : ‖w‖ ^ m * ‖w‖ ^ (m - 1) = ‖w‖ ^ (2 * m - 1) := by rw [← pow_add]; congr 1; omega
    have hre_cx : u1 (z₀ + w) = u (z₀ + w) * dx u (z₀ + w) + v (z₀ + w) * dx v (z₀ + w) := by
      have hdr : deriv (fun t : ℝ => U.1 ((z₀ + w) + (t : ℂ))) 0 = ⟨dx u (z₀ + w), dx v (z₀ + w)⟩ := by
        rw [deriv_x_eq_fderiv (hU.1.differentiable smTop_ne_zero _)]
        apply Complex.ext
        · rw [dx_eq_fderiv (hu.differentiable smTop_ne_zero _)]
          exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.reCLM.hasFDerivAt.comp _ (hU.1.differentiable smTop_ne_zero _).hasFDerivAt).fderiv).symm
        · rw [dx_eq_fderiv (hv.differentiable smTop_ne_zero _)]
          exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.imCLM.hasFDerivAt.comp _ (hU.1.differentiable smTop_ne_zero _).hasFDerivAt).fderiv).symm
      dsimp [u1, covX]; rw [hdr]
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; dsimp [u, v]; ring
    have hre_cy : v1 (z₀ + w) = u (z₀ + w) * dy u (z₀ + w) + v (z₀ + w) * dy v (z₀ + w) := by
      have hdr : deriv (fun t : ℝ => U.1 ((z₀ + w) + Complex.I * (t : ℂ))) 0 = ⟨dy u (z₀ + w), dy v (z₀ + w)⟩ := by
        rw [deriv_y_eq_fderiv (hU.1.differentiable smTop_ne_zero _)]
        apply Complex.ext
        · rw [dy_eq_fderiv (hu.differentiable smTop_ne_zero _)]
          exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.reCLM.hasFDerivAt.comp _ (hU.1.differentiable smTop_ne_zero _).hasFDerivAt).fderiv).symm
        · rw [dy_eq_fderiv (hv.differentiable smTop_ne_zero _)]
          exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.imCLM.hasFDerivAt.comp _ (hU.1.differentiable smTop_ne_zero _).hasFDerivAt).fderiv).symm
      dsimp [v1, covY]; rw [hdr]
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; dsimp [u, v]; ring
    constructor
    · rw [hre_cx]
      have h1 := mul_le_mul (hO_u w hw) (hO_ux w hw) (abs_nonneg _) (mul_nonneg hKu (pow_nonneg (norm_nonneg w) m))
      have h2 := mul_le_mul (hO_v w hw) (hO_vx w hw) (abs_nonneg _) (mul_nonneg hKv (pow_nonneg (norm_nonneg w) m))
      have ht := abs_add_le (u (z₀ + w) * dx u (z₀ + w)) (v (z₀ + w) * dx v (z₀ + w))
      simp only [abs_mul] at ht
      calc _ ≤ (Ku * ‖w‖ ^ m) * (Kux * ‖w‖ ^ (m - 1)) + (Kv * ‖w‖ ^ m) * (Kvx * ‖w‖ ^ (m - 1)) := by linarith only [ht, h1, h2]
        _ = (Ku * Kux + Kv * Kvx) * (‖w‖ ^ m * ‖w‖ ^ (m - 1)) := by ring
        _ = _ := by rw [hpow]
    · rw [hre_cy]
      have h1 := mul_le_mul (hO_u w hw) (hO_uy w hw) (abs_nonneg _) (mul_nonneg hKu (pow_nonneg (norm_nonneg w) m))
      have h2 := mul_le_mul (hO_v w hw) (hO_vy w hw) (abs_nonneg _) (mul_nonneg hKv (pow_nonneg (norm_nonneg w) m))
      have ht := abs_add_le (u (z₀ + w) * dy u (z₀ + w)) (v (z₀ + w) * dy v (z₀ + w))
      simp only [abs_mul] at ht
      calc _ ≤ (Ku * ‖w‖ ^ m) * (Kuy * ‖w‖ ^ (m - 1)) + (Kv * ‖w‖ ^ m) * (Kvy * ‖w‖ ^ (m - 1)) := by linarith only [ht, h1, h2]
        _ = (Ku * Kuy + Kv * Kvy) * (‖w‖ ^ m * ‖w‖ ^ (m - 1)) := by ring
        _ = _ := by rw [hpow]
  have hCd_nn : 0 ≤ C_d := add_nonneg (mul_nonneg (add_nonneg hMkx_nn hMky_nn) hR.le)
    (mul_nonneg (by norm_num) (div_nonneg (add_nonneg (mul_nonneg hKu (add_nonneg hKux hKuy))
      (mul_nonneg hKv (add_nonneg hKvx hKvy))) (sq_nonneg c_lo)))
  have hC0_nn : 0 ≤ C_0 := mul_nonneg hMc0_nn (sq_nonneg R)
  have hc0_pos_fn : ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ r₂ → |Real.arctan (z.im / z.re)| ≤ δ_c → 0 < c₀ (T z) := fun z hre hnr hat => by
    have hs := hT_in_sec z hre hnr hat
    exact mul_pos (div_pos (hc.2.2.2.2.2 _ (subset_closure (hUsec_sub hs))).1
      (hc.2.2.2.2.2 _ (subset_closure (hUsec_sub hs))).2.1) (pow_pos (norm_pos_iff.mpr (hUsec_ne _ hs)) 2)
  have hc0_le_fn : ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ r₂ → |Real.arctan (z.im / z.re)| ≤ δ_c → c₀ (T z) ≤ C_0 / ‖z‖ ^ 2 := fun z hre hnr _ => by
    have hcb := hT_cb z hnr
    have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 => by rw [h0] at hre; simp at hre
    have hle : ‖z‖ ≤ R := by dsimp [r₂] at hnr; linarith only [hnr, hr₁_pos, hr₁_le_R]
    rw [le_div_iff₀ (pow_pos hr0 2)]
    exact mul_le_mul ((le_abs_self _).trans (hMc0 _ hcb)) (by nlinarith only [hle, hr0]) (sq_nonneg _) hMc0_nn
  have hcd_le_fn : ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ r₂ → |Real.arctan (z.im / z.re)| ≤ δ_c → c₁T z ^ 2 + c₂T z ^ 2 ≤ C_d ^ 2 / ‖z‖ ^ 2 := fun z hre hnr hat => by
    have hs := hT_in_sec z hre hnr hat
    have hcb := hT_cb z hnr
    have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 => by rw [h0] at hre; simp at hre
    have hle : ‖z‖ ≤ R := by dsimp [r₂] at hnr; linarith only [hnr, hr₁_pos, hr₁_le_R]
    have hP_lo : c_lo * ‖z‖ ^ m ≤ ‖U.1 (T z)‖ := by
      have h1 := hUsec_u (T z) hs; rw [hT_norm z] at h1
      exact h1.trans (Complex.abs_re_le_norm _)
    have hP2_lo : c_lo ^ 2 * ‖z‖ ^ (2 * m) ≤ ‖U.1 (T z)‖ ^ 2 := by
      have hnn : 0 ≤ c_lo * ‖z‖ ^ m := mul_nonneg hclo_pos.le (pow_nonneg hr0.le m)
      have heq_sq : (c_lo * ‖z‖ ^ m) ^ 2 = c_lo ^ 2 * ‖z‖ ^ (2 * m) := by
        rw [mul_pow, ← pow_mul, mul_comm m 2]
      calc c_lo ^ 2 * ‖z‖ ^ (2 * m) = (c_lo * ‖z‖ ^ m) ^ 2 := heq_sq.symm
        _ ≤ ‖U.1 (T z)‖ ^ 2 := by nlinarith only [hP_lo, hnn]
    have hP2_pos : 0 < ‖U.1 (T z)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hUsec_ne _ hs))
    have hd_bd := hu_deriv_bd (T z - z₀) (by rw [hT_norm]; exact hle)
    rw [add_sub_cancel, hT_norm] at hd_bd
    have hpow : ‖z‖ ^ (2 * m - 1) * ‖z‖ = ‖z‖ ^ (2 * m) := by
      conv_rhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
    have hpos_den : 0 < c_lo ^ 2 * ‖z‖ ^ (2 * m) := mul_pos (sq_pos_of_pos hclo_pos) (pow_pos hr0 _)
    have hc1_bd : |c₁ (T z)| ≤ (Mkx * R + 2 * (Ku * Kux + Kv * Kvx) / c_lo ^ 2) / ‖z‖ := by
      rw [le_div_iff₀ hr0]; dsimp [c₁]; rw [abs_neg]
      have h1 : |dx k (T z) / k (T z)| * ‖z‖ ≤ Mkx * R := mul_le_mul (hMkx _ hcb) hle hr0.le hMkx_nn
      have h2 : |2 * u1 (T z) / ‖U.1 (T z)‖ ^ 2| * ‖z‖ ≤ 2 * (Ku * Kux + Kv * Kvx) / c_lo ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hP2_pos]
        have hnum : 2 * |u1 (T z)| ≤ 2 * ((Ku * Kux + Kv * Kvx) * ‖z‖ ^ (2 * m - 1)) :=
          mul_le_mul_of_nonneg_left hd_bd.1 two_pos.le
        have hnum_nn : 0 ≤ 2 * ((Ku * Kux + Kv * Kvx) * ‖z‖ ^ (2 * m - 1)) :=
          mul_nonneg two_pos.le (mul_nonneg (add_nonneg (mul_nonneg hKu hKux) (mul_nonneg hKv hKvx)) (pow_nonneg hr0.le _))
        calc 2 * |u1 (T z)| / ‖U.1 (T z)‖ ^ 2 * ‖z‖
            ≤ 2 * ((Ku * Kux + Kv * Kvx) * ‖z‖ ^ (2 * m - 1)) / (c_lo ^ 2 * ‖z‖ ^ (2 * m)) * ‖z‖ :=
              mul_le_mul_of_nonneg_right (div_le_div₀ hnum_nn hnum hpos_den hP2_lo) hr0.le
          _ = (2 * (Ku * Kux + Kv * Kvx) * (‖z‖ ^ (2 * m - 1) * ‖z‖)) / (c_lo ^ 2 * ‖z‖ ^ (2 * m)) := by ring
          _ = 2 * (Ku * Kux + Kv * Kvx) / c_lo ^ 2 := by rw [hpow]; field_simp [hclo_pos.ne', (pow_pos hr0 (2 * m)).ne']
      have ht := mul_le_mul_of_nonneg_right (abs_add_le (dx k (T z) / k (T z)) (2 * u1 (T z) / ‖U.1 (T z)‖ ^ 2)) hr0.le
      linarith only [ht, h1, h2]
    have hc2_bd : |c₂ (T z)| ≤ (Mky * R + 2 * (Ku * Kuy + Kv * Kvy) / c_lo ^ 2) / ‖z‖ := by
      rw [le_div_iff₀ hr0]; dsimp [c₂]; rw [abs_neg]
      have h1 : |dy k (T z) / k (T z)| * ‖z‖ ≤ Mky * R := mul_le_mul (hMky _ hcb) hle hr0.le hMky_nn
      have h2 : |2 * v1 (T z) / ‖U.1 (T z)‖ ^ 2| * ‖z‖ ≤ 2 * (Ku * Kuy + Kv * Kvy) / c_lo ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hP2_pos]
        have hnum : 2 * |v1 (T z)| ≤ 2 * ((Ku * Kuy + Kv * Kvy) * ‖z‖ ^ (2 * m - 1)) :=
          mul_le_mul_of_nonneg_left hd_bd.2 two_pos.le
        have hnum_nn : 0 ≤ 2 * ((Ku * Kuy + Kv * Kvy) * ‖z‖ ^ (2 * m - 1)) :=
          mul_nonneg two_pos.le (mul_nonneg (add_nonneg (mul_nonneg hKu hKuy) (mul_nonneg hKv hKvy)) (pow_nonneg hr0.le _))
        calc 2 * |v1 (T z)| / ‖U.1 (T z)‖ ^ 2 * ‖z‖
            ≤ 2 * ((Ku * Kuy + Kv * Kvy) * ‖z‖ ^ (2 * m - 1)) / (c_lo ^ 2 * ‖z‖ ^ (2 * m)) * ‖z‖ :=
              mul_le_mul_of_nonneg_right (div_le_div₀ hnum_nn hnum hpos_den hP2_lo) hr0.le
          _ = (2 * (Ku * Kuy + Kv * Kvy) * (‖z‖ ^ (2 * m - 1) * ‖z‖)) / (c_lo ^ 2 * ‖z‖ ^ (2 * m)) := by ring
          _ = 2 * (Ku * Kuy + Kv * Kvy) / c_lo ^ 2 := by rw [hpow]; field_simp [hclo_pos.ne', (pow_pos hr0 (2 * m)).ne']
      have ht := mul_le_mul_of_nonneg_right (abs_add_le (dy k (T z) / k (T z)) (2 * v1 (T z) / ‖U.1 (T z)‖ ^ 2)) hr0.le
      linarith only [ht, h1, h2]
    rw [hcd_eq z]
    have hsum_le : |c₁ (T z)| + |c₂ (T z)| ≤ C_d / ‖z‖ := by
      dsimp [C_d]
      refine (add_le_add hc1_bd hc2_bd).trans ?_
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hr0.le
      have : 2 * (Ku * Kux + Kv * Kvx) / c_lo ^ 2 + 2 * (Ku * Kuy + Kv * Kvy) / c_lo ^ 2 =
          2 * ((Ku * (Kux + Kuy) + Kv * (Kvx + Kvy)) / c_lo ^ 2) := by ring
      linarith only [this]
    have hsq : c₁ (T z) ^ 2 + c₂ (T z) ^ 2 ≤ (|c₁ (T z)| + |c₂ (T z)|) ^ 2 := by
      rw [show c₁ (T z) ^ 2 = |c₁ (T z)| ^ 2 from (sq_abs _).symm,
          show c₂ (T z) ^ 2 = |c₂ (T z)| ^ 2 from (sq_abs _).symm]
      nlinarith only [abs_nonneg (c₁ (T z)), abs_nonneg (c₂ (T z))]
    calc c₁ (T z) ^ 2 + c₂ (T z) ^ 2 ≤ (|c₁ (T z)| + |c₂ (T z)|) ^ 2 := hsq
      _ ≤ (C_d / ‖z‖) ^ 2 := by nlinarith only [hsum_le, abs_nonneg (c₁ (T z)), abs_nonneg (c₂ (T z))]
      _ = C_d ^ 2 / ‖z‖ ^ 2 := div_pow _ _ _
  obtain ⟨c_v, L, hcv_pos, hL_ge1, hcv⟩ := cone_lower_bound_origin (R₂ := r₂) (δ := δ_c) (C_d := C_d) (C_0 := C_0)
    hr₂_pos hδc_pos hδc_lt hCd_nn hC0_nn hbT_cd
    (fun z hre hnr hat => hb_nn (T z) (hUsec_sub (hT_in_sec z hre hnr hat)))
    (fun z hre hnr hat => hUsec_bpos (T z) (hT_in_sec z hre hnr.le hat))
    (fun z hre hnr hat => hc0_pos_fn z hre hnr.le hat.le)
    (fun z hre hnr hat => hc0_le_fn z hre hnr.le hat.le)
    (fun z hre hnr hat => hcd_le_fn z hre hnr.le hat.le)
    (fun z hre hnr hat => by
      have hs := hT_in_sec z hre hnr.le hat.le
      exact hpde_T z (hUsec_sub hs) (hUsec_ne _ hs))
  exact ⟨θ_mid, r₂, c_v, L, hr₂_pos, hcv_pos, hL_ge1, hcv⟩

/-- Elementary cone positivity + polynomial lower bound `b(z₀ + ρ e^{i θ_mid}) ≥ c_v ρ^L`
    when `‖C‖ = ‖D‖` (`v_c = 0`, `u_c = c e^{i φ₀}`, `c > 0`, `m ≥ 1`). -/
lemma cone_lower_bound_equal_mod {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hel : LocalEL Ω k a s q H U)
    (hb_nn : ∀ z ∈ Ω, 0 ≤ a z * B U z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hz₀_fr : z₀ ∈ frontier {z ∈ Ω | a z * B U z = 0})
    {m : ℕ} (hm : 1 ≤ m) {c φ₀ : ℝ} (hc_pos : 0 < c)
    (hvan : ∀ i j : ℕ, i + j < m → dxy i j (fun z => (U.1 z).re) z₀ = 0 ∧
      dxy i j (fun z => (U.1 z).im) z₀ = 0)
    (huc : ∀ w : ℂ, dirPow m (fun z => (U.1 z).re) w z₀ / (Nat.factorial m : ℝ) =
      ((c : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) * w ^ m).re) :
    ∃ (θ_mid r₂ c_v : ℝ) (L : ℕ), 0 < r₂ ∧ 0 < c_v ∧ 1 ≤ L ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ r₂ → c_v * ρ ^ L ≤ a (z₀ + Complex.exp (Complex.I * (θ_mid : ℂ)) * (ρ : ℂ)) *
        B U (z₀ + Complex.exp (Complex.I * (θ_mid : ℂ)) * (ρ : ℂ))) := by
  let u : ℂ → ℝ := fun z => (U.1 z).re
  let v : ℂ → ℝ := fun z => (U.1 z).im
  let u_c : ℂ := (c : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))
  let b : ℂ → ℝ := fun z => a z * B U z
  have hu := contDiff_re hU.1; have hv := contDiff_im hU.1
  have hb_cd : ContDiff ℝ smTop b := hc.2.1.mul (contDiff_B hU)
  obtain ⟨R₀, hR₀, hR₀_sub⟩ := Metric.isOpen_iff.mp hΩ.1 z₀ hz₀
  let R : ℝ := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hcl_sub : Metric.closedBall z₀ R ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀)).trans hR₀_sub
  have hvan_u : ∀ k < m, ∀ w : ℂ, dirPow k u w z₀ = 0 := dirPow_van_all fun i j hij => (hvan i j hij).1
  have hvan_v : ∀ k < m, ∀ w : ℂ, dirPow k v w z₀ = 0 := dirPow_van_all fun i j hij => (hvan i j hij).2
  obtain ⟨Kru, hKru, hru⟩ := taylor_leading_bound m hu z₀ hR hvan_u
  obtain ⟨Ku, hKu, hO_u⟩ := taylor_big_O m hu z₀ hR hvan_u
  obtain ⟨Kv, hKv, hO_v⟩ := taylor_big_O m hv z₀ hR hvan_v
  obtain ⟨hdux_van, hduy_van⟩ := dxy_van_shift hu fun i j hij => (hvan i j hij).1
  obtain ⟨hdvx_van, hdvy_van⟩ := dxy_van_shift hv fun i j hij => (hvan i j hij).2
  obtain ⟨Krux, hKrux, hrux⟩ := taylor_leading_bound (m - 1) (contDiff_dx hu) z₀ hR hdux_van
  obtain ⟨Kruy, hKruy, hruy⟩ := taylor_leading_bound (m - 1) (contDiff_dy hu) z₀ hR hduy_van
  obtain ⟨Kux, hKux, hO_ux⟩ := taylor_big_O (m - 1) (contDiff_dx hu) z₀ hR hdux_van
  obtain ⟨Kuy, hKuy, hO_uy⟩ := taylor_big_O (m - 1) (contDiff_dy hu) z₀ hR hduy_van
  obtain ⟨Kvx, hKvx, hO_vx⟩ := taylor_big_O (m - 1) (contDiff_dx hv) z₀ hR hdvx_van
  obtain ⟨Kvy, hKvy, hO_vy⟩ := taylor_big_O (m - 1) (contDiff_dy hv) z₀ hR hdvy_van
  have hpolar_cos : ∀ (r θ : ℝ),
      (u_c * (Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ)) ^ m).re = c * r ^ m * Real.cos ((m : ℝ) * θ + φ₀) := by
    intro r θ
    have he : u_c * (Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ)) ^ m =
        ((c * r ^ m : ℝ) : ℂ) * Complex.exp (Complex.I * (((m : ℝ) * θ + φ₀ : ℝ) : ℂ)) := by
      dsimp [u_c]; rw [mul_pow, ← Complex.exp_nat_mul]
      have : Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ))) =
          Complex.exp (Complex.I * (((m : ℝ) * θ + φ₀ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [show ((c * r ^ m : ℝ) : ℂ) = (c : ℂ) * (r : ℂ) ^ m by push_cast; rfl, ← this]; ring
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        show Complex.I * (((m : ℝ) * θ + φ₀ : ℝ) : ℂ) = (((m : ℝ) * θ + φ₀ : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I_re]
  have hpolar_sin : ∀ (r θ : ℝ),
      (u_c * Complex.I * (Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ)) ^ m).re =
        -c * r ^ m * Real.sin ((m : ℝ) * θ + φ₀) := by
    intro r θ
    have he : u_c * Complex.I * (Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ)) ^ m =
        ((c * r ^ m : ℝ) : ℂ) * (Complex.exp ((((m : ℝ) * θ + φ₀ : ℝ) : ℂ) * Complex.I) * Complex.I) := by
      dsimp [u_c]; rw [mul_pow, ← Complex.exp_nat_mul]
      have : Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ))) =
          Complex.exp ((((m : ℝ) * θ + φ₀ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [show ((c * r ^ m : ℝ) : ℂ) = (c : ℂ) * (r : ℂ) ^ m by push_cast; rfl, ← this]; ring
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_sub, mul_one,
        Complex.exp_ofReal_mul_I_im]; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let δ_θ : ℝ := min (Real.pi / (8 * (m : ℝ))) (1 / 4)
  have hδθ_pos : 0 < δ_θ := lt_min (by positivity) (by norm_num)
  have hmδ_le : (m : ℝ) * δ_θ ≤ Real.pi / 8 := by
    have := mul_le_mul_of_nonneg_left (min_le_left (Real.pi / (8 * (m : ℝ))) (1 / 4)) hm_pos.le
    calc _ ≤ (m : ℝ) * (Real.pi / (8 * (m : ℝ))) := this
      _ = Real.pi / 8 := by field_simp [hm_pos.ne']
  have hs_half_pos : 0 < Real.sin ((m : ℝ) * δ_θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith only [hmδ_le, Real.pi_pos])
  have hc_eig_ge : 1 / 2 ≤ Real.cos ((m : ℝ) * δ_θ) := by
    have h1 : Real.cos (Real.pi / 3) ≤ Real.cos ((m : ℝ) * δ_θ) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith only [hmδ_le, Real.pi_pos]⟩
        ⟨by positivity, by linarith only [Real.pi_pos]⟩ (by linarith only [hmδ_le, Real.pi_pos])
    rwa [Real.cos_pi_div_three] at h1
  let r₁ : ℝ := min R (min ((c / 2 * Real.sin ((m : ℝ) * δ_θ / 2)) / (Kru + 1))
    (((m : ℝ) * c / 4) / (Kruy + Krux + 1)))
  have hr₁_pos : 0 < r₁ := lt_min hR (lt_min (by positivity) (by positivity))
  have hr₁_le_R : r₁ ≤ R := min_le_left _ _
  have hKru_r1 : Kru * r₁ < c * Real.sin ((m : ℝ) * δ_θ / 2) := by
    have hle : r₁ ≤ (c / 2 * Real.sin ((m : ℝ) * δ_θ / 2)) / (Kru + 1) := (min_le_right _ _).trans (min_le_left _ _)
    calc Kru * r₁ < (Kru + 1) * r₁ := mul_lt_mul_of_pos_right (by linarith only []) hr₁_pos
      _ ≤ (Kru + 1) * ((c / 2 * Real.sin ((m : ℝ) * δ_θ / 2)) / (Kru + 1)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = c / 2 * Real.sin ((m : ℝ) * δ_θ / 2) := mul_div_cancel₀ _ (by positivity)
      _ < c * Real.sin ((m : ℝ) * δ_θ / 2) := by nlinarith only [mul_pos hc_pos hs_half_pos]
  have hKd_r1 : (Kruy + Krux) * r₁ < (m : ℝ) * c / 4 := by
    have hle : r₁ ≤ ((m : ℝ) * c / 4) / (Kruy + Krux + 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc (Kruy + Krux) * r₁ < (Kruy + Krux + 1) * r₁ := mul_lt_mul_of_pos_right (by linarith only []) hr₁_pos
      _ ≤ (Kruy + Krux + 1) * (((m : ℝ) * c / 4) / (Kruy + Krux + 1)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (m : ℝ) * c / 4 := mul_div_cancel₀ _ (by positivity)
  have hu_pos_on : ∀ (r θ : ℝ), 0 < r → r < r₁ →
      Real.sin ((m : ℝ) * δ_θ / 2) ≤ |Real.cos ((m : ℝ) * θ + φ₀)| →
      (c / 2 * Real.sin ((m : ℝ) * δ_θ / 2)) * r ^ m ≤ |u (z₀ + Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ))| := by
    intro r θ hr0 hrlt hcos
    let w : ℂ := Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ)
    have hwn : ‖w‖ = r := by dsimp [w]; rw [norm_mul, Complex.norm_exp]; simp [Real.norm_of_nonneg hr0.le]
    have hrem := hru w (by rw [hwn]; exact hrlt.le.trans hr₁_le_R)
    rw [huc w, hpolar_cos r θ, hwn] at hrem
    have hmain : c * Real.sin ((m : ℝ) * δ_θ / 2) * r ^ m ≤ |c * r ^ m * Real.cos ((m : ℝ) * θ + φ₀)| := by
      rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos (pow_pos hr0 m)]
      have := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ c * r ^ m)
      linarith only [this]
    have hrr : Kru * r ^ (m + 1) ≤ (c / 2 * Real.sin ((m : ℝ) * δ_θ / 2)) * r ^ m := by
      rw [pow_succ']
      have hle : r₁ ≤ (c / 2 * Real.sin ((m : ℝ) * δ_θ / 2)) / (Kru + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have hkr : Kru * r ≤ c / 2 * Real.sin ((m : ℝ) * δ_θ / 2) := by
        calc Kru * r ≤ (Kru + 1) * r₁ := by nlinarith only [hKru, hrlt.le, hr0.le]
          _ ≤ (Kru + 1) * ((c / 2 * Real.sin ((m : ℝ) * δ_θ / 2)) / (Kru + 1)) := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = c / 2 * Real.sin ((m : ℝ) * δ_θ / 2) := mul_div_cancel₀ _ (by positivity)
      calc Kru * (r * r ^ m) = (Kru * r) * r ^ m := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hkr (pow_nonneg hr0.le m)
    have htri := abs_sub_abs_le_abs_sub (c * r ^ m * Real.cos ((m : ℝ) * θ + φ₀)) (u (z₀ + w))
    rw [abs_sub_comm] at htri
    linarith only [htri, hrem, hmain, hrr]
  -- Angular derivative of `θ ↦ u(z₀ + r e^{i θ})`
  have hu_dθ : ∀ (r θ : ℝ), 0 < r → r < r₁ →
      let duθ := deriv (fun t : ℝ => u (z₀ + Complex.exp (Complex.I * (t : ℂ)) * (r : ℂ))) θ
      |duθ - (-((m : ℝ) * c * r ^ m * Real.sin ((m : ℝ) * θ + φ₀)))| ≤ (Kruy + Krux) * r ^ (m + 1) := by
    intro r θ hr0 hrlt duθ
    let w : ℂ := Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ)
    have hwn : ‖w‖ = r := by dsimp [w]; rw [norm_mul, Complex.norm_exp]; simp [Real.norm_of_nonneg hr0.le]
    have hγ : HasDerivAt (fun t : ℝ => z₀ + Complex.exp (Complex.I * (t : ℂ)) * (r : ℂ)) (Complex.I * w) θ := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
      have h2 := ((Complex.hasDerivAt_exp _).comp θ h1).mul_const (r : ℂ)
      exact (h2.const_add z₀).congr_deriv (by dsimp [w]; ring)
    have hfd := (hu.differentiable smTop_ne_zero (z₀ + w)).hasFDerivAt
    have hd_eq : duθ = w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w) := by
      have hcomp := hfd.comp_hasDerivAt θ hγ
      rw [show duθ = _ from hcomp.deriv]
      have hv_eq : Complex.I * w = (-w.im) • (1 : ℂ) + w.re • Complex.I := by apply Complex.ext <;> simp
      rw [hv_eq, map_add, map_smul, map_smul, ← dx_eq_fderiv hfd.differentiableAt, ← dy_eq_fderiv hfd.differentiableAt]
      simp [smul_eq_mul]; ring
    have hang := dirPow_ang_eq hm hu huc w
    rw [hpolar_sin r θ] at hang
    have hx := hrux w (by rw [hwn]; exact hrlt.le.trans hr₁_le_R)
    have hy := hruy w (by rw [hwn]; exact hrlt.le.trans hr₁_le_R)
    rw [hd_eq, show -((m : ℝ) * c * r ^ m * Real.sin ((m : ℝ) * θ + φ₀)) =
      (m : ℝ) * (-c * r ^ m * Real.sin ((m : ℝ) * θ + φ₀)) by ring, ← hang]
    have heq : (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)) -
        (w.re * dirPow (m - 1) (dy u) w z₀ - w.im * dirPow (m - 1) (dx u) w z₀) / (Nat.factorial (m - 1) : ℝ) =
        w.re * (dy u (z₀ + w) - dirPow (m - 1) (dy u) w z₀ / (Nat.factorial (m - 1) : ℝ)) -
        w.im * (dx u (z₀ + w) - dirPow (m - 1) (dx u) w z₀ / (Nat.factorial (m - 1) : ℝ)) := by ring
    rw [heq]
    calc _ ≤ |w.re| * |dy u (z₀ + w) - dirPow (m - 1) (dy u) w z₀ / (Nat.factorial (m - 1) : ℝ)| +
             |w.im| * |dx u (z₀ + w) - dirPow (m - 1) (dx u) w z₀ / (Nat.factorial (m - 1) : ℝ)| :=
            (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ r * (Kruy * r ^ (m - 1 + 1)) + r * (Krux * r ^ (m - 1 + 1)) := add_le_add (mul_le_mul ((Complex.abs_re_le_norm w).trans hwn.le) (by rwa [hwn] at hy) (abs_nonneg _) hr0.le)
              (mul_le_mul ((Complex.abs_im_le_norm w).trans hwn.le) (by rwa [hwn] at hx) (abs_nonneg _) hr0.le)
      _ = (Kruy + Krux) * r ^ (m + 1) := by rw [show m - 1 + 1 = m by omega]; ring
  -- Pick `z_* ∈ ball z₀ r₁` with `b z_* > 0`
  have hnot_in : z₀ ∉ interior {z ∈ Ω | b z = 0} := hz₀_fr.2
  have hex_pos : ∃ z ∈ Metric.ball z₀ r₁, 0 < b z := by
    by_contra hall; push Not at hall
    exact hnot_in (mem_interior.mpr ⟨Metric.ball z₀ r₁, fun z hz =>
      ⟨hcl_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₁_le_R hz)),
        le_antisymm (hall z hz) (hb_nn z (hcl_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₁_le_R hz))))⟩,
      Metric.isOpen_ball, Metric.mem_ball_self hr₁_pos⟩)
  obtain ⟨z_star, hz_star_ball, hb_star⟩ := hex_pos
  have hz_star_ne : z_star ≠ z₀ := fun he => by
    have hb0 : b z₀ = 0 := by
      have hZ_cl : IsClosed {z | b z = 0} := isClosed_eq hb_cd.continuous continuous_const
      exact hZ_cl.closure_subset_iff.mpr (show {z | z ∈ Ω ∧ b z = 0} ⊆ {z | b z = 0} from fun _ hz => hz.2) hz₀_fr.1
    exact hb_star.ne' (he ▸ hb0)
  let r_star : ℝ := ‖z_star - z₀‖
  have hr_star_pos : 0 < r_star := norm_pos_iff.mpr (sub_ne_zero.mpr hz_star_ne)
  have hr_star_lt : r_star < r₁ := by rwa [Metric.mem_ball, dist_eq_norm] at hz_star_ball
  let θ_star : ℝ := Complex.arg (z_star - z₀)
  have hz_star_eq : z_star = z₀ + Complex.exp (Complex.I * (θ_star : ℂ)) * (r_star : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (z_star - z₀)
    have : z_star - z₀ = Complex.exp (Complex.I * (θ_star : ℂ)) * (r_star : ℂ) := by
      rw [mul_comm, mul_comm Complex.I]; exact h.symm
    exact eq_add_of_sub_eq' this
  -- Find a lobe midpoint `θ_mid` and point `z_end` in that lobe with `b z_end > 0`
  have hex_lobe : ∃ (k_int : ℤ) (θ_end : ℝ),
      let θ_mid : ℝ := ((k_int : ℝ) * Real.pi - φ₀) / (m : ℝ)
      |θ_end - θ_mid| ≤ Real.pi / (2 * (m : ℝ)) - δ_θ ∧
      0 < b (z₀ + Complex.exp (Complex.I * (θ_end : ℂ)) * (r_star : ℂ)) := by
    by_cases hbig : Real.sin ((m : ℝ) * δ_θ) ≤ |Real.cos ((m : ℝ) * θ_star + φ₀)|
    · let α : ℝ := (m : ℝ) * θ_star + φ₀
      let k_int : ℤ := round (α / Real.pi)
      have hs : |α - (k_int : ℝ) * Real.pi| ≤ Real.pi / 2 := by
        have := abs_sub_round (α / Real.pi)
        have hmul := mul_le_mul_of_nonneg_right this Real.pi_pos.le
        have hrew : |α / Real.pi - (k_int : ℝ)| * Real.pi = |α - (k_int : ℝ) * Real.pi| := by
          calc |α / Real.pi - (k_int : ℝ)| * Real.pi = |α / Real.pi - (k_int : ℝ)| * |Real.pi| := by rw [abs_of_pos Real.pi_pos]
            _ = |(α / Real.pi - (k_int : ℝ)) * Real.pi| := (abs_mul _ _).symm
            _ = |α - (k_int : ℝ) * Real.pi| := by rw [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero]
        rw [hrew] at hmul; linarith only [hmul]
      have hcos_eq : |Real.cos α| = Real.cos |α - (k_int : ℝ) * Real.pi| := by
        have h1 : α = (α - (k_int : ℝ) * Real.pi) + (k_int : ℝ) * Real.pi := by ring
        rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
            abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [(abs_le.mp hs).1], (abs_le.mp hs).2⟩),
            ← Real.cos_abs]; ring_nf
      have hle_ang : |α - (k_int : ℝ) * Real.pi| ≤ Real.pi / 2 - (m : ℝ) * δ_θ := by
        have hsin_eq : Real.sin ((m : ℝ) * δ_θ) = Real.cos (Real.pi / 2 - (m : ℝ) * δ_θ) :=
          (Real.cos_pi_div_two_sub _).symm
        rw [hcos_eq, hsin_eq] at hbig
        by_contra hlt; push Not at hlt
        have hlt_c := Real.strictAntiOn_cos
          ⟨by linarith only [hmδ_le, Real.pi_pos], by linarith only [Real.pi_pos, mul_pos hm_pos hδθ_pos]⟩
          ⟨abs_nonneg _, by linarith only [hs, Real.pi_pos]⟩ hlt
        linarith only [hbig, hlt_c]
      refine ⟨k_int, θ_star, ?_, by rwa [← hz_star_eq]⟩
      have hdiff : θ_star - ((k_int : ℝ) * Real.pi - φ₀) / (m : ℝ) = (α - (k_int : ℝ) * Real.pi) / (m : ℝ) := by
        dsimp [α]; field_simp [hm_pos.ne']; ring
      rw [hdiff, abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
      have : (Real.pi / (2 * (m : ℝ)) - δ_θ) * (m : ℝ) = Real.pi / 2 - (m : ℝ) * δ_θ := by field_simp [hm_pos.ne']
      linarith only [hle_ang, this]
    · push Not at hbig
      let α : ℝ := (m : ℝ) * θ_star + φ₀
      let k_int : ℤ := round ((α - Real.pi / 2) / Real.pi)
      let θ_root : ℝ := ((k_int : ℝ) * Real.pi + Real.pi / 2 - φ₀) / (m : ℝ)
      have hs : |α - ((k_int : ℝ) * Real.pi + Real.pi / 2)| ≤ Real.pi / 2 := by
        have := abs_sub_round ((α - Real.pi / 2) / Real.pi)
        have hmul := mul_le_mul_of_nonneg_right this Real.pi_pos.le
        have hrew : |(α - Real.pi / 2) / Real.pi - (k_int : ℝ)| * Real.pi = |α - ((k_int : ℝ) * Real.pi + Real.pi / 2)| := by
          calc |(α - Real.pi / 2) / Real.pi - (k_int : ℝ)| * Real.pi = |(α - Real.pi / 2) / Real.pi - (k_int : ℝ)| * |Real.pi| := by rw [abs_of_pos Real.pi_pos]
            _ = |((α - Real.pi / 2) / Real.pi - (k_int : ℝ)) * Real.pi| := (abs_mul _ _).symm
            _ = |α - ((k_int : ℝ) * Real.pi + Real.pi / 2)| := by rw [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero]; ring_nf
        rw [hrew] at hmul; linarith only [hmul]
      have hsin_lt : Real.sin |α - ((k_int : ℝ) * Real.pi + Real.pi / 2)| < Real.sin ((m : ℝ) * δ_θ) := by
        have h1 : α = (α - ((k_int : ℝ) * Real.pi + Real.pi / 2)) + Real.pi / 2 + (k_int : ℝ) * Real.pi := by ring
        have hcos_eq : |Real.cos α| = Real.sin |α - ((k_int : ℝ) * Real.pi + Real.pi / 2)| := by
          rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
              Real.cos_add_pi_div_two, abs_neg,
              show |Real.sin (α - ((k_int : ℝ) * Real.pi + Real.pi / 2))| =
                Real.sin |α - ((k_int : ℝ) * Real.pi + Real.pi / 2)| by
                rcases le_total 0 (α - ((k_int : ℝ) * Real.pi + Real.pi / 2)) with hp | hn
                · rw [abs_of_nonneg hp, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith only [(abs_le.mp hs).2, Real.pi_pos]))]
                · rw [abs_of_nonpos hn, Real.sin_neg, abs_of_nonpos (by linarith only [Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hn) (by linarith only [(abs_le.mp hs).1, Real.pi_pos]), Real.sin_neg (α - ((k_int : ℝ) * Real.pi + Real.pi / 2))])]
          ]
          ring_nf
        rwa [← hcos_eq]
      have hdist_root : |θ_star - θ_root| < δ_θ := by
        have hmem1 : |α - ((k_int : ℝ) * Real.pi + Real.pi / 2)| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith only [abs_nonneg (α - ((k_int : ℝ) * Real.pi + Real.pi / 2)), Real.pi_pos], hs⟩
        have hmem2 : (m : ℝ) * δ_θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith only [mul_pos hm_pos hδθ_pos, Real.pi_pos], by linarith only [hmδ_le, Real.pi_pos]⟩
        have hlt_s : |α - ((k_int : ℝ) * Real.pi + Real.pi / 2)| < (m : ℝ) * δ_θ :=
          (Real.strictMonoOn_sin.lt_iff_lt hmem1 hmem2).mp hsin_lt
        have hdiff : θ_star - θ_root = (α - ((k_int : ℝ) * Real.pi + Real.pi / 2)) / (m : ℝ) := by
          dsimp [α, θ_root]; field_simp [hm_pos.ne']; ring
        rw [hdiff, abs_div, abs_of_pos hm_pos, div_lt_iff₀ hm_pos]; linarith only [hlt_s]
      -- On `Icc (θ_root - δ_θ) (θ_root + δ_θ)`, `∂_θ u` has constant sign and magnitude `≥ (m c / 4) r_star^m`
      let g : ℝ → ℝ := fun θ => u (z₀ + Complex.exp (Complex.I * (θ : ℂ)) * (r_star : ℂ))
      have hg_d : Differentiable ℝ g :=
        (hu.differentiable smTop_ne_zero).comp
          (((Complex.differentiable_exp.comp (Complex.ofRealCLM.differentiable.const_mul Complex.I)).mul_const (r_star : ℂ)).const_add z₀)
      have hsin_const : ∀ θ ∈ Set.Icc (θ_root - δ_θ) (θ_root + δ_θ),
          1 / 2 ≤ |Real.sin ((m : ℝ) * θ + φ₀)| ∧
          ((-1 : ℝ) ^ k_int) * Real.sin ((m : ℝ) * θ + φ₀) = |Real.sin ((m : ℝ) * θ + φ₀)| := fun θ hθ => by
        have hdiff : |(m : ℝ) * θ + φ₀ - ((k_int : ℝ) * Real.pi + Real.pi / 2)| ≤ (m : ℝ) * δ_θ := by
          have : (m : ℝ) * θ + φ₀ - ((k_int : ℝ) * Real.pi + Real.pi / 2) = (m : ℝ) * (θ - θ_root) := by
            dsimp [θ_root]; field_simp [hm_pos.ne']; ring
          rw [this, abs_mul, abs_of_pos hm_pos]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩) hm_pos.le
        have h1 : (m : ℝ) * θ + φ₀ = ((m : ℝ) * θ + φ₀ - ((k_int : ℝ) * Real.pi + Real.pi / 2)) + Real.pi / 2 + (k_int : ℝ) * Real.pi := by ring
        have hsin_eq : Real.sin ((m : ℝ) * θ + φ₀) =
            (-1 : ℝ) ^ k_int * Real.cos ((m : ℝ) * θ + φ₀ - ((k_int : ℝ) * Real.pi + Real.pi / 2)) := by
          rw [h1, Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two]; ring
        have hcos_ge : 1 / 2 ≤ Real.cos ((m : ℝ) * θ + φ₀ - ((k_int : ℝ) * Real.pi + Real.pi / 2)) := by
          have hcos_a : Real.cos ((m : ℝ) * δ_θ) ≤ Real.cos |(m : ℝ) * θ + φ₀ - ((k_int : ℝ) * Real.pi + Real.pi / 2)| :=
            Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hdiff.trans (by linarith only [hmδ_le, Real.pi_pos])⟩
              ⟨(mul_pos hm_pos hδθ_pos).le, by linarith only [hmδ_le, Real.pi_pos]⟩ hdiff
          rw [Real.cos_abs] at hcos_a; linarith only [hc_eig_ge, hcos_a]
        rw [hsin_eq]
        have hs1 : ((-1 : ℝ) ^ k_int) * ((-1 : ℝ) ^ k_int) = 1 := by
          rw [← mul_zpow]; simp
        exact ⟨by rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_pos (by linarith only [hcos_ge])]; exact hcos_ge,
          by rw [← mul_assoc, hs1, one_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_pos (by linarith only [hcos_ge])]⟩
      -- Derivative bound: `((-1)^k_int) * deriv g θ ≤ -(m c / 4) r_star^m < 0` on `Icc (θ_root - δ_θ) (θ_root + δ_θ)`!
      have hg_mono : ∀ θ ∈ Set.Icc (θ_root - δ_θ) (θ_root + δ_θ),
          ((-1 : ℝ) ^ k_int) * deriv g θ ≤ -((m : ℝ) * c / 4) * r_star ^ m := fun θ hθ => by
        have hbd := hu_dθ r_star θ hr_star_pos hr_star_lt
        have ⟨habs_s, hsign_s⟩ := hsin_const θ hθ
        have hmul_s : ((-1 : ℝ) ^ k_int) * (deriv g θ - (-((m : ℝ) * c * r_star ^ m * Real.sin ((m : ℝ) * θ + φ₀)))) ≤
            (Kruy + Krux) * r_star ^ (m + 1) := by
          calc _ ≤ |((-1 : ℝ) ^ k_int) * (deriv g θ - _)| := le_abs_self _
            _ = |deriv g θ - _| := by rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
            _ ≤ _ := hbd
        have hmain_s : ((-1 : ℝ) ^ k_int) * (-((m : ℝ) * c * r_star ^ m * Real.sin ((m : ℝ) * θ + φ₀))) =
            -((m : ℝ) * c * r_star ^ m * |Real.sin ((m : ℝ) * θ + φ₀)|) := by
          rw [← hsign_s]; ring
        have herr_s : (Kruy + Krux) * r_star ^ (m + 1) ≤ (m : ℝ) * c / 4 * r_star ^ m := by
          rw [pow_succ']
          have h1 : (Kruy + Krux) * r_star ≤ (m : ℝ) * c / 4 := by
            nlinarith only [hKd_r1, hr_star_lt.le, hKruy, hKrux]
          calc _ = ((Kruy + Krux) * r_star) * r_star ^ m := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_star_pos.le m)
        have h12 : (m : ℝ) * c / 2 * r_star ^ m ≤ (m : ℝ) * c * r_star ^ m * |Real.sin ((m : ℝ) * θ + φ₀)| := by
          have := mul_le_mul_of_nonneg_left habs_s (by positivity : 0 ≤ (m : ℝ) * c * r_star ^ m)
          linarith only [this]
        have heq_l : ((-1 : ℝ) ^ k_int) * deriv g θ =
            ((-1 : ℝ) ^ k_int) * (deriv g θ - (-((m : ℝ) * c * r_star ^ m * Real.sin ((m : ℝ) * θ + φ₀)))) +
            ((-1 : ℝ) ^ k_int) * (-((m : ℝ) * c * r_star ^ m * Real.sin ((m : ℝ) * θ + φ₀))) := by ring
        linarith only [heq_l, hmul_s, hmain_s, herr_s, h12]
      let sg : ℝ := (-1 : ℝ) ^ k_int
      let G : ℝ → ℝ := fun θ => sg * g θ
      have hG_anti : StrictAntiOn G (Set.Icc (θ_root - δ_θ) (θ_root + δ_θ)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_const.mul hg_d.continuous).continuousOn fun θ hθ => ?_
        have hd : deriv G θ = sg * deriv g θ := ((hg_d θ).hasDerivAt.const_mul sg).deriv
        rw [hd]
        have hp : 0 < (m : ℝ) * c / 4 * r_star ^ m := by positivity
        linarith only [hg_mono θ (interior_subset hθ), hp]
      have hθs_mem : θ_star ∈ Set.Icc (θ_root - δ_θ) (θ_root + δ_θ) :=
        ⟨by linarith only [(abs_lt.mp hdist_root).1], by linarith only [(abs_lt.mp hdist_root).2]⟩
      -- Pick `θ₁ ∈ Icc (θ_root - δ_θ) (θ_root + δ_θ)` close to `θ_star` with `b > 0` and `G θ₁ ≠ 0`
      obtain ⟨θ₁, hθ₁_mem, hG₁_ne, hb₁⟩ :
          ∃ θ₁ ∈ Set.Icc (θ_root - δ_θ) (θ_root + δ_θ), G θ₁ ≠ 0 ∧
            0 < b (z₀ + Complex.exp (Complex.I * (θ₁ : ℂ)) * (r_star : ℂ)) := by
        by_cases hG0 : G θ_star ≠ 0
        · exact ⟨θ_star, hθs_mem, hG0, by rwa [← hz_star_eq]⟩
        · push Not at hG0
          have hbc : Continuous (fun θ : ℝ => b (z₀ + Complex.exp (Complex.I * (θ : ℂ)) * (r_star : ℂ))) :=
            hb_cd.continuous.comp (continuous_const.add ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const))
          obtain ⟨ε, hε, hε_b⟩ := Metric.continuousAt_iff.mp (hbc.continuousAt (x := θ_star)) (b z_star) hb_star
          let η : ℝ := min (ε / 2) ((θ_root + δ_θ - θ_star) / 2)
          have hη_pos : 0 < η := lt_min (half_pos hε) (by linarith only [(abs_lt.mp hdist_root).2])
          have hθ₁_m : θ_star + η ∈ Set.Icc (θ_root - δ_θ) (θ_root + δ_θ) :=
            ⟨by linarith only [hθs_mem.1, hη_pos], by linarith only [min_le_right (ε / 2) ((θ_root + δ_θ - θ_star) / 2), (abs_lt.mp hdist_root).2]⟩
          have hlt := hG_anti hθs_mem hθ₁_m (by linarith only [hη_pos])
          have hbd := hε_b (show dist (θ_star + η) θ_star < ε by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
          rw [← hz_star_eq, Real.dist_eq] at hbd
          exact ⟨θ_star + η, hθ₁_m, by linarith only [hlt, hG0], by linarith only [(abs_lt.mp hbd).1]⟩
      -- Move left if `G θ₁ > 0` (to `θ_root - δ_θ`), right if `G θ₁ < 0` (to `θ_root + δ_θ`)!
      have hex_arc : ∃ (θ_end : ℝ) (k_lobe : ℤ),
          (θ_end = θ_root - δ_θ ∨ θ_end = θ_root + δ_θ) ∧
          ((k_lobe : ℝ) * Real.pi = (k_int : ℝ) * Real.pi ∨ (k_lobe : ℝ) * Real.pi = ((k_int + 1 : ℤ) : ℝ) * Real.pi) ∧
          |θ_end - ((k_lobe : ℝ) * Real.pi - φ₀) / (m : ℝ)| = Real.pi / (2 * (m : ℝ)) - δ_θ ∧
          ∀ θ ∈ Set.uIcc θ₁ θ_end, G θ ≠ 0 := by
        rcases lt_or_gt_of_ne hG₁_ne with hneg | hpos
        · refine ⟨θ_root + δ_θ, k_int + 1, Or.inr rfl, Or.inr rfl, ?_, fun θ hθ => ?_⟩
          · have : θ_root + δ_θ - (((k_int + 1 : ℤ) : ℝ) * Real.pi - φ₀) / (m : ℝ) = -(Real.pi / (2 * (m : ℝ)) - δ_θ) := by
              dsimp [θ_root]; push_cast; field_simp [hm_pos.ne']; ring
            rw [this, abs_neg, abs_of_pos (by
              have : δ_θ ≤ Real.pi / (8 * (m : ℝ)) := min_le_left _ _
              have : (0 : ℝ) < Real.pi / (8 * (m : ℝ)) := by positivity
              linarith only [‹δ_θ ≤ Real.pi / (8 * (m : ℝ))›, ‹(0 : ℝ) < Real.pi / (8 * (m : ℝ))›,
                show Real.pi / (2 * (m : ℝ)) = 4 * (Real.pi / (8 * (m : ℝ))) by ring])]
          · rw [Set.uIcc_of_le hθ₁_mem.2] at hθ
            by_cases he : θ = θ₁
            · rw [he]; exact hG₁_ne
            · have hlt := hG_anti hθ₁_mem ⟨by linarith only [hθ₁_mem.1, hθ.1], hθ.2⟩ (lt_of_le_of_ne hθ.1 (Ne.symm he))
              linarith only [hlt, hneg]
        · refine ⟨θ_root - δ_θ, k_int, Or.inl rfl, Or.inl rfl, ?_, fun θ hθ => ?_⟩
          · have : θ_root - δ_θ - ((k_int : ℝ) * Real.pi - φ₀) / (m : ℝ) = Real.pi / (2 * (m : ℝ)) - δ_θ := by
              dsimp [θ_root]; field_simp [hm_pos.ne']; ring
            rw [this, abs_of_pos (by
              have : δ_θ ≤ Real.pi / (8 * (m : ℝ)) := min_le_left _ _
              have : (0 : ℝ) < Real.pi / (8 * (m : ℝ)) := by positivity
              linarith only [‹δ_θ ≤ Real.pi / (8 * (m : ℝ))›, ‹(0 : ℝ) < Real.pi / (8 * (m : ℝ))›,
                show Real.pi / (2 * (m : ℝ)) = 4 * (Real.pi / (8 * (m : ℝ))) by ring])]
          · rw [Set.uIcc_of_ge hθ₁_mem.1] at hθ
            by_cases he : θ = θ₁
            · rw [he]; exact hG₁_ne
            · have hlt := hG_anti ⟨hθ.1, by linarith only [hθ.2, hθ₁_mem.2]⟩ hθ₁_mem (lt_of_le_of_ne hθ.2 he)
              linarith only [hlt, hpos]
      obtain ⟨θ_end, k_lobe, _, _, hdist_lobe, hG_ne_arc⟩ := hex_arc
      -- Propagate `b > 0` along the arc `θ ↦ z₀ + r_star e^{i θ}` inside `{u ≠ 0} ∩ Ω`
      let arc_open : Set ℂ := {z ∈ Metric.ball z₀ r₁ | u z ≠ 0}
      have harc_o : IsOpen arc_open := Metric.isOpen_ball.inter (isOpen_ne.preimage hu.continuous)
      have hγ_arc : Set.MapsTo (fun θ : ℝ => z₀ + Complex.exp (Complex.I * (θ : ℂ)) * (r_star : ℂ))
          (Set.uIcc θ₁ θ_end) arc_open := fun θ hθ => by
        refine ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp]; simp [Real.norm_of_nonneg hr_star_pos.le]; exact hr_star_lt,
          fun hu0 => hG_ne_arc θ hθ (by dsimp [G, g]; rw [hu0, mul_zero])⟩
      let γ : ℝ → ℂ := fun θ => z₀ + Complex.exp (Complex.I * (θ : ℂ)) * (r_star : ℂ)
      have hγ_cont : Continuous γ :=
        continuous_const.add ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)
      -- Connected component of `γ θ₁` in `arc_open` contains `γ '' uIcc θ₁ θ_end`!
      have hconn_arc : IsPreconnected (γ '' Set.uIcc θ₁ θ_end) :=
        (isPreconnected_Icc (a := min θ₁ θ_end) (b := max θ₁ θ_end)).image γ hγ_cont.continuousOn
      have hcomp_b : 0 < b (γ θ_end) := by
        let O_comp : Set ℂ := connectedComponentIn arc_open (γ θ₁)
        have hOc_open : IsOpen O_comp := harc_o.connectedComponentIn
        have hOc_sub : O_comp ⊆ Ω := fun z hz =>
          hcl_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₁_le_R (connectedComponentIn_subset arc_open (γ θ₁) hz).1))
        have hOc_ne : ∀ z ∈ O_comp, U.1 z ≠ 0 := fun z hz h0 =>
          (connectedComponentIn_subset arc_open (γ θ₁) hz).2 (by dsimp [u]; rw [h0]; rfl)
        have hsub_comp : γ '' Set.uIcc θ₁ θ_end ⊆ O_comp :=
          hconn_arc.subset_connectedComponentIn ⟨θ₁, Set.left_mem_uIcc, rfl⟩ hγ_arc.image_subset
        exact b_pos_along_arc hΩ hc hH hU hel hb_nn hOc_open hOc_sub hOc_ne isPreconnected_connectedComponentIn
          (hsub_comp ⟨θ₁, Set.left_mem_uIcc, rfl⟩) (hsub_comp ⟨θ_end, Set.right_mem_uIcc, rfl⟩) hb₁
      exact ⟨k_lobe, θ_end, hdist_lobe.le, hcomp_b⟩
  obtain ⟨k_int, θ_end, hθend_le, hb_end⟩ := hex_lobe
  let θ_mid : ℝ := ((k_int : ℝ) * Real.pi - φ₀) / (m : ℝ)
  -- Open sector `U_sec` around `θ_mid` with half-angle `α_sec := π/(2m) - δ_θ/2`
  let α_sec : ℝ := Real.pi / (2 * (m : ℝ)) - δ_θ / 2
  have hα_pos : 0 < α_sec := by
    have h1 : δ_θ ≤ Real.pi / (8 * (m : ℝ)) := min_le_left _ _
    have h2 : (0 : ℝ) < Real.pi / (8 * (m : ℝ)) := by positivity
    dsimp [α_sec]; linarith only [h1, h2, show Real.pi / (2 * (m : ℝ)) = 4 * (Real.pi / (8 * (m : ℝ))) by ring]
  have hα_lt : α_sec < Real.pi / 2 := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : Real.pi / (2 * (m : ℝ)) ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith only [h1])
    dsimp [α_sec]; linarith only [h2, hδθ_pos]
  let P_sec : Set (ℝ × ℝ) := Set.Ioo 0 r₁ ×ˢ Set.Ioo (θ_mid - α_sec) (θ_mid + α_sec)
  let φ_map : ℝ × ℝ → ℂ := fun p => z₀ + Complex.exp (Complex.I * (p.2 : ℂ)) * (p.1 : ℂ)
  let U_sec : Set ℂ := φ_map '' P_sec
  have hφ_cont : Continuous φ_map :=
    continuous_const.add ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).mul
      (Complex.continuous_ofReal.comp continuous_fst))
  have hUsec_conn : IsPreconnected U_sec :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image φ_map hφ_cont.continuousOn
  have hUsec_open : IsOpen U_sec := by
    let e : ℂ := Complex.exp (Complex.I * (θ_mid : ℂ))
    have he_n : ‖e‖ = 1 := by dsimp [e]; rw [Complex.norm_exp]; simp
    have heq : U_sec = {z : ℂ | let w := starRingEnd ℂ e * (z - z₀);
        0 < w.re ∧ ‖w‖ < r₁ ∧ |Real.arctan (w.im / w.re)| < α_sec} := by
      ext z; constructor
      · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hrr⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
        have hw : starRingEnd ℂ e * (φ_map (r, θ) - z₀) =
            Complex.exp (Complex.I * ((θ - θ_mid : ℝ) : ℂ)) * (r : ℂ) := by
          dsimp [φ_map, e]; rw [add_sub_cancel_left, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
          rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hΔ_lt : |θ - θ_mid| < α_sec := abs_lt.mpr ⟨by linarith only [hθ1], by linarith only [hθ2]⟩
        have hre : (starRingEnd ℂ e * (φ_map (r, θ) - z₀)).re = r * Real.cos (θ - θ_mid) := by
          rw [hw, show Complex.I * ((θ - θ_mid : ℝ) : ℂ) = ((θ - θ_mid : ℝ) : ℂ) * Complex.I by ring,
              mul_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
        have him : (starRingEnd ℂ e * (φ_map (r, θ) - z₀)).im = r * Real.sin (θ - θ_mid) := by
          rw [hw, show Complex.I * ((θ - θ_mid : ℝ) : ℂ) = ((θ - θ_mid : ℝ) : ℂ) * Complex.I by ring,
              mul_comm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
        have hcos_p : 0 < Real.cos (θ - θ_mid) := Real.cos_pos_of_mem_Ioo ⟨by linarith only [(abs_lt.mp hΔ_lt).1, hα_lt], by linarith only [(abs_lt.mp hΔ_lt).2, hα_lt]⟩
        refine ⟨by rw [hre]; exact mul_pos hr0 hcos_p,
          by rw [hw, norm_mul, Complex.norm_exp]; simpa [Real.norm_of_nonneg hr0.le] using hrr,
          by rw [hre, him, mul_div_mul_left _ _ hr0.ne', ← Real.tan_eq_sin_div_cos,
              Real.arctan_tan (by linarith only [(abs_lt.mp hΔ_lt).1, hα_lt]) (by linarith only [(abs_lt.mp hΔ_lt).2, hα_lt])]; exact hΔ_lt⟩
      · rintro ⟨hre, hnr, hat⟩
        let w : ℂ := starRingEnd ℂ e * (z - z₀)
        let r : ℝ := ‖w‖
        let Δ : ℝ := Real.arctan (w.im / w.re)
        have hr0 : 0 < r := norm_pos_iff.mpr fun h0 => by
          have : w.re = 0 := by dsimp [w] at h0 ⊢; rw [h0]; simp
          linarith only [hre, this]
        have hcos_p : 0 < Real.cos Δ := Real.cos_pos_of_mem_Ioo ⟨by linarith only [(abs_lt.mp hat).1, hα_lt], by linarith only [(abs_lt.mp hat).2, hα_lt]⟩
        have hw_eq : w = Complex.exp (Complex.I * (Δ : ℂ)) * (r : ℂ) := by
          have hr_eq : r = w.re / Real.cos Δ := by
            have hre_p : 0 < w.re := hre
            dsimp [r, Δ]; rw [Real.cos_arctan]
            have hns : ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
              have hsq' : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
              rw [← hsq', Real.sqrt_sq (norm_nonneg w)]
            have hsq : Real.sqrt (1 + (w.im / w.re) ^ 2) = Real.sqrt (w.re ^ 2 + w.im ^ 2) / w.re := by
              rw [show 1 + (w.im / w.re) ^ 2 = (w.re ^ 2 + w.im ^ 2) / w.re ^ 2 by field_simp [hre_p.ne'],
                  Real.sqrt_div (by positivity), Real.sqrt_sq hre_p.le]
            rw [hns, hsq]; field_simp [hre_p.ne']
          apply Complex.ext
          · simp only [show Complex.I * (Δ : ℂ) = (Δ : ℂ) * Complex.I by ring,
                Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, hr_eq]
            field_simp [hcos_p.ne']
          · simp only [show Complex.I * (Δ : ℂ) = (Δ : ℂ) * Complex.I by ring,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                mul_zero, zero_add, Complex.exp_ofReal_mul_I_im, hr_eq]
            have htan : Real.sin Δ / Real.cos Δ = w.im / w.re := by
              rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
            symm
            calc Real.sin Δ * (w.re / Real.cos Δ) = w.re * (Real.sin Δ / Real.cos Δ) := by ring
              _ = w.re * (w.im / w.re) := by rw [htan]
              _ = w.im := mul_div_cancel₀ _ hre.ne'
        refine ⟨(r, θ_mid + Δ), ⟨⟨hr0, hnr⟩, ⟨by linarith only [(abs_lt.mp hat).1], by linarith only [(abs_lt.mp hat).2]⟩⟩, ?_⟩
        dsimp [φ_map]
        have hmul_e : e * w = z - z₀ := by
          dsimp [w]; rw [← mul_assoc, Complex.mul_conj', he_n]; simp
        have h1 : Complex.exp (Complex.I * ((θ_mid + Δ : ℝ) : ℂ)) * (r : ℂ) = e * w := by
          rw [hw_eq]; dsimp [e]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [h1, hmul_e]; exact add_sub_cancel z₀ z
    rw [heq]
    have hc_w : Continuous (fun z : ℂ => starRingEnd ℂ e * (z - z₀)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    refine isOpen_iff_mem_nhds.mpr fun z ⟨hre, hnr, hat⟩ => ?_
    have hc_re := (Complex.continuous_re.comp hc_w).continuousAt (x := z)
    have hc_im := (Complex.continuous_im.comp hc_w).continuousAt (x := z)
    have hc_at : ContinuousAt (fun w : ℂ => |Real.arctan ((starRingEnd ℂ e * (w - z₀)).im / (starRingEnd ℂ e * (w - z₀)).re)|) z :=
      ((Real.continuous_arctan.continuousAt.comp (hc_im.div hc_re hre.ne')).abs)
    exact Filter.inter_mem (hc_re.eventually (Ioi_mem_nhds hre))
      (Filter.inter_mem ((hc_w.norm.continuousAt).eventually (Iio_mem_nhds hnr)) (hc_at.eventually (Iio_mem_nhds hat)))
  have hUsec_sub : U_sec ⊆ Ω := by
    rintro z ⟨⟨r, θ⟩, ⟨⟨hr0, hrr⟩, _⟩, rfl⟩
    exact hcl_sub (Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm]; dsimp [φ_map]; rw [add_sub_cancel_left, norm_mul, Complex.norm_exp]
      simp [Real.norm_of_nonneg hr0.le]; exact hrr.le.trans hr₁_le_R))
  have hUsec_u : ∀ z ∈ U_sec,
      (c / 2 * Real.sin ((m : ℝ) * δ_θ / 2)) * ‖z - z₀‖ ^ m ≤ |u z| := by
    rintro z ⟨⟨r, θ⟩, ⟨⟨hr0, hrr⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
    have hcos : Real.sin ((m : ℝ) * δ_θ / 2) ≤ |Real.cos ((m : ℝ) * θ + φ₀)| := by
      have hΔ : |(m : ℝ) * (θ - θ_mid)| < Real.pi / 2 - (m : ℝ) * δ_θ / 2 := by
        rw [abs_mul, abs_of_pos hm_pos]
        have : |θ - θ_mid| < α_sec := abs_lt.mpr ⟨by linarith only [hθ1], by linarith only [hθ2]⟩
        have h1 : (m : ℝ) * α_sec = Real.pi / 2 - (m : ℝ) * δ_θ / 2 := by dsimp [α_sec]; field_simp [hm_pos.ne']
        linarith only [mul_lt_mul_of_pos_left this hm_pos, h1]
      have h1 : (m : ℝ) * θ + φ₀ = (m : ℝ) * (θ - θ_mid) + (k_int : ℝ) * Real.pi := by dsimp [θ_mid]; field_simp [hm_pos.ne']; ring
      rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
          abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [(abs_lt.mp hΔ).1, mul_pos hm_pos hδθ_pos],
            by linarith only [(abs_lt.mp hΔ).2, mul_pos hm_pos hδθ_pos]⟩), ← Real.cos_abs,
          show Real.sin ((m : ℝ) * δ_θ / 2) = Real.cos (Real.pi / 2 - (m : ℝ) * δ_θ / 2) from (Real.cos_pi_div_two_sub _).symm]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith only [hΔ, mul_pos hm_pos hδθ_pos, Real.pi_pos]⟩
        ⟨by linarith only [hmδ_le, Real.pi_pos], by linarith only [Real.pi_pos, mul_pos hm_pos hδθ_pos]⟩ hΔ.le
    have hwn : ‖φ_map (r, θ) - z₀‖ = r := by dsimp [φ_map]; rw [add_sub_cancel_left, norm_mul, Complex.norm_exp]; simp [Real.norm_of_nonneg hr0.le]
    rw [hwn]; exact hu_pos_on r θ hr0 hrr hcos
  have hUsec_ne : ∀ z ∈ U_sec, U.1 z ≠ 0 := fun z hz h0 => by
    obtain ⟨⟨r, θ⟩, ⟨⟨hr0, hrr⟩, hθ⟩, rfl⟩ := hz
    have hlo := hUsec_u _ ⟨(r, θ), ⟨⟨hr0, hrr⟩, hθ⟩, rfl⟩
    have hwn : ‖φ_map (r, θ) - z₀‖ = r := by dsimp [φ_map]; rw [add_sub_cancel_left, norm_mul, Complex.norm_exp]; simp [Real.norm_of_nonneg hr0.le]
    rw [hwn] at hlo; dsimp [u] at hlo; rw [h0] at hlo
    have hzero : |(0 : ℂ).re| = 0 := by simp
    rw [hzero] at hlo
    have hp : 0 < c / 2 * Real.sin ((m : ℝ) * δ_θ / 2) * r ^ m := by positivity
    linarith only [hlo, hp]
  have hend_mem : z₀ + Complex.exp (Complex.I * (θ_end : ℂ)) * (r_star : ℂ) ∈ U_sec :=
    ⟨(r_star, θ_end), ⟨⟨hr_star_pos, hr_star_lt⟩,
      ⟨by dsimp [α_sec]; linarith only [(abs_le.mp hθend_le).1, hδθ_pos],
       by dsimp [α_sec]; linarith only [(abs_le.mp hθend_le).2, hδθ_pos]⟩⟩, rfl⟩
  have hUsec_bpos : ∀ z ∈ U_sec, 0 < b z := fun z hz =>
    b_pos_along_arc hΩ hc hH hU hel hb_nn hUsec_open hUsec_sub hUsec_ne hUsec_conn hend_mem hz hb_end
  exact cone_equal_mod_finish hΩ hc hH hU hel hb_nn hR hm hc_pos hα_pos hr₁_pos hr₁_le_R hδθ_pos hmδ_le
    hKu hKux hKuy hKv hKvx hKvy hcl_sub hO_u hO_v hO_ux hO_uy hO_vx hO_vy
    hUsec_sub hUsec_u hUsec_ne hUsec_bpos
    (fun r θ hr0 hrr hθ1 hθ2 => ⟨(r, θ), ⟨⟨hr0, hrr⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩)

end StrictPos
end GeoFreeBdy

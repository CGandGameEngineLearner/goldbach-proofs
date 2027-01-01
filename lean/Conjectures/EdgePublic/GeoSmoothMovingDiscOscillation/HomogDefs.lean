import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.Defs
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.IntegerProj

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

/-- Homogeneous Ginzburg–Landau pointwise energy density (`a = k = q = 1, s = K², H = h`). -/
noncomputable def hDens (K h : ℝ) (U : Field) (z : ℂ) : ℝ :=
  dens (fun _ => 1) (fun _ => 1) (fun _ => K ^ 2) (fun _ => 1) (fun _ => h) U z

/-- Homogeneous Ginzburg–Landau energy on `Ω`. -/
noncomputable def hEnergy (Ω : Set ℂ) (K h : ℝ) (U : Field) : ℝ :=
  energy Ω (fun _ => 1) (fun _ => 1) (fun _ => K ^ 2) (fun _ => 1) (fun _ => h) U

/-- Minimizer predicate on `okS` (`C^∞` fields). -/
def hMin (Ω : Set ℂ) (K h : ℝ) (U : Field) : Prop :=
  okS U ∧ ∀ W, okS W → hEnergy Ω K h U ≤ hEnergy Ω K h W

lemma hCoeffsOk (Ω : Set ℂ) {K : ℝ} (hK : 0 < K) (h : ℝ) :
    CoeffsOk Ω (fun _ => 1) (fun _ => 1) (fun _ => K ^ 2) (fun _ => 1) (fun _ => h) :=
  ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const,
    fun _ _ => ⟨one_pos, one_pos, sq_pos_of_pos hK, one_pos⟩⟩

lemma hDens_eq (K h : ℝ) (U : Field) (z : ℂ) :
    hDens K h U z =
      (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + (B U z - h) ^ 2 + K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2 / 4) / 2 := by
  simp only [hDens, dens, one_mul, div_one]; ring

lemma hDens_nonneg (K h : ℝ) (U : Field) (z : ℂ) : 0 ≤ hDens K h U z := by
  rw [hDens_eq]; positivity

lemma hB_bounds {Ω : Set ℂ} (hΩ : SmoothDom Ω) {K h : ℝ} (hK : 0 < K) (hh : 0 < h)
    {U : Field} (hm : hMin Ω K h U) :
    ∀ z ∈ closure Ω, 0 ≤ B U z ∧ B U z ≤ 2 * h := fun z hz => by
  have hb := IntProj.mb1_pointwise_barrier hΩ (hCoeffsOk Ω hK h) hm.1 hm.2 hh.le
    (fun _ _ => by rw [abs_of_pos hh]) z hz
  simp only [one_mul] at hb
  have h1 := abs_le.mp hb
  exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩

lemma hB_frontier {Ω : Set ℂ} (hΩ : SmoothDom Ω) {K h : ℝ} (hK : 0 < K)
    {U : Field} (hm : hMin Ω K h U) :
    ∀ z ∈ frontier Ω, B U z = h := fun z hz => by
  have h0 := EL.Yfield_zero_on_frontier hΩ (hCoeffsOk Ω hK h) hm.1 hm.2 z hz
  simp only [EL.Yfield, one_mul] at h0
  linarith only [h0]

lemma hdx_B {Ω : Set ℂ} (hΩ : SmoothDom Ω) {K h : ℝ} (hK : 0 < K)
    {U : Field} (hm : hMin Ω K h U) :
    ∀ z ∈ closure Ω, dx (B U) z = -(starRingEnd ℂ (U.1 z) * covY U z).im := fun z hz => by
  have h0 := EL.dx_Yfield_eq hΩ (hCoeffsOk Ω hK h) hm.1 hm.2 z hz
  have hY : EL.Yfield (fun _ => 1) (fun _ => h) U = fun w => B U w - h := funext fun w => by
    simp only [EL.Yfield, one_mul]
  rw [hY] at h0
  have hd : dx (fun w => B U w - h) z = dx (B U) z := by
    dsimp [dx]; exact deriv_sub_const h
  rw [hd] at h0; linarith only [h0]

lemma hdy_B {Ω : Set ℂ} (hΩ : SmoothDom Ω) {K h : ℝ} (hK : 0 < K)
    {U : Field} (hm : hMin Ω K h U) :
    ∀ z ∈ closure Ω, dy (B U) z = (starRingEnd ℂ (U.1 z) * covX U z).im := fun z hz => by
  have h0 := EL.dy_Yfield_eq hΩ (hCoeffsOk Ω hK h) hm.1 hm.2 z hz
  have hY : EL.Yfield (fun _ => 1) (fun _ => h) U = fun w => B U w - h := funext fun w => by
    simp only [EL.Yfield, one_mul]
  rw [hY] at h0
  have hd : dy (fun w => B U w - h) z = dy (B U) z := by
    dsimp [dy]; exact deriv_sub_const h
  rw [hd] at h0; linarith only [h0]

lemma hEnergy_le_trivial {Ω : Set ℂ} (_hΩ : SmoothDom Ω) {K h : ℝ}
    {U : Field} (hm : hMin Ω K h U) :
    hEnergy Ω K h U ≤ h ^ 2 * (volume Ω).toReal / 2 := by
  have htriv : okS (fun _ => (1 : ℂ), fun _ => (0 : ℝ), fun _ => (0 : ℝ)) :=
    ⟨contDiff_const, contDiff_const, contDiff_const⟩
  have hle := hm.2 _ htriv
  have hval : hEnergy Ω K h (fun _ => (1 : ℂ), fun _ => (0 : ℝ), fun _ => (0 : ℝ)) =
      h ^ 2 * (volume Ω).toReal / 2 := by
    dsimp [hEnergy, energy]
    have hpt : ∀ z, hDens K h (fun _ => (1 : ℂ), fun _ => (0 : ℝ), fun _ => (0 : ℝ)) z = h ^ 2 / 2 :=
      fun z => by
        rw [hDens_eq]
        simp [covX, covY, B, dx, dy, deriv_const]
    have hrew : (fun z => dens (fun _ => 1) (fun _ => 1) (fun _ => K ^ 2) (fun _ => 1) (fun _ => h)
        (fun _ => (1 : ℂ), fun _ => (0 : ℝ), fun _ => (0 : ℝ)) z) = fun _ => h ^ 2 / 2 := funext hpt
    rw [hrew, setIntegral_const, smul_eq_mul, Measure.real]; ring
  rw [hval] at hle; exact hle

/-- Pointwise modulus bound `‖U.1 z‖ ≤ 1` on `closure Ω` for any minimizer. -/
private lemma hasDerivAt_comp_sub {ψ : ℝ → ℝ} {f : ℝ → ℝ} {t0 df : ℝ}
    (hψ : Differentiable ℝ ψ) (hf : HasDerivAt f df 0) :
    HasDerivAt (fun t : ℝ => ψ (f t - t0)) (deriv ψ (f 0 - t0) * df) 0 :=
  (hψ (f 0 - t0)).hasDerivAt.comp 0 (hf.sub_const t0)

private lemma hP_norm_var_pt {K t0 : ℝ} {U : Field} (hU : okS U)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ smTop ψ) (w : ℂ) :
    let φ : ℂ → ℝ := fun y => ψ (‖U.1 y‖ ^ 2 - t0)
    let Q : ℂ → ℂ := fun y => (φ y : ℂ) * U.1 y
    (1 * ((covX U w * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) w)).re +
      (covY U w * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) w)).re) -
      K ^ 2 / 2 * (1 - ‖U.1 w‖ ^ 2) * (U.1 w * starRingEnd ℂ (Q w)).re) =
    φ w * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2) +
    deriv ψ (‖U.1 w‖ ^ 2 - t0) * (dx (fun y => ‖U.1 y‖ ^ 2) w ^ 2 + dy (fun y => ‖U.1 y‖ ^ 2) w ^ 2) / 2 +
    K ^ 2 / 2 * (‖U.1 w‖ ^ 2 - 1) * φ w * ‖U.1 w‖ ^ 2 := by
  intro φ Q
  have hnsq_cd : ContDiff ℝ smTop (fun y => ‖U.1 y‖ ^ 2) := by
    have : (fun y => ‖U.1 y‖ ^ 2) = fun y => (U.1 y).re ^ 2 + (U.1 y).im ^ 2 := funext fun y => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [this]
    exact ((Complex.reCLM.contDiff.comp hU.1).pow 2).add ((Complex.imCLM.contDiff.comp hU.1).pow 2)
  have hdx_lin : HasDerivAt (fun t : ℝ => w + (t : ℂ)) (1 : ℂ) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w
  have hdy_lin : HasDerivAt (fun t : ℝ => w + Complex.I * (t : ℂ)) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w
  have hns_x : HasDerivAt (fun t : ℝ => ‖U.1 (w + (t : ℂ))‖ ^ 2) (dx (fun y => ‖U.1 y‖ ^ 2) w) 0 := by
    have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa using (hnsq_cd.differentiable smTop_ne_zero w).hasFDerivAt) hdx_lin
    exact hd.congr_deriv (dx_eq_fderiv (hnsq_cd.differentiable smTop_ne_zero w)).symm
  have hns_y : HasDerivAt (fun t : ℝ => ‖U.1 (w + Complex.I * (t : ℂ))‖ ^ 2) (dy (fun y => ‖U.1 y‖ ^ 2) w) 0 := by
    have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa using (hnsq_cd.differentiable smTop_ne_zero w).hasFDerivAt) hdy_lin
    exact hd.congr_deriv (dy_eq_fderiv (hnsq_cd.differentiable smTop_ne_zero w)).symm
  have hψ_d : Differentiable ℝ ψ := hψ_cd.differentiable smTop_ne_zero
  have hd_φ_x : HasDerivAt (fun t : ℝ => φ (w + (t : ℂ)))
      (deriv ψ (‖U.1 w‖ ^ 2 - t0) * dx (fun y => ‖U.1 y‖ ^ 2) w) 0 := by
    simpa only [Complex.ofReal_zero, add_zero] using hasDerivAt_comp_sub (t0 := t0) hψ_d hns_x
  have hd_φ_y : HasDerivAt (fun t : ℝ => φ (w + Complex.I * (t : ℂ)))
      (deriv ψ (‖U.1 w‖ ^ 2 - t0) * dy (fun y => ‖U.1 y‖ ^ 2) w) 0 := by
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hasDerivAt_comp_sub (t0 := t0) hψ_d hns_y
  have hd_P_x : HasDerivAt (fun t : ℝ => U.1 (w + (t : ℂ))) (deriv (fun t : ℝ => U.1 (w + (t : ℂ))) 0) 0 :=
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa using (hU.1.differentiable smTop_ne_zero w).hasFDerivAt) hdx_lin).differentiableAt.hasDerivAt
  have hd_P_y : HasDerivAt (fun t : ℝ => U.1 (w + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => U.1 (w + Complex.I * (t : ℂ))) 0) 0 :=
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa using (hU.1.differentiable smTop_ne_zero w).hasFDerivAt) hdy_lin).differentiableAt.hasDerivAt
  have hcx_Q : covX (Q, U.2.1, U.2.2) w =
      (deriv ψ (‖U.1 w‖ ^ 2 - t0) * dx (fun y => ‖U.1 y‖ ^ 2) w : ℂ) * U.1 w + (φ w : ℂ) * covX U w := by
    dsimp [covX, Q]
    have hm1 := (hd_φ_x.ofReal_comp).mul hd_P_x
    have hd_eq : deriv (fun t : ℝ => (φ (w + (t : ℂ)) : ℂ) * U.1 (w + (t : ℂ))) 0 =
        ((deriv ψ (‖U.1 w‖ ^ 2 - t0) * dx (fun y => ‖U.1 y‖ ^ 2) w : ℝ) : ℂ) * U.1 w +
        (φ w : ℂ) * deriv (fun t : ℝ => U.1 (w + (t : ℂ))) 0 := by
      have := hm1.deriv; change deriv (fun t : ℝ => (φ (w + (t : ℂ)) : ℂ) * U.1 (w + (t : ℂ))) 0 = _ at this
      simpa only [Complex.ofReal_zero, add_zero] using this
    rw [hd_eq]; push_cast; ring
  have hcy_Q : covY (Q, U.2.1, U.2.2) w =
      (deriv ψ (‖U.1 w‖ ^ 2 - t0) * dy (fun y => ‖U.1 y‖ ^ 2) w : ℂ) * U.1 w + (φ w : ℂ) * covY U w := by
    dsimp [covY, Q]
    have hm1 := (hd_φ_y.ofReal_comp).mul hd_P_y
    have hd_eq : deriv (fun t : ℝ => (φ (w + Complex.I * (t : ℂ)) : ℂ) * U.1 (w + Complex.I * (t : ℂ))) 0 =
        ((deriv ψ (‖U.1 w‖ ^ 2 - t0) * dy (fun y => ‖U.1 y‖ ^ 2) w : ℝ) : ℂ) * U.1 w +
        (φ w : ℂ) * deriv (fun t : ℝ => U.1 (w + Complex.I * (t : ℂ))) 0 := by
      have := hm1.deriv; change deriv (fun t : ℝ => (φ (w + Complex.I * (t : ℂ)) : ℂ) * U.1 (w + Complex.I * (t : ℂ))) 0 = _ at this
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using this
    rw [hd_eq]; push_cast; ring
  have hdx_ns : dx (fun y => ‖U.1 y‖ ^ 2) w = 2 * (covX U w * starRingEnd ℂ (U.1 w)).re := by
    have h1 : (fun t : ℝ => ‖U.1 (w + (t : ℂ))‖ ^ 2) =
        fun t : ℝ => (U.1 (w + (t : ℂ))).re ^ 2 + (U.1 (w + (t : ℂ))).im ^ 2 := funext fun t => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hre : HasDerivAt (fun t : ℝ => (U.1 (w + (t : ℂ))).re) (deriv (fun t : ℝ => U.1 (w + (t : ℂ))) 0).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_P_x
    have him : HasDerivAt (fun t : ℝ => (U.1 (w + (t : ℂ))).im) (deriv (fun t : ℝ => U.1 (w + (t : ℂ))) 0).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd_P_x
    dsimp [dx]; rw [h1]
    have hd := ((hre.pow 2).add (him.pow 2)).deriv
    change deriv (fun t : ℝ => (U.1 (w + (t : ℂ))).re ^ 2 + (U.1 (w + (t : ℂ))).im ^ 2) 0 = _ at hd
    rw [hd]
    dsimp [covX]; simp only [add_zero, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hdy_ns : dy (fun y => ‖U.1 y‖ ^ 2) w = 2 * (covY U w * starRingEnd ℂ (U.1 w)).re := by
    have h1 : (fun t : ℝ => ‖U.1 (w + Complex.I * (t : ℂ))‖ ^ 2) =
        fun t : ℝ => (U.1 (w + Complex.I * (t : ℂ))).re ^ 2 + (U.1 (w + Complex.I * (t : ℂ))).im ^ 2 := funext fun t => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hre : HasDerivAt (fun t : ℝ => (U.1 (w + Complex.I * (t : ℂ))).re) (deriv (fun t : ℝ => U.1 (w + Complex.I * (t : ℂ))) 0).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_P_y
    have him : HasDerivAt (fun t : ℝ => (U.1 (w + Complex.I * (t : ℂ))).im) (deriv (fun t : ℝ => U.1 (w + Complex.I * (t : ℂ))) 0).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd_P_y
    dsimp [dy]; rw [h1]
    have hd := ((hre.pow 2).add (him.pow 2)).deriv
    change deriv (fun t : ℝ => (U.1 (w + Complex.I * (t : ℂ))).re ^ 2 + (U.1 (w + Complex.I * (t : ℂ))).im ^ 2) 0 = _ at hd
    rw [hd]
    dsimp [covY]; simp only [mul_zero, add_zero, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hcx_Q, hcy_Q]
  dsimp only [Q]
  have hmul_sq : ∀ c : ℂ, (c * starRingEnd ℂ c).re = ‖c‖ ^ 2 := fun c => by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
  have hre_r : ∀ (a b : ℂ) (r : ℝ), (a * ((r : ℂ) * b)).re = r * (a * b).re := fun a b r => by
    rw [← mul_assoc, mul_comm a, mul_assoc]; simp [Complex.mul_re]
  simp only [map_add, map_mul, Complex.conj_ofReal, mul_add, Complex.add_re, one_mul, ← Complex.ofReal_mul]
  rw [hre_r (covX U w) (starRingEnd ℂ (U.1 w)) _, hre_r (covX U w) (starRingEnd ℂ (covX U w)) _,
      hre_r (covY U w) (starRingEnd ℂ (U.1 w)) _, hre_r (covY U w) (starRingEnd ℂ (covY U w)) _,
      hre_r (U.1 w) (starRingEnd ℂ (U.1 w)) _, hmul_sq, hmul_sq, hmul_sq, hdx_ns, hdy_ns]
  ring

lemma hP_norm_le_one {Ω : Set ℂ} (hΩ : SmoothDom Ω) {K h : ℝ} (hK : 0 < K)
    {U : Field} (hm : hMin Ω K h U) :
    ∀ z ∈ closure Ω, ‖U.1 z‖ ≤ 1 := fun z hz => by
  by_contra hgt; push Not at hgt
  let ε : ℝ := (‖U.1 z‖ ^ 2 - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; nlinarith only [hgt]
  let t0 : ℝ := 1 + ε
  let ψ : ℝ → ℝ := expNegInvGlue
  have hψ_cd : ContDiff ℝ smTop ψ :=
    (expNegInvGlue.contDiff (n := ⊤)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hψ_nn : ∀ u, 0 ≤ ψ u := expNegInvGlue.nonneg
  have hψ_pos : ∀ u, 0 < u → 0 < ψ u := fun _ hu => expNegInvGlue.pos_of_pos hu
  have hψ_deriv_nn : ∀ u, 0 ≤ deriv ψ u := fun u => by
    by_cases hu : u ≤ 0
    · by_cases hlt : u < 0
      · have heq : ψ =ᶠ[𝓝 u] fun _ => 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun v hv => expNegInvGlue.zero_of_nonpos hv.le
        rw [heq.deriv_eq, deriv_const]
      · have hu0 : u = 0 := le_antisymm hu (not_lt.mp hlt); rw [hu0]
        have hd := (hψ_cd.differentiable smTop_ne_zero 0).hasDerivAt
        have hlim : Tendsto (fun t : ℝ => (ψ t - ψ 0) / t) (𝓝[<] 0) (𝓝 (deriv ψ 0)) :=
          (hd.tendsto_slope_zero_left).congr fun t => by simp [smul_eq_mul, inv_mul_eq_div]
        have h0_l : Tendsto (fun t : ℝ => (ψ t - ψ 0) / t) (𝓝[<] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => by
            simp [ψ, expNegInvGlue.zero_of_nonpos ht.le, expNegInvGlue.zero_of_nonpos le_rfl])
        linarith only [tendsto_nhds_unique hlim h0_l]
    · push Not at hu
      have heq : ψ =ᶠ[𝓝 u] fun v => Real.exp (-v⁻¹) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu) fun v hv => by
          dsimp [ψ, expNegInvGlue]; rw [ite_eq_right (not_le.mpr hv)]
      rw [heq.deriv_eq]
      have hd : HasDerivAt (fun v : ℝ => Real.exp (-v⁻¹)) (Real.exp (-u⁻¹) * (u ^ 2)⁻¹) u := by
        have h1 : HasDerivAt (fun v : ℝ => -v⁻¹) ((u ^ 2)⁻¹) u := by
          have h0 := (hasDerivAt_inv hu.ne').neg
          convert h0 using 1; field_simp [hu.ne']
        exact h1.exp
      rw [hd.deriv]; positivity
  let φ : ℂ → ℝ := fun w => ψ (‖U.1 w‖ ^ 2 - t0)
  have hnsq_cd : ContDiff ℝ smTop (fun w => ‖U.1 w‖ ^ 2) := by
    have : (fun w => ‖U.1 w‖ ^ 2) = fun w => (U.1 w).re ^ 2 + (U.1 w).im ^ 2 := funext fun w => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [this]
    exact ((Complex.reCLM.contDiff.comp hm.1.1).pow 2).add ((Complex.imCLM.contDiff.comp hm.1.1).pow 2)
  have hφ_cd : ContDiff ℝ smTop φ := hψ_cd.comp (hnsq_cd.sub contDiff_const)
  let Q : ℂ → ℂ := fun w => (φ w : ℂ) * U.1 w
  have hQ_cd : ContDiff ℝ smTop Q := (Complex.ofRealCLM.contDiff.comp hφ_cd).mul hm.1.1
  have hv := EL.first_var_P hΩ (hCoeffsOk Ω hK h) hm.1 hm.2 hQ_cd
  let g_int : ℂ → ℝ := fun w =>
    φ w * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2) +
    deriv ψ (‖U.1 w‖ ^ 2 - t0) * (dx (fun y => ‖U.1 y‖ ^ 2) w ^ 2 + dy (fun y => ‖U.1 y‖ ^ 2) w ^ 2) / 2 +
    K ^ 2 / 2 * (‖U.1 w‖ ^ 2 - 1) * φ w * ‖U.1 w‖ ^ 2
  have hpt_eq : ∀ w, (1 * ((covX U w * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) w)).re +
      (covY U w * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) w)).re) -
      K ^ 2 / 2 * (1 - ‖U.1 w‖ ^ 2) * (U.1 w * starRingEnd ℂ (Q w)).re) = g_int w :=
    fun w => hP_norm_var_pt hm.1 hψ_cd w
  simp_rw [hpt_eq] at hv
  have hg_nn : ∀ w, 0 ≤ g_int w := fun w => by
    dsimp only [g_int]
    have h1 : 0 ≤ φ w * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2) := mul_nonneg (hψ_nn _) (by positivity)
    have h2 : 0 ≤ deriv ψ (‖U.1 w‖ ^ 2 - t0) * (dx (fun y => ‖U.1 y‖ ^ 2) w ^ 2 + dy (fun y => ‖U.1 y‖ ^ 2) w ^ 2) / 2 :=
      div_nonneg (mul_nonneg (hψ_deriv_nn _) (by positivity)) (by norm_num)
    have h3 : 0 ≤ K ^ 2 / 2 * (‖U.1 w‖ ^ 2 - 1) * φ w * ‖U.1 w‖ ^ 2 := by
      by_cases hle : ‖U.1 w‖ ^ 2 - t0 ≤ 0
      · simp [φ, ψ, expNegInvGlue.zero_of_nonpos hle]
      · push Not at hle
        have hgt1 : 0 ≤ ‖U.1 w‖ ^ 2 - 1 := by dsimp [t0] at hle; linarith only [hle, hε]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hgt1) (hψ_nn _)) (sq_nonneg _)
    linarith only [h1, h2, h3]
  have hg_cont : Continuous g_int := by
    have hdψ_c : Continuous (deriv ψ) := hψ_cd.continuous_deriv one_le_smTop
    exact (hφ_cd.continuous.mul (((contDiff_covX hm.1).continuous.norm.pow 2).add ((contDiff_covY hm.1).continuous.norm.pow 2))).add
      (((hdψ_c.comp (hnsq_cd.continuous.sub continuous_const)).mul (((contDiff_dx hnsq_cd).continuous.pow 2).add ((contDiff_dy hnsq_cd).continuous.pow 2))).div_const 2) |>.add
      ((((continuous_const.mul (hnsq_cd.continuous.sub continuous_const)).mul hφ_cd.continuous)).mul hnsq_cd.continuous)
  have hpos_z : 0 < g_int z := by
    dsimp only [g_int]
    have h1 : 0 ≤ φ z * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) := mul_nonneg (hψ_nn _) (by positivity)
    have h2 : 0 ≤ deriv ψ (‖U.1 z‖ ^ 2 - t0) * (dx (fun y => ‖U.1 y‖ ^ 2) z ^ 2 + dy (fun y => ‖U.1 y‖ ^ 2) z ^ 2) / 2 :=
      div_nonneg (mul_nonneg (hψ_deriv_nn _) (by positivity)) (by norm_num)
    have hsub_pos : 0 < ‖U.1 z‖ ^ 2 - t0 := by dsimp [t0, ε]; nlinarith only [hgt]
    have h3 : 0 < K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * φ z * ‖U.1 z‖ ^ 2 :=
      mul_pos (mul_pos (mul_pos (by positivity) (by nlinarith only [hgt])) (hψ_pos _ hsub_pos)) (by nlinarith only [hgt])
    linarith only [h1, h2, h3]
  obtain ⟨δ, hδ, hδ_p⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g_int z / 2) (half_pos hpos_z)
  obtain ⟨w, hw_Ω, hw_b⟩ := Metric.mem_closure_iff.mp hz δ hδ
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hΩ.1 w hw_Ω
  let r' := min ρ (δ - dist z w)
  have hr'_pos : 0 < r' := lt_min hρ (sub_pos.mpr hw_b)
  have hb_sub : Metric.ball w r' ⊆ Ω := (Metric.ball_subset_ball (min_le_left _ _)).trans hρ_sub
  have hvol_pos : 0 < (volume (Metric.ball w r')).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume w hr'_pos).ne' measure_ball_lt_top.ne
  have hlo : (volume (Metric.ball w r')).toReal * (g_int z / 2) ≤ ∫ y in Metric.ball w r', g_int y := by
    calc (volume (Metric.ball w r')).toReal * (g_int z / 2)
        = ∫ _y in Metric.ball w r', g_int z / 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ ∫ y in Metric.ball w r', g_int y :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall w r') |>.mono_set Metric.ball_subset_closedBall)
            Metric.isOpen_ball.measurableSet fun y hy => by
              have hd : dist y z < δ := (dist_triangle y w z).trans_lt (by
                have h1 : dist y w < r' := Metric.mem_ball.mp hy
                have h2 : r' ≤ δ - dist z w := min_le_right _ _
                linarith only [h1, h2, dist_comm w z])
              have := hδ_p hd; rw [Real.dist_eq] at this; linarith only [(abs_lt.mp this).1]
  have hle_Ω : ∫ y in Metric.ball w r', g_int y ≤ ∫ y in Ω, g_int y :=
    setIntegral_mono_set (intOn_of_contOn_compact hΩ.2.2.1 hg_cont.continuousOn)
      (Filter.Eventually.of_forall hg_nn) (Filter.Eventually.of_forall hb_sub)
  linarith only [hlo, hle_Ω, hv, mul_pos hvol_pos (half_pos hpos_z)]

lemma hL2_bounds {Ω : Set ℂ} (hΩ : SmoothDom Ω) {K h : ℝ} (hK : 0 < K)
    {U : Field} (hm : hMin Ω K h U) :
    (∫ z in Ω, (dx (B U) z ^ 2 + dy (B U) z ^ 2)) ≤ h ^ 2 * (volume Ω).toReal ∧
    (∫ z in Ω, (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2)) ≤ h ^ 2 * (volume Ω).toReal ∧
    (∫ z in Ω, K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2) ≤ 4 * h ^ 2 * (volume Ω).toReal := by
  have hE := hEnergy_le_trivial hΩ hm
  have hI_d := intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK h) hm.1)
  have hI_cov : IntegrableOn (fun z : ℂ => ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1
      (((contDiff_covX hm.1).continuous.norm.pow 2).add ((contDiff_covY hm.1).continuous.norm.pow 2)).continuousOn
  have hI_pot : IntegrableOn (fun z : ℂ => K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1
      ((continuous_const (y := K ^ 2)).mul
        (((continuous_const (y := (1 : ℝ))).sub (hm.1.1.continuous.norm.pow 2)).pow 2)).continuousOn
  have hcov : ∫ z in Ω, (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) ≤ h ^ 2 * (volume Ω).toReal := by
    have hm1 := setIntegral_mono_on hI_cov (hI_d.const_mul 2) hΩ.1.measurableSet fun z _ => by
      change ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 ≤ 2 * hDens K h U z; rw [hDens_eq]
      linarith only [sq_nonneg (B U z - h), mul_nonneg (sq_nonneg K) (sq_nonneg (1 - ‖U.1 z‖ ^ 2))]
    have hrhs : ∫ z in Ω, (2 : ℝ) * dens (fun _ => 1) (fun _ => 1) (fun _ => K ^ 2) (fun _ => 1) (fun _ => h) U z =
        2 * hEnergy Ω K h U := integral_const_mul 2 _
    linarith only [hm1, hrhs, hE]
  have hpot : ∫ z in Ω, K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2 ≤ 4 * h ^ 2 * (volume Ω).toReal := by
    have hm1 := setIntegral_mono_on hI_pot (hI_d.const_mul 8) hΩ.1.measurableSet fun z _ => by
      change K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2 ≤ 8 * hDens K h U z; rw [hDens_eq]
      linarith only [sq_nonneg ‖covX U z‖, sq_nonneg ‖covY U z‖, sq_nonneg (B U z - h)]
    have hrhs : ∫ z in Ω, (8 : ℝ) * dens (fun _ => 1) (fun _ => 1) (fun _ => K ^ 2) (fun _ => 1) (fun _ => h) U z =
        8 * hEnergy Ω K h U := integral_const_mul 8 _
    linarith only [hm1, hrhs, hE]
  have hP1 := hP_norm_le_one hΩ hK hm
  have hBgrad : ∫ z in Ω, (dx (B U) z ^ 2 + dy (B U) z ^ 2) ≤ h ^ 2 * (volume Ω).toReal := by
    have hI_bg : IntegrableOn (fun z : ℂ => dx (B U) z ^ 2 + dy (B U) z ^ 2) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1
        (((contDiff_dx (contDiff_B hm.1)).continuous.pow 2).add ((contDiff_dy (contDiff_B hm.1)).continuous.pow 2)).continuousOn
    refine (setIntegral_mono_on hI_bg hI_cov hΩ.1.measurableSet fun z hz => ?_).trans hcov
    rw [hdx_B hΩ hK hm z (subset_closure hz), hdy_B hΩ hK hm z (subset_closure hz)]
    have h1 : (-(starRingEnd ℂ (U.1 z) * covY U z).im) ^ 2 ≤ ‖covY U z‖ ^ 2 := by
      rw [neg_sq]
      calc (starRingEnd ℂ (U.1 z) * covY U z).im ^ 2
          ≤ ‖starRingEnd ℂ (U.1 z) * covY U z‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ = ‖U.1 z‖ ^ 2 * ‖covY U z‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
        _ ≤ 1 * ‖covY U z‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hP1 z (subset_closure hz), norm_nonneg (U.1 z)]) (sq_nonneg _)
        _ = ‖covY U z‖ ^ 2 := one_mul _
    have h2 : (starRingEnd ℂ (U.1 z) * covX U z).im ^ 2 ≤ ‖covX U z‖ ^ 2 := by
      calc (starRingEnd ℂ (U.1 z) * covX U z).im ^ 2
          ≤ ‖starRingEnd ℂ (U.1 z) * covX U z‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ = ‖U.1 z‖ ^ 2 * ‖covX U z‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
        _ ≤ 1 * ‖covX U z‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hP1 z (subset_closure hz), norm_nonneg (U.1 z)]) (sq_nonneg _)
        _ = ‖covX U z‖ ^ 2 := one_mul _
    linarith only [h1, h2]
  exact ⟨hBgrad, hcov, hpot⟩

end GeoMovingDisc

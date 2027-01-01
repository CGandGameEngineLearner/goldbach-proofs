import Mathlib
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.StressPullback
import Conjectures.EdgePublic.GeoMovingDiscOscillation.VortexTheo

open MeasureTheory Filter Topology
open scoped Classical

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-!
# Step 7: Interior Vortex + Flux Insertion Bound

Combines `mt8_pullback_energy` with signed vortex insertion `wSigned K z m` (`m = ±1`)
on the pulled-back field `U_F = pullbackField U F`, proves the one-sided bound
`0 ≤ π log(K d) + 2 π m (B U z - h) + C_int` by letting the Picard iteration count `N → ∞`,
and deduces the full interior pointwise bound `|B U z - h| ≤ (1/2) log(K d) + C`
whenever `closedBall z (16 d) ⊆ Ω` and the transport hypotheses hold for both `m = ±1`.
-/

/-- Signed smooth vortex factor: `wPt K z` for `m = 1` and its complex conjugate for `m = -1`. -/
noncomputable def wSigned (K : ℝ) (z : ℂ) (m : ℝ) (x : ℂ) : ℂ :=
  if m = 1 then wPt K z x else starRingEnd ℂ (wPt K z x)

/-- Unit angular factor `u_m(x) = ((x - z) / ‖x - z‖)^m` for `m ∈ {1, -1}`. -/
noncomputable def uSigned (z : ℂ) (m : ℝ) (x : ℂ) : ℂ :=
  if m = 1 then (x - z) / (‖x - z‖ : ℂ) else starRingEnd ℂ ((x - z) / (‖x - z‖ : ℂ))

lemma contDiff_wSigned {K : ℝ} (hK : 0 < K) (z : ℂ) (m : ℝ) :
    ContDiff ℝ smTop (wSigned K z m) := by
  by_cases hm : m = 1
  · have heq : wSigned K z m = wPt K z := funext fun x => by simp [wSigned, hm]
    rw [heq]; exact contDiff_wPt hK z
  · have heq : wSigned K z m = fun x => Complex.conjCLE (wPt K z x) := funext fun x => by
      simp [wSigned, hm]
    rw [heq]
    exact Complex.conjCLE.contDiff.comp (contDiff_wPt hK z)

lemma norm_wSigned (K : ℝ) (z : ℂ) (m : ℝ) (x : ℂ) :
    ‖wSigned K z m x‖ = coreCut K z x := by
  dsimp [wSigned]; split_ifs
  · exact norm_wPt K z x
  · rw [Complex.norm_conj]; exact norm_wPt K z x

lemma norm_uSigned (z : ℂ) (m : ℝ) {x : ℂ} (hx : x ≠ z) :
    ‖uSigned z m x‖ = 1 := by
  have hr : ‖x - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  dsimp [uSigned]; split_ifs
  · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hr]
  · rw [Complex.norm_conj, norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hr]

lemma wSigned_eq_mul_uSigned (K : ℝ) (z : ℂ) (m : ℝ) {x : ℂ} (hx : x ≠ z) :
    wSigned K z m x = (coreCut K z x : ℂ) * uSigned z m x := by
  dsimp [wSigned, uSigned, wPt]; split_ifs
  · simp
  · simp

lemma deriv_wSigned_x {K : ℝ} (hK : 0 < K) (z : ℂ) {m : ℝ} (hm : m = 1 ∨ m = -1)
    {x : ℂ} (hx : x ≠ z) :
    deriv (fun t : ℝ => wSigned K z m (x + (t : ℂ))) 0 =
      ((dx (coreCut K z) x : ℂ) + Complex.I * ((coreCut K z x * (m * etaX z x) : ℝ) : ℂ)) * uSigned z m x := by
  rcases hm with rfl | rfl
  · have heq : (fun t : ℝ => wSigned K z 1 (x + (t : ℂ))) = fun t : ℝ => wPt K z (x + (t : ℂ)) :=
      funext fun t => by simp [wSigned]
    rw [heq, deriv_wPt_x hK z x]; simp only [hx, ↓reduceIte]
    have hw : wPt K z x = (coreCut K z x : ℂ) * uSigned z 1 x := by
      simpa [wSigned] using wSigned_eq_mul_uSigned K z 1 hx
    rw [hw]
    dsimp [uSigned]; simp only [↓reduceIte, one_mul]; push_cast; ring
  · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    have heq : (fun t : ℝ => wSigned K z (-1) (x + (t : ℂ))) =
        fun t : ℝ => Complex.conjCLE (wPt K z (x + (t : ℂ))) := funext fun t => by simp [wSigned, hne1]
    have hlin : HasDerivAt (fun t : ℝ => x + (t : ℂ)) (1 : ℂ) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add x
    have hfd : HasFDerivAt (wPt K z) (fderiv ℝ (wPt K z) x) (x + ((0 : ℝ) : ℂ)) := by
      simp only [Complex.ofReal_zero, add_zero]
      exact ((contDiff_wPt hK z).differentiable smTop_ne_zero x).hasFDerivAt
    have hd_w : HasDerivAt (fun t : ℝ => wPt K z (x + (t : ℂ)))
        (deriv (fun t : ℝ => wPt K z (x + (t : ℂ))) 0) 0 := by
      simpa [Function.comp_def] using (hfd.comp_hasDerivAt (0 : ℝ) hlin).differentiableAt.hasDerivAt
    have hconj := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_w).deriv
    rw [heq]
    change deriv (⇑Complex.conjCLE ∘ fun t : ℝ => wPt K z (x + (t : ℂ))) 0 = _
    rw [hconj, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, deriv_wPt_x hK z x]; simp only [hx, ↓reduceIte]
    have hw : wPt K z x = (coreCut K z x : ℂ) * ((x - z) / (‖x - z‖ : ℂ)) := by
      dsimp [wPt]; simp [hx]
    rw [hw]
    dsimp [uSigned]; simp only [hne1, ↓reduceIte, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring

lemma deriv_wSigned_y {K : ℝ} (hK : 0 < K) (z : ℂ) {m : ℝ} (hm : m = 1 ∨ m = -1)
    {x : ℂ} (hx : x ≠ z) :
    deriv (fun t : ℝ => wSigned K z m (x + Complex.I * (t : ℂ))) 0 =
      ((dy (coreCut K z) x : ℂ) + Complex.I * ((coreCut K z x * (m * etaY z x) : ℝ) : ℂ)) * uSigned z m x := by
  rcases hm with rfl | rfl
  · have heq : (fun t : ℝ => wSigned K z 1 (x + Complex.I * (t : ℂ))) = fun t : ℝ => wPt K z (x + Complex.I * (t : ℂ)) :=
      funext fun t => by simp [wSigned]
    rw [heq, deriv_wPt_y hK z x]; simp only [hx, ↓reduceIte]
    have hw : wPt K z x = (coreCut K z x : ℂ) * uSigned z 1 x := by
      simpa [wSigned] using wSigned_eq_mul_uSigned K z 1 hx
    rw [hw]
    dsimp [uSigned]; simp only [↓reduceIte, one_mul]; push_cast; ring
  · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    have heq : (fun t : ℝ => wSigned K z (-1) (x + Complex.I * (t : ℂ))) =
        fun t : ℝ => Complex.conjCLE (wPt K z (x + Complex.I * (t : ℂ))) := funext fun t => by simp [wSigned, hne1]
    have hlin : HasDerivAt (fun t : ℝ => x + Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add x
    have hfd : HasFDerivAt (wPt K z) (fderiv ℝ (wPt K z) x) (x + Complex.I * ((0 : ℝ) : ℂ)) := by
      simp only [Complex.ofReal_zero, mul_zero, add_zero]
      exact ((contDiff_wPt hK z).differentiable smTop_ne_zero x).hasFDerivAt
    have hd_w : HasDerivAt (fun t : ℝ => wPt K z (x + Complex.I * (t : ℂ)))
        (deriv (fun t : ℝ => wPt K z (x + Complex.I * (t : ℂ))) 0) 0 := by
      simpa [Function.comp_def] using (hfd.comp_hasDerivAt (0 : ℝ) hlin).differentiableAt.hasDerivAt
    have hconj := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_w).deriv
    rw [heq]
    change deriv (⇑Complex.conjCLE ∘ fun t : ℝ => wPt K z (x + Complex.I * (t : ℂ))) 0 = _
    rw [hconj, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, deriv_wPt_y hK z x]; simp only [hx, ↓reduceIte]
    have hw : wPt K z x = (coreCut K z x : ℂ) * ((x - z) / (‖x - z‖ : ℂ)) := by
      dsimp [wPt]; simp [hx]
    rw [hw]
    dsimp [uSigned]; simp only [hne1, ↓reduceIte, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring

/-- Smoothness of `x ↦ coreCut K z x ^ 2 * etaX z x` and `etaY z x` on `ℂ`. -/
lemma contDiff_coreCut_sq_eta {K : ℝ} (hK : 0 < K) (z : ℂ) :
    ContDiff ℝ smTop (fun x => coreCut K z x ^ 2 * etaX z x) ∧
    ContDiff ℝ smTop (fun x => coreCut K z x ^ 2 * etaY z x) := by
  have hg_cd := (contDiff_coreCut hK z).pow 2
  have hns : ContDiff ℝ smTop (fun w : ℂ => ‖w - z‖ ^ 2) := by
    have : (fun w : ℂ => ‖w - z‖ ^ 2) = fun w => (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 :=
      funext fun w => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [this]
    exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
  have hmake : ∀ f : ℂ → ℝ, (∀ x, x ≠ z → ContDiffAt ℝ smTop f x) →
      ContDiff ℝ smTop (fun x => coreCut K z x ^ 2 * f x) := fun f hf =>
    contDiff_iff_contDiffAt.mpr fun x => by
      by_cases hlt : ‖x - z‖ < 1 / (2 * K)
      · have hev : (fun w => coreCut K z w ^ 2 * f w) =ᶠ[𝓝 x] fun _ => 0 :=
          Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hlt)
            fun w hw => by
              dsimp only; rw [coreCut_zero_of_le hK z w (show ‖w - z‖ < 1 / (2 * K) from hw).le]; ring
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hne : x ≠ z := fun h => by rw [h, sub_self, norm_zero] at hlt; linarith only [hlt, show (0 : ℝ) < 1 / (2 * K) by positivity]
        exact hg_cd.contDiffAt.mul (hf x hne)
  refine ⟨hmake (etaX z) fun x hne => ?_, hmake (etaY z) fun x hne => ?_⟩
  · exact (Complex.imCLM.contDiff.sub contDiff_const).neg.contDiffAt.div hns.contDiffAt
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  · exact (Complex.reCLM.contDiff.sub contDiff_const).contDiffAt.div hns.contDiffAt
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

/-- Exact invariance of `S` under `F = picardMap` (since `F` is bijective and `F = id` outside `S`). -/
lemma picardMap_mem_S_iff {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) (x : ℂ) :
    picardMap W1 W2 J N x ∈ S ↔ x ∈ S := by
  constructor
  · intro hFx
    by_contra hx
    have heq : picardMap W1 W2 J N x = x := picardF_fixed_out H N 1 hx
    exact hx (heq ▸ hFx)
  · intro hx
    by_contra hFx
    have heq : picardInv W1 W2 J N (picardMap W1 W2 J N x) = picardMap W1 W2 J N x :=
      picardInv_fixed_out H N hFx
    rw [picardInv_left_inv H N x] at heq
    exact hFx (heq ▸ hx)

/-- Inside `ball z (d / 4)`, `F = id` and `DF = I`, so `U_F` agrees with `U` in value and covariant derivatives. -/
private lemma picard_id_derivs_inside {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) {x : ℂ} (hx : x ∈ Metric.ball z (d / 4)) :
    let F := picardMap W1 W2 J N
    F x = x ∧ D11 F x = 1 ∧ D12 F x = 0 ∧ D21 F x = 0 ∧ D22 F x = 1 := by
  dsimp only
  have hnhds : Metric.ball z (d / 4) ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
  have hF_ev : picardMap W1 W2 J N =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem hnhds fun u hu => picardF_fixed_in H N 1 hu
  have hre_ev : (fun u => (picardMap W1 W2 J N u).re) =ᶠ[𝓝 x] fun u => u.re :=
    hF_ev.mono fun u hu => by simp [hu]
  have him_ev : (fun u => (picardMap W1 W2 J N u).im) =ᶠ[𝓝 x] fun u => u.im :=
    hF_ev.mono fun u hu => by simp [hu]
  have hdx_eq : ∀ {f g : ℂ → ℝ}, f =ᶠ[𝓝 x] g → dx f x = dx g x := fun {f g} hev => by
    have hc : ContinuousAt (fun s : ℝ => x + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
    dsimp [dx]; exact (hev.comp_tendsto (by simpa using hc.tendsto)).deriv_eq
  have hdy_eq : ∀ {f g : ℂ → ℝ}, f =ᶠ[𝓝 x] g → dy f x = dy g x := fun {f g} hev => by
    have hc : ContinuousAt (fun s : ℝ => x + Complex.I * (s : ℂ)) 0 :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    dsimp [dy]; exact (hev.comp_tendsto (by simpa using hc.tendsto)).deriv_eq
  exact ⟨picardF_fixed_in H N 1 hx,
    by dsimp [D11]; rw [hdx_eq hre_ev]; exact (D_id x).1,
    by dsimp [D12]; rw [hdy_eq hre_ev]; exact (D_id x).2.1,
    by dsimp [D21]; rw [hdx_eq him_ev]; exact (D_id x).2.2.1,
    by dsimp [D22]; rw [hdy_eq him_ev]; exact (D_id x).2.2.2⟩

/-- Pointwise AM-GM bound on the cross-term error `fCross - fCrossMain` supported on `d / 4 ≤ ‖x - z‖ ≤ d`. -/
lemma interior_vortex_cross_err_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {z : ℂ} {d h m K E_mat : ℝ} {S : Set ℂ} {C_W C_J : ℝ}
    {W1 W2 J : ℂ → ℝ} {U : Field}
    (H : TransportHyp z d h S C_W C_J W1 W2 J)
    (hSΩ : S ⊆ Ω) (hS_cl : IsClosed S) (hball_S : Metric.closedBall z d ⊆ S)
    (hK : 1 ≤ K) (hKd : 8 ≤ K * d) (hm_sign : m = 1 ∨ m = -1)
    (hm : hMin Ω K h U)
    (hEmat : ∫ x in S, etaW z d h x ^ 2 * matterDens K U x ≤ E_mat)
    (N : ℕ) :
    let F := picardMap W1 W2 J (N + 1)
    let U_F := pullbackField U F
    let g := coreCut K z
    let gv1 := fun x => g x ^ 2 * (m * (1 - a0Unit (‖x - z‖ / d)) * etaX z x)
    let gv2 := fun x => g x ^ 2 * (m * (1 - a0Unit (‖x - z‖ / d)) * etaY z x)
    let BF := fun x => B U (F x)
    let fCross := fun x =>
      (starRingEnd ℂ (U_F.1 x) * covX U_F x).im * gv1 x +
      (starRingEnd ℂ (U_F.1 x) * covY U_F x).im * gv2 x
    let fCrossMain := fun x => dy BF x * gv1 x - dx BF x * gv2 x
    ∫ x in Ω, (fCross x - fCrossMain x) ≤ 4096 ^ 2 * Real.pi + 8 * C_W ^ 2 * E_mat := by
  intro F U_F g gv1 gv2 BF fCross fCrossMain
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hball_Ω : Metric.closedBall z d ⊆ Ω := hball_S.trans hSΩ
  have hinvK_le : 1 / K ≤ d / 8 := by rw [div_le_div_iff₀ hK_pos (by norm_num)]; linarith only [hKd]
  have hm_abs : |m| = 1 := by rcases hm_sign with rfl | rfl <;> norm_num
  set G := picardInv W1 W2 J (N + 1)
  have hF_cd : ContDiff ℝ smTop F := contDiff_picardMap H (N + 1)
  have hUF_ok : okS U_F := okS_pullbackField hm.1 hF_cd
  have hBF_cd : ContDiff ℝ smTop BF := (contDiff_B hm.1).comp hF_cd
  have hα_cd := contDiff_alpha (z := z) (m := m) H.hd
  have hge_cd := contDiff_coreCut_sq_eta hK_pos z
  have hgv1_eq : ∀ x, gv1 x = m * (g x ^ 2 * etaX z x) - alpha1 z d m x := fun x => by
    have hga : g x ^ 2 * alpha1 z d m x = alpha1 z d m x := by
      by_cases hle : ‖x - z‖ ≤ d / 2
      · rw [(alpha_zero_of_le H.hd hle).1, mul_zero]
      · push Not at hle
        have hge : 1 / K ≤ ‖x - z‖ := hinvK_le.trans (by linarith only [hle, H.hd])
        dsimp [g]; rw [coreCut_one_of_ge hK_pos z x hge]; ring
    dsimp [gv1, alpha1] at hga ⊢; linarith only [hga]
  have hgv2_eq : ∀ x, gv2 x = m * (g x ^ 2 * etaY z x) - alpha2 z d m x := fun x => by
    have hga : g x ^ 2 * alpha2 z d m x = alpha2 z d m x := by
      by_cases hle : ‖x - z‖ ≤ d / 2
      · rw [(alpha_zero_of_le H.hd hle).2, mul_zero]
      · push Not at hle
        have hge : 1 / K ≤ ‖x - z‖ := hinvK_le.trans (by linarith only [hle, H.hd])
        dsimp [g]; rw [coreCut_one_of_ge hK_pos z x hge]; ring
    dsimp [gv2, alpha2] at hga ⊢; linarith only [hga]
  have hgv1_cd : ContDiff ℝ smTop gv1 := by
    have : gv1 = fun x => m * (g x ^ 2 * etaX z x) - alpha1 z d m x := funext hgv1_eq
    rw [this]; exact (contDiff_const.mul hge_cd.1).sub hα_cd.1
  have hgv2_cd : ContDiff ℝ smTop gv2 := by
    have : gv2 = fun x => m * (g x ^ 2 * etaY z x) - alpha2 z d m x := funext hgv2_eq
    rw [this]; exact (contDiff_const.mul hge_cd.2).sub hα_cd.2
  have hP1 := hP_norm_le_one hΩ hK_pos hm
  have himg_Ω : F '' Ω = Ω := (picardMap_image_eq H (N + 1) hSΩ).1
  let fCrossErr : ℂ → ℝ := fun x => fCross x - fCrossMain x
  have hi_cross : IntegrableOn fCross Ω :=
    intOn_of_contOn_compact hΩ.2.2.1
      (((Complex.continuous_im.comp ((Complex.continuous_conj.comp hUF_ok.1.continuous).mul (contDiff_covX hUF_ok).continuous)).mul hgv1_cd.continuous).add
       ((Complex.continuous_im.comp ((Complex.continuous_conj.comp hUF_ok.1.continuous).mul (contDiff_covY hUF_ok).continuous)).mul hgv2_cd.continuous)).continuousOn
  have hi_crossMain : IntegrableOn fCrossMain Ω :=
    intOn_of_contOn_compact hΩ.2.2.1
      (((contDiff_dy hBF_cd).continuous.mul hgv1_cd.continuous).sub
       ((contDiff_dx hBF_cd).continuous.mul hgv2_cd.continuous)).continuousOn
  have hi_crossErr : IntegrableOn fCrossErr Ω := hi_cross.sub hi_crossMain
  let midAnn : Set ℂ := {x : ℂ | d / 4 ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ d}
  have hmid_m : MeasurableSet midAnn :=
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
     (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)).measurableSet
  have hmid_sub : midAnn ⊆ Ω := fun x hx =>
    hball_Ω (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2)
  have hmid_subS : midAnn ⊆ S := fun x hx =>
    hball_S (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2)
  have herr_zero : ∀ x ∈ Ω, x ∉ midAnn → fCrossErr x = 0 := fun x hx hnot => by
    by_cases hlt : ‖x - z‖ < d / 4
    · have hid := picard_id_derivs_inside H (N + 1) (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
      dsimp only at hid
      have hcx_eq : covX U_F x = covX U x := by
        rw [covX_pullback hm.1 hF_cd x]; dsimp only [F]; rw [hid.1, hid.2.1, hid.2.2.2.1]; simp
      have hcy_eq : covY U_F x = covY U x := by
        rw [covY_pullback hm.1 hF_cd x]; dsimp only [F]; rw [hid.1, hid.2.2.1, hid.2.2.2.2]; simp
      have hdxBF : dx BF x = dx (B U) x := by
        have hc := dx_comp_complex (contDiff_B hm.1) hF_cd x
        change dx BF x = dx (B U) (F x) * D11 F x + dy (B U) (F x) * D21 F x at hc
        rw [hc]; dsimp only [F]; rw [hid.1, hid.2.1, hid.2.2.2.1]; ring
      have hdyBF : dy BF x = dy (B U) x := by
        have hc := dy_comp_complex (contDiff_B hm.1) hF_cd x
        change dy BF x = dx (B U) (F x) * D12 F x + dy (B U) (F x) * D22 F x at hc
        rw [hc]; dsimp only [F]; rw [hid.1, hid.2.2.1, hid.2.2.2.2]; ring
      dsimp [fCrossErr, fCross, fCrossMain]
      rw [hcx_eq, hcy_eq, hdxBF, hdyBF]
      dsimp only [U_F, pullbackField, F]
      rw [hid.1, hdx_B hΩ hK_pos hm x (subset_closure hx), hdy_B hΩ hK_pos hm x (subset_closure hx)]
      ring
    · push Not at hlt
      have hgt : d < ‖x - z‖ := by
        by_contra hle; push Not at hle; exact hnot ⟨hlt, hle⟩
      have ha1 : a0Unit (‖x - z‖ / d) = 1 := a0Unit_one_of_ge ((one_le_div H.hd).mpr hgt.le)
      have hv0 : gv1 x = 0 ∧ gv2 x = 0 := by dsimp [gv1, gv2]; rw [ha1]; simp
      dsimp [fCrossErr, fCross, fCrossMain]; rw [hv0.1, hv0.2]; ring
  have hrew_mid : ∫ x in Ω, fCrossErr x = ∫ x in midAnn, fCrossErr x := by
    rw [← integral_indicator hΩ.1.measurableSet, ← integral_indicator hmid_m]
    congr 1; ext x
    by_cases hx : x ∈ midAnn
    · rw [Set.indicator_of_mem (hmid_sub hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      by_cases hxΩ : x ∈ Ω
      · rw [Set.indicator_of_mem hxΩ, herr_zero x hxΩ hx]
      · rw [Set.indicator_of_notMem hxΩ]
  change ∫ x in Ω, fCrossErr x ≤ _
  rw [hrew_mid]
  have hpt_err : ∀ x ∈ midAnn, fCrossErr x ≤
      4096 ^ 2 / d ^ 2 + 4 * C_W ^ 2 * (etaW z d h (F x) ^ 2 * matterDens K U (F x)) := fun x hx => by
    have hxΩ : x ∈ Ω := hmid_sub hx
    have hFxΩ : F x ∈ Ω := himg_Ω ▸ Set.mem_image_of_mem F hxΩ
    set j1 : ℝ := (starRingEnd ℂ (U.1 (F x)) * covX U (F x)).im
    set j2 : ℝ := (starRingEnd ℂ (U.1 (F x)) * covY U (F x)).im
    have hjF1 : (starRingEnd ℂ (U_F.1 x) * covX U_F x).im = D11 F x * j1 + D21 F x * j2 := by
      rw [covX_pullback hm.1 hF_cd x]; dsimp [U_F, pullbackField]
      have hre : ∀ (r : ℝ) (a b : ℂ), (a * ((r : ℂ) * b)).im = r * (a * b).im := fun r a b => by
        rw [← mul_assoc, mul_comm a, mul_assoc]; simp [Complex.mul_im]
      rw [mul_add, Complex.add_im, hre, hre]
    have hjF2 : (starRingEnd ℂ (U_F.1 x) * covY U_F x).im = D12 F x * j1 + D22 F x * j2 := by
      rw [covY_pullback hm.1 hF_cd x]; dsimp [U_F, pullbackField]
      have hre : ∀ (r : ℝ) (a b : ℂ), (a * ((r : ℂ) * b)).im = r * (a * b).im := fun r a b => by
        rw [← mul_assoc, mul_comm a, mul_assoc]; simp [Complex.mul_im]
      rw [mul_add, Complex.add_im, hre, hre]
    have hdxBF : dx BF x = -D11 F x * j2 + D21 F x * j1 := by
      have hc := dx_comp_complex (contDiff_B hm.1) hF_cd x
      change dx BF x = dx (B U) (F x) * D11 F x + dy (B U) (F x) * D21 F x at hc
      rw [hc, hdx_B hΩ hK_pos hm (F x) (subset_closure hFxΩ), hdy_B hΩ hK_pos hm (F x) (subset_closure hFxΩ)]
      dsimp [j1, j2]; ring
    have hdyBF : dy BF x = -D12 F x * j2 + D22 F x * j1 := by
      have hc := dy_comp_complex (contDiff_B hm.1) hF_cd x
      change dy BF x = dx (B U) (F x) * D12 F x + dy (B U) (F x) * D22 F x at hc
      rw [hc, hdx_B hΩ hK_pos hm (F x) (subset_closure hFxΩ), hdy_B hΩ hK_pos hm (F x) (subset_closure hFxΩ)]
      dsimp [j1, j2]; ring
    have hexact : fCrossErr x =
        ((D11 F x - D22 F x) * j1 + (D21 F x + D12 F x) * j2) * gv1 x +
        ((D12 F x + D21 F x) * j1 + (D22 F x - D11 F x) * j2) * gv2 x := by
      dsimp [fCrossErr, fCross, fCrossMain]; rw [hjF1, hjF2, hdxBF, hdyBF]; ring
    have hpb := picardF_disp_and_deriv H (N + 1) ⟨zero_le_one, le_rfl⟩ x
    dsimp only at hpb
    change ‖F x - x‖ ≤ 8 * C_W * rScale z d x * etaW z d h x ∧
      |D11 F x - 1| ≤ 64 * C_W * etaW z d h x ∧ |D12 F x| ≤ 64 * C_W * etaW z d h x ∧
      |D21 F x| ≤ 64 * C_W * etaW z d h x ∧ |D22 F x - 1| ≤ 64 * C_W * etaW z d h x at hpb
    have hCW_pos : 0 < C_W := by linarith only [H.hCW]
    have hηx_pos : 0 < etaW z d h x := etaW_pos H.hd H.hh x
    have hnear : ‖F x - x‖ ≤ rScale z d x / 2 := by
      have hsm := small_CW_eta H x
      have hCWη : C_W * etaW z d h x ≤ 1 / 10 ^ 5 := by nlinarith only [hsm, H.hCJ, hηx_pos]
      have hr_pos : 0 < rScale z d x := rScale_pos H.hd x
      calc ‖F x - x‖ ≤ 8 * (C_W * etaW z d h x) * rScale z d x := by linarith only [hpb.1]
        _ ≤ 8 * (1 / 10 ^ 5) * rScale z d x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCWη (by norm_num)) hr_pos.le
        _ ≤ rScale z d x / 2 := by linarith only [hr_pos]
    have hη_comp : etaW z d h x ≤ 4 * etaW z d h (F x) := by
      have hr_le : rScale z d (F x) ≤ 2 * rScale z d x := (rScale_etaW_near H.hd H.hh hnear).2.1
      have hrFx_pos : 0 < rScale z d (F x) := rScale_pos H.hd (F x)
      have hrx_pos : 0 < rScale z d x := rScale_pos H.hd x
      have hsq : rScale z d (F x) ^ 2 ≤ 4 * rScale z d x ^ 2 := by nlinarith only [hr_le, hrFx_pos, hrx_pos]
      dsimp [etaW, rScale] at hrFx_pos hrx_pos hsq ⊢
      have hhh := H.hh
      rw [show (4 : ℝ) * (1 / (h * (d + ‖F x - z‖) ^ 2)) = 4 / (h * (d + ‖F x - z‖) ^ 2) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hsq, hhh]
    have hD_diff : |D11 F x - D22 F x| ≤ 128 * C_W * etaW z d h x := by
      have : D11 F x - D22 F x = (D11 F x - 1) - (D22 F x - 1) := by ring
      rw [this]; exact (abs_sub _ _).trans (by linarith only [hpb.2.1, hpb.2.2.2.2])
    have hD_sum : |D21 F x + D12 F x| ≤ 128 * C_W * etaW z d h x :=
      (abs_add_le _ _).trans (by linarith only [hpb.2.2.1, hpb.2.2.2.1])
    have hxz_pos : 0 < ‖x - z‖ := lt_of_lt_of_le (by linarith only [H.hd]) hx.1
    have hgv_bd : |gv1 x| ≤ 4 / d ∧ |gv2 x| ≤ 4 / d := by
      have hg_Icc := coreCut_mem_Icc K z x
      have hg2 : g x ^ 2 ≤ 1 := by nlinarith only [hg_Icc.1, hg_Icc.2]
      have ha0 := a0Unit_mem_Icc (div_nonneg (norm_nonneg (x - z)) H.hd.le)
      have h1ma : |1 - a0Unit (‖x - z‖ / d)| ≤ 1 := by rw [abs_of_nonneg (by linarith only [ha0.2])]; linarith only [ha0.1]
      have he1 : |etaX z x| ≤ 4 / d := by
        dsimp [etaX]; rw [abs_div, abs_neg, abs_of_pos (pow_pos hxz_pos 2)]
        have h1 : |x.im - z.im| ≤ ‖x - z‖ := by simpa using Complex.abs_im_le_norm (x - z)
        calc |x.im - z.im| / ‖x - z‖ ^ 2 ≤ ‖x - z‖ / ‖x - z‖ ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
          _ = 1 / ‖x - z‖ := by field_simp [hxz_pos.ne']
          _ ≤ 1 / (d / 4) := div_le_div_of_nonneg_left zero_le_one (by linarith only [H.hd]) hx.1
          _ = 4 / d := by ring
      have he2 : |etaY z x| ≤ 4 / d := by
        dsimp [etaY]; rw [abs_div, abs_of_pos (pow_pos hxz_pos 2)]
        have h1 : |x.re - z.re| ≤ ‖x - z‖ := by simpa using Complex.abs_re_le_norm (x - z)
        calc |x.re - z.re| / ‖x - z‖ ^ 2 ≤ ‖x - z‖ / ‖x - z‖ ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
          _ = 1 / ‖x - z‖ := by field_simp [hxz_pos.ne']
          _ ≤ 1 / (d / 4) := div_le_div_of_nonneg_left zero_le_one (by linarith only [H.hd]) hx.1
          _ = 4 / d := by ring
      have hstep : ∀ e : ℝ, |e| ≤ 4 / d → |g x ^ 2 * (m * (1 - a0Unit (‖x - z‖ / d)) * e)| ≤ 4 / d := fun e he => by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (g x)), hm_abs, one_mul]
        calc g x ^ 2 * (|1 - a0Unit (‖x - z‖ / d)| * |e|)
            ≤ 1 * (1 * (4 / d)) := mul_le_mul hg2 (mul_le_mul h1ma he (abs_nonneg _) zero_le_one) (by positivity) zero_le_one
          _ = 4 / d := by ring
      exact ⟨hstep _ he1, hstep _ he2⟩
    have hJ_le : |j1| + |j2| ≤ ‖covX U (F x)‖ + ‖covY U (F x)‖ := by
      have hP_F : ‖U.1 (F x)‖ ≤ 1 := hP1 (F x) (subset_closure hFxΩ)
      have h1 : |j1| ≤ ‖covX U (F x)‖ := by
        calc |j1| ≤ ‖starRingEnd ℂ (U.1 (F x)) * covX U (F x)‖ := Complex.abs_im_le_norm _
          _ = ‖U.1 (F x)‖ * ‖covX U (F x)‖ := by rw [norm_mul, Complex.norm_conj]
          _ ≤ 1 * ‖covX U (F x)‖ := mul_le_mul_of_nonneg_right hP_F (norm_nonneg _)
          _ = ‖covX U (F x)‖ := one_mul _
      have h2 : |j2| ≤ ‖covY U (F x)‖ := by
        calc |j2| ≤ ‖starRingEnd ℂ (U.1 (F x)) * covY U (F x)‖ := Complex.abs_im_le_norm _
          _ = ‖U.1 (F x)‖ * ‖covY U (F x)‖ := by rw [norm_mul, Complex.norm_conj]
          _ ≤ 1 * ‖covY U (F x)‖ := mul_le_mul_of_nonneg_right hP_F (norm_nonneg _)
          _ = ‖covY U (F x)‖ := one_mul _
      linarith only [h1, h2]
    have herr_abs : |fCrossErr x| ≤ 4096 * (C_W * etaW z d h (F x) * (‖covX U (F x)‖ + ‖covY U (F x)‖)) / d := by
      rw [hexact]
      have hA : |(D11 F x - D22 F x) * j1 + (D21 F x + D12 F x) * j2| ≤ 128 * C_W * etaW z d h x * (|j1| + |j2|) := by
        calc _ ≤ |(D11 F x - D22 F x) * j1| + |(D21 F x + D12 F x) * j2| := abs_add_le _ _
          _ = |D11 F x - D22 F x| * |j1| + |D21 F x + D12 F x| * |j2| := by congr 1 <;> exact abs_mul _ _
          _ ≤ (128 * C_W * etaW z d h x) * |j1| + (128 * C_W * etaW z d h x) * |j2| :=
              (add_le_add (mul_le_mul_of_nonneg_right hD_diff (abs_nonneg _)) (mul_le_mul_of_nonneg_right hD_sum (abs_nonneg _)))
          _ = 128 * C_W * etaW z d h x * (|j1| + |j2|) := by ring
      have hB : |(D12 F x + D21 F x) * j1 + (D22 F x - D11 F x) * j2| ≤ 128 * C_W * etaW z d h x * (|j1| + |j2|) := by
        have h1 : |D12 F x + D21 F x| ≤ 128 * C_W * etaW z d h x := by rwa [add_comm]
        have h2 : |D22 F x - D11 F x| ≤ 128 * C_W * etaW z d h x := by rwa [abs_sub_comm]
        calc _ ≤ |(D12 F x + D21 F x) * j1| + |(D22 F x - D11 F x) * j2| := abs_add_le _ _
          _ = |D12 F x + D21 F x| * |j1| + |D22 F x - D11 F x| * |j2| := by congr 1 <;> exact abs_mul _ _
          _ ≤ (128 * C_W * etaW z d h x) * |j1| + (128 * C_W * etaW z d h x) * |j2| :=
              (add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)))
          _ = 128 * C_W * etaW z d h x * (|j1| + |j2|) := by ring
      calc _ ≤ |((D11 F x - D22 F x) * j1 + (D21 F x + D12 F x) * j2) * gv1 x| +
               |((D12 F x + D21 F x) * j1 + (D22 F x - D11 F x) * j2) * gv2 x| := abs_add_le _ _
        _ = |(D11 F x - D22 F x) * j1 + (D21 F x + D12 F x) * j2| * |gv1 x| +
            |(D12 F x + D21 F x) * j1 + (D22 F x - D11 F x) * j2| * |gv2 x| := by congr 1 <;> exact abs_mul _ _
        _ ≤ (128 * C_W * etaW z d h x * (|j1| + |j2|)) * (4 / d) +
            (128 * C_W * etaW z d h x * (|j1| + |j2|)) * (4 / d) :=
            (add_le_add (mul_le_mul hA hgv_bd.1 (abs_nonneg _) (by positivity)) (mul_le_mul hB hgv_bd.2 (abs_nonneg _) (by positivity)))
        _ = 1024 * C_W * etaW z d h x * (|j1| + |j2|) / d := by ring
        _ ≤ 1024 * C_W * (4 * etaW z d h (F x)) * (‖covX U (F x)‖ + ‖covY U (F x)‖) / d := by
            refine div_le_div_of_nonneg_right ?_ H.hd.le
            have h1 := mul_le_mul_of_nonneg_left hη_comp (by positivity : 0 ≤ 1024 * C_W)
            have h2 := mul_le_mul h1 hJ_le (by positivity) (by
              have := etaW_pos (z := z) H.hd H.hh (F x); positivity)
            linarith only [h2]
        _ = 4096 * (C_W * etaW z d h (F x) * (‖covX U (F x)‖ + ‖covY U (F x)‖)) / d := by ring
    have hamgm : 4096 * (C_W * etaW z d h (F x) * (‖covX U (F x)‖ + ‖covY U (F x)‖)) / d ≤
        4096 ^ 2 / d ^ 2 + (C_W * etaW z d h (F x) * (‖covX U (F x)‖ + ‖covY U (F x)‖)) ^ 2 := by
      set A := 4096 / d
      set B := C_W * etaW z d h (F x) * (‖covX U (F x)‖ + ‖covY U (F x)‖)
      have h1 : 4096 * B / d = A * B := by dsimp [A]; ring
      have h2 : 4096 ^ 2 / d ^ 2 = A ^ 2 := by dsimp [A]; ring
      rw [h1, h2]
      nlinarith only [sq_nonneg (A - B), sq_nonneg A, sq_nonneg B]
    have hsq_mat : (C_W * etaW z d h (F x) * (‖covX U (F x)‖ + ‖covY U (F x)‖)) ^ 2 ≤
        4 * C_W ^ 2 * (etaW z d h (F x) ^ 2 * matterDens K U (F x)) := by
      have hsum2 : (‖covX U (F x)‖ + ‖covY U (F x)‖) ^ 2 ≤ 4 * matterDens K U (F x) := by
        have h1 : (‖covX U (F x)‖ + ‖covY U (F x)‖) ^ 2 ≤ 2 * (‖covX U (F x)‖ ^ 2 + ‖covY U (F x)‖ ^ 2) := by
          nlinarith only [sq_nonneg (‖covX U (F x)‖ - ‖covY U (F x)‖)]
        have h2 := stressT_le_two_matter K U (F x)
        dsimp [stressT11, stressT22] at h2
        linarith only [h1, h2]
      have hnn : 0 ≤ C_W ^ 2 * etaW z d h (F x) ^ 2 := by positivity
      calc (C_W * etaW z d h (F x) * (‖covX U (F x)‖ + ‖covY U (F x)‖)) ^ 2
          = (C_W ^ 2 * etaW z d h (F x) ^ 2) * (‖covX U (F x)‖ + ‖covY U (F x)‖) ^ 2 := by ring
        _ ≤ (C_W ^ 2 * etaW z d h (F x) ^ 2) * (4 * matterDens K U (F x)) := mul_le_mul_of_nonneg_left hsum2 hnn
        _ = 4 * C_W ^ 2 * (etaW z d h (F x) ^ 2 * matterDens K U (F x)) := by ring
    exact ((le_abs_self _).trans herr_abs).trans (by linarith only [hamgm, hsq_mat])
  have hη_cont : Continuous (fun y => etaW z d h y ^ 2) := by
    have hden : Continuous (fun y : ℂ => h * (d + ‖y - z‖) ^ 2) :=
      continuous_const.mul ((continuous_const.add (continuous_id.sub continuous_const).norm).pow 2)
    exact (continuous_const.div hden fun y => by
      have hhh := H.hh
      have : 0 < d + ‖y - z‖ := by linarith only [H.hd, norm_nonneg (y - z)]
      positivity).pow 2
  have hmat_cont : Continuous (matterDens K U) := (contDiff_matterDens hm.1).continuous
  have hi_c1 : IntegrableOn (fun _ => 4096 ^ 2 / d ^ 2) midAnn :=
    integrableOn_const (lt_of_le_of_lt (measure_mono fun x hx => by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2) measure_closedBall_lt_top).ne
  have hi_c2 : IntegrableOn (fun x => 4 * C_W ^ 2 * (etaW z d h (F x) ^ 2 * matterDens K U (F x))) midAnn :=
    ((intOn_of_contOn_compact hΩ.2.2.1 ((hη_cont.comp hF_cd.continuous).mul (hmat_cont.comp hF_cd.continuous)).continuousOn).mono_set hmid_sub).const_mul _
  have hmono := setIntegral_mono_on (hi_crossErr.mono_set hmid_sub) (hi_c1.add hi_c2) hmid_m hpt_err
  have hadd := integral_add hi_c1 hi_c2
  have hint_c1 : ∫ _ in midAnn, (4096 ^ 2 / d ^ 2 : ℝ) ≤ 4096 ^ 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]
    have hvol : (volume midAnn).toReal ≤ d ^ 2 * Real.pi := by
      have hlt : volume (Metric.closedBall z d) < ⊤ := measure_closedBall_lt_top
      have h1 := ENNReal.toReal_mono hlt.ne
        (measure_mono (fun x (hx : x ∈ midAnn) => by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2 : midAnn ⊆ Metric.closedBall z d))
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal H.hd.le,
          ENNReal.coe_toReal, NNReal.coe_real_pi] at h1
      exact h1
    calc (volume midAnn).toReal * (4096 ^ 2 / d ^ 2) ≤ (d ^ 2 * Real.pi) * (4096 ^ 2 / d ^ 2) :=
          mul_le_mul_of_nonneg_right hvol (by positivity)
      _ = 4096 ^ 2 * Real.pi := by field_simp [H.hd.ne']
  have hint_c2 : ∫ x in midAnn, 4 * C_W ^ 2 * (etaW z d h (F x) ^ 2 * matterDens K U (F x)) ≤ 8 * C_W ^ 2 * E_mat := by
    rw [integral_const_mul]
    have hle_S : ∫ x in midAnn, etaW z d h (F x) ^ 2 * matterDens K U (F x) ≤
        ∫ x in S, etaW z d h (F x) ^ 2 * matterDens K U (F x) :=
      setIntegral_mono_set
        ((intOn_of_contOn_compact hΩ.2.2.1 ((hη_cont.comp hF_cd.continuous).mul (hmat_cont.comp hF_cd.continuous)).continuousOn).mono_set hSΩ)
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (matterDens_nonneg K U (F x)))
        (Eventually.of_forall hmid_subS)
    have hle_jac : ∫ x in S, etaW z d h (F x) ^ 2 * matterDens K U (F x) ≤
        2 * ∫ x in S, jacDet F x * (etaW z d h (F x) ^ 2 * matterDens K U (F x)) := by
      rw [← integral_const_mul]
      have hjac_cont : Continuous (fun x => jacDet F x * (etaW z d h (F x) ^ 2 * matterDens K U (F x))) :=
        (((contDiff_dx (Complex.reCLM.contDiff.comp hF_cd)).continuous.mul (contDiff_dy (Complex.imCLM.contDiff.comp hF_cd)).continuous).sub
          ((contDiff_dy (Complex.reCLM.contDiff.comp hF_cd)).continuous.mul (contDiff_dx (Complex.imCLM.contDiff.comp hF_cd)).continuous)).mul
          ((hη_cont.comp hF_cd.continuous).mul (hmat_cont.comp hF_cd.continuous))
      refine setIntegral_mono_on
        ((intOn_of_contOn_compact hΩ.2.2.1 ((hη_cont.comp hF_cd.continuous).mul (hmat_cont.comp hF_cd.continuous)).continuousOn).mono_set hSΩ)
        (((intOn_of_contOn_compact hΩ.2.2.1 hjac_cont.continuousOn).mono_set hSΩ).const_mul 2)
        hS_cl.measurableSet fun x _ => ?_
      have hdet := (picardMap_jacDet_pos H (N + 1) x).1
      have hnn : 0 ≤ etaW z d h (F x) ^ 2 * matterDens K U (F x) := mul_nonneg (sq_nonneg _) (matterDens_nonneg K U (F x))
      nlinarith only [hdet, hnn]
    have hcv_S : ∫ x in S, jacDet F x * (etaW z d h (F x) ^ 2 * matterDens K U (F x)) =
        ∫ y in S, etaW z d h y ^ 2 * matterDens K U y := by
      have himgS : F '' S = S := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩; exact (picardMap_mem_S_iff H (N + 1) x).mpr hx
        · intro hy; exact ⟨G y, (picardMap_mem_S_iff H (N + 1) (G y)).mp (by rwa [picardInv_right_inv H (N + 1) y]),
            picardInv_right_inv H (N + 1) y⟩
      conv_rhs => rw [← himgS]
      rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hS_cl.measurableSet
        (fun x _ => (hF_cd.differentiable smTop_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        (picardMap_bijective H (N + 1)).1.injOn]
      refine setIntegral_congr_fun hS_cl.measurableSet fun x _ => ?_
      have hpos : 0 < jacDet F x := by linarith only [(picardMap_jacDet_pos H (N + 1) x).1]
      rw [smul_eq_mul, fderiv_det_eq_jacDet hF_cd x, abs_of_pos hpos]
    have hcomb : ∫ x in midAnn, etaW z d h (F x) ^ 2 * matterDens K U (F x) ≤ 2 * E_mat := by
      rw [hcv_S] at hle_jac; linarith only [hle_S, hle_jac, hEmat]
    have h1 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 4 * C_W ^ 2)
    linarith only [h1]
  change ∫ x in midAnn, fCrossErr x ≤ ∫ x in midAnn, (4096 ^ 2 / d ^ 2 +
      4 * C_W ^ 2 * (etaW z d h (F x) ^ 2 * matterDens K U (F x))) at hmono
  change ∫ x in midAnn, (4096 ^ 2 / d ^ 2 + 4 * C_W ^ 2 * (etaW z d h (F x) ^ 2 * matterDens K U (F x))) =
      (∫ _ in midAnn, (4096 ^ 2 / d ^ 2 : ℝ)) + ∫ x in midAnn, 4 * C_W ^ 2 * (etaW z d h (F x) ^ 2 * matterDens K U (F x)) at hadd
  linarith only [hmono, hadd, hint_c1, hint_c2]

/-- Exact IBP cancellation between `fCrossMain` and the magnetic flux density `2 π m pDens z d`. -/
lemma interior_vortex_ibp_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {C_g : ℝ} (hCg : 0 < C_g)
    {z : ℂ} {d h m K : ℝ} {S : Set ℂ} {C_W C_J : ℝ}
    {W1 W2 J : ℂ → ℝ} {U : Field}
    (H : TransportHyp z d h S C_W C_J W1 W2 J)
    (hSΩ : S ⊆ Ω) (hball_S : Metric.closedBall z d ⊆ S)
    (hK : 1 ≤ K) (hKd : 8 ≤ K * d) (hm_sign : m = 1 ∨ m = -1)
    (hm : hMin Ω K h U)
    (hgrad : ∀ w ∈ closure Ω, ‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2 ≤ (C_g * K) ^ 2)
    (N : ℕ) :
    let F := picardMap W1 W2 J (N + 1)
    let g := coreCut K z
    let gv1 := fun x => g x ^ 2 * (m * (1 - a0Unit (‖x - z‖ / d)) * etaX z x)
    let gv2 := fun x => g x ^ 2 * (m * (1 - a0Unit (‖x - z‖ / d)) * etaY z x)
    let BF := fun x => B U (F x)
    let fCrossMain := fun x => dy BF x * gv1 x - dx BF x * gv2 x
    (∫ x in Ω, fCrossMain x) + (∫ x in Ω, (B U (F x) - h) * (2 * Real.pi * m * pDens z d x)) ≤
      2 * Real.pi * m * (B U z - h) + 4 * Real.pi * C_g := by
  intro F g gv1 gv2 BF fCrossMain
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hball_Ω : Metric.closedBall z d ⊆ Ω := hball_S.trans hSΩ
  have hinvK_le : 1 / K ≤ d / 8 := by rw [div_le_div_iff₀ hK_pos (by norm_num)]; linarith only [hKd]
  have hB1K_sub : Metric.closedBall z (1 / K) ⊆ Ω :=
    (Metric.closedBall_subset_closedBall (by linarith only [hinvK_le, H.hd])).trans hball_Ω
  have hm_abs : |m| = 1 := by rcases hm_sign with rfl | rfl <;> norm_num
  have hF_cd : ContDiff ℝ smTop F := contDiff_picardMap H (N + 1)
  have hBF_cd : ContDiff ℝ smTop BF := (contDiff_B hm.1).comp hF_cd
  have hα_cd := contDiff_alpha (z := z) (m := m) H.hd
  have hge_cd := contDiff_coreCut_sq_eta hK_pos z
  have hgv1_eq : ∀ x, gv1 x = m * (g x ^ 2 * etaX z x) - alpha1 z d m x := fun x => by
    have hga : g x ^ 2 * alpha1 z d m x = alpha1 z d m x := by
      by_cases hle : ‖x - z‖ ≤ d / 2
      · rw [(alpha_zero_of_le H.hd hle).1, mul_zero]
      · push Not at hle
        have hge : 1 / K ≤ ‖x - z‖ := hinvK_le.trans (by linarith only [hle, H.hd])
        dsimp [g]; rw [coreCut_one_of_ge hK_pos z x hge]; ring
    dsimp [gv1, alpha1] at hga ⊢; linarith only [hga]
  have hgv2_eq : ∀ x, gv2 x = m * (g x ^ 2 * etaY z x) - alpha2 z d m x := fun x => by
    have hga : g x ^ 2 * alpha2 z d m x = alpha2 z d m x := by
      by_cases hle : ‖x - z‖ ≤ d / 2
      · rw [(alpha_zero_of_le H.hd hle).2, mul_zero]
      · push Not at hle
        have hge : 1 / K ≤ ‖x - z‖ := hinvK_le.trans (by linarith only [hle, H.hd])
        dsimp [g]; rw [coreCut_one_of_ge hK_pos z x hge]; ring
    dsimp [gv2, alpha2] at hga ⊢; linarith only [hga]
  have hgv1_cd : ContDiff ℝ smTop gv1 := by
    have : gv1 = fun x => m * (g x ^ 2 * etaX z x) - alpha1 z d m x := funext hgv1_eq
    rw [this]; exact (contDiff_const.mul hge_cd.1).sub hα_cd.1
  have hgv2_cd : ContDiff ℝ smTop gv2 := by
    have : gv2 = fun x => m * (g x ^ 2 * etaY z x) - alpha2 z d m x := funext hgv2_eq
    rw [this]; exact (contDiff_const.mul hge_cd.2).sub hα_cd.2
  have hP1 := hP_norm_le_one hΩ hK_pos hm
  have hBFh_cd : ContDiff ℝ smTop (fun x => BF x - h) := hBF_cd.sub contDiff_const
  have hgv_fr : ∀ x ∈ frontier Ω, gv1 x = 0 ∧ gv2 x = 0 := fun x hx => by
    have hgt : d < ‖x - z‖ := by
      by_contra hle; push Not at hle
      exact hx.2 (by rw [hΩ.1.interior_eq]; exact hball_Ω (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle))
    have ha1 : a0Unit (‖x - z‖ / d) = 1 := a0Unit_one_of_ge ((one_le_div H.hd).mpr hgt.le)
    dsimp [gv1, gv2]; rw [ha1]; simp
  have hibp1 := EL.integral_mul_dy_eq_neg hΩ hBFh_cd hgv1_cd (fun x hx => by rw [(hgv_fr x hx).1, mul_zero])
  have hibp2 := EL.integral_mul_dx_eq_neg hΩ hBFh_cd hgv2_cd (fun x hx => by rw [(hgv_fr x hx).2, mul_zero])
  have hdx_sub : ∀ x, dx (fun w => BF w - h) x = dx BF x := fun x => by dsimp [dx]; exact deriv_sub_const h
  have hdy_sub : ∀ x, dy (fun w => BF w - h) x = dy BF x := fun x => by dsimp [dy]; exact deriv_sub_const h
  have hi_m1 : IntegrableOn (fun x => dy BF x * gv1 x) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dy hBF_cd).continuous.mul hgv1_cd.continuous).continuousOn
  have hi_m2 : IntegrableOn (fun x => dx BF x * gv2 x) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dx hBF_cd).continuous.mul hgv2_cd.continuous).continuousOn
  have hi_d1 : IntegrableOn (fun x => (BF x - h) * dy gv1 x) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (hBFh_cd.continuous.mul (contDiff_dy hgv1_cd).continuous).continuousOn
  have hi_d2 : IntegrableOn (fun x => (BF x - h) * dx gv2 x) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (hBFh_cd.continuous.mul (contDiff_dx hgv2_cd).continuous).continuousOn
  have hi_p : IntegrableOn (fun x => (BF x - h) * (2 * Real.pi * m * pDens z d x)) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (hBFh_cd.continuous.mul (continuous_const.mul (contDiff_pDens z d).continuous)).continuousOn
  have hmain_eq : ∫ x in Ω, fCrossMain x = ∫ x in Ω, (BF x - h) * (dx gv2 x - dy gv1 x) := by
    have hsub1 := integral_sub hi_m1 hi_m2
    have hsub2 := integral_sub hi_d2 hi_d1
    have h1 : ∫ x in Ω, dy BF x * gv1 x = -∫ x in Ω, (BF x - h) * dy gv1 x := by
      rw [show ∫ x in Ω, dy BF x * gv1 x = ∫ x in Ω, dy (fun w => BF w - h) x * gv1 x from
        setIntegral_congr_fun hΩ.1.measurableSet fun x _ => by rw [hdy_sub x]]
      linarith only [hibp1]
    have h2 : ∫ x in Ω, dx BF x * gv2 x = -∫ x in Ω, (BF x - h) * dx gv2 x := by
      rw [show ∫ x in Ω, dx BF x * gv2 x = ∫ x in Ω, dx (fun w => BF w - h) x * gv2 x from
        setIntegral_congr_fun hΩ.1.measurableSet fun x _ => by rw [hdx_sub x]]
      linarith only [hibp2]
    have h3 : ∫ x in Ω, (BF x - h) * (dx gv2 x - dy gv1 x) =
        ∫ x in Ω, ((BF x - h) * dx gv2 x - (BF x - h) * dy gv1 x) :=
      setIntegral_congr_fun hΩ.1.measurableSet fun x _ => by ring
    change ∫ x in Ω, (dy BF x * gv1 x - dx BF x * gv2 x) = (∫ x in Ω, dy BF x * gv1 x) - ∫ x in Ω, dx BF x * gv2 x at hsub1
    change ∫ x in Ω, ((BF x - h) * dx gv2 x - (BF x - h) * dy gv1 x) =
      (∫ x in Ω, (BF x - h) * dx gv2 x) - ∫ x in Ω, (BF x - h) * dy gv1 x at hsub2
    dsimp only [fCrossMain]
    linarith only [hsub1, hsub2, h1, h2, h3]
  let curlG : ℂ → ℝ := fun x => dx (fun w => g w ^ 2 * etaY z w) x - dy (fun w => g w ^ 2 * etaX z w) x
  have hcurl_cancel : ∀ x, dx gv2 x - dy gv1 x + 2 * Real.pi * m * pDens z d x = m * curlG x := fun x => by
    have hgv1_fn : gv1 = fun u => m * (g u ^ 2 * etaX z u) + (-1) * alpha1 z d m u :=
      funext fun u => by rw [hgv1_eq u]; ring
    have hgv2_fn : gv2 = fun u => m * (g u ^ 2 * etaY z u) + (-1) * alpha2 z d m u :=
      funext fun u => by rw [hgv2_eq u]; ring
    have hdx2 : dx gv2 x = m * dx (fun w => g w ^ 2 * etaY z w) x - dx (alpha2 z d m) x := by
      rw [hgv2_fn, congrFun (dx_add_eq (contDiff_const.mul hge_cd.2) (contDiff_const.mul hα_cd.2)) x,
          congrFun (dx_const_mul_eq m hge_cd.2) x, congrFun (dx_const_mul_eq (-1) hα_cd.2) x]; ring
    have hdy1 : dy gv1 x = m * dy (fun w => g w ^ 2 * etaX z w) x - dy (alpha1 z d m) x := by
      rw [hgv1_fn, congrFun (dy_add_eq (contDiff_const.mul hge_cd.1) (contDiff_const.mul hα_cd.1)) x,
          congrFun (dy_const_mul_eq m hge_cd.1) x, congrFun (dy_const_mul_eq (-1) hα_cd.1) x]; ring
    rw [hdx2, hdy1]
    have hca := curl_alpha_eq (m := m) z H.hd x
    dsimp [curlG]; linarith only [hca]
  have hi_curl : IntegrableOn (fun x => (BF x - h) * (dx gv2 x - dy gv1 x)) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (hBFh_cd.continuous.mul ((contDiff_dx hgv2_cd).continuous.sub (contDiff_dy hgv1_cd).continuous)).continuousOn
  have hsum_eq : (∫ x in Ω, fCrossMain x) + (∫ x in Ω, (BF x - h) * (2 * Real.pi * m * pDens z d x)) =
      ∫ x in Ω, m * (BF x - h) * curlG x := by
    rw [hmain_eq, ← integral_add hi_curl hi_p]
    refine setIntegral_congr_fun hΩ.1.measurableSet fun x _ => ?_
    have hc := hcurl_cancel x
    calc (BF x - h) * (dx gv2 x - dy gv1 x) + (BF x - h) * (2 * Real.pi * m * pDens z d x)
        = (BF x - h) * (dx gv2 x - dy gv1 x + 2 * Real.pi * m * pDens z d x) := by ring
      _ = (BF x - h) * (m * curlG x) := by rw [hc]
      _ = m * (BF x - h) * curlG x := by ring
  rw [hsum_eq]
  have hcurl_nn : ∀ x, 0 ≤ curlG x := fun x => by
    dsimp [curlG, g]; rw [div_coreCut_sq_eta hK_pos z x]
    split_ifs
    · exact le_rfl
    · exact coreCut_curl_eta_nonneg hK_pos z x
  have hcurl_supp : ∀ x, x ∉ Metric.closedBall z (1 / K) → curlG x = 0 := fun x hx => by
    have hgt : 1 / K < ‖x - z‖ := by
      have := Metric.mem_closedBall.not.mp hx; rw [dist_eq_norm] at this; exact not_le.mp this
    have hd0 := coreCut_d_zero_of_gt hK_pos z x hgt
    dsimp [curlG, g]; rw [div_coreCut_sq_eta hK_pos z x, hd0.1, hd0.2]; split_ifs <;> ring
  have hB_lip : ∀ x ∈ Metric.closedBall z (1 / K), |B U x - B U z| ≤ 2 * C_g := fun x hx => by
    have h1 : ‖x - z‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hmvt := segment_mvt_real (contDiff_B hm.1) (x₁ := z) (x₂ := x) (M := C_g * K) (by positivity) fun s hs => by
      set w := z + (s : ℂ) * (x - z)
      have hw_ball : w ∈ Metric.closedBall z (1 / K) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        dsimp [w]; rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans h1
      have hw_cl : w ∈ closure Ω := subset_closure (hB1K_sub hw_ball)
      have hgr := hgrad w hw_cl
      have hP_w := hP1 w hw_cl
      have hcx_le : ‖covX U w‖ ≤ C_g * K := by
        have : ‖covX U w‖ ^ 2 ≤ (C_g * K) ^ 2 := by linarith only [hgr, sq_nonneg ‖covY U w‖]
        nlinarith only [this, norm_nonneg (covX U w), mul_pos hCg hK_pos]
      have hcy_le : ‖covY U w‖ ≤ C_g * K := by
        have : ‖covY U w‖ ^ 2 ≤ (C_g * K) ^ 2 := by linarith only [hgr, sq_nonneg ‖covX U w‖]
        nlinarith only [this, norm_nonneg (covY U w), mul_pos hCg hK_pos]
      dsimp only
      rw [hdx_B hΩ hK_pos hm w hw_cl, hdy_B hΩ hK_pos hm w hw_cl, abs_neg]
      refine ⟨?_, ?_⟩
      · calc |(starRingEnd ℂ (U.1 w) * covY U w).im|
            ≤ ‖starRingEnd ℂ (U.1 w) * covY U w‖ := Complex.abs_im_le_norm _
          _ = ‖U.1 w‖ * ‖covY U w‖ := by rw [norm_mul, Complex.norm_conj]
          _ ≤ 1 * (C_g * K) := mul_le_mul hP_w hcy_le (norm_nonneg _) zero_le_one
          _ = C_g * K := one_mul _
      · calc |(starRingEnd ℂ (U.1 w) * covX U w).im|
            ≤ ‖starRingEnd ℂ (U.1 w) * covX U w‖ := Complex.abs_im_le_norm _
          _ = ‖U.1 w‖ * ‖covX U w‖ := by rw [norm_mul, Complex.norm_conj]
          _ ≤ 1 * (C_g * K) := mul_le_mul hP_w hcx_le (norm_nonneg _) zero_le_one
          _ = C_g * K := one_mul _
    calc |B U x - B U z| ≤ 2 * (C_g * K) * ‖x - z‖ := hmvt
      _ ≤ 2 * (C_g * K) * (1 / K) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * C_g := by field_simp [hK_pos.ne']
  have hpt_ibp : ∀ x ∈ Ω, m * (BF x - h) * curlG x ≤ (m * (B U z - h) + 2 * C_g) * curlG x := fun x _ => by
    by_cases hx : x ∈ Metric.closedBall z (1 / K)
    · have hx_in : x ∈ Metric.ball z (d / 4) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : ‖x - z‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        linarith only [h1, hinvK_le, H.hd]
      have hFx : F x = x := picardF_fixed_in H (N + 1) 1 hx_in
      have hdiff : m * (BF x - h) - m * (B U z - h) ≤ 2 * C_g := by
        dsimp [BF]; rw [hFx]
        have h1 : m * (B U x - h) - m * (B U z - h) = m * (B U x - B U z) := by ring
        rw [h1]
        calc m * (B U x - B U z) ≤ |m * (B U x - B U z)| := le_abs_self _
          _ = |B U x - B U z| := by rw [abs_mul, hm_abs, one_mul]
          _ ≤ 2 * C_g := hB_lip x hx
      exact mul_le_mul_of_nonneg_right (by linarith only [hdiff]) (hcurl_nn x)
    · rw [hcurl_supp x hx, mul_zero, mul_zero]
  have hcurl_cont : Continuous curlG :=
    (contDiff_dx hge_cd.2).continuous.sub (contDiff_dy hge_cd.1).continuous
  have hi_lhs : IntegrableOn (fun x => m * (BF x - h) * curlG x) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 ((continuous_const.mul hBFh_cd.continuous).mul hcurl_cont).continuousOn
  have hi_rhs : IntegrableOn (fun x => (m * (B U z - h) + 2 * C_g) * curlG x) Ω :=
    (intOn_of_contOn_compact hΩ.2.2.1 hcurl_cont.continuousOn).const_mul _
  have hmono := setIntegral_mono_on hi_lhs hi_rhs hΩ.1.measurableSet hpt_ibp
  rw [integral_const_mul] at hmono
  have hcurl_int : ∫ x in Ω, curlG x = 2 * Real.pi := by
    have h1 : ∫ x in Ω, curlG x = ∫ x : ℂ, curlG x := by
      rw [← integral_indicator hΩ.1.measurableSet]
      congr 1; ext x
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hcurl_supp x (fun hmem => hx (hB1K_sub hmem))]
    rw [h1]
    exact integral_div_coreCut_sq_eta hK_pos z
  rw [hcurl_int] at hmono
  linarith only [hmono]

/-- One-sided interior vortex-insertion inequality for a fixed sign `m ∈ {1, -1}` and Picard step `N`. -/
lemma interior_vortex_one_sided_step {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {C_g C_r : ℝ} (hCg : 0 < C_g) (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    {z z_far : ℂ} {d r_far h m K M_B E_mat E_mag C_xi : ℝ} {S : Set ℂ} {C_W C_J : ℝ}
    {W1 W2 J : ℂ → ℝ} {U : Field}
    (H : TransportHyp z d h S C_W C_J W1 W2 J)
    (hSΩ : S ⊆ Ω) (hS_cl : IsClosed S)
    (hball_S : Metric.closedBall z d ⊆ S)
    (hK : 1 ≤ K) (hKd : 8 ≤ K * d)
    (hm_sign : m = 1 ∨ m = -1)
    (hm : hMin Ω K h U)
    (hgrad : ∀ w ∈ closure Ω, ‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2 ≤ (C_g * K) ^ 2)
    (hMB_nn : 0 ≤ M_B) (hMB : ∀ w ∈ closure Ω, |B U w - h| ≤ M_B)
    (hcancel : ∀ x, (J x - 1) * h + 2 * Real.pi * m * pDens z d x = 2 * Real.pi * m * xiDens z_far r_far x)
    (hEmat : ∫ x in S, etaW z d h x ^ 2 * matterDens K U x ≤ E_mat)
    (hEmag : ∫ x in Ω, etaW z d h x ^ 2 * |magStress h U x - magStress h U z| ≤ E_mag)
    (hCxi : ∫ x in Ω, (2 * Real.pi * m * xiDens z_far r_far x) ^ 2 ≤ C_xi)
    (N : ℕ) :
    0 ≤ Real.pi * Real.log (K * d) + 2 * Real.pi * m * (B U z - h) +
      (Real.pi / 8 + 16 * Real.pi * C_r ^ 2 + 8 * Real.pi * C_r * C_g +
       Real.pi * Real.log 2 + 4 * Real.pi * C_g + 4096 ^ 2 * Real.pi +
       8 * C_W ^ 2 * E_mat + 6000000 * (C_W + C_J) ^ 2 * E_mat +
       2000000 * (C_W + C_J) ^ 2 * E_mag +
       9600 * Real.pi * C_J ^ 2 * M_B ^ 2 / (h ^ 2 * d ^ 2) + (3 / 2 : ℝ) * C_xi) +
      (40000 ^ 2 * (C_W + C_J) ^ 2 * 38400 * Real.pi / d ^ 2) * (1 / 2 : ℝ) ^ N := by
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hball_Ω : Metric.closedBall z d ⊆ Ω := hball_S.trans hSΩ
  have hinvK_le : 1 / K ≤ d / 8 := by rw [div_le_div_iff₀ hK_pos (by norm_num)]; linarith only [hKd]
  have hm_sq : m ^ 2 = 1 := by rcases hm_sign with rfl | rfl <;> norm_num
  have hm_abs : |m| = 1 := by rcases hm_sign with rfl | rfl <;> norm_num
  set F := picardMap W1 W2 J (N + 1)
  set G := picardInv W1 W2 J (N + 1)
  set U_F := pullbackField U F
  set U_α : Field := (U_F.1, fun x => U_F.2.1 x + alpha1 z d m x, fun x => U_F.2.2 x + alpha2 z d m x)
  let w_m : ℂ → ℂ := wSigned K z m
  let U_test : Field := (fun x => U_F.1 x * w_m x, U_α.2.1, U_α.2.2)
  have hF_cd : ContDiff ℝ smTop F := contDiff_picardMap H (N + 1)
  have hUF_ok : okS U_F := okS_pullbackField hm.1 hF_cd
  have hα_cd := contDiff_alpha (z := z) (m := m) H.hd
  have hUα_ok : okS U_α := ⟨hUF_ok.1, hUF_ok.2.1.add hα_cd.1, hUF_ok.2.2.add hα_cd.2⟩
  have hw_cd : ContDiff ℝ smTop w_m := contDiff_wSigned hK_pos z m
  have hUtest_ok : okS U_test := ⟨hUF_ok.1.mul hw_cd, hUα_ok.2.1, hUα_ok.2.2⟩
  have hmin_ge : 0 ≤ hEnergy Ω K h U_test - hEnergy Ω K h U := sub_nonneg.mpr (hm.2 U_test hUtest_ok)
  have hB_eq : ∀ x, B U_test x = B U_α x := fun _ => rfl
  have hmt8 := mt8_pullback_energy hΩ H hSΩ hS_cl hK hm hMB_nn hMB hcancel hEmat hEmag N
  have hP1 := hP_norm_le_one hΩ hK_pos hm
  have himg_Ω : F '' Ω = Ω := (picardMap_image_eq H (N + 1) hSΩ).1
  have hPF_le1 : ∀ x ∈ Ω, ‖U_F.1 x‖ ≤ 1 := fun x hx =>
    hP1 (F x) (subset_closure (himg_Ω ▸ Set.mem_image_of_mem F hx))
  let g : ℂ → ℝ := coreCut K z
  let v1 : ℂ → ℝ := fun x => m * (1 - a0Unit (‖x - z‖ / d)) * etaX z x
  let v2 : ℂ → ℝ := fun x => m * (1 - a0Unit (‖x - z‖ / d)) * etaY z x
  let gv1 : ℂ → ℝ := fun x => g x ^ 2 * v1 x
  let gv2 : ℂ → ℝ := fun x => g x ^ 2 * v2 x
  have hv1_eq : ∀ x, v1 x = m * etaX z x - alpha1 z d m x := fun x => by dsimp [v1, alpha1]; ring
  have hv2_eq : ∀ x, v2 x = m * etaY z x - alpha2 z d m x := fun x => by dsimp [v2, alpha2]; ring
  have hga1 : ∀ x, g x ^ 2 * alpha1 z d m x = alpha1 z d m x := fun x => by
    by_cases hle : ‖x - z‖ ≤ d / 2
    · rw [(alpha_zero_of_le H.hd hle).1, mul_zero]
    · push Not at hle
      have hge : 1 / K ≤ ‖x - z‖ := hinvK_le.trans (by linarith only [hle, H.hd])
      dsimp [g]; rw [coreCut_one_of_ge hK_pos z x hge]; ring
  have hga2 : ∀ x, g x ^ 2 * alpha2 z d m x = alpha2 z d m x := fun x => by
    by_cases hle : ‖x - z‖ ≤ d / 2
    · rw [(alpha_zero_of_le H.hd hle).2, mul_zero]
    · push Not at hle
      have hge : 1 / K ≤ ‖x - z‖ := hinvK_le.trans (by linarith only [hle, H.hd])
      dsimp [g]; rw [coreCut_one_of_ge hK_pos z x hge]; ring
  have hgv1_eq : ∀ x, gv1 x = m * (g x ^ 2 * etaX z x) - alpha1 z d m x := fun x => by
    dsimp [gv1]; rw [hv1_eq x, mul_sub, hga1 x]; ring
  have hgv2_eq : ∀ x, gv2 x = m * (g x ^ 2 * etaY z x) - alpha2 z d m x := fun x => by
    dsimp [gv2]; rw [hv2_eq x, mul_sub, hga2 x]; ring
  have hge_cd := contDiff_coreCut_sq_eta hK_pos z
  have hgv1_cd : ContDiff ℝ smTop gv1 := by
    have : gv1 = fun x => m * (g x ^ 2 * etaX z x) - alpha1 z d m x := funext hgv1_eq
    rw [this]; exact (contDiff_const.mul hge_cd.1).sub hα_cd.1
  have hgv2_cd : ContDiff ℝ smTop gv2 := by
    have : gv2 = fun x => m * (g x ^ 2 * etaY z x) - alpha2 z d m x := funext hgv2_eq
    rw [this]; exact (contDiff_const.mul hge_cd.2).sub hα_cd.2
  -- Define decomposed pieces of `matterDens K U_test x - matterDens K U_F x`
  let fPot : ℂ → ℝ := fun x => if x ∈ Metric.closedBall z (1 / K) then K ^ 2 / 8 else 0
  let fGrad : ℂ → ℝ := fun x => (dx g x ^ 2 + dy g x ^ 2) / 2
  let fCore : ℂ → ℝ := fun x => if x ∈ Metric.closedBall z (1 / K) then 8 * C_r * C_g * K ^ 2 else 0
  let fAng : ℂ → ℝ := fun x =>
    if 1 / (2 * K) ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ d then (‖x - z‖ ^ 2)⁻¹ / 2 else 0
  let fCross : ℂ → ℝ := fun x =>
    (starRingEnd ℂ (U_F.1 x) * covX U_F x).im * gv1 x +
    (starRingEnd ℂ (U_F.1 x) * covY U_F x).im * gv2 x
  have hmat_pt : ∀ x ∈ Ω,
      matterDens K U_test x - matterDens K U_F x ≤
        fPot x + fGrad x + fCore x + fAng x + fCross x := fun x hx => by
    have hP_le : ‖U_F.1 x‖ ≤ 1 := hPF_le1 x hx
    have hP_sq : ‖U_F.1 x‖ ^ 2 ≤ 1 := by nlinarith only [hP_le, norm_nonneg (U_F.1 x)]
    have hg_Icc := coreCut_mem_Icc K z x
    -- Potential difference bound `≤ fPot x`
    have hpot_le : K ^ 2 * ((1 - ‖U_test.1 x‖ ^ 2) ^ 2 - (1 - ‖U_F.1 x‖ ^ 2) ^ 2) / 8 ≤ fPot x := by
      have hnt : ‖U_test.1 x‖ = ‖U_F.1 x‖ * g x := by dsimp [U_test, w_m, g]; rw [norm_mul, norm_wSigned]
      by_cases hballK : x ∈ Metric.closedBall z (1 / K)
      · dsimp [fPot]; simp only [hballK, ↓reduceIte]
        have h1 : 0 ≤ 1 - ‖U_test.1 x‖ ^ 2 := by
          rw [hnt, mul_pow]
          have hg2 : g x ^ 2 ≤ 1 := by nlinarith only [hg_Icc.1, hg_Icc.2]
          nlinarith only [hP_sq, hg2, sq_nonneg (g x)]
        have h2 : 1 - ‖U_test.1 x‖ ^ 2 ≤ 1 := by linarith only [sq_nonneg ‖U_test.1 x‖]
        have h3 : (1 - ‖U_test.1 x‖ ^ 2) ^ 2 ≤ 1 := by nlinarith only [h1, h2]
        have h4 : (1 - ‖U_test.1 x‖ ^ 2) ^ 2 - (1 - ‖U_F.1 x‖ ^ 2) ^ 2 ≤ 1 := by
          linarith only [h3, sq_nonneg (1 - ‖U_F.1 x‖ ^ 2)]
        have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
        nlinarith only [h4, hK2]
      · dsimp [fPot]; simp only [hballK, ↓reduceIte]
        have hgt : 1 / K ≤ ‖x - z‖ := by
          have := Metric.mem_closedBall.not.mp hballK; rw [dist_eq_norm] at this; linarith only [not_le.mp this]
        have hg1 : g x = 1 := coreCut_one_of_ge hK_pos z x hgt
        rw [hnt, hg1, mul_one, sub_self, mul_zero, zero_div]
    -- Covariant kinetic difference bound `≤ fGrad x + fCore x + fAng x + fCross x`
    have hkin_le : (‖covX U_test x‖ ^ 2 - ‖covX U_F x‖ ^ 2) / 2 +
        (‖covY U_test x‖ ^ 2 - ‖covY U_F x‖ ^ 2) / 2 ≤
        fGrad x + fCore x + fAng x + fCross x := by
      by_cases hxz : x = z
      · subst hxz
        have hw0 : w_m =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds x (by positivity : 0 < 1 / (2 * K))) fun u hu => by
            have hle : ‖u - x‖ ≤ 1 / (2 * K) := (by simpa [Metric.mem_ball, dist_eq_norm] using hu : ‖u - x‖ < 1 / (2 * K)).le
            have h0 : ‖w_m u‖ = 0 := by rw [norm_wSigned, coreCut_zero_of_le hK_pos x u hle]
            exact norm_eq_zero.mp h0
        have hcov0 : covX U_test x = 0 ∧ covY U_test x = 0 := by
          have hP0 : U_test.1 =ᶠ[𝓝 x] fun _ => (0 : ℂ) := hw0.mono fun u hu => by dsimp [U_test]; rw [hu, mul_zero]
          have htx : Tendsto (fun t : ℝ => x + (t : ℂ)) (𝓝 0) (𝓝 x) := by
            simpa using (tendsto_const_nhds (x := x)).add (Complex.continuous_ofReal.tendsto 0)
          have hty : Tendsto (fun t : ℝ => x + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 x) := by
            simpa using (tendsto_const_nhds (x := x)).add ((tendsto_const_nhds (x := Complex.I)).mul (Complex.continuous_ofReal.tendsto 0))
          have h1 : deriv (fun t : ℝ => U_test.1 (x + (t : ℂ))) 0 = 0 := by
            have := (hP0.comp_tendsto htx).deriv_eq; simpa [Function.comp_def] using this
          have h2 : deriv (fun t : ℝ => U_test.1 (x + Complex.I * (t : ℂ))) 0 = 0 := by
            have := (hP0.comp_tendsto hty).deriv_eq; simpa [Function.comp_def] using this
          have h3 : U_test.1 x = 0 := hP0.self_of_nhds
          dsimp [covX, covY]; rw [h1, h2, h3]; simp
        have hg0 : g x = 0 := coreCut_zero_of_le hK_pos x x (by simp; positivity)
        have hfCross0 : fCross x = 0 := by dsimp [fCross, gv1, gv2]; rw [hg0]; ring
        have h1 : 0 ≤ fGrad x := by dsimp [fGrad]; positivity
        have h2 : 0 ≤ fCore x := by dsimp [fCore]; split_ifs <;> positivity
        have h3 : 0 ≤ fAng x := by dsimp [fAng]; split_ifs <;> positivity
        rw [hcov0.1, hcov0.2, hfCross0]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        linarith only [h1, h2, h3, sq_nonneg ‖covX U_F x‖, sq_nonneg ‖covY U_F x‖]
      · have hexp := cov_mul_expand U_F hUF_ok hw_cd x
        have hcx_t : covX U_test x =
            covX U_F x * ((g x : ℂ) * uSigned z m x) +
            U_F.1 x * (((dx g x : ℂ) + Complex.I * ((g x * v1 x : ℝ) : ℂ)) * uSigned z m x) := by
          have h1 : covX U_test x = covX (fun y => U_F.1 y * w_m y, U_F.2.1, U_F.2.2) x -
              Complex.I * (alpha1 z d m x : ℂ) * (U_F.1 x * w_m x) := by
            dsimp [covX, U_test, U_α]; push_cast; ring
          rw [h1, hexp.1]
          dsimp only [w_m, g]
          rw [deriv_wSigned_x hK_pos z hm_sign hxz, wSigned_eq_mul_uSigned K z m hxz, hv1_eq x]
          push_cast; ring
        have hcy_t : covY U_test x =
            covY U_F x * ((g x : ℂ) * uSigned z m x) +
            U_F.1 x * (((dy g x : ℂ) + Complex.I * ((g x * v2 x : ℝ) : ℂ)) * uSigned z m x) := by
          have h1 : covY U_test x = covY (fun y => U_F.1 y * w_m y, U_F.2.1, U_F.2.2) x -
              Complex.I * (alpha2 z d m x : ℂ) * (U_F.1 x * w_m x) := by
            dsimp [covY, U_test, U_α]; push_cast; ring
          rw [h1, hexp.2]
          dsimp only [w_m, g]
          rw [deriv_wSigned_y hK_pos z hm_sign hxz, wSigned_eq_mul_uSigned K z m hxz, hv2_eq x]
          push_cast; ring
        have hsx := norm_sq_cov_vortex_step' (covX U_F x) (U_F.1 x) hg_Icc.1 hg_Icc.2
          (dx g x) (v1 x) (uSigned z m x) (norm_uSigned z m hxz)
        have hsy := norm_sq_cov_vortex_step' (covY U_F x) (U_F.1 x) hg_Icc.1 hg_Icc.2
          (dy g x) (v2 x) (uSigned z m x) (norm_uSigned z m hxz)
        rw [← hcx_t] at hsx
        rw [← hcy_t] at hsy
        have hgrad_part : ‖U_F.1 x‖ ^ 2 * (dx g x ^ 2 + dy g x ^ 2) / 2 ≤ fGrad x := by
          dsimp [fGrad]; nlinarith only [hP_sq, sq_nonneg (dx g x), sq_nonneg (dy g x)]
        have hcore_part : g x * |dx g x| * ‖covX U_F x‖ * ‖U_F.1 x‖ +
            g x * |dy g x| * ‖covY U_F x‖ * ‖U_F.1 x‖ ≤ fCore x := by
          by_cases hballK : x ∈ Metric.closedBall z (1 / K)
          · dsimp [fCore]; simp only [hballK, ↓reduceIte]
            have hx_in : x ∈ Metric.ball z (d / 4) := by
              rw [Metric.mem_ball, dist_eq_norm]
              have h1 : ‖x - z‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hballK
              linarith only [h1, hinvK_le, H.hd]
            have hid := picard_id_derivs_inside H (N + 1) hx_in
            dsimp only at hid
            have hcx_eq : covX U_F x = covX U x := by
              rw [covX_pullback hm.1 hF_cd x]; dsimp only [F]; rw [hid.1, hid.2.1, hid.2.2.2.1]; simp
            have hcy_eq : covY U_F x = covY U x := by
              rw [covY_pullback hm.1 hF_cd x]; dsimp only [F]; rw [hid.1, hid.2.2.1, hid.2.2.2.2]; simp
            have hgr := hgrad x (subset_closure hx)
            have hcx_le : ‖covX U_F x‖ ≤ C_g * K := by
              rw [hcx_eq]
              have h1 : ‖covX U x‖ ^ 2 ≤ (C_g * K) ^ 2 := by linarith only [hgr, sq_nonneg ‖covY U x‖]
              nlinarith only [h1, norm_nonneg (covX U x), mul_pos hCg hK_pos]
            have hcy_le : ‖covY U_F x‖ ≤ C_g * K := by
              rw [hcy_eq]
              have h1 : ‖covY U x‖ ^ 2 ≤ (C_g * K) ^ 2 := by linarith only [hgr, sq_nonneg ‖covX U x‖]
              nlinarith only [h1, norm_nonneg (covY U x), mul_pos hCg hK_pos]
            have hdg := coreCut_grad_bound hK_pos hCr z x
            have hx1 : g x * |dx g x| * ‖covX U_F x‖ * ‖U_F.1 x‖ ≤ 4 * C_r * C_g * K ^ 2 := by
              have ha : g x * |dx g x| ≤ 4 * C_r * K := by
                calc g x * |dx g x| ≤ 1 * (4 * C_r * K) := mul_le_mul hg_Icc.2 hdg.1 (abs_nonneg _) zero_le_one
                  _ = 4 * C_r * K := one_mul _
              have hb : ‖covX U_F x‖ * ‖U_F.1 x‖ ≤ C_g * K := by
                calc ‖covX U_F x‖ * ‖U_F.1 x‖ ≤ (C_g * K) * 1 := mul_le_mul hcx_le hP_le (norm_nonneg _) (by positivity)
                  _ = C_g * K := mul_one _
              calc _ = (g x * |dx g x|) * (‖covX U_F x‖ * ‖U_F.1 x‖) := by ring
                _ ≤ (4 * C_r * K) * (C_g * K) := mul_le_mul ha hb (by positivity) (by positivity)
                _ = 4 * C_r * C_g * K ^ 2 := by ring
            have hy1 : g x * |dy g x| * ‖covY U_F x‖ * ‖U_F.1 x‖ ≤ 4 * C_r * C_g * K ^ 2 := by
              have ha : g x * |dy g x| ≤ 4 * C_r * K := by
                calc g x * |dy g x| ≤ 1 * (4 * C_r * K) := mul_le_mul hg_Icc.2 hdg.2 (abs_nonneg _) zero_le_one
                  _ = 4 * C_r * K := one_mul _
              have hb : ‖covY U_F x‖ * ‖U_F.1 x‖ ≤ C_g * K := by
                calc ‖covY U_F x‖ * ‖U_F.1 x‖ ≤ (C_g * K) * 1 := mul_le_mul hcy_le hP_le (norm_nonneg _) (by positivity)
                  _ = C_g * K := mul_one _
              calc _ = (g x * |dy g x|) * (‖covY U_F x‖ * ‖U_F.1 x‖) := by ring
                _ ≤ (4 * C_r * K) * (C_g * K) := mul_le_mul ha hb (by positivity) (by positivity)
                _ = 4 * C_r * C_g * K ^ 2 := by ring
            linarith only [hx1, hy1]
          · dsimp [fCore]; simp only [hballK, ↓reduceIte]
            have hgt : 1 / K < ‖x - z‖ := by
              have := Metric.mem_closedBall.not.mp hballK; rw [dist_eq_norm] at this; exact not_le.mp this
            have hd0 := coreCut_d_zero_of_gt hK_pos z x hgt
            dsimp [g]; rw [hd0.1, hd0.2]; simp
        have hang_part : ‖U_F.1 x‖ ^ 2 * g x ^ 2 * (v1 x ^ 2 + v2 x ^ 2) / 2 ≤ fAng x := by
          dsimp [fAng]; split_ifs with hmem
          · have ha0 := a0Unit_mem_Icc (div_nonneg (norm_nonneg (x - z)) H.hd.le)
            have h1ma_sq : (1 - a0Unit (‖x - z‖ / d)) ^ 2 ≤ 1 := by nlinarith only [ha0.1, ha0.2]
            have hvsq : v1 x ^ 2 + v2 x ^ 2 ≤ (‖x - z‖ ^ 2)⁻¹ := by
              have heq : v1 x ^ 2 + v2 x ^ 2 = m ^ 2 * (1 - a0Unit (‖x - z‖ / d)) ^ 2 * (etaX z x ^ 2 + etaY z x ^ 2) := by
                dsimp [v1, v2]; ring
              rw [heq, hm_sq, one_mul, eta_sq_eq z x hxz]
              exact mul_le_of_le_one_left (by positivity) h1ma_sq
            have hPg_sq : ‖U_F.1 x‖ ^ 2 * g x ^ 2 ≤ 1 := by
              have hg2 : g x ^ 2 ≤ 1 := by nlinarith only [hg_Icc.1, hg_Icc.2]
              nlinarith only [hP_sq, hg2, sq_nonneg (g x)]
            calc ‖U_F.1 x‖ ^ 2 * g x ^ 2 * (v1 x ^ 2 + v2 x ^ 2) / 2
                ≤ 1 * (‖x - z‖ ^ 2)⁻¹ / 2 := by
                  have hmul := mul_le_mul hPg_sq hvsq (by positivity) zero_le_one
                  linarith only [hmul]
              _ = (‖x - z‖ ^ 2)⁻¹ / 2 := by ring
          · by_cases hlo : ‖x - z‖ ≤ 1 / (2 * K)
            · have hg0 : g x = 0 := coreCut_zero_of_le hK_pos z x hlo
              rw [hg0]; ring_nf; exact le_rfl
            · push Not at hlo
              have hhi : d ≤ ‖x - z‖ := by
                by_contra hlt; push Not at hlt; exact hmem ⟨hlo.le, hlt.le⟩
              have ha1 : a0Unit (‖x - z‖ / d) = 1 := a0Unit_one_of_ge ((one_le_div H.hd).mpr hhi)
              have hv0 : v1 x = 0 ∧ v2 x = 0 := by dsimp [v1, v2]; rw [ha1]; simp
              rw [hv0.1, hv0.2]; ring_nf; exact le_rfl
        dsimp only [fCross, gv1, gv2]
        linarith only [hsx, hsy, hgrad_part, hcore_part, hang_part]
    dsimp [matterDens]; linarith only [hpot_le, hkin_le]
  -- Integrate each of the 5 terms on `Ω`!
  have hB1K_sub : Metric.closedBall z (1 / K) ⊆ Ω :=
    (Metric.closedBall_subset_closedBall (by linarith only [hinvK_le, H.hd])).trans hball_Ω
  have hvol_B1K : (volume (Metric.closedBall z (1 / K))).toReal = Real.pi / K ^ 2 := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
    field_simp [hK_pos.ne']
  have hi_pot : IntegrableOn fPot Ω :=
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (s := Metric.closedBall z (1 / K)) (C := K ^ 2 / 8)
        measure_closedBall_lt_top.ne)).integrableOn.congr_fun
      (fun x _ => by simp [fPot, Set.indicator]) hΩ.1.measurableSet
  have hInt_pot : ∫ x in Ω, fPot x ≤ Real.pi / 8 := by
    have heq : ∫ x in Ω, fPot x = ∫ x in Metric.closedBall z (1 / K), (K ^ 2 / 8 : ℝ) := by
      rw [← integral_indicator hΩ.1.measurableSet, ← integral_indicator measurableSet_closedBall]
      congr 1; ext x
      by_cases hx : x ∈ Metric.closedBall z (1 / K)
      · rw [Set.indicator_of_mem (hB1K_sub hx), Set.indicator_of_mem hx]; dsimp [fPot]; simp only [hx, ↓reduceIte]
      · rw [Set.indicator_of_notMem hx]
        by_cases hxΩ : x ∈ Ω
        · rw [Set.indicator_of_mem hxΩ]; dsimp [fPot]; simp only [hx, ↓reduceIte]
        · rw [Set.indicator_of_notMem hxΩ]
    rw [heq, setIntegral_const, smul_eq_mul, Measure.real, hvol_B1K]
    field_simp [hK_pos.ne']; exact le_rfl
  have hi_grad : IntegrableOn fGrad Ω :=
    intOn_of_contOn_compact hΩ.2.2.1
      ((((contDiff_dx (contDiff_coreCut hK_pos z)).continuous.pow 2).add
        ((contDiff_dy (contDiff_coreCut hK_pos z)).continuous.pow 2)).div_const 2).continuousOn
  have hInt_grad : ∫ x in Ω, fGrad x ≤ 16 * Real.pi * C_r ^ 2 := by
    have hfull := coreCut_grad_sq_integral hK_pos hCr z
    have hgi : Integrable (fun x => dx g x ^ 2 + dy g x ^ 2) := by
      have hsupp : ∀ x, x ∉ Metric.closedBall z (1 / K) → dx g x ^ 2 + dy g x ^ 2 = 0 := fun x hx => by
        have hgt : 1 / K < ‖x - z‖ := by
          have := Metric.mem_closedBall.not.mp hx; rw [dist_eq_norm] at this; exact not_le.mp this
        have hd0 := coreCut_d_zero_of_gt hK_pos z x hgt
        dsimp [g]; rw [hd0.1, hd0.2]; ring
      have hcont : Continuous (fun x => dx g x ^ 2 + dy g x ^ 2) :=
        ((contDiff_dx (contDiff_coreCut hK_pos z)).continuous.pow 2).add
          ((contDiff_dy (contDiff_coreCut hK_pos z)).continuous.pow 2)
      have heq : (Metric.closedBall z (1 / K)).indicator (fun x => dx g x ^ 2 + dy g x ^ 2) =
          fun x => dx g x ^ 2 + dy g x ^ 2 := by
        ext x; by_cases hx : x ∈ Metric.closedBall z (1 / K)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hsupp x hx]
      rw [← heq]
      exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (hcont.continuousOn.integrableOn_compact (isCompact_closedBall z (1 / K)))
    have hle_univ : ∫ x in Ω, (dx g x ^ 2 + dy g x ^ 2) ≤ ∫ x : ℂ, (dx g x ^ 2 + dy g x ^ 2) :=
      setIntegral_le_integral hgi (Eventually.of_forall fun _ => by positivity)
    have hdiv : ∫ x in Ω, fGrad x = (∫ x in Ω, (dx g x ^ 2 + dy g x ^ 2)) / 2 := by
      dsimp [fGrad]; exact integral_div 2 _
    rw [hdiv]; linarith only [hle_univ, hfull]
  have hi_core : IntegrableOn fCore Ω :=
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (s := Metric.closedBall z (1 / K)) (C := 8 * C_r * C_g * K ^ 2)
        measure_closedBall_lt_top.ne)).integrableOn.congr_fun
      (fun x _ => by simp [fCore, Set.indicator]) hΩ.1.measurableSet
  have hInt_core : ∫ x in Ω, fCore x ≤ 8 * Real.pi * C_r * C_g := by
    have heq : ∫ x in Ω, fCore x = ∫ x in Metric.closedBall z (1 / K), (8 * C_r * C_g * K ^ 2 : ℝ) := by
      rw [← integral_indicator hΩ.1.measurableSet, ← integral_indicator measurableSet_closedBall]
      congr 1; ext x
      by_cases hx : x ∈ Metric.closedBall z (1 / K)
      · rw [Set.indicator_of_mem (hB1K_sub hx), Set.indicator_of_mem hx]; dsimp [fCore]; simp only [hx, ↓reduceIte]
      · rw [Set.indicator_of_notMem hx]
        by_cases hxΩ : x ∈ Ω
        · rw [Set.indicator_of_mem hxΩ]; dsimp [fCore]; simp only [hx, ↓reduceIte]
        · rw [Set.indicator_of_notMem hxΩ]
    rw [heq, setIntegral_const, smul_eq_mul, Measure.real, hvol_B1K]
    field_simp [hK_pos.ne']; ring_nf; exact le_rfl
  let annSet : Set ℂ := {x : ℂ | 1 / (2 * K) ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ d}
  have hann_m : MeasurableSet annSet :=
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
     (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)).measurableSet
  have hann_sub : annSet ⊆ Ω := fun x hx =>
    hball_Ω (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2)
  have hann_cp : IsCompact annSet :=
    (isCompact_closedBall z d).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
       (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
      (fun x hx => by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2)
  have hi_ann_fn : IntegrableOn (fun x => (‖x - z‖ ^ 2)⁻¹ / 2) annSet := by
    refine ContinuousOn.integrableOn_compact hann_cp ?_
    refine ContinuousOn.div_const (ContinuousOn.inv₀ ((continuous_id.sub continuous_const).norm.pow 2).continuousOn fun x hx => ?_) 2
    have hpos : 0 < ‖x - z‖ := lt_of_lt_of_le (by positivity) hx.1
    exact pow_ne_zero 2 hpos.ne'
  have hi_ang : IntegrableOn fAng Ω :=
    ((integrable_indicator_iff hann_m).mpr hi_ann_fn).integrableOn.congr_fun
      (fun x _ => by simp [fAng, annSet, Set.indicator]) hΩ.1.measurableSet
  have hInt_ang : ∫ x in Ω, fAng x ≤ Real.pi * Real.log (K * d) + Real.pi * Real.log 2 := by
    have heq : ∫ x in Ω, fAng x = ∫ x in annSet, (‖x - z‖ ^ 2)⁻¹ / 2 := by
      rw [← integral_indicator hΩ.1.measurableSet, ← integral_indicator hann_m]
      congr 1; ext x
      by_cases hx : x ∈ annSet
      · rw [Set.indicator_of_mem (hann_sub hx), Set.indicator_of_mem hx]
        dsimp [fAng]; split_ifs with h
        · rfl
        · exact absurd hx h
      · rw [Set.indicator_of_notMem hx]
        by_cases hxΩ : x ∈ Ω
        · rw [Set.indicator_of_mem hxΩ]
          dsimp [fAng]; split_ifs with h
          · exact absurd h hx
          · rfl
        · rw [Set.indicator_of_notMem hxΩ]
    have h2K_le : 1 / (2 * K) ≤ d := by
      have h1 : 1 / (2 * K) ≤ 1 / K := by
        rw [div_le_div_iff₀ (by positivity) hK_pos]; linarith only [hK_pos]
      linarith only [h1, hinvK_le, H.hd]
    rw [heq, integral_div 2 _, integral_inv_norm_sq_annulus z (by positivity : 0 < 1 / (2 * K)) h2K_le]
    have hrat : d / (1 / (2 * K)) = 2 * (K * d) := by field_simp [hK_pos.ne']
    rw [hrat, Real.log_mul (by norm_num) (by positivity)]
    linarith only
  -- Now handle `fCross` + `∫_Ω (B U (F x) - h) * (2 π m pDens z d x)`!
  let BF : ℂ → ℝ := fun x => B U (F x)
  have hBF_cd : ContDiff ℝ smTop BF := (contDiff_B hm.1).comp hF_cd
  let fCrossMain : ℂ → ℝ := fun x => dy BF x * gv1 x - dx BF x * gv2 x
  let fCrossErr : ℂ → ℝ := fun x => fCross x - fCrossMain x
  have hi_cross : IntegrableOn fCross Ω :=
    intOn_of_contOn_compact hΩ.2.2.1
      (((Complex.continuous_im.comp ((Complex.continuous_conj.comp hUF_ok.1.continuous).mul (contDiff_covX hUF_ok).continuous)).mul hgv1_cd.continuous).add
       ((Complex.continuous_im.comp ((Complex.continuous_conj.comp hUF_ok.1.continuous).mul (contDiff_covY hUF_ok).continuous)).mul hgv2_cd.continuous)).continuousOn
  have hi_crossMain : IntegrableOn fCrossMain Ω :=
    intOn_of_contOn_compact hΩ.2.2.1
      (((contDiff_dy hBF_cd).continuous.mul hgv1_cd.continuous).sub
       ((contDiff_dx hBF_cd).continuous.mul hgv2_cd.continuous)).continuousOn
  have hi_crossErr : IntegrableOn fCrossErr Ω := hi_cross.sub hi_crossMain
  have hInt_crossErr : ∫ x in Ω, fCrossErr x ≤ 4096 ^ 2 * Real.pi + 8 * C_W ^ 2 * E_mat :=
    interior_vortex_cross_err_bound hΩ H hSΩ hS_cl hball_S hK hKd hm_sign hm hEmat N
  have hInt_ibp : (∫ x in Ω, fCrossMain x) + (∫ x in Ω, (B U (F x) - h) * (2 * Real.pi * m * pDens z d x)) ≤
      2 * Real.pi * m * (B U z - h) + 4 * Real.pi * C_g :=
    interior_vortex_ibp_bound hΩ hCg H hSΩ hball_S hK hKd hm_sign hm hgrad N
  -- Combine `hmin_ge`, `hmat_pt` integrated over `Ω`, `hmt8`, `hInt_pot/grad/core/ang/crossErr/ibp`!
  have hmat_diff_le : ∫ x in Ω, (matterDens K U_test x - matterDens K U_F x) ≤
      (∫ x in Ω, fPot x) + (∫ x in Ω, fGrad x) + (∫ x in Ω, fCore x) +
      (∫ x in Ω, fAng x) + (∫ x in Ω, fCrossMain x) + (∫ x in Ω, fCrossErr x) := by
    have hi_mt : IntegrableOn (matterDens K U_test) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 (contDiff_matterDens hUtest_ok).continuous.continuousOn
    have hi_mf : IntegrableOn (matterDens K U_F) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 (contDiff_matterDens hUF_ok).continuous.continuousOn
    have hmono := setIntegral_mono_on (hi_mt.sub hi_mf)
      ((((hi_pot.add hi_grad).add hi_core).add hi_ang).add hi_cross) hΩ.1.measurableSet hmat_pt
    have ha1 := integral_add (((hi_pot.add hi_grad).add hi_core).add hi_ang) hi_cross
    have ha2 := integral_add ((hi_pot.add hi_grad).add hi_core) hi_ang
    have ha3 := integral_add (hi_pot.add hi_grad) hi_core
    have ha4 := integral_add hi_pot hi_grad
    have hcs := integral_sub hi_cross hi_crossMain
    change ∫ x in Ω, (matterDens K U_test x - matterDens K U_F x) ≤
        ∫ x in Ω, ((((fPot x + fGrad x) + fCore x) + fAng x) + fCross x) at hmono
    change ∫ x in Ω, ((((fPot x + fGrad x) + fCore x) + fAng x) + fCross x) =
        (∫ x in Ω, (((fPot x + fGrad x) + fCore x) + fAng x)) + ∫ x in Ω, fCross x at ha1
    change ∫ x in Ω, (((fPot x + fGrad x) + fCore x) + fAng x) =
        (∫ x in Ω, ((fPot x + fGrad x) + fCore x)) + ∫ x in Ω, fAng x at ha2
    change ∫ x in Ω, ((fPot x + fGrad x) + fCore x) =
        (∫ x in Ω, (fPot x + fGrad x)) + ∫ x in Ω, fCore x at ha3
    change ∫ x in Ω, (fPot x + fGrad x) = (∫ x in Ω, fPot x) + ∫ x in Ω, fGrad x at ha4
    change ∫ x in Ω, fCrossErr x = (∫ x in Ω, fCross x) - ∫ x in Ω, fCrossMain x at hcs
    linarith only [hmono, ha1, ha2, ha3, ha4, hcs]
  have hE_split : hEnergy Ω K h U_test - hEnergy Ω K h U =
      (∫ x in Ω, (matterDens K U_test x - matterDens K U_F x)) +
      ((∫ x in Ω, (matterDens K U_F x + (B U_α x - h) ^ 2 / 2)) - hEnergy Ω K h U) := by
    change (∫ x in Ω, hDens K h U_test x) - hEnergy Ω K h U = _
    have hi_md : IntegrableOn (fun x => matterDens K U_test x - matterDens K U_F x) Ω :=
      (intOn_of_contOn_compact hΩ.2.2.1 (contDiff_matterDens hUtest_ok).continuous.continuousOn).sub
        (intOn_of_contOn_compact hΩ.2.2.1 (contDiff_matterDens hUF_ok).continuous.continuousOn)
    have hi_hyb : IntegrableOn (fun x => matterDens K U_F x + (B U_α x - h) ^ 2 / 2) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1
        ((contDiff_matterDens hUF_ok).continuous.add ((((contDiff_B hUα_ok).continuous.sub continuous_const).pow 2).div_const 2)).continuousOn
    have hadd := integral_add hi_md hi_hyb
    have hcongr : ∫ x in Ω, hDens K h U_test x =
        ∫ x in Ω, ((matterDens K U_test x - matterDens K U_F x) + (matterDens K U_F x + (B U_α x - h) ^ 2 / 2)) :=
      setIntegral_congr_fun hΩ.1.measurableSet fun x _ => by
        rw [hDens_eq_matter_add_mag, hB_eq x]; ring
    change ∫ x in Ω, ((matterDens K U_test x - matterDens K U_F x) + (matterDens K U_F x + (B U_α x - h) ^ 2 / 2)) =
        (∫ x in Ω, (matterDens K U_test x - matterDens K U_F x)) +
        ∫ x in Ω, (matterDens K U_F x + (B U_α x - h) ^ 2 / 2) at hadd
    linarith only [hadd, hcongr]
  linarith only [hmin_ge, hE_split, hmat_diff_le, hmt8, hInt_pot, hInt_grad, hInt_core, hInt_ang,
    hInt_crossErr, hInt_ibp, hCxi]

/-- Taking `N → ∞` removes the `(1 / 2) ^ N` Picard remainder term. -/
lemma interior_vortex_one_sided {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {C_g C_r : ℝ} (hCg : 0 < C_g) (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    {z z_far : ℂ} {d r_far h m K M_B E_mat E_mag C_xi : ℝ} {S : Set ℂ} {C_W C_J : ℝ}
    {W1 W2 J : ℂ → ℝ} {U : Field}
    (H : TransportHyp z d h S C_W C_J W1 W2 J)
    (hSΩ : S ⊆ Ω) (hS_cl : IsClosed S)
    (hball_S : Metric.closedBall z d ⊆ S)
    (hK : 1 ≤ K) (hKd : 8 ≤ K * d)
    (hm_sign : m = 1 ∨ m = -1)
    (hm : hMin Ω K h U)
    (hgrad : ∀ w ∈ closure Ω, ‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2 ≤ (C_g * K) ^ 2)
    (hMB_nn : 0 ≤ M_B) (hMB : ∀ w ∈ closure Ω, |B U w - h| ≤ M_B)
    (hcancel : ∀ x, (J x - 1) * h + 2 * Real.pi * m * pDens z d x = 2 * Real.pi * m * xiDens z_far r_far x)
    (hEmat : ∫ x in S, etaW z d h x ^ 2 * matterDens K U x ≤ E_mat)
    (hEmag : ∫ x in Ω, etaW z d h x ^ 2 * |magStress h U x - magStress h U z| ≤ E_mag)
    (hCxi : ∫ x in Ω, (2 * Real.pi * m * xiDens z_far r_far x) ^ 2 ≤ C_xi) :
    0 ≤ Real.pi * Real.log (K * d) + 2 * Real.pi * m * (B U z - h) +
      (Real.pi / 8 + 16 * Real.pi * C_r ^ 2 + 8 * Real.pi * C_r * C_g +
       Real.pi * Real.log 2 + 4 * Real.pi * C_g + 4096 ^ 2 * Real.pi +
       8 * C_W ^ 2 * E_mat + 6000000 * (C_W + C_J) ^ 2 * E_mat +
       2000000 * (C_W + C_J) ^ 2 * E_mag +
       9600 * Real.pi * C_J ^ 2 * M_B ^ 2 / (h ^ 2 * d ^ 2) + (3 / 2 : ℝ) * C_xi) := by
  let A : ℝ := Real.pi * Real.log (K * d) + 2 * Real.pi * m * (B U z - h) +
      (Real.pi / 8 + 16 * Real.pi * C_r ^ 2 + 8 * Real.pi * C_r * C_g +
       Real.pi * Real.log 2 + 4 * Real.pi * C_g + 4096 ^ 2 * Real.pi +
       8 * C_W ^ 2 * E_mat + 6000000 * (C_W + C_J) ^ 2 * E_mat +
       2000000 * (C_W + C_J) ^ 2 * E_mag +
       9600 * Real.pi * C_J ^ 2 * M_B ^ 2 / (h ^ 2 * d ^ 2) + (3 / 2 : ℝ) * C_xi)
  let B : ℝ := 40000 ^ 2 * (C_W + C_J) ^ 2 * 38400 * Real.pi / d ^ 2
  have hstep : ∀ N : ℕ, 0 ≤ A + B * (1 / 2 : ℝ) ^ N := fun N =>
    interior_vortex_one_sided_step hΩ hCg hCr_pos hCr H hSΩ hS_cl hball_S hK hKd hm_sign hm
      hgrad hMB_nn hMB hcancel hEmat hEmag hCxi N
  have htend : Tendsto (fun N : ℕ => A + B * (1 / 2 : ℝ) ^ N) atTop (𝓝 (A + B * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  have hge := ge_of_tendsto htend (Eventually.of_forall hstep)
  simpa [mul_zero, add_zero] using hge

/-- Bound on `∫_Ω (2 π m xiDens)^2` for `|m| = 1`. -/
lemma xiDens_sq_integral_le {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {z_far : ℂ} {r_far Mxi m : ℝ} (hr_pos : 0 < r_far) (hm_sign : m = 1 ∨ m = -1)
    (hzf_ball : Metric.closedBall z_far r_far ⊆ Ω)
    (hMxi : ∀ u : ℂ, |phiDisc u| ≤ Mxi) :
    ∫ x in Ω, (2 * Real.pi * m * xiDens z_far r_far x) ^ 2 ≤
      4 * Real.pi ^ 3 * Mxi ^ 2 / r_far ^ 2 := by
  have hpt : ∀ x ∈ Ω, (2 * Real.pi * m * xiDens z_far r_far x) ^ 2 ≤
      if x ∈ Metric.closedBall z_far r_far then (2 * Real.pi * Mxi / r_far ^ 2) ^ 2 else 0 := fun x _ => by
    by_cases hx : x ∈ Metric.closedBall z_far r_far
    · simp only [hx, ↓reduceIte]
      have hxi_bd : |xiDens z_far r_far x| ≤ Mxi / r_far ^ 2 := by
        dsimp [xiDens]
        rw [abs_div, abs_of_nonneg (sq_nonneg r_far)]
        exact div_le_div_of_nonneg_right (hMxi ((x - z_far) / (r_far : ℂ))) (sq_nonneg r_far)
      have h1 : |2 * Real.pi * m * xiDens z_far r_far x| ≤ 2 * Real.pi * Mxi / r_far ^ 2 := by
        have hm_abs : |m| = 1 := by rcases hm_sign with rfl | rfl <;> norm_num
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, hm_abs, mul_one]
        calc 2 * Real.pi * |xiDens z_far r_far x| ≤ 2 * Real.pi * (Mxi / r_far ^ 2) :=
              mul_le_mul_of_nonneg_left hxi_bd (by positivity)
          _ = 2 * Real.pi * Mxi / r_far ^ 2 := by ring
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at h2
    · simp only [hx, ↓reduceIte]
      have hgt : r_far ≤ ‖x - z_far‖ := by
        have := Metric.mem_closedBall.not.mp hx; rw [dist_eq_norm] at this; linarith only [not_le.mp this]
      rw [xiDens_zero_of_ge hr_pos hgt]; simp
  have hi_lhs : IntegrableOn (fun x => (2 * Real.pi * m * xiDens z_far r_far x) ^ 2) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 ((continuous_const.mul (contDiff_xiDens z_far r_far).continuous).pow 2).continuousOn
  have hi_rhs : IntegrableOn (fun x => if x ∈ Metric.closedBall z_far r_far then (2 * Real.pi * Mxi / r_far ^ 2) ^ 2 else 0) Ω :=
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (s := Metric.closedBall z_far r_far) (C := (2 * Real.pi * Mxi / r_far ^ 2) ^ 2)
        measure_closedBall_lt_top.ne)).integrableOn.congr_fun
      (fun x _ => by simp [Set.indicator]) hΩ.1.measurableSet
  have hmono := setIntegral_mono_on hi_lhs hi_rhs hΩ.1.measurableSet hpt
  have heq : ∫ x in Ω, (if x ∈ Metric.closedBall z_far r_far then (2 * Real.pi * Mxi / r_far ^ 2) ^ 2 else 0) =
      ∫ _ in Metric.closedBall z_far r_far, (2 * Real.pi * Mxi / r_far ^ 2) ^ 2 := by
    rw [← integral_indicator hΩ.1.measurableSet, ← integral_indicator measurableSet_closedBall]
    congr 1; ext x
    by_cases hx : x ∈ Metric.closedBall z_far r_far
    · rw [Set.indicator_of_mem (hzf_ball hx), Set.indicator_of_mem hx]; simp only [hx, ↓reduceIte]
    · rw [Set.indicator_of_notMem hx]
      by_cases hxΩ : x ∈ Ω
      · rw [Set.indicator_of_mem hxΩ]; simp only [hx, ↓reduceIte]
      · rw [Set.indicator_of_notMem hxΩ]
  rw [heq, setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_closedBall,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_pos.le, ENNReal.coe_toReal,
      NNReal.coe_real_pi] at hmono
  refine hmono.trans_eq ?_
  field_simp [hr_pos.ne']; ring

/-- Magnetic stress oscillation bound at scale `d = C_d √(L / h)`. -/
lemma mt_interior_mag_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {C_g C_r C_d K h : ℝ} {U : Field} {z : ℂ}
    (hCg : 0 < C_g) (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    (hCd_1 : 1 ≤ C_d) (hK : 1 ≤ K) (hh : 0 < h)
    (hKd : 8 ≤ K * (C_d * Real.sqrt (max 2 (Real.log (K / Real.sqrt h)) / h)))
    (hm : hMin Ω K h U)
    (hgrad : ∀ w ∈ closure Ω, ‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2 ≤ (C_g * K) ^ 2)
    (hz : z ∈ Ω) :
    let L := max 2 (Real.log (K / Real.sqrt h))
    let d := C_d * Real.sqrt (L / h)
    let C_q := 16 * C_r ^ 2 + 14 * C_r * C_g + 4 * C_g + 22
    ∫ x in Ω, etaW z d h x ^ 2 * |magStress h U x - magStress h U z| ≤
      512 * Real.pi * (25 * (3 + Real.log C_d + C_q) + 365) / C_d ^ 2 := by
  intro L d C_q
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith only [hL_ge2]
  have hCd_pos : 0 < C_d := lt_of_lt_of_le one_pos hCd_1
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hhd2 : h * d ^ 2 = C_d ^ 2 * L := by
    dsimp [d]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hh.ne']
  have h1 := mt7_mag_integral hΩ hCg hCr_pos hCr hK hh hd_pos hm hgrad (subset_closure hz)
  have hlogKd : Real.log (2 + K * d) ≤ (3 + Real.log C_d) * L := by
    have h2le : 2 + K * d ≤ 2 * (K * d) := by linarith only [hKd]
    have heq_Kd : K * d = C_d * (K / Real.sqrt h) * Real.sqrt L := by
      dsimp [d]; rw [Real.sqrt_div hL_pos.le]; field_simp [hsh_pos.ne']
    have hlog1 : Real.log (2 + K * d) ≤ Real.log (2 * (K * d)) := Real.log_le_log (by positivity) h2le
    have hlog2 : Real.log (2 * (K * d)) = Real.log 2 + Real.log C_d + Real.log (K / Real.sqrt h) + Real.log (Real.sqrt L) := by
      rw [heq_Kd, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul hCd_pos.ne' (by positivity)]; ring
    have hl2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlQ : Real.log (K / Real.sqrt h) ≤ L := le_max_right _ _
    have hlL : Real.log (Real.sqrt L) ≤ L := by
      have h3 : Real.log (Real.sqrt L) ≤ Real.sqrt L := by linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)]
      have h4 : Real.sqrt L ≤ L := by rw [Real.sqrt_le_iff]; exact ⟨hL_pos.le, by nlinarith only [hL_ge2]⟩
      linarith only [h3, h4]
    have hlCd_nn : 0 ≤ Real.log C_d := Real.log_nonneg hCd_1
    nlinarith only [hlog1, hlog2, hl2, hlQ, hlL, hL_ge2, hlCd_nn]
  rw [hhd2] at h1
  have hCq_nn : 0 ≤ C_q := by dsimp [C_q]; positivity
  have hnum : 25 * (Real.log (2 + K * d) + C_q) + 365 ≤ (25 * (3 + Real.log C_d + C_q) + 365) * L := by
    nlinarith only [hlogKd, hCq_nn, hL_ge2]
  refine h1.trans ?_
  dsimp only [C_q]
  have hstep : 512 * Real.pi * (25 * (Real.log (2 + K * d) + (16 * C_r ^ 2 + 14 * C_r * C_g + 4 * C_g + 22)) + 365) /
      (C_d ^ 2 * L) ≤
      512 * Real.pi * ((25 * (3 + Real.log C_d + (16 * C_r ^ 2 + 14 * C_r * C_g + 4 * C_g + 22)) + 365) * L) /
      (C_d ^ 2 * L) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)
  exact hstep.trans_eq (by field_simp [hL_pos.ne', hCd_pos.ne'])

/-- Main interior bound theorem: for `z ∈ Ω` with `closedBall z (16 d) ⊆ Ω` and `h ≤ A K²`,
    choosing `d = C_d √(L / h)` gives `|B U z - h| ≤ (1 / 2) log (K d) + C_int`. -/
theorem mt_interior_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω) {A C_g : ℝ} (hA : 0 < A) (hCg : 0 < C_g) :
    ∃ (C_d H_0 C_int : ℝ), 1 ≤ C_d ∧ 8 * Real.sqrt A ≤ C_d ∧ 1 ≤ H_0 ∧ 1 ≤ C_int ∧
      ∀ {K h : ℝ} {U : Field} {z : ℂ},
        let L := max 2 (Real.log (K / Real.sqrt h))
        let d := C_d * Real.sqrt (L / h)
        1 ≤ K → 0 < h → h ≤ A * K ^ 2 → H_0 * L ≤ h →
        hMin Ω K h U →
        (∀ w ∈ closure Ω, ‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2 ≤ (C_g * K) ^ 2) →
        z ∈ Ω → Metric.closedBall z (16 * d) ⊆ Ω →
        |B U z - h| ≤ (1 / 2 : ℝ) * Real.log (K * d) + C_int := by
  obtain ⟨C_r, hCr_pos, hCr⟩ := exists_ramp_deriv_bound
  obtain ⟨r_far, c_hull, d_max, hr_pos, hch_pos, hch_le, hdmax_pos, hdmax_le, hfar⟩ := exists_far_disk_hull hΩ
  obtain ⟨C_W, C_J, hCW1, hCJ1, htrans⟩ := exists_transport_field
  obtain ⟨Mxi, _hMxi1, hMxi⟩ := exists_c3_bounds_of_support (R := 1) contDiff_phiDisc fun u hu => phiDisc_zero_of_ge hu.le
  obtain ⟨R_dom, hRdom⟩ := hΩ.2.2.1.isBounded.subset_closedBall (0 : ℂ)
  let D : ℝ := max 1 (2 * max R_dom 0)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hΩD : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := fun x hx y hy => by
    have hx' : ‖x‖ ≤ max R_dom 0 := (by simpa [Metric.mem_closedBall, dist_eq_norm] using hRdom hx : ‖x‖ ≤ R_dom).trans (le_max_left _ _)
    have hy' : ‖y‖ ≤ max R_dom 0 := (by simpa [Metric.mem_closedBall, dist_eq_norm] using hRdom hy : ‖y‖ ≤ R_dom).trans (le_max_left _ _)
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 * max R_dom 0 := by linarith only [hx', hy']
      _ ≤ D := le_max_right _ _
  let C_mp1 : ℝ := Real.log (2 * D) / 2 + 8 * C_r ^ 2 + 4 * C_r * C_g + C_g + 1
  have hCmp1_pos : 0 < C_mp1 := by
    have h1 : 0 ≤ Real.log (2 * D) := Real.log_nonneg (by linarith only [hD1])
    dsimp [C_mp1]; positivity
  let C_d : ℝ := max (8 / c_hull) (max (1000 * Real.sqrt (C_W + C_J)) (8 * max 1 (Real.sqrt A)))
  have hCd_ch : 8 / c_hull ≤ C_d := le_max_left _ _
  have hCd_small : 1000 * Real.sqrt (C_W + C_J) ≤ C_d := (le_max_left _ _).trans (le_max_right _ _)
  have hCd_A : 8 * max 1 (Real.sqrt A) ≤ C_d := (le_max_right _ _).trans (le_max_right _ _)
  have hCd_sA : 8 * Real.sqrt A ≤ C_d := le_trans (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by norm_num)) hCd_A
  have hCd_8 : 8 ≤ C_d := le_trans (by nlinarith only [le_max_left (1 : ℝ) (Real.sqrt A)]) hCd_A
  have hCd_1 : 1 ≤ C_d := by linarith only [hCd_8]
  have hCd_pos : 0 < C_d := by linarith only [hCd_1]
  let C_t : ℝ := max 1 (c_hull * C_d / 4)
  have hCt_1 : 1 ≤ C_t := le_max_left _ _
  obtain ⟨C_mt7a, _hCmt7a_1, hmt7a⟩ := mt7_matter_integral hΩ hCg hCt_1 hch_pos hch_le
  let H_0 : ℝ := max (max 16 ((C_d / d_max) ^ 2)) (16 * (1 + C_mp1))
  have hH0_16 : 16 ≤ H_0 := (le_max_left _ _).trans (le_max_left _ _)
  have hH0_d : (C_d / d_max) ^ 2 ≤ H_0 := (le_max_right _ _).trans (le_max_left _ _)
  have hH0_B : 16 * (1 + C_mp1) ≤ H_0 := le_max_right _ _
  have hH0_1 : 1 ≤ H_0 := by linarith only [hH0_16]
  let C_q : ℝ := 16 * C_r ^ 2 + 14 * C_r * C_g + 4 * C_g + 22
  let E_mat_c : ℝ := C_mt7a / C_d ^ 2
  let E_mag_c : ℝ := 512 * Real.pi * (25 * (3 + Real.log C_d + C_q) + 365) / C_d ^ 2
  let C_xi_c : ℝ := 4 * Real.pi ^ 3 * Mxi ^ 2 / r_far ^ 2
  let C_mb_c : ℝ := 9600 * Real.pi * C_J ^ 2 * (4 * (1 + C_mp1) ^ 2) / C_d ^ 2
  let C_tot : ℝ := Real.pi / 8 + 16 * Real.pi * C_r ^ 2 + 8 * Real.pi * C_r * C_g +
       Real.pi * Real.log 2 + 4 * Real.pi * C_g + 4096 ^ 2 * Real.pi +
       8 * C_W ^ 2 * E_mat_c + 6000000 * (C_W + C_J) ^ 2 * E_mat_c +
       2000000 * (C_W + C_J) ^ 2 * E_mag_c + C_mb_c + (3 / 2 : ℝ) * C_xi_c
  let C_int : ℝ := max 1 (C_tot / (2 * Real.pi))
  refine ⟨C_d, H_0, C_int, hCd_1, hCd_sA, hH0_1, le_max_left _ _, ?_⟩
  intro K h U z L d hK hh hhAK hH0L hm hgrad hz hball16
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith only [hL_ge2]
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hh_ge32 : 32 ≤ h := by nlinarith only [hH0L, hH0_16, hL_ge2]
  have hLh : L ≤ h := by nlinarith only [hH0L, hH0_1, hL_pos]
  have hhd2 : h * d ^ 2 = C_d ^ 2 * L := by
    dsimp [d]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hh.ne']
  have hd_le_dmax : d ≤ d_max := by
    have h1 : L / h ≤ (d_max / C_d) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hh (by positivity)]
      have h2 : (C_d / d_max) ^ 2 * L ≤ h := (mul_le_mul_of_nonneg_right hH0_d hL_pos.le).trans hH0L
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg d_max)
      have h4 : (C_d / d_max) ^ 2 * L * d_max ^ 2 = L * C_d ^ 2 := by field_simp [hdmax_pos.ne']
      linarith only [h3, h4]
    have h2 : Real.sqrt (L / h) ≤ d_max / C_d := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ d_max / C_d)]; exact Real.sqrt_le_sqrt h1
    calc d = C_d * Real.sqrt (L / h) := rfl
      _ ≤ C_d * (d_max / C_d) := mul_le_mul_of_nonneg_left h2 hCd_pos.le
      _ = d_max := by field_simp [hCd_pos.ne']
  have hKd : 8 ≤ K * d := by
    have hsA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    have hsh_le : Real.sqrt h ≤ Real.sqrt A * K := by
      rw [← Real.sqrt_sq hK_pos.le, ← Real.sqrt_mul hA.le]; exact Real.sqrt_le_sqrt hhAK
    have hQ_ge : 1 / Real.sqrt A ≤ K / Real.sqrt h := by
      rw [div_le_div_iff₀ hsA_pos hsh_pos]; linarith only [hsh_le]
    have hsL_ge1 : 1 ≤ Real.sqrt L := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hL_ge2])
    have heq_Kd : K * d = C_d * (K / Real.sqrt h) * Real.sqrt L := by
      dsimp [d]; rw [Real.sqrt_div hL_pos.le]; field_simp [hsh_pos.ne']
    rw [heq_Kd]
    have h1 : 8 ≤ C_d * (K / Real.sqrt h) := by
      have h2 := mul_le_mul hCd_sA hQ_ge (by positivity) hCd_pos.le
      have h3 : 8 * Real.sqrt A * (1 / Real.sqrt A) = 8 := by field_simp [hsA_pos.ne']
      linarith only [h2, h3]
    calc 8 = 8 * 1 := by ring
      _ ≤ (C_d * (K / Real.sqrt h)) * Real.sqrt L := mul_le_mul h1 hsL_ge1 zero_le_one (by positivity)
  let M_B : ℝ := L / 2 + Real.sqrt h / 2 + C_mp1
  have hMB_nn : 0 ≤ M_B := by dsimp [M_B]; positivity
  have hMB : ∀ w ∈ closure Ω, |B U w - h| ≤ M_B := fun w hw => by
    have hmp1 := mp1_pointwise hΩ hD1 hΩD hCg hCr_pos hCr hK hm hgrad w hw
    have hlogK : Real.log K ≤ L + Real.sqrt h := by
      have h1 : Real.log K = Real.log (K / Real.sqrt h) + Real.log (Real.sqrt h) := by
        rw [Real.log_div hK_pos.ne' hsh_pos.ne']; ring
      have h2 : Real.log (K / Real.sqrt h) ≤ L := le_max_right _ _
      have h3 : Real.log (Real.sqrt h) ≤ Real.sqrt h := by linarith only [Real.log_le_sub_one_of_pos hsh_pos]
      linarith only [h1, h2, h3]
    dsimp [M_B, C_mp1] at hmp1 ⊢
    linarith only [hmp1, hlogK]
  have hB_band : ∀ w ∈ closure Ω, h / 2 ≤ B U w ∧ B U w ≤ 2 * h := fun w hw => by
    have h1 := hMB w hw
    have h2 : M_B ≤ h / 2 := by
      have ha : L / 2 ≤ h / 32 := by nlinarith only [hH0L, hH0_16, hL_pos]
      have hb : Real.sqrt h / 2 ≤ h / 8 := by
        have hsq : Real.sqrt h ≤ h / 4 := by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith only [hh_ge32]⟩
        linarith only [hsq]
      have hc : C_mp1 ≤ h / 32 := by
        have h3 : 16 * (1 + C_mp1) * 2 ≤ h := by
          calc 16 * (1 + C_mp1) * 2 ≤ H_0 * L := mul_le_mul hH0_B hL_ge2 (by norm_num) (by linarith only [hH0_1])
            _ ≤ h := hH0L
        linarith only [h3]
      dsimp [M_B]; linarith only [ha, hb, hc, hh]
    have h3 := abs_le.mp (h1.trans h2)
    exact ⟨by linarith only [h3.1], by linarith only [h3.2, hh]⟩
  have hMB_ratio : 9600 * Real.pi * C_J ^ 2 * M_B ^ 2 / (h ^ 2 * d ^ 2) ≤ C_mb_c := by
    have hM1 : M_B ≤ (1 + C_mp1) * (L + Real.sqrt h) := by
      dsimp [M_B]; nlinarith only [hCmp1_pos, hL_ge2, hsh_pos]
    have hM2 : M_B ^ 2 ≤ 2 * (1 + C_mp1) ^ 2 * (L ^ 2 + h) := by
      have hsq := pow_le_pow_left₀ hMB_nn hM1 2
      rw [mul_pow] at hsq
      have h2 : (L + Real.sqrt h) ^ 2 ≤ 2 * (L ^ 2 + h) := by
        have := Real.sq_sqrt hh.le
        nlinarith only [this, sq_nonneg (L - Real.sqrt h)]
      exact hsq.trans (by
        have hnn : 0 ≤ (1 + C_mp1) ^ 2 := by positivity
        nlinarith only [h2, hnn])
    have hrat : (L ^ 2 + h) / (h * L) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos hh hL_pos)]
      nlinarith only [hLh, hL_ge2, hh]
    have hden : h ^ 2 * d ^ 2 = C_d ^ 2 * (h * L) := by
      have : h ^ 2 * d ^ 2 = h * (h * d ^ 2) := by ring
      rw [this, hhd2]; ring
    rw [hden]
    have hMdiv : M_B ^ 2 / (h * L) ≤ 4 * (1 + C_mp1) ^ 2 := by
      rw [div_le_iff₀ (mul_pos hh hL_pos)]
      have h1 : 2 * (1 + C_mp1) ^ 2 * (L ^ 2 + h) ≤ 4 * (1 + C_mp1) ^ 2 * (h * L) := by
        have h2 := (div_le_iff₀ (mul_pos hh hL_pos)).mp hrat
        have hnn : 0 ≤ (1 + C_mp1) ^ 2 := by positivity
        nlinarith only [h2, hnn]
      exact hM2.trans h1
    dsimp [C_mb_c]
    have heq1 : 9600 * Real.pi * C_J ^ 2 * M_B ^ 2 / (C_d ^ 2 * (h * L)) =
        (9600 * Real.pi * C_J ^ 2 / C_d ^ 2) * (M_B ^ 2 / (h * L)) := by ring
    have heq2 : 9600 * Real.pi * C_J ^ 2 * (4 * (1 + C_mp1) ^ 2) / C_d ^ 2 =
        (9600 * Real.pi * C_J ^ 2 / C_d ^ 2) * (4 * (1 + C_mp1) ^ 2) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left hMdiv (by positivity)
  obtain ⟨z_far, hzf_lo, hzf_hi, hzf_ball, hhull_clear⟩ := hfar hz hd_pos hd_le_dmax hball16
  let S : Set ℂ := hullSet z d z_far r_far
  have hS_cl : IsClosed S := (isCompact_hullSet z d z_far r_far).isClosed
  have hclear_S : ∀ x ∈ S, Metric.closedBall x (c_hull * d) ⊆ Ω := fun x hx => by
    obtain ⟨a, ha, b, hb, t, ht, rfl⟩ := hx
    have hsub := hhull_clear a ha b hb t ht
    refine (Metric.closedBall_subset_closedBall ?_).trans hsub
    have : 0 ≤ ‖((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b - z‖ := norm_nonneg _
    nlinarith only [hch_pos, this]
  have hSΩ : S ⊆ Ω := fun x hx => hclear_S x hx (Metric.mem_closedBall_self (by positivity))
  have hball_S : Metric.closedBall z d ⊆ S := closedBall_subset_hullSet z_far hr_pos.le
  have hEmat : ∫ x in S, etaW z d h x ^ 2 * matterDens K U x ≤ E_mat_c := by
    have hR_eq : Real.sqrt h * (c_hull * d / 4) = (c_hull * C_d / 4) * Real.sqrt L := by
      dsimp [d]; rw [Real.sqrt_div hL_pos.le]; field_simp [hsh_pos.ne']
    have ht_lo : Real.sqrt L ≤ Real.sqrt h * (c_hull * d / 4) := by
      rw [hR_eq]
      have h1 : 1 ≤ c_hull * C_d / 4 := by
        have h2 := mul_le_mul_of_nonneg_left hCd_ch hch_pos.le
        rw [mul_div_cancel₀ _ hch_pos.ne'] at h2; linarith only [h2]
      exact le_mul_of_one_le_left (Real.sqrt_nonneg L) h1
    have ht_hi : Real.sqrt h * (c_hull * d / 4) ≤ C_t * Real.sqrt L := by
      rw [hR_eq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg L)
    have h1 := hmt7a (z := z) hK hh hd_pos hLh ht_lo ht_hi hm hgrad hB_band hSΩ hS_cl.measurableSet hclear_S
    rw [hhd2] at h1
    have heq : C_mt7a * L / (C_d ^ 2 * L) = E_mat_c := by dsimp [E_mat_c]; field_simp [hL_pos.ne', hCd_pos.ne']
    rwa [heq] at h1
  have hEmag : ∫ x in Ω, etaW z d h x ^ 2 * |magStress h U x - magStress h U z| ≤ E_mag_c :=
    mt_interior_mag_bound hΩ hCg hCr_pos hCr hCd_1 hK hh hKd hm hgrad hz
  have hone : ∀ m : ℝ, m = 1 ∨ m = -1 → 0 ≤ Real.pi * Real.log (K * d) + 2 * Real.pi * m * (B U z - h) + C_tot := by
    intro m hm_sign
    have hm_abs : |m| ≤ 1 := by rcases hm_sign with rfl | rfl <;> norm_num
    have htr := htrans hd_pos hr_pos (hd_le_dmax.trans hdmax_le) hzf_lo hzf_hi hh hm_abs
    have hsmall : (C_W + C_J) / (h * d ^ 2) ≤ 1 / 10 ^ 5 := by
      rw [hhd2]
      have hCWJ_pos : 0 < C_W + C_J := by linarith only [hCW1, hCJ1]
      have hCd2 : 10 ^ 6 * (C_W + C_J) ≤ C_d ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hCd_small 2
        rw [mul_pow, Real.sq_sqrt hCWJ_pos.le] at h1
        linarith only [h1]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hCd2, hL_ge2, hCWJ_pos]
    have hH : TransportHyp z d h S C_W C_J
        (wTrans1 z d z_far r_far h m) (wTrans2 z d z_far r_far h m) (jTarget z d z_far r_far h m) :=
      ⟨hd_pos, hh, hCW1, hCJ1, hsmall, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2.1,
       htr.2.2.2.2.1, htr.2.2.2.2.2.1, htr.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2⟩
    have hcancel : ∀ x, (jTarget z d z_far r_far h m x - 1) * h + 2 * Real.pi * m * pDens z d x =
        2 * Real.pi * m * xiDens z_far r_far x := fun x => by
      dsimp [jTarget]; field_simp [hh.ne']; ring
    have hCxi := xiDens_sq_integral_le hΩ hr_pos hm_sign hzf_ball (fun u => (hMxi u).1)
    have hstep := interior_vortex_one_sided hΩ hCg hCr_pos hCr hH hSΩ hS_cl hball_S hK hKd hm_sign hm
      hgrad hMB_nn hMB hcancel hEmat hEmag hCxi
    dsimp [C_tot]
    linarith only [hstep, hMB_ratio]
  have hp := hone 1 (Or.inl rfl)
  have hm_ := hone (-1) (Or.inr rfl)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hCint_ge : C_tot / (2 * Real.pi) ≤ C_int := le_max_right _ _
  have hCtot_le : C_tot ≤ 2 * Real.pi * C_int := by linarith only [(div_le_iff₀ hpi).mp hCint_ge]
  rw [abs_le]
  constructor <;> nlinarith only [hp, hm_, hCtot_le, Real.pi_pos]

end GeoSampleMI1

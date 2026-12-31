import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.LocalBounds2
import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.PolyApprox

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

/-! ### Shared smooth polar collar construction for `LocalFill` and `ArcGaugeAndCollar` -/

/-- `C^∞` monotone scale-invariant ramp: `0 → 1` on `[a, b]` when `a < b`, and `1 → 0` on `[b, a]` when `b < a`. -/
def unitRamp (a b q : ℝ) : ℝ :=
  if a < b then smoothStep 0 1 ((q - a) / (b - a)) else 1 - smoothStep 0 1 ((q - b) / (a - b))

lemma unitRamp_contDiff {a b : ℝ} (_hne : a ≠ b) : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (unitRamp a b) := by
  unfold unitRamp; split_ifs with h
  · exact (smoothStep_contDiff zero_lt_one).comp ((contDiff_id.sub contDiff_const).div_const _)
  · exact contDiff_const.sub ((smoothStep_contDiff zero_lt_one).comp ((contDiff_id.sub contDiff_const).div_const _))

lemma unitRamp_bounds {a b : ℝ} (_hne : a ≠ b) (q : ℝ) : 0 ≤ unitRamp a b q ∧ unitRamp a b q ≤ 1 := by
  unfold unitRamp; split_ifs with h
  · exact smoothStep_mem_Icc zero_lt_one _
  · obtain ⟨h0, h1⟩ := smoothStep_mem_Icc zero_lt_one ((q - b) / (a - b)); exact ⟨by linarith, by linarith⟩

lemma unitRamp_eq_zero {a b q : ℝ} (hne : a ≠ b)
    (hq : (a < b ∧ q ≤ a) ∨ (b < a ∧ a ≤ q)) : unitRamp a b q = 0 := by
  unfold unitRamp; split_ifs with h
  · have hqa : q ≤ a := hq.elim And.right fun ⟨hba, _⟩ => by linarith
    exact smoothStep_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    have hqa : a ≤ q := hq.elim (fun ⟨hab, _⟩ => by linarith) And.right
    rw [smoothStep_of_ge zero_lt_one ((one_le_div (by linarith)).mpr (by linarith)), sub_self]

lemma unitRamp_eq_one {a b q : ℝ} (hne : a ≠ b)
    (hq : (a < b ∧ b ≤ q) ∨ (b < a ∧ q ≤ b)) : unitRamp a b q = 1 := by
  unfold unitRamp; split_ifs with h
  · have hqb : b ≤ q := hq.elim And.right fun ⟨hba, _⟩ => by linarith
    exact smoothStep_of_ge zero_lt_one ((one_le_div (by linarith)).mpr (by linarith))
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    have hqb : q ≤ b := hq.elim (fun ⟨hab, _⟩ => by linarith) And.right
    rw [smoothStep_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]

lemma exists_smoothStep_deriv_bound :
    ∃ Mst : ℝ, 1 ≤ Mst ∧ ∀ (a b q : ℝ), a ≠ b → |deriv (unitRamp a b) q| ≤ Mst / |b - a| := by
  have hst_cd : ContDiff ℝ 1 (smoothStep 0 1) := (smoothStep_contDiff zero_lt_one).of_le one_le_smTop
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hst_cd.continuous_deriv le_rfl).continuousOn
  let Mst : ℝ := max M0 1
  have hbd0 : ∀ t : ℝ, |deriv (smoothStep 0 1) t| ≤ Mst := fun t => by
    by_cases h0 : t < 0
    · have hev : smoothStep 0 1 =ᶠ[nhds t] fun _ => 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds h0) fun u hu => smoothStep_of_le (le_of_lt hu)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
    · by_cases h1 : 1 < t
      · have hev : smoothStep 0 1 =ᶠ[nhds t] fun _ => 1 :=
          Filter.eventually_of_mem (Ioi_mem_nhds h1) fun u hu => smoothStep_of_ge zero_lt_one (le_of_lt hu)
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
      · have h := hM0 t ⟨le_of_not_gt h0, le_of_not_gt h1⟩
        rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hscale : ∀ (a b q : ℝ), a < b →
      deriv (fun u => smoothStep 0 1 ((u - a) / (b - a))) q = deriv (smoothStep 0 1) ((q - a) / (b - a)) / (b - a) := by
    intro a b q _
    have hlin : HasDerivAt (fun u : ℝ => (u - a) / (b - a)) (1 / (b - a)) q :=
      ((hasDerivAt_id q).sub_const a).div_const (b - a)
    have hs := (hst_cd.differentiable one_ne_zero ((q - a) / (b - a))).hasDerivAt.comp q hlin
    exact hs.deriv.trans (by ring)
  refine ⟨Mst, le_max_right _ _, fun a b q hne => ?_⟩
  unfold unitRamp; split_ifs with h
  · rw [hscale a b q h, abs_div, abs_of_pos (sub_pos.mpr h)]
    exact div_le_div_of_nonneg_right (hbd0 _) (sub_pos.mpr h).le
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    rw [deriv_const_sub, abs_neg, hscale b a q hba, abs_div, abs_of_pos (sub_pos.mpr hba),
      show |b - a| = a - b by rw [abs_of_neg (by linarith)]; ring]
    exact div_le_div_of_nonneg_right (hbd0 _) (sub_pos.mpr hba).le

/-- Complex conjugation reverses the sign of `deg` while preserving `okS`, `core`, `dens s`, and `en s`. -/
def conjField (U : Field) : Field := (fun z => starRingEnd ℂ (U.1 z), fun z => -U.2.1 z, fun z => -U.2.2 z)

lemma conjField_okS {U : Field} (hok : okS U) : okS (conjField U) :=
  ⟨(Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hok.1, hok.2.1.neg, hok.2.2.neg⟩

lemma conjField_cov {U : Field} (hU : Differentiable ℝ U.1) (z : ℂ) :
    covX (conjField U) z = starRingEnd ℂ (covX U z) ∧ covY (conjField U) z = starRingEnd ℂ (covY U z) := by
  constructor
  · unfold covX; dsimp [conjField]
    have h1 : HasDerivAt (fun t : ℝ => U.1 (z + (t : ℂ))) (deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0) 0 := by
      have h := hasDerivAt_line hU z (1 : ℂ); simp only [one_mul] at h; rwa [h.deriv]
    have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (U.1 (z + (t : ℂ))))
        (starRingEnd ℂ (deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1
    rw [hc.deriv]; simp [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  · unfold covY; dsimp [conjField]
    have h1 : HasDerivAt (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0) 0 := by
      have h := hasDerivAt_line hU z Complex.I; rwa [h.deriv]
    have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (U.1 (z + Complex.I * (t : ℂ))))
        (starRingEnd ℂ (deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1
    rw [hc.deriv]; simp [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]

lemma conjField_magB {U : Field} (hA1 : Differentiable ℝ U.2.1) (hA2 : Differentiable ℝ U.2.2) (z : ℂ) :
    magB (conjField U) z = -magB U z := by
  unfold magB dx dy; dsimp [conjField]
  have h1 : HasDerivAt (fun t : ℝ => U.2.2 (z + (t : ℂ))) (deriv (fun t : ℝ => U.2.2 (z + (t : ℂ))) 0) 0 := by
    have h := hasDerivAt_line hA2 z (1 : ℂ); simp only [one_mul] at h; rwa [h.deriv]
  have h2 : HasDerivAt (fun t : ℝ => U.2.1 (z + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => U.2.1 (z + Complex.I * (t : ℂ))) 0) 0 := by
    have h := hasDerivAt_line hA1 z Complex.I; rwa [h.deriv]
  have h1n : HasDerivAt (fun t : ℝ => -U.2.2 (z + (t : ℂ))) (-deriv (fun t : ℝ => U.2.2 (z + (t : ℂ))) 0) 0 := h1.neg
  have h2n : HasDerivAt (fun t : ℝ => -U.2.1 (z + Complex.I * (t : ℂ))) (-deriv (fun t : ℝ => U.2.1 (z + Complex.I * (t : ℂ))) 0) 0 := h2.neg
  rw [h1n.deriv, h2n.deriv]; ring

lemma conjField_dens (s : ℝ) {U : Field} (hok : okS U) (z : ℂ) :
    dens s (conjField U) z = dens s U z := by
  obtain ⟨hx, hy⟩ := conjField_cov (hok.1.differentiable smTop_ne_zero) z
  have hB := conjField_magB (hok.2.1.differentiable smTop_ne_zero) (hok.2.2.differentiable smTop_ne_zero) z
  unfold dens; rw [hx, hy, hB]; dsimp [conjField]; simp

lemma conjField_core {U : Field} (hok : okS U) (hc : core U) : core (conjField U) := by
  obtain ⟨R, hR, h⟩ := hc
  refine ⟨R, hR, fun z hz => ?_⟩
  obtain ⟨hn, hx, hy, hB⟩ := h z hz
  obtain ⟨cx, cy⟩ := conjField_cov (hok.1.differentiable smTop_ne_zero) z
  exact ⟨by dsimp [conjField]; rw [Complex.norm_conj, hn],
         by rw [cx, hx, map_zero], by rw [cy, hy, map_zero],
         by rw [conjField_magB (hok.2.1.differentiable smTop_ne_zero) (hok.2.2.differentiable smTop_ne_zero) z, hB, neg_zero]⟩

/-- Tangential component `A_τ(w)` of `W.2` around `x`. -/
def tangA (x : ℂ) (W : Field) (w : ℂ) : ℝ :=
  (-W.2.1 w * (w - x).im + W.2.2 w * (w - x).re) / ‖w - x‖

/-- Radial component `A_r(w)` of `W.2` around `x`. -/
def radA (x : ℂ) (W : Field) (w : ℂ) : ℝ :=
  (W.2.1 w * (w - x).re + W.2.2 w * (w - x).im) / ‖w - x‖

/-- Radial projection onto the circle `∂B_r(x)`. -/
def circleProj (x : ℂ) (r : ℝ) (w : ℂ) : ℂ :=
  x + (r : ℂ) * (w - x) / (‖w - x‖ : ℂ)

/-- Frozen radial extension of `W` from `∂B_r(x)` with zero radial gauge component. -/
def radialExt (x : ℂ) (r : ℝ) (W : Field) : Field :=
  (fun w => W.1 (circleProj x r w),
   fun w => -(tangA x W (circleProj x r w) * r / ‖w - x‖) * ((w - x).im / ‖w - x‖),
   fun w => (tangA x W (circleProj x r w) * r / ‖w - x‖) * ((w - x).re / ‖w - x‖))

/-- Smooth polar collar field interpolating between `(c₀, 0, 0)` (at `r₀`), `radialExt x r W`
    (on `[r₁, r₂]` or `[r₂, r₁]`), and `W` (at `r₂`). -/
def collarField (x : ℂ) (r r₀ r₁ : ℝ) (c₀ : ℂ) (W : Field) : Field :=
  let cut := fun w : ℂ => if dist w x ≤ 1 / 2 then (0 : ℝ) else 1
  let η₁ := fun w : ℂ => unitRamp r₀ r₁ (dist w x)
  let η₂ := fun w : ℂ => unitRamp r₁ r (dist w x)
  let Wr := radialExt x r W
  (fun w => if dist w x ≤ 1 / 2 then c₀ else
      ((1 - η₁ w : ℝ) : ℂ) * c₀ + (η₁ w : ℂ) * (((1 - η₂ w : ℝ) : ℂ) * Wr.1 w + (η₂ w : ℂ) * W.1 w),
   fun w => cut w * (η₁ w * ((1 - η₂ w) * Wr.2.1 w + η₂ w * W.2.1 w)),
   fun w => cut w * (η₁ w * ((1 - η₂ w) * Wr.2.2 w + η₂ w * W.2.2 w)))

lemma norm_sub_contDiffOn (x : ℂ) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun w : ℂ => dist w x) {w | t < dist w x} := by
  intro w hw
  have hlt : 0 < ‖w - x‖ := lt_trans ht (by simpa [dist_eq_norm] using hw)
  have hns : 0 < (w - x).re ^ 2 + (w - x).im ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]; positivity
  have h1 : ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => Real.sqrt ((z - x).re ^ 2 + (z - x).im ^ 2)) w :=
    ((Real.contDiffAt_sqrt hns.ne').of_le le_top).comp w
      ((((Complex.reCLM.contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)).pow 2).add
        (((Complex.imCLM.contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)).pow 2)).contDiffAt
  have heq : (fun z : ℂ => Real.sqrt ((z - x).re ^ 2 + (z - x).im ^ 2)) = fun z => dist z x :=
    funext fun z => by rw [dist_eq_norm, sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
  rw [heq] at h1; exact h1.contDiffWithinAt

lemma radialExt_contDiffOn {x : ℂ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {W : Field}
    (hW1 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {w | t < dist w x})
    (hW2 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 {w | t < dist w x})
    (hW3 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 {w | t < dist w x})
    (htr : t < r) :
    ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (radialExt x r W).1 {w | t < dist w x} ∧
    ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (radialExt x r W).2.1 {w | t < dist w x} ∧
    ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (radialExt x r W).2.2 {w | t < dist w x} := by
  have hS_open : IsOpen {w : ℂ | t < dist w x} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hq_cd := norm_sub_contDiffOn x ht
  have hne : ∀ w ∈ {w : ℂ | t < dist w x}, ‖w - x‖ ≠ 0 := fun w hw =>
    (lt_trans ht (by simpa [dist_eq_norm] using hw)).ne'
  have hq_cd' : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun w : ℂ => ‖w - x‖) {w | t < dist w x} :=
    hq_cd.congr fun w _ => (dist_eq_norm w x).symm
  have hcp_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (circleProj x r) {w | t < dist w x} := by
    have heq : circleProj x r = fun w => x + (r * ‖w - x‖⁻¹) • (w - x) := by
      funext w; unfold circleProj; rw [Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]; ring
    rw [heq]
    exact contDiffOn_const.add ((contDiffOn_const.mul (hq_cd'.inv hne)).smul (contDiff_id.sub contDiff_const).contDiffOn)
  have hcp_mem : MapsTo (circleProj x r) {w | t < dist w x} {w | t < dist w x} := fun w hw => by
    change t < dist (circleProj x r w) x
    unfold circleProj; rw [dist_eq_norm, add_sub_cancel_left, norm_div, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (norm_nonneg _),
      mul_div_cancel_right₀ _ (hne w hw)]
    exact htr
  have htang_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (tangA x W) {w | t < dist w x} :=
    (((hW2.neg.mul ((Complex.imCLM.contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)).contDiffOn).add
      (hW3.mul ((Complex.reCLM.contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)).contDiffOn)).div hq_cd' hne)
  have hfac_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ))
      (fun w => tangA x W (circleProj x r w) * r / ‖w - x‖) {w | t < dist w x} :=
    ((htang_cd.comp hcp_cd hcp_mem).mul contDiffOn_const).div hq_cd' hne
  refine ⟨hW1.comp hcp_cd hcp_mem,
    hfac_cd.neg.mul (((Complex.imCLM.contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)).contDiffOn.div hq_cd' hne),
    hfac_cd.mul (((Complex.reCLM.contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)).contDiffOn.div hq_cd' hne)⟩

lemma collarField_okS_inward {x : ℂ} {r r₀ r₁ t : ℝ} {c₀ : ℂ} {W : Field}
    (ht : 1 / 2 ≤ t) (htr0 : t < r₀) (hr01 : r₀ < r₁) (hr1r : r₁ < r)
    (hW1 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {w | t < dist w x})
    (hW2 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 {w | t < dist w x})
    (hW3 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 {w | t < dist w x}) :
    okS (collarField x r r₀ r₁ c₀ W) := by
  have ht_pos : 0 < t := by linarith
  have hS_open : IsOpen {w : ℂ | t < dist w x} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hR_cd := radialExt_contDiffOn (by linarith) ht_pos hW1 hW2 hW3 (by linarith)
  have hq_cd := norm_sub_contDiffOn x ht_pos
  have hη₁_cd := (unitRamp_contDiff hr01.ne).comp_contDiffOn hq_cd
  have hη₂_cd := (unitRamp_contDiff hr1r.ne).comp_contDiffOn hq_cd
  have hcd_on : ∀ w : ℂ,
      ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ)) (collarField x r r₀ r₁ c₀ W).1 w ∧
      ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ)) (collarField x r r₀ r₁ c₀ W).2.1 w ∧
      ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ)) (collarField x r r₀ r₁ c₀ W).2.2 w := by
    intro w
    by_cases hw : dist w x < r₀
    · have hopen : ∀ᶠ z : ℂ in nhds w, dist z x < r₀ := (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hw
      have h1 : (collarField x r r₀ r₁ c₀ W).1 =ᶠ[nhds w] fun _ => c₀ := hopen.mono fun z hz => by
        dsimp [collarField]; split_ifs with h
        · rfl
        · rw [unitRamp_eq_zero hr01.ne (Or.inl ⟨hr01, hz.le⟩)]; simp
      have h2 : (collarField x r r₀ r₁ c₀ W).2.1 =ᶠ[nhds w] fun _ => 0 := hopen.mono fun z hz => by
        dsimp [collarField]; rw [unitRamp_eq_zero hr01.ne (Or.inl ⟨hr01, hz.le⟩)]; simp
      have h3 : (collarField x r r₀ r₁ c₀ W).2.2 =ᶠ[nhds w] fun _ => 0 := hopen.mono fun z hz => by
        dsimp [collarField]; rw [unitRamp_eq_zero hr01.ne (Or.inl ⟨hr01, hz.le⟩)]; simp
      exact ⟨contDiffAt_const.congr_of_eventuallyEq h1,
             contDiffAt_const.congr_of_eventuallyEq h2,
             contDiffAt_const.congr_of_eventuallyEq h3⟩
    · have htw : t < dist w x := lt_of_lt_of_le htr0 (le_of_not_gt hw)
      have hmem := hS_open.mem_nhds htw
      have h1 : (collarField x r r₀ r₁ c₀ W).1 =ᶠ[nhds w] fun z =>
          ((1 - unitRamp r₀ r₁ (dist z x) : ℝ) : ℂ) * c₀ +
          (unitRamp r₀ r₁ (dist z x) : ℂ) * (((1 - unitRamp r₁ r (dist z x) : ℝ) : ℂ) * (radialExt x r W).1 z +
            (unitRamp r₁ r (dist z x) : ℂ) * W.1 z) := Filter.eventually_of_mem hmem fun z hz => by
        dsimp [collarField]; rw [ite_eq_right (by change t < dist z x at hz; linarith)]
      have h2 : (collarField x r r₀ r₁ c₀ W).2.1 =ᶠ[nhds w] fun z =>
          unitRamp r₀ r₁ (dist z x) * ((1 - unitRamp r₁ r (dist z x)) * (radialExt x r W).2.1 z +
            unitRamp r₁ r (dist z x) * W.2.1 z) := Filter.eventually_of_mem hmem fun z hz => by
        dsimp [collarField]; rw [ite_eq_right (by change t < dist z x at hz; linarith), one_mul]
      have h3 : (collarField x r r₀ r₁ c₀ W).2.2 =ᶠ[nhds w] fun z =>
          unitRamp r₀ r₁ (dist z x) * ((1 - unitRamp r₁ r (dist z x)) * (radialExt x r W).2.2 z +
            unitRamp r₁ r (dist z x) * W.2.2 z) := Filter.eventually_of_mem hmem fun z hz => by
        dsimp [collarField]; rw [ite_eq_right (by change t < dist z x at hz; linarith), one_mul]
      have hc1 : ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z =>
          ((1 - unitRamp r₀ r₁ (dist z x) : ℝ) : ℂ) * c₀ +
          (unitRamp r₀ r₁ (dist z x) : ℂ) * (((1 - unitRamp r₁ r (dist z x) : ℝ) : ℂ) * (radialExt x r W).1 z +
            (unitRamp r₁ r (dist z x) : ℂ) * W.1 z)) w :=
        (((((Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn (contDiffOn_const.sub hη₁_cd)).mul contDiffOn_const).add
          (((Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn hη₁_cd).mul
            ((((Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn (contDiffOn_const.sub hη₂_cd)).mul hR_cd.1).add
              (((Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn hη₂_cd).mul hW1))))).contDiffAt hmem
      have hc2 : ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z =>
          unitRamp r₀ r₁ (dist z x) * ((1 - unitRamp r₁ r (dist z x)) * (radialExt x r W).2.1 z +
            unitRamp r₁ r (dist z x) * W.2.1 z)) w :=
        (hη₁_cd.mul (((contDiffOn_const.sub hη₂_cd).mul hR_cd.2.1).add (hη₂_cd.mul hW2))).contDiffAt hmem
      have hc3 : ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z =>
          unitRamp r₀ r₁ (dist z x) * ((1 - unitRamp r₁ r (dist z x)) * (radialExt x r W).2.2 z +
            unitRamp r₁ r (dist z x) * W.2.2 z)) w :=
        (hη₁_cd.mul (((contDiffOn_const.sub hη₂_cd).mul hR_cd.2.2).add (hη₂_cd.mul hW3))).contDiffAt hmem
      exact ⟨hc1.congr_of_eventuallyEq h1, hc2.congr_of_eventuallyEq h2, hc3.congr_of_eventuallyEq h3⟩
  exact ⟨contDiff_iff_contDiffAt.mpr fun w => (hcd_on w).1,
         contDiff_iff_contDiffAt.mpr fun w => (hcd_on w).2.1,
         contDiff_iff_contDiffAt.mpr fun w => (hcd_on w).2.2⟩

lemma collarField_okS_outward {x : ℂ} {r r₁ r₀ t : ℝ} {c₀ : ℂ} {W : Field}
    (ht : 1 / 2 ≤ t) (htr : t < r) (hrr1 : r < r₁) (hr10 : r₁ < r₀)
    (hW1 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {w | t < dist w x})
    (hW2 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 {w | t < dist w x})
    (hW3 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 {w | t < dist w x}) :
    ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (collarField x r r₀ r₁ c₀ W).1 {w | t < dist w x} ∧
    ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (collarField x r r₀ r₁ c₀ W).2.1 {w | t < dist w x} ∧
    ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (collarField x r r₀ r₁ c₀ W).2.2 {w | t < dist w x} := by
  have ht_pos : 0 < t := by linarith
  have hR_cd := radialExt_contDiffOn (by linarith) ht_pos hW1 hW2 hW3 htr
  have hq_cd := norm_sub_contDiffOn x ht_pos
  have hη₁_cd := (unitRamp_contDiff hr10.ne.symm).comp_contDiffOn hq_cd
  have hη₂_cd := (unitRamp_contDiff hrr1.ne.symm).comp_contDiffOn hq_cd
  have h1 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z =>
      ((1 - unitRamp r₀ r₁ (dist z x) : ℝ) : ℂ) * c₀ +
      (unitRamp r₀ r₁ (dist z x) : ℂ) * (((1 - unitRamp r₁ r (dist z x) : ℝ) : ℂ) * (radialExt x r W).1 z +
        (unitRamp r₁ r (dist z x) : ℂ) * W.1 z)) {w | t < dist w x} :=
    (((Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn (contDiffOn_const.sub hη₁_cd)).mul contDiffOn_const).add
      (((Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn hη₁_cd).mul
        ((((Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn (contDiffOn_const.sub hη₂_cd)).mul hR_cd.1).add
          (((Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn hη₂_cd).mul hW1)))
  have h2 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ))
      (fun z => unitRamp r₀ r₁ (dist z x) * ((1 - unitRamp r₁ r (dist z x)) * (radialExt x r W).2.1 z +
        unitRamp r₁ r (dist z x) * W.2.1 z)) {w | t < dist w x} :=
    hη₁_cd.mul (((contDiffOn_const.sub hη₂_cd).mul hR_cd.2.1).add (hη₂_cd.mul hW2))
  have h3 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ))
      (fun z => unitRamp r₀ r₁ (dist z x) * ((1 - unitRamp r₁ r (dist z x)) * (radialExt x r W).2.2 z +
        unitRamp r₁ r (dist z x) * W.2.2 z)) {w | t < dist w x} :=
    hη₁_cd.mul (((contDiffOn_const.sub hη₂_cd).mul hR_cd.2.2).add (hη₂_cd.mul hW3))
  exact ⟨h1.congr fun z hz => by dsimp [collarField]; rw [ite_eq_right (by change t < dist z x at hz; linarith)],
         h2.congr fun z hz => by dsimp [collarField]; rw [ite_eq_right (by change t < dist z x at hz; linarith), one_mul],
         h3.congr fun z hz => by dsimp [collarField]; rw [ite_eq_right (by change t < dist z x at hz; linarith), one_mul]⟩

private lemma norm_sub_diffAt {x zb : ℂ} (hne : zb ≠ x) :
    DifferentiableAt ℝ (fun z : ℂ => ‖z - x‖) zb := by
  have hq : 0 < ‖zb - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hre : DifferentiableAt ℝ (fun z : ℂ => (z - x).re) zb :=
    Complex.reCLM.differentiableAt.comp zb ((differentiableAt_id (𝕜 := ℝ)).sub_const x)
  have him : DifferentiableAt ℝ (fun z : ℂ => (z - x).im) zb :=
    Complex.imCLM.differentiableAt.comp zb ((differentiableAt_id (𝕜 := ℝ)).sub_const x)
  have hsum : DifferentiableAt ℝ (fun z : ℂ => (z - x).re * (z - x).re + (z - x).im * (z - x).im) zb :=
    (hre.mul hre).add (him.mul him)
  have hns : (zb - x).re * (zb - x).re + (zb - x).im * (zb - x).im ≠ 0 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; positivity
  have hsqrt : DifferentiableAt ℝ (fun z : ℂ => Real.sqrt ((z - x).re * (z - x).re + (z - x).im * (z - x).im)) zb :=
    (Real.hasDerivAt_sqrt hns).differentiableAt.comp zb hsum
  have heq : (fun z : ℂ => Real.sqrt ((z - x).re * (z - x).re + (z - x).im * (z - x).im)) = fun z => ‖z - x‖ :=
    funext fun z => by rw [← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
  rwa [heq] at hsqrt

private lemma tangA_diffAt {x zb : ℂ} {W : Field} (hne : zb ≠ x)
    (hW2 : DifferentiableAt ℝ W.2.1 zb) (hW3 : DifferentiableAt ℝ W.2.2 zb) :
    DifferentiableAt ℝ (tangA x W) zb := by
  have hq : 0 < ‖zb - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hre : DifferentiableAt ℝ (fun z : ℂ => (z - x).re) zb :=
    Complex.reCLM.differentiableAt.comp zb ((differentiableAt_id (𝕜 := ℝ)).sub_const x)
  have him : DifferentiableAt ℝ (fun z : ℂ => (z - x).im) zb :=
    Complex.imCLM.differentiableAt.comp zb ((differentiableAt_id (𝕜 := ℝ)).sub_const x)
  have hnum : DifferentiableAt ℝ (fun z : ℂ => -W.2.1 z * (z - x).im + W.2.2 z * (z - x).re) zb :=
    (hW2.neg.mul him).add (hW3.mul hre)
  have hinv : DifferentiableAt ℝ (fun z : ℂ => ‖z - x‖⁻¹) zb := (norm_sub_diffAt hne).inv hq.ne'
  have hprod : DifferentiableAt ℝ (fun z : ℂ => (-W.2.1 z * (z - x).im + W.2.2 z * (z - x).re) * ‖z - x‖⁻¹) zb :=
    hnum.mul hinv
  have heq : tangA x W = fun z : ℂ => (-W.2.1 z * (z - x).im + W.2.2 z * (z - x).re) * ‖z - x‖⁻¹ :=
    funext fun z => by unfold tangA; exact div_eq_mul_inv _ _
  rwa [heq]

private lemma dist_line_hasDerivAt {x w d : ℂ} {q θ : ℝ} (hq_pos : 0 < q)
    (hw_re : (w - x).re = q * Real.cos θ) (hw_im : (w - x).im = q * Real.sin θ) :
    HasDerivAt (fun t : ℝ => dist (w + d * (t : ℂ)) x) (d.re * Real.cos θ + d.im * Real.sin θ) 0 := by
  have hns : (w - x).re * (w - x).re + (w - x).im * (w - x).im = q ^ 2 := by
    rw [hw_re, hw_im]
    linear_combination q ^ 2 * Real.cos_sq_add_sin_sq θ
  have hlin1 : HasDerivAt (fun t : ℝ => (w - x).re + d.re * t) d.re 0 :=
    ((hasDerivAt_const (0 : ℝ) (w - x).re).add ((hasDerivAt_const (0 : ℝ) d.re).mul (hasDerivAt_id' 0))).congr_deriv (by ring)
  have hlin2 : HasDerivAt (fun t : ℝ => (w - x).im + d.im * t) d.im 0 :=
    ((hasDerivAt_const (0 : ℝ) (w - x).im).add ((hasDerivAt_const (0 : ℝ) d.im).mul (hasDerivAt_id' 0))).congr_deriv (by ring)
  have hsum : HasDerivAt (fun t : ℝ => ((w - x).re + d.re * t) * ((w - x).re + d.re * t) +
      ((w - x).im + d.im * t) * ((w - x).im + d.im * t))
      (d.re * (w - x).re + (w - x).re * d.re + (d.im * (w - x).im + (w - x).im * d.im)) 0 := by
    have h1 := ((hlin1.mul hlin1).add (hlin2.mul hlin2)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by rfl)
    exact h1.congr_deriv (by ring)
  have hne0 : ((w - x).re + d.re * 0) * ((w - x).re + d.re * 0) +
      ((w - x).im + d.im * 0) * ((w - x).im + d.im * 0) ≠ 0 := by
    rw [mul_zero, add_zero, mul_zero, add_zero, hns]; exact (sq_pos_of_pos hq_pos).ne'
  have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (((w - x).re + d.re * t) * ((w - x).re + d.re * t) +
      ((w - x).im + d.im * t) * ((w - x).im + d.im * t)))
      (d.re * Real.cos θ + d.im * Real.sin θ) 0 := by
    refine (hsum.sqrt hne0).congr_deriv ?_
    rw [mul_zero, add_zero, mul_zero, add_zero, hns, Real.sqrt_sq hq_pos.le, hw_re, hw_im]
    field_simp [hq_pos.ne']; ring
  have heq : (fun t : ℝ => Real.sqrt (((w - x).re + d.re * t) * ((w - x).re + d.re * t) +
      ((w - x).im + d.im * t) * ((w - x).im + d.im * t))) =
      fun t : ℝ => dist (w + d * (t : ℂ)) x := funext fun t => by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    have hr : (w + d * (t : ℂ) - x).re = (w - x).re + d.re * t := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
    have hi : (w + d * (t : ℂ) - x).im = (w - x).im + d.im * t := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]; ring
    rw [hr, hi]
  rwa [heq] at hsq

private lemma circleProj_line_hasDerivAt {x w d : ℂ} {r q θ : ℝ} (hq_pos : 0 < q)
    (hw_d : dist w x = q) (hw_re : (w - x).re = q * Real.cos θ) (hw_im : (w - x).im = q * Real.sin θ) :
    HasDerivAt (fun t : ℝ => circleProj x r (w + d * (t : ℂ)))
      (((r / q) * (-d.re * Real.sin θ + d.im * Real.cos θ) : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) 0 := by
  let u : ℝ → ℝ := fun t => (w - x).re + d.re * t
  let v : ℝ → ℝ := fun t => (w - x).im + d.im * t
  let n : ℝ → ℝ := fun t => dist (w + d * (t : ℂ)) x
  have hu : HasDerivAt u d.re 0 :=
    ((hasDerivAt_const (0 : ℝ) (w - x).re).add ((hasDerivAt_const (0 : ℝ) d.re).mul (hasDerivAt_id' 0))).congr_deriv (by ring)
  have hv : HasDerivAt v d.im 0 :=
    ((hasDerivAt_const (0 : ℝ) (w - x).im).add ((hasDerivAt_const (0 : ℝ) d.im).mul (hasDerivAt_id' 0))).congr_deriv (by ring)
  have hn : HasDerivAt n (d.re * Real.cos θ + d.im * Real.sin θ) 0 := dist_line_hasDerivAt hq_pos hw_re hw_im
  have hn0 : n 0 = q := by dsimp [n]; rw [mul_zero, add_zero]; exact hw_d
  have hcp_re : HasDerivAt (fun t => r * (u t / n t)) (r / q * (-d.re * Real.sin θ + d.im * Real.cos θ) * (-Real.sin θ)) 0 := by
    refine ((hu.div hn (by rw [hn0]; exact hq_pos.ne')).const_mul r).congr_deriv ?_
    rw [hn0]; dsimp only [u]; rw [mul_zero, add_zero, hw_re]
    field_simp [hq_pos.ne']
    linear_combination -r * d.re * Real.sin_sq_add_cos_sq θ
  have hcp_im : HasDerivAt (fun t => r * (v t / n t)) (r / q * (-d.re * Real.sin θ + d.im * Real.cos θ) * Real.cos θ) 0 := by
    refine ((hv.div hn (by rw [hn0]; exact hq_pos.ne')).const_mul r).congr_deriv ?_
    rw [hn0]; dsimp only [v]; rw [mul_zero, add_zero, hw_im]
    field_simp [hq_pos.ne']
    linear_combination -r * d.im * Real.sin_sq_add_cos_sq θ
  have hre_c : HasDerivAt (fun t : ℝ => x + ((r * (u t / n t) : ℝ) : ℂ))
      (((r / q * (-d.re * Real.sin θ + d.im * Real.cos θ) * (-Real.sin θ) : ℝ) : ℂ)) 0 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hcp_re).const_add x
  have him_c : HasDerivAt (fun t : ℝ => ((r * (v t / n t) : ℝ) : ℂ) * Complex.I)
      (((r / q * (-d.re * Real.sin θ + d.im * Real.cos θ) * Real.cos θ : ℝ) : ℂ) * Complex.I) 0 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hcp_im).mul_const Complex.I
  have hsum := hre_c.add him_c
  have heq : (fun t : ℝ => x + ((r * (u t / n t) : ℝ) : ℂ) + ((r * (v t / n t) : ℝ) : ℂ) * Complex.I) =
      fun t : ℝ => circleProj x r (w + d * (t : ℂ)) := funext fun t => by
    unfold circleProj; dsimp only [n]; rw [dist_eq_norm]
    have hre_t : (w + d * (t : ℂ) - x).re = u t := by
      dsimp only [u]; simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
    have him_t : (w + d * (t : ℂ) - x).im = v t := by
      dsimp only [v]; simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]; ring
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.div_ofReal_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hre_t]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.div_ofReal_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, him_t]; ring
  rw [← heq]
  refine hsum.congr_deriv ?_
  rw [Complex.real_smul]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, zero_sub,
      mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_im]; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
      mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_re]

private lemma collar_polar_geom {x : ℂ} {r r₀ r₁ q θ : ℝ} {c₀ : ℂ} {W : Field}
    (hr : 1 < r) (hq : r / 2 ≤ q) (hne : r₀ ≠ r₁) (hη₂_0 : ∀ᶠ u : ℝ in nhds q, unitRamp r₁ r u = 0) :
    let w := x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let zb := x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let dη := deriv (unitRamp r₀ r₁) q
    let V := collarField x r r₀ r₁ c₀ W
    (w - x).re = q * Real.cos θ ∧
    (w - x).im = q * Real.sin θ ∧
    ‖w - x‖ = q ∧
    dist w x = q ∧
    circleProj x r w = zb ∧
    (∀ᶠ z : ℂ in nhds w, V.1 z = ((1 - unitRamp r₀ r₁ (dist z x) : ℝ) : ℂ) * c₀ +
        (unitRamp r₀ r₁ (dist z x) : ℂ) * W.1 (circleProj x r z)) ∧
    (∀ᶠ z : ℂ in nhds w, V.2.1 z = -unitRamp r₀ r₁ (dist z x) * tangA x W (circleProj x r z) * r * (z - x).im / ‖z - x‖ ^ 2) ∧
    (∀ᶠ z : ℂ in nhds w, V.2.2 z = unitRamp r₀ r₁ (dist z x) * tangA x W (circleProj x r z) * r * (z - x).re / ‖z - x‖ ^ 2) ∧
    (∀ d : ℂ, HasDerivAt (fun t : ℝ => dist (w + d * (t : ℂ)) x) (d.re * Real.cos θ + d.im * Real.sin θ) 0) ∧
    (∀ d : ℂ, HasDerivAt (fun t : ℝ => unitRamp r₀ r₁ (dist (w + d * (t : ℂ)) x))
      (dη * (d.re * Real.cos θ + d.im * Real.sin θ)) 0) ∧
    (∀ d : ℂ, HasDerivAt (fun t : ℝ => circleProj x r (w + d * (t : ℂ)))
      (((r / q) * (-d.re * Real.sin θ + d.im * Real.cos θ) : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) 0) := by
  intro w zb dη V
  have hq_gt : 1 / 2 < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hsub : w - x = (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by dsimp [w]; ring
  have hw_re : (w - x).re = q * Real.cos θ := by
    rw [hsub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hw_im : (w - x).im = q * Real.sin θ := by
    rw [hsub, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  have hw_nm : ‖w - x‖ = q := by
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_pos.le, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_d : dist w x = q := by rw [dist_eq_norm, hw_nm]
  have hcp_w : circleProj x r w = zb := by
    unfold circleProj
    rw [hw_nm, hsub]; dsimp [zb]
    field_simp [Complex.ofReal_ne_zero.mpr hq_pos.ne']
  have hη_ev : ∀ᶠ z : ℂ in nhds w, 1 / 2 < dist z x ∧ unitRamp r₁ r (dist z x) = 0 := by
    have h1 : ∀ᶠ z : ℂ in nhds w, 1 / 2 < dist z x :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds (show 1 / 2 < dist w x by rwa [hw_d])
    have hc_d : ContinuousAt (fun z : ℂ => dist z x) w := (continuous_id.dist continuous_const).continuousAt
    have h2 : ∀ᶠ z : ℂ in nhds w, unitRamp r₁ r (dist z x) = 0 :=
      hc_d.eventually (show ∀ᶠ u : ℝ in nhds (dist w x), unitRamp r₁ r u = 0 by rwa [hw_d])
    exact h1.and h2
  have hV1 : ∀ᶠ z : ℂ in nhds w, V.1 z = ((1 - unitRamp r₀ r₁ (dist z x) : ℝ) : ℂ) * c₀ +
      (unitRamp r₀ r₁ (dist z x) : ℂ) * W.1 (circleProj x r z) :=
    hη_ev.mono fun z ⟨h1, h2⟩ => by dsimp [V, collarField, radialExt]; rw [ite_eq_right (not_le_of_gt h1), h2]; simp
  have hV2 : ∀ᶠ z : ℂ in nhds w, V.2.1 z = -unitRamp r₀ r₁ (dist z x) * tangA x W (circleProj x r z) * r * (z - x).im / ‖z - x‖ ^ 2 :=
    hη_ev.mono fun z ⟨h1, h2⟩ => by dsimp [V, collarField, radialExt]; rw [ite_eq_right (not_le_of_gt h1), h2]; ring
  have hV3 : ∀ᶠ z : ℂ in nhds w, V.2.2 z = unitRamp r₀ r₁ (dist z x) * tangA x W (circleProj x r z) * r * (z - x).re / ‖z - x‖ ^ 2 :=
    hη_ev.mono fun z ⟨h1, h2⟩ => by dsimp [V, collarField, radialExt]; rw [ite_eq_right (not_le_of_gt h1), h2]; ring
  have hdist_d : ∀ d : ℂ, HasDerivAt (fun t : ℝ => dist (w + d * (t : ℂ)) x) (d.re * Real.cos θ + d.im * Real.sin θ) 0 :=
    fun _ => dist_line_hasDerivAt hq_pos hw_re hw_im
  have hη_d : ∀ d : ℂ, HasDerivAt (fun t : ℝ => unitRamp r₀ r₁ (dist (w + d * (t : ℂ)) x))
      (dη * (d.re * Real.cos θ + d.im * Real.sin θ)) 0 := fun d => by
    have hd_u : HasDerivAt (unitRamp r₀ r₁) dη q :=
      ((unitRamp_contDiff hne).differentiable smTop_ne_zero q).hasDerivAt
    have h1 : HasDerivAt (unitRamp r₀ r₁) dη (dist (w + d * ((0 : ℝ) : ℂ)) x) := by
      rw [Complex.ofReal_zero, mul_zero, add_zero, hw_d]; exact hd_u
    exact HasDerivAt.comp (0 : ℝ) h1 (hdist_d d)
  have hcp_d : ∀ d : ℂ, HasDerivAt (fun t : ℝ => circleProj x r (w + d * (t : ℂ)))
      (((r / q) * (-d.re * Real.sin θ + d.im * Real.cos θ) : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) 0 :=
    fun _ => circleProj_line_hasDerivAt hq_pos hw_d hw_re hw_im
  exact ⟨hw_re, hw_im, hw_nm, hw_d, hcp_w, hV1, hV2, hV3, hdist_d, hη_d, hcp_d⟩

private lemma collar_main_magB {x w zb : ℂ} {r r₀ r₁ q θ dη aτ : ℝ} {W V : Field}
    (hq_pos : 0 < q) (hw_d : dist w x = q) (hw_re : (w - x).re = q * Real.cos θ)
    (hw_im : (w - x).im = q * Real.sin θ) (hcp_w : circleProj x r w = zb)
    (haτ : aτ = tangA x W zb)
    (hV2 : ∀ᶠ z : ℂ in nhds w, V.2.1 z = -unitRamp r₀ r₁ (dist z x) * tangA x W (circleProj x r z) * r * (z - x).im / ‖z - x‖ ^ 2)
    (hV3 : ∀ᶠ z : ℂ in nhds w, V.2.2 z = unitRamp r₀ r₁ (dist z x) * tangA x W (circleProj x r z) * r * (z - x).re / ‖z - x‖ ^ 2)
    (hdist_d : ∀ d : ℂ, HasDerivAt (fun t : ℝ => dist (w + d * (t : ℂ)) x) (d.re * Real.cos θ + d.im * Real.sin θ) 0)
    (hη_d : ∀ d : ℂ, HasDerivAt (fun t : ℝ => unitRamp r₀ r₁ (dist (w + d * (t : ℂ)) x))
      (dη * (d.re * Real.cos θ + d.im * Real.sin θ)) 0)
    (hcp_d : ∀ d : ℂ, HasDerivAt (fun t : ℝ => circleProj x r (w + d * (t : ℂ)))
      (((r / q) * (-d.re * Real.sin θ + d.im * Real.cos θ) : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) 0)
    (htang_d : DifferentiableAt ℝ (tangA x W) zb) :
    magB V w = dη * (r / q) * aτ := by
  let α : ℂ → ℝ := fun z => tangA x W (circleProj x r z)
  let α' : ℝ := fderiv ℝ (tangA x W) zb (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))
  have hα_d : ∀ d : ℂ, HasDerivAt (fun t : ℝ => α (w + d * (t : ℂ)))
      ((r / q) * (-d.re * Real.sin θ + d.im * Real.cos θ) * α') 0 := fun d => by
    have h0 : circleProj x r (w + d * ((0 : ℝ) : ℂ)) = zb := by
      rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hcp_w
    have hft : HasFDerivAt (tangA x W) (fderiv ℝ (tangA x W) zb) (circleProj x r (w + d * ((0 : ℝ) : ℂ))) := by
      rw [h0]; exact htang_d.hasFDerivAt
    refine (hft.comp_hasDerivAt 0 (hcp_d d)).congr_deriv ?_
    rw [map_smul, smul_eq_mul]
  unfold magB
  have hdx2 : dx V.2.2 w =
      dη * (r / q) * aτ * Real.cos θ ^ 2 +
      unitRamp r₀ r₁ q * (-(r / q) * Real.sin θ * Real.cos θ * α') * (r / q) +
      unitRamp r₀ r₁ q * aτ * (r / q ^ 2) * (Real.sin θ ^ 2 - Real.cos θ ^ 2) := by
    unfold dx
    have hc0 : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := by fun_prop
    have hev : (fun t : ℝ => V.2.2 (w + (t : ℂ))) =ᶠ[nhds 0]
        fun t => unitRamp r₀ r₁ (dist (w + (t : ℂ)) x) * α (w + (t : ℂ)) * r * ((w - x).re + t) / (dist (w + (t : ℂ)) x) ^ 2 :=
      (hc0.eventually (show ∀ᶠ z : ℂ in nhds (w + ((0 : ℝ) : ℂ)),
        V.2.2 z = unitRamp r₀ r₁ (dist z x) * tangA x W (circleProj x r z) * r * (z - x).re / ‖z - x‖ ^ 2 by simpa using hV3)).mono fun t ht => by
        dsimp only; rw [ht, ← dist_eq_norm]; simp [α, Complex.add_re]; ring
    have h1 : HasDerivAt (fun t : ℝ => unitRamp r₀ r₁ (dist (w + (t : ℂ)) x)) (dη * Real.cos θ) 0 := by
      have h := hη_d 1; simp only [one_mul, Complex.one_re, Complex.one_im, zero_mul, add_zero] at h; exact h
    have h2 : HasDerivAt (fun t : ℝ => α (w + (t : ℂ))) (-(r / q) * Real.sin θ * α') 0 := by
      have h := hα_d 1; simp only [one_mul, Complex.one_re, Complex.one_im, zero_mul, add_zero] at h
      exact h.congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => dist (w + (t : ℂ)) x) (Real.cos θ) 0 := by
      have h := hdist_d 1; simp only [one_mul, Complex.one_re, Complex.one_im, zero_mul, add_zero] at h; exact h
    have hre_d : HasDerivAt (fun t : ℝ => (w - x).re + t) 1 0 := (hasDerivAt_id 0).const_add (w - x).re
    have hprod := (((h1.mul h2).mul_const r).mul hre_d).div (h3.pow 2) (by simpa [hw_d] using (sq_pos_of_pos hq_pos).ne')
    rw [(hprod.congr_of_eventuallyEq hev).deriv]
    simp only [Pi.mul_apply, Pi.pow_apply, Complex.ofReal_zero, add_zero, hw_d, hw_re, hcp_w, α, ← haτ]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp [hq_pos.ne']
    have hsc' : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith only [hsc]
    rw [hsc']; ring
  have hdy1 : dy V.2.1 w =
      -dη * (r / q) * aτ * Real.sin θ ^ 2 +
      unitRamp r₀ r₁ q * (-(r / q) * Real.sin θ * Real.cos θ * α') * (r / q) +
      unitRamp r₀ r₁ q * aτ * (r / q ^ 2) * (Real.sin θ ^ 2 - Real.cos θ ^ 2) := by
    unfold dy
    have hc0 : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 := by fun_prop
    have hev : (fun t : ℝ => V.2.1 (w + Complex.I * (t : ℂ))) =ᶠ[nhds 0]
        fun t => -unitRamp r₀ r₁ (dist (w + Complex.I * (t : ℂ)) x) * α (w + Complex.I * (t : ℂ)) * r * ((w - x).im + t) / (dist (w + Complex.I * (t : ℂ)) x) ^ 2 :=
      (hc0.eventually (show ∀ᶠ z : ℂ in nhds (w + Complex.I * ((0 : ℝ) : ℂ)),
        V.2.1 z = -unitRamp r₀ r₁ (dist z x) * tangA x W (circleProj x r z) * r * (z - x).im / ‖z - x‖ ^ 2 by simpa using hV2)).mono fun t ht => by
        dsimp only; rw [ht, ← dist_eq_norm]; simp [α, Complex.add_im]; ring
    have h1 : HasDerivAt (fun t : ℝ => unitRamp r₀ r₁ (dist (w + Complex.I * (t : ℂ)) x)) (dη * Real.sin θ) 0 := by
      have h := hη_d Complex.I; simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h; exact h
    have h2 : HasDerivAt (fun t : ℝ => α (w + Complex.I * (t : ℂ))) ((r / q) * Real.cos θ * α') 0 := by
      have h := hα_d Complex.I; simp only [Complex.I_re, Complex.I_im, neg_zero, zero_mul, one_mul, zero_add] at h; exact h
    have h3 : HasDerivAt (fun t : ℝ => dist (w + Complex.I * (t : ℂ)) x) (Real.sin θ) 0 := by
      have h := hdist_d Complex.I; simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h; exact h
    have him_d : HasDerivAt (fun t : ℝ => (w - x).im + t) 1 0 := (hasDerivAt_id 0).const_add (w - x).im
    have hprod := ((((h1.neg.mul h2).mul_const r).mul him_d)).div (h3.pow 2) (by simpa [hw_d] using (sq_pos_of_pos hq_pos).ne')
    rw [(hprod.congr_of_eventuallyEq hev).deriv]
    simp only [Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, Complex.ofReal_zero, mul_zero, add_zero, hw_d, hw_im, hcp_w, α, ← haτ]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp [hq_pos.ne']
    have hsc' : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith only [hsc]
    rw [hsc']; ring
  rw [hdx2, hdy1]
  linear_combination dη * (r / q) * aτ * Real.cos_sq_add_sin_sq θ

private lemma collar_main_cov_dir {x w zb : ℂ} {r r₀ r₁ q θ dη aτ : ℝ} {c₀ : ℂ} {W V : Field}
    (hr_pos : 0 < r) (hq_pos : 0 < q)
    (hw_d : dist w x = q) (hw_nm : ‖w - x‖ = q)
    (hw_re : (w - x).re = q * Real.cos θ) (hw_im : (w - x).im = q * Real.sin θ)
    (hcp_w : circleProj x r w = zb) (haτ : aτ = tangA x W zb)
    (hW1 : DifferentiableAt ℝ W.1 zb)
    (hV1 : ∀ᶠ z : ℂ in nhds w, V.1 z = ((1 - unitRamp r₀ r₁ (dist z x) : ℝ) : ℂ) * c₀ +
        (unitRamp r₀ r₁ (dist z x) : ℂ) * W.1 (circleProj x r z))
    (hV2 : ∀ᶠ z : ℂ in nhds w, V.2.1 z = -unitRamp r₀ r₁ (dist z x) * tangA x W (circleProj x r z) * r * (z - x).im / ‖z - x‖ ^ 2)
    (hV3 : ∀ᶠ z : ℂ in nhds w, V.2.2 z = unitRamp r₀ r₁ (dist z x) * tangA x W (circleProj x r z) * r * (z - x).re / ‖z - x‖ ^ 2)
    (hη_d : ∀ d : ℂ, HasDerivAt (fun t : ℝ => unitRamp r₀ r₁ (dist (w + d * (t : ℂ)) x))
      (dη * (d.re * Real.cos θ + d.im * Real.sin θ)) 0)
    (hcp_d : ∀ d : ℂ, HasDerivAt (fun t : ℝ => circleProj x r (w + d * (t : ℂ)))
      (((r / q) * (-d.re * Real.sin θ + d.im * Real.cos θ) : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) 0)
    (hdθW_eq : deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ =
      r • fderiv ℝ W.1 zb (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) (d : ℂ) :
    let dθW : ℂ := deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
    let DτW : ℂ := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
    deriv (fun t : ℝ => V.1 (w + d * (t : ℂ))) 0 - Complex.I * ((d.re * V.2.1 w + d.im * V.2.2 w : ℝ) : ℂ) * V.1 w =
    ((dη * (d.re * Real.cos θ + d.im * Real.sin θ) : ℝ) : ℂ) * (W.1 zb - c₀) +
    ((unitRamp r₀ r₁ q * (r / q) * (-d.re * Real.sin θ + d.im * Real.cos θ) : ℝ) : ℂ) *
      (DτW + ((1 - unitRamp r₀ r₁ q : ℝ) : ℂ) * Complex.I * (aτ : ℂ) * (W.1 zb - c₀)) := by
  intro dθW DτW
  have hc0 : ContinuousAt (fun t : ℝ => w + d * (t : ℂ)) 0 := by fun_prop
  have hev : (fun t : ℝ => V.1 (w + d * (t : ℂ))) =ᶠ[nhds 0]
      fun t => ((1 - unitRamp r₀ r₁ (dist (w + d * (t : ℂ)) x) : ℝ) : ℂ) * c₀ +
        (unitRamp r₀ r₁ (dist (w + d * (t : ℂ)) x) : ℂ) * W.1 (circleProj x r (w + d * (t : ℂ))) :=
    hc0.eventually (show ∀ᶠ z : ℂ in nhds (w + d * ((0 : ℝ) : ℂ)),
      V.1 z = ((1 - unitRamp r₀ r₁ (dist z x) : ℝ) : ℂ) * c₀ +
        (unitRamp r₀ r₁ (dist z x) : ℂ) * W.1 (circleProj x r z) by simpa using hV1)
  have hη_t := hη_d d
  have h0_cp : circleProj x r (w + d * ((0 : ℝ) : ℂ)) = zb := by
    rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hcp_w
  have hfw : HasFDerivAt W.1 (fderiv ℝ W.1 zb) (circleProj x r (w + d * ((0 : ℝ) : ℂ))) := by
    rw [h0_cp]; exact hW1.hasFDerivAt
  have hW_t := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfw (hcp_d d)
  have hsub_η : HasDerivAt (fun t : ℝ => ((1 - unitRamp r₀ r₁ (dist (w + d * (t : ℂ)) x) : ℝ) : ℂ) * c₀)
      (((-(dη * (d.re * Real.cos θ + d.im * Real.sin θ)) : ℝ) : ℂ) * c₀) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - unitRamp r₀ r₁ (dist (w + d * (t : ℂ)) x))
        (-(dη * (d.re * Real.cos θ + d.im * Real.sin θ))) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hη_t).congr_deriv (by ring)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).mul_const c₀
  have hmul_η : HasDerivAt (fun t : ℝ => (unitRamp r₀ r₁ (dist (w + d * (t : ℂ)) x) : ℂ) * W.1 (circleProj x r (w + d * (t : ℂ))))
      (((dη * (d.re * Real.cos θ + d.im * Real.sin θ) : ℝ) : ℂ) * W.1 (circleProj x r (w + d * ((0 : ℝ) : ℂ))) +
        (unitRamp r₀ r₁ (dist (w + d * ((0 : ℝ) : ℂ)) x) : ℂ) *
          fderiv ℝ W.1 zb (((r / q) * (-d.re * Real.sin θ + d.im * Real.cos θ) : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ))))) 0 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hη_t).mul hW_t
  have htot := (hsub_η.add hmul_η).congr_of_eventuallyEq hev
  rw [htot.deriv]
  have hVw : V.1 w = ((1 - unitRamp r₀ r₁ q : ℝ) : ℂ) * c₀ + (unitRamp r₀ r₁ q : ℂ) * W.1 zb := by
    simpa [hw_d, hcp_w] using hV1.self_of_nhds
  have hVA : d.re * V.2.1 w + d.im * V.2.2 w =
      unitRamp r₀ r₁ q * (r / q) * (-d.re * Real.sin θ + d.im * Real.cos θ) * aτ := by
    have h1 : V.2.1 w = -unitRamp r₀ r₁ q * aτ * r * (q * Real.sin θ) / q ^ 2 := by
      have ht := hV2.self_of_nhds; rw [hw_d, hw_nm, hw_im, hcp_w, ← haτ] at ht; exact ht
    have h2 : V.2.2 w = unitRamp r₀ r₁ q * aτ * r * (q * Real.cos θ) / q ^ 2 := by
      have ht := hV3.self_of_nhds; rw [hw_d, hw_nm, hw_re, hcp_w, ← haτ] at ht; exact ht
    rw [h1, h2]; field_simp [hq_pos.ne']
  rw [hVw, hVA]
  have hmap : fderiv ℝ W.1 zb (((r / q) * (-d.re * Real.sin θ + d.im * Real.cos θ) : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) =
      (((r / q) * (-d.re * Real.sin θ + d.im * Real.cos θ) : ℝ) : ℂ) * fderiv ℝ W.1 zb (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [map_smul, Complex.real_smul]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, hw_d, hcp_w, hmap]
  have hDτ_val : fderiv ℝ W.1 zb (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) =
      DτW + Complex.I * (aτ : ℂ) * W.1 zb := by
    dsimp [DτW, dθW]; rw [hdθW_eq, Complex.real_smul, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]; ring
  rw [hDτ_val]; push_cast; ring

private lemma collar_main_kin {x w zb : ℂ} {r r₀ r₁ q θ dη aτ : ℝ} {c₀ : ℂ} {W V : Field}
    (hr_pos : 0 < r) (hq_pos : 0 < q) (hrq : r / q ≤ 2) (hne : r₀ ≠ r₁)
    (hw_d : dist w x = q) (hw_nm : ‖w - x‖ = q)
    (hw_re : (w - x).re = q * Real.cos θ) (hw_im : (w - x).im = q * Real.sin θ)
    (hcp_w : circleProj x r w = zb) (haτ : aτ = tangA x W zb)
    (hW1 : DifferentiableAt ℝ W.1 zb)
    (hV1 : ∀ᶠ z : ℂ in nhds w, V.1 z = ((1 - unitRamp r₀ r₁ (dist z x) : ℝ) : ℂ) * c₀ +
        (unitRamp r₀ r₁ (dist z x) : ℂ) * W.1 (circleProj x r z))
    (hV2 : ∀ᶠ z : ℂ in nhds w, V.2.1 z = -unitRamp r₀ r₁ (dist z x) * tangA x W (circleProj x r z) * r * (z - x).im / ‖z - x‖ ^ 2)
    (hV3 : ∀ᶠ z : ℂ in nhds w, V.2.2 z = unitRamp r₀ r₁ (dist z x) * tangA x W (circleProj x r z) * r * (z - x).re / ‖z - x‖ ^ 2)
    (hη_d : ∀ d : ℂ, HasDerivAt (fun t : ℝ => unitRamp r₀ r₁ (dist (w + d * (t : ℂ)) x))
      (dη * (d.re * Real.cos θ + d.im * Real.sin θ)) 0)
    (hcp_d : ∀ d : ℂ, HasDerivAt (fun t : ℝ => circleProj x r (w + d * (t : ℂ)))
      (((r / q) * (-d.re * Real.sin θ + d.im * Real.cos θ) : ℝ) • (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) 0)
    (hdθW_eq : deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ =
      r • fderiv ℝ W.1 zb (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) :
    let dθW : ℂ := deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
    let DτW : ℂ := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
    ‖covX V w‖ ^ 2 + ‖covY V w‖ ^ 2 ≤
      dη ^ 2 * ‖W.1 zb - c₀‖ ^ 2 + 8 * ‖DτW‖ ^ 2 + 8 * aτ ^ 2 * ‖W.1 zb - c₀‖ ^ 2 := by
  intro dθW DτW
  let Ar : ℂ := ((dη : ℝ) : ℂ) * (W.1 zb - c₀)
  let Aτ : ℂ := ((unitRamp r₀ r₁ q * (r / q) : ℝ) : ℂ) *
    (DτW + ((1 - unitRamp r₀ r₁ q : ℝ) : ℂ) * Complex.I * (aτ : ℂ) * (W.1 zb - c₀))
  have hX : covX V w = (Real.cos θ : ℂ) * Ar - (Real.sin θ : ℂ) * Aτ := by
    have h := collar_main_cov_dir hr_pos hq_pos hw_d hw_nm hw_re hw_im hcp_w haτ hW1 hV1 hV2 hV3 hη_d hcp_d hdθW_eq 1
    simp only [one_mul, Complex.one_re, Complex.one_im, zero_mul, add_zero, neg_mul] at h
    unfold covX; rw [h]; dsimp only [Ar, Aτ]; push_cast; ring
  have hY : covY V w = (Real.sin θ : ℂ) * Ar + (Real.cos θ : ℂ) * Aτ := by
    have h := collar_main_cov_dir hr_pos hq_pos hw_d hw_nm hw_re hw_im hcp_w haτ hW1 hV1 hV2 hV3 hη_d hcp_d hdθW_eq Complex.I
    simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, neg_zero] at h
    unfold covY; rw [h]; dsimp only [Ar, Aτ]; push_cast; ring
  have hrot : ‖covX V w‖ ^ 2 + ‖covY V w‖ ^ 2 = ‖Ar‖ ^ 2 + ‖Aτ‖ ^ 2 := by
    rw [hX, hY]; simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (Ar.re ^ 2 + Ar.im ^ 2 + Aτ.re ^ 2 + Aτ.im ^ 2) * Real.cos_sq_add_sin_sq θ
  rw [hrot]
  have hAr : ‖Ar‖ ^ 2 = dη ^ 2 * ‖W.1 zb - c₀‖ ^ 2 := by
    dsimp [Ar]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hη01 := unitRamp_bounds hne q
  have hAτ : ‖Aτ‖ ^ 2 ≤ 8 * ‖DτW‖ ^ 2 + 8 * aτ ^ 2 * ‖W.1 zb - c₀‖ ^ 2 := by
    dsimp [Aτ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hfac : (unitRamp r₀ r₁ q * (r / q)) ^ 2 ≤ 4 := by
      have h1 : 0 ≤ unitRamp r₀ r₁ q * (r / q) := mul_nonneg hη01.1 (by positivity)
      have h2 : unitRamp r₀ r₁ q * (r / q) ≤ 2 := (mul_le_of_le_one_left (by positivity) hη01.2).trans hrq
      nlinarith only [h1, h2]
    have htri : ‖DτW + ((1 - unitRamp r₀ r₁ q : ℝ) : ℂ) * Complex.I * (aτ : ℂ) * (W.1 zb - c₀)‖ ^ 2 ≤
        2 * ‖DτW‖ ^ 2 + 2 * (aτ ^ 2 * ‖W.1 zb - c₀‖ ^ 2) := by
      let err : ℂ := ((1 - unitRamp r₀ r₁ q : ℝ) : ℂ) * Complex.I * (aτ : ℂ) * (W.1 zb - c₀)
      have h1 : ‖DτW + err‖ ≤ ‖DτW‖ + ‖err‖ := norm_add_le DτW err
      have h2 : ‖err‖ ≤ |aτ| * ‖W.1 zb - c₀‖ := by
        dsimp [err]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith only [hη01.2]), Real.norm_eq_abs, mul_assoc]
        exact mul_le_of_le_one_left (by positivity) (by linarith only [hη01.1])
      have h3 : ‖DτW + err‖ ≤ ‖DτW‖ + |aτ| * ‖W.1 zb - c₀‖ := by linarith only [h1, h2]
      have h4 : ‖DτW + err‖ ^ 2 ≤ (‖DτW‖ + |aτ| * ‖W.1 zb - c₀‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
      have h5 : (‖DτW‖ + |aτ| * ‖W.1 zb - c₀‖) ^ 2 ≤ 2 * ‖DτW‖ ^ 2 + 2 * (aτ ^ 2 * ‖W.1 zb - c₀‖ ^ 2) := by
        nlinarith only [sq_nonneg (‖DτW‖ - |aτ| * ‖W.1 zb - c₀‖), sq_abs aτ]
      exact h4.trans h5
    nlinarith only [hfac, htri, sq_nonneg (unitRamp r₀ r₁ q * (r / q)), sq_nonneg ‖DτW‖, sq_nonneg aτ, sq_nonneg ‖W.1 zb - c₀‖]
  linarith only [hAr, hAτ]

/-- Exact polar-basis formulas for `magB`, `‖covX‖^2 + ‖covY‖^2`, and potential on the main collar
    (where `η₂ = 0` on a neighborhood of `q`, so `V = ((1 - η) c₀ + η W_rad.1, η W_rad.2)`)! -/
lemma collar_pointwise_main {s : ℝ} (_hs : 1 ≤ s) {x : ℂ} {r r₀ r₁ q θ : ℝ} {c₀ : ℂ} {W : Field}
    (hr : 1 < r) (hq : r / 2 ≤ q) (hne : r₀ ≠ r₁) (hη₂_0 : ∀ᶠ u : ℝ in nhds q, unitRamp r₁ r u = 0)
    (hW1 : DifferentiableAt ℝ W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
    (hW2 : DifferentiableAt ℝ W.2.1 (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
    (hW3 : DifferentiableAt ℝ W.2.2 (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
    (hc0 : c₀ = 0 ∨ c₀ = 1) (hbd : ‖W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 ≤ 17) :
    let w := x + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let zb := x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let dη := deriv (unitRamp r₀ r₁) q
    let aτ := tangA x W zb
    let dθW : ℂ := deriv (fun φ : ℝ => W.1 (x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) θ
    let DτW : ℂ := (r : ℂ)⁻¹ * dθW - Complex.I * (aτ : ℂ) * W.1 zb
    let V := collarField x r r₀ r₁ c₀ W
    magB V w = dη * (r / q) * aτ ∧
    ‖covX V w‖ ^ 2 + ‖covY V w‖ ^ 2 ≤
      dη ^ 2 * ‖W.1 zb - c₀‖ ^ 2 + 8 * ‖DτW‖ ^ 2 + 8 * aτ ^ 2 * ‖W.1 zb - c₀‖ ^ 2 ∧
    (c₀ = 0 → (1 - ‖V.1 w‖ ^ 2) ^ 2 ≤ 256) ∧
    (c₀ = 1 → (1 - ‖V.1 w‖ ^ 2) ^ 2 ≤ 36 * ‖W.1 zb - 1‖ ^ 2) := by
  intro w zb dη aτ dθW DτW V
  have hq_pos : 0 < q := by linarith
  have hr_pos : 0 < r := by linarith
  have hrq : r / q ≤ 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
  obtain ⟨hw_re, hw_im, hw_nm, hw_d, hcp_w, hV_ev1, hV_ev2, hV_ev3, hdist_d, hη_d, hcp_d⟩ :=
    collar_polar_geom (x := x) (c₀ := c₀) (W := W) (θ := θ) hr hq hne hη₂_0
  have hV_ev := And.intro hV_ev1 (And.intro hV_ev2 hV_ev3)
  -- Helper: `dθW = fderiv ℝ W.1 zb (r * I * exp(i θ))`!
  have hdθW_eq : dθW = r • fderiv ℝ W.1 zb (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) := by
    have hang : HasDerivAt (fun φ : ℝ => x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
        ((r : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) θ := by
      have h1 := (((hasDerivAt_id θ).ofReal_comp.const_mul Complex.I).cexp.const_mul (r : ℂ)).const_add x
      refine h1.congr_deriv ?_
      dsimp only [id]; push_cast; ring
    have hf := hW1.hasFDerivAt.comp_hasDerivAt θ hang
    change deriv (W.1 ∘ fun φ : ℝ => x + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) θ = _
    rw [hf.deriv, show (r : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) =
      r • (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) by rw [Complex.real_smul], map_smul]
  -- 1. Compute `magB V w = dη * (r / q) * aτ`!
  have htang_d : DifferentiableAt ℝ (tangA x W) zb := by
    have hne_x : zb ≠ x := by
      intro heq
      have h0 : ‖zb - x‖ = 0 := by rw [heq, sub_self, norm_zero]
      have h1 : zb - x = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by dsimp [zb]; ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h0
      linarith
    exact tangA_diffAt hne_x hW2 hW3
  have hB_eq : magB V w = dη * (r / q) * aτ :=
    collar_main_magB hq_pos hw_d hw_re hw_im hcp_w rfl hV_ev.2.1 hV_ev.2.2 hdist_d hη_d hcp_d htang_d
  have hkin_bd : ‖covX V w‖ ^ 2 + ‖covY V w‖ ^ 2 ≤
      dη ^ 2 * ‖W.1 zb - c₀‖ ^ 2 + 8 * ‖DτW‖ ^ 2 + 8 * aτ ^ 2 * ‖W.1 zb - c₀‖ ^ 2 :=
    collar_main_kin hr_pos hq_pos hrq hne hw_d hw_nm hw_re hw_im hcp_w rfl hW1
      hV_ev.1 hV_ev.2.1 hV_ev.2.2 hη_d hcp_d hdθW_eq
  have hVw_eq : V.1 w = ((1 - unitRamp r₀ r₁ q : ℝ) : ℂ) * c₀ + (unitRamp r₀ r₁ q : ℂ) * W.1 zb := by
    simpa [hw_d, hcp_w] using hV_ev.1.self_of_nhds
  have hη01 := unitRamp_bounds hne q
  refine ⟨hB_eq, hkin_bd, ?_, ?_⟩
  · intro hc; subst hc; rw [hVw_eq]; simp only [mul_zero, zero_add]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη01.1, mul_pow]
    have hle17 : unitRamp r₀ r₁ q ^ 2 * ‖W.1 zb‖ ^ 2 ≤ 17 := by nlinarith [hη01.1, hη01.2, sq_nonneg ‖W.1 zb‖]
    have hnn : 0 ≤ unitRamp r₀ r₁ q ^ 2 * ‖W.1 zb‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith
  · intro hc; subst hc; rw [hVw_eq]; simp only [mul_one]
    have hdiff : ((1 - unitRamp r₀ r₁ q : ℝ) : ℂ) + (unitRamp r₀ r₁ q : ℂ) * W.1 zb - 1 =
        (unitRamp r₀ r₁ q : ℂ) * (W.1 zb - 1) := by push_cast; ring
    have hnorm_sub : |1 - ‖V.1 w‖| ≤ ‖W.1 zb - 1‖ := by
      have h1 : |1 - ‖V.1 w‖| = |‖(1 : ℂ)‖ - ‖V.1 w‖| := by simp
      rw [h1]; exact (abs_norm_sub_norm_le 1 (V.1 w)).trans (by
        rw [norm_sub_rev, hVw_eq, mul_one, hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη01.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hη01.2)
    have hsum_le : 1 + ‖V.1 w‖ ≤ 6 := by
      have hW_le : ‖W.1 zb‖ ≤ 5 := by nlinarith [norm_nonneg (W.1 zb)]
      have hV_le : ‖V.1 w‖ ≤ 5 := by
        rw [hVw_eq, mul_one]
        exact (norm_add_le _ _).trans (by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hη01.2]), norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hη01.1]; nlinarith)
      linarith
    have hfac : (1 - ‖V.1 w‖ ^ 2) ^ 2 = (1 - ‖V.1 w‖) ^ 2 * (1 + ‖V.1 w‖) ^ 2 := by ring
    have hgoal_eq : (1 - ‖((1 - unitRamp r₀ r₁ q : ℝ) : ℂ) + (unitRamp r₀ r₁ q : ℂ) * W.1 zb‖ ^ 2) ^ 2 =
        (1 - ‖V.1 w‖ ^ 2) ^ 2 := by rw [hVw_eq, mul_one]
    rw [hgoal_eq, hfac]
    have h1 : (1 - ‖V.1 w‖) ^ 2 ≤ ‖W.1 zb - 1‖ ^ 2 := by
      rw [← sq_abs (1 - ‖V.1 w‖)]; nlinarith [abs_nonneg (1 - ‖V.1 w‖)]
    have h2 : (1 + ‖V.1 w‖) ^ 2 ≤ 36 := by nlinarith [norm_nonneg (V.1 w)]
    nlinarith [sq_nonneg (1 - ‖V.1 w‖), sq_nonneg ‖W.1 zb - 1‖]

end GeoSlowDecay

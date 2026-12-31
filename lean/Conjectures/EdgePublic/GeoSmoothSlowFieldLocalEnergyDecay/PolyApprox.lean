import Mathlib

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

/-! ### Elementary `C^1` approximation by 2D polynomials and 1D trigonometric polynomials -/

private lemma int_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  have h : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x => ∑ i ∈ t, f i x) μ ∧ (∫ x, ∑ i ∈ t, f i x ∂μ) = ∑ i ∈ t, ∫ x, f i x ∂μ := by
    intro t ht; induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      obtain ⟨hi_t, heq_t⟩ := ih fun i hi => ht i (Finset.mem_insert_of_mem hi)
      have ha_int := ht a (Finset.mem_insert_self a t)
      have hfn : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hfn]
      exact ⟨ha_int.add hi_t, by rw [integral_add ha_int hi_t, heq_t, Finset.sum_insert ha]⟩
  exact (h s hf).2

/-- A 2D polynomial `p : ℂ → ℝ` in `(z.re, z.im)` is real-analytic (`ContDiff ℝ ⊤`). -/
lemma contDiff_top_of_real_poly (f : ℂ → ℝ)
    (hf : ∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ), ∀ z : ℂ, f z = ∑ k ∈ S, c k * z.re ^ k.1 * z.im ^ k.2) :
    ContDiff ℝ ⊤ f := by
  obtain ⟨S, c, h⟩ := hf
  have heq : f = fun z : ℂ => ∑ k ∈ S, c k * z.re ^ k.1 * z.im ^ k.2 := funext h
  rw [heq]
  exact ContDiff.sum fun k _ =>
    (contDiff_const.mul (Complex.reCLM.contDiff.pow k.1)).mul (Complex.imCLM.contDiff.pow k.2)

/-- A 1D trigonometric polynomial `T : ℝ → ℝ` written as a finite sum of `cos` and `sin`
    harmonics (equivalently polynomial in `cos θ, sin θ`) is `2π`-periodic and gives a
    real-analytic function on `ℂ \ {z₀}` via `θ = arg(w - z₀)`. -/
def IsTrigPoly (T : ℝ → ℝ) : Prop :=
  ∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ), ∀ θ : ℝ, T θ = ∑ k ∈ S, c k * Real.cos θ ^ k.1 * Real.sin θ ^ k.2

lemma IsTrigPoly.periodic {T : ℝ → ℝ} (hT : IsTrigPoly T) : Function.Periodic T (2 * Real.pi) := by
  obtain ⟨S, c, h⟩ := hT
  intro θ; rw [h, h]; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma IsTrigPoly.contDiff {T : ℝ → ℝ} (hT : IsTrigPoly T) : ContDiff ℝ ⊤ T := by
  obtain ⟨S, c, h⟩ := hT
  rw [show T = fun θ => ∑ k ∈ S, c k * Real.cos θ ^ k.1 * Real.sin θ ^ k.2 from funext h]
  exact ContDiff.sum fun k _ => (contDiff_const.mul (Real.contDiff_cos.pow k.1)).mul (Real.contDiff_sin.pow k.2)

/-- On any punctured plane `{w | w ≠ x}`, composing a trig polynomial with `arg(w - x)`
    yields a real-analytic (`ContDiffOn ℝ ⊤`) function, because `cos θ = (w - x).re / ‖w - x‖`
    and `sin θ = (w - x).im / ‖w - x‖`. -/
def trigLift (T : ℝ → ℝ) (x w : ℂ) : ℝ :=
  if h : IsTrigPoly T
  then ∑ k ∈ h.choose, h.choose_spec.choose k * ((w - x).re / ‖w - x‖) ^ k.1 * ((w - x).im / ‖w - x‖) ^ k.2
  else 0

lemma trigLift_eq_on_polar {T : ℝ → ℝ} (hT : IsTrigPoly T) (x : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    trigLift T x (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = T θ := by
  unfold trigLift; rw [dite_eq_left hT]
  have hspec := hT.choose_spec.choose_spec θ
  rw [hspec]
  have hsub : (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - x = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by ring
  rw [hsub]
  have hnm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm Complex.I (θ : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre : ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = r * Real.cos θ := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_re]
  have him : ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im = r * Real.sin θ := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_im]
  rw [hnm, hre, him, mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_left₀ _ hr.ne']

lemma trigLift_contDiffOn {T : ℝ → ℝ} (hT : IsTrigPoly T) (x : ℂ) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ⊤ (trigLift T x) {w | t < dist w x} := by
  have heq : trigLift T x = fun w =>
      ∑ k ∈ hT.choose, hT.choose_spec.choose k * ((w - x).re / ‖w - x‖) ^ k.1 * ((w - x).im / ‖w - x‖) ^ k.2 := by
    funext w; unfold trigLift; rw [dite_eq_left hT]
  rw [heq]
  have hnm_cd : ContDiffOn ℝ ⊤ (fun w : ℂ => ‖w - x‖) {w | t < dist w x} := by
    intro w hw
    have hns_pos : 0 < (w - x).re ^ 2 + (w - x).im ^ 2 := by
      have hlt : 0 < ‖w - x‖ := lt_trans ht (by simpa [dist_eq_norm] using hw)
      rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]; positivity
    have h1 : ContDiffAt ℝ ⊤ (fun z : ℂ => Real.sqrt ((z - x).re ^ 2 + (z - x).im ^ 2)) w :=
      (Real.contDiffAt_sqrt hns_pos.ne').comp w
        ((((Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)).pow 2).add
          ((Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)).pow 2)).contDiffAt)
    have hfn : (fun z : ℂ => Real.sqrt ((z - x).re ^ 2 + (z - x).im ^ 2)) = fun z => ‖z - x‖ :=
      funext fun z => by rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [hfn] at h1
    exact h1.contDiffWithinAt
  have hne : ∀ w ∈ {w : ℂ | t < dist w x}, ‖w - x‖ ≠ 0 := fun w hw => by
    have hlt : t < ‖w - x‖ := by simpa [dist_eq_norm] using hw
    linarith
  have hre : ContDiffOn ℝ ⊤ (fun w : ℂ => (w - x).re / ‖w - x‖) {w | t < dist w x} :=
    (Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn.div hnm_cd hne
  have him : ContDiffOn ℝ ⊤ (fun w : ℂ => (w - x).im / ‖w - x‖) {w | t < dist w x} :=
    (Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn.div hnm_cd hne
  exact ContDiffOn.sum fun k _ => (contDiffOn_const.mul (hre.pow k.1)).mul (him.pow k.2)

/-- Winding factor `((w - x) / ‖w - x‖) ^ (-m)` is real-analytic and unit-modulus on `{w | t < dist w x}`. -/
def windFactor (x : ℂ) (m : ℤ) (w : ℂ) : ℂ :=
  ((w - x) / (‖w - x‖ : ℂ)) ^ (-m)

lemma windFactor_norm (x : ℂ) (m : ℤ) {w : ℂ} (hw : w ≠ x) : ‖windFactor x m w‖ = 1 := by
  unfold windFactor
  rw [norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)), one_zpow]

lemma windFactor_contDiffOn (x : ℂ) (m : ℤ) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ⊤ (windFactor x m) {w | t < dist w x} := by
  have hbase : ContDiffOn ℝ ⊤ (fun w : ℂ => (w - x) / (‖w - x‖ : ℂ)) {w | t < dist w x} := by
    have hnm_cd : ContDiffOn ℝ ⊤ (fun w : ℂ => ‖w - x‖) {w | t < dist w x} := by
      intro w hw
      have hns_pos : 0 < (w - x).re ^ 2 + (w - x).im ^ 2 := by
        have hlt : 0 < ‖w - x‖ := lt_trans ht (by simpa [dist_eq_norm] using hw)
        rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]; positivity
      have h1 : ContDiffAt ℝ ⊤ (fun z : ℂ => Real.sqrt ((z - x).re ^ 2 + (z - x).im ^ 2)) w :=
        (Real.contDiffAt_sqrt hns_pos.ne').comp w
          ((((Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)).pow 2).add
            ((Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)).pow 2)).contDiffAt)
      have hfn : (fun z : ℂ => Real.sqrt ((z - x).re ^ 2 + (z - x).im ^ 2)) = fun z => ‖z - x‖ :=
        funext fun z => by rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
      rw [hfn] at h1; exact h1.contDiffWithinAt
    have hinv : ContDiffOn ℝ ⊤ (fun w : ℂ => (‖w - x‖)⁻¹) {w | t < dist w x} :=
      hnm_cd.inv fun w hw => by
        have hlt : t < ‖w - x‖ := by simpa [dist_eq_norm] using hw
        linarith
    have heq : (fun w : ℂ => (w - x) / (‖w - x‖ : ℂ)) = fun w => (‖w - x‖)⁻¹ • (w - x) := by
      funext w; rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
    rw [heq]; exact hinv.smul (contDiff_id.sub contDiff_const).contDiffOn
  have hne : ∀ w ∈ {w : ℂ | t < dist w x}, (w - x) / (‖w - x‖ : ℂ) ≠ 0 := fun w hw => by
    have h : 0 < ‖w - x‖ := lt_trans ht (by simpa [dist_eq_norm] using hw)
    exact div_ne_zero (sub_ne_zero.mpr (by intro heq; simp [heq] at h)) (Complex.ofReal_ne_zero.mpr h.ne')
  unfold windFactor
  intro w hw
  have hne_w : (w - x) / (‖w - x‖ : ℂ) ≠ 0 := hne w hw
  cases hm : (-m) with
  | ofNat n =>
    exact (hbase.pow n) w hw
  | negSucc n =>
    have heq : (fun z : ℂ => ((z - x) / (‖z - x‖ : ℂ)) ^ Int.negSucc n) =
        fun z => (((z - x) / (‖z - x‖ : ℂ)) ^ (n + 1))⁻¹ := by
      funext z; exact zpow_negSucc _ n
    rw [heq]
    exact (hbase.pow (n + 1)).inv (fun z hz => pow_ne_zero (n + 1) (hne z hz)) w hw

/-- Explicit polar formula for `windFactor`. -/
lemma windFactor_polar (x : ℂ) (m : ℤ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    windFactor x m (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
    Complex.exp (-Complex.I * ((m : ℝ) * θ : ℂ)) := by
  unfold windFactor
  have hsub : (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - x = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm Complex.I (θ : ℂ),
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.exp_int_mul]
  congr 1; push_cast; ring

/-- Convolution of a `C^1` `2π`-periodic function `ψ` with the normalized Poisson/Fejér-like
    kernel `c_N ((1 + cos t)/2)^N` yields a real-analytic trig polynomial approximating `ψ` in `C^1`! -/
theorem trig_poly_c1_approx {ψ : ℝ → ℝ} (hper : Function.Periodic ψ (2 * Real.pi))
    (hcd : ContDiff ℝ 1 ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ → ℝ, IsTrigPoly T ∧
      (∀ θ : ℝ, |T θ - ψ θ| ≤ ε) ∧ (∀ θ : ℝ, |deriv T θ - deriv ψ θ| ≤ ε) := by
  have hper' : Function.Periodic (deriv ψ) (2 * Real.pi) := fun θ => by
    have h1 : HasDerivAt ψ (deriv ψ (θ + 2 * Real.pi)) (θ + 2 * Real.pi) :=
      (hcd.differentiable one_ne_zero (θ + 2 * Real.pi)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => ψ (t + 2 * Real.pi)) (deriv ψ (θ + 2 * Real.pi)) θ :=
      (h1.comp θ ((hasDerivAt_id θ).add_const (2 * Real.pi))).congr_deriv (mul_one _)
    rw [show (fun t : ℝ => ψ (t + 2 * Real.pi)) = ψ from funext hper] at h2
    exact h2.deriv.symm
  have hper_uc : ∀ g : ℝ → ℝ, Function.Periodic g (2 * Real.pi) → Continuous g → UniformContinuous g := fun g hg hgc => by
    have huco : UniformContinuousOn g (Icc (-2 * Real.pi) (4 * Real.pi)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hgc.continuousOn
    rw [Metric.uniformContinuous_iff]
    intro η hη
    obtain ⟨d, hd, hmod⟩ := Metric.uniformContinuousOn_iff.mp huco η hη
    refine ⟨min d Real.pi, lt_min hd Real.pi_pos, fun a b hab => ?_⟩
    let k : ℤ := -⌊a / (2 * Real.pi)⌋
    have h2pi : 0 < 2 * Real.pi := by positivity
    have ha_mem : a + k * (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (a / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (a / (2 * Real.pi)))
      exact ⟨by dsimp [k]; push_cast; linarith, by dsimp [k]; push_cast; linarith⟩
    have hdist_ab : |a - b| < Real.pi := by
      rw [Real.dist_eq] at hab; exact hab.trans_le (min_le_right _ _)
    have hb_mem : b + k * (2 * Real.pi) ∈ Icc (-2 * Real.pi) (4 * Real.pi) := by
      have := abs_lt.mp hdist_ab; exact ⟨by linarith [ha_mem.1, Real.pi_pos], by linarith [ha_mem.2, Real.pi_pos]⟩
    have hda : dist (a + k * (2 * Real.pi)) (b + k * (2 * Real.pi)) < d := by
      rw [Real.dist_eq] at hab ⊢; simpa using hab.trans_le (min_le_left _ _)
    rw [← hg.int_mul k a, ← hg.int_mul k b]
    exact hmod _ ⟨by linarith [ha_mem.1, Real.pi_pos], by linarith [ha_mem.2, Real.pi_pos]⟩ _ hb_mem hda
  have huc : UniformContinuous ψ := hper_uc ψ hper hcd.continuous
  have huc' : UniformContinuous (deriv ψ) := hper_uc (deriv ψ) hper' (hcd.continuous_deriv le_rfl)
  obtain ⟨δ1, hδ1, hmod1⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by linarith)
  obtain ⟨δ2, hδ2, hmod2⟩ := Metric.uniformContinuous_iff.mp huc' (ε / 2) (by linarith)
  let δ := min (min δ1 δ2) (Real.pi / 2)
  have hδ : 0 < δ := lt_min (lt_min hδ1 hδ2) (by linarith [Real.pi_pos])
  have hδ_le_pi : δ ≤ Real.pi / 2 := min_le_right _ _
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn hcd.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
    (hcd.continuous_deriv le_rfl).continuousOn
  let M : ℝ := max (max M1 M2) 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbd_ψ : ∀ t : ℝ, |ψ t| ≤ M := fun t => by
    have hmem : ∀ s : ℝ, ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc (-Real.pi) Real.pi := fun s => by
      let k : ℤ := -⌊(s + Real.pi) / (2 * Real.pi)⌋
      refine ⟨k, ?_⟩
      have hfl := Int.floor_le ((s + Real.pi) / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one ((s + Real.pi) / (2 * Real.pi))
      have h2pi : 0 < 2 * Real.pi := by positivity
      have h1 : (⌊(s + Real.pi) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ s + Real.pi := (le_div_iff₀ h2pi).mp hfl
      have h2 : s + Real.pi < ((⌊(s + Real.pi) / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
      exact ⟨by dsimp [k]; push_cast; linarith, by dsimp [k]; push_cast; linarith⟩
    obtain ⟨k, hk⟩ := hmem t
    have h := hM1 _ hk; rw [Real.norm_eq_abs] at h
    rw [← hper.int_mul k t]
    exact h.trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hbd_ψ' : ∀ t : ℝ, |deriv ψ t| ≤ M := fun t => by
    have hmem : ∀ s : ℝ, ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc (-Real.pi) Real.pi := fun s => by
      let k : ℤ := -⌊(s + Real.pi) / (2 * Real.pi)⌋
      refine ⟨k, ?_⟩
      have h2pi : 0 < 2 * Real.pi := by positivity
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le ((s + Real.pi) / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((s + Real.pi) / (2 * Real.pi)))
      exact ⟨by dsimp [k]; push_cast; linarith, by dsimp [k]; push_cast; linarith⟩
    obtain ⟨k, hk⟩ := hmem t
    have h := hM2 _ hk; rw [Real.norm_eq_abs] at h
    rw [← hper'.int_mul k t]
    exact h.trans (le_trans (le_max_right _ _) (le_max_left _ _))
  -- Kernel `p N t = ((1 + cos t)/2)^N`
  let p : ℕ → ℝ → ℝ := fun N t => ((1 + Real.cos t) / 2) ^ N
  let I : ℕ → ℝ := fun N => ∫ t in (-Real.pi)..Real.pi, p N t
  have hp_nn : ∀ N t, 0 ≤ p N t := fun N t => pow_nonneg (by linarith [Real.neg_one_le_cos t]) N
  have hp_cont : ∀ N, Continuous (p N) := fun N =>
    ((continuous_const.add Real.continuous_cos).div_const 2).pow N
  have hI_pos : ∀ N, 0 < I N := fun N =>
    intervalIntegral.integral_pos (by linarith [Real.pi_pos]) (hp_cont N).continuousOn
      (fun t _ => hp_nn N t) ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, by dsimp [p]; norm_num⟩
  let q1 : ℝ := (1 + Real.cos δ) / 2
  let q2 : ℝ := (1 + Real.cos (δ / 2)) / 2
  have hq1_lt_q2 : q1 < q2 := by
    have : Real.cos δ < Real.cos (δ / 2) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
    dsimp [q1, q2]; linarith
  have hq1_pos : 0 < q1 := by
    have : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδ_le_pi⟩
    dsimp [q1]; linarith
  have hI_lb : ∀ N, δ * q2 ^ N ≤ I N := fun N => by
    have hsub : Icc (-δ / 2) (δ / 2) ⊆ Icc (-Real.pi) Real.pi := fun t ⟨h1, h2⟩ =>
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    calc δ * q2 ^ N = ∫ t in (-δ / 2)..(δ / 2), q2 ^ N := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in (-δ / 2)..(δ / 2), p N t := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ((hp_cont N).intervalIntegrable _ _) fun t ⟨h1, h2⟩ => ?_
            have ht_abs : |t| ≤ δ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
            have hcos : Real.cos (δ / 2) ≤ Real.cos t := by
              rw [show Real.cos t = Real.cos |t| from (Real.cos_abs t).symm]
              exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg t, ht_abs.trans (by linarith [Real.pi_pos])⟩
                ⟨by linarith, by linarith [Real.pi_pos]⟩ ht_abs
            exact pow_le_pow_left₀ (by linarith [hq1_pos, hq1_lt_q2]) (by dsimp [q2]; linarith) N
      _ ≤ I N := by
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              ((hp_cont N).intervalIntegrable (μ := volume) (-Real.pi) (-δ / 2))
              ((hp_cont N).intervalIntegrable (μ := volume) (-δ / 2) (δ / 2))
            have h2 := intervalIntegral.integral_add_adjacent_intervals
              ((hp_cont N).intervalIntegrable (μ := volume) (-Real.pi) (δ / 2))
              ((hp_cont N).intervalIntegrable (μ := volume) (δ / 2) Real.pi)
            have ha : 0 ≤ ∫ t in (-Real.pi)..(-δ / 2), p N t :=
              intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ => hp_nn N t
            have hb : 0 ≤ ∫ t in (δ / 2)..Real.pi, p N t :=
              intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ => hp_nn N t
            dsimp [I]; linarith
  have hratio_tend : Tendsto (fun N : ℕ => (2 * M * (2 * Real.pi) / δ) * (q1 / q2) ^ N) atTop (nhds 0) := by
    have hlt1 : q1 / q2 < 1 := (div_lt_one (lt_trans hq1_pos hq1_lt_q2)).mpr hq1_lt_q2
    have hnn : 0 ≤ q1 / q2 := (div_pos hq1_pos (lt_trans hq1_pos hq1_lt_q2)).le
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1).const_mul (2 * M * (2 * Real.pi) / δ)
  obtain ⟨N, hN⟩ := (hratio_tend.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))).exists
  let K : ℝ → ℝ := fun t => p N t / I N
  let T : ℝ → ℝ := fun θ => ∫ t in (-Real.pi)..Real.pi, K t * ψ (θ - t)
  have hK_nn : ∀ t, 0 ≤ K t := fun t => div_nonneg (hp_nn N t) (hI_pos N).le
  have hK_int : ∫ t in (-Real.pi)..Real.pi, K t = 1 := by
    dsimp [K]; rw [intervalIntegral.integral_div, div_self (hI_pos N).ne']
  have hK_per : Function.Periodic K (2 * Real.pi) := fun t => by
    dsimp [K, p]; rw [Real.cos_add_two_pi]
  have hK_cont : Continuous K := (hp_cont N).div_const _
  -- Check `IsTrigPoly T` by change of variable `s = θ - t` and expanding `((1 + cos θ cos s + sin θ sin s)/2)^N`!
  have hT_trig : IsTrigPoly T := by
    have hcov : ∀ θ : ℝ, T θ = ∫ s in (-Real.pi)..Real.pi, K (θ - s) * ψ s := fun θ => by
      have h1 := intervalIntegral.integral_comp_sub_left (fun u => K (θ - u) * ψ u) θ (a := -Real.pi) (b := Real.pi)
      have hsimp : (fun t : ℝ => K (θ - (θ - t)) * ψ (θ - t)) = fun t => K t * ψ (θ - t) :=
        funext fun t => by ring_nf
      rw [hsimp] at h1
      dsimp only [T]; rw [h1]
      have hper_int : Function.Periodic (fun s : ℝ => K (θ - s) * ψ s) (2 * Real.pi) := fun s => by
        dsimp only
        rw [show θ - (s + 2 * Real.pi) = (θ - s) - 2 * Real.pi by ring,
          show K ((θ - s) - 2 * Real.pi) = K (θ - s) from by
            have := hK_per ((θ - s) - 2 * Real.pi); simpa using this.symm,
          hper s]
      have hsh := hper_int.intervalIntegral_add_eq (θ - Real.pi) (-Real.pi)
      simpa [show θ - Real.pi + 2 * Real.pi = θ + Real.pi by ring,
        show -Real.pi + 2 * Real.pi = Real.pi by ring] using hsh
    -- Expand `K (θ - s) = (2^N * I N)⁻¹ * ∑_{a+b+c = N} (N! / (a! b! c!)) * (cos θ cos s)^b * (sin θ sin s)^c`
    let term (j : Fin (N + 1)) (k : Fin (N + 1)) (s : ℝ) : ℝ :=
      (2 ^ N * I N)⁻¹ * (N.choose j.1 : ℝ) * (j.1.choose k.1 : ℝ) *
        Real.cos s ^ k.1 * Real.sin s ^ (j.1 - k.1) * ψ s
    let coeff (p : ℕ × ℕ) : ℝ :=
      if p.1 + p.2 ≤ N then
        (2 ^ N * I N)⁻¹ * (N.choose (p.1 + p.2) : ℝ) * ((p.1 + p.2).choose p.1 : ℝ) *
          ∫ s in (-Real.pi)..Real.pi, Real.cos s ^ p.1 * Real.sin s ^ p.2 * ψ s
      else 0
    let S : Finset (ℕ × ℕ) := (Finset.range (N + 1)).product (Finset.range (N + 1))
    refine ⟨S, coeff, fun θ => ?_⟩
    rw [hcov θ]
    have hexp : ∀ s : ℝ, K (θ - s) = ∑ p ∈ S,
        ((2 ^ N * I N)⁻¹ * (if p.1 + p.2 ≤ N then
          (N.choose (p.1 + p.2) : ℝ) * ((p.1 + p.2).choose p.1 : ℝ) *
          Real.cos s ^ p.1 * Real.sin s ^ p.2 else 0)) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2 := fun s => by
      dsimp only [K, p]
      rw [div_pow, div_div, show 1 + Real.cos (θ - s) = (Real.cos θ * Real.cos s + Real.sin θ * Real.sin s) + 1 by
        rw [Real.cos_sub]; ring, add_pow]
      have h1 : ∀ j ∈ Finset.range (N + 1),
          (Real.cos θ * Real.cos s + Real.sin θ * Real.sin s) ^ j * (1 : ℝ) ^ (N - j) * (N.choose j : ℝ) =
          ∑ a ∈ Finset.range (j + 1), (N.choose j : ℝ) * (j.choose a : ℝ) *
            (Real.cos s ^ a * Real.sin s ^ (j - a)) * Real.cos θ ^ a * Real.sin θ ^ (j - a) := fun j _ => by
        rw [one_pow, mul_one, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_pow, mul_pow]; ring
      rw [div_eq_inv_mul]
      trans (2 ^ N * I N)⁻¹ * ∑ j ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (j + 1),
          (N.choose j : ℝ) * (j.choose a : ℝ) *
            (Real.cos s ^ a * Real.sin s ^ (j - a)) * Real.cos θ ^ a * Real.sin θ ^ (j - a)
      · congr 1; refine Finset.sum_congr rfl fun j hj => by rw [← h1 j hj]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      symm
      rw [show (∑ p ∈ S, ((2 ^ N * I N)⁻¹ * if p.1 + p.2 ≤ N then
            (N.choose (p.1 + p.2) : ℝ) * ((p.1 + p.2).choose p.1 : ℝ) *
            Real.cos s ^ p.1 * Real.sin s ^ p.2 else 0) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2) =
          ∑ p ∈ S.filter (fun p => p.1 + p.2 ≤ N),
            (2 ^ N * I N)⁻¹ * ((N.choose (p.1 + p.2) : ℝ) * ((p.1 + p.2).choose p.1 : ℝ) *
            Real.cos s ^ p.1 * Real.sin s ^ p.2) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2 by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_product.mp hp1 with ⟨_, _⟩
        simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · intro p1 _ p2 _ h
        have h1 : p1.1 + p1.2 = p2.1 + p2.2 := congr_arg Sigma.fst h
        have h2 : p1.1 = p2.1 := by injection h
        exact Prod.ext h2 (by omega)
      · intro ⟨j, a⟩ hja
        simp only [Finset.mem_sigma, Finset.mem_range] at hja
        refine ⟨(a, j - a), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · intro p _; simp only [Nat.add_sub_cancel_left]; ring
    have hswap : (∫ s in (-Real.pi)..Real.pi, K (θ - s) * ψ s) =
        ∑ p ∈ S, ∫ s in (-Real.pi)..Real.pi,
          ((2 ^ N * I N)⁻¹ * (if p.1 + p.2 ≤ N then
            (N.choose (p.1 + p.2) : ℝ) * ((p.1 + p.2).choose p.1 : ℝ) *
            Real.cos s ^ p.1 * Real.sin s ^ p.2 else 0)) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2 * ψ s := by
      simp_rw [hexp, Finset.sum_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      exact int_finset_sum S fun p _ => by
        by_cases hp : p.1 + p.2 ≤ N
        · simp only [hp, ite_true]
          have hc_fn : Continuous (fun s : ℝ =>
              (2 ^ N * I N)⁻¹ * ((N.choose (p.1 + p.2) : ℝ) * ((p.1 + p.2).choose p.1 : ℝ) *
                Real.cos s ^ p.1 * Real.sin s ^ p.2) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2 * ψ s) :=
            ((((continuous_const.mul (((continuous_const.mul (Real.continuous_cos.pow p.1)).mul (Real.continuous_sin.pow p.2)))).mul
              continuous_const).mul continuous_const).mul hcd.continuous)
          exact hc_fn.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · simp only [hp, ite_false, mul_zero, zero_mul]
          exact integrableOn_zero
    rw [hswap]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [coeff]; split_ifs with hp
    · rw [show (fun s : ℝ => (2 ^ N * I N)⁻¹ * ((N.choose (p.1 + p.2) : ℝ) * ((p.1 + p.2).choose p.1 : ℝ) *
            Real.cos s ^ p.1 * Real.sin s ^ p.2) * Real.cos θ ^ p.1 * Real.sin θ ^ p.2 * ψ s) =
          fun s : ℝ => ((2 ^ N * I N)⁻¹ * (N.choose (p.1 + p.2) : ℝ) * ((p.1 + p.2).choose p.1 : ℝ) *
            Real.cos θ ^ p.1 * Real.sin θ ^ p.2) * (Real.cos s ^ p.1 * Real.sin s ^ p.2 * ψ s) by
          funext s; ring, intervalIntegral.integral_const_mul]
      ring
    · simp
  -- Core approximation lemma for any continuous `2π`-periodic `g` bounded by `M` with modulus `≤ ε/2` on `|t| < δ`!
  have hconv_err : ∀ (g : ℝ → ℝ), Continuous g → (∀ t, |g t| ≤ M) →
      (∀ θ t, |t| < δ → |g (θ - t) - g θ| ≤ ε / 2) →
      ∀ θ : ℝ, |(∫ t in (-Real.pi)..Real.pi, K t * g (θ - t)) - g θ| ≤ ε := by
    intro g hg_c hg_bd hg_mod θ
    have hdiff_eq : (∫ t in (-Real.pi)..Real.pi, K t * g (θ - t)) - g θ =
        ∫ t in (-Real.pi)..Real.pi, K t * (g (θ - t) - g θ) := by
      have h1 : g θ = ∫ t in (-Real.pi)..Real.pi, K t * g θ := by
        rw [intervalIntegral.integral_mul_const, hK_int, one_mul]
      calc (∫ t in (-Real.pi)..Real.pi, K t * g (θ - t)) - g θ
          = (∫ t in (-Real.pi)..Real.pi, K t * g (θ - t)) - (∫ t in (-Real.pi)..Real.pi, K t * g θ) := by rw [← h1]
        _ = ∫ t in (-Real.pi)..Real.pi, (K t * g (θ - t) - K t * g θ) :=
            (intervalIntegral.integral_sub
              ((hK_cont.mul (hg_c.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)
              ((hK_cont.mul continuous_const).intervalIntegrable _ _)).symm
        _ = ∫ t in (-Real.pi)..Real.pi, K t * (g (θ - t) - g θ) :=
            intervalIntegral.integral_congr fun t _ => by ring
    rw [hdiff_eq]
    have hbound_fn : ∀ t ∈ Icc (-Real.pi) Real.pi,
        ‖K t * (g (θ - t) - g θ)‖ ≤ K t * (ε / 2) + (if |t| < δ then 0 else (q1 ^ N / I N) * (2 * M)) := by
      intro t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn t)]
      by_cases hlt : |t| < δ
      · rw [ite_eq_left hlt, add_zero]
        exact mul_le_mul_of_nonneg_left (hg_mod θ t hlt) (hK_nn t)
      · rw [ite_eq_right hlt]
        have hge : δ ≤ |t| := le_of_not_gt hlt
        have hcos : Real.cos t ≤ Real.cos δ := by
          rw [show Real.cos t = Real.cos |t| from (Real.cos_abs t).symm]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
            ⟨abs_nonneg t, abs_le.mpr ht⟩ hge
        have hKt : K t ≤ q1 ^ N / I N := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by linarith [Real.neg_one_le_cos t]) (by dsimp [q1]; linarith) N) (hI_pos N).le
        have hgd : |g (θ - t) - g θ| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hg_bd (θ - t), hg_bd θ])
        have h1 : K t * |g (θ - t) - g θ| ≤ (q1 ^ N / I N) * (2 * M) :=
          mul_le_mul hKt hgd (abs_nonneg _) (div_nonneg (pow_nonneg hq1_pos.le N) (hI_pos N).le)
        linarith [mul_nonneg (hK_nn t) (show 0 ≤ ε / 2 by linarith)]
    calc |∫ t in (-Real.pi)..Real.pi, K t * (g (θ - t) - g θ)|
        ≤ ∫ t in (-Real.pi)..Real.pi, ‖K t * (g (θ - t) - g θ)‖ := by
            rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
      _ ≤ ∫ t in (-Real.pi)..Real.pi, (K t * (ε / 2) + (q1 ^ N / I N) * (2 * M)) := by
            refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
              (((hK_cont.mul ((hg_c.comp (continuous_const.sub continuous_id)).sub continuous_const)).norm).intervalIntegrable _ _)
              (((hK_cont.mul continuous_const).add continuous_const).intervalIntegrable _ _) fun t ht => ?_
            refine (hbound_fn t ht).trans ?_
            split_ifs
            · linarith [mul_nonneg (div_nonneg (pow_nonneg hq1_pos.le N) (hI_pos N).le) (by linarith : 0 ≤ 2 * M)]
            · rfl
      _ = (∫ t in (-Real.pi)..Real.pi, K t * (ε / 2)) + ∫ t in (-Real.pi)..Real.pi, (q1 ^ N / I N) * (2 * M) :=
            intervalIntegral.integral_add ((hK_cont.mul continuous_const).intervalIntegrable _ _) intervalIntegrable_const
      _ = ε / 2 + (q1 ^ N / I N) * (2 * M) * (2 * Real.pi) := by
            rw [intervalIntegral.integral_mul_const, hK_int, one_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ε / 2 + (2 * M * (2 * Real.pi) / δ) * (q1 / q2) ^ N := by
            have h1 : q1 ^ N / I N ≤ q1 ^ N / (δ * q2 ^ N) :=
              div_le_div_of_nonneg_left (pow_nonneg hq1_pos.le N) (mul_pos hδ (pow_pos (lt_trans hq1_pos hq1_lt_q2) N)) (hI_lb N)
            have h2 : (q1 ^ N / (δ * q2 ^ N)) * (2 * M) * (2 * Real.pi) = (2 * M * (2 * Real.pi) / δ) * (q1 / q2) ^ N := by
              have hq2_ne : q2 ≠ 0 := (lt_trans hq1_pos hq1_lt_q2).ne'
              have hdiv : q1 ^ N / q2 ^ N = (q1 / q2) ^ N := (div_pow q1 q2 N).symm
              rw [← hdiv]; field_simp [hδ.ne', hq2_ne]
            calc ε / 2 + (q1 ^ N / I N) * (2 * M) * (2 * Real.pi)
                ≤ ε / 2 + (q1 ^ N / (δ * q2 ^ N)) * (2 * M) * (2 * Real.pi) := by gcongr
              _ = ε / 2 + (2 * M * (2 * Real.pi) / δ) * (q1 / q2) ^ N := by rw [h2]
      _ ≤ ε := by linarith
  have hderiv_T : ∀ θ : ℝ, deriv T θ = ∫ t in (-Real.pi)..Real.pi, K t * deriv ψ (θ - t) := fun θ => by
    have hKc : Continuous K := hK_cont
    obtain ⟨BK, hBK⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn hKc.continuousOn
    have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s t => K t * ψ (s - t)) (F' := fun s t => K t * deriv ψ (s - t))
      (μ := volume.restrict (Ioc (-Real.pi) Real.pi))
      (x₀ := θ) (s := Metric.ball θ 1) (Metric.ball_mem_nhds θ one_pos)
      (bound := fun _ => max BK 0 * M)
      (Eventually.of_forall fun s => (hKc.mul (hcd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      ((hKc.mul (hcd.continuous.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hKc.mul ((hcd.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht s _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn t)]
        have h1 : K t ≤ max BK 0 :=
          (show K t ≤ BK by simpa [Real.norm_eq_abs, abs_of_nonneg (hK_nn t)] using hBK t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
        exact mul_le_mul h1 (hbd_ψ' (s - t)) (abs_nonneg _) (le_max_right _ _))
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ s _ => by
        have h1 := ((hcd.differentiable one_ne_zero (s - t)).hasDerivAt.comp s ((hasDerivAt_id s).sub_const t)).const_mul (K t)
        simpa using h1)
    have hTeq : T = fun s => ∫ t in Ioc (-Real.pi) Real.pi, K t * ψ (s - t) :=
      funext fun s => intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
    rw [hTeq, hhd.2.deriv, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine ⟨T, hT_trig, ?_, ?_⟩
  · exact hconv_err ψ hcd.continuous hbd_ψ fun θ t ht => by
      have hd : dist (θ - t) θ < δ1 := by
        rw [Real.dist_eq, show θ - t - θ = -t by ring, abs_neg]
        exact ht.trans_le (le_trans (min_le_left _ _) (min_le_left _ _))
      have hlt : |ψ (θ - t) - ψ θ| < ε / 2 := by simpa [Real.dist_eq] using hmod1 hd
      exact hlt.le
  · intro θ; rw [hderiv_T θ]
    exact hconv_err (deriv ψ) (hcd.continuous_deriv le_rfl) hbd_ψ' (fun θ t ht => by
      have hd : dist (θ - t) θ < δ2 := by
        rw [Real.dist_eq, show θ - t - θ = -t by ring, abs_neg]
        exact ht.trans_le (le_trans (min_le_left _ _) (min_le_right _ _))
      have hlt : |deriv ψ (θ - t) - deriv ψ θ| < ε / 2 := by simpa [Real.dist_eq] using hmod2 hd
      exact hlt.le) θ

private lemma cont_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have heq : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a :=
      funext fun a => Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma poly2d_conv_repr {k1 : ℝ → ℝ} (hk1_cont : Continuous k1)
    {g : ℂ → ℝ} (hgc : Continuous g)
    (hgs : ∀ z : ℂ, (7 / 2 : ℝ) ≤ |z.re| ∨ (7 / 2 : ℝ) ≤ |z.im| → g z = 0)
    {w : ℂ} (hwn : ‖w‖ ≤ 2.5) :
    (∫ u in (-4 : ℝ)..4, ∫ v in (-4 : ℝ)..4, k1 (w.re - u) * k1 (w.im - v) * g ⟨u, v⟩) =
    ∫ t in (-8 : ℝ)..8, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * g ⟨w.re - t, w.im - s⟩ := by
  have hmk_c : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := Complex.equivRealProdCLM.symm.continuous
  have hwr : |w.re| ≤ 2.5 := (Complex.abs_re_le_norm w).trans hwn
  have hwi : |w.im| ≤ 2.5 := (Complex.abs_im_le_norm w).trans hwn
  have hinner_eq : ∀ u : ℝ,
      (∫ v in (-4 : ℝ)..4, k1 (w.re - u) * k1 (w.im - v) * g ⟨u, v⟩) =
      ∫ s in (-8 : ℝ)..8, k1 (w.re - u) * k1 s * g ⟨u, w.im - s⟩ := fun u => by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun s => k1 (w.re - u) * k1 s * g ⟨u, w.im - s⟩) w.im (a := -4) (b := 4)
    simp only [sub_sub_cancel] at h1
    rw [show (∫ v in (-4 : ℝ)..4, k1 (w.re - u) * k1 (w.im - v) * g ⟨u, v⟩) =
        ∫ s in (w.im - 4)..(w.im + 4), k1 (w.re - u) * k1 s * g ⟨u, w.im - s⟩ by
      simpa [sub_eq_add_neg, add_comm] using h1]
    have hc : Continuous (fun s : ℝ => k1 (w.re - u) * k1 s * g ⟨u, w.im - s⟩) :=
      (continuous_const.mul hk1_cont).mul
        (hgc.comp (hmk_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))
    have ha : (-8 : ℝ) ≤ w.im - 4 := by linarith [(abs_le.mp hwi).1]
    have hb : w.im + 4 ≤ 8 := by linarith [(abs_le.mp hwi).2]
    have hL : (∫ s in (-8 : ℝ)..(w.im - 4), k1 (w.re - u) * k1 s * g ⟨u, w.im - s⟩) = 0 := by
      rw [intervalIntegral.integral_of_le ha]
      trans ∫ _ in Ioc (-8 : ℝ) (w.im - 4), (0 : ℝ)
      · refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (w.im - 4))] with s hs hmem
        have hlt : s < w.im - 4 := lt_of_le_of_ne hmem.2 hs
        rw [hgs ⟨u, w.im - s⟩ (Or.inr (by rw [abs_of_pos (by linarith)]; linarith)), mul_zero]
      · simp
    have hR : (∫ s in (w.im + 4)..8, k1 (w.re - u) * k1 s * g ⟨u, w.im - s⟩) = 0 := by
      rw [intervalIntegral.integral_of_le hb]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      rw [hgs ⟨u, w.im - s⟩ (Or.inr (by rw [abs_of_neg (by linarith [hs.1])]; linarith [hs.1])), mul_zero]
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-8) (w.im - 4)) (hc.intervalIntegrable (μ := volume) (w.im - 4) (w.im + 4))
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-8) (w.im + 4)) (hc.intervalIntegrable (μ := volume) (w.im + 4) 8)
    linarith
  simp_rw [hinner_eq]
  have h1 := intervalIntegral.integral_comp_sub_left
    (fun t => ∫ s in (-8 : ℝ)..8, k1 t * k1 s * g ⟨w.re - t, w.im - s⟩) w.re (a := -4) (b := 4)
  simp only [sub_sub_cancel] at h1
  rw [show (∫ u in (-4 : ℝ)..4, ∫ s in (-8 : ℝ)..8, k1 (w.re - u) * k1 s * g ⟨u, w.im - s⟩) =
      ∫ t in (w.re - 4)..(w.re + 4), ∫ s in (-8 : ℝ)..8, k1 t * k1 s * g ⟨w.re - t, w.im - s⟩ by
    simpa [sub_eq_add_neg, add_comm] using h1]
  let F : ℝ → ℝ := fun t => ∫ s in (-8 : ℝ)..8, k1 t * k1 s * g ⟨w.re - t, w.im - s⟩
  have hFc : Continuous F :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((hk1_cont.comp continuous_fst).mul (hk1_cont.comp continuous_snd)).mul
        (hgc.comp (hmk_c.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))))) _ _
  have ha : (-8 : ℝ) ≤ w.re - 4 := by linarith [(abs_le.mp hwr).1]
  have hb : w.re + 4 ≤ 8 := by linarith [(abs_le.mp hwr).2]
  have hL : (∫ t in (-8 : ℝ)..(w.re - 4), F t) = 0 := by
    rw [intervalIntegral.integral_of_le ha]
    trans ∫ _ in Ioc (-8 : ℝ) (w.re - 4), (0 : ℝ)
    · refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (w.re - 4))] with t ht hmem
      have hlt : t < w.re - 4 := lt_of_le_of_ne hmem.2 ht
      dsimp [F]
      have hz : (fun s : ℝ => k1 t * k1 s * g ⟨w.re - t, w.im - s⟩) = fun _ => 0 := funext fun s => by
        rw [hgs ⟨w.re - t, w.im - s⟩ (Or.inl (by rw [abs_of_pos (by linarith)]; linarith)), mul_zero]
      rw [hz, intervalIntegral.integral_zero]
    · simp
  have hR : (∫ t in (w.re + 4)..8, F t) = 0 := by
    rw [intervalIntegral.integral_of_le hb]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t hmem => by
      dsimp [F]
      have hz : (fun s : ℝ => k1 t * k1 s * g ⟨w.re - t, w.im - s⟩) = fun _ => 0 := funext fun s => by
        rw [hgs ⟨w.re - t, w.im - s⟩ (Or.inl (by rw [abs_of_neg (by linarith [hmem.1])]; linarith [hmem.1])), mul_zero]
      rw [hz, intervalIntegral.integral_zero]
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hFc.intervalIntegrable (μ := volume) (-8) (w.re - 4)) (hFc.intervalIntegrable (μ := volume) (w.re - 4) (w.re + 4))
  have h123 := intervalIntegral.integral_add_adjacent_intervals
    (hFc.intervalIntegrable (μ := volume) (-8) (w.re + 4)) (hFc.intervalIntegrable (μ := volume) (w.re + 4) 8)
  linarith

private lemma poly2d_conv_err {k1 : ℝ → ℝ} (hk1_cont : Continuous k1)
    (hk1_nn : ∀ t, |t| ≤ 8 → 0 ≤ k1 t) (hk1_int : ∫ t in (-8 : ℝ)..8, k1 t = 1)
    {δ ε M r1 r2 : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ_le1 : δ ≤ 1) (hM_pos : 0 < M)
    (hk1_tail_sum : (∫ t in (-8 : ℝ)..(-δ), k1 t) + (∫ t in δ..8, k1 t) ≤ (16 / δ) * (r1 / r2) ^ N)
    (hN : (64 * M / δ) * (r1 / r2) ^ N ≤ ε / 2)
    {g : ℂ → ℝ} (hgc : Continuous g) (hg_bd : ∀ z, |g z| ≤ M)
    {z : ℂ} (hg_mod : ∀ t s : ℝ, |t| < δ → |s| < δ → |g ⟨z.re - t, z.im - s⟩ - g z| ≤ ε / 2) :
    |(∫ t in (-8 : ℝ)..8, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * g ⟨z.re - t, z.im - s⟩) - g z| ≤ ε := by
  have hmk_c : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := Complex.equivRealProdCLM.symm.continuous
  have h1 : g z = ∫ t in (-8 : ℝ)..8, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * g z := by
    simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hk1_int, mul_one]
    rw [hk1_int, one_mul]
  have hcont_ts : Continuous (fun p : ℝ × ℝ => k1 p.1 * k1 p.2 * (g ⟨z.re - p.1, z.im - p.2⟩ - g z)) :=
    ((hk1_cont.comp continuous_fst).mul (hk1_cont.comp continuous_snd)).mul
      ((hgc.comp (hmk_c.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))).sub continuous_const)
  have hsub_eq : (∫ t in (-8 : ℝ)..8, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * g ⟨z.re - t, z.im - s⟩) - g z =
      ∫ t in (-8 : ℝ)..8, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z) := by
    conv_lhs => arg 2; rw [h1]
    have hcA : Continuous (fun p : ℝ × ℝ => k1 p.1 * k1 p.2 * g ⟨z.re - p.1, z.im - p.2⟩) :=
      ((hk1_cont.comp continuous_fst).mul (hk1_cont.comp continuous_snd)).mul
        (hgc.comp (hmk_c.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))))
    have hcB : Continuous (fun p : ℝ × ℝ => k1 p.1 * k1 p.2 * g z) :=
      ((hk1_cont.comp continuous_fst).mul (hk1_cont.comp continuous_snd)).mul continuous_const
    rw [← intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcA (-8) 8).intervalIntegrable (μ := volume) _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcB (-8) 8).intervalIntegrable (μ := volume) _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hiA : IntervalIntegrable (fun s : ℝ => k1 t * k1 s * g ⟨z.re - t, z.im - s⟩) volume (-8) 8 :=
      (hcA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) _ _
    have hiB : IntervalIntegrable (fun s : ℝ => k1 t * k1 s * g z) volume (-8) 8 :=
      (hcB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) _ _
    rw [← intervalIntegral.integral_sub hiA hiB]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [hsub_eq]
  have hinner_bd : ∀ t ∈ Icc (-8 : ℝ) 8,
      |∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)| ≤
      k1 t * (ε / 2 + (if |t| < δ then 0 else 2 * M) + (2 * M) * ((∫ s in (-8 : ℝ)..(-δ), k1 s) + (∫ s in δ..8, k1 s))) := by
    intro t ht
    have hkt := hk1_nn t (abs_le.mpr ht)
    rw [show (fun s : ℝ => k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)) =
        fun s => k1 t * (k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)) by funext s; ring,
      intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hkt]
    gcongr
    let h_fn : ℝ → ℝ := fun s => k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)
    have hhc : Continuous h_fn := hk1_cont.mul ((hgc.comp (hmk_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).sub continuous_const)
    have h12 := intervalIntegral.integral_add_adjacent_intervals (hhc.intervalIntegrable (μ := volume) (-8) (-δ)) (hhc.intervalIntegrable (μ := volume) (-δ) δ)
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hhc.intervalIntegrable (μ := volume) (-8) δ) (hhc.intervalIntegrable (μ := volume) δ 8)
    rw [show (∫ s in (-8 : ℝ)..8, h_fn s) = (∫ s in (-8 : ℝ)..(-δ), h_fn s) + (∫ s in (-δ)..δ, h_fn s) + (∫ s in δ..8, h_fn s) by linarith]
    have hbd_tail : ∀ a b, -8 ≤ a → a ≤ b → b ≤ 8 →
        |∫ s in a..b, h_fn s| ≤ (2 * M) * ∫ s in a..b, k1 s := fun a b ha hab hb => by
      calc |∫ s in a..b, h_fn s| ≤ ∫ s in a..b, |h_fn s| := by
              rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ s in a..b, (2 * M) * k1 s := intervalIntegral.integral_mono_on hab (hhc.norm.intervalIntegrable _ _)
              ((continuous_const.mul hk1_cont).intervalIntegrable _ _) fun s hs => by
                dsimp [h_fn]; rw [abs_mul, abs_of_nonneg (hk1_nn s (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))]
                have hgd : |g ⟨z.re - t, z.im - s⟩ - g z| ≤ 2 * M :=
                  (abs_sub _ _).trans (by linarith [hg_bd ⟨z.re - t, z.im - s⟩, hg_bd z])
                have hkn : 0 ≤ k1 s := hk1_nn s (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
                nlinarith
        _ = (2 * M) * ∫ s in a..b, k1 s := intervalIntegral.integral_const_mul _ _
    have hL := hbd_tail (-8) (-δ) le_rfl (by linarith) (by linarith)
    have hR := hbd_tail δ 8 (by linarith) (by linarith) le_rfl
    have hM_int : |∫ s in (-δ)..δ, h_fn s| ≤ ε / 2 + (if |t| < δ then 0 else 2 * M) := by
      have hks_le1 : (∫ s in (-δ)..δ, k1 s) ≤ 1 := by
        have ha : 0 ≤ ∫ s in (-8 : ℝ)..(-δ), k1 s :=
          intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun s hs => hk1_nn s (abs_le.mpr ⟨hs.1, by linarith [hs.2]⟩)
        have hb : 0 ≤ ∫ s in δ..8, k1 s :=
          intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun s hs => hk1_nn s (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
        have h1 := intervalIntegral.integral_add_adjacent_intervals (hk1_cont.intervalIntegrable (μ := volume) (-8) (-δ)) (hk1_cont.intervalIntegrable (μ := volume) (-δ) δ)
        have h2 := intervalIntegral.integral_add_adjacent_intervals (hk1_cont.intervalIntegrable (μ := volume) (-8) δ) (hk1_cont.intervalIntegrable (μ := volume) δ 8)
        linarith [hk1_int]
      by_cases htl : |t| < δ
      · rw [ite_eq_left htl, add_zero]
        have hbd := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : -δ ≤ δ)
          (hhc.norm.intervalIntegrable (μ := volume) _ _)
          ((continuous_const.mul hk1_cont).intervalIntegrable (μ := volume) _ _) fun s hs => by
            dsimp [h_fn]; rw [abs_mul, abs_of_nonneg (hk1_nn s (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))]
            exact (mul_le_mul_of_nonneg_left (hg_mod t s htl (abs_lt.mpr hs))
              (hk1_nn s (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))).trans_eq (mul_comm _ _)
        calc |∫ s in (-δ)..δ, h_fn s| ≤ ∫ s in (-δ)..δ, |h_fn s| := by
                rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ s in (-δ)..δ, (ε / 2) * k1 s := hbd
          _ = (ε / 2) * ∫ s in (-δ)..δ, k1 s := intervalIntegral.integral_const_mul _ _
          _ ≤ ε / 2 := by
              have hε_nn : 0 ≤ ε := by
                have := abs_nonneg (g ⟨z.re - 0, z.im - 0⟩ - g z)
                linarith [hg_mod 0 0 (by simpa using hδ) (by simpa using hδ)]
              nlinarith
      · rw [ite_eq_right htl]
        have hbd := hbd_tail (-δ) δ (by linarith) (by linarith) (by linarith)
        have hε_nn : 0 ≤ ε := by
          have := abs_nonneg (g ⟨z.re - 0, z.im - 0⟩ - g z)
          linarith [hg_mod 0 0 (by simpa using hδ) (by simpa using hδ)]
        linarith [mul_le_of_le_one_right (by linarith : 0 ≤ 2 * M) hks_le1]
    exact (abs_add_le _ _).trans (by linarith [abs_add_le (∫ s in (-8 : ℝ)..(-δ), h_fn s) (∫ s in (-δ)..δ, h_fn s)])
  have ht_cont : Continuous (fun t : ℝ => ∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_ts _ _
  let Ctail := (2 * M) * ((∫ s in (-8 : ℝ)..(-δ), k1 s) + (∫ s in δ..8, k1 s))
  have hCt_le : Ctail ≤ (32 * M / δ) * (r1 / r2) ^ N := by
    calc Ctail = (2 * M) * ((∫ s in (-8 : ℝ)..(-δ), k1 s) + (∫ s in δ..8, k1 s)) := rfl
      _ ≤ (2 * M) * ((16 / δ) * (r1 / r2) ^ N) := mul_le_mul_of_nonneg_left hk1_tail_sum (by linarith)
      _ = (32 * M / δ) * (r1 / r2) ^ N := by ring
  have h12 := intervalIntegral.integral_add_adjacent_intervals (ht_cont.intervalIntegrable (μ := volume) (-8) (-δ)) (ht_cont.intervalIntegrable (μ := volume) (-δ) δ)
  have h123 := intervalIntegral.integral_add_adjacent_intervals (ht_cont.intervalIntegrable (μ := volume) (-8) δ) (ht_cont.intervalIntegrable (μ := volume) δ 8)
  have hbd_o : ∀ a b, -8 ≤ a → a ≤ b → b ≤ 8 →
      (∀ t ∈ Icc a b, |∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)| ≤ k1 t * (ε / 2 + 2 * M + Ctail)) →
      |∫ t in a..b, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)| ≤ (ε / 2 + 2 * M + Ctail) * ∫ t in a..b, k1 t := fun a b _ hab _ h => by
    calc _ ≤ ∫ t in a..b, |∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)| := by
            rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in a..b, k1 t * (ε / 2 + 2 * M + Ctail) := intervalIntegral.integral_mono_on hab (ht_cont.norm.intervalIntegrable (μ := volume) _ _)
            ((hk1_cont.mul continuous_const).intervalIntegrable (μ := volume) _ _) h
      _ = (ε / 2 + 2 * M + Ctail) * ∫ t in a..b, k1 t := by rw [intervalIntegral.integral_mul_const]; ring
  have hL := hbd_o (-8) (-δ) le_rfl (by linarith) (by linarith) fun t ht =>
    (hinner_bd t ⟨ht.1, by linarith [ht.2]⟩).trans (by
      have hkt := hk1_nn t (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩)
      split_ifs <;> nlinarith)
  have hR := hbd_o δ 8 (by linarith) (by linarith) le_rfl fun t ht =>
    (hinner_bd t ⟨by linarith [ht.1], ht.2⟩).trans (by
      have hkt := hk1_nn t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
      split_ifs <;> nlinarith)
  have hMid : |∫ t in (-δ)..δ, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)| ≤
      (ε / 2 + Ctail) * ∫ t in (-δ)..δ, k1 t := by
    calc _ ≤ ∫ t in (-δ)..δ, |∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)| := by
            rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ t in (-δ)..δ, k1 t * (ε / 2 + Ctail) := by
            refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (ht_cont.norm.intervalIntegrable _ _)
              ((hk1_cont.mul continuous_const).intervalIntegrable _ _) fun t ht => ?_
            have hlt : |t| < δ := abs_lt.mpr ht
            simpa [ite_eq_left hlt] using hinner_bd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      _ = (ε / 2 + Ctail) * ∫ t in (-δ)..δ, k1 t := by rw [intervalIntegral.integral_mul_const]; ring
  have hsum_k1 : (∫ t in (-8 : ℝ)..(-δ), k1 t) + (∫ t in (-δ)..δ, k1 t) + (∫ t in δ..8, k1 t) = 1 := by
    have ha := intervalIntegral.integral_add_adjacent_intervals (hk1_cont.intervalIntegrable (μ := volume) (-8) (-δ)) (hk1_cont.intervalIntegrable (μ := volume) (-δ) δ)
    have hb := intervalIntegral.integral_add_adjacent_intervals (hk1_cont.intervalIntegrable (μ := volume) (-8) δ) (hk1_cont.intervalIntegrable (μ := volume) δ 8)
    linarith [hk1_int]
  have hCt_nn : 0 ≤ Ctail := by
    dsimp [Ctail]; refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
    · exact intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun s hs => hk1_nn s (abs_le.mpr ⟨hs.1, by linarith [hs.2]⟩)
    · exact intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun s hs => hk1_nn s (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  have hε_nn : 0 ≤ ε := by
    have := abs_nonneg (g ⟨z.re - 0, z.im - 0⟩ - g z)
    linarith [hg_mod 0 0 (by simpa using hδ) (by simpa using hδ)]
  have hsum_eq : |∫ t in (-8 : ℝ)..8, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)| ≤
      (ε / 2 + Ctail) + (2 * M) * ((∫ t in (-8 : ℝ)..(-δ), k1 t) + (∫ t in δ..8, k1 t)) := by
    rw [← h123, ← h12]
    have ha := abs_add_le (∫ t in (-8 : ℝ)..(-δ), ∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z))
      (∫ t in (-δ)..δ, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z))
    have hb := abs_add_le ((∫ t in (-8 : ℝ)..(-δ), ∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)) +
      (∫ t in (-δ)..δ, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z)))
      (∫ t in δ..8, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * (g ⟨z.re - t, z.im - s⟩ - g z))
    nlinarith
  linarith [show (64 * M / δ) * (r1 / r2) ^ N = 2 * ((32 * M / δ) * (r1 / r2) ^ N) by ring]

private lemma poly2d_deriv_conv_x {k1 : ℝ → ℝ} (hk1_cont : Continuous k1)
    {ψ : ℂ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_supp : ∀ w : ℂ, (7 / 2 : ℝ) ≤ |w.re| ∨ (7 / 2 : ℝ) ≤ |w.im| → ψ w = 0)
    (hψ_supp_d : ∀ w : ℂ, 12 < w.re ^ 2 + w.im ^ 2 → fderiv ℝ ψ w 1 = 0 ∧ fderiv ℝ ψ w Complex.I = 0)
    {M : ℝ} (_hM_pos : 0 < M)
    (hbd : ∀ w : ℂ, |fderiv ℝ ψ w 1| ≤ M ∧ |fderiv ℝ ψ w Complex.I| ≤ M)
    {p : ℂ → ℝ} (hp_def : ∀ w : ℂ, p w = ∫ u in (-4 : ℝ)..4, ∫ v in (-4 : ℝ)..4, k1 (w.re - u) * k1 (w.im - v) * ψ ⟨u, v⟩)
    {z : ℂ} (hnm : ‖z‖ < 2.1) (hp_d : DifferentiableAt ℝ p z) :
    fderiv ℝ p z 1 = (∫ u in (-4 : ℝ)..4, ∫ v in (-4 : ℝ)..4, k1 (z.re - u) * k1 (z.im - v) * fderiv ℝ ψ ⟨u, v⟩ 1) := by
  let ψx : ℂ → ℝ := fun w => fderiv ℝ ψ w 1
  have hψ_d : Differentiable ℝ ψ := hψ_cd.differentiable one_ne_zero
  have hψx_c : Continuous ψx := (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (hψ_cd.continuous_fderiv one_ne_zero)
  have hmk_c : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := Complex.equivRealProdCLM.symm.continuous
  have hψ_supp_x : ∀ w : ℂ, (7 / 2 : ℝ) ≤ |w.re| ∨ (7 / 2 : ℝ) ≤ |w.im| → ψx w = 0 := fun w hw => by
    by_cases h12 : 12 < w.re ^ 2 + w.im ^ 2
    · exact (hψ_supp_d w h12).1
    · exfalso; rcases hw with h | h
      · have : (7 / 2 : ℝ) ^ 2 ≤ w.re ^ 2 := by nlinarith only [h, sq_abs w.re]
        nlinarith only [this, sq_nonneg w.im, h12]
      · have : (7 / 2 : ℝ) ^ 2 ≤ w.im ^ 2 := by nlinarith only [h, sq_abs w.im]
        nlinarith only [this, sq_nonneg w.re, h12]
  obtain ⟨BK, hBK⟩ := (isCompact_Icc (a := (-8 : ℝ)) (b := 8)).exists_bound_of_continuousOn hk1_cont.continuousOn
  let B : ℝ := max BK 0
  have hK_bd : ∀ t ∈ Icc (-8 : ℝ) 8, |k1 t| ≤ B := fun t ht => by
    have h := hBK t ht; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hl : HasDerivAt (fun a : ℝ => p (z + (a : ℂ))) (fderiv ℝ p z 1) 0 := by
    have h1 : HasDerivAt (fun a : ℝ => z + (a : ℂ)) (1 : ℂ) 0 :=
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z).congr_deriv (by simp)
    have hfa : HasFDerivAt p (fderiv ℝ p z) (z + ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, add_zero]; exact hp_d.hasFDerivAt
    exact hfa.comp_hasDerivAt 0 h1
  have hev : (fun a : ℝ => p (z + (a : ℂ))) =ᶠ[nhds 0]
      fun a : ℝ => ∫ t in (-8 : ℝ)..8, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψ ⟨z.re + a - t, z.im - s⟩ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 0.4 by norm_num)] with a ha
    have hmem : ‖z + (a : ℂ)‖ ≤ 2.5 := by
      have : |a| < 0.4 := by simpa [Real.dist_eq] using ha
      exact (norm_add_le z (a : ℂ)).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
    rw [hp_def, poly2d_conv_repr hk1_cont hψ_cd.continuous hψ_supp hmem]
    simp [Complex.add_re, Complex.add_im]
  have hinner_d : ∀ t a : ℝ,
      HasDerivAt (fun r : ℝ => ∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψ ⟨z.re + r - t, z.im - s⟩)
        (∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψx ⟨z.re + a - t, z.im - s⟩) a := fun t a => by
    have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r s => k1 t * k1 s * ψ ⟨z.re + r - t, z.im - s⟩)
      (F' := fun r s => k1 t * k1 s * ψx ⟨z.re + r - t, z.im - s⟩)
      (μ := volume.restrict (Ioc (-8 : ℝ) 8))
      (x₀ := a) (s := Metric.ball a 1) (Metric.ball_mem_nhds a one_pos)
      (bound := fun _ => |k1 t| * B * M)
      (Eventually.of_forall fun r => ((continuous_const.mul hk1_cont).mul (hψ_cd.continuous.comp (hmk_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))).aestronglyMeasurable)
      (((continuous_const.mul hk1_cont).mul (hψ_cd.continuous.comp (hmk_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (((continuous_const.mul hk1_cont).mul (hψx_c.comp (hmk_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs r _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hK_bd s (Ioc_subset_Icc_self hs)) (abs_nonneg _))
          (hbd ⟨z.re + r - t, z.im - s⟩).1 (abs_nonneg _) (mul_nonneg (abs_nonneg _) (le_max_right _ _)))
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ r _ => by
        have hl1 : HasDerivAt (fun u : ℝ => (⟨z.re + u - t, z.im - s⟩ : ℂ)) 1 r := by
          have he : (fun u : ℝ => (⟨z.re + u - t, z.im - s⟩ : ℂ)) = fun u : ℝ => (z.re + u - t : ℂ) + (z.im - s : ℂ) * Complex.I :=
            funext fun u => Complex.ext (by simp) (by simp)
          rw [he]; simpa using (((hasDerivAt_id r).const_add z.re).sub_const t).ofReal_comp.add_const ((z.im - s : ℂ) * Complex.I)
        exact (((hψ_d ⟨z.re + r - t, z.im - s⟩).hasFDerivAt.comp_hasDerivAt r hl1).const_mul (k1 t * k1 s)))
    rw [show (fun r => ∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψ ⟨z.re + r - t, z.im - s⟩) =
        fun r => ∫ s in Ioc (-8 : ℝ) 8, k1 t * k1 s * ψ ⟨z.re + r - t, z.im - s⟩ from
      funext fun r => intervalIntegral.integral_of_le (by norm_num)]
    exact hhd.2.congr_deriv (intervalIntegral.integral_of_le (by norm_num)).symm
  have houter := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r t => ∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψ ⟨z.re + r - t, z.im - s⟩)
    (F' := fun r t => ∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψx ⟨z.re + r - t, z.im - s⟩)
    (μ := volume.restrict (Ioc (-8 : ℝ) 8))
    (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 one_pos)
    (bound := fun _ => 16 * (B * B * M))
    (Eventually.of_forall fun r =>
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (((hk1_cont.comp continuous_fst).mul (hk1_cont.comp continuous_snd)).mul
          (hψ_cd.continuous.comp (hmk_c.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))))) _ _).aestronglyMeasurable)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((hk1_cont.comp continuous_fst).mul (hk1_cont.comp continuous_snd)).mul
        (hψ_cd.continuous.comp (hmk_c.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))))) _ _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((hk1_cont.comp continuous_fst).mul (hk1_cont.comp continuous_snd)).mul
        (hψx_c.comp (hmk_c.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))))) _ _).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht r _ => by
      calc ‖∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψx ⟨z.re + r - t, z.im - s⟩‖
          ≤ ∫ s in (-8 : ℝ)..8, ‖k1 t * k1 s * ψx ⟨z.re + r - t, z.im - s⟩‖ :=
            intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by norm_num)
        _ ≤ ∫ _s in (-8 : ℝ)..8, (B * B * M) :=
            intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
              ((((continuous_const.mul hk1_cont).mul (hψx_c.comp (hmk_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))).norm).intervalIntegrable (μ := volume) _ _)
              (intervalIntegrable_const (μ := volume)) fun s hs => by
                rw [Real.norm_eq_abs, abs_mul, abs_mul]
                exact mul_le_mul (mul_le_mul (hK_bd t (Ioc_subset_Icc_self ht)) (hK_bd s hs) (abs_nonneg _) (le_max_right _ _))
                  (hbd ⟨z.re + r - t, z.im - s⟩).1 (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
        _ = 16 * (B * B * M) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ r _ => hinner_d t r)
  have hres := (houter.2.congr_of_eventuallyEq (by
    filter_upwards [hev] with a ha; rw [ha, intervalIntegral.integral_of_le (by norm_num)])).unique hl
  rw [← hres, ← intervalIntegral.integral_of_le (by norm_num),
    poly2d_conv_repr hk1_cont hψx_c hψ_supp_x (by linarith : ‖z‖ ≤ 2.5)]
  simp

private lemma poly2d_deriv_conv_y {k1 : ℝ → ℝ} (hk1_cont : Continuous k1)
    {ψ : ℂ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_supp : ∀ w : ℂ, (7 / 2 : ℝ) ≤ |w.re| ∨ (7 / 2 : ℝ) ≤ |w.im| → ψ w = 0)
    (hψ_supp_d : ∀ w : ℂ, 12 < w.re ^ 2 + w.im ^ 2 → fderiv ℝ ψ w 1 = 0 ∧ fderiv ℝ ψ w Complex.I = 0)
    {M : ℝ} (_hM_pos : 0 < M)
    (hbd : ∀ w : ℂ, |fderiv ℝ ψ w 1| ≤ M ∧ |fderiv ℝ ψ w Complex.I| ≤ M)
    {p : ℂ → ℝ} (hp_def : ∀ w : ℂ, p w = ∫ u in (-4 : ℝ)..4, ∫ v in (-4 : ℝ)..4, k1 (w.re - u) * k1 (w.im - v) * ψ ⟨u, v⟩)
    {z : ℂ} (hnm : ‖z‖ < 2.1) (hp_d : DifferentiableAt ℝ p z) :
    fderiv ℝ p z Complex.I = (∫ u in (-4 : ℝ)..4, ∫ v in (-4 : ℝ)..4, k1 (z.re - u) * k1 (z.im - v) * fderiv ℝ ψ ⟨u, v⟩ Complex.I) := by
  let ψy : ℂ → ℝ := fun w => fderiv ℝ ψ w Complex.I
  have hψ_d : Differentiable ℝ ψ := hψ_cd.differentiable one_ne_zero
  have hψy_c : Continuous ψy := (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (hψ_cd.continuous_fderiv one_ne_zero)
  have hmk_c : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := Complex.equivRealProdCLM.symm.continuous
  have hψ_supp_y : ∀ w : ℂ, (7 / 2 : ℝ) ≤ |w.re| ∨ (7 / 2 : ℝ) ≤ |w.im| → ψy w = 0 := fun w hw => by
    by_cases h12 : 12 < w.re ^ 2 + w.im ^ 2
    · exact (hψ_supp_d w h12).2
    · exfalso; rcases hw with h | h
      · have : (7 / 2 : ℝ) ^ 2 ≤ w.re ^ 2 := by nlinarith only [h, sq_abs w.re]
        nlinarith only [this, sq_nonneg w.im, h12]
      · have : (7 / 2 : ℝ) ^ 2 ≤ w.im ^ 2 := by nlinarith only [h, sq_abs w.im]
        nlinarith only [this, sq_nonneg w.re, h12]
  obtain ⟨BK, hBK⟩ := (isCompact_Icc (a := (-8 : ℝ)) (b := 8)).exists_bound_of_continuousOn hk1_cont.continuousOn
  let B : ℝ := max BK 0
  have hK_bd : ∀ t ∈ Icc (-8 : ℝ) 8, |k1 t| ≤ B := fun t ht => by
    have h := hBK t ht; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hl : HasDerivAt (fun a : ℝ => p (z + Complex.I * (a : ℂ))) (fderiv ℝ p z Complex.I) 0 := by
    have h1 : HasDerivAt (fun a : ℝ => z + Complex.I * (a : ℂ)) Complex.I 0 :=
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z).congr_deriv (by simp)
    have hfa : HasFDerivAt p (fderiv ℝ p z) (z + Complex.I * ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hp_d.hasFDerivAt
    exact hfa.comp_hasDerivAt 0 h1
  have hev : (fun a : ℝ => p (z + Complex.I * (a : ℂ))) =ᶠ[nhds 0]
      fun a : ℝ => ∫ t in (-8 : ℝ)..8, ∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψ ⟨z.re - t, z.im + a - s⟩ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 0.4 by norm_num)] with a ha
    have hmem : ‖z + Complex.I * (a : ℂ)‖ ≤ 2.5 := by
      have : |a| < 0.4 := by simpa [Real.dist_eq] using ha
      exact (norm_add_le z (Complex.I * (a : ℂ))).trans (by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith)
    rw [hp_def, poly2d_conv_repr hk1_cont hψ_cd.continuous hψ_supp hmem]
    simp [Complex.add_re, Complex.add_im]
  have hinner_d : ∀ t a : ℝ,
      HasDerivAt (fun r : ℝ => ∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψ ⟨z.re - t, z.im + r - s⟩)
        (∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψy ⟨z.re - t, z.im + a - s⟩) a := fun t a => by
    have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r s => k1 t * k1 s * ψ ⟨z.re - t, z.im + r - s⟩)
      (F' := fun r s => k1 t * k1 s * ψy ⟨z.re - t, z.im + r - s⟩)
      (μ := volume.restrict (Ioc (-8 : ℝ) 8))
      (x₀ := a) (s := Metric.ball a 1) (Metric.ball_mem_nhds a one_pos)
      (bound := fun _ => |k1 t| * B * M)
      (Eventually.of_forall fun r => ((continuous_const.mul hk1_cont).mul (hψ_cd.continuous.comp (hmk_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))).aestronglyMeasurable)
      (((continuous_const.mul hk1_cont).mul (hψ_cd.continuous.comp (hmk_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (((continuous_const.mul hk1_cont).mul (hψy_c.comp (hmk_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs r _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hK_bd s (Ioc_subset_Icc_self hs)) (abs_nonneg _))
          (hbd ⟨z.re - t, z.im + r - s⟩).2 (abs_nonneg _) (mul_nonneg (abs_nonneg _) (le_max_right _ _)))
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ r _ => by
        have hl1 : HasDerivAt (fun u : ℝ => (⟨z.re - t, z.im + u - s⟩ : ℂ)) Complex.I r := by
          have he : (fun u : ℝ => (⟨z.re - t, z.im + u - s⟩ : ℂ)) = fun u : ℝ => (z.re - t : ℂ) + (z.im + u - s : ℂ) * Complex.I :=
            funext fun u => Complex.ext (by simp) (by simp)
          rw [he]; simpa using ((((hasDerivAt_id r).const_add z.im).sub_const s).ofReal_comp.mul_const Complex.I).const_add (z.re - t : ℂ)
        exact (((hψ_d ⟨z.re - t, z.im + r - s⟩).hasFDerivAt.comp_hasDerivAt r hl1).const_mul (k1 t * k1 s)))
    rw [show (fun r => ∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψ ⟨z.re - t, z.im + r - s⟩) =
        fun r => ∫ s in Ioc (-8 : ℝ) 8, k1 t * k1 s * ψ ⟨z.re - t, z.im + r - s⟩ from
      funext fun r => intervalIntegral.integral_of_le (by norm_num)]
    exact hhd.2.congr_deriv (intervalIntegral.integral_of_le (by norm_num)).symm
  have houter := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r t => ∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψ ⟨z.re - t, z.im + r - s⟩)
    (F' := fun r t => ∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψy ⟨z.re - t, z.im + r - s⟩)
    (μ := volume.restrict (Ioc (-8 : ℝ) 8))
    (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 one_pos)
    (bound := fun _ => 16 * (B * B * M))
    (Eventually.of_forall fun r =>
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (((hk1_cont.comp continuous_fst).mul (hk1_cont.comp continuous_snd)).mul
          (hψ_cd.continuous.comp (hmk_c.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))))) _ _).aestronglyMeasurable)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((hk1_cont.comp continuous_fst).mul (hk1_cont.comp continuous_snd)).mul
        (hψ_cd.continuous.comp (hmk_c.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))))) _ _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((hk1_cont.comp continuous_fst).mul (hk1_cont.comp continuous_snd)).mul
        (hψy_c.comp (hmk_c.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))))) _ _).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht r _ => by
      calc ‖∫ s in (-8 : ℝ)..8, k1 t * k1 s * ψy ⟨z.re - t, z.im + r - s⟩‖
          ≤ ∫ s in (-8 : ℝ)..8, ‖k1 t * k1 s * ψy ⟨z.re - t, z.im + r - s⟩‖ :=
            intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by norm_num)
        _ ≤ ∫ _s in (-8 : ℝ)..8, (B * B * M) :=
            intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
              ((((continuous_const.mul hk1_cont).mul (hψy_c.comp (hmk_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))).norm).intervalIntegrable (μ := volume) _ _)
              (intervalIntegrable_const (μ := volume)) fun s hs => by
                rw [Real.norm_eq_abs, abs_mul, abs_mul]
                exact mul_le_mul (mul_le_mul (hK_bd t (Ioc_subset_Icc_self ht)) (hK_bd s hs) (abs_nonneg _) (le_max_right _ _))
                  (hbd ⟨z.re - t, z.im + r - s⟩).2 (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
        _ = 16 * (B * B * M) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ r _ => hinner_d t r)
  have hres := (houter.2.congr_of_eventuallyEq (by
    filter_upwards [hev] with a ha; rw [ha, intervalIntegral.integral_of_le (by norm_num)])).unique hl
  rw [← hres, ← intervalIntegral.integral_of_le (by norm_num),
    poly2d_conv_repr hk1_cont hψy_c hψ_supp_y (by linarith : ‖z‖ ≤ 2.5)]
  simp

private lemma poly2d_deriv_conv_dir {k1 : ℝ → ℝ} (hk1_cont : Continuous k1)
    {ψ : ℂ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_supp : ∀ w : ℂ, (7 / 2 : ℝ) ≤ |w.re| ∨ (7 / 2 : ℝ) ≤ |w.im| → ψ w = 0)
    (hψ_supp_d : ∀ w : ℂ, 12 < w.re ^ 2 + w.im ^ 2 → fderiv ℝ ψ w 1 = 0 ∧ fderiv ℝ ψ w Complex.I = 0)
    {M : ℝ} (hM_pos : 0 < M)
    (hbd : ∀ w : ℂ, |fderiv ℝ ψ w 1| ≤ M ∧ |fderiv ℝ ψ w Complex.I| ≤ M)
    {p : ℂ → ℝ} (hp_def : ∀ w : ℂ, p w = ∫ u in (-4 : ℝ)..4, ∫ v in (-4 : ℝ)..4, k1 (w.re - u) * k1 (w.im - v) * ψ ⟨u, v⟩)
    {z : ℂ} (hnm : ‖z‖ < 2.1) (hp_d : DifferentiableAt ℝ p z) :
    fderiv ℝ p z 1 = (∫ u in (-4 : ℝ)..4, ∫ v in (-4 : ℝ)..4, k1 (z.re - u) * k1 (z.im - v) * fderiv ℝ ψ ⟨u, v⟩ 1) ∧
    fderiv ℝ p z Complex.I = (∫ u in (-4 : ℝ)..4, ∫ v in (-4 : ℝ)..4, k1 (z.re - u) * k1 (z.im - v) * fderiv ℝ ψ ⟨u, v⟩ Complex.I) := by
  have hx := poly2d_deriv_conv_x hk1_cont hψ_cd hψ_supp hψ_supp_d hM_pos hbd hp_def hnm hp_d
  have hy := poly2d_deriv_conv_y hk1_cont hψ_cd hψ_supp hψ_supp_d hM_pos hbd hp_def hnm hp_d
  exact ⟨hx, hy⟩

private lemma poly2d_supp_of_12 {g : ℂ → ℝ}
    (hg : ∀ w : ℂ, 12 < w.re ^ 2 + w.im ^ 2 → g w = 0) :
    ∀ w : ℂ, (7 / 2 : ℝ) ≤ |w.re| ∨ (7 / 2 : ℝ) ≤ |w.im| → g w = 0 := fun w hw => by
  by_cases h12 : 12 < w.re ^ 2 + w.im ^ 2
  · exact hg w h12
  · exfalso; rcases hw with h | h
    · have : (7 / 2 : ℝ) ^ 2 ≤ w.re ^ 2 := by nlinarith only [h, sq_abs w.re]
      nlinarith only [this, sq_nonneg w.im, h12]
    · have : (7 / 2 : ℝ) ^ 2 ≤ w.im ^ 2 := by nlinarith only [h, sq_abs w.im]
      nlinarith only [this, sq_nonneg w.re, h12]

private lemma poly2d_mod_box {g : ℂ → ℝ} {δ ε : ℝ}
    (hmod : ∀ p ∈ Icc (-10 : ℝ) 10 ×ˢ Icc (-10 : ℝ) 10, ∀ q ∈ Icc (-10 : ℝ) 10 ×ˢ Icc (-10 : ℝ) 10,
      dist p q < δ → dist (g ⟨p.1, p.2⟩) (g ⟨q.1, q.2⟩) < ε / 2)
    {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 2) (t s : ℝ) (ht : |t| < δ) (hs : |s| < δ)
    (hδ1 : δ ≤ 1) :
    |g ⟨w.re - t, w.im - s⟩ - g w| ≤ ε / 2 := by
  have hnm : ‖w‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hwr := abs_le.mp ((Complex.abs_re_le_norm w).trans hnm)
  have hwi := abs_le.mp ((Complex.abs_im_le_norm w).trans hnm)
  have htl := abs_lt.mp ht; have hsl := abs_lt.mp hs
  have hd : dist (w.re - t, w.im - s) (w.re, w.im) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_neg]
    exact max_lt ht hs
  have hlt := hmod (w.re - t, w.im - s) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    (w.re, w.im) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ hd
  rw [Real.dist_eq] at hlt; exact hlt.le

private lemma landau_k1_exists {δ M ε : ℝ} (hδ : 0 < δ) (hδ_le1 : δ ≤ 1)
    (_hM_pos : 0 < M) (hε : 0 < ε) :
    ∃ (k1 : ℝ → ℝ) (N : ℕ) (r1 r2 : ℝ) (α : ℕ → ℝ → ℝ),
      Continuous k1 ∧ (∀ t, |t| ≤ 8 → 0 ≤ k1 t) ∧ (∫ t in (-8 : ℝ)..8, k1 t = 1) ∧
      (∫ t in (-8 : ℝ)..(-δ), k1 t) + (∫ t in δ..8, k1 t) ≤ (16 / δ) * (r1 / r2) ^ N ∧
      (64 * M / δ) * (r1 / r2) ^ N ≤ ε / 2 ∧
      (∀ x u : ℝ, k1 (x - u) = ∑ i ∈ Finset.range (2 * N + 1), α i u * x ^ i) ∧
      (∀ i, Continuous (α i)) := by
  let p1 : ℕ → ℝ → ℝ := fun N t => (1 - t ^ 2 / 64) ^ N
  let I1 : ℕ → ℝ := fun N => ∫ t in (-8 : ℝ)..8, p1 N t
  have hp1_nn : ∀ N t, |t| ≤ 8 → 0 ≤ p1 N t := fun N t ht =>
    pow_nonneg (by
      have : t ^ 2 ≤ 64 := by nlinarith [sq_abs t, abs_nonneg t]
      linarith) N
  have hp1_cont : ∀ N, Continuous (p1 N) := fun N =>
    (continuous_const.sub ((continuous_pow 2).div_const 64)).pow N
  have hI1_pos : ∀ N, 0 < I1 N := fun N =>
    intervalIntegral.integral_pos (by norm_num) (hp1_cont N).continuousOn
      (fun t ht => hp1_nn N t (abs_le.mpr ⟨ht.1.le, ht.2⟩)) ⟨0, ⟨by norm_num, by norm_num⟩, by dsimp [p1]; norm_num⟩
  let r1 : ℝ := 1 - δ ^ 2 / 64
  let r2 : ℝ := 1 - (δ / 2) ^ 2 / 64
  have hr1_pos : 0 < r1 := by dsimp [r1]; nlinarith
  have hr1_lt_r2 : r1 < r2 := by dsimp [r1, r2]; nlinarith
  have hI1_lb : ∀ N, δ * r2 ^ N ≤ I1 N := fun N => by
    calc δ * r2 ^ N = ∫ _t in (-δ / 2)..(δ / 2), r2 ^ N := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in (-δ / 2)..(δ / 2), p1 N t := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ((hp1_cont N).intervalIntegrable _ _) fun t ⟨h1, h2⟩ => ?_
            have ht2 : t ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith
            exact pow_le_pow_left₀ (by linarith [hr1_pos, hr1_lt_r2]) (by dsimp [r2]; linarith) N
      _ ≤ I1 N := by
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              ((hp1_cont N).intervalIntegrable (μ := volume) (-8) (-δ / 2))
              ((hp1_cont N).intervalIntegrable (μ := volume) (-δ / 2) (δ / 2))
            have h2 := intervalIntegral.integral_add_adjacent_intervals
              ((hp1_cont N).intervalIntegrable (μ := volume) (-8) (δ / 2))
              ((hp1_cont N).intervalIntegrable (μ := volume) (δ / 2) 8)
            have ha : 0 ≤ ∫ t in (-8 : ℝ)..(-δ / 2), p1 N t :=
              intervalIntegral.integral_nonneg (μ := volume) (by linarith)
                fun t ht => hp1_nn N t (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩)
            have hb : 0 ≤ ∫ t in (δ / 2)..8, p1 N t :=
              intervalIntegral.integral_nonneg (μ := volume) (by linarith)
                fun t ht => hp1_nn N t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
            have htot : (∫ t in (-8 : ℝ)..(-δ / 2), p1 N t) + (∫ t in (-δ / 2)..(δ / 2), p1 N t) + (∫ t in (δ / 2)..8, p1 N t) = I1 N := by
              dsimp only [I1]; linarith
            linarith
  have htail_tend : Tendsto (fun N : ℕ => (64 * M / δ) * (r1 / r2) ^ N) atTop (nhds 0) := by
    have hlt1 : r1 / r2 < 1 := (div_lt_one (lt_trans hr1_pos hr1_lt_r2)).mpr hr1_lt_r2
    have hnn : 0 ≤ r1 / r2 := (div_pos hr1_pos (lt_trans hr1_pos hr1_lt_r2)).le
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1).const_mul (64 * M / δ)
  obtain ⟨N, hN⟩ := (htail_tend.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))).exists
  let k1 : ℝ → ℝ := fun t => p1 N t / I1 N
  have hk1_nn : ∀ t, |t| ≤ 8 → 0 ≤ k1 t := fun t ht => div_nonneg (hp1_nn N t ht) (hI1_pos N).le
  have hk1_int : ∫ t in (-8 : ℝ)..8, k1 t = 1 := by
    dsimp [k1]; rw [intervalIntegral.integral_div, div_self (hI1_pos N).ne']
  have hk1_cont : Continuous k1 := (hp1_cont N).div_const _
  have htail_k1 : ∀ (a b : ℝ), -8 ≤ a → a ≤ b → b ≤ 8 → (∀ t ∈ Icc a b, δ ≤ |t|) →
      (∫ t in a..b, k1 t) ≤ (b - a) * (r1 ^ N / I1 N) := fun a b ha hab hb hge => by
    calc (∫ t in a..b, k1 t) ≤ ∫ _t in a..b, (r1 ^ N / I1 N) :=
            intervalIntegral.integral_mono_on hab (hk1_cont.intervalIntegrable _ _) intervalIntegrable_const fun t ht =>
              div_le_div_of_nonneg_right (pow_le_pow_left₀
                (by have hlo : -8 ≤ t := by linarith [ht.1]
                    have hhi : t ≤ 8 := by linarith [ht.2]
                    have hsq : t ^ 2 ≤ 64 := by nlinarith
                    linarith)
                (by have hgd := hge t ht
                    have hsq : δ ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
                    dsimp [r1]; linarith) N) (hI1_pos N).le
      _ = (b - a) * (r1 ^ N / I1 N) := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hk1_tail_sum : (∫ t in (-8 : ℝ)..(-δ), k1 t) + (∫ t in δ..8, k1 t) ≤ (16 / δ) * (r1 / r2) ^ N := by
    have h1 := htail_k1 (-8) (-δ) le_rfl (by linarith) (by linarith) (fun t ht => by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
    have h2 := htail_k1 δ 8 (by linarith) (by linarith) le_rfl (fun t ht => by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
    have h3 : r1 ^ N / I1 N ≤ r1 ^ N / (δ * r2 ^ N) :=
      div_le_div_of_nonneg_left (pow_nonneg hr1_pos.le N) (mul_pos hδ (pow_pos (lt_trans hr1_pos hr1_lt_r2) N)) (hI1_lb N)
    calc (∫ t in (-8 : ℝ)..(-δ), k1 t) + (∫ t in δ..8, k1 t)
        ≤ 16 * (r1 ^ N / I1 N) := by linarith [mul_nonneg (show 0 ≤ r1 ^ N / I1 N from div_nonneg (pow_nonneg hr1_pos.le N) (hI1_pos N).le) hδ.le]
      _ ≤ 16 * (r1 ^ N / (δ * r2 ^ N)) := by gcongr
      _ = (16 / δ) * (r1 / r2) ^ N := by rw [div_pow]; ring
  let α : ℕ → ℝ → ℝ := fun i u =>
    (I1 N)⁻¹ * ∑ a ∈ Finset.range (N + 1),
      if i ≤ 2 * a then (N.choose a : ℝ) * (-(1 / 64 : ℝ)) ^ a * ((2 * a).choose i : ℝ) * (-u) ^ (2 * a - i) else 0
  have hk1_exp : ∀ x u : ℝ, k1 (x - u) = ∑ i ∈ Finset.range (2 * N + 1), α i u * x ^ i := fun x u => by
    dsimp only [k1, p1]
    rw [div_eq_inv_mul, show 1 - (x - u) ^ 2 / 64 = (-(1 / 64 : ℝ)) * (x - u) ^ 2 + 1 by ring, add_pow, Finset.mul_sum]
    have hterm : ∀ a ∈ Finset.range (N + 1),
        ((-(1 / 64 : ℝ)) * (x - u) ^ 2) ^ a * (1 : ℝ) ^ (N - a) * (N.choose a : ℝ) =
        ∑ i ∈ Finset.range (2 * N + 1),
          (if i ≤ 2 * a then (N.choose a : ℝ) * (-(1 / 64 : ℝ)) ^ a * ((2 * a).choose i : ℝ) * (-u) ^ (2 * a - i) else 0) * x ^ i := by
      intro a ha
      have haN : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [one_pow, mul_one, mul_pow, ← pow_mul, show x - u = x + (-u) by ring, add_pow, Finset.mul_sum, Finset.sum_mul]
      rw [show (∑ i ∈ Finset.range (2 * N + 1),
            (if i ≤ 2 * a then (N.choose a : ℝ) * (-(1 / 64 : ℝ)) ^ a * ((2 * a).choose i : ℝ) * (-u) ^ (2 * a - i) else 0) * x ^ i) =
          ∑ i ∈ Finset.range (2 * a + 1),
            (N.choose a : ℝ) * (-(1 / 64 : ℝ)) ^ a * ((2 * a).choose i : ℝ) * (-u) ^ (2 * a - i) * x ^ i by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * a + 1 ≤ 2 * N + 1))]
        · refine Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
        · intro i _ hi; rw [ite_eq_right (by intro h; exact hi (Finset.mem_range.mpr (by omega))), zero_mul]]
      refine Finset.sum_congr rfl fun i _ => by ring
    trans (I1 N)⁻¹ * ∑ a ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (2 * N + 1),
        (if i ≤ 2 * a then (N.choose a : ℝ) * (-(1 / 64 : ℝ)) ^ a * ((2 * a).choose i : ℝ) * (-u) ^ (2 * a - i) else 0) * x ^ i
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a ha => by rw [hterm a ha]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [α]; rw [← Finset.sum_mul, mul_assoc]
  have hα_cont : ∀ i, Continuous (α i) := fun i =>
    continuous_const.mul (cont_finset_sum (Finset.range (N + 1))
      (fun a u => if i ≤ 2 * a then (N.choose a : ℝ) * (-(1 / 64 : ℝ)) ^ a * ((2 * a).choose i : ℝ) * (-u) ^ (2 * a - i) else 0)
      fun a _ => by
        by_cases h : i ≤ 2 * a
        · simp only [ite_eq_left h]; exact continuous_const.mul (continuous_neg.pow _)
        · simp only [ite_eq_right h]; exact continuous_const)
  exact ⟨k1, N, r1, r2, α, hk1_cont, hk1_nn, hk1_int, hk1_tail_sum, hN, hk1_exp, hα_cont⟩

/-- 2D `C^1` approximation of a `C^1` function on `closedBall 0 2` by a real polynomial in `(z.re, z.im)`
    using the Landau kernel `c_N (1 - ((x-u)^2 + (y-v)^2)/100)^N` on `[-4, 4]^2`! -/
theorem poly2d_c1_approx {φ : ℂ → ℝ} (hcd : ContDiff ℝ 1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ → ℝ,
      (∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ), ∀ z : ℂ, p z = ∑ k ∈ S, c k * z.re ^ k.1 * z.im ^ k.2) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 2,
        |p z - φ z| ≤ ε ∧ |fderiv ℝ p z 1 - fderiv ℝ φ z 1| ≤ ε ∧
        |fderiv ℝ p z Complex.I - fderiv ℝ φ z Complex.I| ≤ ε) := by
  -- Use a smooth cutoff `χ` equal to `1` on `closedBall 0 2.5` and `0` outside `ball 0 3.5`
  -- so `ψ = χ * φ` is `C^1` with compact support in `[-3.5, 3.5]^2`!
  let χ : ℝ → ℝ := fun r => if r ≤ 0 then 0 else if r ≥ 1 then 1 else
    Real.exp (-1 / r) / (Real.exp (-1 / r) + Real.exp (-1 / (1 - r)))
  have hχ_cd : ContDiff ℝ 1 χ := by
    let g := fun x => expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1 - x))
    have heq : χ = g := funext fun x => by
      dsimp only [χ, g]
      by_cases h0 : x ≤ 0
      · rw [ite_eq_left h0, expNegInvGlue.zero_of_nonpos h0, zero_div]
      · rw [ite_eq_right h0]; push Not at h0
        by_cases h1 : 1 ≤ x
        · rw [ite_eq_left h1, expNegInvGlue.zero_of_nonpos (by linarith : 1 - x ≤ 0), add_zero,
            div_self (expNegInvGlue.pos_of_pos h0).ne']
        · rw [ite_eq_right h1]; push Not at h1
          simp only [expNegInvGlue, ite_eq_right (not_le_of_gt h0), ite_eq_right (not_le_of_gt (sub_pos.mpr h1)), neg_div, one_div]
    rw [heq]
    have hden_pos : ∀ x : ℝ, 0 < expNegInvGlue x + expNegInvGlue (1 - x) := fun x => by
      by_cases h : x ≤ 0
      · linarith [expNegInvGlue.nonneg x, expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith)]
      · linarith [expNegInvGlue.pos_of_pos (lt_of_not_ge h), expNegInvGlue.nonneg (1 - x)]
    have hglue : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff (n := 1)
    exact hglue.div (hglue.add (hglue.comp (contDiff_const.sub contDiff_id))) fun x => (hden_pos x).ne'
  let cut : ℂ → ℝ := fun z => χ ((12 - (z.re ^ 2 + z.im ^ 2)) / 5)
  have hcut_cd : ContDiff ℝ 1 cut :=
    hχ_cd.comp (((contDiff_const.sub ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))).div_const 5))
  have hcut_one : ∀ z ∈ Metric.closedBall (0 : ℂ) (5 / 2), cut z = 1 := fun z hz => by
    have hnorm : ‖z‖ ≤ 5 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hsq : z.re ^ 2 + z.im ^ 2 ≤ 25 / 4 := by
      have : ‖z‖ ^ 2 ≤ 25 / 4 := by nlinarith [norm_nonneg z]
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    dsimp only [cut, χ]
    rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
  have hcut_zero : ∀ z : ℂ, 12 ≤ z.re ^ 2 + z.im ^ 2 → cut z = 0 := fun z hz => by
    dsimp only [cut, χ]; rw [ite_eq_left (by linarith)]
  let ψ : ℂ → ℝ := fun z => cut z * φ z
  have hψ_cd : ContDiff ℝ 1 ψ := hcut_cd.mul hcd
  have hψ_eq : ∀ z ∈ Metric.ball (0 : ℂ) (5 / 2), ψ z = φ z := fun z hz => by
    dsimp only [ψ]; rw [hcut_one z (Metric.ball_subset_closedBall hz), one_mul]
  have hψ_supp : ∀ z : ℂ, (7 / 2 : ℝ) ≤ |z.re| ∨ (7 / 2 : ℝ) ≤ |z.im| → ψ z = 0 := fun z hz => by
    have hsq : 12 ≤ z.re ^ 2 + z.im ^ 2 := by
      rcases hz with h | h <;> nlinarith [sq_abs z.re, sq_abs z.im, sq_nonneg z.re, sq_nonneg z.im]
    dsimp only [ψ]; rw [hcut_zero z hsq, zero_mul]
  -- Derivatives `ψx = fderiv ψ · 1`, `ψy = fderiv ψ · I` also vanish outside `[-7/2, 7/2]^2`!
  let ψx : ℂ → ℝ := fun z => fderiv ℝ ψ z 1
  let ψy : ℂ → ℝ := fun z => fderiv ℝ ψ z Complex.I
  have hψ_d : Differentiable ℝ ψ := hψ_cd.differentiable one_ne_zero
  have hψx_c : Continuous ψx := (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (hψ_cd.continuous_fderiv one_ne_zero)
  have hψy_c : Continuous ψy := (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (hψ_cd.continuous_fderiv one_ne_zero)
  have hψ_supp_d : ∀ z : ℂ, 12 < z.re ^ 2 + z.im ^ 2 → ψx z = 0 ∧ ψy z = 0 := fun z hz => by
    have hev : ψ =ᶠ[nhds z] fun _ => (0 : ℝ) := by
      have hop : IsOpen {w : ℂ | 12 < w.re ^ 2 + w.im ^ 2} :=
        isOpen_lt continuous_const ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2))
      filter_upwards [hop.mem_nhds hz] with w hw
      dsimp only [ψ]; rw [hcut_zero w (le_of_lt hw), zero_mul]
    have hf0 : fderiv ℝ ψ z = 0 := (hev.fderiv_eq).trans (fderiv_const_apply 0)
    simp [ψx, ψy, hf0]
  -- Compact box `Q = [-4, 4] × [-4, 4]`
  let Q : Set (ℝ × ℝ) := Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4
  have hQ_cpct : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  let ψP : ℝ × ℝ → ℝ := fun p => ψ ⟨p.1, p.2⟩
  let ψxP : ℝ × ℝ → ℝ := fun p => ψx ⟨p.1, p.2⟩
  let ψyP : ℝ × ℝ → ℝ := fun p => ψy ⟨p.1, p.2⟩
  have hmk_c : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := Complex.equivRealProdCLM.symm.continuous
  have hψP_c : Continuous ψP := hψ_cd.continuous.comp hmk_c
  have hψxP_c : Continuous ψxP := hψx_c.comp hmk_c
  have hψyP_c : Continuous ψyP := hψy_c.comp hmk_c
  have hψP_uc : UniformContinuousOn ψP (Icc (-10 : ℝ) 10 ×ˢ Icc (-10 : ℝ) 10) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hψP_c.continuousOn
  have hψxP_uc : UniformContinuousOn ψxP (Icc (-10 : ℝ) 10 ×ˢ Icc (-10 : ℝ) 10) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hψxP_c.continuousOn
  have hψyP_uc : UniformContinuousOn ψyP (Icc (-10 : ℝ) 10 ×ˢ Icc (-10 : ℝ) 10) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hψyP_c.continuousOn
  obtain ⟨δ0, hδ0, hmod0⟩ := Metric.uniformContinuousOn_iff.mp hψP_uc (ε / 2) (by linarith)
  obtain ⟨δx, hδx, hmodx⟩ := Metric.uniformContinuousOn_iff.mp hψxP_uc (ε / 2) (by linarith)
  obtain ⟨δy, hδy, hmody⟩ := Metric.uniformContinuousOn_iff.mp hψyP_uc (ε / 2) (by linarith)
  let δ := min (min δ0 (min δx δy)) 1
  have hδ : 0 < δ := lt_min (lt_min hδ0 (lt_min hδx hδy)) one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  -- Bounds on `ψ, ψx, ψy` globally (since supported on `[-4, 4]^2`!)
  obtain ⟨B0, hB0⟩ := hQ_cpct.exists_bound_of_continuousOn hψP_c.continuousOn
  obtain ⟨Bx, hBx⟩ := hQ_cpct.exists_bound_of_continuousOn hψxP_c.continuousOn
  obtain ⟨By, hBy⟩ := hQ_cpct.exists_bound_of_continuousOn hψyP_c.continuousOn
  let M : ℝ := max (max (max B0 Bx) By) 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbd_all : ∀ z : ℂ, |ψ z| ≤ M ∧ |ψx z| ≤ M ∧ |ψy z| ≤ M := fun z => by
    by_cases h : z.re ^ 2 + z.im ^ 2 ≤ 12
    · have hm : (z.re, z.im) ∈ Q := ⟨abs_le.mp (by nlinarith [sq_abs z.re, sq_nonneg z.im]),
        abs_le.mp (by nlinarith [sq_abs z.im, sq_nonneg z.re])⟩
      have h1 := hB0 (z.re, z.im) hm; have h2 := hBx (z.re, z.im) hm; have h3 := hBy (z.re, z.im) hm
      rw [Real.norm_eq_abs] at h1 h2 h3
      exact ⟨h1.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
             h2.trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
             h3.trans (le_trans (le_max_right _ _) (le_max_left _ _))⟩
    · push Not at h
      have h0 : ψ z = 0 := by dsimp [ψ]; rw [hcut_zero z h.le, zero_mul]
      obtain ⟨hx0, hy0⟩ := hψ_supp_d z h
      rw [h0, hx0, hy0, abs_zero]; exact ⟨hM_pos.le, hM_pos.le, hM_pos.le⟩
  obtain ⟨k1, N, r1, r2, α, hk1_cont, hk1_nn, hk1_int, hk1_tail_sum, hN, hk1_exp, hα_cont⟩ :=
    landau_k1_exists hδ hδ_le1 hM_pos hε
  -- Define `p z = ∫_{u ∈ -4..4} ∫_{v ∈ -4..4} k1 (z.re - u) * k1 (z.im - v) * ψ ⟨u, v⟩`!
  let p : ℂ → ℝ := fun z => ∫ u in (-4 : ℝ)..4, ∫ v in (-4 : ℝ)..4, k1 (z.re - u) * k1 (z.im - v) * ψ ⟨u, v⟩
  -- 1. Prove `p` is a real polynomial in `(z.re, z.im)`!
  have hp_poly : ∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ), ∀ z : ℂ, p z = ∑ k ∈ S, c k * z.re ^ k.1 * z.im ^ k.2 := by
    let S : Finset (ℕ × ℕ) := (Finset.range (2 * N + 1)).product (Finset.range (2 * N + 1))
    let c : ℕ × ℕ → ℝ := fun k =>
      ∫ u in (-4 : ℝ)..4, ∫ v in (-4 : ℝ)..4, α k.1 u * α k.2 v * ψ ⟨u, v⟩
    refine ⟨S, c, fun z => ?_⟩
    dsimp only [p]
    have hinner : ∀ u : ℝ,
        (∫ v in (-4 : ℝ)..4, k1 (z.re - u) * k1 (z.im - v) * ψ ⟨u, v⟩) =
        ∑ i ∈ Finset.range (2 * N + 1), ∑ j ∈ Finset.range (2 * N + 1),
          (∫ v in (-4 : ℝ)..4, α i u * α j v * ψ ⟨u, v⟩) * z.re ^ i * z.im ^ j := fun u => by
      have heq : (fun v : ℝ => k1 (z.re - u) * k1 (z.im - v) * ψ ⟨u, v⟩) =
          fun v : ℝ => ∑ i ∈ Finset.range (2 * N + 1), ∑ j ∈ Finset.range (2 * N + 1),
            (α i u * α j v * ψ ⟨u, v⟩) * z.re ^ i * z.im ^ j := funext fun v => by
        rw [hk1_exp z.re u, hk1_exp z.im v, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq, intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4)]
      refine (int_finset_sum (Finset.range (2 * N + 1)) fun i _ =>
          (cont_finset_sum (Finset.range (2 * N + 1))
            (fun j v => α i u * α j v * ψ ⟨u, v⟩ * z.re ^ i * z.im ^ j)
            fun j _ => (((continuous_const.mul (hα_cont j)).mul
              (hψP_c.comp (continuous_const.prodMk continuous_id))).mul continuous_const).mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (int_finset_sum (Finset.range (2 * N + 1)) fun j _ =>
          ((((continuous_const.mul (hα_cont j)).mul
            (hψP_c.comp (continuous_const.prodMk continuous_id))).mul continuous_const).mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).trans ?_
      refine Finset.sum_congr rfl fun j _ => by
        rw [← intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4)]
        have h1 : (∫ v in (-4 : ℝ)..4, (α i u * α j v * ψ ⟨u, v⟩) * (z.re ^ i * z.im ^ j)) =
            (∫ v in (-4 : ℝ)..4, α i u * α j v * ψ ⟨u, v⟩) * (z.re ^ i * z.im ^ j) :=
          intervalIntegral.integral_mul_const _ _
        have h2 : (∫ v in (-4 : ℝ)..4, α i u * α j v * ψ ⟨u, v⟩ * z.re ^ i * z.im ^ j) =
            (∫ v in (-4 : ℝ)..4, α i u * α j v * ψ ⟨u, v⟩) * (z.re ^ i * z.im ^ j) := by
          refine (intervalIntegral.integral_congr fun v _ => by ring).trans h1
        exact (intervalIntegral.integral_congr fun v _ => by
          change (α i u) * (α j v) * ψ ⟨u, v⟩ * z.re ^ i * z.im ^ j =
            (α i u * α j v * ψ ⟨u, v⟩) * (z.re ^ i * z.im ^ j); ring).trans (h1.trans (by ring))
    simp_rw [hinner]
    have hci : ∀ i j : ℕ, Continuous (fun u : ℝ => ∫ v in (-4 : ℝ)..4, α i u * α j v * ψ ⟨u, v⟩) := fun i j =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (((hα_cont i).comp continuous_fst).mul ((hα_cont j).comp continuous_snd) |>.mul hψP_c) _ _
    rw [intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4),
      show (∑ k ∈ S, c k * z.re ^ k.1 * z.im ^ k.2) =
        ∑ i ∈ Finset.range (2 * N + 1), ∑ j ∈ Finset.range (2 * N + 1), c (i, j) * z.re ^ i * z.im ^ j from
      Finset.sum_product _ _ _]
    refine (int_finset_sum (Finset.range (2 * N + 1)) fun i _ =>
        (cont_finset_sum (Finset.range (2 * N + 1))
          (fun j u => (∫ v in (-4 : ℝ)..4, α i u * α j v * ψ ⟨u, v⟩) * z.re ^ i * z.im ^ j)
          fun j _ => ((hci i j).mul continuous_const).mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (int_finset_sum (Finset.range (2 * N + 1)) fun j _ =>
        (((hci i j).mul continuous_const).mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).trans ?_
    refine Finset.sum_congr rfl fun j _ => by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4)]
      dsimp only [Pi.mul_apply]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  -- 2. Differentiate `p` under the integral sign via `poly2d_deriv_conv_dir`!
  have hderiv_p : ∀ z ∈ Metric.ball (0 : ℂ) 2.1,
      fderiv ℝ p z 1 = (∫ u in (-4 : ℝ)..4, ∫ v in (-4 : ℝ)..4, k1 (z.re - u) * k1 (z.im - v) * ψx ⟨u, v⟩) ∧
      fderiv ℝ p z Complex.I = (∫ u in (-4 : ℝ)..4, ∫ v in (-4 : ℝ)..4, k1 (z.re - u) * k1 (z.im - v) * ψy ⟨u, v⟩) :=
    fun z hz => poly2d_deriv_conv_dir hk1_cont hψ_cd hψ_supp hψ_supp_d hM_pos
      (fun w => ⟨(hbd_all w).2.1, (hbd_all w).2.2⟩) (fun _ => rfl)
      (by simpa [Metric.mem_ball, dist_zero_right] using hz)
      ((contDiff_top_of_real_poly p hp_poly).differentiable (by simp) z)
  refine ⟨p, hp_poly, fun z hz => ?_⟩
  have hnm_z : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hmem_open : z ∈ Metric.ball (0 : ℂ) (5 / 2) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hmem_21 : z ∈ Metric.ball (0 : ℂ) 2.1 := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hφ_eq : ψ =ᶠ[nhds z] φ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem_open] with w hw
    exact hψ_eq w hw
  have hfd_eq : fderiv ℝ ψ z = fderiv ℝ φ z := hφ_eq.fderiv_eq
  obtain ⟨hpx, hpy⟩ := hderiv_p z hmem_21
  have hwn_le : ‖z‖ ≤ 2.5 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [p]
    rw [poly2d_conv_repr hk1_cont hψ_cd.continuous hψ_supp hwn_le, ← hψ_eq z hmem_open]
    exact poly2d_conv_err (g := ψ) hk1_cont hk1_nn hk1_int hδ hδ_le1 hM_pos hk1_tail_sum hN hψ_cd.continuous
      (fun w => (hbd_all w).1)
      (fun t s ht hs => poly2d_mod_box (g := ψ) (fun p hp q hq hd => hmod0 p hp q hq (hd.trans_le (le_trans (min_le_left _ _) (min_le_left _ _)))) hz t s ht hs hδ_le1)
  · rw [hpx, poly2d_conv_repr hk1_cont hψx_c (poly2d_supp_of_12 fun w h12 => (hψ_supp_d w h12).1) hwn_le,
      ← show ψx z = fderiv ℝ φ z 1 by dsimp [ψx]; rw [hfd_eq]]
    exact poly2d_conv_err (g := ψx) hk1_cont hk1_nn hk1_int hδ hδ_le1 hM_pos hk1_tail_sum hN hψx_c
      (fun w => (hbd_all w).2.1)
      (fun t s ht hs => poly2d_mod_box (g := ψx) (fun p hp q hq hd => hmodx p hp q hq (hd.trans_le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))) hz t s ht hs hδ_le1)
  · rw [hpy, poly2d_conv_repr hk1_cont hψy_c (poly2d_supp_of_12 fun w h12 => (hψ_supp_d w h12).2) hwn_le,
      ← show ψy z = fderiv ℝ φ z Complex.I by dsimp [ψy]; rw [hfd_eq]]
    exact poly2d_conv_err (g := ψy) hk1_cont hk1_nn hk1_int hδ hδ_le1 hM_pos hk1_tail_sum hN hψy_c
      (fun w => (hbd_all w).2.2)
      (fun t s ht hs => poly2d_mod_box (g := ψy) (fun p hp q hq hd => hmody p hp q hq (hd.trans_le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))) hz t s ht hs hδ_le1)

end GeoSlowDecay

import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Carleman
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CarlemanExt

open MeasureTheory Filter Topology

namespace GeoFreeBdy
namespace Carleman

private lemma eq_zero_on_Icc_of_integral_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x) (h0 : ∫ x in a..b, f x = 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (hnn x) (Ne.symm hne)
  obtain ⟨δ, hδ, hδb⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hf) x
    (show x ∈ {b | 0 < f b} from hpos)
  let l := max a (x - δ / 2)
  let r := min b (x + δ / 2)
  have hlr : l < r :=
    lt_min (max_lt hab (by linarith [hx.2])) (max_lt (by linarith [hx.1]) (by linarith))
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hlr.le) hf.continuousOn
  have hm_pos : 0 < f m := hδb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hm.1.1, le_max_right a (x - δ / 2)],
           by linarith [hm.1.2, min_le_right b (x + δ / 2)]⟩)
  have hge := intervalIntegral.integral_mono_on hlr.le (intervalIntegrable_const (μ := volume))
    (hf.intervalIntegrable l r) fun s hs => hm.2 hs
  rw [intervalIntegral.integral_const, smul_eq_mul] at hge
  have hsub : ∫ s in l..r, f s ≤ ∫ s in a..b, f s := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable a l) (hf.intervalIntegrable l r)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable a r) (hf.intervalIntegrable r b)
    have h1 : 0 ≤ ∫ s in a..l, f s := intervalIntegral.integral_nonneg (le_max_left a _) fun s _ => hnn s
    have h2 : 0 ≤ ∫ s in r..b, f s := intervalIntegral.integral_nonneg (min_le_left b _) fun s _ => hnn s
    linarith
  linarith [mul_pos (by linarith : 0 < r - l) hm_pos]

private lemma polar_identities (z₀ : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (p : ℝ × ℝ) :
    let Φ : ℝ × ℝ → ℂ := fun q => z₀ + ((Real.exp q.1 : ℝ) : ℂ) * Complex.exp ((q.2 : ℝ) * Complex.I)
    let w := fun q => f (Φ q)
    dt w p ^ 2 + dθ w p ^ 2 = Real.exp (2 * p.1) * (dx f (Φ p) ^ 2 + dy f (Φ p) ^ 2) ∧
    dt (dt w) p + dθ (dθ w) p = Real.exp (2 * p.1) * (dx (dx f) (Φ p) + dy (dy f) (Φ p)) := by
  intro Φ w
  have hvec_g : ∀ {g : ℂ → ℝ}, ContDiff ℝ smTop g → ∀ (v z : ℂ),
      fderiv ℝ g z v = v.re * dx g z + v.im * dy g z := fun {g} hg v z => by
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← dx_eq_fderiv (hg.differentiable smTop_ne_zero z),
      ← dy_eq_fderiv (hg.differentiable smTop_ne_zero z)]
  have hdt_w : ∀ q : ℝ × ℝ, dt w q =
      Real.exp q.1 * (Real.cos q.2 * dx f (Φ q) + Real.sin q.2 * dy f (Φ q)) := fun q => by
    have hg : HasDerivAt (fun s : ℝ => Φ (s, q.2))
        (((Real.exp q.1 : ℝ) : ℂ) * Complex.exp ((q.2 : ℝ) * Complex.I)) q.1 := by
      dsimp [Φ]; exact (((Real.hasDerivAt_exp q.1).ofReal_comp).mul_const _).const_add z₀
    have hc := (hf.differentiable smTop_ne_zero (Φ q)).hasFDerivAt.comp_hasDerivAt q.1 hg
    change deriv (f ∘ fun s => Φ (s, q.2)) q.1 = _
    rw [hc.deriv, hvec_g hf, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hdθ_w : ∀ q : ℝ × ℝ, dθ w q =
      Real.exp q.1 * (-Real.sin q.2 * dx f (Φ q) + Real.cos q.2 * dy f (Φ q)) := fun q => by
    have hg : HasDerivAt (fun s : ℝ => Φ (q.1, s))
        (((Real.exp q.1 : ℝ) : ℂ) * (Complex.exp ((q.2 : ℝ) * Complex.I) * Complex.I)) q.2 := by
      dsimp [Φ]
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I q.2 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := q.2)).mul_const Complex.I
      exact (((Complex.hasDerivAt_exp _).comp q.2 hlin).const_mul _).const_add z₀
    have hc := (hf.differentiable smTop_ne_zero (Φ q)).hasFDerivAt.comp_hasDerivAt q.2 hg
    change deriv (f ∘ fun s => Φ (q.1, s)) q.2 = _
    rw [hc.deriv, hvec_g hf, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have he2 : Real.exp p.1 ^ 2 = Real.exp (2 * p.1) := by rw [← Real.exp_nat_mul]; norm_cast
  have hsc := Real.sin_sq_add_cos_sq p.2
  have hgrad_sq : dt w p ^ 2 + dθ w p ^ 2 = Real.exp (2 * p.1) * (dx f (Φ p) ^ 2 + dy f (Φ p) ^ 2) := by
    rw [hdt_w p, hdθ_w p]
    calc (Real.exp p.1 * (Real.cos p.2 * dx f (Φ p) + Real.sin p.2 * dy f (Φ p))) ^ 2 +
          (Real.exp p.1 * (-Real.sin p.2 * dx f (Φ p) + Real.cos p.2 * dy f (Φ p))) ^ 2
        = Real.exp p.1 ^ 2 * ((Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) * (dx f (Φ p) ^ 2 + dy f (Φ p) ^ 2)) := by ring
      _ = Real.exp (2 * p.1) * (dx f (Φ p) ^ 2 + dy f (Φ p) ^ 2) := by rw [hsc, one_mul, he2]
  have hlap : dt (dt w) p + dθ (dθ w) p = Real.exp (2 * p.1) * (dx (dx f) (Φ p) + dy (dy f) (Φ p)) := by
    have hfx_cd : ContDiff ℝ smTop (dx f) := contDiff_dx hf
    have hfy_cd : ContDiff ℝ smTop (dy f) := contDiff_dy hf
    have hgt : HasDerivAt (fun s : ℝ => Φ (s, p.2))
        (((Real.exp p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℝ) * Complex.I)) p.1 := by
      dsimp [Φ]; exact ((Real.hasDerivAt_exp p.1).ofReal_comp.mul_const _).const_add z₀
    have hgθ : HasDerivAt (fun s : ℝ => Φ (p.1, s))
        (((Real.exp p.1 : ℝ) : ℂ) * (Complex.exp ((p.2 : ℝ) * Complex.I) * Complex.I)) p.2 := by
      dsimp [Φ]
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I p.2 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := p.2)).mul_const Complex.I
      exact (((Complex.hasDerivAt_exp _).comp p.2 hlin).const_mul _).const_add z₀
    have hdt_fx := (hfx_cd.differentiable smTop_ne_zero (Φ p)).hasFDerivAt.comp_hasDerivAt p.1 hgt
    have hdt_fy := (hfy_cd.differentiable smTop_ne_zero (Φ p)).hasFDerivAt.comp_hasDerivAt p.1 hgt
    have hdθ_fx := (hfx_cd.differentiable smTop_ne_zero (Φ p)).hasFDerivAt.comp_hasDerivAt p.2 hgθ
    have hdθ_fy := (hfy_cd.differentiable smTop_ne_zero (Φ p)).hasFDerivAt.comp_hasDerivAt p.2 hgθ
    have hdt2 : dt (dt w) p = Real.exp p.1 * (Real.cos p.2 * dx f (Φ p) + Real.sin p.2 * dy f (Φ p)) +
        Real.exp (2 * p.1) * (Real.cos p.2 ^ 2 * dx (dx f) (Φ p) +
          Real.cos p.2 * Real.sin p.2 * (dy (dx f) (Φ p) + dx (dy f) (Φ p)) +
          Real.sin p.2 ^ 2 * dy (dy f) (Φ p)) := by
      have hfun : (fun s : ℝ => dt w (s, p.2)) = fun s =>
          Real.exp s * (Real.cos p.2 * dx f (Φ (s, p.2)) + Real.sin p.2 * dy f (Φ (s, p.2))) :=
        funext fun s => hdt_w (s, p.2)
      have hhd : HasDerivAt (fun s : ℝ =>
          Real.exp s * (Real.cos p.2 * dx f (Φ (s, p.2)) + Real.sin p.2 * dy f (Φ (s, p.2)))) _ p.1 :=
        (Real.hasDerivAt_exp p.1).mul
          ((hdt_fx.const_mul (Real.cos p.2)).add (hdt_fy.const_mul (Real.sin p.2)))
      rw [show dt (dt w) p = deriv (fun s => dt w (s, p.2)) p.1 from rfl, hfun, hhd.deriv,
        hvec_g hfx_cd, hvec_g hfy_cd, Complex.exp_mul_I]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      rw [← he2]; ring
    have hdθ2 : dθ (dθ w) p = -(Real.exp p.1 * (Real.cos p.2 * dx f (Φ p) + Real.sin p.2 * dy f (Φ p))) +
        Real.exp (2 * p.1) * (Real.sin p.2 ^ 2 * dx (dx f) (Φ p) -
          Real.cos p.2 * Real.sin p.2 * (dy (dx f) (Φ p) + dx (dy f) (Φ p)) +
          Real.cos p.2 ^ 2 * dy (dy f) (Φ p)) := by
      have hfun : (fun s : ℝ => dθ w (p.1, s)) = fun s =>
          Real.exp p.1 * (-Real.sin s * dx f (Φ (p.1, s)) + Real.cos s * dy f (Φ (p.1, s))) :=
        funext fun s => hdθ_w (p.1, s)
      have hhd : HasDerivAt (fun s : ℝ =>
          Real.exp p.1 * (-Real.sin s * dx f (Φ (p.1, s)) + Real.cos s * dy f (Φ (p.1, s)))) _ p.2 :=
        (((Real.hasDerivAt_sin p.2).neg.mul hdθ_fx).add
          ((Real.hasDerivAt_cos p.2).mul hdθ_fy)).const_mul (Real.exp p.1)
      rw [show dθ (dθ w) p = deriv (fun s => dθ w (p.1, s)) p.2 from rfl, hfun, hhd.deriv,
        hvec_g hfx_cd, hvec_g hfy_cd, Complex.exp_mul_I]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
        Pi.neg_apply, Function.comp_apply]
      rw [← he2]; ring
    rw [hdt2, hdθ2]
    calc _ = Real.exp (2 * p.1) * ((Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) *
            (dx (dx f) (Φ p) + dy (dy f) (Φ p))) := by ring
      _ = Real.exp (2 * p.1) * (dx (dx f) (Φ p) + dy (dy f) (Φ p)) := by rw [hsc, one_mul]
  exact ⟨hgrad_sq, hlap⟩

private lemma ucp_double_mono {a b : ℝ} (hab : a ≤ b) {F G : ℝ × ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hle : ∀ p, F p ≤ G p) :
    ∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), F (t, θ) ≤
    ∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), G (t, θ) :=
  intervalIntegral.integral_mono_on hab
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun t θ => F (t, θ)) hF 0 (2 * Real.pi)).intervalIntegrable a b)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun t θ => G (t, θ)) hG 0 (2 * Real.pi)).intervalIntegrable a b)
    fun t _ => intervalIntegral.integral_mono_on (by positivity)
      ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      fun θ _ => hle (t, θ)

private lemma ucp_double_add {a b : ℝ} {F G : ℝ × ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), F (t, θ)) +
    (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), G (t, θ)) =
    ∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), (F (t, θ) + G (t, θ)) := by
  rw [← intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun t θ => F (t, θ)) hF 0 (2 * Real.pi)).intervalIntegrable a b)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun t θ => G (t, θ)) hG 0 (2 * Real.pi)).intervalIntegrable a b)]
  congr 1; ext t
  exact (intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := fun θ => F (t, θ)) (g := fun θ => G (t, θ))
    ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))).symm

private lemma ucp_lap_cont {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ smTop G) :
    Continuous (fun p => dt (dt G) p + dθ (dθ G) p) := by
  have hsm : smTop + 1 = smTop := rfl
  have h1 := contDiff_dt (by rwa [hsm] : ContDiff ℝ (smTop + 1) G)
  have h2 := contDiff_dθ (by rwa [hsm] : ContDiff ℝ (smTop + 1) G)
  exact (contDiff_dt (by rwa [hsm] : ContDiff ℝ (smTop + 1) (dt G))).continuous.add
    (contDiff_dθ (by rwa [hsm] : ContDiff ℝ (smTop + 1) (dθ G))).continuous

private lemma ucp_grad_cont {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ smTop G) :
    Continuous (fun p => dt G p ^ 2 + dθ G p ^ 2 + G p ^ 2) := by
  have hsm : smTop + 1 = smTop := rfl
  have h1 := contDiff_dt (by rwa [hsm] : ContDiff ℝ (smTop + 1) G)
  have h2 := contDiff_dθ (by rwa [hsm] : ContDiff ℝ (smTop + 1) G)
  exact ((h1.continuous.pow 2).add (h2.continuous.pow 2)).add (hG.continuous.pow 2)

private lemma ucp_deriv_eq_of_ev {p : ℝ × ℝ} {F G : ℝ × ℝ → ℝ} (hev : F =ᶠ[nhds p] G) :
    dt F p = dt G p ∧ dθ F p = dθ G p ∧ dt (dt F) p = dt (dt G) p ∧ dθ (dθ F) p = dθ (dθ G) p := by
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := mem_nhds_iff.mp hev
  have hdt_ev : dt F =ᶠ[nhds p] dt G := Filter.eventually_of_mem (hU_open.mem_nhds hpU) fun q hq => by
    have hline : (fun r => F (r, q.2)) =ᶠ[nhds q.1] fun r => G (r, q.2) :=
      Filter.eventually_of_mem ((hU_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq)
        fun r hr => hU_sub hr
    exact hline.deriv_eq
  have hdθ_ev : dθ F =ᶠ[nhds p] dθ G := Filter.eventually_of_mem (hU_open.mem_nhds hpU) fun q hq => by
    have hline : (fun r => F (q.1, r)) =ᶠ[nhds q.2] fun r => G (q.1, r) :=
      Filter.eventually_of_mem ((hU_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq)
        fun r hr => hU_sub hr
    exact hline.deriv_eq
  obtain ⟨V1, hV1, hV1o, hpV1⟩ := mem_nhds_iff.mp hdt_ev
  obtain ⟨V2, hV2, hV2o, hpV2⟩ := mem_nhds_iff.mp hdθ_ev
  have hl1 : (fun r => dt F (r, p.2)) =ᶠ[nhds p.1] fun r => dt G (r, p.2) :=
    Filter.eventually_of_mem ((hV1o.preimage (continuous_id.prodMk continuous_const)).mem_nhds hpV1)
      fun r hr => hV1 hr
  have hl2 : (fun r => dθ F (p.1, r)) =ᶠ[nhds p.2] fun r => dθ G (p.1, r) :=
    Filter.eventually_of_mem ((hV2o.preimage (continuous_const.prodMk continuous_id)).mem_nhds hpV2)
      fun r hr => hV2 hr
  exact ⟨hdt_ev.self_of_nhds, hdθ_ev.self_of_nhds, hl1.deriv_eq, hl2.deriv_eq⟩

private lemma ucp_rho_bounds :
    ∃ (ρ : ℝ → ℝ) (Mρ : ℝ), ContDiff ℝ smTop ρ ∧ (∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1) ∧
      (∀ s ≤ 0, ρ s = 0) ∧ (∀ s ≥ 1, ρ s = 1) ∧ 1 ≤ Mρ ∧
      ContDiff ℝ smTop (deriv ρ) ∧ (∀ s, |deriv ρ s| ≤ Mρ) ∧
      (∀ s, |deriv (deriv ρ) s| ≤ Mρ) := by
  obtain ⟨ρ, hρ_cd, hρ_bd, hρ_zero, hρ_one⟩ := exists_step_cutoff (a := (0 : ℝ)) (b := (1 : ℝ)) zero_lt_one
  have hρ'_cd : ContDiff ℝ smTop (deriv ρ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (smTop + 1) ρ from hρ_cd)).2.2
  have hρ''_cd : ContDiff ℝ smTop (deriv (deriv ρ)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (smTop + 1) (deriv ρ) from hρ'_cd)).2.2
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn
    hρ'_cd.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn
    hρ''_cd.continuous.continuousOn
  let Mρ : ℝ := max 1 (max M1 M2)
  have hρ'_bd : ∀ s : ℝ, |deriv ρ s| ≤ Mρ := fun s => by
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact ((Real.norm_eq_abs _ ▸ hM1 s hs).trans (le_max_left _ _)).trans (le_max_right _ _)
    · have hlr : s < 0 ∨ 1 < s := by by_contra h; push Not at h; exact hs ⟨h.1, h.2⟩
      have h0 : deriv ρ s = 0 := by
        rcases hlr with hlt | hgt
        · have hev : ρ =ᶠ[nhds s] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx => hρ_zero x (show x < 0 from hx).le
          exact hev.deriv_eq.trans (deriv_const s 0)
        · have hev : ρ =ᶠ[nhds s] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx => hρ_one x (show 1 < x from hx).le
          exact hev.deriv_eq.trans (deriv_const s 1)
      rw [h0, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  have hρ''_bd : ∀ s : ℝ, |deriv (deriv ρ) s| ≤ Mρ := fun s => by
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact ((Real.norm_eq_abs _ ▸ hM2 s hs).trans (le_max_right _ _)).trans (le_max_right _ _)
    · have hlr : s < 0 ∨ 1 < s := by by_contra h; push Not at h; exact hs ⟨h.1, h.2⟩
      have h0 : deriv (deriv ρ) s = 0 := by
        rcases hlr with hlt | hgt
        · have hev1 : deriv ρ =ᶠ[nhds s] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx => by
              have hev : ρ =ᶠ[nhds x] fun _ => (0 : ℝ) :=
                Filter.eventually_of_mem (Iio_mem_nhds (show x < 0 from hx)) fun y hy => hρ_zero y (show y < 0 from hy).le
              exact hev.deriv_eq.trans (deriv_const x 0)
          exact hev1.deriv_eq.trans (deriv_const s 0)
        · have hev1 : deriv ρ =ᶠ[nhds s] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx => by
              have hev : ρ =ᶠ[nhds x] fun _ => (1 : ℝ) :=
                Filter.eventually_of_mem (Ioi_mem_nhds (show 1 < x from hx)) fun y hy => hρ_one y (show 1 < y from hy).le
              exact hev.deriv_eq.trans (deriv_const x 1)
          exact hev1.deriv_eq.trans (deriv_const s 0)
      rw [h0, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  exact ⟨ρ, Mρ, hρ_cd, hρ_bd, hρ_zero, hρ_one, le_max_left _ _, hρ'_cd, hρ'_bd, hρ''_bd⟩

private lemma ucp_hcar_single (n : ℕ) (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b) {G : ℝ × ℝ → ℝ}
    (hG : ContDiff ℝ smTop G) (hper : ∀ t θ, G (t, θ + 2 * Real.pi) = G (t, θ))
    (hsupp : ∀ t θ, t ∉ Set.Ioo a b → G (t, θ) = 0) :
    let τ : ℝ := (n : ℝ) + 1 / 2
    (1 / 12 : ℝ) * (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (-2 * τ * t) * (dt G (t, θ) ^ 2 + dθ G (t, θ) ^ 2 + G (t, θ) ^ 2)) ≤
    ∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (-2 * τ * t) * (dt (dt G) (t, θ) + dθ (dθ G) (t, θ)) ^ 2 := by
  intro τ
  have hτ_ge : (3 / 2 : ℝ) ≤ τ := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    dsimp [τ]; linarith
  let v : ℝ × ℝ → ℝ := fun q => Real.exp (-τ * q.1) * G q
  have hv_cd : ContDiff ℝ smTop v :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).of_le le_top).mul hG
  have hv_per : ∀ t θ, v (t, θ + 2 * Real.pi) = v (t, θ) := fun t θ => by dsimp [v]; rw [hper t θ]
  have hv_supp : ∀ t θ, t ∉ Set.Ioo a b → v (t, θ) = 0 := fun t θ ht => by
    dsimp [v]; rw [hsupp t θ ht, mul_zero]
  have hc := carleman_cylinder n hab hv_cd hv_per hv_supp
  have hsm : smTop + 1 = smTop := rfl
  have hv_dt := contDiff_dt (by rwa [hsm] : ContDiff ℝ (smTop + 1) v)
  have hv_dθ := contDiff_dθ (by rwa [hsm] : ContDiff ℝ (smTop + 1) v)
  have hstep := ucp_double_mono hab
    (F := fun p => (1 / 12 : ℝ) * (Real.exp (-2 * τ * p.1) * (dt G p ^ 2 + dθ G p ^ 2 + G p ^ 2)))
    (G := fun p => (1 / 4 : ℝ) * (dt v p ^ 2 + dθ v p ^ 2 + τ ^ 2 * v p ^ 2))
    (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (ucp_grad_cont hG)))
    (continuous_const.mul (((hv_dt.continuous.pow 2).add (hv_dθ.continuous.pow 2)).add
      (continuous_const.mul (hv_cd.continuous.pow 2))))
    fun p => by have h := cylinder_grad_exp_le hτ_ge hG p; linarith
  have hpull : ∀ (c : ℝ) (F : ℝ × ℝ → ℝ),
      ∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), c * F (t, θ) =
      c * ∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), F (t, θ) := fun c F => by
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hpull (1 / 12 : ℝ) (fun p => Real.exp (-2 * τ * p.1) * (dt G p ^ 2 + dθ G p ^ 2 + G p ^ 2)),
      hpull (1 / 4 : ℝ) (fun p => dt v p ^ 2 + dθ v p ^ 2 + τ ^ 2 * v p ^ 2)] at hstep
  refine hstep.trans (hc.trans_eq ?_)
  congr 1; ext t; congr 1; ext θ
  dsimp only
  change (dt (dt v) (t, θ) + 2 * τ * dt v (t, θ) + τ ^ 2 * v (t, θ) + dθ (dθ v) (t, θ)) ^ 2 = _
  rw [cylinder_L_exp τ hG (t, θ), mul_pow, ← Real.exp_nat_mul]; ring_nf

private lemma ucp_mid_pt {z₀ : ℂ} {R C r₀ τ t_in t_hi1 : ℝ}
    (hC : 0 ≤ C) (hr₀_pos : 0 < r₀) (hr₀_lt_R : r₀ < R) (hr₀_le_1 : r₀ ≤ 1)
    (hCr₀ : C * r₀ ^ 2 ≤ 1 / 24) (htin_hi : t_in + 1 < t_hi1) (ht_hi1_eq : t_hi1 = Real.log (r₀ / 2))
    {u₁ u₂ : ℂ → ℝ} (hu₁ : ContDiff ℝ smTop u₁) (hu₂ : ContDiff ℝ smTop u₂)
    (hpde : ∀ z ∈ Metric.ball z₀ R,
      (dx (dx u₁) z + dy (dy u₁) z) ^ 2 + (dx (dx u₂) z + dy (dy u₂) z) ^ 2 ≤
        C * (dx u₁ z ^ 2 + dy u₁ z ^ 2 + dx u₂ z ^ 2 + dy u₂ z ^ 2 + u₁ z ^ 2 + u₂ z ^ 2))
    {G₁ G₂ : ℝ × ℝ → ℝ} (hG₁ : ContDiff ℝ smTop G₁) (hG₂ : ContDiff ℝ smTop G₂)
    (hloc : ∀ q : ℝ × ℝ, t_in + 1 < q.1 → q.1 < t_hi1 →
      let Φ : ℝ × ℝ → ℂ := fun p => z₀ + ((Real.exp p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℝ) * Complex.I)
      G₁ q = u₁ (Φ q) ∧ G₂ q = u₂ (Φ q))
    {t : ℝ} (ht : t ∈ Set.Icc (t_in + 1) t_hi1) (θ : ℝ) :
    Real.exp (-2 * τ * t) * ((dt (dt G₁) (t, θ) + dθ (dθ G₁) (t, θ)) ^ 2 +
      (dt (dt G₂) (t, θ) + dθ (dθ G₂) (t, θ)) ^ 2) ≤
    (1 / 24 : ℝ) * Real.exp (-2 * τ * t) * ((dt G₁ (t, θ) ^ 2 + dθ G₁ (t, θ) ^ 2 + G₁ (t, θ) ^ 2) +
      (dt G₂ (t, θ) ^ 2 + dθ G₂ (t, θ) ^ 2 + G₂ (t, θ) ^ 2)) := by
  let Φ : ℝ × ℝ → ℂ := fun p => z₀ + ((Real.exp p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℝ) * Complex.I)
  have hΦ_norm : ∀ p : ℝ × ℝ, ‖Φ p - z₀‖ = Real.exp p.1 := fun p => by
    dsimp [Φ]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hopen_pt : ∀ s ∈ Set.Ioo (t_in + 1) t_hi1,
      (dt (dt G₁) (s, θ) + dθ (dθ G₁) (s, θ)) ^ 2 + (dt (dt G₂) (s, θ) + dθ (dθ G₂) (s, θ)) ^ 2 ≤
      (1 / 24 : ℝ) * ((dt G₁ (s, θ) ^ 2 + dθ G₁ (s, θ) ^ 2 + G₁ (s, θ) ^ 2) +
        (dt G₂ (s, θ) ^ 2 + dθ G₂ (s, θ) ^ 2 + G₂ (s, θ) ^ 2)) := fun s hs => by
    have hev1 : G₁ =ᶠ[nhds (s, θ)] fun q => u₁ (Φ q) :=
      Filter.eventually_of_mem ((isOpen_Ioo.preimage continuous_fst).mem_nhds hs) fun q hq => (hloc q hq.1 hq.2).1
    have hev2 : G₂ =ᶠ[nhds (s, θ)] fun q => u₂ (Φ q) :=
      Filter.eventually_of_mem ((isOpen_Ioo.preimage continuous_fst).mem_nhds hs) fun q hq => (hloc q hq.1 hq.2).2
    have hd1 := ucp_deriv_eq_of_ev hev1
    have hd2 := ucp_deriv_eq_of_ev hev2
    rw [hev1.self_of_nhds, hev2.self_of_nhds, hd1.1, hd1.2.1, hd1.2.2.1, hd1.2.2.2,
      hd2.1, hd2.2.1, hd2.2.2.1, hd2.2.2.2]
    have hp1 := polar_identities z₀ hu₁ (s, θ)
    have hp2 := polar_identities z₀ hu₂ (s, θ)
    have he_half : Real.exp s ≤ r₀ / 2 :=
      (Real.exp_le_exp.mpr (ht_hi1_eq ▸ hs.2.le)).trans_eq (Real.exp_log (by positivity))
    have hmem : Φ (s, θ) ∈ Metric.ball z₀ R := by
      rw [Metric.mem_ball, dist_eq_norm, hΦ_norm]; linarith
    have hp := hpde (Φ (s, θ)) hmem
    have he2_eq : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [← Real.exp_nat_mul]; norm_cast
    have he2_le : Real.exp (2 * s) ≤ r₀ ^ 2 :=
      he2_eq ▸ pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
    have he4_le : Real.exp (2 * s) ^ 2 ≤ r₀ ^ 2 := by
      have h1 : Real.exp (2 * s) ≤ 1 := he2_le.trans (by nlinarith [hr₀_pos, hr₀_le_1])
      calc Real.exp (2 * s) ^ 2 = Real.exp (2 * s) * Real.exp (2 * s) := sq _
        _ ≤ r₀ ^ 2 * 1 := mul_le_mul he2_le h1 (Real.exp_pos _).le (sq_nonneg _)
        _ = r₀ ^ 2 := mul_one _
    rw [hp1.2, hp2.2, hp1.1, hp2.1]
    have hpow : Real.exp (2 * s) ^ 2 ≤ r₀ ^ 2 * Real.exp (2 * s) :=
      (sq (Real.exp (2 * s))).trans_le (mul_le_mul_of_nonneg_right he2_le (Real.exp_pos _).le)
    have hmul := mul_le_mul_of_nonneg_left hp (sq_nonneg (Real.exp (2 * s)))
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC)
      (by positivity : 0 ≤ dx u₁ (Φ (s, θ)) ^ 2 + dy u₁ (Φ (s, θ)) ^ 2 + dx u₂ (Φ (s, θ)) ^ 2 + dy u₂ (Φ (s, θ)) ^ 2)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he4_le hC)
      (by positivity : 0 ≤ u₁ (Φ (s, θ)) ^ 2 + u₂ (Φ (s, θ)) ^ 2)
    have h4 := mul_le_mul_of_nonneg_right hCr₀
      (by positivity : 0 ≤ Real.exp (2 * s) * (dx u₁ (Φ (s, θ)) ^ 2 + dy u₁ (Φ (s, θ)) ^ 2) +
        Real.exp (2 * s) * (dx u₂ (Φ (s, θ)) ^ 2 + dy u₂ (Φ (s, θ)) ^ 2) + (u₁ (Φ (s, θ)) ^ 2 + u₂ (Φ (s, θ)) ^ 2))
    linarith [hmul, h1, h2, h4]
  have hcl : IsClosed {s : ℝ |
      (dt (dt G₁) (s, θ) + dθ (dθ G₁) (s, θ)) ^ 2 + (dt (dt G₂) (s, θ) + dθ (dθ G₂) (s, θ)) ^ 2 ≤
      (1 / 24 : ℝ) * ((dt G₁ (s, θ) ^ 2 + dθ G₁ (s, θ) ^ 2 + G₁ (s, θ) ^ 2) +
        (dt G₂ (s, θ) ^ 2 + dθ G₂ (s, θ) ^ 2 + G₂ (s, θ) ^ 2))} :=
    isClosed_le
      ((((ucp_lap_cont hG₁).pow 2).add ((ucp_lap_cont hG₂).pow 2)).comp (continuous_id.prodMk continuous_const))
      ((continuous_const.mul ((ucp_grad_cont hG₁).add (ucp_grad_cont hG₂))).comp (continuous_id.prodMk continuous_const))
  have hineq := closure_minimal (s := Set.Ioo (t_in + 1) t_hi1) (fun s hs => hopen_pt s hs) hcl
    (by rw [closure_Ioo htin_hi.ne]; exact ht)
  exact (mul_le_mul_of_nonneg_left hineq (Real.exp_pos _).le).trans_eq (by ring)

private lemma ucp_out_bd {τ t_in t_hi1 t_hi2 Ko : ℝ} (hτ_pos : 0 < τ)
    (htin_hi : t_in + 1 < t_hi1) (ht_hi : t_hi1 < t_hi2)
    {ρ : ℝ → ℝ} (hρ_one : ∀ s ≥ 1, ρ s = 1)
    {wo₁ wo₂ : ℝ × ℝ → ℝ} (_hwo₁ : ContDiff ℝ smTop wo₁) (_hwo₂ : ContDiff ℝ smTop wo₂)
    (hKo : ∀ t ∈ Set.Icc t_hi1 t_hi2, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (dt (dt wo₁) (t, θ) + dθ (dθ wo₁) (t, θ)) ^ 2 +
        (dt (dt wo₂) (t, θ) + dθ (dθ wo₂) (t, θ)) ^ 2 ≤ Ko)
    {G₁ G₂ : ℝ × ℝ → ℝ} (hG₁ : ContDiff ℝ smTop G₁) (hG₂ : ContDiff ℝ smTop G₂)
    (hG1_eq : ∀ q, G₁ q = ρ (q.1 - t_in) * wo₁ q) (hG2_eq : ∀ q, G₂ q = ρ (q.1 - t_in) * wo₂ q) :
    ∫ t in t_hi1..t_hi2, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (-2 * τ * t) * ((dt (dt G₁) (t, θ) + dθ (dθ G₁) (t, θ)) ^ 2 +
        (dt (dt G₂) (t, θ) + dθ (dθ G₂) (t, θ)) ^ 2) ≤
    2 * Real.pi * (t_hi2 - t_hi1) * Ko * Real.exp (-2 * τ * t_hi1) := by
  have hg_same : ∀ {G w : ℝ × ℝ → ℝ}, (∀ q, G q = ρ (q.1 - t_in) * w q) →
      ∀ t ≥ t_hi1, ∀ θ : ℝ, dt (dt G) (t, θ) + dθ (dθ G) (t, θ) = dt (dt w) (t, θ) + dθ (dθ w) (t, θ) := by
    intro G w hGw t ht θ
    have hgt : t_in + 1 < t := lt_of_lt_of_le htin_hi ht
    have hev : G =ᶠ[nhds (t, θ)] w :=
      Filter.eventually_of_mem ((isOpen_Ioi (a := t_in + 1)).preimage continuous_fst |>.mem_nhds hgt) fun q hq => by
        rw [hGw q, hρ_one (q.1 - t_in) (by linarith [show t_in + 1 < q.1 from hq]), one_mul]
    have hd := ucp_deriv_eq_of_ev hev
    rw [hd.2.2.1, hd.2.2.2]
  have hcf : Continuous (fun p : ℝ × ℝ => Real.exp (-2 * τ * p.1) *
      ((dt (dt G₁) p + dθ (dθ G₁) p) ^ 2 + (dt (dt G₂) p + dθ (dθ G₂) p) ^ 2)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (((ucp_lap_cont hG₁).pow 2).add ((ucp_lap_cont hG₂).pow 2))
  calc ∫ t in t_hi1..t_hi2, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-2 * τ * t) * ((dt (dt G₁) (t, θ) + dθ (dθ G₁) (t, θ)) ^ 2 +
          (dt (dt G₂) (t, θ) + dθ (dθ G₂) (t, θ)) ^ 2)
      ≤ ∫ _ in t_hi1..t_hi2, ∫ _ in (0 : ℝ)..(2 * Real.pi), (Ko * Real.exp (-2 * τ * t_hi1)) :=
        intervalIntegral.integral_mono_on ht_hi.le
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcf 0 (2 * Real.pi)).intervalIntegrable _ _)
          intervalIntegrable_const fun t ht =>
          intervalIntegral.integral_mono_on (by positivity)
            ((hcf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
            intervalIntegrable_const fun θ hθ => by
              rw [hg_same hG1_eq t ht.1 θ, hg_same hG2_eq t ht.1 θ]
              exact (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.1, hτ_pos]))
                (hKo t ht θ hθ) (by positivity) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    _ = 2 * Real.pi * (t_hi2 - t_hi1) * Ko * Real.exp (-2 * τ * t_hi1) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma ucp_prod_lap_le {Mρ t_in : ℝ} {ρ : ℝ → ℝ}
    (hρ_cd : ContDiff ℝ smTop ρ) (hρ'_cd : ContDiff ℝ smTop (deriv ρ))
    (hρ_bd : ∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1) (hMρ_ge : 1 ≤ Mρ)
    (hρ'_bd : ∀ s, |deriv ρ s| ≤ Mρ) (hρ''_bd : ∀ s, |deriv (deriv ρ) s| ≤ Mρ)
    {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ smTop w) (t θ : ℝ) :
    (dt (dt (fun q : ℝ × ℝ => ρ (q.1 - t_in) * w q)) (t, θ) +
      dθ (dθ (fun q : ℝ × ℝ => ρ (q.1 - t_in) * w q)) (t, θ)) ^ 2 ≤
    3 * Mρ ^ 2 * ((dt (dt w) (t, θ) + dθ (dθ w) (t, θ)) ^ 2 + 4 * dt w (t, θ) ^ 2 + w (t, θ) ^ 2) := by
  have hsm : smTop + 1 = smTop := rfl
  have hρt : HasDerivAt (fun s => ρ (s - t_in)) (deriv ρ (t - t_in)) t := by
    have h := (hρ_cd.differentiable smTop_ne_zero (t - t_in)).hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const t_in)
    simpa only [Function.comp_def, mul_one] using h
  have hρt2 : HasDerivAt (fun s => deriv ρ (s - t_in)) (deriv (deriv ρ) (t - t_in)) t := by
    have h := (hρ'_cd.differentiable smTop_ne_zero (t - t_in)).hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const t_in)
    simpa only [Function.comp_def, mul_one] using h
  have hdt_w := (hw.differentiable smTop_ne_zero (t, θ)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
  have hdt_w1 := ((contDiff_dt (by rwa [hsm] : ContDiff ℝ (smTop + 1) w)).differentiable smTop_ne_zero (t, θ)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
  have hdt_p : ∀ s, dt (fun q => ρ (q.1 - t_in) * w q) (s, θ) =
      deriv ρ (s - t_in) * w (s, θ) + ρ (s - t_in) * dt w (s, θ) := fun s => by
    have h1 : HasDerivAt (fun x => ρ (x - t_in)) (deriv ρ (s - t_in)) s := by
      have h := (hρ_cd.differentiable smTop_ne_zero (s - t_in)).hasDerivAt.comp s
        ((hasDerivAt_id' s).sub_const t_in)
      simpa only [Function.comp_def, mul_one] using h
    have h2 : HasDerivAt (fun x => w (x, θ)) _ s :=
      (hw.differentiable smTop_ne_zero (s, θ)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s θ))
    have hm : HasDerivAt (fun x => ρ (x - t_in) * w (x, θ)) _ s := h1.mul h2
    rw [show dt (fun q => ρ (q.1 - t_in) * w q) (s, θ) = deriv (fun x => ρ (x - t_in) * w (x, θ)) s from rfl,
      hm.deriv, ← dt_eq_fderiv (hw.differentiable smTop_ne_zero (s, θ))]
  have hdtt : dt (dt (fun q => ρ (q.1 - t_in) * w q)) (t, θ) =
      deriv (deriv ρ) (t - t_in) * w (t, θ) + 2 * deriv ρ (t - t_in) * dt w (t, θ) +
        ρ (t - t_in) * dt (dt w) (t, θ) := by
    have hm : HasDerivAt (fun s => deriv ρ (s - t_in) * w (s, θ) + ρ (s - t_in) * dt w (s, θ)) _ t :=
      (hρt2.mul hdt_w).add (hρt.mul hdt_w1)
    rw [show dt (dt (fun q => ρ (q.1 - t_in) * w q)) (t, θ) =
        deriv (fun s => dt (fun q => ρ (q.1 - t_in) * w q) (s, θ)) t from rfl,
      funext hdt_p, hm.deriv,
      ← dt_eq_fderiv (hw.differentiable smTop_ne_zero (t, θ)),
      ← dt_eq_fderiv ((contDiff_dt (by rwa [hsm])).differentiable smTop_ne_zero (t, θ))]
    dsimp only [Function.comp_def, id_eq]; ring
  have hdθθ : dθ (dθ (fun q => ρ (q.1 - t_in) * w q)) (t, θ) = ρ (t - t_in) * dθ (dθ w) (t, θ) := by
    have h1 : (fun s => dθ (fun q => ρ (q.1 - t_in) * w q) (t, s)) = fun s => ρ (t - t_in) * dθ w (t, s) :=
      funext fun s => deriv_const_mul (ρ (t - t_in))
        ((hw.differentiable smTop_ne_zero (t, s)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))).differentiableAt
    rw [show dθ (dθ (fun q => ρ (q.1 - t_in) * w q)) (t, θ) =
        deriv (fun s => dθ (fun q => ρ (q.1 - t_in) * w q) (t, s)) θ from rfl, h1]
    exact deriv_const_mul (ρ (t - t_in))
      (((contDiff_dθ (by rwa [hsm] : ContDiff ℝ (smTop + 1) w)).differentiable smTop_ne_zero (t, θ)).hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))).differentiableAt
  rw [hdtt, hdθθ]
  have hb1 : ρ (t - t_in) ^ 2 ≤ Mρ ^ 2 := by have := hρ_bd (t - t_in); nlinarith
  have hb2 : deriv ρ (t - t_in) ^ 2 ≤ Mρ ^ 2 := by
    have := hρ'_bd (t - t_in); nlinarith [sq_abs (deriv ρ (t - t_in)), abs_nonneg (deriv ρ (t - t_in))]
  have hb3 : deriv (deriv ρ) (t - t_in) ^ 2 ≤ Mρ ^ 2 := by
    have := hρ''_bd (t - t_in); nlinarith [sq_abs (deriv (deriv ρ) (t - t_in)), abs_nonneg (deriv (deriv ρ) (t - t_in))]
  have ha : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have hc := ha (ρ (t - t_in) * (dt (dt w) (t, θ) + dθ (dθ w) (t, θ)))
    (2 * deriv ρ (t - t_in) * dt w (t, θ)) (deriv (deriv ρ) (t - t_in) * w (t, θ))
  nlinarith [hc, hb1, hb2, hb3, sq_nonneg (dt (dt w) (t, θ) + dθ (dθ w) (t, θ)),
    sq_nonneg (dt w (t, θ)), sq_nonneg (w (t, θ))]

private lemma ucp_in_bd {z₀ : ℂ} {R r₀ τ t_in t_hi1 Mρ K_v : ℝ} {n : ℕ}
    (hr₀_pos : 0 < r₀) (hr₀_lt_R : r₀ < R) (hr₀_le_1 : r₀ ≤ 1)
    (htin_hi : t_in + 1 < t_hi1) (ht_hi1_eq : t_hi1 = Real.log (r₀ / 2))
    (hτ_le : τ ≤ (n + 4 : ℝ)) (hKv_nn : 0 ≤ K_v)
    {ρ : ℝ → ℝ} (hρ_cd : ContDiff ℝ smTop ρ) (hρ'_cd : ContDiff ℝ smTop (deriv ρ))
    (hρ_bd : ∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1) (hMρ_ge : 1 ≤ Mρ)
    (hρ'_bd : ∀ s, |deriv ρ s| ≤ Mρ) (hρ''_bd : ∀ s, |deriv (deriv ρ) s| ≤ Mρ)
    {u₁ u₂ : ℂ → ℝ} (hu₁ : ContDiff ℝ smTop u₁) (hu₂ : ContDiff ℝ smTop u₂)
    (hvan : ∀ z ∈ Metric.ball z₀ R,
      u₁ z ^ 2 + u₂ z ^ 2 + dx u₁ z ^ 2 + dy u₁ z ^ 2 + dx u₂ z ^ 2 + dy u₂ z ^ 2 +
        (dx (dx u₁) z + dy (dy u₁) z) ^ 2 + (dx (dx u₂) z + dy (dy u₂) z) ^ 2 ≤
      K_v * ‖z - z₀‖ ^ (2 * (n + 4)))
    {G₁ G₂ : ℝ × ℝ → ℝ} (hG₁ : ContDiff ℝ smTop G₁) (hG₂ : ContDiff ℝ smTop G₂)
    (hG_eq : ∀ q, q.1 < t_hi1 →
      let Φ : ℝ × ℝ → ℂ := fun p => z₀ + ((Real.exp p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℝ) * Complex.I)
      G₁ q = ρ (q.1 - t_in) * u₁ (Φ q) ∧ G₂ q = ρ (q.1 - t_in) * u₂ (Φ q)) :
    ∫ t in t_in..(t_in + 1), ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (-2 * τ * t) * ((dt (dt G₁) (t, θ) + dθ (dθ G₁) (t, θ)) ^ 2 +
        (dt (dt G₂) (t, θ) + dθ (dθ G₂) (t, θ)) ^ 2) ≤
    2 * Real.pi * (64 * Mρ ^ 2) * K_v * Real.exp (2 * ((n + 4 : ℝ) - τ) * (t_in + 1)) := by
  let Φ : ℝ × ℝ → ℂ := fun p => z₀ + ((Real.exp p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℝ) * Complex.I)
  have hΦ_cd : ContDiff ℝ smTop Φ :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_fst)).mul
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))
  have hΦ_norm : ∀ p : ℝ × ℝ, ‖Φ p - z₀‖ = Real.exp p.1 := fun p => by
    dsimp [Φ]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hprod_le : ∀ {w : ℝ × ℝ → ℝ}, ContDiff ℝ smTop w → ∀ t θ : ℝ,
      (dt (dt (fun q : ℝ × ℝ => ρ (q.1 - t_in) * w q)) (t, θ) +
        dθ (dθ (fun q : ℝ × ℝ => ρ (q.1 - t_in) * w q)) (t, θ)) ^ 2 ≤
      3 * Mρ ^ 2 * ((dt (dt w) (t, θ) + dθ (dθ w) (t, θ)) ^ 2 + 4 * dt w (t, θ) ^ 2 + w (t, θ) ^ 2) :=
    fun hw t θ => ucp_prod_lap_le hρ_cd hρ'_cd hρ_bd hMρ_ge hρ'_bd hρ''_bd hw t θ
  have hcf : Continuous (fun p : ℝ × ℝ => Real.exp (-2 * τ * p.1) *
      ((dt (dt G₁) p + dθ (dθ G₁) p) ^ 2 + (dt (dt G₂) p + dθ (dθ G₂) p) ^ 2)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (((ucp_lap_cont hG₁).pow 2).add ((ucp_lap_cont hG₂).pow 2))
  calc ∫ t in t_in..(t_in + 1), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-2 * τ * t) * ((dt (dt G₁) (t, θ) + dθ (dθ G₁) (t, θ)) ^ 2 +
          (dt (dt G₂) (t, θ) + dθ (dθ G₂) (t, θ)) ^ 2)
      ≤ ∫ _ in t_in..(t_in + 1), ∫ _ in (0 : ℝ)..(2 * Real.pi),
          (64 * Mρ ^ 2 * K_v * Real.exp (2 * ((n + 4 : ℝ) - τ) * (t_in + 1))) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcf 0 (2 * Real.pi)).intervalIntegrable _ _)
          intervalIntegrable_const fun t ht =>
          intervalIntegral.integral_mono_on (by positivity)
            ((hcf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
            intervalIntegrable_const fun θ _ => by
              have hlt_hi : t < t_hi1 := by linarith [ht.2]
              have hev1 : G₁ =ᶠ[nhds (t, θ)] fun q => ρ (q.1 - t_in) * u₁ (Φ q) :=
                Filter.eventually_of_mem ((isOpen_Iio (a := t_hi1)).preimage continuous_fst |>.mem_nhds hlt_hi)
                  fun q hq => (hG_eq q hq).1
              have hev2 : G₂ =ᶠ[nhds (t, θ)] fun q => ρ (q.1 - t_in) * u₂ (Φ q) :=
                Filter.eventually_of_mem ((isOpen_Iio (a := t_hi1)).preimage continuous_fst |>.mem_nhds hlt_hi)
                  fun q hq => (hG_eq q hq).2
              have hd1 := ucp_deriv_eq_of_ev hev1
              have hd2 := ucp_deriv_eq_of_ev hev2
              rw [hd1.2.2.1, hd1.2.2.2, hd2.2.2.1, hd2.2.2.2]
              have hp1 := polar_identities z₀ hu₁ (t, θ)
              have hp2 := polar_identities z₀ hu₂ (t, θ)
              have h1 := hprod_le (hu₁.comp hΦ_cd) t θ
              have h2 := hprod_le (hu₂.comp hΦ_cd) t θ
              dsimp only [Function.comp_def] at h1 h2
              have he_half : Real.exp t ≤ r₀ / 2 :=
                (Real.exp_le_exp.mpr (ht_hi1_eq ▸ (ht.2.trans htin_hi.le))).trans_eq (Real.exp_log (by positivity))
              have hmem : Φ (t, θ) ∈ Metric.ball z₀ R := by
                rw [Metric.mem_ball, dist_eq_norm, hΦ_norm]; linarith
              have hvan_p := hvan (Φ (t, θ)) hmem
              rw [hΦ_norm, ← Real.exp_nat_mul] at hvan_p
              have he_le_1 : Real.exp (2 * t) ≤ 1 := by
                rw [show Real.exp (2 * t) = Real.exp t ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
                have he1 : Real.exp t ≤ 1 := he_half.trans (by linarith [hr₀_le_1])
                exact (pow_le_pow_left₀ (Real.exp_pos t).le he1 2).trans_eq (one_pow 2)
              have he2_le_1 : Real.exp (2 * t) ^ 2 ≤ 1 :=
                (pow_le_pow_left₀ (Real.exp_pos _).le he_le_1 2).trans_eq (one_pow 2)
              have hdt1 : dt (fun q => u₁ (Φ q)) (t, θ) ^ 2 ≤
                  Real.exp (2 * t) * (dx u₁ (Φ (t, θ)) ^ 2 + dy u₁ (Φ (t, θ)) ^ 2) := by
                linarith [hp1.1, sq_nonneg (dθ (fun q => u₁ (Φ q)) (t, θ))]
              have hdt2 : dt (fun q => u₂ (Φ q)) (t, θ) ^ 2 ≤
                  Real.exp (2 * t) * (dx u₂ (Φ (t, θ)) ^ 2 + dy u₂ (Φ (t, θ)) ^ 2) := by
                linarith [hp2.1, sq_nonneg (dθ (fun q => u₂ (Φ q)) (t, θ))]
              have hsum_b :
                  (dt (dt (fun q => u₁ (Φ q))) (t, θ) + dθ (dθ (fun q => u₁ (Φ q))) (t, θ)) ^ 2 +
                    4 * dt (fun q => u₁ (Φ q)) (t, θ) ^ 2 + u₁ (Φ (t, θ)) ^ 2 +
                  ((dt (dt (fun q => u₂ (Φ q))) (t, θ) + dθ (dθ (fun q => u₂ (Φ q))) (t, θ)) ^ 2 +
                    4 * dt (fun q => u₂ (Φ q)) (t, θ) ^ 2 + u₂ (Φ (t, θ)) ^ 2) ≤
                  4 * (K_v * Real.exp (((2 * (n + 4) : ℕ) : ℝ) * t)) := by
                rw [hp1.2, hp2.2, mul_pow, mul_pow]
                have hl1 := mul_le_mul_of_nonneg_right he2_le_1 (sq_nonneg (dx (dx u₁) (Φ (t, θ)) + dy (dy u₁) (Φ (t, θ))))
                have hl2 := mul_le_mul_of_nonneg_right he2_le_1 (sq_nonneg (dx (dx u₂) (Φ (t, θ)) + dy (dy u₂) (Φ (t, θ))))
                have hg1 := mul_le_mul_of_nonneg_right he_le_1
                  (add_nonneg (sq_nonneg (dx u₁ (Φ (t, θ)))) (sq_nonneg (dy u₁ (Φ (t, θ)))))
                have hg2 := mul_le_mul_of_nonneg_right he_le_1
                  (add_nonneg (sq_nonneg (dx u₂ (Φ (t, θ)))) (sq_nonneg (dy u₂ (Φ (t, θ)))))
                rw [one_mul] at hl1 hl2 hg1 hg2
                linarith [hvan_p, hdt1, hdt2, hl1, hl2, hg1, hg2,
                  sq_nonneg (dx (dx u₁) (Φ (t, θ)) + dy (dy u₁) (Φ (t, θ))),
                  sq_nonneg (dx (dx u₂) (Φ (t, θ)) + dy (dy u₂) (Φ (t, θ))),
                  sq_nonneg (dx u₁ (Φ (t, θ))), sq_nonneg (dy u₁ (Φ (t, θ))),
                  sq_nonneg (dx u₂ (Φ (t, θ))), sq_nonneg (dy u₂ (Φ (t, θ))),
                  sq_nonneg (u₁ (Φ (t, θ))), sq_nonneg (u₂ (Φ (t, θ)))]
              have hmul_exp : Real.exp (-2 * τ * t) * Real.exp (((2 * (n + 4) : ℕ) : ℝ) * t) ≤
                  Real.exp (2 * ((n + 4 : ℝ) - τ) * (t_in + 1)) := by
                rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
                have hdiff : -2 * τ * t + ((2 * (n + 4) : ℕ) : ℝ) * t = 2 * ((n + 4 : ℝ) - τ) * t := by
                  push_cast; ring
                rw [hdiff]
                exact mul_le_mul_of_nonneg_left ht.2 (by linarith [hτ_le])
              have hstep_sum := add_le_add h1 h2
              have hsum_le : (dt (dt fun q => ρ (q.1 - t_in) * u₁ (Φ q)) (t, θ) +
                    dθ (dθ fun q => ρ (q.1 - t_in) * u₁ (Φ q)) (t, θ)) ^ 2 +
                  (dt (dt fun q => ρ (q.1 - t_in) * u₂ (Φ q)) (t, θ) +
                    dθ (dθ fun q => ρ (q.1 - t_in) * u₂ (Φ q)) (t, θ)) ^ 2 ≤
                  3 * Mρ ^ 2 * (4 * (K_v * Real.exp (((2 * (n + 4) : ℕ) : ℝ) * t))) :=
                (hstep_sum.trans_eq (mul_add _ _ _).symm).trans
                  (mul_le_mul_of_nonneg_left hsum_b (by positivity))
              have hA' : Real.exp (-2 * τ * t) *
                  ((dt (dt fun q => ρ (q.1 - t_in) * u₁ (Φ q)) (t, θ) +
                    dθ (dθ fun q => ρ (q.1 - t_in) * u₁ (Φ q)) (t, θ)) ^ 2 +
                   (dt (dt fun q => ρ (q.1 - t_in) * u₂ (Φ q)) (t, θ) +
                    dθ (dθ fun q => ρ (q.1 - t_in) * u₂ (Φ q)) (t, θ)) ^ 2) ≤
                  12 * Mρ ^ 2 * K_v * (Real.exp (-2 * τ * t) * Real.exp (((2 * (n + 4) : ℕ) : ℝ) * t)) :=
                (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (-2 * τ * t)).le).trans_eq (by ring)
              refine hA'.trans ?_
              have hstep_e := mul_le_mul_of_nonneg_left hmul_exp (by positivity : 0 ≤ 12 * Mρ ^ 2 * K_v)
              have h12 : 12 * Mρ ^ 2 * K_v * Real.exp (2 * ((n + 4 : ℝ) - τ) * (t_in + 1)) ≤
                  64 * Mρ ^ 2 * K_v * Real.exp (2 * ((n + 4 : ℝ) - τ) * (t_in + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (sq_nonneg Mρ) hKv_nn]) (Real.exp_pos _).le
              exact hstep_e.trans h12
    _ = 2 * Real.pi * (64 * Mρ ^ 2) * K_v * Real.exp (2 * ((n + 4 : ℝ) - τ) * (t_in + 1)) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma ucp_zero_tails {a b t_in t_hi2 : ℝ} (ha : a ≤ t_in) (hb : t_hi2 ≤ b)
    {FR : ℝ → ℝ}
    (hL : ∀ t < t_in, FR t = 0) (hR : ∀ t > t_hi2, FR t = 0) :
    ∫ t in a..t_in, FR t = 0 ∧ ∫ t in t_hi2..b, FR t = 0 := by
  constructor
  · rw [intervalIntegral.integral_of_le ha, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hL t ht.2
  · rw [intervalIntegral.integral_of_le hb, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hR t ht.1

private lemma ucp_conclude {z₀ : ℂ} {r₀ M : ℝ}
    {u₁ u₂ : ℂ → ℝ} (w₁ w₂ : ℝ × ℝ → ℝ)
    (hw₁_eq : ∀ p, w₁ p = u₁ (z₀ + ((Real.exp p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℝ) * Complex.I)))
    (hw₂_eq : ∀ p, w₂ p = u₂ (z₀ + ((Real.exp p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℝ) * Complex.I)))
    (hw₁_c : Continuous w₁) (hw₂_c : Continuous w₂)
    (hdecay : ∀ t_lo : ℝ, t_lo < Real.log (r₀ / 4) → ∀ n : ℕ, 1 ≤ n →
      ∫ t in t_lo..Real.log (r₀ / 4), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (w₁ (t, θ) ^ 2 + w₂ (t, θ) ^ 2) ≤ M * ((1 / 2 : ℝ) ^ (2 * n + 1)))
    {z : ℂ} (hz0 : z ≠ z₀) (hr_lt : ‖z - z₀‖ < r₀ / 4) :
    u₁ z = 0 ∧ u₂ z = 0 := by
  have hr_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz0)
  let t_z : ℝ := Real.log ‖z - z₀‖
  let t_lo : ℝ := t_z - 1
  have htz_lt : t_z < Real.log (r₀ / 4) := Real.log_lt_log hr_pos hr_lt
  have ht_lo_lt : t_lo < Real.log (r₀ / 4) := by linarith
  have hsq_c : Continuous (fun p : ℝ × ℝ => w₁ p ^ 2 + w₂ p ^ 2) := (hw₁_c.pow 2).add (hw₂_c.pow 2)
  have hzero_int : ∫ t in t_lo..Real.log (r₀ / 4),
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (w₁ (t, θ) ^ 2 + w₂ (t, θ) ^ 2)) = 0 := by
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg ht_lo_lt.le
      fun _ _ => intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hlim : Tendsto (fun n : ℕ => M * (1 / 2 : ℝ) ^ (2 * n + 1)) atTop (nhds 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      have hlim' := (hp.const_mul (1 / 2 : ℝ)).const_mul M
      rw [mul_zero, mul_zero] at hlim'
      refine hlim'.congr fun n => ?_
      congr 1; rw [pow_succ, pow_mul]; norm_num; ring
    exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, fun n hn => hdecay t_lo ht_lo_lt n hn⟩)
  let θ_z : ℝ := if 0 ≤ Complex.arg (z - z₀) then Complex.arg (z - z₀) else Complex.arg (z - z₀) + 2 * Real.pi
  have hθ_mem : θ_z ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp [θ_z]; split_ifs with h
    · exact ⟨h, (Complex.arg_le_pi _).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg (z - z₀)], by linarith⟩
  have hΦz : z₀ + ((Real.exp t_z : ℝ) : ℂ) * Complex.exp ((θ_z : ℝ) * Complex.I) = z := by
    dsimp [t_z]; rw [Real.exp_log hr_pos]
    have harg : Complex.exp ((θ_z : ℂ) * Complex.I) = Complex.exp ((Complex.arg (z - z₀) : ℂ) * Complex.I) := by
      dsimp [θ_z]; split_ifs
      · rfl
      · rw [show (((Complex.arg (z - z₀) + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            ((Complex.arg (z - z₀) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [harg, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  have ht_zero := eq_zero_on_Icc_of_integral_eq_zero ht_lo_lt
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hsq_c 0 (2 * Real.pi))
    (fun _ => intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    hzero_int t_z ⟨by dsimp [t_lo]; linarith, htz_lt.le⟩
  have hpt0 := eq_zero_on_Icc_of_integral_eq_zero (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi)
    (hsq_c.comp (continuous_const.prodMk continuous_id))
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) ht_zero θ_z hθ_mem
  dsimp only [Function.comp_apply, id_eq] at hpt0
  rw [hw₁_eq (t_z, θ_z), hw₂_eq (t_z, θ_z), hΦz] at hpt0
  exact ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u₂ z)]) (sq_nonneg _)),
         sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u₁ z)]) (sq_nonneg _))⟩

lemma eq_zero_of_infinite_vanishing {z₀ : ℂ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    {u₁ u₂ : ℂ → ℝ} (hu₁ : ContDiff ℝ smTop u₁) (hu₂ : ContDiff ℝ smTop u₂)
    (hpde : ∀ z ∈ Metric.ball z₀ R,
      (dx (dx u₁) z + dy (dy u₁) z) ^ 2 + (dx (dx u₂) z + dy (dy u₂) z) ^ 2 ≤
        C * (dx u₁ z ^ 2 + dy u₁ z ^ 2 + dx u₂ z ^ 2 + dy u₂ z ^ 2 + u₁ z ^ 2 + u₂ z ^ 2))
    (hvan : ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Metric.ball z₀ R,
      u₁ z ^ 2 + u₂ z ^ 2 + dx u₁ z ^ 2 + dy u₁ z ^ 2 + dx u₂ z ^ 2 + dy u₂ z ^ 2 +
        (dx (dx u₁) z + dy (dy u₁) z) ^ 2 + (dx (dx u₂) z + dy (dy u₂) z) ^ 2 ≤
        K * ‖z - z₀‖ ^ (2 * N)) :
    ∀ z ∈ Metric.ball z₀ (min (R / 8) (min (1 / 4) (1 / (16 * (C + 1))))), u₁ z = 0 ∧ u₂ z = 0 := by
  let r₀ : ℝ := min (R / 2) (min 1 (1 / (4 * (C + 1))))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt_R : r₀ < R := (min_le_left _ _).trans_lt (by linarith)
  have hr₀_le_1 : r₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hCr₀ : C * r₀ ^ 2 ≤ 1 / 24 := by
    have h1 : r₀ ≤ 1 / (4 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : r₀ ^ 2 ≤ 1 / (16 * (C + 1) ^ 2) := by
      have := pow_le_pow_left₀ hr₀_pos.le h1 2
      have heq : (1 / (4 * (C + 1))) ^ 2 = 1 / (16 * (C + 1) ^ 2) := by field_simp; ring
      rwa [heq] at this
    calc C * r₀ ^ 2 ≤ C * (1 / (16 * (C + 1) ^ 2)) := mul_le_mul_of_nonneg_left h2 hC
      _ = C / (16 * (C + 1) ^ 2) := by ring
      _ ≤ 1 / 24 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith [sq_nonneg (C - 1)])
  let Φ : ℝ × ℝ → ℂ := fun p => z₀ + ((Real.exp p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℝ) * Complex.I)
  have hΦ_cd : ContDiff ℝ smTop Φ :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_fst)).mul
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))
  have hΦ_per : ∀ t θ, Φ (t, θ + 2 * Real.pi) = Φ (t, θ) := fun t θ => by
    dsimp [Φ]; congr 2
    rw [show (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = ((θ : ℂ) * Complex.I) + 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hΦ_norm : ∀ p : ℝ × ℝ, ‖Φ p - z₀‖ = Real.exp p.1 := fun p => by
    dsimp [Φ]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one]
  let t_hi1 : ℝ := Real.log (r₀ / 2)
  let t_hi2 : ℝ := Real.log (3 * r₀ / 4)
  have ht_hi : t_hi1 < t_hi2 := Real.log_lt_log (by positivity) (by linarith)
  obtain ⟨φ_out, hφo_cd, _, hφo_one, hφo_zero⟩ := exists_step_cutoff (a := t_hi1) (b := t_hi2) ht_hi
  let ψ_out : ℝ → ℝ := fun t => 1 - φ_out t
  have hψo_cd : ContDiff ℝ smTop ψ_out := contDiff_const.sub hφo_cd
  have hψo_one : ∀ t ≤ t_hi1, ψ_out t = 1 := fun t ht => by dsimp [ψ_out]; rw [hφo_one t ht, sub_zero]
  have hψo_zero : ∀ t ≥ t_hi2, ψ_out t = 0 := fun t ht => by dsimp [ψ_out]; rw [hφo_zero t ht, sub_self]
  obtain ⟨ρ, Mρ, hρ_cd, hρ_bd, hρ_zero, hρ_one, hMρ_ge, hρ'_cd, hρ'_bd, hρ''_bd⟩ := ucp_rho_bounds
  let w₁ : ℝ × ℝ → ℝ := fun p => u₁ (Φ p)
  let w₂ : ℝ × ℝ → ℝ := fun p => u₂ (Φ p)
  let wo₁ : ℝ × ℝ → ℝ := fun p => ψ_out p.1 * w₁ p
  let wo₂ : ℝ × ℝ → ℝ := fun p => ψ_out p.1 * w₂ p
  have hw₁_cd : ContDiff ℝ smTop w₁ := hu₁.comp hΦ_cd
  have hw₂_cd : ContDiff ℝ smTop w₂ := hu₂.comp hΦ_cd
  have hwo₁_cd : ContDiff ℝ smTop wo₁ := (hψo_cd.comp contDiff_fst).mul hw₁_cd
  have hwo₂_cd : ContDiff ℝ smTop wo₂ := (hψo_cd.comp contDiff_fst).mul hw₂_cd
  have hlap_o_c : Continuous (fun p => (dt (dt wo₁) p + dθ (dθ wo₁) p) ^ 2 + (dt (dt wo₂) p + dθ (dθ wo₂) p) ^ 2) :=
    ((ucp_lap_cont hwo₁_cd).pow 2).add ((ucp_lap_cont hwo₂_cd).pow 2)
  obtain ⟨K_out, hK_out⟩ := ((isCompact_Icc (a := t_hi1) (b := t_hi2)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn hlap_o_c.continuousOn
  let Ko : ℝ := max K_out 0
  have hKo_bd : ∀ t ∈ Set.Icc t_hi1 t_hi2, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (dt (dt wo₁) (t, θ) + dθ (dθ wo₁) (t, θ)) ^ 2 +
        (dt (dt wo₂) (t, θ) + dθ (dθ wo₂) (t, θ)) ^ 2 ≤ Ko := fun t ht θ hθ =>
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hK_out (t, θ) ⟨ht, hθ⟩).trans (le_max_left _ _))
  have hdecay : ∀ (t_lo : ℝ), t_lo < Real.log (r₀ / 4) → ∀ n : ℕ, 1 ≤ n →
      ∫ t in t_lo..Real.log (r₀ / 4), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (w₁ (t, θ) ^ 2 + w₂ (t, θ) ^ 2) ≤
      24 * (2 * Real.pi * (t_hi2 - t_hi1) * Ko) * ((1 / 2 : ℝ) ^ (2 * n + 1)) := by
    intro t_lo ht_lo n hn
    let τ : ℝ := (n : ℝ) + 1 / 2
    have hτ_pos : 0 < τ := by dsimp [τ]; positivity
    have hτ_le : τ ≤ (n + 4 : ℝ) := by dsimp [τ]; linarith
    have hK_van := Classical.choose_spec (hvan (n + 4))
    let K_v := Classical.choose (hvan (n + 4))
    have hbound_tin : ∀ t_in : ℝ, t_in + 1 < t_lo →
        ∫ t in t_lo..Real.log (r₀ / 4), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (-2 * τ * t) * (w₁ (t, θ) ^ 2 + w₂ (t, θ) ^ 2) ≤
        24 * (2 * Real.pi * (t_hi2 - t_hi1) * Ko * Real.exp (-2 * τ * t_hi1)) +
        24 * (2 * Real.pi * (64 * Mρ ^ 2) * K_v * Real.exp (2 * ((n + 4 : ℝ) - τ) * (t_in + 1))) := by
      intro t_in htin
      have htin_hi : t_in + 1 < t_hi1 := (htin.trans ht_lo).trans (Real.log_lt_log (by positivity) (by linarith))
      let a : ℝ := t_in - 1; let b : ℝ := t_hi2 + 1
      have hab : a ≤ b := by linarith
      let G₁ : ℝ × ℝ → ℝ := fun p => ρ (p.1 - t_in) * wo₁ p
      let G₂ : ℝ × ℝ → ℝ := fun p => ρ (p.1 - t_in) * wo₂ p
      have hG₁_cd : ContDiff ℝ smTop G₁ := (hρ_cd.comp (contDiff_fst.sub contDiff_const)).mul hwo₁_cd
      have hG₂_cd : ContDiff ℝ smTop G₂ := (hρ_cd.comp (contDiff_fst.sub contDiff_const)).mul hwo₂_cd
      have hG1_supp : ∀ t θ, t ∉ Set.Ioo a b → G₁ (t, θ) = 0 := fun t θ ht => by
        by_cases h1 : t ≤ t_in
        · dsimp [G₁]; rw [hρ_zero (t - t_in) (by linarith), zero_mul]
        · have h2 : t_hi2 ≤ t := by by_contra hlt; exact ht ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
          dsimp [G₁, wo₁]; rw [hψo_zero t h2, zero_mul, mul_zero]
      have hG2_supp : ∀ t θ, t ∉ Set.Ioo a b → G₂ (t, θ) = 0 := fun t θ ht => by
        by_cases h1 : t ≤ t_in
        · dsimp [G₂]; rw [hρ_zero (t - t_in) (by linarith), zero_mul]
        · have h2 : t_hi2 ≤ t := by by_contra hlt; exact ht ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
          dsimp [G₂, wo₂]; rw [hψo_zero t h2, zero_mul, mul_zero]
      have hc1 := ucp_hcar_single n hn hab hG₁_cd (fun t θ => by dsimp [G₁, wo₁, w₁]; rw [hΦ_per]) hG1_supp
      have hc2 := ucp_hcar_single n hn hab hG₂_cd (fun t θ => by dsimp [G₂, wo₂, w₂]; rw [hΦ_per]) hG2_supp
      let FL : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-2 * τ * t) * ((dt G₁ (t, θ) ^ 2 + dθ G₁ (t, θ) ^ 2 + G₁ (t, θ) ^ 2) +
          (dt G₂ (t, θ) ^ 2 + dθ G₂ (t, θ) ^ 2 + G₂ (t, θ) ^ 2))
      let FR : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-2 * τ * t) * ((dt (dt G₁) (t, θ) + dθ (dθ G₁) (t, θ)) ^ 2 +
          (dt (dt G₂) (t, θ) + dθ (dθ G₂) (t, θ)) ^ 2)
      have hcar : (1 / 12 : ℝ) * ∫ t in a..b, FL t ≤ ∫ t in a..b, FR t := by
        have htot := add_le_add hc1 hc2
        have haddL := ucp_double_add (a := a) (b := b)
          (F := fun p => Real.exp (-2 * τ * p.1) * (dt G₁ p ^ 2 + dθ G₁ p ^ 2 + G₁ p ^ 2))
          (G := fun p => Real.exp (-2 * τ * p.1) * (dt G₂ p ^ 2 + dθ G₂ p ^ 2 + G₂ p ^ 2))
          ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (ucp_grad_cont hG₁_cd))
          ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (ucp_grad_cont hG₂_cd))
        have haddR := ucp_double_add (a := a) (b := b)
          (F := fun p => Real.exp (-2 * τ * p.1) * (dt (dt G₁) p + dθ (dθ G₁) p) ^ 2)
          (G := fun p => Real.exp (-2 * τ * p.1) * (dt (dt G₂) p + dθ (dθ G₂) p) ^ 2)
          ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul ((ucp_lap_cont hG₁_cd).pow 2))
          ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul ((ucp_lap_cont hG₂_cd).pow 2))
        rw [← mul_add, haddL, haddR] at htot
        simpa only [← mul_add] using htot
      have hFL_c : Continuous FL := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
          ((ucp_grad_cont hG₁_cd).add (ucp_grad_cont hG₂_cd))) 0 (2 * Real.pi)
      have hFR_c : Continuous FR := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
          (((ucp_lap_cont hG₁_cd).pow 2).add ((ucp_lap_cont hG₂_cd).pow 2))) 0 (2 * Real.pi)
      have hdt0 : ∀ p, dt (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := fun p => deriv_const p.1 0
      have hdθ0 : ∀ p, dθ (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := fun p => deriv_const p.2 0
      have hdtt0 : ∀ p, dt (dt (fun _ : ℝ × ℝ => (0 : ℝ))) p = 0 := fun p => by
        show deriv (fun s => dt (fun _ => (0 : ℝ)) (s, p.2)) p.1 = 0; simp_rw [hdt0]; exact deriv_const p.1 0
      have hdθθ0 : ∀ p, dθ (dθ (fun _ : ℝ × ℝ => (0 : ℝ))) p = 0 := fun p => by
        show deriv (fun s => dθ (fun _ => (0 : ℝ)) (p.1, s)) p.2 = 0; simp_rw [hdθ0]; exact deriv_const p.2 0
      have htails := ucp_zero_tails (a := a) (b := b) (t_in := t_in) (t_hi2 := t_hi2)
        (by dsimp [a]; linarith) (by dsimp [b]; linarith) (FR := FR)
        (fun t ht => (intervalIntegral.integral_congr fun θ _ => by
          have hd1 := ucp_deriv_eq_of_ev (p := (t, θ)) (F := G₁) (G := fun _ => (0 : ℝ))
            (Filter.eventually_of_mem ((isOpen_Iio.preimage continuous_fst).mem_nhds ht) fun q hq => by
              dsimp [G₁]; rw [hρ_zero (q.1 - t_in) (by linarith [show q.1 < t_in from hq]), zero_mul])
          have hd2 := ucp_deriv_eq_of_ev (p := (t, θ)) (F := G₂) (G := fun _ => (0 : ℝ))
            (Filter.eventually_of_mem ((isOpen_Iio.preimage continuous_fst).mem_nhds ht) fun q hq => by
              dsimp [G₂]; rw [hρ_zero (q.1 - t_in) (by linarith [show q.1 < t_in from hq]), zero_mul])
          rw [hd1.2.2.1, hd1.2.2.2, hd2.2.2.1, hd2.2.2.2, hdtt0, hdθθ0]; ring).trans intervalIntegral.integral_zero)
        (fun t ht => (intervalIntegral.integral_congr fun θ _ => by
          have hd1 := ucp_deriv_eq_of_ev (p := (t, θ)) (F := G₁) (G := fun _ => (0 : ℝ))
            (Filter.eventually_of_mem ((isOpen_Ioi.preimage continuous_fst).mem_nhds ht) fun q hq => by
              dsimp [G₁, wo₁]; rw [hψo_zero q.1 (show t_hi2 < q.1 from hq).le, zero_mul, mul_zero])
          have hd2 := ucp_deriv_eq_of_ev (p := (t, θ)) (F := G₂) (G := fun _ => (0 : ℝ))
            (Filter.eventually_of_mem ((isOpen_Ioi.preimage continuous_fst).mem_nhds ht) fun q hq => by
              dsimp [G₂, wo₂]; rw [hψo_zero q.1 (show t_hi2 < q.1 from hq).le, zero_mul, mul_zero])
          rw [hd1.2.2.1, hd1.2.2.2, hd2.2.2.1, hd2.2.2.2, hdtt0, hdθθ0]; ring).trans intervalIntegral.integral_zero)
      have hFR_mid : ∫ t in (t_in + 1)..t_hi1, FR t ≤ (1 / 24 : ℝ) * ∫ t in (t_in + 1)..t_hi1, FL t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on htin_hi.le (hFR_c.intervalIntegrable _ _)
          ((hFL_c.const_mul _).intervalIntegrable _ _) fun t ht => ?_
        dsimp [FR, FL]; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on (by positivity)
          ((((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
            (((ucp_lap_cont hG₁_cd).pow 2).add ((ucp_lap_cont hG₂_cd).pow 2))).comp
            (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) _ _)
          (((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
            ((ucp_grad_cont hG₁_cd).add (ucp_grad_cont hG₂_cd)))).comp
            (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) _ _)
          fun θ _ => by
            simpa [mul_assoc] using ucp_mid_pt hC hr₀_pos hr₀_lt_R hr₀_le_1 hCr₀ htin_hi rfl hu₁ hu₂ hpde
              hG₁_cd hG₂_cd (fun q h1 h2 => by
                dsimp [G₁, G₂, wo₁, wo₂, w₁, w₂]
                rw [hρ_one (q.1 - t_in) (by linarith), hψo_one q.1 h2.le]; exact ⟨by ring, by ring⟩) ht θ
      have hout := ucp_out_bd hτ_pos htin_hi ht_hi hρ_one hwo₁_cd hwo₂_cd hKo_bd hG₁_cd hG₂_cd
        (fun _ => rfl) (fun _ => rfl)
      have hin := ucp_in_bd hr₀_pos hr₀_lt_R hr₀_le_1 htin_hi rfl hτ_le hK_van.1
        hρ_cd hρ'_cd hρ_bd hMρ_ge hρ'_bd hρ''_bd hu₁ hu₂ hK_van.2 hG₁_cd hG₂_cd
        (fun q hq => by
          dsimp [G₁, G₂, wo₁, wo₂, w₁, w₂]; rw [hψo_one q.1 hq.le, one_mul, one_mul]; exact ⟨rfl, rfl⟩)
      have hsplit_R : ∫ t in a..b, FR t =
          (∫ t in a..t_in, FR t) + (∫ t in t_in..(t_in + 1), FR t) +
          (∫ t in (t_in + 1)..t_hi1, FR t) + (∫ t in t_hi1..t_hi2, FR t) + (∫ t in t_hi2..b, FR t) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hFR_c.intervalIntegrable a t_in) (hFR_c.intervalIntegrable t_in (t_in + 1)),
          intervalIntegral.integral_add_adjacent_intervals (hFR_c.intervalIntegrable a (t_in + 1)) (hFR_c.intervalIntegrable (t_in + 1) t_hi1),
          intervalIntegral.integral_add_adjacent_intervals (hFR_c.intervalIntegrable a t_hi1) (hFR_c.intervalIntegrable t_hi1 t_hi2),
          intervalIntegral.integral_add_adjacent_intervals (hFR_c.intervalIntegrable a t_hi2) (hFR_c.intervalIntegrable t_hi2 b)]
      have hFL_nn : ∀ t, 0 ≤ FL t := fun t => intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
      have hFL_mid_le : ∫ t in (t_in + 1)..t_hi1, FL t ≤ ∫ t in a..b, FL t := by
        have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hFL_c.intervalIntegrable a (t_in + 1)) (hFL_c.intervalIntegrable (t_in + 1) t_hi1)
        have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hFL_c.intervalIntegrable a t_hi1) (hFL_c.intervalIntegrable t_hi1 b)
        linarith [hsp1, hsp2,
          intervalIntegral.integral_nonneg (μ := volume) (show a ≤ t_in + 1 by dsimp [a]; linarith) fun t _ => hFL_nn t,
          intervalIntegral.integral_nonneg (μ := volume) (show t_hi1 ≤ b by dsimp [b]; linarith) fun t _ => hFL_nn t]
      have hobs_le : ∫ t in t_lo..Real.log (r₀ / 4), ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.exp (-2 * τ * t) * (w₁ (t, θ) ^ 2 + w₂ (t, θ) ^ 2) ≤
          ∫ t in (t_in + 1)..t_hi1, FL t := by
        have ht3 : Real.log (r₀ / 4) ≤ t_hi1 := Real.log_le_log (by positivity) (by linarith)
        have hsub : ∫ t in t_lo..Real.log (r₀ / 4), FL t ≤ ∫ t in (t_in + 1)..t_hi1, FL t := by
          have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hFL_c.intervalIntegrable (t_in + 1) t_lo) (hFL_c.intervalIntegrable t_lo (Real.log (r₀ / 4)))
          have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hFL_c.intervalIntegrable (t_in + 1) (Real.log (r₀ / 4))) (hFL_c.intervalIntegrable (Real.log (r₀ / 4)) t_hi1)
          linarith [hs1, hs2,
            intervalIntegral.integral_nonneg (μ := volume) htin.le fun t _ => hFL_nn t,
            intervalIntegral.integral_nonneg (μ := volume) ht3 fun t _ => hFL_nn t]
        have hcw : Continuous (fun p : ℝ × ℝ => Real.exp (-2 * τ * p.1) * (w₁ p ^ 2 + w₂ p ^ 2)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
            ((hw₁_cd.continuous.pow 2).add (hw₂_cd.continuous.pow 2))
        refine (intervalIntegral.integral_mono_on ht_lo.le
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcw 0 (2 * Real.pi)).intervalIntegrable _ _)
          (hFL_c.intervalIntegrable _ _) fun t ht =>
          intervalIntegral.integral_mono_on (by positivity)
            ((hcw.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) _ _)
            ((((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
              ((ucp_grad_cont hG₁_cd).add (ucp_grad_cont hG₂_cd))).comp
              (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) _ _)
            fun θ _ => by
              have he1 : G₁ (t, θ) = w₁ (t, θ) := by
                dsimp [G₁, wo₁]; rw [hρ_one (t - t_in) (by linarith [ht.1]), hψo_one t (ht.2.trans ht3), one_mul, one_mul]
              have he2 : G₂ (t, θ) = w₂ (t, θ) := by
                dsimp [G₂, wo₂]; rw [hρ_one (t - t_in) (by linarith [ht.1]), hψo_one t (ht.2.trans ht3), one_mul, one_mul]
              rw [he1, he2]; dsimp only [Function.comp_def, id_eq]
              nlinarith [Real.exp_pos (-2 * τ * t), sq_nonneg (dt G₁ (t, θ)), sq_nonneg (dθ G₁ (t, θ)),
                sq_nonneg (dt G₂ (t, θ)), sq_nonneg (dθ G₂ (t, θ))]).trans hsub
      rw [hsplit_R, htails.1, htails.2, zero_add, add_zero] at hcar
      linarith [hcar, hFR_mid, hFL_mid_le, hout, hin, hobs_le]
    have hno_in : ∫ t in t_lo..Real.log (r₀ / 4), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (-2 * τ * t) * (w₁ (t, θ) ^ 2 + w₂ (t, θ) ^ 2) ≤
        24 * (2 * Real.pi * (t_hi2 - t_hi1) * Ko * Real.exp (-2 * τ * t_hi1)) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let C_in := 24 * (2 * Real.pi * (64 * Mρ ^ 2) * K_v)
      have hrate : 0 < 2 * ((n + 4 : ℝ) - τ) := by dsimp [τ]; linarith
      let t0 := min (t_lo - 2) (Real.log (ε / (|C_in| + 1)) / (2 * ((n + 4 : ℝ) - τ)) - 2)
      have htin1 : t0 + 1 < t_lo := by dsimp [t0]; linarith [min_le_left (t_lo - 2) (Real.log (ε / (|C_in| + 1)) / (2 * ((n + 4 : ℝ) - τ)) - 2)]
      have hle : 2 * ((n + 4 : ℝ) - τ) * (t0 + 1) ≤ Real.log (ε / (|C_in| + 1)) :=
        (le_div_iff₀' hrate).mp (by dsimp [t0]; linarith [min_le_right (t_lo - 2) (Real.log (ε / (|C_in| + 1)) / (2 * ((n + 4 : ℝ) - τ)) - 2)])
      have htin2 : C_in * Real.exp (2 * ((n + 4 : ℝ) - τ) * (t0 + 1)) ≤ ε := by
        calc C_in * Real.exp (2 * ((n + 4 : ℝ) - τ) * (t0 + 1))
            ≤ (|C_in| + 1) * (ε / (|C_in| + 1)) := mul_le_mul (by linarith [le_abs_self C_in])
                ((Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (by positivity))) (Real.exp_pos _).le (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      linarith [hbound_tin t0 htin1, htin2]
    have hlow : Real.exp (-2 * τ * Real.log (r₀ / 4)) *
          (∫ t in t_lo..Real.log (r₀ / 4), ∫ θ in (0 : ℝ)..(2 * Real.pi), (w₁ (t, θ) ^ 2 + w₂ (t, θ) ^ 2)) ≤
        ∫ t in t_lo..Real.log (r₀ / 4), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (-2 * τ * t) * (w₁ (t, θ) ^ 2 + w₂ (t, θ) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht_lo.le
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
          ((hw₁_cd.continuous.pow 2).add (hw₂_cd.continuous.pow 2)) 0 (2 * Real.pi)).const_mul _ |>.intervalIntegrable _ _)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
          ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
            ((hw₁_cd.continuous.pow 2).add (hw₂_cd.continuous.pow 2))) 0 (2 * Real.pi)).intervalIntegrable _ _)
        fun t ht => by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on (by positivity)
            ((continuous_const.mul (((hw₁_cd.continuous.pow 2).add (hw₂_cd.continuous.pow 2)).comp
              (continuous_const.prodMk continuous_id))).intervalIntegrable (μ := volume) _ _)
            ((((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
              ((hw₁_cd.continuous.pow 2).add (hw₂_cd.continuous.pow 2))).comp
              (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) _ _)
            fun θ _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.2, hτ_pos])) (by positivity)
    have hratio : Real.exp (-2 * τ * t_hi1) / Real.exp (-2 * τ * Real.log (r₀ / 4)) = (1 / 2 : ℝ) ^ (2 * n + 1) := by
      rw [← Real.exp_sub, show -2 * τ * t_hi1 - -2 * τ * Real.log (r₀ / 4) =
          (((2 * n + 1 : ℕ) : ℝ) * Real.log (1 / 2)) by
        dsimp [t_hi1, τ]; rw [show r₀ / 4 = (r₀ / 2) * (1 / 2) by ring, Real.log_mul (by positivity) (by positivity)]
        push_cast; ring, Real.exp_nat_mul, Real.exp_log (by positivity)]
    calc ∫ t in t_lo..Real.log (r₀ / 4), ∫ θ in (0 : ℝ)..(2 * Real.pi), (w₁ (t, θ) ^ 2 + w₂ (t, θ) ^ 2)
        ≤ (24 * (2 * Real.pi * (t_hi2 - t_hi1) * Ko * Real.exp (-2 * τ * t_hi1))) /
            Real.exp (-2 * τ * Real.log (r₀ / 4)) := (le_div_iff₀' (Real.exp_pos _)).mpr (hlow.trans hno_in)
      _ = 24 * (2 * Real.pi * (t_hi2 - t_hi1) * Ko) * (1 / 2 : ℝ) ^ (2 * n + 1) := by rw [← hratio]; ring
  intro z hz
  by_cases hz0 : z = z₀
  · rw [hz0]
    obtain ⟨K, _, hK⟩ := hvan 1
    have h0 := hK z₀ (Metric.mem_ball_self hR)
    rw [sub_self, norm_zero, zero_pow (by norm_num : 2 * 1 ≠ 0), mul_zero] at h0
    have hs1 : u₁ z₀ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      linarith [sq_nonneg (u₂ z₀), sq_nonneg (dx u₁ z₀), sq_nonneg (dy u₁ z₀), sq_nonneg (dx u₂ z₀),
        sq_nonneg (dy u₂ z₀), sq_nonneg (dx (dx u₁) z₀ + dy (dy u₁) z₀), sq_nonneg (dx (dx u₂) z₀ + dy (dy u₂) z₀)]
    have hs2 : u₂ z₀ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      linarith [sq_nonneg (u₁ z₀), sq_nonneg (dx u₁ z₀), sq_nonneg (dy u₁ z₀), sq_nonneg (dx u₂ z₀),
        sq_nonneg (dy u₂ z₀), sq_nonneg (dx (dx u₁) z₀ + dy (dy u₁) z₀), sq_nonneg (dx (dx u₂) z₀ + dy (dy u₂) z₀)]
    exact ⟨sq_eq_zero_iff.mp hs1, sq_eq_zero_iff.mp hs2⟩
  · have hr_lt : ‖z - z₀‖ < r₀ / 4 := by
      have hd := Metric.mem_ball.mp hz; rw [dist_eq_norm] at hd
      have hmin_le : min (R / 8) (min (1 / 4) (1 / (16 * (C + 1)))) ≤ r₀ / 4 := by
        refine le_div_iff₀ (by norm_num : (0 : ℝ) < 4) |>.mpr ?_
        dsimp [r₀]
        refine le_min ?_ (le_min ?_ ?_)
        · linarith [min_le_left (R / 8) (min (1 / 4) (1 / (16 * (C + 1))))]
        · linarith [(min_le_right (R / 8) (min (1 / 4) (1 / (16 * (C + 1))))).trans (min_le_left _ _)]
        · have h := (min_le_right (R / 8) (min (1 / 4) (1 / (16 * (C + 1))))).trans (min_le_right _ _)
          have h4 : (1 / (16 * (C + 1))) * 4 = 1 / (4 * (C + 1)) := by field_simp; ring
          linarith
      linarith
    exact ucp_conclude (r₀ := r₀) (M := 24 * (2 * Real.pi * (t_hi2 - t_hi1) * Ko)) w₁ w₂
      (fun _ => rfl) (fun _ => rfl) hw₁_cd.continuous hw₂_cd.continuous hdecay hz0 hr_lt

end Carleman
end GeoFreeBdy

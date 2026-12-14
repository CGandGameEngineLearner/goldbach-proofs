import Conjectures.Goldbach.F8Direct.GmZcGroup01

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Explicit.Landau
section
open Complex Metric Set Filter Topology

namespace TernaryGoldbach.Explicit

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

noncomputable abbrev divB (f : ℂ → ℂ) (c : ℂ) (R : ℝ) := MeromorphicOn.divisor f (closedBall c R)

theorem divB_finite (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : (divB f c R).support.Finite :=
  (divB f c R).finiteSupport (isCompact_closedBall c R)

noncomputable def zerosIn (f : ℂ → ℂ) (c : ℂ) (R r : ℝ) : Finset ℂ :=
  (divB_finite f c R).toFinset.filter fun u => ‖u - c‖ < r

theorem preperfect_closedBall (hR : 0 < R) : Preperfect (closedBall c R) := by
  rw [← closure_ball c hR.ne']
  exact (isOpen_ball.preperfect).perfect_closure.acc

theorem factor_ball (hf : Differentiable ℂ f) (hfc : f c ≠ 0) (hR : 0 < R) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ z ∈ ball c (R / 2), g z ≠ 0) ∧
      ∀ z ∈ closedBall c R,
        f z = (∏ u ∈ zerosIn f c R (R / 2), (z - u) ^ (divB f c R u).toNat) * g z := by
  have hfa : AnalyticOnNhd ℂ f (closedBall c R) := fun z _ => hf.analyticAt z
  have hfa' : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hc0 : analyticOrderAt f c ≠ ⊤ := by
    rw [(hf.analyticAt c).analyticOrderAt_eq_zero.2 hfc]; simp
  have h₂f : ∀ u : closedBall c R, meromorphicOrderAt f u ≠ ⊤ := fun u => by
    rw [(hf.analyticAt u).meromorphicOrderAt_eq]
    have := hfa'.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c)
      (mem_univ (u : ℂ)) hc0
    intro h
    apply this
    cases hk : analyticOrderAt f u <;> simp_all
  obtain ⟨g, hg, hg0, hfg⟩ := hfa.meromorphicOn.extract_zeros_poles h₂f (divB_finite f c R)
  set D := divB f c R with hD
  set S := (divB_finite f c R).toFinset with hS
  have hDnn : ∀ u, 0 ≤ D u := fun u => (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa) u

  have hP : ∀ z, (∏ᶠ u, (· - u) ^ D u) z = ∏ u ∈ S, (z - u) ^ (D u).toNat := by
    intro z
    rw [Function.FactorizedRational.finprod_eq_fun (divB_finite f c R)]
    simp only
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · refine Finset.prod_congr rfl fun u _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn u)]
    · intro u hu
      rw [Function.mem_mulSupport] at hu
      simp only [hS, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0; apply hu; rw [h0, zpow_zero]

  have heq : ∀ z ∈ closedBall c R, f z = (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z := by
    intro z hz
    have hPa : AnalyticAt ℂ (fun z => (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z) z := by
      refine AnalyticAt.mul ?_ (hg z hz)
      exact Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)
    have hfg' : f =ᶠ[codiscreteWithin (closedBall c R)]
        (fun z => (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z) := by
      refine hfg.trans (Filter.Eventually.of_forall fun w => ?_)
      simp only [Pi.smul_apply', smul_eq_mul]
      rw [hP w]
    have h := (hf.analyticAt z).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      hPa.meromorphicAt hz (preperfect_closedBall hR) hfg'
    exact tendsto_nhds_unique ((hf.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (hPa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' h.symm)

  set Sout := S.filter fun u => ¬ ‖u - c‖ < R / 2
  refine ⟨fun z => (∏ u ∈ Sout, (z - u) ^ (D u).toNat) * g z, ?_, ?_, ?_⟩
  · intro z hz
    refine AnalyticAt.mul ?_ (hg z hz)
    exact Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)
  · intro z hz
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ ?_)
      (hg0 ⟨z, ball_subset_closedBall (ball_subset_ball (by linarith) hz)⟩)
    intro h
    rw [sub_eq_zero] at h
    rw [Finset.mem_filter] at hu
    rw [mem_ball, dist_eq_norm, h] at hz
    exact hu.2 hz
  · intro z hz
    rw [heq z hz, zerosIn, ← mul_assoc, Finset.prod_filter_mul_prod_filter_not]

noncomputable def Pin (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  ∏ u ∈ zerosIn f c R (R / 2), (z - u) ^ (divB f c R u).toNat

theorem mem_zerosIn {f : ℂ → ℂ} {c u : ℂ} {R r : ℝ} (hu : u ∈ zerosIn f c R r) :
    ‖u - c‖ < r ∧ divB f c R u ≠ 0 := by
  rw [zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at hu
  exact ⟨hu.2, hu.1⟩

theorem logDeriv_Pin {z : ℂ} (hz : ∀ u ∈ zerosIn f c R (R / 2), z ≠ u) :
    logDeriv (Pin f c R) z = ∑ u ∈ zerosIn f c R (R / 2), ((divB f c R u).toNat : ℂ) / (z - u) := by
  have e : Pin f c R = ∏ u ∈ zerosIn f c R (R / 2), (fun z => (z - u) ^ (divB f c R u).toNat) := by
    ext w; simp [Pin, Finset.prod_apply]
  rw [e, logDeriv_prod (f := fun (u : ℂ) (w : ℂ) => (w - u) ^ (divB f c R u).toNat) (x := z)
    (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hz u hu)))
    (fun u _ => (differentiableAt_id.sub_const u).pow _)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hd : DifferentiableAt ℂ (fun w : ℂ => w - u) z := differentiableAt_id.sub_const u
  rw [logDeriv_fun_pow hd, logDeriv_apply, deriv_sub_const, deriv_id'']
  ring

end TernaryGoldbach.Explicit
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Explicit.RectResidue
section
open Complex Set MeasureTheory intervalIntegral Metric
open scoped Real Interval

namespace TernaryGoldbach.Explicit

noncomputable def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

theorem integral_inv_add_real {a b : ℝ} {κ : ℂ} (h : ∀ x ∈ [[a, b]], (x : ℂ) + κ ∈ slitPlane) :
    ∫ x : ℝ in a..b, ((x : ℂ) + κ)⁻¹ = Complex.log (b + κ) - Complex.log (a + κ) := by
  have hd : ∀ x ∈ [[a, b]], HasDerivAt (fun x : ℝ => Complex.log ((x : ℂ) + κ)) ((x : ℂ) + κ)⁻¹ x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + κ) 1 x := (hasDerivAt_id x).ofReal_comp.add_const κ
    have := h1.clog_real (h x hx)
    simpa using this
  have hc : ContinuousOn (fun x : ℝ => ((x : ℂ) + κ)⁻¹) [[a, b]] := by
    refine ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_
    exact slitPlane_ne_zero (h x hx)
  exact integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)

theorem integral_inv_add_imag {c d σ : ℝ} {κ : ℂ}
    (h : ∀ y ∈ [[c, d]], (σ : ℂ) + y * I + κ ∈ slitPlane) :
    ∫ y : ℝ in c..d, ((σ : ℂ) + y * I + κ)⁻¹ =
      -I * (Complex.log (σ + d * I + κ) - Complex.log (σ + c * I + κ)) := by
  have hd : ∀ y ∈ [[c, d]], HasDerivAt (fun y : ℝ => -I * Complex.log ((σ : ℂ) + y * I + κ))
      ((σ : ℂ) + y * I + κ)⁻¹ y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => (σ : ℂ) + y * I + κ) I y := by
      have := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (σ : ℂ) |>.add_const κ
      simpa using this
    have := (h1.clog_real (h y hy)).const_mul (-I)
    refine this.congr_deriv ?_
    have hne := slitPlane_ne_zero (h y hy)
    field_simp
    rw [I_sq]; ring
  have hc : ContinuousOn (fun y : ℝ => ((σ : ℂ) + y * I + κ)⁻¹) [[c, d]] := by
    refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
    exact slitPlane_ne_zero (h y hy)
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

theorem integral_inv_add_imag_neg {c d σ : ℝ} {κ : ℂ}
    (h : ∀ y ∈ [[c, d]], -((σ : ℂ) + y * I + κ) ∈ slitPlane) :
    ∫ y : ℝ in c..d, ((σ : ℂ) + y * I + κ)⁻¹ =
      -I * (Complex.log (-((σ : ℂ) + d * I + κ)) - Complex.log (-((σ : ℂ) + c * I + κ))) := by
  have hd : ∀ y ∈ [[c, d]], HasDerivAt (fun y : ℝ => -I * Complex.log (-((σ : ℂ) + y * I + κ)))
      ((σ : ℂ) + y * I + κ)⁻¹ y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => -((σ : ℂ) + y * I + κ)) (-I) y :=
      ((((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (σ : ℂ)).add_const κ).neg.congr_deriv
        (by simp)
    have := (h1.clog_real (h y hy)).const_mul (-I)
    refine this.congr_deriv ?_
    have hne : (σ : ℂ) + y * I + κ ≠ 0 := by
      intro h0; have := slitPlane_ne_zero (h y hy); rw [h0, neg_zero] at this; exact this rfl
    field_simp
    rw [I_sq]; ring
  have hc : ContinuousOn (fun y : ℝ => ((σ : ℂ) + y * I + κ)⁻¹) [[c, d]] := by
    refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
    intro h0; have := slitPlane_ne_zero (h y hy); rw [h0, neg_zero] at this; exact this rfl
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

theorem log_sub_log_neg_of_im_pos {p : ℂ} (hp : 0 < p.im) :
    Complex.log p - Complex.log (-p) = π * I := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hp]
  push_cast; ring

theorem log_sub_log_neg_of_im_neg {p : ℂ} (hp : p.im < 0) :
    Complex.log p - Complex.log (-p) = -(π * I) := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hp]
  push_cast; ring

theorem rectInt_inv_sub {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im)
    (h4 : ρ.im < w.im) : rectInt (fun s => (s - ρ)⁻¹) z w = 2 * π * I := by
  unfold rectInt

  have hB : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - ρ)⁻¹ =
      Complex.log (w.re + (z.im * I - ρ)) - Complex.log (z.re + (z.im * I - ρ)) := by
    have := integral_inv_add_real (a := z.re) (b := w.re) (κ := z.im * I - ρ) (fun x _ => by
      refine Or.inr ?_
      simp; linarith)
    simpa [add_sub_assoc] using this
  have hT : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - ρ)⁻¹ =
      Complex.log (w.re + (w.im * I - ρ)) - Complex.log (z.re + (w.im * I - ρ)) := by
    have := integral_inv_add_real (a := z.re) (b := w.re) (κ := w.im * I - ρ) (fun x _ => by
      refine Or.inr ?_
      simp; linarith)
    simpa [add_sub_assoc] using this
  have hR : ∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + y * I - ρ)⁻¹ =
      -I * (Complex.log (w.re + w.im * I + -ρ) - Complex.log (w.re + z.im * I + -ρ)) := by
    have := integral_inv_add_imag (c := z.im) (d := w.im) (σ := w.re) (κ := -ρ) (fun y _ => by
      refine Or.inl ?_
      simp; linarith)
    simpa [sub_eq_add_neg] using this
  have hL : ∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + y * I - ρ)⁻¹ =
      -I * (Complex.log (-((z.re : ℂ) + w.im * I + -ρ)) - Complex.log (-((z.re : ℂ) + z.im * I + -ρ))) := by
    have := integral_inv_add_imag_neg (c := z.im) (d := w.im) (σ := z.re) (κ := -ρ) (fun y _ => by
      refine Or.inl ?_
      simp; linarith)
    simpa [sub_eq_add_neg] using this
  simp only [smul_eq_mul]
  rw [hB, hT, hR, hL]
  have eTL : Complex.log ((z.re : ℂ) + (w.im * I - ρ)) - Complex.log (-((z.re : ℂ) + w.im * I + -ρ)) =
      π * I := by
    have hp : 0 < ((z.re : ℂ) + (w.im * I - ρ)).im := by simp; linarith
    rw [← log_sub_log_neg_of_im_pos hp]; congr 2; ring
  have eBL : Complex.log ((z.re : ℂ) + (z.im * I - ρ)) - Complex.log (-((z.re : ℂ) + z.im * I + -ρ)) =
      -(π * I) := by
    have hp : ((z.re : ℂ) + (z.im * I - ρ)).im < 0 := by simp; linarith
    rw [← log_sub_log_neg_of_im_neg hp]; congr 2; ring
  have e1 : Complex.log ((w.re : ℂ) + w.im * I + -ρ) = Complex.log ((w.re : ℂ) + (w.im * I - ρ)) := by
    congr 1; ring
  have e2 : Complex.log ((w.re : ℂ) + z.im * I + -ρ) = Complex.log ((w.re : ℂ) + (z.im * I - ρ)) := by
    congr 1; ring
  rw [e1, e2]
  have hII : I * -I = 1 := by rw [mul_neg, I_mul_I, neg_neg]
  linear_combination eTL - eBL + (Complex.log ((w.re : ℂ) + (w.im * I - ρ)) -
    Complex.log ((w.re : ℂ) + (z.im * I - ρ))) * hII -
    (Complex.log (-((z.re : ℂ) + w.im * I + -ρ)) - Complex.log (-((z.re : ℂ) + z.im * I + -ρ))) * hII

theorem mem_rect_boundary_ne {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im)
    (h4 : ρ.im < w.im) :
    (∀ x : ℝ, (x : ℂ) + z.im * I ≠ ρ) ∧ (∀ x : ℝ, (x : ℂ) + w.im * I ≠ ρ) ∧
      (∀ y : ℝ, (w.re : ℂ) + y * I ≠ ρ) ∧ (∀ y : ℝ, (z.re : ℂ) + y * I ≠ ρ) := by
  refine ⟨fun x h => ?_, fun x h => ?_, fun y h => ?_, fun y h => ?_⟩
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.re h; simp at this; linarith
  · have := congrArg Complex.re h; simp at this; linarith

theorem rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectInt (fun s => c * f s) z w = c * rectInt f z w := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

theorem rectInt_add_of_integrable {f g : ℂ → ℂ} {z w : ℂ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re)
    (hf2 : IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re)
    (hf3 : IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im)
    (hf4 : IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im)
    (hg1 : IntervalIntegrable (fun x : ℝ => g (x + z.im * I)) volume z.re w.re)
    (hg2 : IntervalIntegrable (fun x : ℝ => g (x + w.im * I)) volume z.re w.re)
    (hg3 : IntervalIntegrable (fun y : ℝ => g (w.re + y * I)) volume z.im w.im)
    (hg4 : IntervalIntegrable (fun y : ℝ => g (z.re + y * I)) volume z.im w.im) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  unfold rectInt
  rw [integral_add hf1 hg1, integral_add hf2 hg2, integral_add hf3 hg3, integral_add hf4 hg4]
  simp only [smul_eq_mul]
  ring

theorem rectInt_congr {f g : ℂ → ℂ} {z w : ℂ}
    (h1 : ∀ x : ℝ, f (x + z.im * I) = g (x + z.im * I)) (h2 : ∀ x : ℝ, f (x + w.im * I) = g (x + w.im * I))
    (h3 : ∀ y : ℝ, f (w.re + y * I) = g (w.re + y * I)) (h4 : ∀ y : ℝ, f (z.re + y * I) = g (z.re + y * I)) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  simp only [h1, h2, h3, h4]

theorem rect_sides_integrable {f : ℂ → ℂ} {z w : ℂ}
    (hf : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) :
    IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine hf.comp (by fun_prop) fun t ht => ?_ <;>
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
  · exact ⟨ht, left_mem_uIcc⟩
  · exact ⟨ht, right_mem_uIcc⟩
  · exact ⟨right_mem_uIcc, ht⟩
  · exact ⟨left_mem_uIcc, ht⟩

theorem rect_sides_integrable_inv {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re)
    (h3 : z.im < ρ.im) (h4 : ρ.im < w.im) :
    IntervalIntegrable (fun x : ℝ => ((x + z.im * I : ℂ) - ρ)⁻¹) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => ((x + w.im * I : ℂ) - ρ)⁻¹) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => ((w.re + y * I : ℂ) - ρ)⁻¹) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => ((z.re + y * I : ℂ) - ρ)⁻¹) volume z.im w.im := by
  obtain ⟨b1, b2, b3, b4⟩ := mem_rect_boundary_ne h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine ContinuousOn.inv₀ (by fun_prop) fun t _ => sub_ne_zero.2 ?_
  exacts [b1 t, b2 t, b3 t, b4 t]

theorem rectInt_mul_inv_sub {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {z w ρ : ℂ}
    (hsub : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) (hg : DifferentiableOn ℂ g U)
    (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im) (h4 : ρ.im < w.im) :
    rectInt (fun s => g s * (s - ρ)⁻¹) z w = 2 * π * I * g ρ := by
  set R := [[z.re, w.re]] ×ℂ [[z.im, w.im]] with hR
  have hρU : ρ ∈ U := hsub (mem_reProdIm.2 ⟨Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩),
    Set.mem_uIcc.2 (Or.inl ⟨h3.le, h4.le⟩)⟩)
  have hgρ : DifferentiableAt ℂ g ρ := hg.differentiableAt (hU.mem_nhds hρU)
  have hdc : ContinuousOn (dslope g ρ) R := by
    intro s hs
    by_cases hsρ : s = ρ
    · subst hsρ; exact (continuousAt_dslope_same.2 hgρ).continuousWithinAt
    · have hgs : DifferentiableAt ℂ g s := hg.differentiableAt (hU.mem_nhds (hsub hs))
      exact ((differentiableAt_dslope_of_ne hsρ).2 hgs).continuousAt.continuousWithinAt
  have hdd : ∀ s ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) \ {ρ},
      DifferentiableAt ℂ (dslope g ρ) s := by
    intro s hs
    have hsR : s ∈ R := ⟨Ioo_subset_Icc_self hs.1.1, Ioo_subset_Icc_self hs.1.2⟩
    have hgs : DifferentiableAt ℂ g s := hg.differentiableAt (hU.mem_nhds (hsub hsR))
    exact (differentiableAt_dslope_of_ne hs.2).2 hgs
  have h0 : rectInt (dslope g ρ) z w = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (dslope g ρ)
      z w {ρ} (countable_singleton ρ) hdc hdd
  obtain ⟨b1, b2, b3, b4⟩ := mem_rect_boundary_ne h1 h2 h3 h4
  have hpt : ∀ s, s ≠ ρ → g s * (s - ρ)⁻¹ = dslope g ρ s + g ρ * (s - ρ)⁻¹ := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field]
    have : s - ρ ≠ 0 := sub_ne_zero.2 hs
    field_simp
    ring
  rw [rectInt_congr (g := fun s => dslope g ρ s + g ρ * (s - ρ)⁻¹)
    (fun x => hpt _ (b1 x)) (fun x => hpt _ (b2 x)) (fun y => hpt _ (b3 y)) (fun y => hpt _ (b4 y))]
  obtain ⟨d1, d2, d3, d4⟩ := rect_sides_integrable hdc
  obtain ⟨i1, i2, i3, i4⟩ := rect_sides_integrable_inv h1 h2 h3 h4
  rw [rectInt_add_of_integrable d1 d2 d3 d4 (i1.const_mul _) (i2.const_mul _) (i3.const_mul _)
    (i4.const_mul _), h0, zero_add, rectInt_const_mul, rectInt_inv_sub h1 h2 h3 h4]
  ring

theorem rectInt_congr' {f g : ℂ → ℂ} {z w : ℂ}
    (h1 : ∀ x ∈ [[z.re, w.re]], f (x + z.im * I) = g (x + z.im * I))
    (h2 : ∀ x ∈ [[z.re, w.re]], f (x + w.im * I) = g (x + w.im * I))
    (h3 : ∀ y ∈ [[z.im, w.im]], f (w.re + y * I) = g (w.re + y * I))
    (h4 : ∀ y ∈ [[z.im, w.im]], f (z.re + y * I) = g (z.re + y * I)) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  rw [integral_congr (fun x hx => h1 x hx), integral_congr (fun x hx => h2 x hx),
    integral_congr (fun y hy => h3 y hy), integral_congr (fun y hy => h4 y hy)]

def RectIntegrable (F : ℂ → ℂ) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => F (x + z.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun x : ℝ => F (x + w.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun y : ℝ => F (w.re + y * I)) volume z.im w.im ∧
  IntervalIntegrable (fun y : ℝ => F (z.re + y * I)) volume z.im w.im

theorem RectIntegrable.add {F G : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w)
    (hG : RectIntegrable G z w) : RectIntegrable (fun s => F s + G s) z w :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, hF.2.2.1.add hG.2.2.1, hF.2.2.2.add hG.2.2.2⟩

theorem RectIntegrable.const_mul {F : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w) (c : ℂ) :
    RectIntegrable (fun s => c * F s) z w :=
  ⟨hF.1.const_mul c, hF.2.1.const_mul c, hF.2.2.1.const_mul c, hF.2.2.2.const_mul c⟩

theorem rectIntegrable_of_continuousOn {F : ℂ → ℂ} {z w : ℂ}
    (hF : ContinuousOn F ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : RectIntegrable F z w :=
  rect_sides_integrable hF

theorem rectInt_add' {F G : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w) (hG : RectIntegrable G z w) :
    rectInt (fun s => F s + G s) z w = rectInt F z w + rectInt G z w :=
  rectInt_add_of_integrable hF.1 hF.2.1 hF.2.2.1 hF.2.2.2 hG.1 hG.2.1 hG.2.2.1 hG.2.2.2

theorem rectInt_finset_sum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) {z w : ℂ}
    (hF : ∀ i ∈ S, RectIntegrable (F i) z w) :
    rectInt (fun s => ∑ i ∈ S, F i s) z w = ∑ i ∈ S, rectInt (F i) z w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rectInt]
  | insert a S ha ih =>
    have hS : RectIntegrable (fun s => ∑ i ∈ S, F i s) z w := by
      have key : ∀ (φ : ℝ → ℂ) (a b : ℝ),
          (∀ i ∈ S, IntervalIntegrable (fun t => F i (φ t)) volume a b) →
          IntervalIntegrable (fun t => ∑ i ∈ S, F i (φ t)) volume a b := by
        intro φ a b h
        have := IntervalIntegrable.sum S h
        convert this using 1
        ext t; simp [Finset.sum_apply]
      exact ⟨key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).1,
        key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).2.1,
        key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).2.2.1,
        key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).2.2.2⟩
    simp only [Finset.sum_insert ha]
    rw [rectInt_add' (hF a (Finset.mem_insert_self a S)) hS,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

theorem mem_rect_cases {z w u : ℂ} (hu : u ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]) (hzw1 : z.re < w.re)
    (hzw2 : z.im < w.im) :
    (z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im) ∨ u.im = z.im ∨ u.im = w.im ∨
      u.re = w.re ∨ u.re = z.re := by
  rw [mem_reProdIm, Set.uIcc_of_le hzw1.le, Set.uIcc_of_le hzw2.le] at hu
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hu
  rcases a1.lt_or_eq with a1 | a1
  · rcases a2.lt_or_eq with a2 | a2
    · rcases b1.lt_or_eq with b1 | b1
      · rcases b2.lt_or_eq with b2 | b2
        · exact Or.inl ⟨a1, a2, b1, b2⟩
        · exact Or.inr (Or.inr (Or.inl b2))
      · exact Or.inr (Or.inl b1.symm)
    · exact Or.inr (Or.inr (Or.inr (Or.inl a2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr a1.symm)))

def NoZerosOnSides (F : ℂ → ℂ) (z w : ℂ) : Prop :=
  (∀ x ∈ [[z.re, w.re]], F (x + z.im * I) ≠ 0) ∧ (∀ x ∈ [[z.re, w.re]], F (x + w.im * I) ≠ 0) ∧
  (∀ y ∈ [[z.im, w.im]], F (w.re + y * I) ≠ 0) ∧ (∀ y ∈ [[z.im, w.im]], F (z.re + y * I) ≠ 0)

theorem rectIntegrable_mul_inv_sub {h : ℂ → ℂ} {z w u : ℂ}
    (hh : ContinuousOn h ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hu1 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ≠ u) (hu2 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ≠ u)
    (hu3 : ∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ≠ u) (hu4 : ∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ≠ u) :
    RectIntegrable (fun s => h s * (s - u)⁻¹) z w := by
  have hs := rect_sides_integrable hh
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun x hx => sub_ne_zero.2 (hu1 x hx))
    exact hh.comp (by fun_prop) fun x hx => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨hx, left_mem_uIcc⟩
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun x hx => sub_ne_zero.2 (hu2 x hx))
    exact hh.comp (by fun_prop) fun x hx => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨hx, right_mem_uIcc⟩
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun y hy => sub_ne_zero.2 (hu3 y hy))
    exact hh.comp (by fun_prop) fun y hy => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨right_mem_uIcc, hy⟩
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun y hy => sub_ne_zero.2 (hu4 y hy))
    exact hh.comp (by fun_prop) fun y hy => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨left_mem_uIcc, hy⟩

theorem rectInt_logDeriv_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hfc : f c ≠ 0) {z w : ℂ} (hzw1 : z.re < w.re) (hzw2 : z.im < w.im)
    (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ ball c (R / 2)) (hbd : NoZerosOnSides f z w)
    {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hsubU : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U)
    (hh : DifferentiableOn ℂ h U) :
    rectInt (fun s => logDeriv f s * h s) z w = 2 * π * I *
      ∑ u ∈ (zerosIn f c R (R / 2)).filter
        (fun u => z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im),
        ((divB f c R u).toNat : ℂ) * h u := by
  classical
  obtain ⟨g, hg, hg0, hfg⟩ := factor_ball hf hfc hR
  set Z := zerosIn f c R (R / 2) with hZ
  set Rect := [[z.re, w.re]] ×ℂ [[z.im, w.im]] with hRect
  have hRb : Rect ⊆ ball c R := hrect.trans (ball_subset_ball (by linarith))

  have hfu : ∀ u ∈ Z, f u = 0 := by
    intro u hu
    have hu' := (mem_zerosIn hu).2
    have hucR : u ∈ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm]; linarith [(mem_zerosIn hu).1]
    rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall c R)) hucR] at hu'
    by_contra hne
    exact hu' (by rw [(hf.analyticAt u).analyticOrderAt_eq_zero.2 hne]; simp)

  have hdec : ∀ s ∈ Rect, f s ≠ 0 →
      logDeriv f s = ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) / (s - u) + logDeriv g s := by
    intro s hs hfs
    have hsZ : ∀ u ∈ Z, s ≠ u := fun u hu h => hfs (h ▸ hfu u hu)
    have hsb : s ∈ ball c R := hRb hs
    have hsb2 : s ∈ ball c (R / 2) := hrect hs
    have hPs : Pin f c R s ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsZ u hu))
    have hgs : g s ≠ 0 := hg0 s hsb2
    have hloc : f =ᶠ[nhds s] fun w => Pin f c R w * g w := by
      filter_upwards [isOpen_ball.mem_nhds hsb] with v hv
      exact hfg v (ball_subset_closedBall hv)
    have hPd : DifferentiableAt ℂ (Pin f c R) s := by
      have : Pin f c R = fun w => ∏ u ∈ Z, (w - u) ^ (divB f c R u).toNat := rfl
      rw [this]
      exact DifferentiableAt.fun_finsetProd fun u _ => (differentiableAt_id.sub_const u).pow _
    have hgd : DifferentiableAt ℂ g s := (hg s (ball_subset_closedBall hsb)).differentiableAt
    rw [(logDeriv_congr_nhds hloc).eq_of_nhds,
      show (fun w => Pin f c R w * g w) = Pin f c R * g from rfl,
      logDeriv_mul (f := Pin f c R) (g := g) s hPs hgs hPd hgd, logDeriv_Pin hsZ]
  have hside1 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ∈ Rect := fun x hx =>
    mem_reProdIm.2 ⟨by simpa using hx, by simp [left_mem_uIcc]⟩
  have hside2 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ∈ Rect := fun x hx =>
    mem_reProdIm.2 ⟨by simpa using hx, by simp [right_mem_uIcc]⟩
  have hside3 : ∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ∈ Rect := fun y hy =>
    mem_reProdIm.2 ⟨by simp [right_mem_uIcc], by simpa using hy⟩
  have hside4 : ∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ∈ Rect := fun y hy =>
    mem_reProdIm.2 ⟨by simp [left_mem_uIcc], by simpa using hy⟩
  set F : ℂ → ℂ := fun s => (∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h s * (s - u)⁻¹)) +
    logDeriv g s * h s with hF
  have hpt : ∀ s ∈ Rect, f s ≠ 0 → logDeriv f s * h s = F s := by
    intro s hs hfs
    rw [hdec s hs hfs, add_mul, Finset.sum_mul, hF]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [div_eq_mul_inv]; ring
  obtain ⟨b1, b2, b3, b4⟩ := hbd
  rw [rectInt_congr' (g := F) (fun x hx => hpt _ (hside1 x hx) (b1 x hx))
    (fun x hx => hpt _ (hside2 x hx) (b2 x hx)) (fun y hy => hpt _ (hside3 y hy) (b3 y hy))
    (fun y hy => hpt _ (hside4 y hy) (b4 y hy))]
  have hhc : ContinuousOn h Rect := hh.continuousOn.mono hsubU

  have hnot : ∀ u ∈ Z, (∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ≠ u) ∧
      (∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ≠ u) ∧
      (∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ≠ u) ∧ (∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ≠ u) := by
    intro u hu
    refine ⟨fun x hx h' => b1 x hx (h' ▸ hfu u hu), fun x hx h' => b2 x hx (h' ▸ hfu u hu),
      fun y hy h' => b3 y hy (h' ▸ hfu u hu), fun y hy h' => b4 y hy (h' ▸ hfu u hu)⟩
  have hint_u : ∀ u ∈ Z, RectIntegrable (fun s => h s * (s - u)⁻¹) z w := fun u hu =>
    rectIntegrable_mul_inv_sub hhc (hnot u hu).1 (hnot u hu).2.1 (hnot u hu).2.2.1 (hnot u hu).2.2.2

  have hgdiff : DifferentiableOn ℂ (fun s => logDeriv g s * h s) Rect := by
    intro s hs
    have hga : AnalyticAt ℂ g s := hg s (ball_subset_closedBall (hRb hs))
    have hgs : g s ≠ 0 := hg0 s (hrect hs)
    have hhs : DifferentiableAt ℂ h s := hh.differentiableAt (hU.mem_nhds (hsubU hs))
    have : DifferentiableAt ℂ (logDeriv g) s := by
      have e : logDeriv g = fun s => deriv g s / g s := funext fun s => logDeriv_apply g s
      rw [e]; exact hga.deriv.differentiableAt.div hga.differentiableAt hgs
    exact (this.mul hhs).differentiableWithinAt
  have hint_g : RectIntegrable (fun s => logDeriv g s * h s) z w :=
    rectIntegrable_of_continuousOn hgdiff.continuousOn
  have hint_sum : RectIntegrable (fun s => ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h s * (s - u)⁻¹)) z w := by
    have key : ∀ (φ : ℝ → ℂ) (a b : ℝ),
        (∀ u ∈ Z, IntervalIntegrable (fun t => h (φ t) * (φ t - u)⁻¹) volume a b) →
        IntervalIntegrable (fun t => ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h (φ t) * (φ t - u)⁻¹))
          volume a b := by
      intro φ a b hφ
      have := IntervalIntegrable.sum Z fun u hu => (hφ u hu).const_mul ((divB f c R u).toNat : ℂ)
      convert this using 1
      ext t; simp [Finset.sum_apply]
    exact ⟨key _ _ _ fun u hu => (hint_u u hu).1, key _ _ _ fun u hu => (hint_u u hu).2.1,
      key _ _ _ fun u hu => (hint_u u hu).2.2.1, key _ _ _ fun u hu => (hint_u u hu).2.2.2⟩
  have hg0' : rectInt (fun s => logDeriv g s * h s) z w = 0 := by
    exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun s => logDeriv g s * h s) z w hgdiff
  rw [hF, rectInt_add' hint_sum hint_g, hg0', add_zero,
    rectInt_finset_sum Z _ fun u hu => (hint_u u hu).const_mul _]
  simp only [rectInt_const_mul]

  have hterm : ∀ u ∈ Z, ((divB f c R u).toNat : ℂ) * rectInt (fun s => h s * (s - u)⁻¹) z w =
      if z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im then
        2 * π * I * (((divB f c R u).toNat : ℂ) * h u) else 0 := by
    intro u hu
    split_ifs with hin
    · rw [rectInt_mul_inv_sub hU hsubU hh hin.1 hin.2.1 hin.2.2.1 hin.2.2.2]; ring
    · by_cases huR : u ∈ Rect
      · exfalso
        rcases mem_rect_cases huR hzw1 hzw2 with h' | h' | h' | h' | h'
        · exact hin h'
        · exact (hnot u hu).1 u.re (by
            rw [mem_reProdIm] at huR; exact huR.1) (by apply Complex.ext <;> simp [h'])
        · exact (hnot u hu).2.1 u.re (by
            rw [mem_reProdIm] at huR; exact huR.1) (by apply Complex.ext <;> simp [h'])
        · exact (hnot u hu).2.2.1 u.im (by
            rw [mem_reProdIm] at huR; exact huR.2) (by apply Complex.ext <;> simp [h'])
        · exact (hnot u hu).2.2.2 u.im (by
            rw [mem_reProdIm] at huR; exact huR.2) (by apply Complex.ext <;> simp [h'])
      · have hd : DifferentiableOn ℂ (fun s => h s * (s - u)⁻¹) Rect := by
          intro s hs
          have hsu : s - u ≠ 0 := sub_ne_zero.2 (fun h' => huR (h' ▸ hs))
          exact ((hh.differentiableAt (hU.mem_nhds (hsubU hs))).mul
            ((differentiableAt_id.sub_const u).inv hsu)).differentiableWithinAt
        have h0 : rectInt (fun s => h s * (s - u)⁻¹) z w = 0 := by
          exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun s => h s * (s - u)⁻¹) z w hd
        rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]

end TernaryGoldbach.Explicit
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.CircleMethod
section
open Complex MeasureTheory intervalIntegral Finset

namespace TernaryGoldbach

noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * t)

end TernaryGoldbach
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Explicit.LGrowth
section
open Complex MeasureTheory Set Filter
open Finset (range Icc)

namespace TernaryGoldbach.Explicit

variable {q : ℕ} [NeZero q]

theorem norm_cpow_neg {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖(t : ℂ) ^ (-(s + 1))‖ = t ^ (-(s.re + 1)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp

end TernaryGoldbach.Explicit
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Explicit.ExplicitFormula
section
open Complex MeasureTheory Set Filter Asymptotics
open scoped Real Topology ArithmeticFunction.vonMangoldt Interval

namespace TernaryGoldbach.Explicit

structure GoodSmoothing (φ : ℝ → ℂ) (K c : ℝ) : Prop where
  continuousAt : ∀ y : ℝ, 0 < y → ContinuousAt φ y
  conv : MellinConvergent φ ((3 / 2 : ℝ) : ℂ)
  diff : ∀ s : ℂ, -1 < s.re → DifferentiableAt ℂ (mellin φ) s
  c_pos : 0 < c
  strip : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖mellin φ s‖ ≤ K * Real.exp (-(c * |s.im|))

noncomputable def zT (T : ℝ) : ℂ := ((-1 / 2 : ℝ) : ℂ) + (-T : ℝ) * I
noncomputable def wT (T : ℝ) : ℂ := ((3 / 2 : ℝ) : ℂ) + (T : ℝ) * I

@[simp] theorem zT_re (T : ℝ) : (zT T).re = -1 / 2 := by simp [zT]
@[simp] theorem zT_im (T : ℝ) : (zT T).im = -T := by simp [zT]
@[simp] theorem wT_re (T : ℝ) : (wT T).re = 3 / 2 := by simp [wT]
@[simp] theorem wT_im (T : ℝ) : (wT T).im = T := by simp [wT]

noncomputable def RT (T : ℝ) : ℝ := 2 * (T + 3)

end TernaryGoldbach.Explicit
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Explicit.Datum
section
open Complex MeasureTheory Set Filter Asymptotics Metric
open scoped Real Topology ArithmeticFunction.vonMangoldt Interval

namespace TernaryGoldbach.Explicit

structure LDatum (f : ℂ → ℂ) (B : ℝ → ℝ) (D CR : ℝ) : Prop where
  diff : Differentiable ℂ f
  center_ge : ∀ T : ℝ, 0.355 ≤ ‖f (2 + T * I)‖
  center_lt : ∀ T : ℝ, ‖f (2 + T * I)‖ < B T
  bound : ∀ T : ℝ, ∀ w ∈ closedBall (2 + T * I) 10, ‖f w‖ ≤ B T
  B_ge : ∀ T : ℝ, 1 ≤ B T
  B_mono : ∀ T T' : ℝ, |T| ≤ |T'| → B T ≤ B T'
  logB_lin : ∀ T : ℝ, Real.log (B T / 0.355) ≤ D + 37 + 2.6 * |T|
  D_nonneg : 0 ≤ D
  nz_strip : ∀ s : ℂ, -1 < s.re → s.re < 0 → f s ≠ 0
  nz_right : ∀ s : ℂ, 1 < s.re → f s ≠ 0
  right_bound : ∀ y : ℝ, ‖logDeriv f (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ CR

noncomputable def multRectD (f : ℂ → ℂ) (T : ℝ) (u : ℂ) : ℕ :=
  (divB f 2 (RT T) u).toNat

end TernaryGoldbach.Explicit
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Explicit.ZetaGrowth
section
open Complex MeasureTheory Set Filter Asymptotics
open scoped Real Topology

namespace TernaryGoldbach.Explicit

noncomputable def zetaF : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1

theorem zetaF_of_ne {s : ℂ} (hs : s ≠ 1) : zetaF s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _

theorem differentiableAt_zetaF_of_ne {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ zetaF s := by
  have : zetaF =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using zetaF_of_ne ht
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    this

theorem differentiable_zetaF : Differentiable ℂ zetaF := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact differentiableAt_zetaF_of_ne hs
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact differentiableAt_zetaF_of_ne ht
    · simpa only [zetaF, continuousAt_update_same] using riemannZeta_residue_one

noncomputable def saw (t : ℝ) : ℂ := ((⌊t⌋₊ : ℝ) : ℂ) - t

theorem norm_saw_le {t : ℝ} (ht : 0 ≤ t) : ‖saw t‖ ≤ 1 := by
  rw [saw, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (by linarith [Nat.floor_le ht])]
  linarith [Nat.lt_floor_add_one t]

theorem measurable_saw : Measurable saw := by
  unfold saw
  exact (Complex.measurable_ofReal.comp (measurable_from_nat.comp Nat.measurable_floor)).sub
    Complex.measurable_ofReal

noncomputable def Izeta (s : ℂ) : ℂ := ∫ t in Ioi (1:ℝ), saw t * (t : ℂ) ^ (-(s + 1))

theorem aesm_saw_integrand (s : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (volume.restrict (Ioi 1)) := by
  refine measurable_saw.aestronglyMeasurable.mul ?_
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  exact (Complex.continuousAt_ofReal_cpow_const t _
    (Or.inr (by have : (1:ℝ) < t := ht; positivity))).continuousWithinAt

theorem integrableOn_saw_integrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
    (1 : ℝ)).mono' (aesm_saw_integrand s) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : (0:ℝ) < t := lt_trans one_pos ht
  rw [norm_mul, norm_cpow_neg ht']
  exact mul_le_mul_of_nonneg_right (norm_saw_le ht'.le) (Real.rpow_nonneg ht'.le _)

theorem hasDerivAt_Izeta {s₀ : ℂ} (hs : 0 < s₀.re) :
    HasDerivAt Izeta (∫ t in Ioi (1:ℝ), saw t * (t : ℂ) ^ (-(s₀ + 1)) * (-(Real.log t : ℂ))) s₀ := by
  set σ₀ := s₀.re
  have hball : ∀ s ∈ Metric.ball s₀ (σ₀ / 2), σ₀ / 2 < s.re := fun s hs' => by
    rw [Metric.mem_ball, dist_eq_norm] at hs'
    have := Complex.abs_re_le_norm (s - s₀)
    rw [Complex.sub_re] at this
    linarith [neg_abs_le (s.re - s₀.re)]
  have hbd : IntegrableOn (fun t : ℝ => (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := fun s t => saw t * (t : ℂ) ^ (-(s + 1)))
    (F' := fun s t => saw t * (t : ℂ) ^ (-(s + 1)) * (-(Real.log t : ℂ))) (x₀ := s₀)
    (bound := fun t => (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1))
    (Metric.ball_mem_nhds s₀ (half_pos hs))
    (Filter.Eventually.of_forall fun s => aesm_saw_integrand s)
    (integrableOn_saw_integrand hs)
    ((aesm_saw_integrand s₀).mul
      (Complex.measurable_ofReal.comp Real.measurable_log).neg.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s hs' => by
      have ht' : (1:ℝ) < t := ht
      have ht0 : (0:ℝ) < t := by linarith
      have hσ := hball s hs'
      rw [norm_mul, norm_mul, norm_cpow_neg ht0, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht'.le)]
      have hlog : Real.log t ≤ t ^ (σ₀ / 4) / (σ₀ / 4) := Real.log_le_rpow_div ht0.le (by positivity)
      have hpow : t ^ (-(s.re + 1)) ≤ t ^ (-(σ₀ / 2) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)
      have e : t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) = (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by
        rw [mul_div_assoc', ← Real.rpow_add ht0, show -(σ₀ / 2) - 1 + σ₀ / 4 = -(σ₀ / 4) - 1 by ring]
        field_simp
      calc ‖saw t‖ * t ^ (-(s.re + 1)) * Real.log t
          ≤ (1 : ℝ) * t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) :=
            mul_le_mul (mul_le_mul (norm_saw_le ht0.le) hpow (Real.rpow_nonneg ht0.le _)
              (by positivity)) hlog (Real.log_nonneg ht'.le) (by positivity)
          _ = (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by rw [mul_assoc, e]; ring))
    hbd
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s _ => by
      have ht0 : (0:ℝ) < t := lt_trans one_pos ht
      have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have h1 : HasDerivAt (fun s : ℂ => -(s + 1)) (-1) s := ((hasDerivAt_id s).add_const 1).neg
      refine ((h1.const_cpow (Or.inl ht0')).const_mul (saw t)).congr_deriv ?_
      rw [← Complex.ofReal_log ht0.le]; ring))
  exact h.2

theorem riemannZeta_eq_Izeta {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) + s * Izeta s := by
  have hs0 : 0 < s.re := by linarith
  rw [← LSeries_one_eq_riemannZeta hs]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
    simp
  have hsum : LSeriesSummable 1 s := by
    rw [show (1 : ℕ → ℂ) = fun _ => 1 from rfl]
    exact (LSeriesSummable_one_iff).2 hs
  rw [LSeries_eq_mul_integral _ zero_le_one hs hsum hO]
  have e1 : ∀ t : ℝ, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℝ) : ℂ) := by
    intro t; simp
  simp_rw [e1]
  have hI1 : IntegrableOn (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    integrableOn_saw_integrand hs0
  have hI2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  have e2 : ∀ t ∈ Ioi (1:ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      saw t * (t : ℂ) ^ (-(s + 1)) + (t : ℂ) ^ (-s) := by
    intro t ht
    have ht' : (0:ℝ) < t := lt_trans one_pos ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
    rw [saw, sub_mul, show (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) by
      rw [show -s = 1 + -(s + 1) by ring, Complex.cpow_add _ _ ht0, Complex.cpow_one]]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_add hI1 hI2,
    integral_Ioi_cpow_of_lt (by simp; linarith) one_pos, Complex.ofReal_one, Complex.one_cpow]
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  rw [Izeta]
  field_simp
  ring

theorem zetaF_eq {s : ℂ} (hs : 0 < s.re) : zetaF s = s + s * (s - 1) * Izeta s := by
  set U := {s : ℂ | 0 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ zetaF U := fun z _ => differentiable_zetaF.analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => s + s * (s - 1) * Izeta s) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    exact (differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
      (hasDerivAt_Izeta hz).differentiableAt)).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ U := by show (0:ℝ) < (2:ℂ).re; norm_num
  have hev : zetaF =ᶠ[nhds (2 : ℂ)] fun s => s + s * (s - 1) * Izeta s := by
    have hopen : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1:ℝ) < (2:ℂ).re; norm_num)
    filter_upwards [hopen] with s hs1
    have hne : s ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hne
    rw [zetaF_of_ne hne, riemannZeta_eq_Izeta hs1]
    field_simp
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h2 hev hs

theorem norm_zetaF_le {s : ℂ} (hs : 0 < s.re) : ‖zetaF s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
  rw [zetaF_eq hs]
  have hb : ‖Izeta s‖ ≤ 1 / s.re := by
    have hi := (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul (1 : ℝ)
    refine (norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ?_))).trans (le_of_eq ?_)
    · have ht' : (0:ℝ) < t := lt_trans one_pos ht
      rw [norm_mul, norm_cpow_neg ht']
      exact mul_le_mul_of_nonneg_right (norm_saw_le ht'.le) (Real.rpow_nonneg ht'.le _)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
        show -(s.re + 1) + 1 = -s.re by ring]
      have : s.re ≠ 0 := hs.ne'
      field_simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ ‖s‖ * ‖s - 1‖)
  rw [mul_one_div] at this
  linarith

end TernaryGoldbach.Explicit
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundZetaRegularization
section
open Complex MeasureTheory Set Filter Finset
open scoped Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundZetaRegularization

open TernaryGoldbach.Explicit

theorem zeta_eq_Izeta_of_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 + 1 / (s - 1) + s * Izeta s := by
  have hh := zetaF_eq hs
  rw [zetaF_of_ne hs1] at hh
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  calc
    (s - 1) * riemannZeta s = s + s * (s - 1) * Izeta s := hh
    _ = (s - 1) * (1 + 1 / (s - 1) + s * Izeta s) := by field_simp [hn]; ring

noncomputable def firstRemainder (s : ℂ) (x : ℝ) : ℂ :=
  (-s * (x : ℂ) ^ (-s - 1)) * (B1 x : ℝ)

theorem firstRemainder_eq (s : ℂ) (x : ℝ) :
    firstRemainder s x = s * (saw x * (x : ℂ) ^ (-(s + 1))) +
      (s / 2) * (x : ℂ) ^ (-s - 1) := by
  unfold firstRemainder B1 saw
  push_cast
  rw [show -(s + 1) = -s - 1 by ring]
  ring

theorem integrableOn_firstRemainder {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (firstRemainder s) (Ioi (1 : ℝ)) := by
  change IntegrableOn (fun x => firstRemainder s x) (Ioi (1 : ℝ))
  simp_rw [firstRemainder_eq]
  exact ((integrableOn_saw_integrand hs).const_mul s).add
    ((integrableOn_Ioi_cpow_of_lt (a := -s - 1) (by simp; linarith)
      (by norm_num : (0 : ℝ) < 1)).const_mul (s / 2))

theorem integral_firstRemainder {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (1 : ℝ), firstRemainder s x) = s * Izeta s + 1 / 2 := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hfi := integrableOn_saw_integrand hs
  have hgi := integrableOn_Ioi_cpow_of_lt (a := -s - 1) (by simp; linarith)
    (by norm_num : (0 : ℝ) < 1)
  simp_rw [firstRemainder_eq]
  rw [integral_add (hfi.const_mul s) (hgi.const_mul (s / 2)),
    integral_const_mul, integral_const_mul,
    integral_Ioi_cpow_of_lt (by simp; linarith) (by norm_num : (0 : ℝ) < 1)]
  simp only [Complex.ofReal_one, Complex.one_cpow, Izeta]
  field_simp [hs0]
  ring

theorem finite_regularized_sum {s : ℂ} (hs : 0 < s.re) {M : ℕ} (hM : 1 ≤ M) :
    (∑ k ∈ range M, (k : ℂ) ^ (-s)) - (∫ x in (1 : ℝ)..M, (x : ℂ) ^ (-s)) =
      (1 - (M : ℂ) ^ (-s)) / 2 + ∫ x in (1 : ℝ)..M, firstRemainder s x := by
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (-s)
  have hs0 : -s ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hderiv (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt f (-s * (x : ℂ) ^ (-s - 1)) x :=
    hasDerivAt_ofReal_cpow_const (by linarith) hs0
  have hc : ContinuousOn (deriv f) (uIcc (1 : ℝ) M) := by
    rw [uIcc_of_le hM']
    apply ContinuousOn.congr (f := fun x : ℝ => -s * (x : ℂ) ^ (-s - 1))
    · intro x hx
      exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
        (Or.inr (by linarith [hx.1])))).continuousWithinAt
    · intro x hx
      exact (hderiv x hx.1).deriv
  have hh := sum_eq_integral_add_integral_deriv (f := f)
    (a := 1) (b := (M : ℝ)) (by norm_num) hM'
    (fun x hx => (hderiv x hx.1).differentiableAt) hc
  simp only [RCLike.ofReal_eq_complex_ofReal] at hh
  have hsets : Finset.Ioc 1 M = Finset.Ico 2 (M + 1) := by ext k; simp; omega
  have hint : (∫ x in (1 : ℝ)..M, deriv f x * (B1 x : ℝ)) =
      ∫ x in (1 : ℝ)..M, firstRemainder s x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hM'] at hx
    dsimp only
    rw [(hderiv x hx.1).deriv]
    rfl
  rw [hint] at hh
  simp only [Nat.floor_one, Nat.floor_natCast] at hh
  rw [hsets, sum_Ico_eq_sub _ (by omega)] at hh
  simp only [sum_range_succ, sum_range_zero, add_zero] at hh
  norm_num [f, B1, hs0] at hh
  linear_combination hh

theorem regularized_sum_from_one_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun M : ℕ => (∑ k ∈ range M, (k : ℂ) ^ (-s)) -
      (∫ x in (1 : ℝ)..M, (x : ℂ) ^ (-s))) atTop (𝓝 (1 + s * Izeta s)) := by
  have hf0 : Tendsto (fun M : ℕ => (M : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    change Tendsto (fun M : ℕ => ‖(M : ℂ) ^ (-s)‖) atTop (𝓝 0)
    simp only [Complex.norm_natCast_cpow_of_re_ne_zero _
      (show (-s).re ≠ 0 by simp only [Complex.neg_re]; linarith), Complex.neg_re]
    exact (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  have hI := intervalIntegral_tendsto_integral_Ioi (1 : ℝ)
    (integrableOn_firstRemainder hs) tendsto_natCast_atTop_atTop
  have hlim := ((hf0.const_sub 1).div_const 2).add hI
  rw [integral_firstRemainder hs] at hlim
  have he : (1 - (0 : ℂ)) / 2 + (s * Izeta s + 1 / 2) = 1 + s * Izeta s := by ring
  rw [he] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with M hM
  exact (finite_regularized_sum hs hM).symm

theorem regularized_sum_tendsto {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun M : ℕ => (∑ k ∈ Ico N M, (k : ℂ) ^ (-s)) -
      (∫ x in (N : ℝ)..M, (x : ℂ) ^ (-s))) atTop
      (𝓝 (riemannZeta s - (∑ k ∈ range N, (k : ℂ) ^ (-s)) -
        (N : ℂ) ^ (1 - s) / (s - 1))) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hint {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (by linarith [hx.1]))).continuousWithinAt
  have hIN : (∫ x in (1 : ℝ)..N, (x : ℂ) ^ (-s)) =
      ((N : ℂ) ^ (1 - s) - 1) / (1 - s) := by
    rw [integral_cpow (Or.inr ⟨by intro he; exact hs1 (neg_inj.mp he),
      by rw [uIcc_of_le hN']; simp⟩), Complex.ofReal_one, Complex.one_cpow]
    push_cast
    congr 2 <;> ring
  have hlim := ((regularized_sum_from_one_tendsto hs).sub_const
    (∑ k ∈ range N, (k : ℂ) ^ (-s))).add_const
      (∫ x in (1 : ℝ)..N, (x : ℂ) ^ (-s))
  have htarget : (1 + s * Izeta s - (∑ k ∈ range N, (k : ℂ) ^ (-s))) +
      (∫ x in (1 : ℝ)..N, (x : ℂ) ^ (-s)) =
      riemannZeta s - (∑ k ∈ range N, (k : ℂ) ^ (-s)) -
        (N : ℂ) ^ (1 - s) / (s - 1) := by
    rw [hIN, zeta_eq_Izeta_of_pos hs hs1]
    field_simp [sub_ne_zero.mpr hs1, sub_ne_zero.mpr hs1.symm]
    ring
  rw [htarget] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop N] with M hM
  have hM' : (N : ℝ) ≤ M := by exact_mod_cast hM
  have hcat := intervalIntegral.integral_add_adjacent_intervals
    (hint le_rfl hN') (hint hN' hM')
  rw [sum_Ico_eq_sub _ hM, ← hcat]
  ring

end TernaryGoldbach.RSBounds.BacklundZetaRegularization
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Prelim.RamareHarm
section
open Real Finset Filter Topology

namespace TernaryGoldbach.Prelim.RamPf

theorem hasSum_log {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1))
      (Real.log (1 + a⁻¹)) := Real.hasSum_log_one_add_inv ha

theorem log_term_nonneg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) := by positivity

theorem log_one_add_inv_ge {a : ℝ} (ha : 0 < a) : 2 / (2 * a + 1) ≤ Real.log (1 + a⁻¹) := by
  have := le_hasSum (hasSum_log ha) 0 (fun k _ => log_term_nonneg ha k)
  simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at this
  rw [div_eq_mul_one_div]; exact this

theorem log_one_add_inv_bounds {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) ≤
        Real.log (1 + a⁻¹) ∧
      Real.log (1 + a⁻¹) ≤ ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) +
        2 / (2 * K + 1) * (1 / (2 * a + 1)) ^ (2 * K + 1) / (1 - (1 / (2 * a + 1)) ^ 2) := by
  have h := hasSum_log ha
  refine ⟨sum_le_hasSum _ (fun k _ => log_term_nonneg ha k) h, ?_⟩
  set y : ℝ := 1 / (2 * a + 1) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  set f : ℕ → ℝ := fun k => (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) with hf
  have htail := (hasSum_nat_add_iff' K).2 h

  have hg : HasSum (fun k : ℕ => 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k)
      (2 / (2 * K + 1) * y ^ (2 * K + 1) / (1 - y ^ 2)) := by
    have := (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 / (2 * K + 1) * y ^ (2 * K + 1))
    rwa [← div_eq_mul_inv] at this
  have hle : ∀ k, f (k + K) ≤ 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k := by
    intro k
    simp only [hf]
    have e : y ^ (2 * (↑(k + K) : ℕ) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [show (2 : ℝ) * ((k + K : ℕ) : ℝ) + 1 = 2 * (k + K : ℕ) + 1 from rfl]
    have e2 : y ^ (2 * (k + K) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e2]
    have hk : (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) ≤ 2 / (2 * K + 1) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hp : 0 ≤ y ^ (2 * K + 1) * (y ^ 2) ^ k := by positivity
    calc (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (y ^ (2 * K + 1) * (y ^ 2) ^ k)
        ≤ 2 / (2 * K + 1) * (y ^ (2 * K + 1) * (y ^ 2) ^ k) := mul_le_mul_of_nonneg_right hk hp
      _ = _ := by ring
  have hT := hasSum_le hle htail hg
  linarith

theorem log_one_add_inv_le {a : ℝ} (ha : 0 < a) :
    Real.log (1 + a⁻¹) ≤ 2 / (2 * a + 1) + 1 / (6 * a * (a + 1) * (2 * a + 1)) := by
  have h := (log_one_add_inv_bounds ha 1).2
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_add, div_one, mul_one,
    pow_one, Nat.cast_one] at h
  refine h.trans (le_of_eq ?_)
  have h1 : (2 * a + 1) ≠ 0 := by positivity
  have h3 : (1 : ℝ) - (1 / (2 * a + 1)) ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
    field_simp; ring
  have h4 : (2 : ℝ) / (2 + 1) * (1 / (2 * a + 1)) ^ (2 + 1) / (4 * a * (a + 1) / (2 * a + 1) ^ 2) =
      1 / (6 * a * (a + 1) * (2 * a + 1)) := by
    have : a + 1 ≠ 0 := by positivity
    rw [show (2 : ℕ) + 1 = 3 from rfl, div_pow, one_pow]
    field_simp; ring
  rw [h3, h4, mul_one_div]

theorem dk_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2)) ≤
        Real.log ((k : ℝ) + 1) - Real.log k - 1 / ((k : ℝ) + 1) ∧
      Real.log ((k : ℝ) + 1) - Real.log k - 1 / ((k : ℝ) + 1) ≤
        1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Real.log ((k : ℝ) + 1) - Real.log k = Real.log (1 + (k : ℝ)⁻¹) := by
    rw [← Real.log_div (by positivity) hk0.ne']; congr 1; field_simp
  rw [hlog]
  have hl := log_one_add_inv_ge hk0
  have hu := log_one_add_inv_le hk0
  constructor
  · have : 1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2)) ≤ 2 / (2 * k + 1) - 1 / ((k : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hk0]
    linarith
  · have : 2 / (2 * (k : ℝ) + 1) + 1 / (6 * k * (k + 1) * (2 * k + 1)) - 1 / ((k : ℝ) + 1) ≤
        1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) := by
      have e1 : 2 / (2 * (k : ℝ) + 1) + 1 / (6 * k * (k + 1) * (2 * k + 1)) - 1 / ((k : ℝ) + 1) =
          (6 * k + 1) / (6 * k * (k + 1) * (2 * k + 1)) := by field_simp; ring
      have e2 : 1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) = 3 * (2 * k + 1) / (6 * k * (k + 1) * (2 * k + 1)) := by
        field_simp; ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith

theorem harm_diff (n : ℕ) : ∀ M, n ≤ M →
    ((harmonic n : ℚ) : ℝ) - Real.log n - (((harmonic M : ℚ) : ℝ) - Real.log M) =
      ∑ k ∈ Ico n M, (Real.log ((k : ℝ) + 1) - Real.log k - 1 / ((k : ℝ) + 1)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hnM ih =>
    rw [sum_Ico_succ_top hnM, ← ih, harmonic_succ]
    push_cast
    ring

theorem harm_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * ((n : ℝ) + 1)) ≤ ((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant ∧
      ((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant ≤ 1 / (2 * (n : ℝ)) := by
  set u : ℕ → ℝ := fun M => ((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniSeq' M with hu
  have hlim : Tendsto u atTop (𝓝 (((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant)) :=
    tendsto_const_nhds.sub tendsto_eulerMascheroniSeq'
  have hseq : ∀ M, 1 ≤ M → eulerMascheroniSeq' M = ((harmonic M : ℚ) : ℝ) - Real.log M := by
    intro M hM; rw [eulerMascheroniSeq', if_neg (by omega)]

  have hlow : ∀ M, n ≤ M → 1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((M : ℝ) + 1)) ≤ u M := by
    intro M hM
    simp only [hu]
    rw [hseq M (le_trans hn hM), harm_diff n M hM]
    have hsum : ∑ k ∈ Ico n M, (1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2))) =
        1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((M : ℝ) + 1)) := by
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hnM ih => rw [sum_Ico_succ_top hnM, ih]; push_cast; ring
    rw [← hsum]
    exact sum_le_sum fun k hk => (dk_bounds (le_trans hn (mem_Ico.1 hk).1)).1
  have hup : ∀ M, n ≤ M → u M ≤ 1 / (2 * (n : ℝ)) - 1 / (2 * (M : ℝ)) := by
    intro M hM
    simp only [hu]
    rw [hseq M (le_trans hn hM), harm_diff n M hM]
    have hsum : ∑ k ∈ Ico n M, (1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1))) =
        1 / (2 * (n : ℝ)) - 1 / (2 * (M : ℝ)) := by
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hnM ih => rw [sum_Ico_succ_top hnM, ih]; push_cast; ring
    rw [← hsum]
    exact sum_le_sum fun k hk => (dk_bounds (le_trans hn (mem_Ico.1 hk).1)).2
  have hz1 : Tendsto (fun M : ℕ => 1 / (2 * ((M : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
    simp only [mul_zero] at this
    refine this.congr fun M => ?_
    field_simp
  have hz2 : Tendsto (fun M : ℕ => 1 / (2 * (M : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
    simp only [mul_zero] at this
    refine this.congr fun M => ?_
    field_simp
  constructor
  · have h1 : Tendsto (fun M => u M + 1 / (2 * ((M : ℝ) + 1))) atTop
        (𝓝 (((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant + 0)) := hlim.add hz1
    rw [add_zero] at h1
    exact ge_of_tendsto h1 (eventually_atTop.2 ⟨n, fun M hM => by linarith [hlow M hM]⟩)
  · have h1 : Tendsto (fun M => u M + 1 / (2 * (M : ℝ))) atTop
        (𝓝 (((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant + 0)) := hlim.add hz2
    rw [add_zero] at h1
    exact le_of_tendsto h1 (eventually_atTop.2 ⟨n, fun M hM => by linarith [hup M hM]⟩)

end TernaryGoldbach.Prelim.RamPf
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Prelim.LogWalk
section
open Finset Real

namespace TernaryGoldbach.Prelim.LogWalk

open TernaryGoldbach.Prelim.RamPf (log_one_add_inv_bounds)

def incrAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => incrAux k n + 2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1))

def incrLo (n : ℕ) : ℕ := incrAux 12 n
def incrHi (n : ℕ) : ℕ := incrAux 12 n + 12 + 3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) + 1

theorem incrAux_le (n : ℕ) : ∀ k, (incrAux k n : ℝ) ≤
    10 ^ 30 * ∑ j ∈ range k, (2 : ℝ) * (1 / (2 * j + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * j + 1)
  | 0 => by simp [incrAux]
  | k + 1 => by
    rw [incrAux, sum_range_succ, mul_add, Nat.cast_add]
    refine add_le_add (incrAux_le n k) ?_
    have := Nat.cast_div_le (α := ℝ) (m := 2 * 10 ^ 30) (n := (2 * k + 1) * (2 * n + 1) ^ (2 * k + 1))
    refine this.trans (le_of_eq ?_)
    rw [one_div_pow]
    push_cast
    field_simp
    norm_num

theorem le_incrAux (n : ℕ) : ∀ k, 10 ^ 30 * ∑ j ∈ range k,
    (2 : ℝ) * (1 / (2 * j + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * j + 1) ≤ (incrAux k n : ℝ) + k
  | 0 => by simp [incrAux]
  | k + 1 => by
    rw [incrAux, sum_range_succ, mul_add, Nat.cast_add, Nat.cast_succ]
    have h1 := le_incrAux n k
    have hpos : 0 < (2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) := by positivity
    have h2 := Nat.lt_div_mul_add (a := 2 * 10 ^ 30) hpos
    have h3 : ((2 * 10 ^ 30 : ℕ) : ℝ) < ((2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1)) : ℕ) : ℝ) *
        (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) + (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    have hq : (0 : ℝ) < (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by exact_mod_cast hpos
    have h4 : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * k + 1)) ≤
        ((2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1)) : ℕ) : ℝ) + 1 := by
      have e : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * k + 1)) =
          ((2 * 10 ^ 30 : ℕ) : ℝ) / (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by
        rw [one_div_pow]; push_cast; field_simp; norm_num
      rw [e, div_le_iff₀ hq]; linarith
    linarith

theorem incr_bounds {n : ℕ} (hn : 1 ≤ n) :
    (incrLo n : ℝ) ≤ 10 ^ 30 * Real.log (1 + (n : ℝ)⁻¹) ∧
      10 ^ 30 * Real.log (1 + (n : ℝ)⁻¹) ≤ (incrHi n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := log_one_add_inv_bounds hn0 12
  refine ⟨(incrAux_le n 12).trans (by nlinarith), ?_⟩
  have h3 := le_incrAux n 12

  set y : ℝ := 1 / (2 * (n : ℝ) + 1) with hy
  have hy0 : 0 < y := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy3 : y ≤ 1 / 3 := by
    rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htail : 2 / (2 * ((12 : ℕ) : ℝ) + 1) * y ^ (2 * 12 + 1) / (1 - y ^ 2) ≤ 3 / 25 * y ^ 25 := by
    have h1y : 8 / 9 ≤ 1 - y ^ 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    push_cast
    have : 0 ≤ y ^ 25 := by positivity
    nlinarith
  have hfl : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) ≤ ((3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) : ℕ) : ℝ) + 1 := by
    have hpos : 0 < 25 * (2 * n + 1) ^ 25 := by positivity
    have h2 := Nat.lt_div_mul_add (a := 3 * 10 ^ 30) hpos
    have hq : (0 : ℝ) < ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by exact_mod_cast hpos
    have h3' : ((3 * 10 ^ 30 : ℕ) : ℝ) < ((3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) : ℕ) : ℝ) *
        ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) + ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by exact_mod_cast h2
    have e : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) = ((3 * 10 ^ 30 : ℕ) : ℝ) / ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by
      rw [hy, one_div_pow]; push_cast; field_simp; norm_num
    rw [e, div_le_iff₀ hq]; linarith
  unfold incrHi
  push_cast
  push_cast at h3
  nlinarith

theorem floor_div_bounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have h2 := Nat.lt_div_mul_add (a := a) hb
  have hq : (0 : ℝ) < b := by exact_mod_cast hb
  have : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h2
  rw [div_le_iff₀ hq]; linarith

end TernaryGoldbach.Prelim.LogWalk
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.SmallTotientProduct
section
open Finset Real

namespace TernaryGoldbach.RSBounds.SmallTotientProduct

open TernaryGoldbach.Prelim.LogWalk
open TernaryGoldbach.Prelim.RamPf (log_one_add_inv_bounds)

def qAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b => qAux k a b + 2 * 10 ^ 30 * b ^ (2 * k + 1) / ((2 * k + 1) * (2 * a + b) ^ (2 * k + 1))

def qLo (a b : ℕ) : ℕ := qAux 12 a b
def qHi (a b : ℕ) : ℕ := qAux 12 a b + 12 + 3 * 10 ^ 30 * b ^ 25 / (25 * (2 * a + b) ^ 25) + 1

theorem qAux_le (a b : ℕ) (hb : 0 < b) : ∀ k, (qAux k a b : ℝ) ≤
    10 ^ 30 * ∑ j ∈ range k, (2 : ℝ) * (1 / (2 * j + 1)) * ((b : ℝ) / (2 * a + b)) ^ (2 * j + 1)
  | 0 => by simp [qAux]
  | k + 1 => by
    rw [qAux, sum_range_succ, mul_add, Nat.cast_add]
    refine add_le_add (qAux_le a b hb k) ?_
    have := Nat.cast_div_le (α := ℝ) (m := 2 * 10 ^ 30 * b ^ (2 * k + 1))
      (n := (2 * k + 1) * (2 * a + b) ^ (2 * k + 1))
    refine this.trans (le_of_eq ?_)
    have : (0 : ℝ) < 2 * a + b := by positivity
    rw [div_pow]
    push_cast
    field_simp
    norm_num

theorem le_qAux (a b : ℕ) (hb : 0 < b) : ∀ k, 10 ^ 30 * ∑ j ∈ range k,
    (2 : ℝ) * (1 / (2 * j + 1)) * ((b : ℝ) / (2 * a + b)) ^ (2 * j + 1) ≤ (qAux k a b : ℝ) + k
  | 0 => by simp [qAux]
  | k + 1 => by
    rw [qAux, sum_range_succ, mul_add, Nat.cast_add, Nat.cast_succ]
    have h1 := le_qAux a b hb k
    have hpos : 0 < (2 * k + 1) * (2 * a + b) ^ (2 * k + 1) := by positivity
    obtain ⟨-, h2⟩ := floor_div_bounds (2 * 10 ^ 30 * b ^ (2 * k + 1)) _ hpos
    have e : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * ((b : ℝ) / (2 * a + b)) ^ (2 * k + 1)) =
        ((2 * 10 ^ 30 * b ^ (2 * k + 1) : ℕ) : ℝ) / (((2 * k + 1) * (2 * a + b) ^ (2 * k + 1) : ℕ) : ℝ) := by
      have : (0 : ℝ) < 2 * a + b := by positivity
      rw [div_pow]; push_cast; field_simp; norm_num
    linarith

theorem q_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    (qLo a b : ℝ) ≤ 10 ^ 30 * Real.log (1 + (b : ℝ) / a) ∧
      10 ^ 30 * Real.log (1 + (b : ℝ) / a) ≤ (qHi a b : ℝ) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  set r : ℝ := (a : ℝ) / b with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨h1, h2⟩ := log_one_add_inv_bounds hr0 12
  have ey : 1 / (2 * r + 1) = (b : ℝ) / (2 * a + b) := by rw [hr]; field_simp
  have el : 1 + r⁻¹ = 1 + (b : ℝ) / a := by rw [hr, inv_div]
  rw [ey, el] at h1 h2
  refine ⟨(qAux_le a b hb 12).trans (by nlinarith), ?_⟩
  have h3 := le_qAux a b hb 12
  set y : ℝ := (b : ℝ) / (2 * a + b) with hy
  have hy0 : 0 < y := by positivity
  have hy3 : y ≤ 1 / 3 := by
    rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (b : ℝ) ≤ a := by exact_mod_cast hba
    linarith
  have htail : 2 / (2 * ((12 : ℕ) : ℝ) + 1) * y ^ (2 * 12 + 1) / (1 - y ^ 2) ≤ 3 / 25 * y ^ 25 := by
    have h1y : 8 / 9 ≤ 1 - y ^ 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    push_cast
    have : 0 ≤ y ^ 25 := by positivity
    nlinarith
  have hfl : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) ≤
      ((3 * 10 ^ 30 * b ^ 25 / (25 * (2 * a + b) ^ 25) : ℕ) : ℝ) + 1 := by
    have hpos : 0 < 25 * (2 * a + b) ^ 25 := by positivity
    obtain ⟨-, h4⟩ := floor_div_bounds (3 * 10 ^ 30 * b ^ 25) _ hpos
    have e : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) =
        ((3 * 10 ^ 30 * b ^ 25 : ℕ) : ℝ) / ((25 * (2 * a + b) ^ 25 : ℕ) : ℝ) := by
      have : (0 : ℝ) < 2 * a + b := by positivity
      rw [hy, div_pow]; push_cast; field_simp; norm_num
    linarith
  unfold qHi
  push_cast
  push_cast at h3
  nlinarith

structure PS where
  Llo : ℕ
  Lhi : ℕ
  Tlo : ℕ
  Thi : ℕ
  Fhi : ℕ
  m : ℕ
  Mlo : ℕ
  Mhi : ℕ
deriving DecidableEq

end TernaryGoldbach.RSBounds.SmallTotientProduct

open Filter
open scoped Topology

namespace MertensGamma

private noncomputable def lower (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - (1 / 2) / n

private noncomputable def upper (n : ℕ) : ℝ :=
  lower n + (1 / 8) * ((1 : ℝ) / n) ^ 2

private lemma log_trapezoid (x : ℝ) (hx : 0 < x) :
    (1 / 2) / x + (1 / 2) / (x+1) - (1 / 8) * ((1/x)^2 - (1/(x+1))^2) ≤
      Real.log ((x+1)/x) ∧
    Real.log ((x+1)/x) ≤ (1 / 2) / x + (1 / 2) / (x+1) := by
  let t : ℝ := 1/(2*x+1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs : t < 1 := (div_lt_one (by positivity : 0 < 2*x+1)).2 (by linarith)
  have hid : (1+t)/(1-t) = (x+1)/x := by dsimp [t]; field_simp; ring
  have hL := Real.sum_range_le_log_div ht hs 1
  have hU := Real.log_div_le_sum_range_add ht hs 0
  rw [hid] at hL hU
  simp at hL hU
  have htpos : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < 1+t by linarith)]
  have hid' : t/(1-t^2) = ((1/2)/x + (1/2)/(x+1))/2 := by
    apply (div_eq_iff htpos.ne').2
    dsimp [t]
    field_simp
    ring
  constructor
  · apply le_trans (b := 2*t)
    · dsimp [t]
      field_simp
      nlinarith
    · linarith only [hL]
  · rw [hid'] at hU
    linarith only [hU]

private lemma steps (n : ℕ) (hn : 0 < n) :
    lower n ≤ lower (n+1) ∧ upper (n+1) ≤ upper n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := log_trapezoid (n : ℝ) hnR
  rw [Real.log_div (by positivity) hnR.ne'] at h₁ h₂
  simp only [upper, lower, harmonic_succ]
  push_cast
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem enclosure (N : ℕ) (hN : 0 < N) :
    lower N ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ upper N := by
  have hL : Tendsto lower atTop (𝓝 Real.eulerMascheroniConstant) := by
    change Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n - (1/2)/n) _ _
    simpa only [sub_zero] using Real.tendsto_harmonic_sub_log.sub
      (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ))
  have hU : Tendsto upper atTop (𝓝 Real.eulerMascheroniConstant) := by
    change Tendsto (fun n : ℕ => lower n + 1/8*((1:ℝ)/n)^2) _ _
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using hL.add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.const_mul (1/8 : ℝ))
  have hb : ∀ k, N ≤ k → lower N ≤ lower k ∧ upper k ≤ upper N := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ k hk ih =>
      have h := steps k (hN.trans_le hk)
      exact ⟨ih.1.trans h.1, h.2.trans ih.2⟩
  constructor
  · apply ge_of_tendsto hL
    filter_upwards [eventually_ge_atTop N] with k hk using (hb k hk).1
  · apply le_of_tendsto hU
    filter_upwards [eventually_ge_atTop N] with k hk using (hb k hk).2

theorem gamma_under : Real.eulerMascheroniConstant ≤ (0.578 : ℝ) := by
  have hu := (enclosure 16 (by decide)).2
  have hh : harmonic 16 = (2436559 / 720720 : ℚ) := by decide +kernel
  have hl : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 4 using 1 <;> norm_num
  norm_num only [upper, lower, Nat.cast_ofNat] at hu
  rw [hh, hl] at hu
  norm_num at hu
  linarith only [hu, Real.log_two_gt_d9]

end MertensGamma
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

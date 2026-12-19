import Conjectures.Goldbach.F8Direct.GmZcGroup04

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Explicit.Xi
section
open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace TernaryGoldbach.Explicit

noncomputable def xiF (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

theorem differentiable_xiF : Differentiable ℂ xiF := by
  unfold xiF
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

theorem xiF_one_sub (s : ℂ) : xiF (1 - s) = xiF s := by
  unfold xiF
  rw [completedRiemannZeta₀_one_sub]; ring

theorem xiF_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) : xiF s = s * Gammaℝ s * zetaF s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  rw [zetaF_of_ne hs1, riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq, xiF]
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have h2 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  field_simp
  ring

theorem xiF_one : xiF 1 = 1 := by simp [xiF]

theorem xiF_zero : xiF 0 = 1 := by simp [xiF]

theorem xiF_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xiF s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [xiF_one]; exact one_ne_zero
  rw [xiF_eq (by linarith) hs1, zetaF_of_ne hs1]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  exact mul_ne_zero (mul_ne_zero hs0 (Gammaℝ_ne_zero_of_re_pos (by linarith)))
    (mul_ne_zero (sub_ne_zero.2 hs1) (riemannZeta_ne_zero_of_one_le_re hs))

theorem xiF_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) : xiF s ≠ 0 := by
  rw [← xiF_one_sub]
  exact xiF_ne_zero_of_one_le_re (by simp; linarith)

theorem xiF_eq_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : xiF s = 0 ↔ riemannZeta s = 0 := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at h1; simp at h1
  have hs0 : s ≠ 0 := by intro h; rw [h] at h0; simp at h0
  rw [xiF_eq h0 hs1, zetaF_of_ne hs1]
  simp [hs0, Gammaℝ_ne_zero_of_re_pos h0, sub_ne_zero.2 hs1]

theorem logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(1 / 2) * Complex.log π + 1 / 2 * Complex.digamma (s / 2) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hd1 : HasDerivAt (fun w : ℂ => (π : ℂ) ^ (-w / 2)) ((π : ℂ) ^ (-s / 2) * Complex.log π * (-1 / 2)) s := by
    have : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg).div_const 2
    exact this.const_cpow (Or.inl hpi)
  have hd2 : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) s := by
    simpa using (hasDerivAt_id s).div_const 2
  have hp0 : (π : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hG0 : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hm
  have e : Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) := by
    ext w; rw [Gammaℝ]
  rw [e, show (fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)) =
      (fun w : ℂ => (π : ℂ) ^ (-w / 2)) * (fun w => Complex.Gamma (w / 2)) from rfl,
    logDeriv_mul (f := fun w : ℂ => (π : ℂ) ^ (-w / 2)) (g := fun w => Complex.Gamma (w / 2)) s
    hp0 hG0 hd1.differentiableAt (differentiableAt_Gamma _ hm |>.comp s hd2.differentiableAt),
    hd2.logDeriv_Gamma hm, logDeriv_apply, hd1.deriv]
  field_simp

theorem logDeriv_xiF {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hξ : xiF s ≠ 0) :
    logDeriv xiF s = 1 / s + (-(1 / 2) * Complex.log π + 1 / 2 * Complex.digamma (s / 2)) +
      logDeriv zetaF s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hz : zetaF s ≠ 0 := by
    intro h; apply hξ; rw [xiF_eq hs hs1, h, mul_zero]
  have hloc : xiF =ᶠ[𝓝 s] fun w => w * Gammaℝ w * zetaF w := by
    have hU : {w : ℂ | 0 < w.re ∧ w ≠ 1} ∈ 𝓝 s :=
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).inter
        (isOpen_ne (x := (1 : ℂ)))).mem_nhds (show s ∈ {b : ℂ | 0 < b.re} ∩ {y : ℂ | y ≠ 1} from ⟨hs, hs1⟩)
    filter_upwards [hU] with w hw using xiF_eq hw.1 hw.2
  have hm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hGd : DifferentiableAt ℂ Gammaℝ s := by
    have e : Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) := by
      ext w; rw [Gammaℝ]
    rw [e]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    refine (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi)).mul ?_
    exact (differentiableAt_Gamma _ hm).comp s (by fun_prop)
  rw [(logDeriv_congr_nhds hloc).eq_of_nhds,
    show (fun w => w * Gammaℝ w * zetaF w) = (fun w => w * Gammaℝ w) * zetaF from rfl,
    logDeriv_mul (f := fun w => w * Gammaℝ w) (g := zetaF) s (mul_ne_zero hs0 hG) hz
      (differentiableAt_id.mul hGd) (differentiable_zetaF s),
    show (fun w => w * Gammaℝ w) = (fun w : ℂ => w) * Gammaℝ from rfl,
    logDeriv_mul (f := fun w : ℂ => w) (g := Gammaℝ) s hs0 hG differentiableAt_id hGd,
    logDeriv_id', logDeriv_Gammaℝ hs]

end TernaryGoldbach.Explicit
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Explicit.XiPartial
section
open Complex Set Metric Filter
open scoped Real Interval Topology ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Explicit

noncomputable def sqZ (A T : ℝ) : ℂ := ((1 / 2 - A : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I
noncomputable def sqW (A T : ℝ) : ℂ := ((1 / 2 + A : ℝ) : ℂ) + ((T : ℝ) : ℂ) * I

@[simp] theorem sqZ_re (A T : ℝ) : (sqZ A T).re = 1 / 2 - A := by simp [sqZ]
@[simp] theorem sqZ_im (A T : ℝ) : (sqZ A T).im = -T := by simp [sqZ]
@[simp] theorem sqW_re (A T : ℝ) : (sqW A T).re = 1 / 2 + A := by simp [sqW]
@[simp] theorem sqW_im (A T : ℝ) : (sqW A T).im = T := by simp [sqW]

theorem deriv_xiF_one_sub (w : ℂ) : deriv xiF (1 - w) = -deriv xiF w := by
  have h1 : HasDerivAt (fun s => xiF (1 - s)) (deriv xiF (1 - w) * (-1)) w := by
    have h3 : HasDerivAt (fun s : ℂ => 1 - s) (-1) w := by simpa using (hasDerivAt_id w).const_sub 1
    exact ((differentiable_xiF _).hasDerivAt).comp w h3
  have e : (fun s => xiF (1 - s)) = xiF := funext xiF_one_sub
  rw [e] at h1
  have := h1.unique (differentiable_xiF w).hasDerivAt
  linear_combination -this

theorem logDeriv_xiF_one_sub (w : ℂ) : logDeriv xiF (1 - w) = -logDeriv xiF w := by
  rw [logDeriv_apply, logDeriv_apply, deriv_xiF_one_sub, xiF_one_sub]; ring

theorem continuousAt_logDeriv_xiF {u : ℂ} (hu : xiF u ≠ 0) : ContinuousAt (logDeriv xiF) u := by
  have h1 : ContinuousAt (deriv xiF) u := (differentiable_xiF.analyticAt u).deriv.continuousAt
  have h2 : ContinuousAt xiF u := differentiable_xiF.continuous.continuousAt
  exact h1.div h2 hu

theorem xiF_conj (s : ℂ) : xiF (starRingEnd ℂ s) = starRingEnd ℂ (xiF s) := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [xiF_zero]
  rcases eq_or_ne s 1 with rfl | h1
  · simp [xiF_one]
  have h0' : starRingEnd ℂ s ≠ 0 := by simpa using h0
  have h1' : starRingEnd ℂ s ≠ 1 := by
    intro h; apply h1; simpa using congrArg (starRingEnd ℂ) h
  have e : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → xiF w = w * (w - 1) * (completedRiemannZeta w + 1 / w + 1 / (1 - w)) + 1 := by
    intro w _ _
    rw [completedRiemannZeta_eq]; unfold xiF; ring
  rw [e _ h0' h1', e _ h0 h1, completedRiemannZeta_conj]
  simp [map_add, map_mul, map_sub, map_div₀, map_one]

theorem logDeriv_xiF_conj (s : ℂ) : logDeriv xiF (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv xiF s) := by
  have hf : (starRingEnd ℂ ∘ xiF ∘ starRingEnd ℂ) = xiF := by
    funext w; simp [Function.comp, xiF_conj]
  have hd := deriv_conj_conj (f := xiF)
  rw [hf] at hd
  have h2 : deriv xiF (starRingEnd ℂ s) = starRingEnd ℂ (deriv xiF s) := by
    rw [congrFun hd (starRingEnd ℂ s)]; simp [Function.comp]
  rw [logDeriv_apply, logDeriv_apply, h2, xiF_conj, map_div₀]

end TernaryGoldbach.Explicit
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCountDefinitions
section
open Complex MeasureTheory Set
open scoped Real Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundCountIdentity
open TernaryGoldbach.Explicit

noncomputable def riemannSiegelTheta (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(T / 2), (Complex.digamma (1 / 4 + t * I)).re) -
    T / 2 * Real.log Real.pi

noncomputable def arcVariation (f : ℂ → ℂ) (a T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, (logDeriv f ((a : ℂ) + t * I)).re) -
    ∫ σ in (1 / 2 : ℝ)..a, (logDeriv f ((σ : ℂ) + T * I)).im

noncomputable def zetaArgVar (T : ℝ) : ℝ := arcVariation riemannZeta (5 / 4) T
noncomputable def xiArcVar (T : ℝ) : ℝ := arcVariation xiF (5 / 4) T

def zetaGoodHeight (T : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T

noncomputable def positiveZeros (T : ℝ) : Finset ℂ :=
  (zerosIn xiF 2 (RT T) (RT T / 2)).filter (fun ρ => 0 < ρ.im ∧ ρ.im < T)

noncomputable def N (T : ℝ) : ℕ :=
  ∑ ρ ∈ positiveZeros T, multRectD xiF T ρ

end TernaryGoldbach.RSBounds.BacklundCountIdentity
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCountRealAxis
section
open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace TernaryGoldbach.RSBounds.BacklundCountIdentity
open TernaryGoldbach.Explicit

theorem re_zetaF_real_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ≤ (zetaF (x : ℂ)).re := by
  have hs : 0 < (x : ℂ).re := hx0
  rw [zetaF_eq hs]
  have hI : (Izeta (x : ℂ)).re ≤ 0 := by
    unfold Izeta
    have hint := integrableOn_saw_integrand hs
    rw [show (∫ t in Ioi (1 : ℝ), saw t * (t : ℂ) ^ (-((x : ℂ) + 1))).re =
        RCLike.re (∫ t in Ioi (1 : ℝ), saw t * (t : ℂ) ^ (-((x : ℂ) + 1))) from rfl,
      ← integral_re hint]
    refine setIntegral_nonpos measurableSet_Ioi fun t (ht : 1 < t) => ?_
    have he : (t : ℂ) ^ (-((x : ℂ) + 1)) = ((t ^ (-(x + 1)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by linarith)]
      push_cast
      rfl
    rw [show RCLike.re (saw t * (t : ℂ) ^ (-((x : ℂ) + 1))) =
        (saw t * (t : ℂ) ^ (-((x : ℂ) + 1))).re from rfl,
      he, saw, Complex.re_mul_ofReal]
    simp only [Complex.sub_re, Complex.ofReal_re]
    have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    have hp : 0 < t ^ (-(x + 1)) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, one_re, one_im,
    sub_zero, sub_self, mul_zero, zero_mul, sub_zero, add_zero]
  have hc : x * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0.le (by linarith)
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hc hI]

theorem xiF_ne_zero_real (x : ℝ) : xiF (x : ℂ) ≠ 0 := by
  by_cases hx0 : x ≤ 0
  · exact xiF_ne_zero_of_re_nonpos hx0
  by_cases hx1 : 1 ≤ x
  · exact xiF_ne_zero_of_one_le_re hx1
  have hx0' : 0 < x := lt_of_not_ge hx0
  have hx1' : x < 1 := lt_of_not_ge hx1
  have hxne1 : (x : ℂ) ≠ 1 := by exact_mod_cast (ne_of_lt hx1')
  rw [xiF_eq hx0' hxne1]
  apply mul_ne_zero (mul_ne_zero (by exact_mod_cast hx0'.ne')
    (Gammaℝ_ne_zero_of_re_pos hx0'))
  intro hz
  have hh := re_zetaF_real_ge hx0' hx1'
  rw [hz] at hh
  simp only [zero_re] at hh
  linarith

theorem xiF_zero_re_strip {ρ : ℂ} (hρ : xiF ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · by_contra h
    exact xiF_ne_zero_of_re_nonpos (not_lt.mp h) hρ
  · by_contra h
    exact xiF_ne_zero_of_one_le_re (not_lt.mp h) hρ

theorem xiF_ne_zero_of_goodHeight {T : ℝ} (hg : zetaGoodHeight T)
    {s : ℂ} (hs : s.im = T) : xiF s ≠ 0 := by
  intro hz
  have hstrip := xiF_zero_re_strip hz
  exact hg s ((xiF_eq_zero_iff hstrip.1 hstrip.2).mp hz) hs

end TernaryGoldbach.RSBounds.BacklundCountIdentity
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCountRectangle
section
open Complex MeasureTheory Set Filter Metric
open scoped Real Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundCountIdentity
open TernaryGoldbach.Explicit

noncomputable def lowerCorner : ℂ := -1 / 4
noncomputable def upperCorner (T : ℝ) : ℂ := 5 / 4 + T * I

@[simp] theorem lowerCorner_re : lowerCorner.re = -1 / 4 := by norm_num [lowerCorner]
@[simp] theorem lowerCorner_im : lowerCorner.im = 0 := by norm_num [lowerCorner]
@[simp] theorem upperCorner_re (T : ℝ) : (upperCorner T).re = 5 / 4 := by simp [upperCorner]
@[simp] theorem upperCorner_im (T : ℝ) : (upperCorner T).im = T := by simp [upperCorner]

theorem xi_analyticOrderAt_ne_top (ρ : ℂ) : analyticOrderAt xiF ρ ≠ ⊤ := by
  have h2 : xiF 2 ≠ 0 := xiF_ne_zero_of_one_le_re (by norm_num)
  have hc : analyticOrderAt xiF 2 ≠ ⊤ := by
    rw [(differentiable_xiF.analyticAt 2).analyticOrderAt_eq_zero.mpr h2]
    simp
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (fun z _ => differentiable_xiF.analyticAt z : AnalyticOnNhd ℂ xiF univ)
    isPreconnected_univ (mem_univ 2) (mem_univ ρ) hc

theorem mem_positiveZeros_iff {T : ℝ} (hT : 0 < T) {ρ : ℂ} :
    ρ ∈ positiveZeros T ↔ xiF ρ = 0 ∧ 0 < ρ.im ∧ ρ.im < T := by
  classical
  constructor
  · intro h
    obtain ⟨hz, him0, himT⟩ := Finset.mem_filter.mp h
    exact ⟨eq_zero_of_mem_zerosIn differentiable_xiF hz, him0, himT⟩
  · rintro ⟨hz, him0, himT⟩
    have hre := xiF_zero_re_strip hz
    have hnorm : ‖ρ - 2‖ < RT T / 2 := by
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      simp only [sub_re, sub_im]
      norm_num only [re_ofNat, im_ofNat, sub_zero]
      rw [abs_of_neg (by linarith : ρ.re - 2 < 0), abs_of_pos him0]
      unfold RT
      linarith
    have hρR : ρ ∈ closedBall (2 : ℂ) (RT T) := by
      rw [mem_closedBall, dist_eq_norm]
      unfold RT at *
      linarith
    have han : AnalyticOnNhd ℂ xiF (closedBall 2 (RT T)) :=
      fun z _ => differentiable_xiF.analyticAt z
    have hdiv : divB xiF 2 (RT T) ρ ≠ 0 := by
      rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply han hρR]
      have horder : analyticOrderAt xiF ρ ≠ 0 := by
        rw [Ne, (differentiable_xiF.analyticAt ρ).analyticOrderAt_eq_zero]
        exact not_not.mpr hz
      have hfinite := xi_analyticOrderAt_ne_top ρ
      cases ho : analyticOrderAt xiF ρ with
      | top => exact absurd ho hfinite
      | coe n => simpa [ho] using horder
    rw [positiveZeros, Finset.mem_filter, zerosIn, Finset.mem_filter,
      Set.Finite.mem_toFinset, Function.mem_support]
    exact ⟨⟨hdiv, hnorm⟩, him0, himT⟩

theorem mult_positiveZeros_eq_analyticOrder {T : ℝ} (hT : 0 < T) {ρ : ℂ}
    (hρ : ρ ∈ positiveZeros T) :
    multRectD xiF T ρ = (analyticOrderAt xiF ρ).toNat := by
  have hz := (Finset.mem_filter.mp hρ).1
  have hnorm := (mem_zerosIn hz).1
  have hρR : ρ ∈ closedBall (2 : ℂ) (RT T) := by
    rw [mem_closedBall, dist_eq_norm]
    unfold RT at *
    linarith
  rw [multRectD, divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
    (fun z _ => differentiable_xiF.analyticAt z : AnalyticOnNhd ℂ xiF (closedBall 2 (RT T))) hρR]
  cases ho : analyticOrderAt xiF ρ <;> simp

theorem N_eq_sum_analyticOrder {T : ℝ} (hT : 0 < T) :
    N T = ∑ ρ ∈ positiveZeros T, (analyticOrderAt xiF ρ).toNat := by
  unfold N
  exact Finset.sum_congr rfl (fun ρ hρ => mult_positiveZeros_eq_analyticOrder hT hρ)

theorem rectangle_filter_eq_positiveZeros {T : ℝ} (hT : 0 < T) :
    (zerosIn xiF 2 (RT T) (RT T / 2)).filter
      (fun ρ => lowerCorner.re < ρ.re ∧ ρ.re < (upperCorner T).re ∧
        lowerCorner.im < ρ.im ∧ ρ.im < (upperCorner T).im) = positiveZeros T := by
  classical
  apply Finset.ext
  intro ρ
  simp only [Finset.mem_filter, lowerCorner_re, lowerCorner_im, upperCorner_re,
    upperCorner_im, positiveZeros]
  constructor
  · rintro ⟨hz, _, _, h0, hT⟩
    exact ⟨hz, h0, hT⟩
  · rintro ⟨hz, h0, hT⟩
    have hre := xiF_zero_re_strip (eq_zero_of_mem_zerosIn differentiable_xiF hz)
    exact ⟨hz, by linarith [hre.1], by linarith [hre.2], h0, hT⟩

theorem noZerosOnSides_xi {T : ℝ} (hg : zetaGoodHeight T) :
    NoZerosOnSides xiF lowerCorner (upperCorner T) := by
  unfold NoZerosOnSides
  simp only [lowerCorner_re, lowerCorner_im, upperCorner_re, upperCorner_im,
    ofReal_zero, zero_mul, add_zero]
  refine ⟨fun x _ => xiF_ne_zero_real x, ?_, ?_, ?_⟩
  · intro x _
    exact xiF_ne_zero_of_goodHeight hg (by simp)
  · intro y _
    exact xiF_ne_zero_of_one_le_re (by norm_num)
  · intro y _
    exact xiF_ne_zero_of_re_nonpos (by norm_num)

theorem rectangle_count_identity {T : ℝ} (hT : 0 < T) (hg : zetaGoodHeight T) :
    rectInt (logDeriv xiF) lowerCorner (upperCorner T) =
      2 * Real.pi * I * (N T : ℂ) := by
  have hR : 0 < RT T := by unfold RT; linarith
  have hrect : [[lowerCorner.re, (upperCorner T).re]] ×ℂ
      [[lowerCorner.im, (upperCorner T).im]] ⊆ ball 2 (RT T / 2) := by
    intro s hs
    rw [mem_reProdIm, lowerCorner_re, lowerCorner_im, upperCorner_re, upperCorner_im,
      Set.uIcc_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 5 / 4),
      Set.uIcc_of_le hT.le] at hs
    rw [mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [sub_re, sub_im]
    norm_num only [re_ofNat, im_ofNat, sub_zero]
    rw [abs_of_neg (by linarith [hs.1.2] : s.re - 2 < 0), abs_of_nonneg hs.2.1]
    unfold RT
    linarith [hs.1.1, hs.2.2]
  have hh := rectInt_logDeriv_mul differentiable_xiF hR
    (xiF_ne_zero_of_one_le_re (by norm_num : 1 ≤ (2 : ℂ).re))
    (by norm_num : lowerCorner.re < (upperCorner T).re)
    (by simpa using hT : lowerCorner.im < (upperCorner T).im)
    hrect (noZerosOnSides_xi hg) isOpen_univ (subset_univ _)
    (differentiableOn_const (c := (1 : ℂ)))
  simp only [mul_one] at hh
  rw [rectangle_filter_eq_positiveZeros hT] at hh
  simpa only [N, Nat.cast_sum, multRectD] using hh

end TernaryGoldbach.RSBounds.BacklundCountIdentity
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCountHalving
section
open Complex MeasureTheory Set Filter
open scoped Real Topology Interval ComplexConjugate

namespace TernaryGoldbach.RSBounds.BacklundCountIdentity
open TernaryGoldbach.Explicit

theorem continuous_logDeriv_xi_vertical :
    Continuous (fun t : ℝ => logDeriv xiF ((5 / 4 : ℂ) + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply ContinuousAt.comp (f := fun t : ℝ => (5 / 4 : ℂ) + t * I)
  · exact continuousAt_logDeriv_xiF (xiF_ne_zero_of_one_le_re (by norm_num))
  · fun_prop

theorem continuous_logDeriv_xi_horizontal {T : ℝ} (hg : zetaGoodHeight T) :
    Continuous (fun σ : ℝ => logDeriv xiF ((σ : ℂ) + T * I)) := by
  rw [continuous_iff_continuousAt]
  intro σ
  apply ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + T * I)
  · exact continuousAt_logDeriv_xiF (xiF_ne_zero_of_goodHeight hg (by simp))
  · fun_prop

private theorem logDeriv_xi_reflect (σ T : ℝ) :
    logDeriv xiF (((1 - σ : ℝ) : ℂ) + T * I) =
      -conj (logDeriv xiF ((σ : ℂ) + T * I)) := by
  have he : (((1 - σ : ℝ) : ℂ) + T * I) = 1 - conj ((σ : ℂ) + T * I) := by
    apply Complex.ext <;> simp
  rw [he, logDeriv_xiF_one_sub, logDeriv_xiF_conj]

theorem im_rectangle_eq_two_xiArcVar {T : ℝ} (hg : zetaGoodHeight T) :
    (rectInt (logDeriv xiF) lowerCorner (upperCorner T)).im = 2 * xiArcVar T := by
  set F := logDeriv xiF
  set A : ℂ := ∫ σ in (1 / 2 : ℝ)..(5 / 4), F ((σ : ℂ) + T * I)
  set B : ℂ := ∫ t in (0 : ℝ)..T, F ((5 / 4 : ℂ) + t * I)
  have ht : ∀ a b : ℝ, IntervalIntegrable
      (fun σ : ℝ => F ((σ : ℂ) + T * I)) volume a b :=
    (continuous_logDeriv_xi_horizontal hg).intervalIntegrable
  have hv := continuous_logDeriv_xi_vertical.intervalIntegrable (μ := volume) (0 : ℝ) T
  have hbottom : (∫ x in (-1 / 4 : ℝ)..(5 / 4), F (x : ℂ)).im = 0 := by
    have hc : conj (∫ x in (-1 / 4 : ℝ)..(5 / 4), F (x : ℂ)) =
        ∫ x in (-1 / 4 : ℝ)..(5 / 4), F (x : ℂ) := by
      rw [← intervalIntegral.intervalIntegral_conj]
      apply intervalIntegral.integral_congr
      intro x _
      exact (logDeriv_xiF_conj (x : ℂ)).symm.trans (by simp [F])
    have hh := congrArg Complex.im hc
    simp only [conj_im] at hh
    linarith
  have hleft : (∫ t in (0 : ℝ)..T, F ((-1 / 4 : ℂ) + t * I)) = -conj B := by
    rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    simpa only [show (1 : ℝ) - 5 / 4 = -1 / 4 by norm_num, ofReal_div,
      ofReal_neg, ofReal_one, ofReal_ofNat] using logDeriv_xi_reflect (5 / 4) t
  have htopLeft : (∫ σ in (-1 / 4 : ℝ)..(1 / 2), F ((σ : ℂ) + T * I)) =
      -conj A := by
    have hs := intervalIntegral.integral_comp_sub_left
      (a := (1 / 2 : ℝ)) (b := 5 / 4)
      (fun σ : ℝ => F ((σ : ℂ) + T * I)) 1
    rw [show (1 : ℝ) - 5 / 4 = -1 / 4 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hs
    rw [← hs, ← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro σ _
    exact logDeriv_xi_reflect σ T
  have htop : (∫ σ in (-1 / 4 : ℝ)..(5 / 4), F ((σ : ℂ) + T * I)) =
      A - conj A := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ht (-1 / 4) (1 / 2))
      (ht (1 / 2) (5 / 4)), htopLeft]
    change -conj A + A = A - conj A
    ring
  have hAim : A.im = ∫ σ in (1 / 2 : ℝ)..(5 / 4),
      (F ((σ : ℂ) + T * I)).im := by
    exact (Complex.imCLM.intervalIntegral_comp_comm (ht (1 / 2) (5 / 4))).symm
  have hBre : B.re = ∫ t in (0 : ℝ)..T, (F ((5 / 4 : ℂ) + t * I)).re := by
    exact (Complex.reCLM.intervalIntegral_comp_comm hv).symm
  unfold rectInt
  simp only [lowerCorner_re, lowerCorner_im, upperCorner_re, upperCorner_im,
    ofReal_zero, zero_mul, add_zero, smul_eq_mul,
    ofReal_div, ofReal_neg, ofReal_one, ofReal_ofNat]
  change ((∫ x in (-1 / 4 : ℝ)..(5 / 4), F (x : ℂ)) -
      (∫ x in (-1 / 4 : ℝ)..(5 / 4), F ((x : ℂ) + T * I)) +
      I * B - I * (∫ t in (0 : ℝ)..T, F ((-1 / 4 : ℂ) + t * I))).im = _
  rw [htop, hleft]
  simp only [sub_im, add_im, I_mul_im, neg_re, conj_re, conj_im, hbottom]
  unfold xiArcVar arcVariation
  norm_num only [ofReal_div, ofReal_ofNat]
  rw [← hBre, ← hAim]
  ring

theorem pi_mul_N_eq_xiArcVar {T : ℝ} (hT : 0 < T) (hg : zetaGoodHeight T) :
    Real.pi * (N T : ℝ) = xiArcVar T := by
  have hr := congrArg Complex.im (rectangle_count_identity hT hg)
  rw [im_rectangle_eq_two_xiArcVar hg] at hr
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, natCast_re, natCast_im,
    I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add] at hr
  norm_num at hr
  linarith

end TernaryGoldbach.RSBounds.BacklundCountIdentity
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCountMultiplicity
section
open Complex MeasureTheory Set Filter
open scoped Real Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundCountIdentity
open TernaryGoldbach.Explicit

theorem xiF_eq_zero_of_zeta_zero {ρ : ℂ} (him : ρ.im ≠ 0)
    (hz : riemannZeta ρ = 0) : xiF ρ = 0 := by
  have hρ0 : ρ ≠ 0 := by intro h; apply him; simp [h]
  have hρ1 : ρ ≠ 1 := by intro h; apply him; simp [h]
  have hG : Gammaℝ ρ ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := Gammaℝ_eq_zero_iff.mp h
    apply him
    rw [hm]
    simp
  have hΛ : completedRiemannZeta ρ = 0 := by
    rw [riemannZeta_def_of_ne_zero hρ0] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hG
  have he : completedRiemannZeta₀ ρ = completedRiemannZeta ρ +
      1 / ρ + 1 / (1 - ρ) := by
    rw [completedRiemannZeta_eq]
    ring
  rw [xiF, he, hΛ]
  have h1 : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  field_simp
  ring

theorem mem_positiveZeros_iff_zeta {T : ℝ} (hT : 0 < T) {ρ : ℂ} :
    ρ ∈ positiveZeros T ↔ riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im < T := by
  rw [mem_positiveZeros_iff hT]
  constructor
  · rintro ⟨hz, h0, hT⟩
    have hre := xiF_zero_re_strip hz
    exact ⟨(xiF_eq_zero_iff hre.1 hre.2).mp hz, h0, hT⟩
  · rintro ⟨hz, h0, hT⟩
    exact ⟨xiF_eq_zero_of_zeta_zero h0.ne' hz, h0, hT⟩

theorem analyticOrderAt_xi_eq_zeta {ρ : ℂ} (hρ : xiF ρ = 0) :
    analyticOrderAt xiF ρ = analyticOrderAt riemannZeta ρ := by
  have hre := xiF_zero_re_strip hρ
  have hρ0 : ρ ≠ 0 := by intro h; simp [h] at hre
  have hρ1 : ρ ≠ 1 := by intro h; simp [h] at hre
  have hloc : xiF =ᶠ[𝓝 ρ] fun s => (s * Gammaℝ s * (s - 1)) * riemannZeta s := by
    have hu : {s : ℂ | 0 < s.re ∧ s ≠ 1} ∈ 𝓝 ρ :=
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).inter
        (isOpen_ne (x := (1 : ℂ)))).mem_nhds
        (show ρ ∈ {b : ℂ | 0 < b.re} ∩ {y : ℂ | y ≠ 1} from ⟨hre.1, hρ1⟩)
    filter_upwards [hu] with s hs
    rw [xiF_eq hs.1 hs.2, zetaF_of_ne hs.2]
    ring
  have hGamma : AnalyticAt ℂ Gammaℝ ρ := by
    apply DifferentiableOn.analyticOnNhd (s := {s : ℂ | 0 < s.re}) _
      (isOpen_lt continuous_const Complex.continuous_re) ρ hre.1
    intro s hs
    change 0 < s.re at hs
    have hm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
      intro m h
      have hr := congrArg Complex.re h
      simp at hr
      have hn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hd : DifferentiableAt ℂ
        (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)) s :=
      (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi)).mul
        ((Complex.differentiableAt_Gamma _ hm).comp s (differentiableAt_id.div_const 2))
    exact hd.differentiableWithinAt
  have he : AnalyticAt ℂ (fun s : ℂ => s * Gammaℝ s * (s - 1)) ρ :=
    (analyticAt_id.mul hGamma).mul (analyticAt_id.sub analyticAt_const)
  have hen : ρ * Gammaℝ ρ * (ρ - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hρ0 (Gammaℝ_ne_zero_of_re_pos hre.1)) (sub_ne_zero.mpr hρ1)
  rw [analyticOrderAt_congr hloc,
    show (fun s : ℂ => (s * Gammaℝ s * (s - 1)) * riemannZeta s) =
      (fun s : ℂ => s * Gammaℝ s * (s - 1)) * riemannZeta from rfl,
    analyticOrderAt_mul he (analyticOn_riemannZeta ρ hρ1),
    he.analyticOrderAt_eq_zero.mpr hen, zero_add]

theorem N_eq_sum_zetaMultiplicity {T : ℝ} (hT : 0 < T) :
    N T = ∑ ρ ∈ positiveZeros T, (analyticOrderAt riemannZeta ρ).toNat := by
  rw [N_eq_sum_analyticOrder hT]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [analyticOrderAt_xi_eq_zeta ((mem_positiveZeros_iff hT).mp hρ).1]

end TernaryGoldbach.RSBounds.BacklundCountIdentity
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCountPole
section
open Complex MeasureTheory Set
open scoped Real Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundCountIdentity

noncomputable def poleKernel (s : ℂ) : ℂ := 1 / s + 1 / (s - 1)

theorem integral_re_inv_vertical {b : ℝ} (hb : 0 < b) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, (1 / ((b : ℂ) + t * I)).re) = Real.arctan (T / b) := by
  have hpt (t : ℝ) : (1 / ((b : ℂ) + t * I)).re = b / (b ^ 2 + t ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp
    ring_nf
  simp_rw [hpt]
  have hd : ∀ t ∈ [[(0 : ℝ), T]], HasDerivAt (fun t : ℝ => Real.arctan (t / b))
      (b / (b ^ 2 + t ^ 2)) t := by
    intro t _
    have hh := (Real.hasDerivAt_arctan (t / b)).comp t ((hasDerivAt_id t).div_const b)
    change HasDerivAt (fun u : ℝ => Real.arctan (u / b))
      ((1 / (1 + (t / b) ^ 2)) * (1 / b)) t at hh
    apply hh.congr_deriv
    field_simp <;> ring
  have hc : Continuous (fun t : ℝ => b / (b ^ 2 + t ^ 2)) :=
    continuous_const.div (g := fun t : ℝ => b ^ 2 + t ^ 2) (by fun_prop) (fun _ => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp

theorem integral_re_pole_vertical {a : ℝ} (ha : 1 < a) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, (poleKernel ((a : ℂ) + t * I)).re) =
      Real.arctan (T / a) + Real.arctan (T / (a - 1)) := by
  have he (t : ℝ) : ((a : ℂ) + t * I) - 1 = ((a - 1 : ℝ) : ℂ) + t * I := by
    push_cast
    ring
  have hc (b : ℝ) (hb : 0 < b) : Continuous (fun t : ℝ => (1 / ((b : ℂ) + t * I)).re) := by
    apply Complex.continuous_re.comp
    apply continuous_const.div (g := fun t : ℝ => (b : ℂ) + t * I) (by fun_prop)
    intro t h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  simp only [poleKernel, add_im, add_re, he]
  rw [intervalIntegral.integral_add ((hc a (by linarith)).intervalIntegrable _ _)
    ((hc (a - 1) (by linarith)).intervalIntegrable _ _),
    integral_re_inv_vertical (by linarith), integral_re_inv_vertical (by linarith)]

theorem integral_im_pole_horizontal {T : ℝ} (hT : 0 < T) (a : ℝ) :
    (∫ σ in (1 / 2 : ℝ)..a, (poleKernel ((σ : ℂ) + T * I)).im) =
      -(Real.arctan (a / T) + Real.arctan ((a - 1) / T)) := by
  have hpt (σ : ℝ) : (poleKernel ((σ : ℂ) + T * I)).im =
      -(T / (σ ^ 2 + T ^ 2)) - T / ((σ - 1) ^ 2 + T ^ 2) := by
    rw [poleKernel, add_im, one_div, one_div, inv_im, inv_im, normSq_apply, normSq_apply]
    simp
    ring_nf
  simp_rw [hpt]
  have hd : ∀ σ ∈ [[(1 / 2 : ℝ), a]],
      HasDerivAt (fun u : ℝ => -Real.arctan (u / T) - Real.arctan ((u - 1) / T))
        (-(T / (σ ^ 2 + T ^ 2)) - T / ((σ - 1) ^ 2 + T ^ 2)) σ := by
    intro σ _
    have h1 := (Real.hasDerivAt_arctan (σ / T)).comp σ ((hasDerivAt_id σ).div_const T)
    have h2 := (Real.hasDerivAt_arctan ((σ - 1) / T)).comp σ
      (((hasDerivAt_id σ).sub_const 1).div_const T)
    have hh : HasDerivAt (fun u : ℝ => -Real.arctan (u / T) - Real.arctan ((u - 1) / T))
        (-(1 / (1 + (σ / T) ^ 2) * (1 / T)) -
          (1 / (1 + ((σ - 1) / T) ^ 2) * (1 / T))) σ := h1.neg.sub h2
    apply hh.congr_deriv
    field_simp
    ring
  have hc : Continuous (fun σ : ℝ => -(T / (σ ^ 2 + T ^ 2)) -
      T / ((σ - 1) ^ 2 + T ^ 2)) := by
    have c1 : Continuous (fun σ : ℝ => T / (σ ^ 2 + T ^ 2)) :=
      continuous_const.div (g := fun σ : ℝ => σ ^ 2 + T ^ 2) (by fun_prop) (fun _ => by positivity)
    have c2 : Continuous (fun σ : ℝ => T / ((σ - 1) ^ 2 + T ^ 2)) :=
      continuous_const.div (g := fun σ : ℝ => (σ - 1) ^ 2 + T ^ 2) (by fun_prop)
        (fun _ => by positivity)
    exact c1.neg.sub c2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  rw [show ((1 : ℝ) / 2 - 1) / T = -((1 / 2) / T) by ring, Real.arctan_neg]
  ring

theorem pole_arc_eq_pi {a T : ℝ} (ha : 1 < a) (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, (poleKernel ((a : ℂ) + t * I)).re) -
      (∫ σ in (1 / 2 : ℝ)..a, (poleKernel ((σ : ℂ) + T * I)).im) = Real.pi := by
  rw [integral_re_pole_vertical ha, integral_im_pole_horizontal hT]
  have h1 := Real.arctan_inv_of_pos (show 0 < T / a by positivity)
  have h2 := Real.arctan_inv_of_pos (show 0 < T / (a - 1) by positivity)
  rw [inv_div] at h1 h2
  linarith

end TernaryGoldbach.RSBounds.BacklundCountIdentity
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundGammaPhaseBase
section
open Complex Real MeasureTheory intervalIntegral
open scoped Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundGammaPhase

noncomputable def phaseIntegral (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(T / 2), (Complex.digamma (1 / 4 + t * Complex.I)).re

theorem differentiableAt_digamma {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.digamma z :=
  (GammaSolution.analyticOnNhd_digamma z hz).differentiableAt

theorem digamma_ofReal_im_zero {x : ℝ} (hx : 0 < x) :
    (Complex.digamma (x : ℂ)).im = 0 := by
  rw [GammaSolution.digamma_ofReal hx]
  rfl

theorem continuous_digamma_line {a : ℝ} (ha : 0 < a) :
    Continuous (fun t : ℝ ↦ Complex.digamma (((a : ℂ) + t * I) / 2)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hp : 0 < (((a : ℂ) + t * I) / 2).re := by
    simp [Complex.div_ofNat_re]
    positivity
  exact ContinuousAt.comp (g := Complex.digamma)
    (f := fun t : ℝ ↦ ((a : ℂ) + t * I) / 2) (x := t)
    (differentiableAt_digamma hp).continuousAt (by fun_prop)

theorem continuousOn_digamma_horizontal (T : ℝ) :
    ContinuousOn (fun a : ℝ ↦ Complex.digamma (((a : ℂ) + T * I) / 2))
      (Set.Ioi 0) := by
  intro a ha
  change 0 < a at ha
  have hp : 0 < (((a : ℂ) + T * I) / 2).re := by
    simpa [Complex.div_ofNat_re] using div_pos ha (by norm_num : (0 : ℝ) < 2)
  exact (ContinuousAt.comp (g := Complex.digamma)
    (f := fun a : ℝ ↦ ((a : ℂ) + T * I) / 2) (x := a)
    (differentiableAt_digamma hp).continuousAt (by fun_prop)).continuousWithinAt

private theorem integral_im {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t).im = ∫ t in a..b, (f t).im := by
  exact (Complex.imCLM.intervalIntegral_comp_comm hf).symm

private theorem integral_re {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t).re = ∫ t in a..b, (f t).re := by
  exact (Complex.reCLM.intervalIntegral_comp_comm hf).symm

theorem digamma_rectangle {a : ℝ} (ha : 1 / 2 ≤ a) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, (Complex.digamma (((a : ℂ) + t * I) / 2)).re) -
      (∫ σ in (1 / 2 : ℝ)..a, (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) =
      2 * phaseIntegral T := by
  let f : ℂ → ℂ := fun s ↦ Complex.digamma (s / 2)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have ha0 : 0 < a := hhalf.trans_le ha
  have hc : Set.uIcc (1 / 2 : ℝ) a = Set.Icc (1 / 2 : ℝ) a := Set.uIcc_of_le ha
  have hdiff : DifferentiableOn ℂ f
      (Set.uIcc ((1 / 2 : ℂ).re) (((a : ℂ) + T * I).re) ×ℂ
        Set.uIcc ((1 / 2 : ℂ).im) (((a : ℂ) + T * I).im)) := by
    intro s hs
    rw [Complex.mem_reProdIm] at hs
    have hre : 1 / 2 ≤ s.re := by
      have hsr : s.re ∈ Set.uIcc (1 / 2 : ℝ) a := by simpa using hs.1
      rw [hc] at hsr
      exact hsr.1
    have hp : 0 < (s / 2).re := by
      rw [Complex.div_ofNat_re]
      linarith
    exact ((differentiableAt_digamma hp).comp s
      (differentiableAt_id.div_const 2)).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    f (1 / 2 : ℂ) ((a : ℂ) + T * I) hdiff
  have hsub : Set.uIcc (1 / 2 : ℝ) a ⊆ Set.Ioi 0 := by
    intro t ht
    rw [hc] at ht
    exact hhalf.trans_le ht.1
  have htop : IntervalIntegrable (fun σ : ℝ ↦ f ((σ : ℂ) + T * I)) volume (1 / 2) a :=
    ((continuousOn_digamma_horizontal T).mono hsub).intervalIntegrable
  have hbot : IntervalIntegrable (fun σ : ℝ ↦ f ((σ : ℂ) + (0 : ℂ) * I))
      volume (1 / 2) a :=
    ((continuousOn_digamma_horizontal 0).mono hsub).intervalIntegrable
  have hright : IntervalIntegrable (fun t : ℝ ↦ f ((a : ℂ) + t * I)) volume 0 T :=
    (continuous_digamma_line ha0).intervalIntegrable 0 T
  have hleft : IntervalIntegrable (fun t : ℝ ↦ f ((1 / 2 : ℂ) + t * I)) volume 0 T :=
    by simpa [f] using (continuous_digamma_line hhalf).intervalIntegrable 0 T
  have him := congrArg Complex.im hrect
  simp only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
    Complex.one_im, zero_div, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, sub_zero, Complex.add_im, Complex.mul_I_im, zero_add,
    neg_zero, add_zero] at him
  norm_num only [Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] at him
  rw [Complex.sub_im, Complex.add_im, Complex.sub_im, Complex.zero_im,
    smul_eq_mul, smul_eq_mul, Complex.I_mul_im, Complex.I_mul_im,
    integral_im hbot, integral_im htop, integral_re hright, integral_re hleft] at him
  have hbot0 : (∫ σ in (1 / 2 : ℝ)..a, (f ((σ : ℂ) + (0 : ℂ) * I)).im) = 0 := by
    calc
      _ = ∫ _σ in (1 / 2 : ℝ)..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        have hσ0 : 0 < σ := hsub hσ
        have he : ((σ : ℂ) + (0 : ℂ) * I) / 2 = ((σ / 2 : ℝ) : ℂ) := by
          push_cast
          ring
        dsimp [f]
        rw [he]
        exact digamma_ofReal_im_zero (by positivity)
      _ = 0 := by simp
  rw [hbot0] at him
  have hl : (∫ t in (0 : ℝ)..T, (f ((1 / 2 : ℂ) + t * I)).re) =
      2 * phaseIntegral T := by
    have he : (fun t : ℝ ↦ (f ((1 / 2 : ℂ) + t * I)).re) =
        (fun t : ℝ ↦ (Complex.digamma (1 / 4 + (t / 2 : ℝ) * I)).re) := by
      funext t
      dsimp [f]
      congr 2
      push_cast
      ring
    rw [he, intervalIntegral.integral_comp_div
      (fun u : ℝ ↦ (Complex.digamma (1 / 4 + u * I)).re) (two_ne_zero)]
    simp [phaseIntegral, smul_eq_mul]
  rw [hl] at him
  dsimp [f] at him
  linarith

end TernaryGoldbach.RSBounds.BacklundGammaPhase
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCountIdentity
section
open Complex MeasureTheory Set Filter
open scoped Real Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundCountIdentity
open TernaryGoldbach.Explicit

private theorem continuousAt_logDeriv_zeta {s : ℂ} (hs : s ≠ 1)
    (hz : riemannZeta s ≠ 0) : ContinuousAt (logDeriv riemannZeta) s := by
  have ha : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs
  exact ha.deriv.continuousAt.div ha.continuousAt hz

private theorem continuous_zeta_vertical :
    Continuous (fun t : ℝ => logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply ContinuousAt.comp (f := fun t : ℝ => (5 / 4 : ℂ) + t * I)
  · apply continuousAt_logDeriv_zeta
    · intro h
      have hh := congrArg Complex.re h
      norm_num at hh
    · exact riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  · fun_prop

private theorem continuous_zeta_horizontal {T : ℝ} (hT : 0 < T) (hg : zetaGoodHeight T) :
    Continuous (fun σ : ℝ => logDeriv riemannZeta ((σ : ℂ) + T * I)) := by
  rw [continuous_iff_continuousAt]
  intro σ
  apply ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + T * I)
  · apply continuousAt_logDeriv_zeta
    · intro h
      have hh := congrArg Complex.im h
      simp at hh
      linarith
    · intro hz
      exact hg _ hz (by simp)
  · fun_prop

theorem logDeriv_xi_factorization {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) :
    logDeriv xiF s = poleKernel s - (Real.log Real.pi : ℂ) / 2 +
      (1 / 2 : ℂ) * Complex.digamma (s / 2) + logDeriv riemannZeta s := by
  have hx : xiF s ≠ 0 := by
    rw [xiF_eq hs hs1, zetaF_of_ne hs1]
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h
        simp [h] at hs
      · exact Gammaℝ_ne_zero_of_re_pos hs
    · exact mul_ne_zero (sub_ne_zero.mpr hs1) hz
  rw [logDeriv_xiF hs hs1 hx, logDeriv_zetaF_eq hs1 hz,
    ← Complex.ofReal_log Real.pi_pos.le]
  unfold poleKernel
  push_cast
  ring

private theorem continuous_pole_vertical :
    Continuous (fun t : ℝ => poleKernel ((5 / 4 : ℂ) + t * I)) := by
  unfold poleKernel
  apply Continuous.add
  · apply continuous_const.div (g := fun t : ℝ => (5 / 4 : ℂ) + t * I) (by fun_prop)
    intro t h
    have hh := congrArg Complex.re h
    norm_num at hh
  · apply continuous_const.div (g := fun t : ℝ => (5 / 4 : ℂ) + t * I - 1) (by fun_prop)
    intro t h
    have hh := congrArg Complex.re h
    norm_num at hh

private theorem continuous_pole_horizontal {T : ℝ} (hT : 0 < T) :
    Continuous (fun σ : ℝ => poleKernel ((σ : ℂ) + T * I)) := by
  unfold poleKernel
  apply Continuous.add
  · apply continuous_const.div (g := fun σ : ℝ => (σ : ℂ) + T * I) (by fun_prop)
    intro σ h
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  · apply continuous_const.div (g := fun σ : ℝ => (σ : ℂ) + T * I - 1) (by fun_prop)
    intro σ h
    have hh := congrArg Complex.im h
    simp at hh
    linarith

theorem xiArcVar_eq_pi_add_theta_add_zetaArgVar {T : ℝ}
    (hT : 0 < T) (hg : zetaGoodHeight T) :
    xiArcVar T = Real.pi + riemannSiegelTheta T + zetaArgVar T := by
  have hpv := (Complex.continuous_re.comp continuous_pole_vertical).intervalIntegrable (μ := volume) (0 : ℝ) T
  have hgv := (Complex.continuous_re.comp
    (BacklundGammaPhase.continuous_digamma_line (by norm_num : (0 : ℝ) < 5 / 4))).intervalIntegrable (μ := volume) (0 : ℝ) T
  have hzv := (Complex.continuous_re.comp continuous_zeta_vertical).intervalIntegrable (μ := volume) (0 : ℝ) T
  have hph := (Complex.continuous_im.comp (continuous_pole_horizontal hT)).intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 4)
  have hgh : IntervalIntegrable (fun σ : ℝ =>
      (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) volume (1 / 2) (5 / 4) := by
    apply ContinuousOn.intervalIntegrable
    apply Complex.continuous_im.comp_continuousOn
    apply (BacklundGammaPhase.continuousOn_digamma_horizontal T).mono
    intro σ hσ
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)] at hσ
    exact show (0 : ℝ) < σ from lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hσ.1
  have hzh := (Complex.continuous_im.comp (continuous_zeta_horizontal hT hg)).intervalIntegrable (μ := volume)
    (1 / 2 : ℝ) (5 / 4)
  dsimp only [Function.comp_def] at hpv hgv hzv hph hzh
  norm_num only [ofReal_div, ofReal_ofNat] at hgv
  have hv : (∫ t in (0 : ℝ)..T, (logDeriv xiF ((5 / 4 : ℂ) + t * I)).re) =
      (∫ t in (0 : ℝ)..T, (poleKernel ((5 / 4 : ℂ) + t * I)).re) - T / 2 * Real.log Real.pi +
      (1 / 2) * (∫ t in (0 : ℝ)..T, (Complex.digamma (((5 / 4 : ℂ) + t * I) / 2)).re) +
      (∫ t in (0 : ℝ)..T, (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)).re) := by
    have he (t : ℝ) : (logDeriv xiF ((5 / 4 : ℂ) + t * I)).re =
        (poleKernel ((5 / 4 : ℂ) + t * I)).re - Real.log Real.pi / 2 +
        (1 / 2) * (Complex.digamma (((5 / 4 : ℂ) + t * I) / 2)).re +
        (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)).re := by
      rw [logDeriv_xi_factorization (by norm_num) (by
        intro h; have hh := congrArg Complex.re h; norm_num at hh)
        (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
      simp [add_re, sub_re, mul_re, div_ofNat_re]
    simp_rw [he]
    rw [intervalIntegral.integral_add ((hpv.sub intervalIntegrable_const).add (hgv.const_mul _)) hzv,
      intervalIntegral.integral_add (hpv.sub intervalIntegrable_const) (hgv.const_mul _),
      intervalIntegral.integral_sub hpv intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hh : (∫ σ in (1 / 2 : ℝ)..(5 / 4), (logDeriv xiF ((σ : ℂ) + T * I)).im) =
      (∫ σ in (1 / 2 : ℝ)..(5 / 4), (poleKernel ((σ : ℂ) + T * I)).im) +
      (1 / 2) * (∫ σ in (1 / 2 : ℝ)..(5 / 4), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) +
      (∫ σ in (1 / 2 : ℝ)..(5 / 4), (logDeriv riemannZeta ((σ : ℂ) + T * I)).im) := by
    have he : EqOn (fun σ : ℝ => (logDeriv xiF ((σ : ℂ) + T * I)).im)
        (fun σ : ℝ => (poleKernel ((σ : ℂ) + T * I)).im +
          (1 / 2) * (Complex.digamma (((σ : ℂ) + T * I) / 2)).im +
          (logDeriv riemannZeta ((σ : ℂ) + T * I)).im) [[(1 / 2 : ℝ), 5 / 4]] := by
      intro σ hσ
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)] at hσ
      have hs : 0 < (((σ : ℂ) + T * I)).re := by simp; linarith [hσ.1]
      have hs1 : ((σ : ℂ) + T * I) ≠ 1 := by
        intro h; have hi := congrArg Complex.im h; simp at hi; linarith
      have hz : riemannZeta ((σ : ℂ) + T * I) ≠ 0 := by
        intro hz; exact hg _ hz (by simp)
      dsimp only
      rw [logDeriv_xi_factorization hs hs1 hz]
      simp [add_im, sub_im, mul_im, div_ofNat_im]
    rw [intervalIntegral.integral_congr he,
      intervalIntegral.integral_add (hph.add (hgh.const_mul _)) hzh,
      intervalIntegral.integral_add hph (hgh.const_mul _), intervalIntegral.integral_const_mul]
  have hp := pole_arc_eq_pi (by norm_num : (1 : ℝ) < 5 / 4) hT
  have hgamma := BacklundGammaPhase.digamma_rectangle (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4) T
  unfold xiArcVar arcVariation
  norm_num only [ofReal_div, ofReal_ofNat]
  rw [hv, hh]
  unfold zetaArgVar arcVariation riemannSiegelTheta BacklundGammaPhase.phaseIntegral at *
  norm_num only [ofReal_div, ofReal_ofNat] at *
  linarith

theorem count_identity {T : ℝ} (hT : 0 < T) (hg : zetaGoodHeight T) :
    (N T : ℝ) = 1 + riemannSiegelTheta T / Real.pi + zetaArgVar T / Real.pi := by
  have h := pi_mul_N_eq_xiArcVar hT hg
  rw [xiArcVar_eq_pi_add_theta_add_zetaArgVar hT hg] at h
  field_simp
  nlinarith

noncomputable def mainTerm (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8

noncomputable def gammaStirlingRemainder (T : ℝ) : ℝ :=
  BacklundGammaPhase.phaseIntegral T - T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8

theorem count_identity_mainTerm {T : ℝ} (hT : 0 < T) (hg : zetaGoodHeight T) :
    (N T : ℝ) = mainTerm T + zetaArgVar T / Real.pi +
      gammaStirlingRemainder T / Real.pi := by
  rw [count_identity hT hg]
  have hlog : Real.log (T / (2 * Real.pi)) = Real.log (T / 2) - Real.log Real.pi := by
    rw [show T / (2 * Real.pi) = (T / 2) / Real.pi by ring,
      Real.log_div (by positivity : T / 2 ≠ 0) Real.pi_ne_zero]
  rw [show riemannSiegelTheta T = BacklundGammaPhase.phaseIntegral T -
    T / 2 * Real.log Real.pi from rfl]
  unfold mainTerm gammaStirlingRemainder
  rw [hlog]
  field_simp
  ring

end TernaryGoldbach.RSBounds.BacklundCountIdentity
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCenterNumericsData
section
namespace TernaryGoldbach.RSBounds.CenterNumerics

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def roots4 : List ℕ := [
  100000000, 42044820, 25327856, 17677669, 13374806, 10649051, 8782687, 7432544, 6415002, 5623413, 4991822, 4477374,
  4051079, 3692665, 3387551, 3125000, 2896935, 2697176, 2520913, 2364354, 2224466, 2098802, 1985364, 1882504,
  1788854, 1703269, 1624782, 1552574, 1485944, 1424290, 1367092, 1313900, 1264321, 1218011, 1174667, 1134023,
  1095841, 1059913, 1026051, 994088, 963873, 935272, 908164, 882437, 857994, 834742, 812601, 791495,
  771356, 752120, 733731, 716136, 699286, 683136, 667646, 652777, 638493, 624762, 611554, 598840,
  586594, 574791, 563409, 552427, 541824, 531581, 521682, 512110, 502850, 493886, 485207, 476797,
  468647, 460744, 453078, 445638, 438416, 431401, 424586, 417962, 411522, 405259, 399164, 393233,
  387459, 381836, 376357, 371019, 365815, 360742, 355793, 350966, 346255, 341656, 337167, 332782,
  328499, 324315, 320225, 316227, 312318, 308496, 304756, 301098, 297518, 294013, 290583, 287223,
  283933, 280710, 277553, 274458, 271426, 268453, 265538, 262680, 259876, 257126, 254428, 251781,
  249182, 246632, 244128, 241670, 239255, 236884, 234555, 232267, 230018, 227808, 225637, 223502,
  221403, 219340, 217311, 215316, 213353, 211422, 209522, 207653, 205814, 204004, 202222, 200468,
  198742, 197042, 195367, 193719, 192095, 190496, 188920, 187368, 185838, 184331, 182845, 181382,
  179939, 178516, 177114, 175731, 174368, 173023, 171698, 170390, 169100, 167828, 166572, 165334,
  164112, 162906, 161716, 160542, 159383, 158238, 157109, 155994, 154893, 153806, 152733, 151673,
  150626, 149592, 148571, 147563, 146566, 145582, 144609, 143649, 142699, 141761, 140834, 139917,
  139012, 138117, 137232, 136357, 135493, 134638, 133793, 132957, 132131, 131313, 130505, 129706,
  128916, 128134, 127361, 126596, 125839, 125090, 124350, 123617, 122892, 122175, 121465, 120762,
  120067, 119379, 118698, 118024, 117357, 116696, 116042, 115395, 114755, 114120, 113492, 112870,
  112254, 111645, 111041, 110443, 109851, 109264, 108683, 108108, 107538, 106974, 106414, 105860,
  105312, 104768, 104229, 103696, 103167, 102643, 102124, 101609, 101099, 100594, 100093, 99597,
  99105, 98618, 98135, 97656, 97181, 96710, 96244, 95781, 95323, 94868, 94418, 93971,
  93528, 93088, 92653, 92221, 91793, 91368, 90947, 90529, 90114, 89703, 89296, 88892,
  88491, 88093, 87699, 87307, 86919, 86534, 86152, 85773, 85397, 85024, 84654, 84286,
  83922, 83560, 83201, 82845, 82492, 82142, 81794, 81448, 81106, 80766, 80428, 80093,
  79761, 79431, 79103, 78778, 78455, 78135, 77817, 77501, 77188, 76877, 76568, 76261,
  75957, 75655, 75354, 75056, 74761, 74467, 74175, 73886, 73598, 73312, 73029, 72747,
  72467, 72190, 71914, 71640, 71368, 71098, 70829, 70563, 70298, 70035, 69774, 69514,
  69256, 69000, 68746, 68493, 68242, 67993, 67745, 67499, 67255, 67012, 66771, 66531,
  66293, 66056, 65821, 65587, 65355, 65124, 64895, 64667, 64441, 64216, 63992, 63770,
  63550, 63330, 63112, 62896, 62680, 62466, 62254, 62042, 61832, 61623, 61416, 61209,
  61004, 60800, 60598, 60396, 60196, 59997, 59799, 59603, 59407, 59213, 59020, 58828,
  58637, 58447, 58258, 58071, 57884, 57699, 57514, 57331, 57149, 56967, 56787, 56608,
  56430, 56253, 56076, 55901, 55727, 55554, 55382, 55210, 55040, 54870, 54702, 54534,
  54368, 54202, 54037, 53873, 53710, 53548, 53387, 53227, 53067, 52909, 52751, 52594,
  52438, 52282, 52128, 51974, 51821, 51669, 51518, 51368, 51218, 51069, 50921, 50774,
  50627, 50482, 50337, 50192, 50049, 49906, 49764, 49623, 49482, 49342, 49203, 49064,
  48927, 48790, 48653, 48517, 48382, 48248, 48114, 47981, 47849, 47717, 47586, 47456,
  47326, 47197, 47068, 46941, 46813, 46687, 46561, 46435, 46310, 46186, 46063, 45940,
  45817, 45695, 45574, 45454, 45333, 45214, 45095, 44977, 44859, 44741, 44625, 44509,
  44393, 44278, 44163, 44049, 43936, 43823, 43710, 43598, 43487, 43376, 43266, 43156,
  43046, 42937, 42829, 42721, 42614, 42507, 42400, 42294, 42189, 42084, 41979, 41875,
  41772, 41668, 41566, 41463, 41362, 41260, 41159, 41059, 40959, 40859, 40760, 40661,
  40563, 40465, 40368, 40271, 40174, 40078, 39982, 39887, 39792, 39697, 39603, 39510,
  39416, 39323, 39231, 39139, 39047, 38955, 38864, 38774, 38684, 38594, 38504, 38415,
  38326, 38238, 38150, 38062, 37975, 37888, 37802, 37715, 37630, 37544, 37459, 37374,
  37290, 37205, 37122, 37038, 36955, 36872, 36790, 36708, 36626, 36545, 36464, 36383,
  36302, 36222, 36142, 36063, 35984, 35905, 35826, 35748, 35670, 35592, 35515, 35438,
  35361, 35285, 35208, 35132, 35057, 34982, 34907, 34832, 34758, 34683, 34610, 34536,
  34463, 34390, 34317, 34245, 34172, 34100, 34029, 33958, 33886, 33816, 33745, 33675,
  33605, 33535, 33465, 33396, 33327, 33259, 33190, 33122, 33054, 32986, 32919, 32851,
  32784, 32718, 32651, 32585, 32519, 32453, 32388, 32322, 32257, 32193, 32128, 32064,
  32000]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem roots4_check : rootCheck 5 4 100000000 1 roots4 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem roots4_length : roots4.length = 625 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem roots4_sum : roots4.sum = 379526862 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem partial54_bounds :
    (379526862 : ℝ) / 100000000 ≤ rpowSum (5 / 4) 1 625 ∧
    rpowSum (5 / 4) 1 625 ≤ (379527487 : ℝ) / 100000000 := by
  have h := rootCheck_sound (by norm_num : 0 < 1) (by norm_num : 0 < 4)
    (by norm_num : 0 < 100000000) roots4_check
  simpa only [roots4_length, roots4_sum, Nat.cast_ofNat, Nat.reduceAdd] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
def roots2 : List ℕ := [
  100000000, 17677669, 6415002, 3125000, 1788854, 1134023, 771356, 552427, 411522, 316227, 249182, 200468,
  164112, 136357, 114755, 97656, 83922, 72747, 63550, 55901, 49482, 44049, 39416, 35438,
  32000, 29011, 26399, 24104, 22080, 20286, 18689, 17263, 15985, 14835, 13798, 12860,
  12008, 11234, 10527, 9882, 9290, 8747, 8247, 7786, 7361, 6967, 6603, 6264,
  5949, 5656, 5383, 5128, 4890, 4666, 4457, 4261, 4076, 3903, 3739, 3586,
  3440, 3303, 3174, 3051, 2935, 2825, 2721, 2622, 2528, 2439, 2354, 2273,
  2196, 2122, 2052, 1985, 1922, 1861, 1802, 1746, 1693, 1642, 1593, 1546,
  1501, 1457, 1416, 1376, 1338, 1301, 1265, 1231, 1198, 1167, 1136, 1107,
  1079, 1051, 1025, 1000, 975, 951, 928, 906, 885, 864, 844, 824,
  806, 787, 770, 753, 736, 720, 705, 690, 675, 661, 647, 633,
  620, 608, 595, 584, 572, 561, 550, 539, 529, 518, 509, 499,
  490, 481, 472, 463, 455, 446, 438, 431, 423, 416, 408, 401,
  394, 388, 381, 375, 369, 362, 356, 351, 345, 339, 334, 328,
  323, 318, 313, 308, 304, 299, 294, 290, 285, 281, 277, 273,
  269, 265, 261, 257, 254, 250, 246, 243, 239, 236, 233, 230,
  226, 223, 220, 217, 214, 211, 209, 206, 203, 200, 198, 195,
  193, 190, 188, 185, 183, 181, 179, 176, 174, 172, 170, 168,
  166, 164, 162, 160, 158, 156, 154, 152, 151, 149, 147, 145,
  144, 142, 140, 139, 137, 136, 134, 133, 131, 130, 128, 127,
  126, 124, 123, 121, 120, 119, 118, 116, 115, 114, 113, 112,
  110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99,
  98, 97, 96, 95, 94, 93, 92, 91, 90, 90, 89, 88,
  87, 86, 85, 85, 84, 83, 82, 81, 81, 80, 79, 79,
  78, 77, 76, 76, 75, 74, 74, 73, 72, 72, 71, 71,
  70, 69, 69, 68, 68, 67, 66, 66, 65, 65, 64, 64,
  63, 63, 62, 62, 61, 61, 60, 60, 59, 59, 58, 58,
  57, 57, 56, 56, 55, 55, 55, 54, 54, 53, 53, 52,
  52, 52, 51, 51, 50, 50, 50, 49, 49, 49, 48, 48,
  47, 47, 47, 46, 46, 46, 45, 45, 45, 44, 44, 44,
  43, 43, 43, 43, 42, 42, 42, 41, 41, 41, 40, 40,
  40, 40, 39, 39, 39, 39, 38, 38, 38, 37, 37, 37,
  37, 36, 36, 36, 36, 35, 35, 35, 35, 35, 34, 34,
  34, 34, 33, 33, 33, 33, 33, 32, 32, 32, 32, 32,
  31, 31, 31, 31, 31, 30, 30, 30, 30, 30, 29, 29,
  29, 29, 29, 29, 28, 28, 28, 28, 28, 27, 27, 27,
  27, 27, 27, 27, 26, 26, 26, 26, 26, 26, 25, 25,
  25, 25, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24,
  23, 23, 23, 23, 23, 23, 23, 23, 22, 22, 22, 22,
  22, 22, 22, 22, 21, 21, 21, 21, 21, 21, 21, 21,
  20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 19, 19,
  19, 19, 19, 19, 19, 19, 19, 19, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 17, 17, 17, 17, 17, 17,
  17, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 16,
  16, 16, 16, 16, 16, 16, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 13,
  13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10,
  10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
  10]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem roots2_check : rootCheck 5 2 100000000 1 roots2 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem roots2_length : roots2.length = 625 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem roots2_sum : roots2.sum = 134144158 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem partial52_bounds :
    (134144158 : ℝ) / 100000000 ≤ rpowSum (5 / 2) 1 625 ∧
    rpowSum (5 / 2) 1 625 ≤ (134144783 : ℝ) / 100000000 := by
  have h := rootCheck_sound (by norm_num : 0 < 1) (by norm_num : 0 < 2)
    (by norm_num : 0 < 100000000) roots2_check
  simpa only [roots2_length, roots2_sum, Nat.cast_ofNat, Nat.reduceAdd] using h

end TernaryGoldbach.RSBounds.CenterNumerics
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCenterNumerics
section
namespace TernaryGoldbach.RSBounds

open CenterNumerics

private theorem zeta54_upper :
    ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ ≤ (459527487 : ℝ) / 100000000 := by
  have ht := zeta_tail_upper (σ := 5 / 4) (by norm_num) (N := 625) (by norm_num)
  have hr := root_upper (n := 625) (p := 1) (k := 4) (D := 5) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at hr
  rw [show (1 : ℝ) - 5 / 4 = -(1 : ℝ) / 4 by norm_num,
    show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num] at ht
  linarith [partial54_bounds.2]

private theorem zeta54_lower :
    (459486862 : ℝ) / 100000000 ≤ ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ := by
  have ht := zeta_tail_lower (σ := 5 / 4) (by norm_num) 625
  have hr := root_lower (n := 626) (p := 1) (k := 4) (D := 10000) (b := 1999)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at hr
  rw [show (1 : ℝ) - 5 / 4 = -(1 : ℝ) / 4 by norm_num,
    show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num] at ht
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at ht
  linarith [partial54_bounds.1]

private theorem zeta52_lower :
    (134144158 : ℝ) / 100000000 ≤ ‖riemannZeta ((5 / 2 : ℝ) : ℂ)‖ :=
  partial52_bounds.1.trans (zeta_partial_lower (by norm_num) 625)

private theorem zeta52_upper :
    ‖riemannZeta ((5 / 2 : ℝ) : ℂ)‖ ≤
      (134144783 : ℝ) / 100000000 + 2 / 46875 := by
  have ht := zeta_tail_upper (σ := 5 / 2) (by norm_num) (N := 625) (by norm_num)
  have hr := root_upper (n := 625) (p := 3) (k := 2) (D := 15625) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at hr
  rw [show (1 : ℝ) - 5 / 2 = -(3 : ℝ) / 2 by norm_num,
    show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] at ht
  linarith [partial52_bounds.2]

theorem zeta_five_fourths_upper :
    ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ < (23 / 5 : ℝ) := by
  linarith [zeta54_upper]

theorem zeta_five_fourths_ratio_bounds :
    (3.425 : ℝ) <
      ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ / ‖riemannZeta ((5 / 2 : ℝ) : ℂ)‖ ∧
    ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ / ‖riemannZeta ((5 / 2 : ℝ) : ℂ)‖ < 3.426 := by
  have hpos : 0 < ‖riemannZeta ((5 / 2 : ℝ) : ℂ)‖ := by linarith [zeta52_lower]
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith [zeta54_lower, zeta52_upper]
  · rw [div_lt_iff₀ hpos]
    linarith [zeta54_upper, zeta52_lower]

theorem zeta_norm_lower_five_fourths_3426 (T : ℝ) :
    (1 : ℝ) / 3.426 ≤ ‖riemannZeta (((5 / 4 : ℝ) : ℂ) + T * Complex.I)‖ := by
  have h1 : 0 < ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ := by linarith [zeta54_lower]
  have h2 : 0 < ‖riemannZeta ((5 / 2 : ℝ) : ℂ)‖ := by linarith [zeta52_lower]
  have hratio := (div_lt_iff₀ h2).mp zeta_five_fourths_ratio_bounds.2
  have hc : (1 : ℝ) / 3.426 ≤
      ‖riemannZeta ((5 / 2 : ℝ) : ℂ)‖ / ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ := by
    rw [le_div_iff₀ h1]
    linarith
  exact hc.trans (zeta_norm_lower_five_fourths_ratio T)

end TernaryGoldbach.RSBounds
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundAnchor
section
open Complex Filter MeasureTheory
open scoped Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundAnchor

noncomputable def eulerLog (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-s))

lemma norm_neg_log_one_sub_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖-Complex.log (1 - z)‖ ≤ -Real.log (1 - ‖z‖) := by
  apply (Complex.hasSum_taylorSeries_neg_log' hz).norm_le_of_bounded
    (Real.hasSum_pow_div_log_of_abs_lt_one (by simpa using hz))
  intro n
  have hd : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)
  simp only [norm_div, norm_pow, hd, le_refl]

lemma real_eulerLog {σ : ℝ} (hσ : 1 < σ) :
    eulerLog (σ : ℂ) =
      ((∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
  rw [eulerLog, Complex.ofReal_tsum]
  apply tsum_congr
  intro p
  have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  have hpow : (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_natCast] using
      (Complex.ofReal_cpow hp0.le (-σ)).symm
  have hlt : (p : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  rw [hpow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_log (by linarith)]
  simp

lemma norm_eulerLog_le {s : ℂ} (hs : 1 < s.re) :
    ‖eulerLog s‖ ≤ Real.log ‖riemannZeta (s.re : ℂ)‖ := by
  let r : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s.re)
  have hrs : Summable r := Nat.Primes.summable_rpow.mpr (by linarith)
  have hlogs : Summable (fun p => -Real.log (1 - r p)) := by
    simpa only [sub_eq_add_neg] using
      (Real.summable_log_one_add_of_summable hrs.neg).neg
  have he : Real.log ‖riemannZeta (s.re : ℂ)‖ =
      ∑' p : Nat.Primes, -Real.log (1 - r p) := by
    rw [← riemannZeta_eulerProduct_exp_log (by simpa using hs),
      show (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s.re : ℂ)))) =
        eulerLog (s.re : ℂ) from rfl,
      real_eulerLog hs, Complex.norm_exp, Complex.ofReal_re, Real.log_exp]
  rw [he]
  apply tsum_of_norm_bounded hlogs.hasSum
  intro p
  have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  have hn : ‖(p : ℂ) ^ (-s)‖ = r p := by
    simpa only [r, Complex.neg_re, Complex.ofReal_natCast] using
      Complex.norm_cpow_eq_rpow_re_of_pos hp0 (-s)
  have hlt : r p < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  simpa only [hn] using norm_neg_log_one_sub_le (z := (p : ℂ) ^ (-s)) (hn ▸ hlt)

lemma log_zeta_five_fourths_lt_half_pi :
    Real.log ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ < Real.pi / 2 := by
  have he := Real.sum_le_exp_of_nonneg (x := (31 / 20 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at he
  have hπ : (31 / 20 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d2]
  have hz : 0 < ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  apply (Real.log_lt_iff_lt_exp hz).mpr
  exact zeta_five_fourths_upper.trans
    ((show (23 / 5 : ℝ) < Real.exp (31 / 20) by linarith).trans
      (Real.exp_lt_exp.mpr hπ))

lemma re_zeta_anchor_pos (t : ℝ) :
    0 < (riemannZeta ((5 / 4 : ℂ) + t * I)).re := by
  let s : ℂ := (5 / 4 : ℂ) + t * I
  have hs : 1 < s.re := by simp [s]; norm_num
  have hb : ‖eulerLog s‖ < Real.pi / 2 :=
    (norm_eulerLog_le hs).trans_lt (by simpa [s] using log_zeta_five_fourths_lt_half_pi)
  have hi : |(eulerLog s).im| < Real.pi / 2 :=
    (Complex.abs_im_le_norm _).trans_lt hb
  have hc : 0 < Real.cos (eulerLog s).im := Real.cos_pos_of_mem_Ioo (abs_lt.mp hi)
  change 0 < (riemannZeta s).re
  rw [← riemannZeta_eulerProduct_exp_log hs, show
    (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-s))) = eulerLog s from rfl,
    Complex.exp_re]
  exact mul_pos (Real.exp_pos _) hc

private lemma anchor_ne_one (t : ℝ) : (5 / 4 : ℂ) + t * I ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

private lemma anchor_ne_zero (t : ℝ) : riemannZeta ((5 / 4 : ℂ) + t * I) ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re (by simp; norm_num)

set_option maxHeartbeats 1000000 in
lemma hasDerivAt_log_anchor (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.log (riemannZeta ((5 / 4 : ℂ) + u * I)))
      (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I) * I) t := by
  have hl : HasDerivAt (fun u : ℝ => (5 / 4 : ℂ) + u * I) I t := by
    convert ((Complex.ofRealCLM.hasFDerivAt).hasDerivAt.mul_const I).const_add (5 / 4) using 1 <;> simp
  have hz := (differentiableAt_riemannZeta (anchor_ne_one t)).hasDerivAt.scomp t hl
  have h := hz.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inl (re_zeta_anchor_pos t)))
  simp only [Function.comp_def, smul_eq_mul] at h
  convert h using 1 <;> simp only [logDeriv_apply] <;> ring

lemma continuous_vertical_integrand :
    Continuous (fun t : ℝ => (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)).re) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hl : ContinuousAt (fun u : ℝ => (5 / 4 : ℂ) + u * I) t := by fun_prop
  have ha : AnalyticAt ℂ riemannZeta ((5 / 4 : ℂ) + t * I) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [eventually_ne_nhds (anchor_ne_one t)] with z hz
    exact differentiableAt_riemannZeta hz
  have hc : ContinuousAt (fun u : ℝ =>
      deriv riemannZeta ((5 / 4 : ℂ) + u * I) /
        riemannZeta ((5 / 4 : ℂ) + u * I)) t :=
    ContinuousAt.comp (g := fun s : ℂ => deriv riemannZeta s / riemannZeta s)
      (f := fun u : ℝ => (5 / 4 : ℂ) + u * I)
      (ha.deriv.continuousAt.div ha.continuousAt (anchor_ne_zero t)) hl
  simpa only [logDeriv_apply, Function.comp_def] using Complex.continuous_re.continuousAt.comp hc

lemma vertical_integral_eq_arg (T : ℝ) :
    (∫ t in (0 : ℝ)..T, (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)).re) =
      (riemannZeta ((5 / 4 : ℂ) + T * I)).arg := by
  have hd (t : ℝ) :
      HasDerivAt (fun u : ℝ => (Complex.log (riemannZeta ((5 / 4 : ℂ) + u * I))).im)
        (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)).re t := by
    convert! Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_log_anchor t) using 1 <;>
      simp [Function.comp_def]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (continuous_vertical_integrand.intervalIntegrable 0 T)
  rw [he]
  simp only [Complex.log_im, Complex.ofReal_zero, zero_mul, add_zero]
  have hs := real_eulerLog (σ := (5 / 4 : ℝ)) (by norm_num)
  have he' := riemannZeta_eulerProduct_exp_log (s := ((5 / 4 : ℝ) : ℂ)) (by norm_num)
  change Complex.exp (eulerLog ((5 / 4 : ℝ) : ℂ)) = _ at he'
  rw [hs] at he'
  norm_num only [Complex.ofReal_div, Complex.ofReal_ofNat] at he'
  have harg : (riemannZeta (5 / 4 : ℂ)).arg = 0 := by
    rw [← he', ← Complex.ofReal_exp]
    exact Complex.arg_ofReal_of_nonneg (Real.exp_nonneg _)
  rw [harg, sub_zero]

lemma abs_vertical_integral_le (T : ℝ) :
    |∫ t in (0 : ℝ)..T, (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)).re| ≤ Real.pi / 2 := by
  rw [vertical_integral_eq_arg]
  exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re_zeta_anchor_pos T))).le

end TernaryGoldbach.RSBounds.BacklundAnchor
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.IEANTNDigammaDifference
section
open Complex Filter Topology Set MeasureTheory
namespace CH2Section81

theorem hasSum_telescope_inv {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + y) - 1 / ((k : ℝ) + 1 + y)) (1 / y) := by
  have hpos : ∀ k : ℕ, 0 ≤ 1 / ((k : ℝ) + y) - 1 / ((k : ℝ) + 1 + y) := by
    intro k
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [sub_nonneg]; apply one_div_le_one_div_of_le (by positivity); linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hpos]
  have e : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + y) - 1 / ((k : ℝ) + 1 + y))
      = 1 / y - 1 / ((n : ℝ) + y) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  simp_rw [e]
  have : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + y)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ y tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.sub this

theorem norm_digamma_sub_le {z₁ z₂ : ℂ} (h1 : 0 < z₁.re) (h2 : 0 < z₂.re) (him : z₁.im = z₂.im)
    (hy : 2 ≤ z₁.im) :
    ‖Complex.digamma z₁ - Complex.digamma z₂‖ ≤ ‖z₁ - z₂‖ * (4 / z₁.im) := by
  set y := z₁.im with hy_def
  have hy0 : 0 < y := by linarith
  have hn1 : ∀ n : ℕ, z₁ ≠ -n := fun n h ↦ by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hn2 : ∀ n : ℕ, z₂ ≠ -n := fun n h ↦ by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hs1 := GammaSolution.summable_gaussTerm hn1
  have hs2 := GammaSolution.summable_gaussTerm hn2
  have hdiff : Complex.digamma z₁ - Complex.digamma z₂
      = ∑' k, (GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k) := by
    rw [GammaSolution.digamma_eq_gaussSum h1, GammaSolution.digamma_eq_gaussSum h2,
      GammaSolution.gaussSum, GammaSolution.gaussSum, hs1.tsum_sub hs2]
    ring

  have hk : ∀ k : ℕ, ‖GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k‖
      ≤ ‖z₁ - z₂‖ * 2 * (1 / ((k : ℝ) + (y - 1)) - 1 / ((k : ℝ) + 1 + (y - 1))) := by
    intro k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hz1 : ((k : ℂ) + z₁) ≠ 0 := fun h ↦ hn1 k (by linear_combination h)
    have hz2 : ((k : ℂ) + z₂) ≠ 0 := fun h ↦ hn2 k (by linear_combination h)
    have e : GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k
        = (z₁ - z₂) / (((k : ℂ) + z₁) * ((k : ℂ) + z₂)) := by
      simp only [GammaSolution.gaussTerm]; field_simp; ring
    have hnorm : ∀ z : ℂ, 0 < z.re → z.im = y → (k : ℝ) ^ 2 + y ^ 2 ≤ ‖(k : ℂ) + z‖ ^ 2 := by
      intro z hz hzi
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, zero_add, hzi]
      nlinarith
    have hp1 := hnorm z₁ h1 rfl
    have hp2 := hnorm z₂ h2 him.symm
    have hprod : ((k : ℝ) + y) ^ 2 / 2 ≤ ‖((k : ℂ) + z₁) * ((k : ℂ) + z₂)‖ := by
      rw [norm_mul]
      have ha := norm_nonneg ((k : ℂ) + z₁)
      have hb := norm_nonneg ((k : ℂ) + z₂)
      have : ((k : ℝ) + y) ^ 2 / 2 ≤ (k : ℝ) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ((k:ℝ) - y)]
      have hc1 : Real.sqrt ((k : ℝ) ^ 2 + y ^ 2) ≤ ‖(k : ℂ) + z₁‖ := by
        have := Real.sqrt_le_sqrt hp1; rwa [Real.sqrt_sq ha] at this
      have hc2 : Real.sqrt ((k : ℝ) ^ 2 + y ^ 2) ≤ ‖(k : ℂ) + z₂‖ := by
        have := Real.sqrt_le_sqrt hp2; rwa [Real.sqrt_sq hb] at this
      have hmm := mul_le_mul hc1 hc2 (Real.sqrt_nonneg _) ha
      rw [Real.mul_self_sqrt (by positivity)] at hmm
      linarith
    have htel : 2 / ((k : ℝ) + y) ^ 2 ≤ 2 * (1 / ((k : ℝ) + (y - 1)) - 1 / ((k : ℝ) + 1 + (y - 1))) := by
      have hky : 0 < (k : ℝ) + (y - 1) := by linarith
      have hky' : 0 < (k : ℝ) + y := by linarith
      have h3 : 1 / ((k : ℝ) + y) ^ 2 ≤ 1 / ((k : ℝ) + (y - 1)) - 1 / ((k : ℝ) + 1 + (y - 1)) := by
        rw [show (k : ℝ) + 1 + (y - 1) = (k : ℝ) + y by ring, div_sub_div _ _ hky.ne' hky'.ne',
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have e2 : 2 / ((k : ℝ) + y) ^ 2 = 2 * (1 / ((k : ℝ) + y) ^ 2) := by ring
      rw [e2]; linarith
    rw [e, norm_div]
    calc ‖z₁ - z₂‖ / ‖((k : ℂ) + z₁) * ((k : ℂ) + z₂)‖
        ≤ ‖z₁ - z₂‖ / (((k : ℝ) + y) ^ 2 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hprod
      _ = ‖z₁ - z₂‖ * (2 / ((k : ℝ) + y) ^ 2) := by field_simp
      _ ≤ ‖z₁ - z₂‖ * (2 * (1 / ((k : ℝ) + (y - 1)) - 1 / ((k : ℝ) + 1 + (y - 1)))) :=
          mul_le_mul_of_nonneg_left htel (norm_nonneg _)
      _ = _ := by ring
  have htele := (hasSum_telescope_inv (y := y - 1) (by linarith)).mul_left (‖z₁ - z₂‖ * 2)
  have hsumn : Summable fun k : ℕ ↦ ‖GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hk htele.summable
  rw [hdiff]
  calc _ ≤ ∑' k, ‖GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k‖ := norm_tsum_le_tsum_norm hsumn
    _ ≤ ‖z₁ - z₂‖ * 2 * (1 / (y - 1)) := by
        rw [← htele.tsum_eq]; exact Summable.tsum_le_tsum hk hsumn htele.summable
    _ ≤ ‖z₁ - z₂‖ * (4 / y) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have : 1 / (y - 1) ≤ 2 / y := by rw [div_le_div_iff₀ (by linarith) hy0]; nlinarith
        have e : 4 / y = 2 * (2 / y) := by ring
        rw [e]; linarith

end CH2Section81
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

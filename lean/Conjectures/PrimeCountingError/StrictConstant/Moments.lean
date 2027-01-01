import Mathlib
import Conjectures.PrimeCountingError.StrictConstant.StationaryPhase

-- Prime-counting error project. Strict coefficient bound under RH.

-- integration.SignedTransform
section
noncomputable section

open Real Filter ArithmeticFunction

open SchoenfeldRH SchoenfeldRH.Explicit StrictPCE.Mellin

open StrictPCE.Coefficient.Rectangle

open scoped Topology

namespace StrictPCE.Poisson

theorem transform_signed {T a x : ℝ} (hRH : RiemannHypothesis) (hT : 0 < T)
    (ha : T ≤ a) (hx : 1 < x) (ht : Tail x a) {r : ℕ} (hr : 1 ≤ r)
    (he : a = oddParam r) :
    |transform a (log x) + (∑' n, primeWeight x a n) / √x| ≤
      (errorConstant - 1)/T * (1 + √x + 1/log x) := by
  have hf := completed hx.le hr he
  have hp : 1 ≤ a := by rw [he]; linarith [oddParam_ge hr]
  have hx' := zero_lt_one.trans hx
  have htri : |(∑' k, trivials (residual x a) k).re| ≤
      3/a * (1/log x) + (1/a)*trivialTotal := by
    rw [Complex.re_tsum hf.triv]
    simp only [trivials, trivZero_eq_ofReal]
    exact ht.trivial_sum hx hr he
  have hc : |log (2*Real.pi) * x ^ (-a)| ≤ 2/a := by
    have hc' : |log (2*Real.pi)| ≤ 2 := by
      rw [abs_of_nonneg log_two_pi_nonneg]
      exact log_two_pi_le_two
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ x ^ (-a))]
    exact (mul_le_mul hc' (ht.small_one hx.le hp) (by positivity) (by norm_num)).trans_eq
      (by ring)
  have hj := (residual_one hx' hp).trans (add_le_add_right (ht.small_one hx.le hp) _)
  have hi := congrArg Complex.re hf.identity
  simp only [Complex.add_re,Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re] at hi
  exact real_transform_signed hT ha hx hc hj (transform_error hRH hx hp ht hf.nontriv) htri hi

theorem signed_kernel_eventually (hRH : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ {r : ℕ}, 1 ≤ r → T ≤ oddParam r →
      SignedKernel T errorConstant (transform (oddParam r)) := by
  filter_upwards [eventually_ge_atTop 2, small_power_eventually, primeWeight_le_eventually]
    with T hT ht hp
  intro r hr ha
  have hT' : 1 < T := by linarith
  refine signed_geometry hT' (by linarith [errorConstant_ge]) (transform_even _) ?_
  intro u v hv hu hs
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v from hv)
  have hx : 1 < (u:ℝ)/v := (one_lt_div hv').mpr (by exact_mod_cast hu)
  have h₀ : 0 < T := by linarith
  exact rational_signed_bound h₀ hx (primeWeight_lower hv hu (hT.trans ha))
    (hp hv hu hs ha) (transform_signed hRH h₀ ha hx (ht hv hu hs ha) hr rfl)

theorem signed_energy (hRH : RiemannHypothesis) (u : ℝ → ℝ)
    (hu : ∀ᶠ T : ℝ in atTop, T ≤ u T) :
    Tendsto (fun T => kernelEnergy T (transform (parameter (u T))) - signedPrime T -
      diagonal T * (transform (parameter (u T)) 0 / log T)) atTop (𝓝 0) := by
  apply kernelEnergy_tendsto (C := errorConstant) (by linarith [errorConstant_ge])
  filter_upwards [eventually_ge_atTop (1:ℝ),hu,signed_kernel_eventually hRH] with T hT he hs
  have hi := hT.trans he
  have hr : 1 ≤ ⌊u T⌋₊ := Nat.le_floor (by simpa using hi)
  exact hs hr (he.trans (parameter_bounds hi).1)

def scaleParam (c T : ℝ) := oddParam ⌊c*T/2⌋₊

lemma scaleParam_close {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) :
    |beta (scaleParam c T) - c*T| ≤ 3/2 := by
  have h₀ := Nat.floor_le (by positivity : 0 ≤ c*T/2)
  have h₁ := Nat.lt_floor_add_one (c*T/2)
  unfold scaleParam beta oddParam
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem scaleParam_tendsto {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun T => beta (scaleParam c T) / T) atTop (𝓝 c) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero' _ _ ((tendsto_const_nhds (x := (3/2:ℝ))).div_atTop tendsto_id)
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [Real.norm_eq_abs,show beta (scaleParam c T) / T - c =
      (beta (scaleParam c T) - c*T)/T by rw [sub_div,mul_div_cancel_right₀ _ hT.ne'],
      abs_div,abs_of_pos hT]
    exact div_le_div_of_nonneg_right (scaleParam_close hc hT.le) hT.le

theorem scale_energy (hRH : RiemannHypothesis) (c : ℝ) (hc : 2 ≤ c)
    (hzero : Tendsto (fun T => transform (scaleParam c T) 0 / log T) atTop (𝓝 1)) :
    Tendsto (fun T => kernelEnergy T (transform (scaleParam c T)) -
      (signedPrime T + diagonal T)) atTop (𝓝 0) := by
  have hu : ∀ᶠ T : ℝ in atTop, T ≤ c*T/2 := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    nlinarith only [mul_le_mul_of_nonneg_right hc hT]
  have hs := signed_energy hRH (fun T => c*T/2) hu
  have hh := hs.add (diagonal_tendsto.mul (hzero.sub (tendsto_const_nhds (x := (1:ℝ)))))
  rw [sub_self,mul_zero,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun T => ?_)
  dsimp only [scaleParam,parameter]
  ring

end StrictPCE.Poisson
end
end

-- PrimeError.PoissonDirichlet
section
namespace StrictPCE.Poisson

noncomputable section

def seriesBound (f : ℕ → ℂ) : ℝ := ∑' n, ‖LSeries.term f 2 n‖

theorem real_series_bounded {f : ℕ → ℂ} (hf : LSeriesSummable f 2) {s : ℝ} (hs : 2 ≤ s) :
    |(LSeries f (s : ℂ)).re| ≤ seriesBound f := by
  have h : (2 : ℂ).re ≤ (s : ℂ).re := by simpa using hs
  have h₀ : Summable (LSeries.term f 2) := hf
  have h₁ : Summable (LSeries.term f (s : ℂ)) := hf.of_re_le_re h
  refine (Complex.abs_re_le_norm _).trans ?_
  exact (norm_tsum_le_tsum_norm h₁.norm).trans
    (h₁.norm.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re f h) h₀.norm)

theorem log_derivative_real_part {s d : ℝ} {X L Z D : ℂ}
    (hZ : Z = X - 1 / (s : ℂ) - 1 / ((s : ℂ) - 1) + (Real.log Real.pi : ℂ)/2 - D/2)
    (hL : L = -Z) (hD : D = (d : ℂ)) :
    X.re = -L.re + (1/s + 1/(s-1) - Real.log Real.pi/2 + d/2) := by
  have he : X = -L + ((1/s + 1/(s-1) - Real.log Real.pi/2 + d/2 : ℝ) : ℂ) := by
    rw [hL, hZ, hD]
    push_cast
    ring
  rw [he, Complex.add_re, Complex.neg_re, Complex.ofReal_re]

end

end StrictPCE.Poisson
end

-- PrimeError.PoissonLimits
section
open Real Filter

open scoped Topology

namespace StrictPCE.Poisson

noncomputable section

private theorem log_error_limit {f : ℝ → ℝ} {y B : ℝ}
    (h : ∀ᶠ T : ℝ in atTop, |f T - y| ≤ B / log T) :
    Tendsto f atTop (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hb : Tendsto (fun T : ℝ => B / log T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using tendsto_log_atTop.inv_tendsto_atTop.const_mul B
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
  simpa only [Real.dist_eq] using h

def originPoint (c T : ℝ) : ℝ := 2 * (⌊c*T/2⌋₊ : ℝ) + 2

theorem originPoint_bounds {c T : ℝ} (hc : 2 ≤ c) (hT : 2 ≤ T) :
    2*T ≤ originPoint c T ∧ originPoint c T ≤ (c+2)*T := by
  have hc' : 0 < c := by linarith
  have ht : 0 < T := by linarith
  unfold originPoint
  constructor
  · linarith [Nat.lt_floor_add_one (c*T/2), mul_le_mul_of_nonneg_right hc ht.le]
  · linarith [Nat.floor_le (show 0 ≤ c*T/2 by positivity)]

theorem real_origin_estimate {c T s B L d : ℝ} (hc : 2 ≤ c) (hT : 2 ≤ T)
    (hlo : 2*T ≤ s) (hhi : s ≤ (c+2)*T) (hL : |L| ≤ B)
    (hd : log (s/2-1) ≤ d ∧ d ≤ log (s/2)) :
    |2 * (-L + (1/s + 1/(s-1) - log Real.pi/2 + d/2)) - log T| ≤
      2*B + 4 + log 2 + log Real.pi + log (c+2) := by
  have ht : 0 < T := by linarith
  have hs : 0 < s := by linarith
  have hs' : 0 < s - 1 := by linarith
  have hc' : 0 < c + 2 := by linarith
  have h1 := Real.log_le_log (show 0 < T/2 by positivity) (show T/2 ≤ s/2 - 1 by linarith)
  have h2 := Real.log_le_log (show 0 < s/2 by positivity) (show s/2 ≤ (c+2)*T by linarith)
  rw [Real.log_div ht.ne' (by norm_num)] at h1
  rw [Real.log_mul hc'.ne' ht.ne'] at h2
  have hp := Real.log_nonneg (show 1 ≤ Real.pi by linarith [Real.two_le_pi])
  have hq := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have hr := Real.log_nonneg (show 1 ≤ c + 2 by linarith)
  have h3 : 1 / s ≤ 1 := (div_le_one hs).mpr (by linarith)
  have h4 : 1 / (s - 1) ≤ 1 := (div_le_one hs').mpr (by linarith)
  have h5 := (one_div_pos.mpr hs).le
  have h6 := (one_div_pos.mpr hs').le
  obtain ⟨h7, h8⟩ := abs_le.mp hL
  apply abs_le.mpr
  constructor <;> linarith [hd.1, hd.2]

theorem real_origin_limit {c B : ℝ} (hc : 2 ≤ c) {F : ℝ → ℝ}
    (h : ∀ T : ℝ, 2 ≤ T → ∃ L d : ℝ, |L| ≤ B ∧
      (log (originPoint c T / 2 - 1) ≤ d ∧ d ≤ log (originPoint c T / 2)) ∧
      F T = 2 * (-L + (1 / originPoint c T + 1 / (originPoint c T - 1) -
          log Real.pi/2 + d/2))) :
    Tendsto (fun T => F T / log T) atTop (𝓝 1) := by
  apply log_error_limit (B := 2*B + 4 + log 2 + log Real.pi + log (c+2))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hl := Real.log_pos (by linarith : 1 < T)
  obtain ⟨hlo,hhi⟩ := originPoint_bounds hc hT
  obtain ⟨L,d,hL,hd,hF⟩ := h T hT
  change |F T / log T - 1| ≤ _
  rw [div_sub_one hl.ne', abs_div, abs_of_pos hl, hF]
  exact div_le_div_of_nonneg_right (real_origin_estimate hc hT hlo hhi hL hd) hl.le

theorem explicit_count_limit {N : ℝ → ℝ}
    (h : ∀ T : ℝ, 3 ≤ T →
      |N T - (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)|
        ≤ 0.2 * Real.log T + 5) :
    Tendsto (fun T : ℝ => N T / (T * log T)) atTop (𝓝 (1 / (2 * Real.pi))) := by
  let W := log (2 * Real.pi * Real.exp 1) / (2 * Real.pi)
  apply log_error_limit (B := 3 + |W|)
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (by linarith : 1 < T)
  have he := h T hT
  rw [Real.log_div ht.ne' (by positivity)] at he
  have hd : T / (2 * Real.pi) * (log T - log (2 * Real.pi * Real.exp 1)) =
      T * log T / (2 * Real.pi) - T * W := by unfold W; ring
  rw [hd] at he
  have hb : |N T - T * log T / (2 * Real.pi)| ≤ (3 + |W|) * T := by
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self W) ht.le
    have h2 := mul_le_mul_of_nonneg_left (neg_le_abs W) ht.le
    have h3 := Real.log_le_sub_one_of_pos ht
    obtain ⟨h4,h5⟩ := abs_le.mp he
    apply abs_le.mpr
    constructor <;> linarith
  change |N T / (T * log T) - 1 / (2 * Real.pi)| ≤ _
  rw [show N T / (T * log T) - 1 / (2 * Real.pi) =
        (N T - T * log T / (2 * Real.pi)) / (T * log T) by field_simp,
    abs_div, abs_of_pos (mul_pos ht hl)]
  exact (div_le_div_of_nonneg_right hb (mul_pos ht hl).le).trans_eq (by field_simp)

end

end StrictPCE.Poisson
end

-- integration.PoissonOrigin
section
open Real Filter

open SchoenfeldRH StrictPCE.Mellin

open scoped Topology

namespace StrictPCE.Poisson

noncomputable section

private def coefficients (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ)

private def gammaTerm (s : ℝ) : ℝ := deriv Real.Gamma (s/2) / Real.Gamma (s/2)

private theorem xi_real_part {s : ℝ} (hs : 4 ≤ s) :
    (deriv Complex.riemannXi (s : ℂ) / Complex.riemannXi (s : ℂ)).re =
      -(LSeries coefficients (s : ℂ)).re +
        (1/s + 1/(s-1) - log Real.pi/2 + gammaTerm s/2) := by
  have hs' : 1 < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs'
  rw [neg_div] at hL
  have hd : Complex.digamma ((s : ℂ) / 2) = (gammaTerm s : ℂ) := by
    rw [show (s : ℂ) / 2 = ((s/2 : ℝ) : ℂ) by simp]
    exact P4.digamma_ofReal_eq (by linarith : 0 < s/2)
  exact log_derivative_real_part (logDeriv_riemannZeta_eq hs') hL hd

theorem transform_origin (hRH : RiemannHypothesis) {a : ℝ} (ha : 1 ≤ a) :
    transform a 0 = 2 * (deriv Complex.riemannXi (↑(a+1) : ℂ) /
      Complex.riemannXi (↑(a+1) : ℂ)).re := by
  have hb : 0 < beta a := by unfold beta; linarith
  have he : (∑' ρ, poissonTerm root Mellin.multiplicity (beta a) ρ) =
      (deriv Complex.riemannXi (↑(beta a + 1/2) : ℂ) /
        Complex.riemannXi (↑(beta a + 1/2) : ℂ)).re :=
    (hasSum_poisson hRH hb).tsum_eq
  rw [show beta a + 1/2 = a + 1 by unfold beta; ring] at he
  rw [← he, transform, ← tsum_mul_left]
  refine tsum_congr fun ρ => ?_
  simp only [term, zero_mul, cos_zero, mul_one, weight, poissonTerm]
  ring

theorem origin_limit (hRH : RiemannHypothesis) (c : ℝ) (hc : 2 ≤ c) :
    Tendsto (fun T : ℝ => transform (oddParam ⌊c*T/2⌋₊) 0 / Real.log T) atTop (𝓝 1) := by
  apply real_origin_limit (F := fun T => transform (oddParam ⌊c*T/2⌋₊) 0)
    (B := seriesBound coefficients) hc
  intro T hT
  have hs : 4 ≤ originPoint c T := by linarith [(originPoint_bounds hc hT).1]
  have hf : LSeriesSummable coefficients 2 :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
  have ha : 1 ≤ oddParam ⌊c*T/2⌋₊ := by
    unfold oddParam
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨(LSeries coefficients (originPoint c T : ℂ)).re, gammaTerm (originPoint c T),
    real_series_bounded hf (by linarith), P4.bounds (by linarith : 1 < originPoint c T/2), ?_⟩
  rw [transform_origin hRH ha, show oddParam ⌊c*T/2⌋₊ + 1 = originPoint c T by
    unfold oddParam originPoint; ring, xi_real_part hs]

theorem xiCount_limit :
    Tendsto (fun T : ℝ => (xiCount T : ℝ) / (T * Real.log T)) atTop
      (𝓝 (1 / (2 * Real.pi))) :=
  explicit_count_limit (N := fun T => (xiCount T : ℝ)) xiCount_explicit

end

end StrictPCE.Poisson
end

-- PrimeError.PoissonStability
section
noncomputable section

open Filter Real

open scoped Topology

namespace StrictPCE.Poisson

def cauchy (c t : ℝ) : ℝ := c / (c^2 + t^2)

theorem cauchy_nonneg {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : 0 ≤ cauchy c t := by
  unfold cauchy
  positivity

theorem cauchy_sub {c b : ℝ} (hc : 1 ≤ c) (hb : 1 ≤ b) (t : ℝ) :
    |cauchy c t - cauchy b t| ≤ |c-b| * cauchy b t := by
  have hc' := zero_lt_one.trans_le hc
  have hb' := zero_lt_one.trans_le hb
  have h1 : |t^2 - b*c| ≤ b*(c^2+t^2) := by
    have h2 : b*c ≤ b*c^2 := mul_le_mul_of_nonneg_left (by nlinarith) hb'.le
    have h3 := le_mul_of_one_le_left (sq_nonneg t) hb
    rw [mul_add]
    exact abs_le.mpr ⟨by linarith [sq_nonneg t], by linarith [mul_pos hb' hc']⟩
  have he : cauchy c t - cauchy b t =
      (c-b) * (t^2-b*c) / ((c^2+t^2)*(b^2+t^2)) := by
    unfold cauchy
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (c^2+t^2)*(b^2+t^2))]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg (c-b)))
    (by positivity : 0 ≤ (c^2+t^2)*(b^2+t^2))).trans_eq
  unfold cauchy
  field_simp

lemma cauchy_series {m t : ℕ → ℝ} {c b : ℝ} (hc : 1 ≤ c) (hb : 1 ≤ b)
    (hm : ∀ j, 0 ≤ m j) (hs : Summable (fun j => m j * cauchy b (t j))) :
    Summable (fun j => m j * cauchy c (t j)) ∧
      |(∑' j, m j * cauchy c (t j)) - (∑' j, m j * cauchy b (t j))| ≤
        |c-b| * (∑' j, m j * cauchy b (t j)) := by
  have h := hs.mul_left |c-b|
  have hp (j : ℕ) : |m j * cauchy c (t j) - m j * cauchy b (t j)| ≤
      |c-b| * (m j * cauchy b (t j)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hm j), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cauchy_sub hc hb _) (hm j)
  have hd := Summable.of_norm_bounded h
    (fun j => (Real.norm_eq_abs _).le.trans (hp j))
  have hc' : Summable (fun j => m j * cauchy c (t j)) :=
    (hd.add hs).congr fun _ => sub_add_cancel _ _
  have he := Mellin.abs_tsum_le_of_majorant h hp
  rw [hc'.tsum_sub hs, tsum_mul_left] at he
  exact ⟨hc',he⟩

theorem cauchy_limit {m t : ℝ → ℕ → ℝ} {b R : ℝ → ℝ} {c Q : ℝ}
    (hc : 2 ≤ c) (hb : Tendsto b atTop (𝓝 c))
    (hm : ∀ T j, 0 ≤ m T j)
    (hs : ∀ᶠ T in atTop, HasSum (fun j => m T j * cauchy (b T) (t T j)) (R T))
    (hu : ∀ᶠ T in atTop, R T ≤ Q) :
    (∀ᶠ T in atTop, Summable (fun j => m T j * cauchy c (t T j))) ∧
    Tendsto (fun T => (∑' j, m T j * cauchy c (t T j)) - R T) atTop (𝓝 0) := by
  have h₀ : ∀ᶠ T in atTop, 1 ≤ b T :=
    (hb.eventually (Ioi_mem_nhds (show 1 < c by linarith))).mono fun _ h => le_of_lt h
  constructor
  · filter_upwards [hs,h₀] with T hT h₁
    exact (cauchy_series (by linarith : 1 ≤ c) h₁ (hm T) hT.summable).1
  · have h := ((tendsto_const_nhds (x := c)).sub hb).abs.mul_const Q
    rw [sub_self, abs_zero, zero_mul] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun T => -(|c - b T| * Q)) atTop (𝓝 0) from by simpa using h.neg) h
    · filter_upwards [hs,h₀,hu] with T hT h₁ h₂
      have hd := (cauchy_series (by linarith : 1 ≤ c) h₁ (hm T) hT.summable).2
      rw [hT.tsum_eq] at hd
      exact (abs_le.mp (hd.trans (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)))).1
    · filter_upwards [hs,h₀,hu] with T hT h₁ h₂
      have hd := (cauchy_series (by linarith : 1 ≤ c) h₁ (hm T) hT.summable).2
      rw [hT.tsum_eq] at hd
      exact (abs_le.mp (hd.trans (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)))).2

end StrictPCE.Poisson
end
end

-- PrimeError.PoissonMass
section
noncomputable section

open Real Filter Finset

open scoped Topology

namespace StrictPCE.Poisson

open Coefficient.Rectangle

def mass (γ : ℕ → ℝ) (T : ℝ) (j : ℕ) : ℝ :=
  if 1 < T then 4/(T * log T) * ‖test γ T j‖^2 else 0

def location (γ : ℕ → ℝ) (T : ℝ) (j : ℕ) : ℝ := γ j / |T|

lemma mass_nonneg (γ : ℕ → ℝ) (T : ℝ) (j : ℕ) : 0 ≤ mass γ T j := by
  unfold mass
  split
  · rename_i h
    have hl := log_pos h
    have ht := zero_lt_one.trans h
    positivity
  · exact le_rfl

lemma rescale {T : ℝ} (hT : 1 < T) (b z : ℝ) :
    cauchy (b/T) (z/|T|) = T * cauchy b z := by
  have ht := zero_lt_one.trans hT
  rw [abs_of_pos ht, cauchy, cauchy, div_pow, div_pow, ← add_div,
    div_div_eq_mul_div, div_mul_eq_mul_div, div_div, sq T, ← mul_assoc,
    mul_comm T (b ^ 2 + z ^ 2), mul_div_mul_right _ _ ht.ne']
  ring

theorem mass_sum {γ : ℕ → ℝ} {W : ℕ → ℝ} {K : ℝ → ℝ} {T b : ℝ} (hT : 1 < T)
    (hw : ∀ j, 0 ≤ W j) (hs : Summable W)
    (hw' : ∀ j, W j = 4 * cauchy b (γ j))
    (hk : ∀ u, K u = ∑' j, W j * Real.cos (u * γ j)) :
    HasSum (fun j => mass γ T j * cauchy (b/T) (location γ T j)) (kernelEnergy T K) := by
  have ht := zero_lt_one.trans hT
  have he := (sample_hasSum T hw hs hk).div_const (log T)
  convert he using 1
  · funext j
    rw [mass, ite_eq_left hT, location, rescale hT, hw']
    field_simp
  · unfold kernelEnergy
    rw [div_div, pow_succ (log T) 2]

def arithmeticLevel (T : ℝ) := signedPrime T + diagonal T

lemma arithmetic_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T in atTop, arithmeticLevel T ≤ Q + ε := by
  have hd := diagonal_tendsto.eventually (Iio_mem_nhds (show A < A+ε/2 by linarith))
  filter_upwards [hd, signedPrime_eventual (half_pos hε)] with T h₁ h₂
  change diagonal T < A+ε/2 at h₁
  unfold arithmeticLevel
  rw [A_eq] at h₁
  rw [Q_eq]
  linarith only [h₁,h₂]

lemma level_upper {R : ℝ → ℝ}
    (hR : Tendsto (fun T => R T - arithmeticLevel T) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ T in atTop, R T ≤ Q+ε := by
  filter_upwards [arithmetic_upper (ε/2) (half_pos hε),
    hR.eventually (Iio_mem_nhds (half_pos hε))] with T ha h
  change R T - arithmeticLevel T < ε/2 at h
  linarith only [ha,h]

end StrictPCE.Poisson
end
end

-- integration.ExactSample
section
noncomputable section

open Real Filter

open scoped Topology

namespace StrictPCE.Poisson

open Coefficient.Rectangle StrictPCE.Mellin

def energy (c T : ℝ) : ℝ := kernelEnergy T (transform (scaleParam c T))

theorem energy_sum (hRH : RiemannHypothesis) (c : ℝ) (hc : 2 ≤ c) :
    ∀ᶠ T in atTop, HasSum (fun j => mass xiOrdinate T j *
        cauchy (beta (scaleParam c T)/T) (location xiOrdinate T j)) (energy c T) := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have h : 1 ≤ c*T/2 := by nlinarith
  have hw (j : ℕ) : 0 ≤ sampleWeight (c*T/2) j :=
    mul_nonneg (by norm_num) (weight_nonneg (h.trans (parameter_bounds h).1) _)
  apply mass_sum hT hw
  · simpa using (ordinate_sum hRH h 0).1
  · intro j
    unfold sampleWeight weight poisson cauchy parameter scaleParam
    ring
  · exact fun u => (ordinate_sum hRH h u).2

theorem energy_asymptotic (hRH : RiemannHypothesis) (c : ℝ) (hc : 2 ≤ c) :
    Tendsto (fun T => energy c T - arithmeticLevel T) atTop (𝓝 0) :=
  scale_energy hRH c hc (origin_limit hRH c hc)

theorem energy_nonneg (hRH : RiemannHypothesis) :
    ∀ᶠ T in atTop, 0 ≤ energy 2 T := by
  filter_upwards [eventually_gt_atTop (0:ℝ), energy_sum hRH 2 le_rfl] with T hT h
  rw [← h.tsum_eq]
  have hb : 0 ≤ beta (scaleParam 2 T) := by unfold beta scaleParam oddParam; positivity
  exact tsum_nonneg (fun j =>
    mul_nonneg (mass_nonneg _ _ _) (cauchy_nonneg (div_nonneg hb hT.le) _))

theorem sample_at_fixed_scale (hRH : RiemannHypothesis) (c : ℝ) (hc : 2 ≤ c) :
    (∀ᶠ T in atTop, Summable (fun j => mass xiOrdinate T j * cauchy c (location xiOrdinate T j))) ∧
    Tendsto (fun T => (∑' j, mass xiOrdinate T j * cauchy c (location xiOrdinate T j))
        - energy 2 T) atTop (𝓝 0) := by
  have he := energy_asymptotic hRH c hc
  have h := cauchy_limit hc (scaleParam_tendsto (by linarith : 0 ≤ c)) (mass_nonneg _)
    (energy_sum hRH c hc) (level_upper he 1 zero_lt_one)
  refine ⟨h.1,?_⟩
  have hd := (h.2.add he).sub (energy_asymptotic hRH 2 le_rfl)
  rw [add_zero, sub_self] at hd
  exact hd.congr' (Eventually.of_forall fun T => by dsimp only; ring)

end StrictPCE.Poisson
end
end

-- PrimeError.TauberianKernel
section
noncomputable section

open MeasureTheory Filter Topology Set

namespace StrictPCE.Tauberian

def k (c t : ℝ) := c / (c^2+t^2)

def y (t : ℝ) := 1 / (4+t^2)

def I : Set ℝ := Icc 0 1

def liftTest (f : ℝ → ℝ) (t : ℝ) := y t * f (y t)

def reference (f : ℝ → ℝ) := ∫ t in Ioi (0:ℝ), liftTest f t

lemma y_pos (t : ℝ) : 0 < y t := by unfold y; positivity

lemma y_mem (t : ℝ) : y t ∈ I := by
  refine ⟨(y_pos _).le,?_⟩
  rw [y,div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg t]

lemma y_continuous : Continuous y :=
  continuous_const.div (continuous_const.add (continuous_id.pow 2))
    (fun t => by change (4:ℝ)+t^2 ≠ 0; positivity)

lemma kernel_scale {c : ℝ} (hc : 0 < c) (t : ℝ) :
    k c t = c⁻¹ * (1 + (c⁻¹ * t)^2)⁻¹ := by
  unfold k
  field_simp

lemma kernel_integrable {c : ℝ} (hc : 0 < c) :
    IntegrableOn (k c) (Ioi (0:ℝ)) := by
  have h := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  have he : k c = fun t => c⁻¹ * (1 + (c⁻¹ * t)^2)⁻¹ := funext (kernel_scale hc)
  rw [he]
  exact (h.const_mul _).integrableOn

lemma kernel_integral {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0:ℝ), k c t = Real.pi / 2 := by
  have he : k c = fun t => c⁻¹ * (1 + (c⁻¹ * t)^2)⁻¹ := funext (kernel_scale hc)
  rw [he,integral_const_mul,← smul_eq_mul,
    integral_comp_mul_left_Ioi' (fun t : ℝ => (1 + t^2)⁻¹) 0 (inv_pos.mpr hc),
    mul_zero,integral_Ioi_inv_one_add_sq,Real.arctan_zero,sub_zero]

lemma y_kernel (t : ℝ) : y t = (1/2) * k 2 t := by
  unfold y k
  ring

lemma y_integrable : IntegrableOn y (Ioi (0:ℝ)) := by
  rw [show y = fun t => (1/2) * k 2 t from funext y_kernel]
  exact (kernel_integrable (by norm_num : (0:ℝ) < 2)).const_mul _

lemma y_integral : ∫ t in Ioi (0:ℝ), y t = Real.pi / 4 := by
  rw [show y = fun t => (1/2) * k 2 t from funext y_kernel,
    integral_const_mul,kernel_integral (by norm_num : (0:ℝ)<2)]
  ring

lemma lift_continuous {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    Continuous (liftTest f) :=
  y_continuous.mul (hf.comp_continuous y_continuous y_mem)

lemma lift_bound {f : ℝ → ℝ} {M : ℝ} (hf : ∀ x ∈ I, |f x| ≤ M) (t : ℝ) :
    ‖liftTest f t‖ ≤ y t * M := by
  rw [Real.norm_eq_abs,liftTest,abs_mul,abs_of_pos (y_pos t)]
  exact mul_le_mul_of_nonneg_left (hf _ (y_mem t)) (y_pos t).le

lemma test_integrable {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    IntegrableOn (liftTest f) (Ioi (0:ℝ)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply (y_integrable.mul_const M).mono' (lift_continuous hf).aestronglyMeasurable
  exact Eventually.of_forall (lift_bound (fun x hx => by simpa using hM x hx))

lemma reference_bound {f : ℝ → ℝ} {M : ℝ} (hf : ContinuousOn f I)
    (hM : ∀ x ∈ I, |f x| ≤ M) : |reference f| ≤ (Real.pi/4) * M := by
  rw [reference,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (test_integrable hf).norm (y_integrable.mul_const M)
    (lift_bound hM)).trans_eq ?_
  rw [integral_mul_const,y_integral]

lemma reference_add {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    reference (fun x => f x + g x) = reference f + reference g := by
  have he : liftTest (fun x => f x + g x) = fun t => liftTest f t + liftTest g t :=
    funext fun _ => mul_add _ _ _
  rw [reference,he,integral_add (test_integrable hf) (test_integrable hg)]
  rfl

lemma reference_sub {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    reference (fun x => f x - g x) = reference f - reference g := by
  have he : liftTest (fun x => f x - g x) = fun t => liftTest f t - liftTest g t :=
    funext fun _ => mul_sub _ _ _
  rw [reference,he,integral_sub (test_integrable hf) (test_integrable hg)]
  rfl

lemma reference_mul (f : ℝ → ℝ) (a : ℝ) :
    reference (fun x => a * f x) = a * reference f := by
  have he : liftTest (fun x => a * f x) = fun t => a * liftTest f t :=
    funext fun _ => mul_left_comm _ _ _
  rw [reference,he,integral_const_mul,reference]

def resolvent (n : ℕ) (a x : ℝ) := x ^ n / (1+a*x)

lemma resolvent_continuous (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (resolvent n a) I := by
  apply (continuousOn_id.pow n).div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
  intro x hx
  have hx' := hx.1
  change 1+a*x ≠ 0
  positivity

lemma resolvent_base {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    liftTest (resolvent 0 a) t =
      (Real.sqrt (4+a))⁻¹ * k (Real.sqrt (4+a)) t := by
  have hp : 0 < Real.sqrt (4+a) := by positivity
  rw [liftTest,resolvent,k,Real.sq_sqrt (by positivity),pow_zero,y]
  field_simp
  ring

end StrictPCE.Tauberian
end
end

-- PrimeError.TauberianMoments
section
noncomputable section

open MeasureTheory Filter Topology Set

namespace StrictPCE.Tauberian

structure CauchySamples where
  m : ℝ → ℕ → ℝ
  t : ℝ → ℕ → ℝ
  B : ℝ → ℝ
  Q : ℝ
  mass_nonneg : ∀ T j, 0 ≤ m T j
  time_nonneg : ∀ T j, 0 ≤ t T j
  nonneg : ∀ᶠ T in atTop, 0 ≤ B T
  upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, B T ≤ Q+ε
  summable : ∀ c : ℝ, 2 ≤ c → ∀ᶠ T in atTop, Summable (fun j => m T j * k c (t T j))
  kernel : ∀ c : ℝ, 2 ≤ c → Tendsto
    (fun T => (∑' j, m T j * k c (t T j)) - B T) atTop (𝓝 0)

namespace CauchySamples

variable (s : CauchySamples)

def sample (f : ℝ → ℝ) (T : ℝ) := ∑' j, s.m T j * liftTest f (s.t T j)

def scale (T : ℝ) := (2 / Real.pi) * s.B T

def discrepancy (f : ℝ → ℝ) (T : ℝ) := s.sample f T - s.scale T * reference f

def Good (f : ℝ → ℝ) : Prop :=
  ContinuousOn f I ∧ Tendsto (s.discrepancy f) atTop (𝓝 0)

lemma Q_nonneg : 0 ≤ s.Q := by
  by_contra! h
  obtain ⟨T,h₁,h₂⟩ := (s.nonneg.and (s.upper (-s.Q/2) (by linarith))).exists
  linarith

lemma compact_sum : ∀ᶠ T in atTop, Summable (fun j => s.m T j * y (s.t T j)) := by
  filter_upwards [s.summable 2 le_rfl] with T h
  simpa only [y_kernel,mul_left_comm _ ((1:ℝ)/2)] using h.mul_left ((1:ℝ)/2)

lemma sample_summable {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    ∀ᶠ T in atTop, Summable (fun j => s.m T j * liftTest f (s.t T j)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  filter_upwards [s.compact_sum] with T h
  refine Summable.of_norm_bounded (h.mul_right M) fun j => ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (s.mass_nonneg T j),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (lift_bound (fun x hx => by simpa using hM x hx) _) (s.mass_nonneg _ _)

lemma sample_add {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    ∀ᶠ T in atTop, s.sample (fun x => f x + g x) T = s.sample f T + s.sample g T := by
  filter_upwards [s.sample_summable hf,s.sample_summable hg] with T h₁ h₂
  unfold sample
  rw [← h₁.tsum_add h₂]
  exact tsum_congr fun j => by simp only [liftTest,mul_add]

lemma sample_sub {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    ∀ᶠ T in atTop, s.sample (fun x => f x - g x) T = s.sample f T - s.sample g T := by
  filter_upwards [s.sample_summable hf,s.sample_summable hg] with T h₁ h₂
  unfold sample
  rw [← h₁.tsum_sub h₂]
  exact tsum_congr fun j => by simp only [liftTest,mul_sub]

lemma sample_mul (f : ℝ → ℝ) (a T : ℝ) :
    s.sample (fun x => a * f x) T = a * s.sample f T := by
  rw [sample,sample,← tsum_mul_left]
  exact tsum_congr fun j => by unfold liftTest; ring

lemma disc_sub {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    ∀ᶠ T in atTop, s.discrepancy (fun x => f x - g x) T =
      s.discrepancy f T - s.discrepancy g T := by
  filter_upwards [s.sample_sub hf hg] with T h
  simp only [discrepancy,h,reference_sub hf hg]
  ring

lemma disc_add {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    ∀ᶠ T in atTop, s.discrepancy (fun x => f x + g x) T =
      s.discrepancy f T + s.discrepancy g T := by
  filter_upwards [s.sample_add hf hg] with T h
  simp only [discrepancy,h,reference_add hf hg]
  ring

lemma compact_bound :
    ∀ᶠ T in atTop, (∑' j, s.m T j * y (s.t T j)) ≤ (s.Q + 2)/2 := by
  filter_upwards [s.upper 1 zero_lt_one, (s.kernel 2 le_rfl).eventually
    (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with T hu hk
  have he : (∑' j, s.m T j * y (s.t T j)) =
      (1/2) * ∑' j, s.m T j * k 2 (s.t T j) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by rw [y_kernel]; ring
  rw [he]
  change (∑' j, s.m T j * k 2 (s.t T j)) - s.B T < 1 at hk
  linarith

lemma disc_bound {f : ℝ → ℝ} (hf : ContinuousOn f I) {M : ℝ} (hm : 0 ≤ M)
    (hM : ∀ x ∈ I, |f x| ≤ M) :
    ∀ᶠ T in atTop, |s.discrepancy f T| ≤ (s.Q + 2) * M := by
  filter_upwards [s.compact_sum,s.compact_bound,s.sample_summable hf,s.nonneg,
    s.upper 1 zero_lt_one] with T hs hh ht hb hu
  have hs' : |s.sample f T| ≤ (s.Q+2)/2 * M := by
    rw [sample,← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm ht.norm).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh hm)
    rw [← tsum_mul_right]
    apply ht.norm.tsum_le_tsum _ (hs.mul_right M)
    intro j
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (s.mass_nonneg T j),mul_assoc]
    exact mul_le_mul_of_nonneg_left (lift_bound hM _) (s.mass_nonneg _ _)
  have hc : 0 ≤ s.scale T := by unfold scale; positivity
  have hr : |s.scale T * reference f| ≤ s.B T/2 * M := by
    rw [abs_mul,abs_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left (reference_bound hf hM) hc).trans_eq ?_
    have hp := Real.pi_pos
    unfold scale
    field_simp
    ring
  rw [discrepancy]
  exact (abs_sub _ _).trans (by linarith only [hs',hr,mul_le_mul_of_nonneg_right hu hm,hm])

lemma approximated {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ g, s.Good g ∧ ∀ x ∈ I, |f x - g x| ≤ ε) :
    s.Good f := by
  refine ⟨hf,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hq : 0 < s.Q + 2 := by linarith only [s.Q_nonneg]
  let δ := (ε/2)/(s.Q + 2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨g,⟨hg,ht⟩,hu⟩ := ha δ hδ
  have hb := s.disc_bound (f := fun x => f x - g x) (hf.sub hg) hδ.le hu
  filter_upwards [hb,s.disc_sub hf hg,Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)]
    with T he hd ht'
  rw [Real.dist_eq,sub_zero] at ht' ⊢
  rw [hd,show (s.Q+2)*δ = ε/2 by unfold δ; field_simp] at he
  have hi := abs_sub_le (s.discrepancy f T) (s.discrepancy g T) 0
  rw [sub_zero,sub_zero] at hi
  linarith

lemma Good.add {s : CauchySamples} {f g : ℝ → ℝ} (hf : s.Good f) (hg : s.Good g) :
    s.Good (fun x => f x + g x) := by
  have h := hf.2.add hg.2
  rw [add_zero] at h
  exact ⟨hf.1.add hg.1,h.congr' ((s.disc_add hf.1 hg.1).mono fun _ h => h.symm)⟩

lemma Good.sub {s : CauchySamples} {f g : ℝ → ℝ} (hf : s.Good f) (hg : s.Good g) :
    s.Good (fun x => f x - g x) := by
  have h := hf.2.sub hg.2
  rw [sub_zero] at h
  exact ⟨hf.1.sub hg.1,h.congr' ((s.disc_sub hf.1 hg.1).mono fun _ h => h.symm)⟩

lemma Good.mul {s : CauchySamples} {f : ℝ → ℝ} (hf : s.Good f) (a : ℝ) :
    s.Good (fun x => a * f x) := by
  have h := hf.2.const_mul a
  rw [mul_zero] at h
  refine ⟨continuousOn_const.mul hf.1,h.congr' (Eventually.of_forall fun T => ?_)⟩
  simp only [discrepancy,sample_mul,reference_mul]
  ring

lemma resolvent_zero {a : ℝ} (ha : 0 ≤ a) : s.Good (resolvent 0 a) := by
  have hp : 2 ≤ Real.sqrt (4+a) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hc : 0 < Real.sqrt (4+a) := by linarith
  have h := (s.kernel _ hp).const_mul (Real.sqrt (4+a))⁻¹
  rw [mul_zero] at h
  refine ⟨resolvent_continuous _ ha,h.congr' (Eventually.of_forall fun T => ?_)⟩
  have he : liftTest (resolvent 0 a) =
      fun t => (Real.sqrt (4+a))⁻¹ * k (Real.sqrt (4+a)) t := funext (resolvent_base ha)
  have hj : s.sample (resolvent 0 a) T =
      (Real.sqrt (4+a))⁻¹ * ∑' j, s.m T j * k (Real.sqrt (4+a)) (s.t T j) := by
    rw [sample,he,← tsum_mul_left]
    exact tsum_congr fun j => by ring
  rw [discrepancy,hj,reference,he,integral_const_mul,kernel_integral hc,scale]
  have hp := Real.pi_pos
  field_simp

lemma Good.congr {s : CauchySamples} {f g : ℝ → ℝ} (hf : s.Good f) (he : EqOn g f I) :
    s.Good g := by
  have h : liftTest g = liftTest f := by
    funext t
    rw [liftTest,liftTest,he (y_mem t)]
  refine ⟨hf.1.congr he,hf.2.congr' (Eventually.of_forall fun T => ?_)⟩
  simp only [discrepancy,sample,reference,h]

theorem resolvent_good (n : ℕ) : ∀ a : ℝ, 0 ≤ a → s.Good (resolvent n a) := by
  induction n with
  | zero => exact fun _ ha => s.resolvent_zero ha
  | succ n ih =>
    have hpos (a : ℝ) (ha : 0 < a) : s.Good (resolvent (n+1) a) := by
      apply (((ih 0 le_rfl).sub (ih a ha.le)).mul a⁻¹).congr
      intro x hx
      have hx' := hx.1
      have hd : 0 < 1+a*x := by positivity
      simp only [resolvent,zero_mul,add_zero,div_one,pow_succ]
      field_simp
      ring
    intro a ha
    rcases ha.eq_or_lt with h | h
    · subst a
      refine s.approximated (resolvent_continuous _ le_rfl) ?_
      intro ε hε
      refine ⟨resolvent (n+1) ε,hpos ε hε,fun x hx => ?_⟩
      have hx' := hx.1
      have hd : 0 < 1+ε*x := by positivity
      have he : resolvent (n+1) 0 x - resolvent (n+1) ε x =
          ε*x^(n+2)/(1+ε*x) := by
        simp only [resolvent,zero_mul,add_zero,div_one]
        field_simp
        ring
      rw [he,abs_of_nonneg (by positivity),div_le_iff₀ hd]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_one₀ hx.1 hx.2).trans (le_add_of_nonneg_right (by positivity))) hε.le
    · exact hpos a h

theorem power_good (n : ℕ) : s.Good (fun x => x^n) := by
  exact (s.resolvent_good n 0 le_rfl).congr (fun x _ => by simp [resolvent])

theorem polynomial_good (p : Polynomial ℝ) : s.Good (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial] using (s.power_good n).mul a

theorem continuous_test {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    Tendsto (s.discrepancy f) atTop (𝓝 0) := by
  apply (show s.Good f from s.approximated hf ?_).2
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf ε hε
  exact ⟨fun x => p.eval x,s.polynomial_good p,fun x hx => by
    rw [abs_sub_comm]; exact (hp x hx).le⟩

end CauchySamples

end StrictPCE.Tauberian
end
end

-- PrimeError.PoissonTauberian
section
noncomputable section

open MeasureTheory Filter Topology Set

namespace StrictPCE.Tauberian

def cap (r x : ℝ) :=
  min 1 (max 0 ((x-y r) / (1/5-y r))) / max x (y r)

lemma cap_continuous (r : ℝ) : Continuous (cap r) := by
  have he : Continuous (fun x : ℝ => min 1 (max 0 ((x-y r) / (1/5-y r)))) :=
    continuous_const.min (continuous_const.max
      ((continuous_id.sub continuous_const).div_const _))
  exact he.div (continuous_id.max continuous_const)
    (fun _ => ne_of_gt ((y_pos r).trans_le (le_max_right _ _)))

lemma cap_bounds (r t : ℝ) : 0 ≤ liftTest (cap r) t ∧ liftTest (cap r) t ≤ 1 := by
  have h : 0 < max (y t) (y r) := (y_pos r).trans_le (le_max_right _ _)
  rw [liftTest,cap,← mul_div_assoc]
  constructor
  · exact div_nonneg (mul_nonneg (y_pos t).le
      (le_min zero_le_one (le_max_left _ _))) h.le
  · rw [div_le_iff₀ h,one_mul]
    exact (mul_le_of_le_one_right (y_pos t).le (min_le_left _ _)).trans (le_max_left _ _)

lemma y_lt_threshold {r : ℝ} (hr : 1 < r) : y r < 1/5 := by
  rw [y]
  exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)

lemma cap_one {r t : ℝ} (hr : 1 < r) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    liftTest (cap r) t = 1 := by
  have hy : 1/5 ≤ y t := by
    unfold y
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hb := y_lt_threshold hr
  have he : 1 ≤ (y t - y r) / (1/5 - y r) :=
    (one_le_div (sub_pos.mpr hb)).mpr (by linarith only [hy])
  rw [liftTest,cap,min_eq_left (he.trans (le_max_right _ _)),max_eq_left (hb.le.trans hy)]
  exact mul_one_div_cancel (y_pos t).ne'

lemma cap_zero {r t : ℝ} (hr : 1 < r) (ht : r ≤ t) :
    liftTest (cap r) t = 0 := by
  have hy : y t ≤ y r := by
    unfold y
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have he : (y t - y r) / (1/5 - y r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_nonneg.mpr (y_lt_threshold hr).le)
  simp only [liftTest,cap,max_eq_left he,min_eq_right zero_le_one,zero_div,mul_zero]

lemma reference_cap {r : ℝ} (hr : 1 < r) : reference (cap r) ≤ r := by
  have hr0 : (0:ℝ) ≤ r := by linarith
  have hz : ∀ t, t ∉ Iic r → liftTest (cap r) t = 0 :=
    fun t ht => cap_zero hr (lt_of_not_ge ht).le
  have hf : IntegrableOn (liftTest (cap r)) (Ioc (0:ℝ) r) :=
    ((lift_continuous (cap_continuous r).continuousOn).intervalIntegrable _ _).1
  have hi : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 r := intervalIntegrable_const
  have he : Iic r ∩ Ioi (0:ℝ) = Ioc (0:ℝ) r := by
    ext t
    simp only [mem_inter_iff,mem_Iic,mem_Ioi,mem_Ioc,and_comm]
  rw [reference,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    Measure.restrict_restrict measurableSet_Iic,he]
  refine (setIntegral_mono_on hf hi.1 measurableSet_Ioc (fun t _ => (cap_bounds r t).2)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hr0,sub_zero,mul_one]

lemma CauchySamples.finite_le_cap (s : CauchySamples) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ T in atTop, ∀ S : Finset ℕ, (∀ j ∈ S, s.t T j ≤ 1) →
      (∑ j ∈ S, s.m T j) ≤ s.sample (cap r) T := by
  filter_upwards [s.sample_summable (cap_continuous r).continuousOn] with T h S ht
  apply le_trans _ (h.sum_le_tsum S fun j _ =>
    mul_nonneg (s.mass_nonneg T j) (cap_bounds r _).1)
  exact le_of_eq (Finset.sum_congr rfl fun j hj => by
    rw [cap_one hr (s.time_nonneg _ _) (ht _ hj),mul_one])

lemma choose_margin (Q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ + (2/Real.pi) * (Q+δ) * (1+δ) < (2/Real.pi)*Q + ε := by
  have hh : ContinuousAt (fun u : ℝ => u + (2/Real.pi)*(Q+u)*(1+u)) 0 :=
    continuousAt_id.add ((continuousAt_const.mul
      (continuousAt_const.add continuousAt_id)).mul (continuousAt_const.add continuousAt_id))
  have he : Tendsto (fun u : ℝ => u + (2/Real.pi)*(Q+u)*(1+u)) (𝓝[>] 0)
      (𝓝 ((2/Real.pi)*Q)) := by
    simpa only [ContinuousWithinAt,add_zero,zero_add,mul_one] using
      hh.continuousWithinAt (s := Ioi 0)
  have hz : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  exact (hz.and
    (he.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε)))).exists

theorem CauchySamples.sharp (s : CauchySamples) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ S : Finset ℕ, (∀ j ∈ S, s.t T j ≤ 1) →
      (∑ j ∈ S, s.m T j) ≤ (2/Real.pi)*s.Q + ε := by
  obtain ⟨δ,hδ,hgap⟩ := choose_margin s.Q hε
  have hr : (1:ℝ) < 1+δ := by linarith
  have ht := s.continuous_test (cap_continuous (1+δ)).continuousOn
  filter_upwards [s.finite_le_cap hr,ht.eventually (Iio_mem_nhds hδ),
    s.nonneg,s.upper δ hδ] with T hd he hb hu S hS
  have hs : 0 ≤ s.scale T := by unfold scale; positivity
  change s.sample _ T - s.scale T * reference _ < δ at he
  apply (hd S hS).trans
  apply le_trans _ hgap.le
  have h₁ := mul_le_mul_of_nonneg_left (reference_cap hr) hs
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 2/Real.pi)) (by linarith : 0 ≤ 1+δ)
  unfold scale at h₁ he
  linarith only [h₁,h₂,he]

theorem sharp (m t : ℝ → ℕ → ℝ) (B : ℝ → ℝ) (Q : ℝ)
    (hm : ∀ T j, 0 ≤ m T j) (ht : ∀ T j, 0 ≤ t T j)
    (hb : ∀ᶠ T in atTop, 0 ≤ B T)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, B T ≤ Q+ε)
    (hs : ∀ c : ℝ, 2 ≤ c → ∀ᶠ T in atTop, Summable (fun j => m T j * k c (t T j)))
    (hk : ∀ c : ℝ, 2 ≤ c → Tendsto
      (fun T => (∑' j, m T j * k c (t T j)) - B T) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ s : Finset ℕ, (∀ j ∈ s, t T j ≤ 1) →
      (∑ j ∈ s, m T j) ≤ (2/Real.pi)*Q + ε :=
  CauchySamples.sharp ⟨m,t,B,Q,hm,ht,hb,hu,hs,hk⟩

end StrictPCE.Tauberian
end
end

-- integration.SharpMoment
section
noncomputable section

open Real Filter Finset

open scoped Topology

namespace StrictPCE.Coefficient.Rectangle

open StrictPCE.Mellin StrictPCE.Poisson

theorem cutoff_mass (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (∑ j ∈ range (xiCount T), mass xiOrdinate T j) ≤
      (2/Real.pi)*Q + ε := by
  have h := Tauberian.sharp (mass xiOrdinate) (location xiOrdinate) (energy 2) Q
    (mass_nonneg _) (fun T j => div_nonneg (xiOrdinate_pos j).le (abs_nonneg T))
    (energy_nonneg hRH) (level_upper (energy_asymptotic hRH 2 le_rfl))
    (fun c hc => (sample_at_fixed_scale hRH c hc).1)
    (fun c hc => (sample_at_fixed_scale hRH c hc).2) ε hε
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with T ht hT
  apply ht
  intro j hj
  rw [location,abs_of_pos hT]
  exact (div_le_one hT).mpr ((xiOrdinate_counts _ _).mp (mem_range.mp hj))

lemma weighted_mass {T : ℝ} (hT : 1 < T) {w : ℕ → ℝ} (hw : Weights (xiCount T) w) :
    (4/(T * log T)) * (∑ j ∈ range (xiCount T), w j * ‖test xiOrdinate T j‖^2) ≤
      ∑ j ∈ range (xiCount T), mass xiOrdinate T j := by
  have hl := log_pos hT
  have ht := zero_lt_one.trans hT
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mass, ite_eq_left hT]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sq_nonneg _) (hw j (mem_range.mp hj)).2) (by positivity)

lemma normalize_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (2/Real.pi) * Q + ε/Real.pi <
      (4/(T * log T)) * ((Q+ε) * (xiCount T : ℝ)) := by
  have h := (xiCount_limit.const_mul (4*(Q+ε)))
  have he : (2/Real.pi)*Q + ε/Real.pi < 4*(Q+ε)*(1/(2*Real.pi)) := by
    field_simp
    linarith
  filter_upwards [h.eventually (Ioi_mem_nhds he)] with T ht
  change _ < 4*(Q+ε)*((xiCount T : ℝ)/(T*log T)) at ht
  exact ht.trans_eq (by ring)

theorem sharp_second_moment (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ w, Weights (xiCount T) w →
      meanSq (xiCount T) w (test xiOrdinate T) ≤ Q + ε := by
  filter_upwards [eventually_gt_atTop (1:ℝ), counts, normalize_bound ε hε,
    cutoff_mass hRH (ε/Real.pi) (by positivity)] with T hT hn h hs w hw
  have ht := zero_lt_one.trans hT
  have hl := log_pos hT
  have hN : 0 < (xiCount T : ℝ) := lt_of_lt_of_le (by positivity) hn
  rw [meanSq, div_le_iff₀ hN]
  exact le_of_mul_le_mul_left (((weighted_mass hT hw).trans hs).trans h.le)
    (by positivity : 0 < 4/(T * log T))

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.MellinReduction
section
noncomputable section

open Real Filter Asymptotics

open scoped Topology

namespace StrictPCE.Mellin

def SharpEstimate (S : ℝ → ℝ) : Prop :=
  (fun x => psiErr x + √x * S x) =O[atTop] piScale

def primeWave (S : ℝ → ℝ) (x : ℝ) : ℝ := √x * S x / log x

variable {S : ℝ → ℝ}

theorem SharpEstimate.prime (hs : SharpEstimate S) (hp : psiErr =O[atTop] psiScale) :
    (fun x => piErr x + primeWave S x) =O[atTop] sqrt := by
  unfold SharpEstimate at hs
  have hdiv : (fun x => (psiErr x + √x * S x) / log x) =O[atTop] sqrt :=
    (hs.mul (isBigO_refl (fun x => (log x)⁻¹) atTop)).congr'
      (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm) (div_log_eventually sqrt)
  apply ((psi_remainder hp).add hdiv).congr' _ .rfl
  exact Eventually.of_forall fun x => by unfold primeWave; ring

theorem SharpEstimate.normalized (hs : SharpEstimate S) (hp : psiErr =O[atTop] psiScale) :
    Tendsto (fun x => normPi x + 8 * Real.pi / (log x)^2 * S x) atTop (𝓝 0) := by
  have hv := ((hs.prime hp).trans_isLittleO sqrt_littleO_piScale).const_mul_left (8 * Real.pi)
  apply hv.tendsto_div_nhds_zero.congr'
  filter_upwards [sqrt_eventually, log_eventually] with x ht hl
  have ht0 := zero_lt_one.trans_le ht
  have hl0 := zero_lt_one.trans_le hl
  unfold normPi primeWave piScale
  field_simp

end StrictPCE.Mellin
end
end

-- PrimeError.Baseline
section
noncomputable section

open Real Filter Asymptotics

open scoped Topology

namespace StrictPCE

def SchoenfeldPsi : Prop :=
  (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
  ∀ x : ℝ, (73.2 : ℝ) ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)

theorem right_half_plane (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs₁ hz
  refine hs.ne' (hRH s hz ?_ hs₁)
  rintro ⟨n, hn⟩
  rw [hn] at hs
  norm_num [Complex.mul_re] at hs
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma schoenfeld_psi (hs : SchoenfeldPsi) (hRH : RiemannHypothesis) :
    ∀ᶠ x : ℝ in atTop, |psiErr x| ≤ psiScale x / (8 * Real.pi) := by
  filter_upwards [eventually_ge_atTop 73.2] with x hx
  have rng : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp [Nat.succ_le_iff]
  simpa only [psiErr, psiScale, Chebyshev.psi, rng] using hs (right_half_plane hRH) x hx

lemma schoenfeld_psi_bigO (hs : SchoenfeldPsi) (hRH : RiemannHypothesis) :
    psiErr =O[atTop] psiScale := by
  apply IsBigO.of_bound (1 / (8 * Real.pi))
  filter_upwards [schoenfeld_psi hs hRH] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ psiScale x by
    unfold psiScale
    positivity)]
  exact hx.trans_eq (by ring)

end StrictPCE
end
end

-- integration.SignedTransfer
section
noncomputable section

open Real Filter Asymptotics

open scoped Topology

namespace StrictPCE.Mellin

theorem sharpEstimate (hRH : RiemannHypothesis) : SharpEstimate actual :=
  actual_error hRH

theorem actual_psi (hRH : RiemannHypothesis) : psiErr =O[atTop] psiScale :=
  schoenfeld_psi_bigO Conjectures.Goldbach.RhSchoenfeldPsi hRH

theorem actual_normalized (hRH : RiemannHypothesis) :
    Tendsto (fun x => normPi x + 8 * Real.pi / (log x)^2 * actual x) atTop (𝓝 0) :=
  (sharpEstimate hRH).normalized (actual_psi hRH)

theorem actual_shifted (hRH : RiemannHypothesis) (c : ℝ) :
    Tendsto (fun x => normShift c x + 8 * Real.pi / (log x)^2 * actual x) atTop (𝓝 0) := by
  have hc := ((const_bigO_sqrt c).trans_isLittleO sqrt_littleO_piScale).const_mul_left
    (8 * Real.pi)
  have he := (actual_normalized hRH).sub hc.tendsto_div_nhds_zero
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards with x
  unfold normShift normPi piErr
  ring

theorem sineEstimate_of_enumeration (hRH : RiemannHypothesis) (c : ℝ)
    (γ : ℕ → ℝ) (N : ℝ → ℕ)
    (he : ∀ᶠ x : ℝ in atTop, actual x = 2 * Coefficient.sineSum γ N x) :
    Coefficient.SineEstimate γ N (normShift c) := by
  apply (actual_shifted hRH c).congr'
  filter_upwards [he] with x hx
  rw [hx, Coefficient.scale]
  ring

end StrictPCE.Mellin
end
end

-- integration.PrimeCriteria
section
noncomputable section

open Real Filter Asymptotics

open scoped Topology

namespace StrictPCE.Mellin

open StrictPCE.Coefficient

theorem actual_eq (x : ℝ) :
    actual x = 2 * Coefficient.sineSum xiOrdinate xiCount x :=
  xi_sine_sum (√x) (log x)

theorem xi_estimate (hRH : RiemannHypothesis) (c : ℝ) :
    SineEstimate xiOrdinate xiCount (normShift c) :=
  sineEstimate_of_enumeration hRH c xiOrdinate xiCount (.of_forall actual_eq)

theorem xi_integral (hRH : RiemannHypothesis) (c : ℝ) :
    IntegralEstimate xiOrdinate xiCount (normShift c) :=
  integralEstimate_of_sine xiOrdinate xiCount xiOrdinate_counts xiCount_bound (xi_estimate hRH c)

end StrictPCE.Mellin

namespace StrictPCE.OneSided

open StrictPCE.Mellin

variable {w g W : ℝ → ℝ} {C : ℝ}

end StrictPCE.OneSided
end
end

-- integration.CoefficientBound
section
noncomputable section

open Real Set MeasureTheory Filter

open scoped Topology

namespace StrictPCE.Coefficient

open StrictPCE.Mellin

def actualDeficit (δ : ℝ) : ℝ := fixedDeficit xiOrdinate xiCount δ

theorem prime_rows (hRH : RiemannHypothesis) (c : ℝ)
    {B : ℕ} (hB : 0 < B) {g : ℕ → ℝ} (hpos : ∀ j < B, 0 ≤ g j)
    (hr : OnRows B g actualDeficit) :
    limsup (fun x => |normShift c x|) atTop ≤ 1 - ∑ j ∈ Finset.range B, weight B j * g j :=
  fatou_bound xiOrdinate xiCount xiOrdinate_counts.monotone
    (xi_integral hRH c) hB hpos hr

theorem eventual_prime_of_limsup (hRH : RiemannHypothesis) {c K : ℝ}
    (h : limsup (fun x => |normShift c x|) atTop < K) :
    ∀ᶠ x in atTop, |primeCount x - (liFromTwo x + c)| <
      (K / (8 * Real.pi)) * √x * log x := by
  have hb := abs_bounded xiOrdinate xiCount xiOrdinate_counts.monotone (xi_integral hRH c)
  filter_upwards [eventually_lt_of_limsup_lt h hb, piScale_pos] with x hx hp
  rw [normShift, abs_div, abs_of_pos hp, abs_mul, abs_of_pos (by positivity : 0 < 8*Real.pi),
    div_lt_iff₀ hp] at hx
  rw [mul_assoc, div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 8*Real.pi), mul_comm _ (8*Real.pi)]
  exact hx

namespace Grid12000

end Grid12000

end StrictPCE.Coefficient
end
end

-- integration.MomentInputs
section
noncomputable section

open Real MeasureTheory Set Filter Asymptotics

open scoped Topology

namespace StrictPCE.Coefficient

open StrictPCE.Mellin

def leadingCoefficient (c : ℝ) : ℝ :=
  max (limsup (fun x => |normShift c x|) atTop)
    (limsup (fun x => |normPsi x|) atTop)

theorem xi_psi_estimate (hRH : RiemannHypothesis) :
    SineEstimate xiOrdinate xiCount normPsi := by
  have hp := xi_estimate hRH 0
  rw [normShift_zero] at hp
  unfold SineEstimate at hp ⊢
  have h := IsBigO.trans_tendsto (normPi_sub_normPsi (actual_psi hRH))
    tendsto_log_atTop.inv_tendsto_atTop
  have he := hp.sub h
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards with x
  ring

theorem xi_psi_integral (hRH : RiemannHypothesis) :
    IntegralEstimate xiOrdinate xiCount normPsi :=
  integralEstimate_of_sine xiOrdinate xiCount xiOrdinate_counts xiCount_bound
    (xi_psi_estimate hRH)

theorem leading_rows (hRH : RiemannHypothesis) (c : ℝ)
    {B : ℕ} (hB : 0 < B) {g : ℕ → ℝ} (hpos : ∀ j < B, 0 ≤ g j)
    (hr : OnRows B g actualDeficit) :
    leadingCoefficient c ≤ 1 - ∑ j ∈ Finset.range B, weight B j * g j :=
  max_le (prime_rows hRH c hB hpos hr)
    (fatou_bound xiOrdinate xiCount xiOrdinate_counts.monotone
      (xi_psi_integral hRH) hB hpos hr)

theorem eventual_psi_of_limsup (hRH : RiemannHypothesis) {K : ℝ}
    (h : limsup (fun x => |normPsi x|) atTop < K) :
    ∀ᶠ x in atTop, |psiErr x| < (K / (8 * Real.pi)) * √x * (log x)^2 := by
  have hb := abs_bounded xiOrdinate xiCount xiOrdinate_counts.monotone (xi_psi_integral hRH)
  filter_upwards [eventually_lt_of_limsup_lt h hb, sqrt_eventually, log_eventually] with x hx hs hl
  have hs' := zero_lt_one.trans_le hs
  have hl' := zero_lt_one.trans_le hl
  have hp : 0 < psiScale x := by unfold psiScale; positivity
  rw [normPsi, abs_div, abs_of_pos hp, abs_mul, abs_of_pos (by positivity : 0 < 8*Real.pi),
    div_lt_iff₀ hp] at hx
  rw [mul_assoc, div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 8*Real.pi),
    mul_comm _ (8*Real.pi)]
  exact hx

theorem eventual_both_of_leading (hRH : RiemannHypothesis) {c K : ℝ}
    (h : leadingCoefficient c < K) :
    ∀ᶠ x in atTop, |primeCount x - (liFromTwo x + c)| <
      (K / (8 * Real.pi)) * √x * log x ∧
      |psiErr x| < (K / (8 * Real.pi)) * √x * (log x)^2 :=
  (eventual_prime_of_limsup hRH (max_lt_iff.mp h).1).and
    (eventual_psi_of_limsup hRH (max_lt_iff.mp h).2)

theorem leading_one_row (hRH : RiemannHypothesis) (c : ℝ)
    {B d : ℕ} (hd : d < B) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ᵐ δ ∂volume.restrict (Ioo (point B d) (point B (d+1))),
      g ≤ actualDeficit δ) :
    leadingCoefficient c ≤ 1 - weight B d * g := by
  let a := fun j => if j = d then g else 0
  have hn (j : ℕ) (_ : j < B) : 0 ≤ a j := by
    unfold a
    split
    · exact hg
    · exact le_rfl
  have ha : OnRows B a actualDeficit := by
    intro j _
    by_cases he : j = d
    · subst j
      simpa [a] using h
    · simp only [a, ite_eq_right he]
      exact Eventually.of_forall fun δ => (fixedDeficit_mem xiOrdinate xiCount δ).1
  have hr := leading_rows hRH c (Nat.zero_lt_of_lt hd) hn ha
  simpa [a, mul_ite, hd] using hr

namespace Grid12000

end Grid12000

end StrictPCE.Coefficient
end
end

-- integration.Separation
section
noncomputable section

open Real Filter MeasureTheory Set Asymptotics

namespace StrictPCE.Coefficient.Rectangle

open StrictPCE.Mellin

def margin (T δ : ℝ) (w : ℕ → ℝ) : ℝ :=
  -meanRe (xiCount T) w (test xiOrdinate T) -
    translate (xiCount T) (unitPhase xiOrdinate δ T) w (test xiOrdinate T)

def FirstMoments (δ A U : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∃ w : ℕ → ℝ, Weights (xiCount T) w ∧
    meanRe (xiCount T) w (test xiOrdinate T) ≤ -A + ε ∧
    translate (xiCount T) (unitPhase xiOrdinate δ T) w (test xiOrdinate T) ≤ U + ε

end StrictPCE.Coefficient.Rectangle
end
end

-- integration.FirstPair
section
noncomputable section

open Real Filter MeasureTheory Set

open scoped Topology

namespace StrictPCE.Coefficient.Rectangle

open StrictPCE.Mellin

def Net (δ a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∃ w, Weights (xiCount T) w ∧
    a - ε ≤ margin T δ w

theorem net_of_first {δ a u : ℝ} (h : FirstMoments δ a u) : Net δ (a-u) := by
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε)] with T hT
  obtain ⟨w,hw,h₁,h₂⟩ := hT
  refine ⟨w,hw,?_⟩
  unfold margin
  linarith only [h₁,h₂]

theorem saving_of_net (hRH : RiemannHypothesis) {δ : ℝ} (h : Net δ A) :
    LinearSaving xiOrdinate xiCount δ (1/72) := by
  intro ε hε
  filter_upwards [h (ε/4) (by positivity), sharp_second_moment hRH (ε/4) (by positivity)]
    with T hs hq
  obtain ⟨w,hw,hm⟩ := hs
  refine ⟨w,scaleTest (10/11) (test xiOrdinate T),hw,?_⟩
  rw [scaled_first, scaled_translate _ _ _ _ (by norm_num : (0:ℝ) ≤ 10/11), scaled_second]
  unfold margin at hm
  linarith only [hm, hq w hw, gain_eq, hε]

theorem deficit_of_net (hRH : RiemannHypothesis) {δ : ℝ} (h : Net δ A) :
    1 - √(71/72) ≤ actualDeficit δ := by
  apply gain_of_linear xiOrdinate xiCount (saving_of_net hRH h)
    (sub_le_self _ (sqrt_nonneg _))
  nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 71/72)]

def NetInput : Prop :=
  ∀ᵐ δ ∂volume.restrict (Ioo (0:ℝ) (1/6)), Net δ A

def FirstInput : Prop :=
  ∀ᵐ δ ∂volume.restrict (Ioo (0:ℝ) (1/6)), FirstMoments δ A 0

theorem net_of_first_input (h : FirstInput) : NetInput := by
  exact h.mono fun _ h₁ => by simpa using net_of_first h₁

theorem leading_of_net (hRH : RiemannHypothesis) (c : ℝ) (hr : NetInput) :
    leadingCoefficient c ≤ 1 - (25/169) * (1 - √(71/72)) := by
  have h : ∀ᵐ δ ∂volume.restrict (Ioo (point 6 0) (point 6 (0+1))),
      1 - √(71/72) ≤ actualDeficit δ := by
    rw [point_zero, show point 6 (0+1) = 1/6 by norm_num [point]]
    exact hr.mono fun _ => deficit_of_net hRH
  have hn : 0 ≤ 1 - √(71/72) :=
    sub_nonneg.mpr (sqrt_le_one.mpr (by norm_num))
  apply (leading_one_row hRH c (by decide : 0 < 6) hn h).trans
  norm_num [weight, weightNum, weightDen]

theorem eventual_of_net (hRH : RiemannHypothesis) (c : ℝ) (hr : NetInput) :
    ∀ᶠ x in atTop, |primeCount x - (liFromTwo x + c)| <
      (999 / 1000 / (8 * Real.pi)) * √x * log x ∧
      |psiErr x| < (999 / 1000 / (8 * Real.pi)) * √x * (log x)^2 := by
  apply eventual_both_of_leading hRH
  apply (leading_of_net hRH c hr).trans_lt
  have h : √(71/72) ≤ 143/144 := by
    rw [sqrt_le_iff]
    norm_num
  linarith

theorem eventual_of_first (hRH : RiemannHypothesis) (c : ℝ) (hr : FirstInput) :
    ∀ᶠ x in atTop, |primeCount x - (liFromTwo x + c)| <
      (999 / 1000 / (8 * Real.pi)) * √x * log x ∧
      |psiErr x| < (999 / 1000 / (8 * Real.pi)) * √x * (log x)^2 :=
  eventual_of_net hRH c (net_of_first_input hr)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.SieveAdditive
section
noncomputable section

open Filter MeasureTheory Finset

open scoped Topology RealInnerProductSpace

namespace StrictPCE.Sieve

private theorem local_sample {f g f' : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf' : Continuous f') (hd : ∀ y, HasDerivAt f (f' y) y)
    (hb : ∀ y, -f' y ≤ g y) (hn : ∀ y, 0 ≤ g y) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    δ * f x ≤ (∫ t in x..x+δ, f t) + δ * ∫ t in x..x+δ, g t := by
  let M := ∫ t in x..x+δ, g t
  have hx : x ≤ x+δ := by linarith
  have he (y : ℝ) (hy : y ∈ Set.Icc x (x+δ)) : f x ≤ f y + M := by
    have h₁ := intervalIntegral.integral_mono_on hy.1
      (hf'.neg.intervalIntegrable x y (μ := volume)) (hg.intervalIntegrable x y) (fun t _ => hb t)
    have h₂ := intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
      (Eventually.of_forall hn) (hg.intervalIntegrable x (x+δ) (μ := volume))
    have h₃ := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := f')
      (fun t _ => hd t) (hf'.intervalIntegrable x y)
    have h := h₁.trans h₂
    simp only [Pi.neg_apply,intervalIntegral.integral_neg,h₃] at h
    unfold M
    linarith
  have h := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (μ := volume)) ((hf.add continuous_const).intervalIntegrable _ _) he
  simp only [Pi.add_apply] at h
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const,add_sub_cancel_left,
    smul_eq_mul,smul_eq_mul] at h
  exact h

variable {ι : Type*} {s : Finset ι} {x : ι → ℝ} {δ : ℝ}

structure Spaced (s : Finset ι) (x : ι → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  left : ∀ i ∈ s, 0 ≤ x i
  right : ∀ i ∈ s, x i + δ ≤ 1
  sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i + δ ≤ x j ∨ x j + δ ≤ x i

theorem Spaced.integral_le (h : Spaced s x δ) {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ y, 0 ≤ f y) :
    (∑ i ∈ s, ∫ y in (x i)..(x i + δ), f y) ≤ ∫ y in (0:ℝ)..1, f y := by
  let u i := Set.Ioc (x i) (x i + δ)
  have hu (i : ι) : x i ≤ x i + δ := le_add_of_nonneg_right h.pos.le
  have hi : IntegrableOn f (Set.Ioc 0 1) volume := (hf.intervalIntegrable 0 1).1
  have hsub : (⋃ i ∈ s, u i) ⊆ Set.Ioc 0 1 := by
    intro y hy
    obtain ⟨i,hi',hy⟩ := Set.mem_iUnion₂.mp hy
    exact ⟨(h.left i hi').trans_lt hy.1,hy.2.trans (h.right i hi')⟩
  have hd : Set.PairwiseDisjoint (↑s : Set ι) u := by
    intro i hi' j hj hij
    apply Set.disjoint_left.mpr
    intro y hy hz
    rcases h.sep i hi' j hj hij with h₁|h₂
    · exact (not_lt.mpr (hy.2.trans h₁)) hz.1
    · exact (not_lt.mpr (hz.2.trans h₂)) hy.1
  simp only [intervalIntegral.integral_of_le (hu _),intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_biUnion_finset (s := u) s (fun _ _ => measurableSet_Ioc) hd
    (fun i _ => (hf.intervalIntegrable _ _).1)]
  exact setIntegral_mono_set hi (Eventually.of_forall hn) hsub.eventuallySubset

theorem Spaced.sample (h : Spaced s x δ)
    {f g f' : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf' : Continuous f') (hd : ∀ y, HasDerivAt f (f' y) y)
    (hb : ∀ y, -f' y ≤ g y) (hn : ∀ y, 0 ≤ g y) (hnf : ∀ y, 0 ≤ f y) :
    δ * (∑ i ∈ s, f (x i)) ≤ (∫ t in (0:ℝ)..1, f t) + δ * ∫ t in (0:ℝ)..1, g t := by
  have hv := sum_le_sum (s := s) fun i _ => local_sample hf hg hf' hd hb hn (x i) h.pos
  simp only [sum_add_distrib,← mul_sum] at hv
  exact hv.trans (add_le_add (h.integral_le hf hnf)
    (mul_le_mul_of_nonneg_left (h.integral_le hg hn) h.pos.le))

private theorem derivative_minorant (z w : ℂ) {r : ℝ} (hr : 0 < r) :
    -(2 * ⟪z,w⟫) ≤ r * ‖z‖^2 + (1/r) * ‖w‖^2 := by
  have hu := neg_le_of_abs_le (abs_real_inner_le_norm z w)
  apply le_trans (b := 2 * ‖z‖ * ‖w‖)
  · linarith
  · field_simp
    nlinarith only [sq_nonneg (r * ‖z‖ - ‖w‖)]

theorem Spaced.norm_sq (h : Spaced s x δ) {S D : ℝ → ℂ}
    (hs : Continuous S) (hd : Continuous D) (hder : ∀ y, HasDerivAt S (D y) y)
    {r M : ℝ} (hr : 0 < r) (hS : (∫ y in (0:ℝ)..1, ‖S y‖^2) ≤ M)
    (hD : (∫ y in (0:ℝ)..1, ‖D y‖^2) ≤ r^2 * M) :
    (∑ i ∈ s, ‖S (x i)‖^2) ≤ (1/δ + 2*r) * M := by
  have hsf : Continuous (fun t => ‖S t‖^2) := hs.norm.pow 2
  have hdf : Continuous (fun t => ‖D t‖^2) := hd.norm.pow 2
  have h₁ : Continuous (fun t => r * ‖S t‖^2) := continuous_const.mul hsf
  have h₂ : Continuous (fun t => (1/r) * ‖D t‖^2) := continuous_const.mul hdf
  have h₃ : Continuous (fun t => 2 * ⟪S t,D t⟫) := continuous_const.mul (hs.inner hd)
  have hv := h.sample hsf (h₁.add h₂) h₃ (fun t => (hder t).norm_sq)
    (fun _ => derivative_minorant _ _ hr)
    (fun _ => add_nonneg (mul_nonneg hr.le (sq_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _))) (fun _ => sq_nonneg _)
  simp only [Pi.add_apply] at hv
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hv
  apply le_of_mul_le_mul_left _ h.pos
  apply hv.trans
  have hm := add_le_add (mul_le_mul_of_nonneg_left hS hr.le)
    (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 1 / r))
  apply (add_le_add hS (mul_le_mul_of_nonneg_left hm h.pos.le)).trans
  exact le_of_eq (by have hp := h.pos; field_simp; ring)

open scoped ComplexConjugate

def frequency (n : ℕ) : ℂ := (n:ℂ) * (2 * Real.pi * Complex.I)

def wave (n : ℕ) (x : ℝ) := Complex.exp (frequency n * (x:ℂ))

def poly (s : Finset ℕ) (b : ℕ → ℂ) (x : ℝ) := ∑ n ∈ s, b n * wave n x

theorem continuous_wave (n : ℕ) : Continuous (wave n) := by
  unfold wave
  fun_prop

theorem continuous_poly (s : Finset ℕ) (b : ℕ → ℂ) : Continuous (poly s b) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_wave n)

theorem deriv_poly (s : Finset ℕ) (b : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (poly s b) (poly s (fun n => b n * frequency n) x) x := by
  unfold poly wave
  apply HasDerivAt.fun_sum
  intro n _
  have h : HasDerivAt (fun y : ℝ => frequency n * (y:ℂ)) (frequency n) x := by
    simpa only [mul_one] using! ((hasDerivAt_id (x : ℂ)).const_mul (frequency n)).comp_ofReal
  convert h.cexp.const_mul (b n) using 1
  ring

private theorem wave_product (n m : ℕ) (x : ℝ) :
    wave n x * conj (wave m x) = Complex.exp ((frequency n - frequency m) * (x:ℂ)) := by
  rw [wave,wave,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [frequency,map_mul,map_natCast,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem wave_orthogonal (n m : ℕ) :
    (∫ x in (0:ℝ)..1, wave n x * conj (wave m x)) = if n = m then (1:ℂ) else 0 := by
  simp_rw [wave_product]
  by_cases h : n = m
  · simp [h]
  have hn : (n:ℂ) ≠ (m:ℂ) := by exact_mod_cast h
  have hw : frequency n - frequency m ≠ 0 := by
    rw [frequency,frequency,← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hn)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [ite_eq_right h,integral_exp_mul_complex hw]
  simp [Complex.exp_sub,frequency,Complex.exp_nat_mul_two_pi_mul_I]

private def productTerm (b : ℕ → ℂ) (n m : ℕ) (x : ℝ) :=
  (b n * conj (b m)) * (wave n x * conj (wave m x))

private theorem productTerm_continuous (b : ℕ → ℂ) (n m : ℕ) :
    Continuous (productTerm b n m) :=
  continuous_const.mul ((continuous_wave n).mul ((continuous_wave m).star))

private theorem poly_sq (s : Finset ℕ) (b : ℕ → ℂ) (x : ℝ) :
    (↑(‖poly s b x‖^2):ℂ) = ∑ n ∈ s, ∑ m ∈ s, productTerm b n m x := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',poly,map_sum,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [productTerm,map_mul]
  ring

theorem poly_parseval (s : Finset ℕ) (b : ℕ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖poly s b x‖^2) = ∑ n ∈ s, ‖b n‖^2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,Complex.ofReal_sum]
  simp_rw [poly_sq]
  have hn (n : ℕ) : Continuous (fun x => ∑ m ∈ s, productTerm b n m x) :=
    continuous_finsetSum _ fun m _ => productTerm_continuous b n m
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hn n).intervalIntegrable _ _)]
  refine sum_congr rfl fun n hns => ?_
  rw [intervalIntegral.integral_finsetSum
    (fun m _ => (productTerm_continuous b n m).intervalIntegrable _ _)]
  simp only [productTerm,intervalIntegral.integral_const_mul,wave_orthogonal]
  rw [sum_eq_single_of_mem n hns]
  · rw [ite_eq_left rfl,mul_one,Complex.mul_conj',Complex.ofReal_pow]
  · intro m _ hmn
    rw [ite_eq_right hmn.symm,mul_zero]

theorem frequency_norm (n : ℕ) : ‖frequency n‖ = 2 * Real.pi * n := by
  simp only [frequency,norm_mul,Complex.norm_natCast,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,mul_one]
  norm_num
  ring

theorem Spaced.poly_bound {ι : Type*} {u : Finset ι} {x : ι → ℝ} {δ : ℝ}
    (hx : Spaced u x δ) (s : Finset ℕ) (b : ℕ → ℂ) {L : ℝ} (hL : 0 < L)
    (hl : ∀ n ∈ s, (n:ℝ) ≤ L) :
    (∑ i ∈ u, ‖poly s b (x i)‖^2) ≤
      (1/δ + 4*Real.pi*L) * ∑ n ∈ s, ‖b n‖^2 := by
  have hm : 0 < 2 * Real.pi * L := by positivity
  rw [show 4*Real.pi*L = 2*(2*Real.pi*L) by ring]
  apply hx.norm_sq (continuous_poly s b)
    (continuous_poly s (fun n => b n * frequency n)) (deriv_poly s b) hm (poly_parseval s b).le
  rw [poly_parseval,mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [norm_mul,mul_pow,frequency_norm,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hl n hn) (by positivity)) _)
    (sq_nonneg _)

abbrev Fraction := Σ _ : ℕ, ℕ

def farey (Q : ℕ) : Finset Fraction :=
  (Icc 1 Q).sigma fun q => (range q).filter (q.Coprime ·)

def value (i : Fraction) : ℝ := (i.2:ℝ) / i.1

theorem farey_mem {Q : ℕ} {i : Fraction} (hi : i ∈ farey Q) :
    0 < i.1 ∧ i.1 ≤ Q ∧ i.2 < i.1 ∧ i.1.Coprime i.2 := by
  obtain ⟨hq,ha⟩ := mem_sigma.mp hi
  exact ⟨(mem_Icc.mp hq).1,(mem_Icc.mp hq).2,mem_range.mp (mem_filter.mp ha).1,
    (mem_filter.mp ha).2⟩

private theorem farey_gap {Q : ℕ} {i j : Fraction}
    (hi : i ∈ farey Q) (hj : j ∈ farey Q) (hlt : i.2 * j.1 < j.2 * i.1) :
    value i + 1/(Q:ℝ)^2 ≤ value j := by
  obtain ⟨hi₁,hqi,_⟩ := farey_mem hi
  obtain ⟨hj₁,hqj,_⟩ := farey_mem hj
  have hmul : (i.1:ℝ)*j.1 ≤ (Q:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hqi hqj
  have h₁ : (i.2:ℝ)*j.1 + 1 ≤ (j.2:ℝ)*i.1 := by
    exact_mod_cast (show i.2 * j.1 + 1 ≤ j.2 * i.1 from hlt)
  apply le_trans (add_le_add_right
    (one_div_le_one_div_of_le (by positivity : 0 < (i.1:ℝ)*j.1) hmul) (value i))
  unfold value
  field_simp
  linarith

private theorem farey_cross_ne {Q : ℕ} {i j : Fraction}
    (hi : i ∈ farey Q) (hj : j ∈ farey Q) (hij : i ≠ j) :
    i.2 * j.1 ≠ j.2 * i.1 := by
  obtain ⟨d,k⟩ := i
  obtain ⟨e,l⟩ := j
  obtain ⟨hd,_,_,hc⟩ := farey_mem hi
  obtain ⟨_,_,_,hg⟩ := farey_mem hj
  intro hmul
  change k * e = l * d at hmul
  have hde : d = e := by
    apply Nat.dvd_antisymm
    · apply hc.dvd_of_dvd_mul_left
      rw [hmul]
      exact dvd_mul_left _ _
    · apply hg.dvd_of_dvd_mul_left
      rw [← hmul]
      exact dvd_mul_left _ _
  subst e
  have hkl : k = l := Nat.eq_of_mul_eq_mul_right hd hmul
  exact hij (by rw [hkl])

theorem farey_spaced {Q : ℕ} (hQ : 0 < Q) :
    Spaced (farey Q) value (1/(Q:ℝ)^2) := by
  refine ⟨by positivity,fun i _ => by unfold value; positivity,?_,?_⟩
  · intro i hi
    obtain ⟨hd,hq,hk,_⟩ := farey_mem hi
    have hd' : (i.1:ℝ) ≤ (Q:ℝ)^2 := by
      exact_mod_cast hq.trans (Nat.le_self_pow (by norm_num : 2 ≠ 0) _)
    have hl : (i.2:ℝ)+1 ≤ i.1 := by exact_mod_cast (show i.2 + 1 ≤ i.1 from hk)
    refine le_trans (add_le_add_right
      (one_div_le_one_div_of_le (by positivity : 0 < (i.1:ℝ)) hd') (value i)) ?_
    rw [value,← add_div]
    exact (div_le_one (by positivity)).mpr hl
  · intro i hi j hj hij
    rcases lt_or_gt_of_ne (farey_cross_ne hi hj hij) with h|h
    · exact .inl (farey_gap hi hj h)
    · exact .inr (farey_gap hj hi h)

theorem additive_large_sieve {Q : ℕ} (hQ : 0 < Q) (s : Finset ℕ) (b : ℕ → ℂ)
    {L : ℝ} (hL : 0 < L) (hl : ∀ n ∈ s, (n:ℝ) ≤ L) :
    (∑ q ∈ Icc 1 Q, ∑ a ∈ range q with q.Coprime a, ‖poly s b ((a:ℝ)/q)‖^2) ≤
      ((Q:ℝ)^2 + 4*Real.pi*L) * ∑ n ∈ s, ‖b n‖^2 := by
  have h := (farey_spaced hQ).poly_bound s b hL hl
  rw [farey,sum_sigma,one_div_one_div] at h
  exact h

end StrictPCE.Sieve
end
end

-- PrimeError.SieveMultiplicative
section
noncomputable section

open Finset

open scoped ComplexConjugate Classical

namespace StrictPCE.Sieve

def characterSum (s : Finset ℕ) (b : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  ∑ n ∈ s, b n * χ (n:ZMod q)

def charTransform {q : ℕ} (χ : DirichletCharacter ℂ q) (F : ℕ → ℂ) :=
  ∑ a ∈ range q with q.Coprime a, χ⁻¹ (a:ZMod q) * F a

theorem range_sum_zmod {q : ℕ} [NeZero q] (F : ZMod q → ℂ) :
    (∑ a ∈ range q, F a) = ∑ a : ZMod q, F a := by
  refine sum_bij (fun a _ => (a:ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb h
    have hh := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (mem_range.mp ha),ZMod.val_natCast_of_lt (mem_range.mp hb)] at hh
  · intro a _
    exact ⟨a.val,mem_range.mpr (ZMod.val_lt _),ZMod.natCast_zmod_val a⟩

theorem wave_rational {q : ℕ} [NeZero q] (n a : ℕ) :
    wave n ((a:ℝ)/q) = ZMod.stdAddChar ((n:ZMod q)*(a:ZMod q)) := by
  have hh := ZMod.stdAddChar_coe (N := q) ((n:ℤ)*(a:ℤ))
  simp only [Int.cast_mul,Int.cast_natCast] at hh
  rw [hh,wave,frequency]
  push_cast
  congr 1
  ring

theorem charTransform_wave {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hc : χ.IsPrimitive) (n : ℕ) :
    charTransform χ (fun a => wave n ((a:ℝ)/q)) =
      χ (n:ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar := by
  have hu := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hc.inv (n:ZMod q)
  rw [inv_inv,gaussSum,← range_sum_zmod] at hu
  rw [charTransform,← hu,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [AddChar.mulShift_apply]
  by_cases h : q.Coprime a
  · rw [ite_eq_left h,wave_rational]
  · have hh : ¬IsUnit (a:ZMod q) := fun ha => h ((ZMod.isUnit_iff_coprime a q).mp ha).symm
    rw [ite_eq_right h,MulChar.map_nonunit _ hh,zero_mul]

theorem charTransform_poly {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hc : χ.IsPrimitive) (s : Finset ℕ) (b : ℕ → ℂ) :
    charTransform χ (fun a => poly s b ((a:ℝ)/q)) =
      characterSum s b χ * gaussSum χ⁻¹ ZMod.stdAddChar := by
  rw [charTransform,characterSum,sum_mul]
  simp only [poly,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_assoc,← charTransform_wave hc n,charTransform,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem char_inverse {q a : ℕ} (χ : DirichletCharacter ℂ q)
    (h : q.Coprime a) : χ⁻¹ (a:ZMod q) = χ ((a:ZMod q)⁻¹) := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime a q).mpr h.symm
  rw [← hu,MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]

private theorem char_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ℕ) :
    conj (χ⁻¹ (a:ZMod q)) = χ (a:ZMod q) := by
  change star (χ⁻¹ (a:ZMod q)) = _
  rw [MulChar.star_apply',inv_inv]

private theorem transform_pair {q : ℕ} [NeZero q] (F : ℕ → ℂ)
    {a b : ℕ} (ha : a ∈ range q) (hb : b ∈ range q) (hc : q.Coprime a) :
    (∑ χ : DirichletCharacter ℂ q,
      (χ⁻¹ (a:ZMod q) * F a) * conj (χ⁻¹ (b:ZMod q) * F b)) =
      if a = b then (q.totient:ℂ) * ↑(‖F a‖^2) else 0 := by
  have hu := (ZMod.isUnit_iff_coprime a q).mpr hc.symm
  calc
    _ = (∑ χ : DirichletCharacter ℂ q, χ ((a:ZMod q)⁻¹) * χ (b:ZMod q)) *
        (F a * conj (F b)) := by
      rw [sum_mul]
      refine sum_congr rfl fun χ _ => ?_
      rw [map_mul,char_conj,char_inverse χ hc]
      ring
    _ = _ := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
      simp only [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (mem_range.mp ha),
        Nat.mod_eq_of_lt (mem_range.mp hb)]
      by_cases h : a = b
      · subst b
        rw [ite_eq_left rfl,ite_eq_left rfl,Complex.mul_conj',Complex.ofReal_pow]
      · rw [ite_eq_right h,ite_eq_right h,zero_mul]

theorem charTransform_parseval (q : ℕ) [NeZero q] (F : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖charTransform χ F‖^2) =
      (q.totient:ℝ) * ∑ a ∈ range q with q.Coprime a, ‖F a‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,mul_sum]
  simp only [Complex.ofReal_pow,← Complex.mul_conj',charTransform,map_sum,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm,sum_eq_single_of_mem a ha]
  · rw [transform_pair F (mem_filter.mp ha).1 (mem_filter.mp ha).1 (mem_filter.mp ha).2,
      ite_eq_left rfl,Complex.ofReal_pow,Complex.mul_conj']
  · intro b hb hba
    rw [transform_pair F (mem_filter.mp ha).1 (mem_filter.mp hb).1 (mem_filter.mp ha).2,
      ite_eq_right hba.symm]

def primitives (q : ℕ) :=
  (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)

theorem primitive_transfer {q : ℕ} (hq : 0 < q) (s : Finset ℕ) (b : ℕ → ℂ) :
    ((q:ℝ) / q.totient) * (∑ χ ∈ primitives q, ‖characterSum s b χ‖^2) ≤
      ∑ a ∈ range q with q.Coprime a, ‖poly s b ((a:ℝ)/q)‖^2 := by
  let : NeZero q := ⟨hq.ne'⟩
  let F (a : ℕ) := poly s b ((a:ℝ)/q)
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  apply le_of_mul_le_mul_left _ ht
  rw [← charTransform_parseval q F,← mul_assoc,mul_div_cancel₀ _ ht.ne',mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (primitives q))
    (f := fun χ => ‖charTransform χ F‖^2) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun χ hχ => le_of_eq ?_
  have hc := (mem_filter.mp hχ).2
  unfold F
  rw [charTransform_poly hc,norm_mul,mul_pow,
    DirichletCharacter.norm_gaussSum_stdAddChar hc.inv,Real.sq_sqrt (Nat.cast_nonneg _),
    mul_comm]

theorem multiplicative_large_sieve {Q : ℕ} (hQ : 0 < Q) (s : Finset ℕ) (b : ℕ → ℂ)
    {L : ℝ} (hL : 0 < L) (hl : ∀ n ∈ s, (n:ℝ) ≤ L) :
    (∑ q ∈ Icc 1 Q, ((q:ℝ) / q.totient) *
      ∑ χ ∈ primitives q, ‖characterSum s b χ‖^2) ≤
      ((Q:ℝ)^2 + 4*Real.pi*L) * ∑ n ∈ s, ‖b n‖^2 :=
  (sum_le_sum fun _ hq => primitive_transfer (mem_Icc.mp hq).1 s b).trans
    (additive_large_sieve hQ s b hL hl)

end StrictPCE.Sieve
end
end

-- PrimeError.RectangleCharacters
section
noncomputable section

open Filter Finset

open StrictPCE.SmoothLift (Pair)

open ArithmeticFunction hiding log

open scoped Topology Classical

namespace StrictPCE.Coefficient.Rectangle

def charGauss (d : ℕ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ a ∈ range d with d.Coprime a, ↑(additive d 1 a - principal d) * χ ((a : ZMod d)⁻¹)

def charMass (g : ℝ → ℝ) (d : ℕ) (R : ℝ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Icc 0 ⌊R⌋₊, ↑(g (n/R) * Λ n) * χ (n : ZMod d)

theorem charGauss_one {d : ℕ} (hd : 0 < d) : charGauss d 1 = 0 := by
  have hh := congrArg Complex.ofReal (gauss_centered hd (Nat.coprime_one_right d))
  rw [Complex.ofReal_sum,Complex.ofReal_zero] at hh
  refine Eq.trans (sum_congr rfl fun a ha => ?_) hh
  have ha' := (ZMod.isUnit_iff_coprime a d).mpr (mem_filter.mp ha).2.symm
  have hu : IsUnit ((a:ZMod d)⁻¹) := by
    obtain ⟨u,hu⟩ := ha'
    rw [← hu,ZMod.inv_coe_unit]
    exact Units.isUnit _
  rw [MulChar.one_apply hu,mul_one]

theorem additive_mod {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    additive d 1 ((k*n) % d) = additive d k n := by
  unfold additive
  rw [← Real.cos_add_nat_mul_two_pi _ ((k*n)/d)]
  congr 1
  have he : (((k*n) % d:ℕ):ℝ) + (d:ℝ) * (((k*n)/d:ℕ):ℝ) = (k:ℝ)*n := by
    exact_mod_cast Nat.mod_add_div (k*n) d
  rw [Nat.cast_one,one_mul,← he]
  field_simp

private theorem unit_residue {d k n : ℕ} (hk : d.Coprime k) (hn : d.Coprime n) :
    d.Coprime ((k*n) % d) := by
  apply Nat.Coprime.symm
  rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_mod,ZMod.isUnit_iff_coprime]
  exact (hk.mul_right hn).symm

theorem char_filter {d k n : ℕ} (hd : 0 < d) (hk : d.Coprime k) :
    (if d.Coprime n then ↑(additive d k n - principal d) else (0:ℂ)) * (d.totient:ℂ) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
        charGauss d χ * χ (k:ZMod d) * χ (n:ZMod d) := by
  let : NeZero d := ⟨hd.ne'⟩
  letI : DecidableEq (DirichletCharacter ℂ d) := fun a b => Classical.propDecidable (a = b)
  by_cases hn : d.Coprime n
  · rw [ite_eq_left hn]
    have hu := add_sum_erase (univ : Finset (DirichletCharacter ℂ d))
      (fun χ => charGauss d χ * χ (k:ZMod d) * χ (n:ZMod d)) (mem_univ 1)
    rw [charGauss_one hd,zero_mul,zero_mul,zero_add] at hu
    rw [hu]
    simp only [charGauss,sum_mul,mul_assoc,← map_mul _ (k:ZMod d) (n:ZMod d),← Nat.cast_mul]
    rw [sum_comm]
    let b := (k*n) % d
    have hb : b ∈ (range d).filter (d.Coprime ·) :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),unit_residue hk hn⟩
    have horth (a : ℕ) (ha : a ∈ (range d).filter (d.Coprime ·)) :
        (∑ χ : DirichletCharacter ℂ d,
          ↑(additive d 1 a - principal d) * (χ ((a:ZMod d)⁻¹) * χ ((k*n:ℕ):ZMod d))) =
          ↑(additive d 1 a - principal d) * (if a = b then (d.totient:ℂ) else 0) := by
      have ha' := (ZMod.isUnit_iff_coprime a d).mpr (mem_filter.mp ha).2.symm
      rw [← mul_sum,DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha']
      simp only [b,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)]
    rw [sum_eq_single_of_mem b hb]
    · rw [horth b hb,ite_eq_left rfl,show additive d 1 b = _ from additive_mod hd k n]
    · intro a ha hab
      rw [horth a ha,ite_eq_right hab,mul_zero]
  · have h : ¬IsUnit (n:ZMod d) := fun he => hn ((ZMod.isUnit_iff_coprime n d).mp he).symm
    simp only [ite_eq_right hn,zero_mul,MulChar.map_nonunit _ h,mul_zero,sum_const_zero]

theorem unitSum_character (g : ℝ → ℝ) {i : Pair} (hd : 0 < i.1) (hk : i.1.Coprime i.2)
    (R : ℝ) :
    (unitSum g i R:ℂ) * (i.1.totient:ℂ) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ i.1)).erase 1,
        charGauss i.1 χ * χ (i.2:ZMod i.1) * charMass g i.1 R χ := by
  rw [unitSum,sum_filter,Complex.ofReal_sum,sum_mul]
  simp only [charMass,mul_sum]
  rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ i.1)).erase 1)]
  refine sum_congr rfl fun n hn => ?_
  have hh := congrArg (fun z : ℂ => ↑(g (n/R) * Λ n) * z) (char_filter (n := n) hd hk)
  simp only [mul_sum] at hh
  refine Eq.trans ?_ (hh.trans (sum_congr rfl fun _ _ => by ring))
  by_cases hc : i.1.Coprime n
  · rw [ite_eq_left hc,ite_eq_left hc,centeredTerm,Complex.ofReal_mul,mul_assoc]
  · simp only [ite_eq_right hc,Complex.ofReal_zero,zero_mul,mul_zero]

def charValue (i : Pair) (M : DirichletCharacter ℂ i.1 → ℂ) :=
  (principal i.1 : ℂ) / (i.1.totient:ℂ) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ i.1)).erase 1,
      charGauss i.1 χ * χ (i.2:ZMod i.1) * M χ

theorem charValue_eq (g : ℝ → ℝ) {i : Pair} (hd : 0 < i.1) (hk : i.1.Coprime i.2)
    (R : ℝ) :
    charValue i (charMass g i.1 R) = ↑(principal i.1 * unitSum g i R) := by
  have ht := Nat.totient_pos.mpr hd
  rw [charValue,← unitSum_character g hd hk,Complex.ofReal_mul,
    mul_comm (_:ℂ) (i.1.totient:ℂ),← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast ht.ne')]

def charMean (g : ℝ → ℝ) (T : ℝ) :=
  (∑ i ∈ support T, charValue i (charMass g i.1 (primeScale T i))) /
    (↑(T * (Real.log T)^2) : ℂ)

theorem charMean_eq (g : ℝ → ℝ) {T : ℝ} (hT : 1 < T) :
    charMean g T = ↑(centeredMean g T) := by
  rw [charMean,centeredMean,Complex.ofReal_div,Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  exact charValue_eq g (support_coordinates hT hi).1 (support_box (Real.log_pos hT) hi).1.2.1 _

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectanglePrimitive
section
noncomputable section

open Filter Finset

open StrictPCE.SmoothLift (Pair)

open ArithmeticFunction hiding log

open scoped Topology Classical

namespace StrictPCE.Coefficient.Rectangle

theorem charGauss_bound {d : ℕ} (χ : DirichletCharacter ℂ d) :
    ‖charGauss d χ‖ ≤ (d.totient:ℝ) * 2 := by
  rw [charGauss,Nat.totient_eq_card_coprime,← nsmul_eq_mul,← sum_const]
  refine norm_sum_le_of_le _ fun a _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
  apply (abs_sub _ _).trans
  exact (add_le_add (Real.abs_cos_le_one _) (principal_abs _)).trans (by norm_num)

theorem principal_times_totient {d : ℕ} (hd : 0 < d) :
    |principal d| * d.totient ≤ 1 := by
  have ht := Nat.totient_pos.mpr hd
  rw [principal,abs_div,show |(d.totient:ℝ)| = _ from abs_of_nonneg (Nat.cast_nonneg d.totient),div_mul_cancel₀ _
    (by positivity)]
  by_cases hs : Squarefree d
  · exact_mod_cast (abs_moebius_eq_one_of_squarefree hs).le
  · simp [moebius_eq_zero_of_not_squarefree hs]

theorem charValue_stable {i : Pair} (hd : 0 < i.1)
    {M M' : DirichletCharacter ℂ i.1 → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ χ, ‖M χ - M' χ‖ ≤ B) :
    ‖charValue i M - charValue i M'‖ ≤ 2 * B := by
  let : NeZero i.1 := ⟨hd.ne'⟩
  letI : DecidableEq (DirichletCharacter ℂ i.1) := fun a b => Classical.propDecidable (a = b)
  have ht : 0 < (i.1.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  let s := (univ : Finset (DirichletCharacter ℂ i.1)).erase 1
  have hc : (s.card:ℝ) ≤ i.1.totient := by
    have hh := card_le_univ s
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ i.1] at hh
    exact_mod_cast hh
  have hu : ‖∑ χ ∈ s, charGauss i.1 χ * χ (i.2:ZMod i.1) * (M χ - M' χ)‖ ≤
      (i.1.totient:ℝ) * ((i.1.totient:ℝ) * 2 * B) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity :
      0 ≤ (i.1.totient:ℝ) * 2 * B))
    rw [← nsmul_eq_mul,← sum_const]
    refine norm_sum_le_of_le _ fun χ _ => ?_
    rw [norm_mul,norm_mul]
    refine mul_le_mul ?_ (hm χ) (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (charGauss_bound χ)
  rw [charValue,charValue,← mul_sub,← sum_sub_distrib]
  simp only [← mul_sub]
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ |principal i.1| / i.1.totient)).trans
  calc
    _ = (|principal i.1| * i.1.totient) * (2 * B) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (principal_times_totient hd)

def primitiveMass (g : ℝ → ℝ) (d : ℕ) (R : ℝ) (χ : DirichletCharacter ℂ d) :=
  charMass g χ.conductor R χ.primitiveCharacter

theorem primitive_apply {d n : ℕ} (χ : DirichletCharacter ℂ d) (hn : d.Coprime n) :
    χ.primitiveCharacter (n:ZMod χ.conductor) = χ (n:ZMod d) := by
  simpa only [Int.cast_natCast] using
    χ.primitiveCharacter_apply_of_isCoprime (a := (n:ℤ)) hn.symm.isCoprime

theorem primitiveMass_bound {g : ℝ → ℝ} (hg : FitsCutoff g)
    {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 1 ≤ R) (χ : DirichletCharacter ℂ d) :
    ‖charMass g d R χ - primitiveMass g d R χ‖ ≤
      (Real.log R / Real.log 2 + 1) * Real.log d := by
  have hR' := zero_lt_one.trans_le hR
  rw [primitiveMass,charMass,charMass,← sum_sub_distrib]
  apply le_trans _ (omitted_power_bound hd hR)
  rw [sum_filter]
  refine norm_sum_le_of_le _ fun n hn => ?_
  by_cases hc : d.Coprime n
  · simp [primitive_apply χ hc,hc]
  · have hu : ¬IsUnit (n:ZMod d) := fun h => hc ((ZMod.isUnit_iff_coprime n d).mp h).symm
    have hx := hg ((n:ℝ)/R) ⟨by positivity,(div_le_one hR').mpr
      ((Nat.le_floor_iff hR'.le).mp (mem_Icc.mp hn).2)⟩
    rw [ite_eq_left hc,MulChar.map_nonunit _ hu,mul_zero,zero_sub,norm_neg,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hx.1,
      abs_of_nonneg vonMangoldt_nonneg]
    apply (mul_le_of_le_one_right (mul_nonneg hx.1 vonMangoldt_nonneg)
      (χ.primitiveCharacter.norm_le_one _)).trans
    exact mul_le_of_le_one_left vonMangoldt_nonneg hx.2

def primitiveMean (g : ℝ → ℝ) (T : ℝ) :=
  (∑ i ∈ support T, charValue i (primitiveMass g i.1 (primeScale T i))) /
    (↑(T * (Real.log T)^2) : ℂ)

lemma primitiveValue_bound {g : ℝ → ℝ} (hg : FitsCutoff g) {T : ℝ}
    (hT : 1 < T) (hl : 1 ≤ Real.log T) (ht : 2*Real.pi ≤ T)
    {i : Pair} (hi : i ∈ support T) :
    ‖charValue i (charMass g i.1 (primeScale T i)) -
      charValue i (primitiveMass g i.1 (primeScale T i))‖ ≤ omittedConstant * (Real.log T)^2 := by
  obtain ⟨hlo,hhi⟩ := primeScale_bounds hT hi
  have hR := ((one_le_div (by positivity : 0 < 2*Real.pi)).mpr ht).trans hlo
  have hd := (support_coordinates hT hi).1
  have hd' : 0 ≤ Real.log i.1 := Real.log_nonneg (by exact_mod_cast (show 1 ≤ i.1 from hd))
  have h₁ := Real.log_le_log (zero_lt_one.trans_le hR) hhi
  rw [Real.log_pow,Nat.cast_ofNat] at h₁
  have h₂ := (support_box (Real.log_pos hT) hi).2.1.2.2
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₃ : Real.log (primeScale T i) / Real.log 2 + 1 ≤ (2/Real.log 2+1) * Real.log T := by
    have hq := div_le_div_of_nonneg_right h₁ hlog.le
    simp only [div_eq_mul_inv] at hq ⊢
    linarith only [hl,hq]
  have hR' := Real.log_nonneg hR
  apply (charValue_stable hd (by positivity) (primitiveMass_bound hg hd hR)).trans
  unfold omittedConstant
  rw [sq,mul_assoc 2,← mul_assoc (2/Real.log 2+1)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₃ (by linarith) hd' (by
    have := Real.log_pos hT
    positivity)) (by norm_num)

theorem primitiveMean_bound {g : ℝ → ℝ} (hg : FitsCutoff g) {T : ℝ}
    (hT : 1 < T) (hl : 1 ≤ Real.log T) (ht : 2*Real.pi ≤ T) :
    ‖(centeredMean g T : ℂ) - primitiveMean g T‖ ≤ omittedConstant / T^(5/12:ℝ) := by
  have hp := zero_lt_one.trans hT
  have hl' := Real.log_pos hT
  have hc := omittedConstant_nonneg
  rw [← charMean_eq g hT,charMean,primitiveMean,← sub_div,← sum_sub_distrib,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < T * (Real.log T)^2),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hu : ‖∑ i ∈ support T, (charValue i (charMass g i.1 (primeScale T i)) -
      charValue i (primitiveMass g i.1 (primeScale T i)))‖ ≤
      T^(7/12:ℝ) * (omittedConstant * (Real.log T)^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (support_card_le hT)
      (by positivity : 0 ≤ omittedConstant * (Real.log T)^2))
    rw [← nsmul_eq_mul,← sum_const]
    exact norm_sum_le_of_le _ fun _ hi => primitiveValue_bound hg hT hl ht hi
  apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ T^(5/12:ℝ))).trans
  have he : T^(7/12:ℝ) * T^(5/12:ℝ) = T := by
    rw [← Real.rpow_add hp]
    norm_num
  exact le_of_eq (by linarith only [congrArg (fun z => omittedConstant * (Real.log T)^2 * z) he])

theorem primitiveMean_gap {g : ℝ → ℝ} (hg : FitsCutoff g) :
    Tendsto (fun T => (centeredMean g T:ℂ) - primitiveMean g T) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := omittedConstant)).div_atTop
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/12)))
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (2*Real.pi),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T hT ht hl
  exact primitiveMean_bound hg hT hl ht

theorem centeredMean_of_primitive {g : ℝ → ℝ} (hg : FitsCutoff g)
    (hc : Tendsto (primitiveMean g) atTop (𝓝 0)) :
    Tendsto (centeredMean g) atTop (𝓝 0) := by
  have hh := (Complex.continuous_re.tendsto _).comp ((primitiveMean_gap hg).add hc)
  simpa only [Function.comp_def,sub_add_cancel,zero_add,Complex.ofReal_re,Complex.zero_re] using hh

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleInduced
section
noncomputable section

open Finset StrictPCE.Sieve

open ArithmeticFunction hiding log

open scoped ComplexConjugate Classical

namespace StrictPCE.Coefficient.Rectangle

def liftedGauss {q : ℕ} (χ : DirichletCharacter ℂ q) (r : ℕ) :=
  ∑ n ∈ range (q*r), χ (n:ZMod q) * StrictPCE.Sieve.wave n (1 / ((q:ℝ)*r))

theorem Gauss_as_wave {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    gaussSum χ ZMod.stdAddChar =
      ∑ n ∈ range q, χ (n:ZMod q) * StrictPCE.Sieve.wave n (1/(q:ℝ)) := by
  rw [gaussSum,← range_sum_zmod]
  refine sum_congr rfl fun n _ => ?_
  have hw := wave_rational (q := q) n 1
  rw [Nat.cast_one,Nat.cast_one,mul_one] at hw
  exact congrArg (fun z => χ (n:ZMod q) * z) hw.symm

private theorem sum_blocks (F : ℕ → ℂ) (q r : ℕ) :
    (∑ n ∈ range (q*r), F n) = ∑ j ∈ range r, ∑ a ∈ range q, F (q*j+a) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

private theorem wave_block {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (a j : ℕ) :
    StrictPCE.Sieve.wave (q*j+a) (1 / ((q:ℝ)*r)) =
      Complex.exp (2 * Real.pi * Complex.I * ((1:ℂ)/r)) ^ j *
        StrictPCE.Sieve.wave a (1 / ((q:ℝ)*r)) := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [StrictPCE.Sieve.wave,StrictPCE.Sieve.wave,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  simp only [StrictPCE.Sieve.frequency,Nat.cast_add,Nat.cast_mul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  field_simp

theorem liftedGauss_eq {q r : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hr : 0 < r) :
    liftedGauss χ r = if r = 1 then gaussSum χ ZMod.stdAddChar else 0 := by
  by_cases he : r = 1
  · subst r
    simp [liftedGauss,Gauss_as_wave]
  rw [ite_eq_right he,liftedGauss,sum_blocks]
  let z := Complex.exp (2 * Real.pi * Complex.I * ((1:ℂ)/r))
  have hz : IsPrimitiveRoot z r := by
    simpa only [Nat.cast_one] using
      Complex.isPrimitiveRoot_exp_of_coprime 1 r hr.ne' (Nat.coprime_one_left r)
  have hs := hz.geom_sum_eq_zero (lt_of_le_of_ne hr (Ne.symm he))
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,
    wave_block (NeZero.pos q) hr,← mul_sum,← sum_mul]
  rw [hs,zero_mul,mul_zero]

private theorem gauss_multiples {a : ℕ} (ha : 0 < a) (m : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ range (a*m) with a ∣ n, f n) = ∑ t ∈ range m, f (a*t) := by
  symm
  refine sum_bij (fun t _ => a*t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp ht) ha),
      dvd_mul_right _ _⟩
  · intro x _ y _ he
    exact Nat.eq_of_mul_eq_mul_left ha he
  · intro n hn
    obtain ⟨hn,⟨t,rfl⟩⟩ := mem_filter.mp hn
    exact ⟨t,mem_range.mpr (lt_of_mul_lt_mul_left (mem_range.mp hn) ha.le),rfl⟩

theorem factor_indicator {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (if d.Coprime n then (1:ℂ) else 0) =
      ∑ a ∈ d.divisors with a ∣ n, (moebius a:ℂ) := by
  have hg : 0 < d.gcd n := Nat.gcd_pos_of_pos_left n hd
  have hset : (d.divisors.filter (· ∣ n)) = (d.gcd n).divisors := by
    ext a
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,hg.ne'⟩,fun h => ⟨⟨h.1.1,hd.ne'⟩,h.1.2⟩⟩
  rw [hset]
  have h : (∑ a ∈ (d.gcd n).divisors, moebius a) =
      if d.gcd n = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  have he := congrArg (fun z : ℤ => (z:ℂ)) h
  simpa [Nat.Coprime] using he.symm

private theorem wave_cancel {q a r : ℕ} (hq : 0 < q) (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    StrictPCE.Sieve.wave (a*n) (1 / ((q:ℝ)*(a*r:ℕ))) =
      StrictPCE.Sieve.wave n (1 / ((q:ℝ)*r)) := by
  rw [StrictPCE.Sieve.wave,StrictPCE.Sieve.wave]
  congr 1
  simp only [StrictPCE.Sieve.frequency,Nat.cast_mul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

private theorem gauss_divisor {q m a : ℕ} [NeZero q] (hm : 0 < m)
    (ha : a ∈ m.divisors) (ξ : DirichletCharacter ℂ q) :
    (∑ n ∈ range (q*m) with a ∣ n,
      ξ (n:ZMod q) * StrictPCE.Sieve.wave n (1 / ((q:ℝ)*m))) =
      if a = m then ξ (a:ZMod q) * gaussSum ξ ZMod.stdAddChar else 0 := by
  have ha' := Nat.pos_of_mem_divisors ha
  obtain ⟨r,hr⟩ := (Nat.mem_divisors.mp ha).1
  subst m
  have hr' : 0 < r := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hm)
  have hiff : a = a*r ↔ r = 1 := by
    constructor
    · intro he
      exact Nat.eq_of_mul_eq_mul_left ha' (by rw [mul_one]; exact he.symm)
    · rintro rfl
      simp
  rw [show q*(a*r) = a*(q*r) by ring,gauss_multiples ha']
  calc
    _ = ξ (a:ZMod q) * liftedGauss ξ r := by
      rw [liftedGauss,mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [show ((a*n:ℕ):ZMod q) = (a:ZMod q) * (n:ZMod q) from Nat.cast_mul a n,map_mul,mul_assoc,wave_cancel (NeZero.pos q) ha' hr' n]
    _ = _ := by simp only [liftedGauss_eq ξ hr',hiff,mul_ite,mul_zero]

private theorem induced_value {q m : ℕ} (χ : DirichletCharacter ℂ (q*m))
    (ξ : DirichletCharacter ℂ q) (he : ∀ n, (q*m).Coprime n → χ (n:ZMod (q*m)) = ξ (n:ZMod q))
    (n : ℕ) :
    χ (n:ZMod (q*m)) = (if m.Coprime n then (1:ℂ) else 0) * ξ (n:ZMod q) := by
  by_cases h : (q*m).Coprime n
  · rw [he n h,ite_eq_left (Nat.coprime_mul_iff_left.mp h).2,one_mul]
  have h₀ : ¬IsUnit (n:ZMod (q*m)) := fun hn => h ((ZMod.isUnit_iff_coprime n _).mp hn).symm
  rw [MulChar.map_nonunit _ h₀]
  by_cases hm : m.Coprime n
  · have hq : ¬IsUnit (n:ZMod q) := fun hn => h (Nat.coprime_mul_iff_left.mpr
      ⟨((ZMod.isUnit_iff_coprime n q).mp hn).symm,hm⟩)
    rw [MulChar.map_nonunit _ hq,mul_zero]
  · rw [ite_eq_right hm,zero_mul]

theorem gauss_induced {q m : ℕ} [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ (q*m)) (ξ : DirichletCharacter ℂ q)
    (he : ∀ n, (q*m).Coprime n → χ (n:ZMod (q*m)) = ξ (n:ZMod q)) :
    gaussSum χ ZMod.stdAddChar = (moebius m:ℂ) *
      (ξ (m:ZMod q) * gaussSum ξ ZMod.stdAddChar) := by
  have hm := NeZero.pos m
  rw [Gauss_as_wave,Nat.cast_mul]
  simp only [induced_value χ ξ he,factor_indicator hm,sum_filter,sum_mul,ite_mul,
    zero_mul,mul_assoc]
  rw [sum_comm]
  have hu (a : ℕ) (ha : a ∈ m.divisors) :
      (∑ n ∈ range (q*m), if a ∣ n then (moebius a:ℂ) *
         (ξ (n:ZMod q) * StrictPCE.Sieve.wave n (1 / ((q:ℝ)*m))) else 0) =
      (moebius a:ℂ) * (if a = m then ξ (a:ZMod q) * gaussSum ξ ZMod.stdAddChar else 0) := by
    rw [← sum_filter,← mul_sum,gauss_divisor hm ha ξ]
  have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m,hm.ne'⟩
  rw [sum_eq_single_of_mem m hmem]
  · rw [hu m hmem,ite_eq_left rfl]
  · intro a ha ham
    rw [hu a ha,ite_eq_right ham,mul_zero]

theorem gauss_induced_norm {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor := by
  have aux {q d : ℕ} [NeZero q] [NeZero d] (ξ : DirichletCharacter ℂ q)
      (χ : DirichletCharacter ℂ d) (hq : q ∣ d) (hp : ξ.IsPrimitive)
      (he : ∀ n, d.Coprime n → χ (n:ZMod d) = ξ (n:ZMod q)) :
      ‖gaussSum χ ZMod.stdAddChar‖ ≤ Real.sqrt q := by
    obtain ⟨m,hm⟩ := hq
    subst d
    let : NeZero m := ⟨fun h => (NeZero.ne (q*m)) (by rw [h,mul_zero])⟩
    rw [gauss_induced χ ξ he,norm_mul,norm_mul,DirichletCharacter.norm_gaussSum_stdAddChar hp]
    have hm' : ‖(moebius m:ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
      exact_mod_cast (abs_moebius_le_one (n := m))
    exact (mul_le_of_le_one_left (by positivity) hm').trans
      (mul_le_of_le_one_left (by positivity) (ξ.norm_le_one _))
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact aux χ.primitiveCharacter χ χ.conductor_dvd_level χ.primitiveCharacter_isPrimitive
    (fun _ hn => (primitive_apply χ hn).symm)

private theorem cosine_as_wave (d n : ℕ) :
    2 * (additive d 1 n:ℂ) = StrictPCE.Sieve.wave n (1/(d:ℝ)) + conj (StrictPCE.Sieve.wave n (1/(d:ℝ))) := by
  have he : StrictPCE.Sieve.wave n (1/(d:ℝ)) =
      Complex.exp (↑(2 * Real.pi * ((1:ℝ) * n / d)) * Complex.I) := by
    rw [StrictPCE.Sieve.wave,StrictPCE.Sieve.frequency]
    push_cast
    congr 1
    ring
  rw [he,Complex.add_conj,Complex.exp_ofReal_mul_I_re,additive,Nat.cast_one]
  norm_num

theorem charGauss_complex {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} (hc : χ ≠ 1) :
    2 * charGauss d χ = gaussSum χ⁻¹ ZMod.stdAddChar + conj (gaussSum χ ZMod.stdAddChar) := by
  have hh : χ⁻¹ ≠ 1 := inv_ne_one.mpr hc
  have hu : charGauss d χ = ∑ a ∈ range d, (additive d 1 a:ℂ) * χ⁻¹ (a:ZMod d) := by
    have he (a : ℕ) :
        (if d.Coprime a then ↑(additive d 1 a - principal d) * χ ((a:ZMod d)⁻¹) else 0) =
          ((additive d 1 a:ℂ) - (principal d:ℂ)) * χ⁻¹ (a:ZMod d) := by
      by_cases h : d.Coprime a
      · rw [ite_eq_left h,Complex.ofReal_sub,char_inverse χ h]
      · have ha : ¬IsUnit (a:ZMod d) := fun hp => h ((ZMod.isUnit_iff_coprime a d).mp hp).symm
        rw [ite_eq_right h,MulChar.map_nonunit _ ha,mul_zero]
    rw [charGauss,sum_filter]
    simp only [he,sub_mul,sum_sub_distrib]
    rw [← mul_sum,range_sum_zmod (fun a => χ⁻¹ a),MulChar.sum_eq_zero_of_ne_one hh,
      mul_zero,sub_zero]
  rw [hu,mul_sum,Gauss_as_wave,Gauss_as_wave,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have he : conj (χ (a:ZMod d)) = χ⁻¹ (a:ZMod d) := MulChar.star_apply' _ _
  rw [← mul_assoc,cosine_as_wave,map_mul,he]
  ring

theorem charGauss_conductor {d : ℕ} (hd : 0 < d) (χ : DirichletCharacter ℂ d) :
    ‖charGauss d χ‖ ≤ Real.sqrt χ.conductor := by
  let : NeZero d := ⟨hd.ne'⟩
  by_cases hc : χ = 1
  · rw [hc,charGauss_one hd,norm_zero]
    exact Real.sqrt_nonneg _
  have h := norm_add_le (gaussSum χ⁻¹ ZMod.stdAddChar) (conj (gaussSum χ ZMod.stdAddChar))
  rw [← charGauss_complex hc,norm_mul,Complex.norm_conj] at h
  have h₁ := gauss_induced_norm χ⁻¹
  rw [DirichletCharacter.conductor_inv] at h₁
  norm_num at h
  linarith only [h,h₁,gauss_induced_norm χ]

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleConductor
section
noncomputable section

open Finset StrictPCE.Sieve

open ArithmeticFunction hiding log

open scoped Classical

namespace StrictPCE.Coefficient.Rectangle

def conductors (d : ℕ) := d.divisors.filter (fun q => 1 < q)

def raised (d : ℕ) {q : ℕ} (ξ : DirichletCharacter ℂ q) : DirichletCharacter ℂ d :=
  if h : q ∣ d then DirichletCharacter.changeLevel h ξ else 1

theorem raised_conductor {d q : ℕ} [NeZero d] (hq : q ∣ d)
    {ξ : DirichletCharacter ℂ q} (hp : ξ.IsPrimitive) :
    (raised d ξ).conductor = q := by
  rw [raised,dite_eq_left hq,DirichletCharacter.conductor_changeLevel]
  exact hp

theorem by_conductor {d : ℕ} (hd : 0 < d) (F : DirichletCharacter ℂ d → ℂ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1, F χ) =
      ∑ q ∈ conductors d, ∑ ξ ∈ primitives q, F (raised d ξ) := by
  let : NeZero d := ⟨hd.ne'⟩
  letI : DecidableEq (DirichletCharacter ℂ d) := fun a b => Classical.propDecidable (a = b)
  let s := (conductors d).sigma primitives
  have hs (i : Σ q : ℕ, DirichletCharacter ℂ q) (hi : i ∈ s) :
      i.1 ∣ d ∧ 1 < i.1 ∧ i.2.IsPrimitive := by
    obtain ⟨hq,hp⟩ := mem_sigma.mp hi
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    exact ⟨(Nat.mem_divisors.mp hq).1,hq',(mem_filter.mp hp).2⟩
  symm
  rw [sum_sigma' (σ := fun q : ℕ => DirichletCharacter ℂ q)]
  refine sum_bij (fun i _ => raised d i.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hq,hq',hp⟩ := hs i hi
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro he
    have hu := raised_conductor hq hp
    rw [he,DirichletCharacter.conductor_one] at hu
    exact hq'.ne hu
  · rintro ⟨q,ξ⟩ hi ⟨r,η⟩ hj he
    obtain ⟨hq,_,hp⟩ := hs _ hi
    obtain ⟨hr,_,hp'⟩ := hs _ hj
    have heq : q = r := (raised_conductor hq hp).symm.trans
      ((congrArg DirichletCharacter.conductor he).trans (raised_conductor hr hp'))
    subst r
    change raised d ξ = raised d η at he
    simp only [raised,dite_eq_left hq] at he
    have hξη := DirichletCharacter.changeLevel_injective hq he
    exact congrArg (fun z : DirichletCharacter ℂ q =>
      (⟨q,z⟩ : Σ n : ℕ, DirichletCharacter ℂ n)) hξη
  · intro χ hχ
    have hc := χ.conductor_dvd_level
    have hp : 1 < χ.conductor := by
      have hn := χ.conductor_ne_zero
      have hne := mt χ.eq_one_iff_conductor_eq_one.mpr (mem_erase.mp hχ).1
      omega
    refine ⟨⟨χ.conductor,χ.primitiveCharacter⟩,mem_sigma.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hc,hd.ne'⟩,hp⟩,
        mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩⟩,?_⟩
    change raised d χ.primitiveCharacter = χ
    rw [raised,dite_eq_left hc,DirichletCharacter.changeLevel_primitiveCharacter]

theorem primitive_self {q : ℕ} {ξ : DirichletCharacter ℂ q}
    (hp : ξ.IsPrimitive) (n : ℕ) : ξ.primitiveCharacter (n:ZMod ξ.conductor) = ξ (n:ZMod q) := by
  by_cases hc : q.Coprime n
  · exact primitive_apply ξ hc
  have hn : ¬IsUnit (n:ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime n q).mp h).symm
  have hm : ¬IsUnit (n:ZMod ξ.conductor) := by rw [show ξ.conductor = q from hp]; exact hn
  rw [MulChar.map_nonunit _ hm,MulChar.map_nonunit _ hn]

theorem raised_mass {d q : ℕ} [NeZero d] (hq : q ∣ d)
    {ξ : DirichletCharacter ℂ q} (hp : ξ.IsPrimitive) (g : ℝ → ℝ) (R : ℝ) :
    primitiveMass g d R (raised d ξ) = charMass g q R ξ := by
  rw [raised,dite_eq_left hq,primitiveMass,charMass,charMass]
  refine sum_congr rfl fun n _ => ?_
  have h := DirichletCharacter.primitiveCharacter_changeLevel_apply hq ξ (n:ℤ)
  simp only [Int.cast_natCast] at h
  rw [h,primitive_self hp n]

theorem raised_apply {d q : ℕ} (hq : q ∣ d) (ξ : DirichletCharacter ℂ q) (n : ℕ) :
    raised d ξ (n:ZMod d) =
      (if (d/q).Coprime n then (1:ℂ) else 0) * ξ (n:ZMod q) := by
  rw [raised,dite_eq_left hq]
  by_cases hc : d.Coprime n
  · have hm : (d/q).Coprime n := hc.of_dvd_left (Nat.div_dvd_of_dvd hq)
    have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' ξ hq (a := (n:ℤ)) hc.symm.isCoprime
    simpa only [Int.cast_natCast,ite_eq_left hm,one_mul] using h
  · have hu : ¬IsUnit (n:ZMod d) := fun h => hc ((ZMod.isUnit_iff_coprime n d).mp h).symm
    rw [MulChar.map_nonunit _ hu]
    by_cases hm : (d/q).Coprime n
    · have ht : ¬IsUnit (n:ZMod q) := by
        intro ht
        apply hc
        have he := Nat.coprime_mul_iff_left.mpr ⟨((ZMod.isUnit_iff_coprime n q).mp ht).symm,hm⟩
        rwa [Nat.mul_div_cancel' hq] at he
      rw [MulChar.map_nonunit _ ht,mul_zero]
    · rw [ite_eq_right hm,zero_mul]

def denominators (T : ℝ) :=
  (Icc 1 ⌊Real.sqrt T⌋₊).filter fun d : ℕ =>
    Squarefree d ∧ 3/10 < Real.log d / Real.log T ∧ Real.log d / Real.log T < 29/60

def numerators (T : ℝ) :=
  (Icc 1 ⌊Real.sqrt T⌋₊).filter fun k : ℕ =>
    1/60 < Real.log k / Real.log T ∧ Real.log k / Real.log T < 1/10

theorem support_factor (T : ℝ) :
    support T = (denominators T ×ˢ numerators T).filter fun i => i.1.Coprime i.2 := by
  ext i
  simp only [support,denominators,numerators,mem_filter,mem_product]
  tauto

def levelRow (g : ℝ → ℝ) (T : ℝ) (d : ℕ) (χ : DirichletCharacter ℂ d) :=
  ∑ k ∈ numerators T, χ (k:ZMod d) * primitiveMass g d (primeScale T (d,k)) χ

theorem primitive_rows (g : ℝ → ℝ) (T : ℝ) :
    (∑ i ∈ support T, charValue i (primitiveMass g i.1 (primeScale T i))) =
      ∑ d ∈ denominators T, (principal d:ℂ) / (d.totient:ℂ) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
          charGauss d χ * levelRow g T d χ := by
  rw [support_factor,sum_filter,sum_product]
  refine sum_congr rfl fun d _ => ?_
  simp only [levelRow,mul_sum]
  rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ d)).erase 1)]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : d.Coprime k
  · simp only [ite_eq_left hk,charValue,mul_sum,mul_assoc]
  · have hu : ¬IsUnit (k:ZMod d) := fun h => hk ((ZMod.isUnit_iff_coprime k d).mp h).symm
    simp only [ite_eq_right hk,MulChar.map_nonunit _ hu,zero_mul,mul_zero,sum_const_zero]

def divisorRow (g : ℝ → ℝ) (T : ℝ) (d ℓ : ℕ)
    {q : ℕ} (ξ : DirichletCharacter ℂ q) :=
  ∑ k ∈ numerators T with ℓ ∣ k,
    ξ (k:ZMod q) * charMass g q (primeScale T (d,k)) ξ

theorem raised_row {d q : ℕ} [NeZero d] (hq : q ∣ d)
    {ξ : DirichletCharacter ℂ q} (hp : ξ.IsPrimitive) (g : ℝ → ℝ) (T : ℝ) :
    levelRow g T d (raised d ξ) =
      ∑ ℓ ∈ (d/q).divisors, (moebius ℓ:ℂ) * divisorRow g T d ℓ ξ := by
  have hn := NeZero.pos d
  have hp' : 0 < d/q := Nat.div_pos (Nat.le_of_dvd hn hq)
    (Nat.pos_of_dvd_of_pos hq hn)
  rw [levelRow]
  simp only [raised_mass hq hp,raised_apply hq,factor_indicator hp',divisorRow,sum_filter,
    sum_mul,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero,mul_assoc]
  rw [sum_comm]

def conductorTotal (g : ℝ → ℝ) (T : ℝ) :=
  ∑ d ∈ denominators T, (principal d:ℂ) / (d.totient:ℂ) *
    ∑ q ∈ conductors d, ∑ ξ ∈ primitives q, charGauss d (raised d ξ) *
      ∑ ℓ ∈ (d/q).divisors, (moebius ℓ:ℂ) * divisorRow g T d ℓ ξ

set_option maxHeartbeats 900000 in
theorem primitiveMean_eq (g : ℝ → ℝ) (T : ℝ) :
    primitiveMean g T = conductorTotal g T / (↑(T * (Real.log T)^2) : ℂ) := by
  rw [primitiveMean,primitive_rows,conductorTotal]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  let : NeZero d := ⟨hd'.ne'⟩
  rw [by_conductor hd']
  congr 1
  refine sum_congr rfl fun q hq => sum_congr rfl fun ξ hξ => ?_
  rw [raised_row (Nat.mem_divisors.mp (mem_filter.mp hq).1).1 (mem_filter.mp hξ).2]

def conductorEnvelope (g : ℝ → ℝ) (T : ℝ) :=
  ∑ d ∈ denominators T, 1 / (d.totient:ℝ)^2 *
    ∑ q ∈ conductors d, Real.sqrt q *
      ∑ ξ ∈ primitives q, ∑ ℓ ∈ (d/q).divisors, ‖divisorRow g T d ℓ ξ‖

theorem conductorTotal_bound (g : ℝ → ℝ) (T : ℝ) :
    ‖conductorTotal g T‖ ≤ conductorEnvelope g T := by
  rw [conductorTotal,conductorEnvelope]
  refine norm_sum_le_of_le _ fun d hd => ?_
  have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hsf := (mem_filter.mp hd).2.1
  let : NeZero d := ⟨hd'.ne'⟩
  have hm : |(moebius d:ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree hsf
  have hfac : ‖(principal d:ℂ) / (d.totient:ℂ)‖ = 1 / (d.totient:ℝ)^2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,principal,abs_div,
      hm,abs_of_nonneg (Nat.cast_nonneg d.totient),div_div,sq]
  rw [norm_mul,hfac]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine norm_sum_le_of_le _ fun q hq => ?_
  rw [mul_sum]
  refine norm_sum_le_of_le _ fun ξ hξ => ?_
  have hdq := (Nat.mem_divisors.mp (mem_filter.mp hq).1).1
  have hh := charGauss_conductor hd' (raised d ξ)
  rw [raised_conductor hdq (mem_filter.mp hξ).2] at hh
  rw [norm_mul]
  refine mul_le_mul hh ?_ (norm_nonneg _) (Real.sqrt_nonneg _)
  refine norm_sum_le_of_le _ fun ℓ _ => ?_
  rw [norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast abs_moebius_le_one (n := ℓ))

open Filter

open scoped Topology

def ConductorCancellation (g : ℝ → ℝ) : Prop :=
  Tendsto (fun T => conductorEnvelope g T / (T * (Real.log T)^2)) atTop (𝓝 0)

theorem primitive_of_conductor {g : ℝ → ℝ} (hc : ConductorCancellation g) :
    Tendsto (primitiveMean g) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ hc
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have ht := zero_lt_one.trans hT
  rw [primitiveMean_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ T * (Real.log T)^2)]
  exact div_le_div_of_nonneg_right (conductorTotal_bound g T) (by positivity)

end StrictPCE.Coefficient.Rectangle
end
end

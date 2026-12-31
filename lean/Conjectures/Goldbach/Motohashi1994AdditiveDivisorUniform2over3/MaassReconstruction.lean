import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.FourierModes
-- SPDX-License-Identifier: Apache-2.0

/-! Reconstruct smooth functions on the upper half-plane. The
full spectral gap eliminates the remaining constant mode. -/

/-! ## Joint Lift -/

section
/-! Reconstruction on the upper half-plane, with a separate zero mode.
The reconstruction uses the Fourier uniqueness bridge for the modular surface
from Erdos287.TauCetiPort.SmoothBridge. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open Erdos287.TauCetiPort Erdos287.TauCetiPort.Smooth
open scoped ContDiff

variable {T : ℝ} {u : Surface} {χ : Operators → ℂ}

def waveSum (T : ℝ) (u : Surface) (χ : Operators → ℂ) (z : UpperHalfPlane) :=
  (√z.im : ℂ) * synthesis (raw T u) (spectralOrder (laplace χ)) z

def mode (T : ℝ) (u : Surface) (χ : Operators → ℂ) (n : ℤ) (y : ℝ) :=
  raw T u n * radial (laplace χ) n y

lemma Normalized.wave_smooth (h : Normalized T u χ) : CoordinateSmooth (waveSum T u χ) := by
  obtain ⟨C,hC,hg⟩ := h.raw_linear
  intro z
  have hK := (synthesis_smooth hC hg (raw_zero T u) (spectralOrder (laplace χ))
    (half_pos z.im_pos)).contDiffAt (x := (z:ℂ))
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by dsimp;linarith [z.im_pos]))
  have hR : ContDiffAt ℝ ∞ (fun w : ℂ => (√w.im : ℂ)) (z : ℂ) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (z:ℂ)
      ((Real.contDiffAt_sqrt z.im_pos.ne').comp (z:ℂ) Complex.imCLM.contDiff.contDiffAt)
  apply (hR.mul hK).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
    (Set.mem_ofPred.mpr z.im_pos)] with w hw
  simp only [waveSum,UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  rfl

lemma Normalized.wave_series (h : Normalized T u χ) (z : UpperHalfPlane) :
    waveSum T u χ z = ∑' n : ℤ, mode T u χ n z.im * phase n z.re := by
  obtain ⟨C,hC,hg⟩ := h.raw_linear
  rw [waveSum,synthesis_eq hC hg (raw_zero T u) _ z.im_pos,← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [mode,radial,bandFourierFrequency,UpperHalfPlane.coe_im,UpperHalfPlane.coe_re]
  ring

lemma Normalized.mode_summable (h : Normalized T u χ) {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℤ => ‖mode T u χ n y‖ := by
  obtain ⟨C,hC,hg⟩ := h.raw_linear
  have e := Summable.mul_left ‖(√y:ℂ)‖
    (synthesis_summable hC hg (raw_zero T u) (spectralOrder (laplace χ)) hy)
  simp only [mode,radial,bandFourierFrequency,norm_mul] at e ⊢
  simpa only [mul_left_comm (√y:ℂ),mul_left_comm ‖(√y:ℂ)‖] using e

lemma Normalized.wave_periodic (h : Normalized T u χ) :
    ∀ (k : ℤ) z, waveSum T u χ ((k:ℝ) +ᵥ z) = waveSum T u χ z :=
  SmoothBridge.periodic_of_eq_phase_series (mode T u χ) h.wave_series

lemma Normalized.wave_coefficient (h : Normalized T u χ) {y : ℝ} (hy : 0 < y) (n : ℤ) :
    heightFourierCoefficient (waveSum T u χ) n y = mode T u χ n y :=
  SmoothBridge.heightFourierCoefficient_eq_of_phase_series (mode T u χ)
    h.wave_series hy (h.mode_summable hy) n

def ZeroProfile (r : ℝ) (c : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ c (Ioi 0) ∧
  (∀ y, 0 < y → iteratedDeriv 2 c y = ((-r / y^2:ℝ):ℂ)*c y) ∧
  ∀ b : ℝ, 0 < b → IntegrableOn (fun y : ℝ => ‖c y / (y:ℂ)‖^2) (Ici b)

lemma Joint.constant_profile (h : Joint u χ) :
    ∃ c : ℝ → ℂ, ZeroProfile (laplace χ) c ∧
      ∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u) 0 y = c y := by
  have hd := LinearPMap.mem_domain_of_mem_graph h.graph
  have he := ((LinearPMap.image_iff hd).mpr h.graph).symm
  obtain ⟨c,hc,e,d,a⟩ := surfaceEigenvector_fourier_exists_smooth one_pos ⟨u,hd⟩ _ he 0
  refine ⟨c,⟨hc,?_,a⟩,e⟩
  intro y hy
  simpa only [Int.cast_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_sub,neg_div] using d y hy

lemma Normalized.reconstruction (h : Normalized T u χ) :
    ∃ c : ℝ → ℂ, ZeroProfile (laplace χ) c ∧
    (fun z : UpperHalfPlane => waveSum T u χ z + c z.im) =ᵐ[volume] surfaceL2Lift u ∧
    ∀ (g : effectiveGamma0 1) (z : UpperHalfPlane),
      waveSum T u χ (g • z) + c (g • z).im = waveSum T u χ z + c z.im := by
  obtain ⟨c,hc,he⟩ := h.constant_profile
  let F : UpperHalfPlane → ℂ := fun z => waveSum T u χ z + c z.im
  have hf : Continuous F := h.wave_smooth.continuous.add
    (hc.1.continuousOn.comp_continuous UpperHalfPlane.continuous_im fun z => z.im_pos)
  refine ⟨c,hc,SmoothBridge.ae_eq_and_invariant_of_fourier one_pos u hf ?_ ?_⟩
  · intro k z
    simp only [h.wave_periodic,UpperHalfPlane.vadd_im]
  intro n
  by_cases hn : n = 0
  · subst n
    filter_upwards [he] with y hy p
    rw [hy p,heightFourierCoefficient_add_height h.wave_smooth.continuous c _ p,
      h.wave_coefficient p,mode,raw_zero,zero_mul,zero_add,ite_eq_left rfl]
  · filter_upwards [h.whittaker hn] with y hy p
    rw [heightFourierCoefficient_add_height h.wave_smooth.continuous c _ p,
      h.wave_coefficient p,ite_eq_right hn,add_zero,hy p,mode]

end UniformDivisor.Spectral
end
end

/-! ## Euler Energy -/

section
/-! A conserved energy for the constant Fourier mode. It is nonnegative in
the principal spectrum, including the endpoint 1/4. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare

namespace EulerEnergy

def d (c : ℝ → ℂ) (y : ℝ) := y • deriv c y - (1/2:ℝ) • c y
def E (k : ℝ) (c : ℝ → ℂ) (y : ℝ) := (‖d c y‖^2+k*‖c y‖^2)/y
def W (c : ℝ → ℂ) (y : ℝ) := inner ℝ (c y) (d c y)/y
def A (c : ℝ → ℂ) (y : ℝ) := ‖c y‖^2/y
def L (c : ℝ → ℂ) (y : ℝ) := ‖c y / (y:ℂ)‖^2

variable {r y : ℝ} {c : ℝ → ℂ}

lemma c_deriv (h : ZeroProfile r c) (hy : 0 < y) :
    HasDerivAt c (y⁻¹ • d c y + (1/(2*y):ℝ) • c y) y := by
  have hc := ((h.1.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt
    (by simp)).hasDerivAt
  convert hc using 1
  rw [d,smul_sub,inv_smul_smul₀ hy.ne',smul_smul,
    show y⁻¹*(1/2) = 1/(2*y) by ring,sub_add_cancel]

lemma d_deriv (h : ZeroProfile r c) (hy : 0 < y) :
    HasDerivAt (d c) ((1/(2*y):ℝ) • d c y - ((r-1/4)/y) • c y) y := by
  have hc : ContDiffOn ℝ 2 c (Ioi 0) := h.1.of_le (by simp)
  have hd : ContDiffOn ℝ 1 (deriv c) (Ioi 0) :=
    hc.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have ht := ((hd.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  rw [← iteratedDeriv_two_eq,h.2.1 y hy,← Complex.real_smul] at ht
  have hv := ((hc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  have e := ((hasDerivAt_id' y).smul ht).sub (hv.const_smul (1/2:ℝ))
  unfold d
  convert e using 1
  simp only [one_smul,smul_sub,smul_smul]
  simp only [Complex.real_smul]
  push_cast
  have hne : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp
  ring

lemma E_deriv (h : ZeroProfile r c) (hy : 0 < y) :
    HasDerivAt (E (r-1/4) c) 0 y := by
  have a := (d_deriv h hy).norm_sq
  have b := (c_deriv h hy).norm_sq.const_mul (r-1/4)
  convert (a.add b).div (hasDerivAt_id' y) hy.ne' using 1 <;> try rfl
  simp only [Pi.add_apply,inner_sub_right,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm (c y)]
  field_simp
  ring

lemma E_fixed (h : ZeroProfile r c) (hy : 0 < y) :
    E (r-1/4) c y = E (r-1/4) c 1 := by
  exact (isOpen_Ioi (a:=(0:ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun z hz => (E_deriv h hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (E_deriv h hz).deriv) hy (show (0:ℝ) < 1 by norm_num)

lemma W_deriv (h : ZeroProfile r c) (hy : 0 < y) :
    HasDerivAt (W c) (E (r-1/4) c 1 * y⁻¹ - 2*(r-1/4)*L c y) y := by
  have a := (c_deriv h hy).inner ℝ (d_deriv h hy)
  convert a.div (hasDerivAt_id' y) hy.ne' using 1 <;> try rfl
  rw [← E_fixed h hy,E,L,norm_div,Complex.norm_of_nonneg hy.le]
  simp only [inner_sub_right,inner_add_left,inner_smul_right,inner_smul_left,
    RCLike.conj_to_real,real_inner_self_eq_norm_sq]
  field_simp
  ring

lemma A_deriv (h : ZeroProfile r c) (hy : 0 < y) :
    HasDerivAt (A c) (2*W c y/y) y := by
  convert (c_deriv h hy).norm_sq.div (hasDerivAt_id' y) hy.ne' using 1 <;> try rfl
  rw [W,inner_add_right,inner_smul_right,inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp
  ring

end EulerEnergy
end UniformDivisor.Spectral
end
end

/-! ## Zero Principal -/

section
/-! The principal and limiting principal spectrum have no constant mode in
the square-integrable eigenspace. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Filter MeasureTheory Set
namespace EulerEnergy

variable {r y : ℝ} {c : ℝ → ℂ}

lemma no_positive_tail (h : ZeroProfile r c) (hy : 0 < y)
    (hm : ∀ x, y ≤ x → 0 ≤ W c x) : c y = 0 := by
  have ha (x : ℝ) (hx : x ∈ Ici y) := A_deriv h (lt_of_lt_of_le hy hx)
  have m : MonotoneOn (A c) (Ici y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici y)
    · exact fun x hx => (ha x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (ha x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have b : y ≤ x := interior_subset hx
      rw [(ha x b).deriv]
      exact div_nonneg (mul_nonneg (by norm_num) (hm x b)) (hy.le.trans b)
  by_contra hn
  have ap : 0 < A c y := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) hy
  have hl : IntegrableOn (L c) (Ioi y) := (h.2.2 y hy).mono_set Ioi_subset_Ici_self
  apply not_integrableOn_Ioi_inv (a:=y)
  apply (hl.const_mul (A c y)⁻¹).mono' (by measurability)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : y < x := hx
  have xp := hy.trans hx'
  change ‖x⁻¹‖ ≤ (A c y)⁻¹*L c x
  rw [Real.norm_of_nonneg (inv_nonneg.mpr xp.le),le_inv_mul_iff₀ ap]
  apply (mul_le_mul_of_nonneg_right (m (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx'.le) hx'.le) (inv_nonneg.mpr xp.le)).trans_eq
  rw [A,L,norm_div,Complex.norm_of_nonneg xp.le]
  field_simp

lemma W_identity (h : ZeroProfile r c) (hy : 1 ≤ y) :
    W c y-W c 1 = E (r-1/4) c 1 * log y - 2*(r-1/4)*(∫ x in (1:ℝ)..y, L c x) := by
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 1 y :=
    ContinuousOn.intervalIntegrable_of_Icc hy
      (fun _ a => (continuousAt_inv₀ (zero_lt_one.trans_le a.1).ne').continuousWithinAt)
  have hl : IntervalIntegrable (L c) volume 1 y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
      ((h.2.2 1 zero_lt_one).mono_set fun _ a => a.1.le)
  have a := hi.const_mul (E (r-1/4) c 1)
  have b := hl.const_mul (2*(r-1/4))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=W c) (fun x hx =>
    W_deriv h (zero_lt_one.trans_le (show (1:ℝ) ≤ x by
      rw [uIcc_of_le hy] at hx
      exact hx.1))) (a.sub b)
  rw [← e,intervalIntegral.integral_sub a b,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hy),
    div_one]

lemma E_nonpos (h : ZeroProfile r c) (hr : 1/4 ≤ r) : E (r-1/4) c 1 ≤ 0 := by
  by_contra! g
  have v := Real.tendsto_log_atTop.const_mul_atTop g
  let B := ∫ x in Ici (1:ℝ), L c x
  have w : ∀ᶠ x in atTop, 0 < W c x := by
    filter_upwards [eventually_ge_atTop (1:ℝ),v.eventually
      (eventually_gt_atTop (2*(r-1/4)*B - W c 1))] with x hx ht
    have b : (∫ t in (1:ℝ)..x, L c t) ≤ B := by
      rw [intervalIntegral.integral_of_le hx]
      exact setIntegral_mono_set (show IntegrableOn (L c) (Ici 1) volume from h.2.2 1 zero_lt_one)
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ a => a.1.le)
    have s := mul_le_mul_of_nonneg_left b (show 0 ≤ 2*(r-1/4) by linarith)
    change 2*(r-1/4)*B - W c 1 < E (r-1/4) c 1 * log x at ht
    linarith only [W_identity h hx,s,ht]
  obtain ⟨Y,a⟩ := eventually_atTop.1 (w.and (eventually_gt_atTop (0:ℝ)))
  have t := no_positive_tail h (a Y le_rfl).2 (fun x hx => (a x hx).1.le)
  have f := (a Y le_rfl).1
  rw [W,t,inner_zero_left,zero_div] at f
  exact lt_irrefl _ f

end EulerEnergy

open EulerEnergy in
theorem ZeroProfile.principal {r : ℝ} {c : ℝ → ℂ} (h : ZeroProfile r c)
    (hr : 1/4 ≤ r) {y : ℝ} (hy : 0 < y) : c y = 0 := by
  apply no_positive_tail h hy
  intro x hx
  have xp := hy.trans_le hx
  have a := (E_fixed h xp).trans_le (E_nonpos h hr)
  rw [E,div_le_iff₀ xp,zero_mul] at a
  have k := mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg ‖c x‖)
  have z : d c x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (d c x)])
  rw [W,z,inner_zero_right,zero_div]

end UniformDivisor.Spectral
end
end

/-! ## Whittaker Lead -/

section
/-! Control of the non-leading modes above height one half. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open Erdos287.TauCetiPort.SmoothBridge

def firstK (r y : ℝ) := √y * SpectralKernel.K (spectralOrder r).re (2*π*y)

lemma firstK_pos (r : ℝ) {y : ℝ} (hy : 0 < y) : 0 < firstK r y :=
  mul_pos (sqrt_pos_of_pos hy) (SpectralKernel.K_pos _ (by positivity))

lemma K_step (r : ℝ) {x y : ℝ} (hx : 0 < x) (he : x ≤ y) :
    SpectralKernel.K r y ≤ exp (x-y) * SpectralKernel.K r x := by
  have h (v : ℝ) : SpectralKernel.integrand r y v ≤ exp (x-y) * SpectralKernel.integrand r x v := by
    rw [SpectralKernel.integrand,SpectralKernel.integrand,← mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_right _ (cosh_pos _).le
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (one_le_cosh v))])
  simpa only [integral_const_mul,SpectralKernel.K] using integral_mono
    (SpectralKernel.integrable_integrand r (hx.trans_le he))
    ((SpectralKernel.integrable_integrand r hx).const_mul (exp (x-y))) h

lemma factor_pi : exp (-π) ≤ 1/16 := by
  rw [exp_neg,one_div,inv_le_inv₀ (by positivity) (by norm_num)]
  apply le_trans _ (exp_le_exp.mpr pi_gt_three.le)
  rw [show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num,exp_nat_mul]
  exact (show 16 ≤ (2.7182818283:ℝ)^3 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)

lemma firstK_two (r : ℝ) : firstK r 2 ≤ firstK r (1/2)/8 := by
  have h : SpectralKernel.K (spectralOrder r).re (2*π*2) ≤
      (1/16) * SpectralKernel.K (spectralOrder r).re (2*π*(1/2)) := by
    apply (K_step _ (by positivity : 0 < 2*π*(1/2)) (by linarith [pi_pos])).trans
    exact mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr (by linarith [pi_pos])).trans factor_pi) (SpectralKernel.K_pos _ (by positivity)).le
  have e : √(2:ℝ) = 2*√(1/2:ℝ) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by norm_num),sq_sqrt (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans_eq (by rw [e,firstK];ring)

lemma radial_upper (r : ℝ) {y : ℝ} (hy : 1/2 ≤ y) (n : ℕ) :
    ‖radial r (n+1:ℕ) y‖ ≤ firstK r y * (1/16:ℝ)^n := by
  have yp : 0 < y := by linarith
  have a : 2*π*y ≤ 2*π*((n:ℝ)+1)*y := by nlinarith [show 0 ≤ 2*π*n*y by positivity]
  have b : exp (2*π*y-2*π*((n:ℝ)+1)*y) ≤ (1/16:ℝ)^n := by
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le factor_pi n)
    rw [← exp_nat_mul, exp_le_exp]
    nlinarith [mul_nonneg (show 0 ≤ π*n by positivity) (sub_nonneg.mpr hy)]
  rw [radial,bandFourierFrequency,norm_mul,Complex.norm_of_nonneg (sqrt_nonneg _)]
  rw [Int.natAbs_natCast,Nat.cast_add,Nat.cast_one,firstK,mul_assoc (√y)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  exact (BesselTransform.norm_K_le_realK _ (by positivity)).trans
    ((K_step _ (by positivity) a).trans (by
      rw [mul_comm _ ((1/16:ℝ)^n)]
      exact mul_le_mul_of_nonneg_right b (SpectralKernel.K_pos _ (by positivity)).le))

def plusTerm (v : ℕ → ℂ) (r x y : ℝ) (n : ℕ) :=
  v (n+1) * radial r (n+1:ℕ) y * phase (n+1:ℕ) x

def plusSeries (v : ℕ → ℂ) (r x y : ℝ) := ∑' n : ℕ, plusTerm v r x y n

lemma plusTerm_bound {T : ℝ} {u : Surface} {χ : Operators → ℂ} (h : Normalized T u χ)
    (r x : ℝ) {y : ℝ} (hy : 1/2 ≤ y) (n : ℕ) :
    ‖plusTerm (seen T u) r x y n‖ ≤ firstK r y * (1/4:ℝ)^n := by
  have a : (↑(n+1:ℕ):ℝ)^2 ≤ (4:ℝ)^n := by
    have b : (↑(n+1:ℕ):ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n))
    apply (pow_le_pow_left₀ (by positivity) b 2).trans_eq
    rw [← pow_mul,mul_comm n,pow_mul]
    norm_num
  rw [plusTerm,norm_mul,phase_norm,mul_one,norm_mul]
  apply (mul_le_mul ((h.seen_square _).trans a) (radial_upper r hy n)
    (norm_nonneg _) (by positivity)).trans_eq
  rw [mul_left_comm,← mul_pow]
  norm_num

lemma plusSeries_lead {T : ℝ} {u : Surface} {χ : Operators → ℂ} (h : Normalized T u χ)
    {r : ℝ} (hr : r ≤ 1/4) (x : ℝ) {y : ℝ} (hy : 1/2 ≤ y) :
    ‖plusSeries (seen T u) r x y - (firstK r y:ℂ)*phase 1 x‖ ≤ firstK r y / 3 := by
  have t := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ) < 1)).mul_left (firstK r y)
  have s := Summable.of_norm_bounded t (plusTerm_bound h r x hy)
  have e : plusTerm (seen T u) r x y 0 = (firstK r y:ℂ)*phase 1 x := by
    simp [plusTerm,h.first_value,radial,bandFourierFrequency,firstK,spectralOrder_of_le hr,
      BesselTransform.K_ofReal]
  rw [plusSeries,s.tsum_eq_zero_add,e,add_sub_cancel_left]
  have b (n : ℕ) := plusTerm_bound h r x hy (n+1)
  have ts := (summable_nat_add_iff 1).mpr t
  apply (norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr s).norm).trans
  apply (Summable.tsum_le_tsum b ((summable_nat_add_iff 1).mpr s).norm ts).trans_eq
  have q := t.tsum_eq_zero_add
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at q
  rw [pow_zero,mul_one] at q
  linarith only [q]

end UniformDivisor.Spectral
end
end

/-! ## Signed Wave -/

section
/-! Separation of signs and the equation induced by inversion. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open Erdos287.TauCetiPort.SmoothBridge

lemma phase_reflection (n : ℤ) (x : ℝ) : phase (-n) x = phase n (-x) := by
  simp only [phase,Int.cast_neg,Complex.ofReal_neg]
  ring_nf

lemma radial_reflection (r : ℝ) (n : ℤ) (y : ℝ) : radial r (-n) y = radial r n y := by
  simp [radial,bandFourierFrequency]

lemma split_signs {f : ℤ → ℂ} (h : Summable f) (h0 : f 0 = 0) :
    ∑' n, f n = (∑' n : ℕ, f (↑(n+1:ℕ):ℤ)) + ∑' n : ℕ, f (-(↑(n+1:ℕ):ℤ)) := by
  rw [tsum_int_eq_zero_add_tsum_pnat h,h0,zero_add,
    tsum_pnat_eq_tsum_succ (f:=fun k => f k),
    tsum_pnat_eq_tsum_succ (f:=fun k => f (-↑k))]

variable {T : ℝ} {u : Surface} {χ : Operators → ℂ}

lemma Normalized.signed_wave (h : Normalized T u χ) (z : UpperHalfPlane) :
    waveSum T u χ z =
      raw T u 1 * plusSeries (seen T u) (laplace χ) z.re z.im +
      raw T u (-1) * plusSeries (seen T u) (laplace χ) (-z.re) z.im := by
  have s : Summable (fun n : ℤ => mode T u χ n z.im * phase n z.re) := by
    apply Summable.of_norm
    simpa only [norm_mul,phase_norm,mul_one] using h.mode_summable z.im_pos
  rw [h.wave_series,split_signs s (by simp [mode,raw_zero]),plusSeries,plusSeries,
    ← tsum_mul_left,← tsum_mul_left]
  congr 1
  · apply tsum_congr
    intro n
    rw [mode,h.raw_pos,plusTerm]
    ring
  · apply tsum_congr
    intro n
    rw [mode,h.raw_neg,radial_reflection,phase_reflection,plusTerm]
    ring

def ModS (F : UpperHalfPlane → ℂ) : Prop :=
  ∀ z : UpperHalfPlane, F (ModularGroup.S • z) = F z

lemma modular_inversion {F : UpperHalfPlane → ℂ}
    (h : ∀ (g : effectiveGamma0 1) z, F (g • z) = F z) : ModS F := by
  intro z
  have m : ModularGroup.S ∈ CongruenceSubgroup.Gamma0 1 :=
    CongruenceSubgroup.Gamma0_mem.mpr (Subsingleton.elim ..)
  exact (congrArg F (gammaEffectiveProjection_smul ⟨_,m⟩ z)).symm.trans
    (h (gammaEffectiveProjection 1 ⟨_,m⟩) z)

lemma ModS.coords {F : UpperHalfPlane → ℂ} (h : ModS F) {x y a b : ℝ}
    (hy : 0 < y) (hb : 0 < b) (hr : x*a-y*b = -1) (hi : x*b+y*a = 0) :
    F (horocyclePoint x y hy) = F (horocyclePoint a b hb) := by
  have m : ModularGroup.S • horocyclePoint x y hy = horocyclePoint a b hb := by
    rw [UpperHalfPlane.modular_S_smul]
    apply UpperHalfPlane.ext
    change (-(⟨x,y⟩:ℂ))⁻¹ = ⟨a,b⟩
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [mul_neg]
    apply Complex.ext <;> simp only [Complex.neg_re,Complex.mul_re,Complex.one_re,Complex.neg_im,Complex.mul_im,Complex.one_im] <;> linarith
  exact (h _).symm.trans (congrArg F m)

lemma Normalized.signed_inversion (h : Normalized T u χ) {c : ℝ → ℂ}
    (m : ModS (fun z => waveSum T u χ z + c z.im)) {x y a b : ℝ}
    (hy : 0 < y) (hb : 0 < b) (hr : x*a-y*b = -1) (hi : x*b+y*a = 0) :
    raw T u 1 * plusSeries (seen T u) (laplace χ) x y +
      raw T u (-1) * plusSeries (seen T u) (laplace χ) (-x) y + c y =
    raw T u 1 * plusSeries (seen T u) (laplace χ) a b +
      raw T u (-1) * plusSeries (seen T u) (laplace χ) (-a) b + c b := by
  simpa only [h.signed_wave,horocyclePoint_re,horocyclePoint_im] using m.coords hy hb hr hi

lemma plusSeries_periodic (v : ℕ → ℂ) (r x y : ℝ) (k : ℤ) :
    plusSeries v r (x+k) y = plusSeries v r x y := by
  unfold plusSeries
  apply tsum_congr
  intro n
  rw [plusTerm,plusTerm,phase_add_int]

end UniformDivisor.Spectral
end
end

/-! ## Wave Comparisons -/

section
/-! First-mode tests in the complementary interval at three modular points. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Erdos287 Erdos287.MaassPoincare
variable {T r : ℝ} {u : Surface} {χ : Operators → ℂ}

lemma phase_half : phase 1 (1/2) = -1 := by
  convert Complex.exp_pi_mul_I using 1
  rw [phase]
  congr 1
  push_cast
  ring

lemma phase_quarter : phase 1 (1/4) = Complex.I := by
  convert Complex.exp_pi_div_two_mul_I using 1
  rw [phase]
  congr 1
  push_cast
  ring

lemma phase_neg_quarter : phase 1 (-(1/4)) = -Complex.I := by
  convert Complex.exp_neg_pi_div_two_mul_I using 1
  rw [phase]
  congr 1
  push_cast
  ring

lemma plusSeries_distinct (h : Normalized T u χ) (hr : r ≤ 1/4) {y : ℝ} (hy : 1/2 ≤ y) :
    plusSeries (seen T u) r (1/4) y ≠ plusSeries (seen T u) r (-(1/4)) y := by
  have a := (Complex.abs_im_le_norm _).trans (plusSeries_lead h hr (1/4) hy)
  have b := (Complex.abs_im_le_norm _).trans (plusSeries_lead h hr (-(1/4)) hy)
  intro e
  rw [phase_quarter,e] at a
  rw [phase_neg_quarter] at b
  simp only [Complex.sub_im,mul_neg,Complex.neg_im,Complex.mul_I_im,Complex.ofReal_re] at a b
  linarith [(abs_le.mp a).1,(abs_le.mp b).2,firstK_pos r (show 0 < y by linarith)]

lemma plusSeries_axis (h : Normalized T u χ) (hr : r ≤ 1/4) {y : ℝ} (hy : 1/2 ≤ y) :
    2 * firstK r y / 3 ≤ (plusSeries (seen T u) r 0 y).re ∧
    (plusSeries (seen T u) r 0 y).re ≤ 4 * firstK r y / 3 := by
  have a := (Complex.abs_re_le_norm _).trans (plusSeries_lead h hr 0 hy)
  rw [phase_zero,mul_one,Complex.sub_re,Complex.ofReal_re,abs_le] at a
  constructor <;> linarith

lemma plusSeries_vertical (h : Normalized T u χ) (hr : r ≤ 1/4) :
    (plusSeries (seen T u) r 0 2).re < (plusSeries (seen T u) r 0 (1/2)).re := by
  have a := (plusSeries_axis h hr (by norm_num : (1/2:ℝ) ≤ 2)).2
  have b := (plusSeries_axis h hr le_rfl).1
  linarith [firstK_two r,firstK_pos r (by norm_num : (0:ℝ) < 1/2)]

lemma plusSeries_side (h : Normalized T u χ) (hr : r ≤ 1/4) :
    (plusSeries (seen T u) r (1/2) (1/2)).re < (plusSeries (seen T u) r 0 1).re := by
  have a := (Complex.abs_re_le_norm _).trans (plusSeries_lead h hr (1/2) le_rfl)
  rw [phase_half,mul_neg_one,Complex.sub_re,Complex.neg_re,Complex.ofReal_re,abs_le] at a
  have b := (plusSeries_axis h hr (by norm_num : (1/2:ℝ) ≤ 1)).1
  linarith [firstK_pos r (by norm_num : (0:ℝ) < 1/2),firstK_pos r zero_lt_one]

end UniformDivisor.Spectral
end
end

/-! ## Full Gap -/

section
/-! The level-one eigenvectors with nonzero first coefficient all lie
strictly above the bottom of the principal spectrum. The comparisons use
inversion on the unit circle, on the imaginary axis and at (1+i)/2. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare

lemma ZeroProfile.decay {r : ℝ} {c : ℝ → ℂ} (h : ZeroProfile r c)
    (hr : r ≤ 1/4) (hp : 0 < r) :
    ∃ (a : ℂ) (s : ℝ), 0 < s ∧ ∀ y, 0 < y → c y = a*((y^s:ℝ):ℂ) := by
  rcases hr.eq_or_lt with hq|hq
  · refine ⟨0,1,by norm_num,fun y hy => ?_⟩
    rw [h.principal hq.ge hy,zero_mul]
  let t := √(1/4-r)
  have ht : 0 < t := sqrt_pos_of_pos (by linarith)
  have he : t^2 = 1/4-r := sq_sqrt (by linarith)
  have hs : 0 < 1/2 - t := by nlinarith
  have d : ∀ y, 0 < y → iteratedDeriv 2 c y = (((t^2-1/4)/y^2:ℝ):ℂ) * c y := by
    intro y hy
    rw [h.2.1 _ hy,show t^2-1/4 = -r by linarith]
  obtain ⟨a,hc⟩ := ZeroMode.exists_decaying_power_of_contDiff ht
    (h.1.of_le (by simp)) d (h.2.2 1 zero_lt_one)
  exact ⟨a,1/2-t,hs,hc⟩

lemma incompatible {P A B C D a : ℂ} {f g : ℝ} (hp : P ≠ 0) (hf : 0 < f) (hg : 0 < g)
    (h₁ : P*(A-B) = a*f) (h₂ : P*(C-D) = a*g)
    (h₃ : B.re < A.re) (h₄ : C.re < D.re) : False := by
  have e : (A-B)*g = (C-D)*f := by
    apply mul_left_cancel₀ hp
    rw [← mul_assoc,h₁,← mul_assoc,h₂]
    ring
  have t := congrArg Complex.re e
  simp only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] at t
  exact (ne_of_gt ((mul_neg_of_neg_of_pos (sub_neg.mpr h₄) hf).trans
    (mul_pos (sub_pos.mpr h₃) hg))) t

variable {T : ℝ} {u : Surface} {χ : Operators → ℂ}

lemma Normalized.reflected (h : Normalized T u χ) {c : ℝ → ℂ}
    (m : ModS (fun z => waveSum T u χ z + c z.im)) (hr : laplace χ ≤ 1/4) :
    raw T u (-1) = raw T u 1 := by
  let y := √(15/16:ℝ)
  have e : y^2 = 15/16 := sq_sqrt (by norm_num)
  have hp : 0 < y := sqrt_pos_of_pos (by norm_num)
  have hy : 1/2 ≤ y := by nlinarith
  have eq := h.signed_inversion (x:=1/4) (a:=-(1/4)) m hp hp (by nlinarith) (by ring)
  rw [neg_neg] at eq
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (raw T u (-1)-raw T u 1) *
      (plusSeries (seen T u) (laplace χ) (1/4) y -
        plusSeries (seen T u) (laplace χ) (-(1/4)) y) = 0 by
    linear_combination -eq)).resolve_right
  exact sub_ne_zero.mpr (plusSeries_distinct h hr hy)

theorem Normalized.full_gap (h : Normalized T u χ) : 1/4 < laplace χ := by
  by_contra! hr
  obtain ⟨c,hc,_,hg⟩ := h.reconstruction
  have m : ModS (fun z => waveSum T u χ z + c z.im) := modular_inversion hg
  have f := h.reflected m hr
  obtain ⟨a,s,hs,he⟩ := hc.decay hr h.positive
  have half : (0:ℝ) < 1/2 := by norm_num
  have A := h.signed_inversion (x:=0) (a:=0) m half (by norm_num : (0:ℝ)<2) (by norm_num) (by norm_num)
  have B := h.signed_inversion (x:=1/2) (a:=-1) m half zero_lt_one (by norm_num) (by norm_num)
  let V := plusSeries (seen T u) (laplace χ)
  have x : V (-1) 1 = V 0 1 := by simpa [V] using plusSeries_periodic (seen T u) (laplace χ) 0 1 (-1)
  have y : V 1 1 = V 0 1 := by simpa [V] using plusSeries_periodic (seen T u) (laplace χ) 0 1 1
  have z : V (-(1/2)) (1/2) = V (1/2) (1/2) := by
    have t := plusSeries_periodic (seen T u) (laplace χ) (1/2) (1/2) (-1)
    rw [show (1/2:ℝ)+((-1:ℤ):ℝ) = -(1/2) by norm_num] at t
    exact t
  unfold V at x y z
  rw [f,neg_zero,he _ half,he 2 (by norm_num)] at A
  rw [f,neg_neg,x,y,z,he _ half,he _ zero_lt_one,one_rpow,Complex.ofReal_one,mul_one] at B
  have p0 := rpow_lt_one half.le (by norm_num) hs
  have p1 := one_lt_rpow (by norm_num : (1:ℝ) < 2) hs
  refine incompatible (P:=2 * raw T u 1) (a:=a) (mul_ne_zero two_ne_zero h.raw_first)
    (sub_pos.mpr (p0.trans p1)) (sub_pos.mpr p0) ?_ ?_
    (plusSeries_vertical h hr) (plusSeries_side h hr)
  · push_cast
    linear_combination A
  · push_cast
    linear_combination B

lemma Normalized.cuspidal (h : Normalized T u χ) :
    waveSum T u χ =ᵐ[volume] surfaceL2Lift u ∧
    ∀ (g : effectiveGamma0 1) (z : UpperHalfPlane), waveSum T u χ (g • z) = waveSum T u χ z := by
  obtain ⟨c,hc,a,b⟩ := h.reconstruction
  have f : (fun z : UpperHalfPlane => waveSum T u χ z + c z.im) = waveSum T u χ := by
    funext z
    rw [hc.principal h.full_gap.le z.im_pos,add_zero]
  rw [f] at a
  refine ⟨a,fun g z => ?_⟩
  simpa only [hc.principal h.full_gap.le (g • z).im_pos,hc.principal h.full_gap.le z.im_pos, add_zero] using b g z

end UniformDivisor.Spectral
end
end

/-! ## Classical Maass -/

section
/-! The normalized spectral coefficients come from genuine smooth,
cuspidal simultaneous eigenfunctions. The Fourier uniqueness argument for
the differential equation follows Erdos287.TauCetiPort.Smooth.ClassicalEquation
in BlueKloostermanModulationV2, Pack31. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open Erdos287.TauCetiPort.Smooth Erdos287.SpectralGap.Hecke Erdos287.TauCetiPort.Hecke

variable {T : ℝ} {u : Surface} {χ : Operators → ℂ}

def Normalized.form (h : Normalized T u χ) : smoothL2Domain 1 :=
  ⟨waveSum T u χ,h.cuspidal.2,h.wave_smooth,
    (surfaceL2Lift_memLp_fundamentalDomain u).ae_eq (ae_restrict_of_ae h.cuspidal.1.symm)⟩

lemma Normalized.embed (h : Normalized T u χ) : smoothL2Embedding 1 h.form = u :=
  smoothL2Embedding_eq_of_ae_surfaceL2Lift u h.form h.cuspidal.1

lemma Normalized.form_ne (h : Normalized T u χ) : h.form ≠ 0 := by
  intro f
  exact h.nonzero (h.embed.symm.trans (by rw [f,map_zero]))

theorem Normalized.prime_function (h : Normalized T u χ) (p : Nat.Primes) :
    normalisedPrimeFunction p.property.pos h.form.val = χ (some p) • h.form.val := by
  have a : smoothHeckeCorrespondence one_pos p.property.pos h.form = χ (some p) • h.form := by
    apply smoothL2Embedding_injective 1
    rw [smoothHeckeCorrespondence_embedding,map_smul,h.embed]
    exact h.eigen (some p)
  rw [← smoothHeckeCorrespondence_val one_pos p.property (Nat.coprime_one_right _),a]
  rfl

lemma Normalized.form_zero (h : Normalized T u χ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient h.form.val 0 y = 0 := by
  change heightFourierCoefficient (waveSum T u χ) 0 y = 0
  rw [h.wave_coefficient hy,mode,raw_zero,zero_mul]

lemma Normalized.coefficient_ae (h : Normalized T u χ) (n : ℤ) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u) n y =
      heightFourierCoefficient h.form.val n y := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨c,hc,he⟩ := h.constant_profile
    filter_upwards [he] with y a p
    rw [a p,h.form_zero p,hc.principal h.full_gap.le p]
  · filter_upwards [h.whittaker hn] with y a p
    exact (a p).trans (h.wave_coefficient p n).symm

lemma Normalized.coefficient_ode (h : Normalized T u χ) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv 2 (heightFourierCoefficient h.form.val n) y =
      (((2*π*(n:ℝ))^2 - laplace χ/y^2 : ℝ):ℂ)*heightFourierCoefficient h.form.val n y := by
  have hd := LinearPMap.mem_domain_of_mem_graph h.graph
  have he := ((LinearPMap.image_iff hd).mpr h.graph).symm
  let U : (surfaceLaplacian (N:=1) one_pos).domain := ⟨u,hd⟩
  have hs := surfaceEigenvectorSmoothFourier_spec one_pos U (laplace χ) he n
  have ha : heightFourierCoefficient h.form.val n =ᵐ[volume.restrict (Ioi (0:ℝ))]
      surfaceEigenvectorSmoothFourier one_pos U (laplace χ) he n := by
    filter_upwards [ae_restrict_of_ae (h.coefficient_ae n),ae_restrict_of_ae hs.2.1,
      ae_restrict_mem measurableSet_Ioi] with y a b t
    exact (a t).symm.trans (b t)
  have e := Measure.eqOn_open_of_ae_eq ha isOpen_Ioi
    (heightFourierCoefficient_contDiffOn h.form.property.2.1 n).continuousOn hs.1.continuousOn
  rw [e.iteratedDeriv_of_isOpen isOpen_Ioi 2 hy,hs.2.2.1 y hy,← e hy]

lemma Normalized.laplace_fourier (h : Normalized T u χ) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (hyperbolicLaplacian h.form.val) n y =
      (laplace χ:ℂ)*heightFourierCoefficient h.form.val n y := by
  rw [SpectralGap.periodic_heightFourierCoefficient_laplacian
    h.form.property.2.1 h.wave_periodic n hy,h.coefficient_ode n hy]
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  ring

theorem Normalized.laplace_function (h : Normalized T u χ) (z : UpperHalfPlane) :
    hyperbolicLaplacian h.form.val z = (laplace χ:ℂ)*h.form.val z := by
  have hf := h.form.property.2.1
  have p := smoothL2Domain_laplacian_periodic h.form
  have q : ∀ (k : ℤ) w, (laplace χ:ℂ)*h.form.val ((k:ℝ) +ᵥ w) = (laplace χ:ℂ)*h.form.val w :=
    fun k w => congrArg _ (h.wave_periodic k w)
  have e (n : ℤ) : heightFourierCoefficient (hyperbolicLaplacian h.form.val) n z.im =
      heightFourierCoefficient (fun w => (laplace χ:ℂ)*h.form.val w) n z.im := by
    rw [heightFourierCoefficient_const_mul]
    exact h.laplace_fourier n z.im_pos
  have t := horocycle_eq_of_fourier_eq z.im_pos
    (hyperbolicLaplacian_horocycle_continuous hf z.im_pos)
    (show Continuous (fun x : ℝ => (laplace χ:ℂ)*h.form.val (horocyclePoint x z.im z.im_pos)) from
      continuous_const.mul (hf.continuous.comp (horocyclePoint_continuous z.im_pos))) p q e z.re
  have hz : horocyclePoint z.re z.im z.im_pos = z := UpperHalfPlane.ext (Complex.ext rfl rfl)
  rwa [hz] at t

end UniformDivisor.Spectral
end
end

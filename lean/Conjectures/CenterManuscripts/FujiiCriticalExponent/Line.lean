import Conjectures.CenterManuscripts.FujiiOriginalFailure.EffectiveBetaResidue
import Conjectures.CenterManuscripts.FujiiOriginalFailure.ShiftRectangle
import Conjectures.CenterManuscripts.FujiiOriginalFailure.VerticalDecay
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: EffectiveLineMass, EffectiveZeroSlope
-/

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology
namespace Fujii.EffectiveMangoldt

def continuedSymbol (a : ℝ) (s : ℂ) := Complex.Gamma (1 + s / (a:ℂ)) / s

theorem continuedSymbol_eq_mellinSymbol {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    continuedSymbol a s = mellinSymbol a 1 s := by
  have hS := Complex.ne_zero_of_re_pos hs
  have hA : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [continuedSymbol, add_comm, Complex.Gamma_add_one _ (div_ne_zero hS hA), mellinSymbol_one ha hs]
  field_simp

def continuedIntegrand (a u y : ℝ) (s : ℂ) : ℂ :=
  -logDeriv chi4.LFunction (s + u) * continuedSymbol a s * Complex.exp (s * y)

theorem continuedIntegrand_eq_start {a : ℝ} (ha : 0 < a) (u y : ℝ) {s : ℂ} (hs : 0 < s.re) :
    continuedIntegrand a u y s = shiftedIntegrand a 1 u y s := by
  rw [continuedIntegrand, shiftedIntegrand, continuedSymbol_eq_mellinSymbol ha hs]

theorem residue_continuedIntegrand_zero (a : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    residue (continuedIntegrand a u y) 0 = -logDeriv chi4.LFunction (u:ℂ) := by
  have hn : chi4.LFunction (u:ℂ) ≠ 0 := by
    rcases hu.1.eq_or_lt with h | h
    · subst u; simp [beta_at_zero]
    · exact Complex.ne_zero_of_re_pos (beta_re_pos_of_real_pos h)
  have hc := (((analyticAt_beta (u:ℂ)).deriv.div (analyticAt_beta (u:ℂ)) hn).continuousAt.neg)
  have hL : ContinuousAt (fun z : ℂ ↦ -logDeriv chi4.LFunction (z+u)) 0 := by
    apply ContinuousAt.comp (g := fun z : ℂ ↦ -logDeriv chi4.LFunction z) (by rw [zero_add]; exact hc) (by fun_prop)
  have hG : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (1 + z/(a:ℂ))) 0 := by
    apply ContinuousAt.comp (g := Complex.Gamma) _ (by fun_prop)
    simp only [zero_div, add_zero]
    exact (Complex.differentiableAt_Gamma _ fun n hn' ↦ by apply_fun Complex.re at hn'; simp at hn'; linarith).continuousAt
  apply residue_eq_of_tendsto
  have H := ((hL.mul hG).mul (f := fun z : ℂ ↦ -logDeriv chi4.LFunction (z+u) * Complex.Gamma (1+z/(a:ℂ)))
    (g := fun z : ℂ ↦ Complex.exp (z*y)) (by fun_prop)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  change Tendsto _ _ (𝓝 ((-logDeriv chi4.LFunction (0+u) * Complex.Gamma (1+0/(a:ℂ))) * Complex.exp (0*y))) at H
  simp only [zero_div, zero_add, add_zero, Complex.Gamma_one, mul_one, zero_mul, Complex.exp_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := hz
  dsimp [continuedIntegrand, continuedSymbol]
  field_simp; ring

private lemma gamma_unit_chord {x : ℝ} (hlo : 1 ≤ x) (hhi : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.2 (show (1:ℝ) ∈ Ioi 0 by norm_num) (show (2:ℝ) ∈ Ioi 0 by norm_num)
    (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo) (show (2-x)+(x-1) = 1 by ring)
  simpa only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, mul_one,
    show 2-x+(x-1)*2 = x by ring, show 2-x+(x-1)=1 by ring] using h

private lemma gamma_line_bounds {z : ℂ} (hl : 3/4 ≤ z.re) (hu : z.re ≤ 1) :
    ‖Complex.Gamma z‖ ≤ 4/3 ∧ |z.im|^2 * ‖Complex.Gamma z‖ ≤ 2 := by
  have hp : 0 < z.re := by linarith
  have hp' : 0 < (z+1).re := by simp; linarith
  have hg := gamma_unit_chord (x := z.re+1) (by linarith) (by linarith)
  have hb : ‖Complex.Gamma (z+1)‖ ≤ 1 := (norm_Gamma_le_real hp').trans (by simpa using hg)
  have hb' : ‖Complex.Gamma (z+1+1)‖ ≤ 2 := by
    apply (norm_Gamma_le_real (by simp; linarith)).trans
    simp only [Complex.add_re, Complex.one_re, Real.Gamma_add_one (show z.re+1 ≠ 0 by linarith)]
    exact (mul_le_of_le_one_right hp'.le hg).trans (by simp; linarith)
  rw [Complex.Gamma_add_one _ (Complex.ne_zero_of_re_pos hp), norm_mul] at hb
  rw [Complex.Gamma_add_one _ (Complex.ne_zero_of_re_pos hp'), Complex.Gamma_add_one _ (Complex.ne_zero_of_re_pos hp), norm_mul, norm_mul] at hb'
  constructor
  · linarith only [hb, mul_le_mul_of_nonneg_right (hl.trans (Complex.re_le_norm z)) (norm_nonneg (Complex.Gamma z))]
  · have hi : |z.im| ≤ ‖z+1‖ := by simpa using Complex.abs_im_le_norm (z+1)
    rw [sq, mul_assoc]
    apply le_trans _ hb'
    gcongr; exact Complex.abs_im_le_norm z

theorem continuedSymbol_line_bounds {a u : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hu : u ∈ Icc (0:ℝ) 2) (t : ℝ) :
    let s := vertical (-u-1/2) t
    max (1/2) |t| * ‖continuedSymbol a s‖ ≤ 4/3 ∧ |t|^3 * ‖continuedSymbol a s‖ ≤ 4050 := by
  dsimp only
  let s := vertical (-u-1/2) t
  let z : ℂ := 1 + s / (a:ℂ)
  have ha₀ : 0 < a := by linarith
  have hzr : z.re = 1 + (-u-1/2)/a := by simp [z,s]
  have hzi : |z.im| = |t|/a := by simp [z,s,abs_div,abs_of_pos ha₀]
  have hz := gamma_line_bounds (z:=z) (by rw [hzr]; have : -(1/4:ℝ) ≤ (-u-1/2)/a := (le_div_iff₀ ha₀).mpr (by linarith [hu.2]); linarith)
    (by rw [hzr]; have := div_nonpos_of_nonpos_of_nonneg (show -u-1/2 ≤ 0 by linarith [hu.1]) ha₀.le; linarith)
  obtain ⟨hb, hb'⟩ := hz
  rw [hzi,div_pow] at hb'
  have hf : |t|^2 * ‖Complex.Gamma z‖ ≤ 4050 := by
    have := (div_le_iff₀ (sq_pos_of_pos ha₀)).mp (show |t|^2 * ‖Complex.Gamma z‖ / a^2 ≤ 2 by simpa [div_mul_eq_mul_div] using hb')
    nlinarith only [this, sq_le_sq' (show -(45:ℝ) ≤ a by linarith) ha']
  have hsn : 1/2 ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    simp only [s,vertical_re, abs_of_nonpos (show -u-1/2 ≤ 0 by linarith [hu.1])] at this
    linarith [hu.1]
  have hti : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
  have hs : 0 < ‖s‖ := by linarith
  have he : ‖continuedSymbol a s‖ * ‖s‖ = ‖Complex.Gamma z‖ := by
    rw [continuedSymbol, norm_div, div_mul_cancel₀ _ hs.ne']
  change _ * ‖continuedSymbol a s‖ ≤ _ ∧ _ * ‖continuedSymbol a s‖ ≤ _
  constructor
  · calc _ ≤ ‖s‖ * ‖continuedSymbol a s‖ := mul_le_mul_of_nonneg_right (max_le hsn hti) (norm_nonneg _)
         _ = _ := (mul_comm ..).trans he
         _ ≤ _ := hb
  · calc _ = |t|^2 * (‖continuedSymbol a s‖ * |t|) := by ring
         _ ≤ |t|^2 * (‖continuedSymbol a s‖ * ‖s‖) := by gcongr
         _ ≤ _ := by rw [he]; exact hf

end Fujii.EffectiveMangoldt

end

noncomputable section
open Set Complex MeasureTheory Filter
open scoped Topology
namespace Fujii.EffectiveMangoldt

private lemma unit_gamma {x : ℝ} (hl : 1 ≤ x) (hu : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.2 (show (1:ℝ) ∈ Ioi 0 by norm_num) (show (2:ℝ) ∈ Ioi 0 by norm_num)
    (sub_nonneg.mpr hu) (sub_nonneg.mpr hl) (show (2-x)+(x-1)=1 by ring)
  simpa only [smul_eq_mul,Real.Gamma_one,Real.Gamma_two,mul_one,
    show 2-x+(x-1)*2=x by ring,show 2-x+(x-1)=1 by ring] using h

private lemma log_weight (t : ℝ) (ht : 0 < t) : |Real.log t| ≤ (3/8)*(t+t⁻¹) := by
  have he : 8/3 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h (x : ℝ) (hx : 0 < x) : Real.log x ≤ (3/8)*x := by
    have h₁ := Real.add_one_le_exp (Real.log x-1)
    rw [Real.exp_sub, Real.exp_log hx] at h₁
    have h₂ : x/Real.exp 1 ≤ (3/8)*x := (div_le_iff₀ (Real.exp_pos _)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right he hx.le])
    linarith only [h₁,h₂]
  have hi := h t⁻¹ (inv_pos.mpr ht)
  rw [Real.log_inv] at hi
  exact abs_le.mpr ⟨by linarith only [hi,ht],by linarith only [h t ht,inv_pos.mpr ht]⟩

private lemma gamma_deriv_euler_bound {w : ℂ} (hw : 1 < w.re) :
    ‖deriv Complex.Gamma w‖ ≤ (3/8) * (Real.Gamma (w.re+1) + Real.Gamma (w.re-1)) := by
  let F (p t : ℝ) := Real.exp (-t) * t^(p-1)
  have h₁ : IntegrableOn (F (w.re+1)) (Ioi 0) := Real.GammaIntegral_convergent (by linarith)
  have h₂ : IntegrableOn (F (w.re-1)) (Ioi 0) := Real.GammaIntegral_convergent (by linarith)
  rw [(Complex.hasDerivAt_Gamma_of_re_pos (zero_lt_one.trans hw)).deriv]
  apply (norm_integral_le_integral_norm _).trans
  calc _ ≤ ∫ t in Ioi (0:ℝ), (3/8:ℝ)*(F (w.re+1) t + F (w.re-1) t) := by
         apply integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) ((h₁.add h₂).const_mul _)
         filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
         have ht' : 0 < t := ht
         simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
           Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.sub_re, Complex.one_re]
         calc t^(w.re-1) * (|Real.log t| * Real.exp (-t)) ≤
             t^(w.re-1)*(((3/8)*(t+t⁻¹))*Real.exp (-t)) := by gcongr; exact log_weight t ht'
              _ = _ := by
                have e₁ : t^(w.re-1)*t = t^(w.re+1-1) := by
                  rw [← Real.rpow_add_one ht'.ne']; congr 1; ring
                have e₂ : t^(w.re-1)*t⁻¹ = t^(w.re-1-1) := by rw [← Real.rpow_neg_one, ← Real.rpow_add ht']; ring_nf
                dsimp [F]; rw [← e₁, ← e₂]; ring
       _ = _ := by
         rw [integral_const_mul, integral_add h₁ h₂, Real.Gamma_eq_integral (by linarith : 0 < w.re+1),
           Real.Gamma_eq_integral (by linarith : 0 < w.re-1)]

private lemma gamma_masses {b : ℝ} (hl : -(3/20) ≤ b) (hu : b ≤ 1/20) :
    Real.Gamma (2+b+1) + Real.Gamma (2+b-1) ≤ 16/5 ∧
    (b ≤ 0 → Real.Gamma (2+b) ≤ 1) ∧ Real.Gamma (2+b) ≤ 21/20 := by
  have hp : 0 < 1+b := by linarith
  have he := Real.Gamma_add_one hp.ne'
  rw [show (1+b)+1=2+b by ring] at he
  rw [Real.Gamma_add_one (by linarith : 2+b ≠ 0),show 2+b-1=1+b by ring]
  by_cases hb : b ≤ 0
  · have h₂ := unit_gamma (x:=2+b) (by linarith) (by linarith)
    have h₁ : Real.Gamma (1+b) ≤ 20/17 := by
      have := mul_le_mul_of_nonneg_right (by linarith : 17/20 ≤ 1+b) (Real.Gamma_pos_of_pos hp).le
      linarith only [he,h₂,this]
    refine ⟨?_,fun _ ↦ h₂,by linarith⟩
    linarith only [mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 2+b),hb,h₁]
  · have h₁ := unit_gamma (x:=1+b) (by linarith) (by linarith)
    have h₂ : Real.Gamma (2+b) ≤ 21/20 := by rw [he]; exact (mul_le_of_le_one_right hp.le h₁).trans (by linarith)
    refine ⟨?_,fun h ↦ (hb h).elim,h₂⟩
    linarith only [mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 2+b),hu,h₁]

theorem gamma_deriv_two_shift_le {z : ℂ} (hl : -(3/20) ≤ z.re) (hu : z.re ≤ 1/20) :
    ‖deriv Complex.Gamma (2+z)‖ ≤ 6/5 := by
  have he : (2+z).re = 2+z.re := by norm_num
  have hd := gamma_deriv_euler_bound (w:=2+z) (by rw [he]; linarith)
  rw [he] at hd
  linarith only [hd,(gamma_masses hl hu).1]

private lemma quotients {z : ℂ} (hl : -(3/20) ≤ z.re) :
    ‖z/(1+z)‖ ≤ 1 ∧ ‖(1+2*z)/(1+z)^2‖ ≤ 13/10 ∧
    (0 ≤ z.re → ‖(1+2*z)/(1+z)^2‖ ≤ 6/5) := by
  have hp : 0 < ‖1+z‖ := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos (by simp; linarith))
  have h₁ : ‖1+z‖^2 = (1+z.re)^2 + z.im^2 := by simp [Complex.sq_norm,Complex.normSq_apply]; ring
  have h₂ : ‖1+2*z‖^2 = 4*‖1+z‖^2-(3+4*z.re) := by rw [h₁]; simp [Complex.sq_norm,Complex.normSq_apply]; ring
  have hz : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  rw [norm_div, div_le_iff₀ hp,one_mul]
  constructor
  · nlinarith only [h₁,hz,hl,norm_nonneg z,hp]
  · simp only [norm_div, norm_pow, div_le_iff₀ (sq_pos_of_pos hp)]
    have h {k : ℝ} (hk : 0 < k) (hmin : 4 ≤ k^2*(3+4*z.re)) : ‖1+2*z‖ ≤ k*‖1+z‖^2 := by
      have : (k*‖1+z‖^2)^2 - ‖1+2*z‖^2 = (k*‖1+z‖^2-2/k)^2 + (3+4*z.re-4/k^2) := by
        rw [h₂]; field_simp; ring
      have hpos := (div_le_iff₀ (sq_pos_of_pos hk)).mpr (by linarith only [hmin] : 4 ≤ (3+4*z.re)*k^2)
      nlinarith only [this,hpos,sq_nonneg (k*‖1+z‖^2-2/k),norm_nonneg (1+2*z),mul_nonneg hk.le (sq_nonneg ‖1+z‖)]
    exact ⟨h (by norm_num) (by linarith),fun hp' ↦ h (by norm_num) (by linarith)⟩

private lemma ratio_identity (s b d v v' : ℂ) (hs : s ≠ 0) (hb : b ≠ 0) :
    s^2 * ((v'*d*(s*b)-v*(1*b+s*d))/(s*b)^2) = s*d/b*v' - (b+s*d)/b^2*v := by
  field_simp

set_option maxHeartbeats 850000 in

theorem continuedSymbol_deriv_recurrence {a : ℝ} {s : ℂ} (hs : s ≠ 0)
    (hz : -1 < (s/(a:ℂ)).re) : DifferentiableAt ℂ (continuedSymbol a) s ∧
    s^2 * deriv (continuedSymbol a) s =
      let z := s/(a:ℂ)
      z/(1+z) * deriv Complex.Gamma (2+z) - (1+2*z)/(1+z)^2 * Complex.Gamma (2+z) := by
  let A : ℂ := a
  change -1 < (s/A).re at hz
  have hb : 1+s/A ≠ 0 := Complex.ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith only [hz])
  have hq := (hasDerivAt_id' s).div_const A
  have hg := (Complex.hasDerivAt_Gamma_of_re_pos (show 0 < (2+s/A).re by rw [show (2+s/A).re=2+(s/A).re by norm_num]; linarith only [hz])).differentiableAt.hasDerivAt
  have hd := (hg.comp s (hq.const_add 2)).div ((hasDerivAt_id' s).mul (hq.const_add 1)) (mul_ne_zero hs hb)
  have he : (continuedSymbol a) =ᶠ[𝓝 s] fun w : ℂ ↦ Complex.Gamma (2+w/A)/(w*(1+w/A)) := by
    filter_upwards [((continuousAt_const.add ((continuousAt_id (x:=s)).div_const A)).eventually_ne hb)] with w hw
    change 1+w/A ≠ 0 at hw
    change Complex.Gamma (1+w/A)/w = _
    rw [show 2+w/A=(1+w/A)+1 by ring,Complex.Gamma_add_one _ hw]
    by_cases hw' : w = 0
    · simp [hw']
    · field_simp
  have hm := hd.congr_of_eventuallyEq he
  refine ⟨hm.differentiableAt, ?_⟩
  rw [hm.deriv]
  let v := Complex.Gamma (2+s/A)
  let vd := deriv Complex.Gamma (2+s/A)
  change s^2 * ((vd*(1/A)*(s*(1+s/A))-v*(1*(1+s/A)+s*(1/A)))/(s*(1+s/A))^2) =
    s/A/(1+s/A)*vd - (1+2*(s/A))/(1+s/A)^2*v
  rw [ratio_identity _ _ _ _ _ hs hb,show s*(1/A)=s/A by ring,show 1+s/A+s/A=1+2*(s/A) by ring]

theorem continuedSymbol_scaled_deriv_le {a : ℝ} {s : ℂ} (hs : s ≠ 0)
    (hl : -(3/20) ≤ (s/(a:ℂ)).re) (hu : (s/(a:ℂ)).re ≤ 1/20) :
    ‖s^2 * deriv (continuedSymbol a) s‖ ≤ 5/2 := by
  let z := s/(a:ℂ)
  rw [(continuedSymbol_deriv_recurrence hs (by linarith)).2]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul]
  have hq := quotients hl
  change -(3/20) ≤ z.re at hl
  have hG := norm_Gamma_le_real (z:=2+z) (by rw [show (2+z).re=2+z.re by norm_num]; linarith only [hl])
  rw [show (2+z).re = 2+z.re by norm_num] at hG
  have hd := mul_le_mul hq.1 (gamma_deriv_two_shift_le hl hu) (norm_nonneg _) (by norm_num)
  have hm := gamma_masses hl hu
  by_cases hb : z.re ≤ 0
  · have h := mul_le_mul hq.2.1 (hG.trans (hm.2.1 hb)) (norm_nonneg _) (by norm_num)
    linarith only [hd,h]
  · have h := mul_le_mul (hq.2.2 (le_of_not_ge hb)) (hG.trans hm.2.2) (norm_nonneg _) (by norm_num)
    linarith only [hd,h]

end Fujii.EffectiveMangoldt

end

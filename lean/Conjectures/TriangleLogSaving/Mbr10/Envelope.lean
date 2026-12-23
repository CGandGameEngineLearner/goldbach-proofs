import Conjectures.TriangleLogSaving.Mbr10.Amplitude

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real
open GammaSketch (ρ E)
open Complex (I Gamma digamma)
open scoped Classical
noncomputable section
namespace MBR.Kernel

theorem tri (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem psi_cap {T : ℝ} (hT : 2 ≤ T) {w : ℂ} (hr : 0 < w.re) (hr' : w.re ≤ 3)
    (hi : T ≤ w.im) (hu : w.im ≤ 4*T) : ‖digamma w - (log T:ℂ)‖ ≤ 11 := by
  have ht : 0 < T := by linarith
  have hp : 0 < w.im := ht.trans_le hi
  have h₁ := norm_digamma_sub_log_im_le hr (by rwa [abs_of_pos hr])
    (by rw [abs_of_pos hp]; linarith)
  rw [abs_of_pos hp] at h₁
  have h₂ : ‖(log w.im:ℂ) - (log T:ℂ)‖ ≤ 4 := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (log_le_log ht hi))]
    have hh := log_le_log hp hu
    rw [log_mul (by norm_num) ht.ne'] at hh
    linarith [log_le_self (by norm_num : (0:ℝ) ≤ 4)]
  exact (tri _ (log w.im:ℂ) _).trans (by linarith)

theorem rho_re (y : ℝ) : (ρ y).re = 1/2 := by simp [ρ]
theorem rho_im (y : ℝ) : (ρ y).im = y := by simp [ρ]

theorem psi_diff {T y v : ℝ} (hT : 2 ≤ T) (hy : y ∈ Set.Icc T (2*T))
    (hv : v ∈ Set.Icc T (2*T)) :
    ‖digamma (ρ y) - digamma (1+ρ y+ρ v)‖ ≤ 22 := by
  have hx := psi_cap hT (w:=ρ y) (by rw [rho_re];norm_num) (by rw [rho_re];norm_num)
    (by rw [rho_im]; exact hy.1) (by rw [rho_im];linarith [hy.2])
  have hz : (1+ρ y+ρ v).re = 2 := by simp [rho_re];norm_num
  have hw : (1+ρ y+ρ v).im = y+v := by simp [rho_im]
  have hh := psi_cap hT (w:=1+ρ y+ρ v) (by rw [hz];norm_num) (by rw [hz];norm_num)
    (by rw [hw];linarith [hy.1,hv.1]) (by rw [hw];linarith [hy.2,hv.2])
  rw [norm_sub_rev] at hh
  exact (tri _ (log T:ℂ) _).trans (by linarith)

theorem gamma_deriv {f : ℝ → ℂ} {y : ℝ} (hf : HasDerivAt f I y) (h : 0 < (f y).re) :
    HasDerivAt (fun t => Gamma (f t)) (Gamma (f y) * digamma (f y) * I) y := by
  have hd := Complex.differentiableAt_Gamma (f y) (by
    intro m hm
    rw [hm,Complex.neg_re,Complex.natCast_re] at h
    exact (not_lt_of_ge (by simp)) h)
  rw [Complex.digamma_def,logDeriv_apply,mul_div_cancel₀ _ (Complex.Gamma_ne_zero_of_re_pos h)]
  exact hd.hasDerivAt.comp y hf

theorem amp_deriv (T y v : ℝ) :
    HasDerivAt (fun t => amp T t v)
      (amp T y v * (digamma (ρ y) - digamma (1+ρ y+ρ v)) * I) y := by
  have hr : HasDerivAt ρ I y := by
    simpa only [Complex.ofReal_one,one_mul] using! (((hasDerivAt_id' y).ofReal_comp.mul_const I).const_add (1/2:ℂ))
  have hu : HasDerivAt (fun t => 1+ρ t+ρ v) I y := (hr.const_add 1).add_const _
  have hp : 0 < (1+ρ y+ρ v).re := by simp only [Complex.add_re,Complex.one_re,rho_re]; norm_num
  have hn := Complex.Gamma_ne_zero_of_re_pos hp
  have hg := gamma_deriv hr (by rw [rho_re];norm_num)
  have hh := gamma_deriv hu hp
  have he := (((hg.mul_const (Gamma (ρ v))).div hh hn).const_mul (((√T:ℝ):ℂ)^3))
  unfold amp
  convert he using 1
  field_simp
  <;> ring

theorem amp_lip_one {T y x v : ℝ} (hT : 2 ≤ T) (hy : y ∈ Set.Icc T (2*T))
    (hx : x ∈ Set.Icc T (2*T)) (hv : v ∈ Set.Icc T (2*T)) :
    ‖amp T y v - amp T x v‖ ≤ 70*|y-x| := by
  rw [←Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun t => amp T t v)
    (fun t _ => (amp_deriv T t v).hasDerivWithinAt) _ (convex_Icc T (2*T)) hx hy
  intro t ht
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one]
  exact (mul_le_mul (amp_upper (by linarith) ht.1 hv.1) (psi_diff hT ht hv)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem amp_lip {T y x v w : ℝ} (hT : 2 ≤ T) (hy : y ∈ Set.Icc T (2*T))
    (hx : x ∈ Set.Icc T (2*T)) (hv : v ∈ Set.Icc T (2*T)) (hw : w ∈ Set.Icc T (2*T)) :
    ‖amp T y v - amp T x w‖ ≤ 70*(|y-x| + |v-w|) := by
  apply (tri _ (amp T x v) _).trans
  rw [mul_add]
  apply add_le_add (amp_lip_one hT hy hx hv)
  rw [amp_symm T x v,amp_symm T x w]
  exact amp_lip_one hT hv hw hx

theorem E_lip (x y : ℝ) : ‖E x - E y‖ ≤ |x-y| := by
  have hd (t : ℝ) : HasDerivAt E (E t * I) t := by
    simpa [E] using! (((hasDerivAt_id' t).ofReal_comp.const_mul I).cexp)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C:=1)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => by rw [norm_mul,GammaSketch.Wave.phase,Complex.norm_I,one_mul])
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ y) (Set.mem_univ x)
  simpa using hh

theorem osc_lip {T : ℝ} (hl : 1 ≤ log T) (x y : ℝ) :
    ‖osc T x - osc T y‖ ≤ 3*log T*|x-y| := by
  apply (E_lip _ _).trans
  rw [←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ 3*log T by linarith)]

theorem entry_lip_one {T y x v : ℝ} (hT : 2 ≤ T) (hl : 1 ≤ log T)
    (hy : y ∈ Set.Icc T (2*T)) (hx : x ∈ Set.Icc T (2*T)) (hv : v ∈ Set.Icc T (2*T)) :
    |entry T y v - entry T x v| ≤ 80*log T*|y-x| := by
  rw [entry,entry,←Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  apply (tri _ (amp T x v * (osc T y*osc T v)) _).trans
  rw [raw,raw,←sub_mul,←mul_sub,←sub_mul,norm_mul,norm_mul,norm_mul,norm_mul,
    osc_norm,osc_norm,mul_one,mul_one,mul_one]
  have hm := mul_le_mul (amp_upper (by linarith) hx.1 hv.1) (osc_lip hl y x)
    (norm_nonneg _) (by norm_num)
  linarith [abs_nonneg (y-x),amp_lip_one hT hy hx hv,mul_le_mul_of_nonneg_right hl (abs_nonneg (y-x))]

theorem entry_lip {T y x v w : ℝ} (hT : 2 ≤ T) (hl : 1 ≤ log T)
    (hy : y ∈ Set.Icc T (2*T)) (hx : x ∈ Set.Icc T (2*T)) (hv : v ∈ Set.Icc T (2*T))
    (hw : w ∈ Set.Icc T (2*T)) :
    |entry T y v - entry T x w| ≤ 80*log T*(|y-x| + |v-w|) := by
  apply (abs_sub_le _ (entry T x v) _).trans
  rw [mul_add]
  apply add_le_add (entry_lip_one hT hl hy hx hv)
  rw [entry_symm T x v,entry_symm T x w]
  exact entry_lip_one hT hl hv hw hx

end MBR.Kernel
end

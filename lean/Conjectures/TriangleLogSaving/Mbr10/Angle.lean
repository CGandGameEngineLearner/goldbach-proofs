import Conjectures.TriangleLogSaving.Mbr10.RealRoots

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset GoldbachR581
open scoped Classical Topology
noncomputable section
namespace MBR.Band

variable {ι : Type}

def ePoly (s : Finset ι) (fq : ι → ℝ) (c : ι → ℂ) (z : ℂ) :=
  ∑ i ∈ s, c i * Complex.exp ((fq i:ℂ) * z)

theorem ePoly_deriv (s : Finset ι) (fq : ι → ℝ) (c : ι → ℂ) (z : ℂ) :
    HasDerivAt (ePoly s fq c) (ePoly s fq (fun i => c i * (fq i:ℂ)) z) z := by
  unfold ePoly
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((hasDerivAt_id' z).const_mul (fq i:ℂ)).cexp).const_mul (c i)
  convert h using 1
  ring

theorem ePoly_diff (s : Finset ι) (fq : ι → ℝ) (c : ι → ℂ) :
    Differentiable ℂ (ePoly s fq c) := fun z => (ePoly_deriv s fq c z).differentiableAt

theorem ePoly_real (s : Finset ι) (fq : ι → ℝ) (c : ι → ℂ) (y : ℝ) (k : ℂ) :
    ∃ d : ι → ℝ, ∀ x : ℝ, (ePoly s fq c (verticalPoint x y) / k).re = realPoly s fq d x := by
  refine ⟨fun i => (c i * Complex.exp ((fq i:ℂ) * (y*Complex.I)) / k).re,?_⟩
  intro x
  rw [ePoly,sum_div,Complex.re_sum,realPoly]
  apply sum_congr rfl
  intro i _
  rw [verticalPoint,mul_add,Complex.exp_add,←Complex.ofReal_mul,←Complex.ofReal_exp,
    show c i * ((exp (fq i*x):ℂ) * Complex.exp ((fq i:ℂ) * (y*Complex.I))) / k =
      c i * Complex.exp ((fq i:ℂ) * (y*Complex.I)) / k * exp (fq i*x) by ring,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

def along (f : ℂ → ℂ) (y a x : ℝ) :=
  ∫ t in a..x, logDeriv f (verticalPoint t y)

theorem log_cont {f : ℂ → ℂ} (hf : Differentiable ℂ f) {g : ℝ → ℂ}
    (hg : Continuous g) (hn : ∀ x, f (g x) ≠ 0) :
    Continuous (fun x => logDeriv f (g x)) := by
  have hd : Continuous (deriv f) :=
    continuous_iff_continuousAt.mpr fun z => (hf.analyticAt z).deriv.continuousAt
  exact (hd.comp hg).div (hf.continuous.comp hg) hn

theorem along_deriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) {y : ℝ}
    (hn : ∀ x, f (verticalPoint x y) ≠ 0) (a x : ℝ) :
    HasDerivAt (along f y a) (logDeriv f (verticalPoint x y)) x := by
  have hc := log_cont hf (g:=fun t => verticalPoint t y) (by unfold verticalPoint; fun_prop) hn
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem along_exp {f : ℂ → ℂ} (hf : Differentiable ℂ f) {y : ℝ}
    (hn : ∀ x, f (verticalPoint x y) ≠ 0) (a x : ℝ) :
    f (verticalPoint x y) / f (verticalPoint a y) = Complex.exp (along f y a x) := by
  let g (t : ℝ) := f (verticalPoint t y) * Complex.exp (-(along f y a t))
  have hd (t : ℝ) : HasDerivAt g 0 t := by
    have hg : HasDerivAt (fun t => f (verticalPoint t y)) (deriv f (verticalPoint t y)) t := by
      have ha : HasDerivAt (fun t => verticalPoint t y) 1 t := by
        simpa only [verticalPoint,Complex.ofReal_one] using
          ((hasDerivAt_id' t).ofReal_comp.add_const (y*Complex.I))
      simpa only [mul_one,Function.comp_def] using (hf _).hasDerivAt.comp t ha
    have hh := hg.mul (along_deriv hf hn a t).neg.cexp
    rw [logDeriv_apply] at hh
    convert hh using 1
    field_simp [hn t]
    <;> ring
  have he := is_const_of_deriv_eq_zero (f:=g) (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) x a
  have h0 : along f y a a = 0 := intervalIntegral.integral_same
  unfold g at he
  rw [h0,neg_zero,Complex.exp_zero,mul_one,Complex.exp_neg,←div_eq_mul_inv] at he
  rw [div_eq_iff (hn a),mul_comm]
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp he

theorem angle_zeros (θ : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hc : Continuous θ) (ha : θ a = 0) (N : ℕ) (hb : (N:ℝ)*π ≤ |θ b|) :
    ∃ t : Finset ℝ, t.card = N ∧ ∀ x ∈ t, cos (θ x) = 0 := by
  let u (n : ℕ) := π/2 + n*π
  have hex (n : ℕ) (hn : n ∈ range N) : ∃ x : ℝ, |θ x| = u n := by
    have hs : (n:ℝ)+1 ≤ N := by exact_mod_cast (show n+1 ≤ N from mem_range.mp hn)
    have hm : u n ∈ Set.Icc |θ a| |θ b| := by
      rw [ha,abs_zero]
      unfold u
      exact ⟨by positivity,by nlinarith [pi_pos]⟩
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc hab.le hc.abs.continuousOn hm
    exact ⟨x,hx⟩
  choose! r hr using hex
  have hinj : Set.InjOn r (range N) := by
    intro n hn m hm hnm
    have h : u n = u m := by rw [←hr _ hn,←hr _ hm,hnm]
    unfold u at h
    exact_mod_cast (mul_right_cancel₀ pi_pos.ne' (add_left_cancel h))
  refine ⟨(range N).image r,by rw [card_image_of_injOn hinj,card_range],?_⟩
  intro x hx
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  have hcos : cos |θ (r n)| = cos (θ (r n)) := by
    rcases le_total 0 (θ (r n)) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,cos_neg]
  rw [←hcos,hr n hn]
  unfold u
  rw [cos_add_nat_mul_pi,cos_pi_div_two,mul_zero]

theorem horizontal (s : Finset ι) (fq : ι → ℝ) (c : ι → ℂ) {a b y : ℝ} (hab : a < b)
    (hn : ∀ x, ePoly s fq c (verticalPoint x y) ≠ 0) :
    |(along (ePoly s fq c) y a b).im| < (s.card:ℝ)*π := by
  let f := ePoly s fq c
  have hf := ePoly_diff s fq c
  let θ (x : ℝ) := (along f y a x).im
  have hc : Continuous θ := Complex.continuous_im.comp
    (continuous_iff_continuousAt.mpr fun t => (along_deriv hf hn a t).continuousAt)
  have ha : θ a = 0 := by simp [θ,along]
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := angle_zeros θ a b hab hc ha s.card h
  obtain ⟨d,hd⟩ := ePoly_real s fq c y (f (verticalPoint a y))
  have h0 : realPoly s fq d a ≠ 0 := by
    rw [←hd,div_self (hn a),Complex.one_re]
    norm_num
  have hz (x : ℝ) (hx : x ∈ t) : realPoly s fq d x = 0 := by
    rw [←hd,along_exp hf hn,Complex.exp_re]
    exact mul_eq_zero_of_right _ (ht' x hx)
  have := real_count s fq d a h0 t hz
  omega

end MBR.Band
end

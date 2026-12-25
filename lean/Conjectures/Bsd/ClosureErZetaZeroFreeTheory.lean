import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureErZetaZeroFreeTheory.P17Formula

/-!
Edge nonvanishing of the completed Dedekind zeta function by the 3+4+1 argument,
zeros in the open critical strip, and no real zeros over the rationals.
Proof ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
OAI/NumberTheory/RankCircuits/Analytic/Zeta/Edge (with the rational-field lemmas of
Analytic/Zeta/Split and Analytic/Zeta/Euler), together with the files of this package ported from Analytic and Analytic/Zeta
(DirSeries, Tiling, Hartley, Box, Ideals, Period, Bessel, Poisson, Lattice, Point, FreeEuler, Pr, Charge, Mellin, Xi, Formula).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaB.Zeta

open Complex Filter DirSeries
open scoped Topology

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

private def raw (s : ℂ) := exp (logits K s)

private lemma log_sum (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun q ↦ lc K q * Real.exp (-s.re * q.y) * Real.cos (s.im * q.y))
      (logits K s).re :=
  (Complex.hasSum_re (abs_lc K hs).hasSum).congr_fun (fun q ↦ by
    simp [term, Complex.exp_re, mul_assoc])

private lemma three (x : ℝ) (hx : 0 < x) (z : ℂ) (hz : z.re = 1) :
    1 ≤ ‖raw K (1+x)‖ ^ 3 * ‖raw K (z+x)‖ ^ 4 * ‖raw K (2*z-1+x)‖ := by
  have hp : 1 < 1 + x := by linarith
  have hz' : (2*z-1).re = 1 := by norm_num [hz]
  have h := (((log_sum K (1+x) (by simpa)).mul_left 3).add
    ((log_sum K (z+x) (by simpa [hz])).mul_left 4)).add
    (log_sum K (2*z-1+x) (by rwa [add_re, hz', ofReal_re]))
  simp only [raw, norm_exp, ← Real.exp_nat_mul, ← Real.exp_add,
    Real.one_le_exp_iff, Nat.cast_ofNat]
  refine hasSum_le ?_ hasSum_zero h
  intro q
  simp only [add_re, hz', hz, one_re, ofReal_re]
  simp
  rw [mul_assoc (2 : ℝ), Real.cos_two_mul]
  nlinarith [mul_nonneg (mul_nonneg (lc_nonneg K q) (Real.exp_pos ((-x + -1) * q.y)).le)
    (sq_nonneg (1 + Real.cos (z.im*q.y)))]

private def filled (s : ℂ) := xi K s / regular K s

private lemma filled_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (filled K) s :=
  (xi_entire K s).div (regular_jet K hs).hd.differentiableAt (regular_jet K hs).nz

private lemma filled_val {s : ℂ} (hs : 1 < s.re) :
    filled K s = (s-1) * raw K s := by
  rw [filled, formula K hs, form, mul_assoc,
    mul_div_cancel_left₀ _ (regular_jet K (by linarith)).nz]
  rfl

lemma edge_nonzero {z : ℂ} (hz : z.re = 1) : xi K z ≠ 0 := by
  intro hz0
  let w := 2*z-1
  have hw : w.re = 1 := by norm_num [w,hz]
  have hn : z-1 ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e, xi_one] at hz0
    exact (pole_positive K).ne' (by exact_mod_cast hz0)
  have hn' : w-1 ≠ 0 := by
    rw [show w-1 = 2*(z-1) by unfold w; ring]
    exact mul_ne_zero (by norm_num) hn
  have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht' : Tendsto ofReal (𝓝[>] 0) (𝓝 0) := by simpa using ht.ofReal
  have ht'' : Tendsto ofReal (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht', ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact ofReal_ne_zero.mpr hx.ne'
  have ha (u : ℂ) : Tendsto (fun x : ℝ ↦ u+x) (𝓝[>] 0) (𝓝 u) :=
    by simpa using ht'.const_add u
  have slope := hasDerivAt_iff_tendsto_slope_zero.mp
    (filled_diff K (s := z) (by rw [hz]; norm_num)).hasDerivAt
  simp only [show filled K z = 0 by simp [filled,hz0], sub_zero, smul_eq_mul] at slope
  have left := (((ha z).sub_const 1).norm.pow 4).mul ((ha w).sub_const 1).norm
  have hb (u : ℂ) (hu : 0 < u.re) :=
    ((filled_diff K hu).continuousAt.tendsto.comp (ha u)).norm
  have right := ht.mul ((((hb 1 (by simp)).pow 3).mul ((slope.comp ht'').norm.pow 4)).mul
    (hb w (by rw [hw]; norm_num)))
  rw [zero_mul] at right
  have hp : 0 < ‖z-1‖ ^ 4 * ‖w-1‖ := by positivity
  refine hp.not_ge (le_of_tendsto_of_tendsto left right ?_)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Function.comp_apply]
  have hv (u : ℂ) (hu : u.re = 1) :=
    filled_val K (s := u+x) (by simpa [hu])
  rw [hv z hz, hv w hw, hv 1 one_re, add_sub_cancel_left]
  simp only [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hx.le]
  exact (le_mul_of_one_le_right (by positivity) (three K x hx z hz)).trans
    (le_of_eq (by unfold w; field_simp))

lemma zeros_strip {z : ℂ} (hz : xi K z = 0) : z.re ∈ Set.Ioo (0 : ℝ) 1 := by
  have h {s : ℂ} (hs : xi K s = 0) : s.re < 1 := by
    by_contra! hn
    rcases hn.eq_or_lt with he | hl
    · exact edge_nonzero K he.symm hs
    · exact (xi_jet K hl).nz hs
  have h' := h ((xi_symm K z).trans hz)
  rw [sub_re, one_re] at h'
  exact ⟨by linarith, h hz⟩

lemma core_bound (s : ℂ) {x : ℝ} (hx : 1 < x) (hs : s.re ≤ x) (hs' : 1-s.re ≤ x) :
    ‖xi K s - pole K‖ ≤ ‖s‖ * ‖s-1‖ * ((moment K x).toReal + (moment K x).toReal) := by
  rw [xi, add_sub_cancel_left, norm_mul, norm_mul]
  gcongr
  exact (norm_add_le ..).trans (add_le_add (ray_bound K hs (moments K x hx))
    (ray_bound K (by simpa using hs') (moments K x hx)))

lemma ratGal : @IsGalois ℚ _ ℚ _ (DivisionRing.toRatAlgebra) := by
  exact IsGalois.self ℚ

private lemma fac_rat (p : Nat.Primes) : efac ℚ p = 1 ∧ ffac ℚ p = 1 ∧ gfac ℚ p = 1 := by
  have := ratGal
  simpa using factor_count ℚ p

lemma efac_rat (p : Nat.Primes) : efac ℚ p = 1 := (fac_rat p).1
lemma ffac_rat (p : Nat.Primes) : ffac ℚ p = 1 := (fac_rat p).2.1
lemma gfac_rat (p : Nat.Primes) : gfac ℚ p = 1 := (fac_rat p).2.2

lemma coeff_rat (q : PP) : coeff ℚ q = 1 := by simp [coeff, ffac_rat, gfac_rat]

lemma d_rat : d ℚ = 1 := by simp [d]

lemma rdLog_rat : rdLog ℚ = 0 := by simp [rdLog]

private lemma ratio :
    Real.pi * (moment ℚ 4).toReal ≤ (moment ℚ 2).toReal := by
  have := ratGal
  rw [moment_real ℚ (s := 4) (by norm_num), moment_real ℚ (s := 2) (by norm_num),
    ← mul_assoc]
  apply mul_le_mul _ (Real.exp_le_exp.mpr (logits_anti ℚ (by norm_num) (by norm_num)))
    (Real.exp_pos _).le (infFactor_pos ℚ (by norm_num)).le
  have he : Real.pi * Real.exp (C ℚ * 4) = Real.exp (C ℚ * 2) := by
    nth_rw 1 [← Real.exp_log Real.pi_pos]
    rw [← Real.exp_add]
    congr 1
    simp [C, d_rat, k_rat, rdLog_rat]
    ring
  rw [infFactor, infFactor, ← mul_assoc, he]
  norm_num [k_rat, Real.Gamma_two]

lemma no_real_zero (s : ℝ) : xi ℚ s ≠ 0 := by
  have := ratGal
  intro h
  obtain ⟨hs : 0 < s, hs' : s < 1⟩ := zeros_strip ℚ h
  have hx : (1 : ℝ) < 4 := by norm_num
  have h₁ := core_bound ℚ s hx (by rw [ofReal_re]; linarith) (by rw [ofReal_re]; linarith)
  rw [h, zero_sub, norm_neg, ← ofReal_one, ← ofReal_sub] at h₁
  simp only [norm_real, Real.norm_eq_abs] at h₁
  have h₂ := core_bound ℚ ((2 : ℝ) : ℂ) hx (by norm_num) (by norm_num)
  rw [xi_real ℚ (moments ℚ) (by norm_num), ← ofReal_one, ← ofReal_sub, ← ofReal_sub] at h₂
  simp only [norm_real, Real.norm_eq_abs] at h₂
  have : |s| * |s-1| ≤ 1 := by
    rw [abs_of_pos hs, abs_of_neg (by linarith)]
    nlinarith
  have hpos : 0 < (moment ℚ 4).toReal :=
    ENNReal.toReal_pos (moment_pos ℚ hx).ne' (moments ℚ 4 hx).ne
  replace h₁ := h₁.trans (mul_le_mul_of_nonneg_right this (add_nonneg hpos.le hpos.le))
  norm_num at h₂
  nlinarith [ratio, Real.pi_gt_three, h₁, h₂, hpos, abs_le.mp h₂, abs_le.mp h₁]

end Conjectures.Bsd.ErUpperMegaB.Zeta

theorem Conjectures.Bsd.ClosureErZetaZeroFreeTheory : (Conjectures.Bsd.ErUpperMegaB.Zeta.ZeroFreeTheory) := by
  exact
    { edge_nonzero := fun K _ _ _ _ hz => Conjectures.Bsd.ErUpperMegaB.Zeta.edge_nonzero K hz
      zeros_strip := fun K _ _ _ _ hz => Conjectures.Bsd.ErUpperMegaB.Zeta.zeros_strip K hz
      no_real_zero := fun s => Conjectures.Bsd.ErUpperMegaB.Zeta.no_real_zero s }

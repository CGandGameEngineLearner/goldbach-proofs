import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.Bridge

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

/-!
Window lower bound Case B1 (`η * V ≤ p ≤ V / 2`, `β ≤ R^{3/5}`):
exact closed-polygon layer phases (`arcsin` IVT), exact `SU(2)` highest-weight
single-site compression identities (`(FnS2)`–`(FnS3)` under arbitrary `g ∈ SU(2)`),
and Hopf-integral projection bounds, following Chapter 31 of
LUOLINGc325/EDGE-Public papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section LowerB1

/-! ### 1. Closed-polygon layer phases for unequal slice weights -/

/-- Exact closed-polygon layer phases with `8 π / z` step and `32 π / z` Riemann-sum error. -/
lemma closed_polygon {z : ℕ} (hz : 8 ≤ z) (w : Fin z → ℝ)
    (hw_pos : ∀ s, 0 < w s) (hw_sum : ∑ s, w s = 1)
    (hw_hi : ∀ s, w s ≤ 2 / (z : ℝ)) :
    ∃ (ω : Fin z → ℂ),
      (∀ s, ‖ω s‖ = 1) ∧
      (∑ s, (w s : ℂ) * ω s = 0) ∧
      (∀ s : Fin z, ‖ω ⟨(s.val + 1) % z, Nat.mod_lt _ (by omega)⟩ - ω s‖ ≤ 8 * Real.pi / (z : ℝ)) ∧
      |∑ s, w s * (ω s).re ^ 2 - 1 / 2| ≤ 32 * Real.pi / (z : ℝ) ∧
      |∑ s, w s * (ω s).im ^ 2 - 1 / 2| ≤ 32 * Real.pi / (z : ℝ) ∧
      |∑ s, w s * (ω s).re * (ω s).im| ≤ 32 * Real.pi / (z : ℝ) := by
  have hzp : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hcw_le : ∀ (c : ℝ), 0 ≤ c → c ≤ Real.pi → ∀ s, 0 ≤ c * w s ∧ c * w s ≤ 1 := fun c hc0 hcp s => by
    constructor
    · exact mul_nonneg hc0 (hw_pos s).le
    · have h1 := mul_le_mul hcp (hw_hi s) (hw_pos s).le Real.pi_pos.le
      have hz8 : (8 : ℝ) ≤ z := by exact_mod_cast hz
      have h2 : (2 : ℝ) / (z : ℝ) ≤ 1 / 4 := (div_le_div_iff₀ hzp (by norm_num)).mpr (by linarith only [hz8])
      have hpi : Real.pi < 4 := Real.pi_lt_four
      nlinarith [h1, h2]
  let f : ℝ → ℝ := fun c => ∑ s : Fin z, Real.arcsin (c * w s)
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  have hfpi : Real.pi ≤ f Real.pi := by
    have hge : ∀ s : Fin z, Real.pi * w s ≤ Real.arcsin (Real.pi * w s) := fun s => by
      obtain ⟨h0, h1⟩ := hcw_le Real.pi Real.pi_pos.le le_rfl s
      have hs := Real.sin_le (Real.arcsin_nonneg.mpr h0)
      rwa [Real.sin_arcsin (by linarith) h1] at hs
    calc Real.pi = ∑ s, Real.pi * w s := by rw [← Finset.mul_sum, hw_sum, mul_one]
      _ ≤ f Real.pi := Finset.sum_le_sum fun s _ => hge s
  obtain ⟨c, ⟨hc0, hcpi⟩, hc_eq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ Real.pi from Real.pi_pos.le)
    hf_cont.continuousOn ⟨by linarith [hf0, Real.pi_pos], hfpi⟩
  have hc_ge : 1 ≤ c := by
    by_contra hlt; push Not at hlt
    have hle : ∀ s : Fin z, Real.arcsin (c * w s) ≤ (Real.pi / 2) * (c * w s) := fun s => by
      obtain ⟨h0, h1⟩ := hcw_le c hc0 hcpi s
      have ht := Real.mul_le_sin (Real.arcsin_nonneg.mpr h0) (Real.arcsin_le_pi_div_two _)
      rw [Real.sin_arcsin (by linarith) h1] at ht
      have hmul := mul_le_mul_of_nonneg_left ht (show 0 ≤ Real.pi / 2 by positivity)
      have hsimp : (Real.pi / 2) * (2 / Real.pi * Real.arcsin (c * w s)) = Real.arcsin (c * w s) := by
        field_simp [Real.pi_ne_zero]
      linarith only [hmul, hsimp]
    have hsum : Real.pi ≤ (Real.pi / 2) * c := by
      calc Real.pi = f c := hc_eq.symm
        _ ≤ ∑ s, (Real.pi / 2) * (c * w s) := Finset.sum_le_sum fun s _ => hle s
        _ = (Real.pi / 2) * c := by rw [← Finset.mul_sum, ← Finset.mul_sum, hw_sum, mul_one]
    nlinarith [Real.pi_pos]
  let α : Fin z → ℝ := fun s => Real.arcsin (c * w s)
  have hα_pos : ∀ s, 0 < α s := fun s => Real.arcsin_pos.mpr (mul_pos (by linarith) (hw_pos s))
  have hα_sum : ∑ s, α s = Real.pi := hc_eq
  have hα_bd : ∀ s : Fin z, α s ≤ 4 * Real.pi / (z : ℝ) := fun s => by
    obtain ⟨h0, h1⟩ := hcw_le c hc0 hcpi s
    have hle : α s ≤ (Real.pi / 2) * (c * w s) := by
      have ht := Real.mul_le_sin (Real.arcsin_nonneg.mpr h0) (Real.arcsin_le_pi_div_two _)
      rw [Real.sin_arcsin (by linarith) h1] at ht
      have hmul := mul_le_mul_of_nonneg_left ht (show 0 ≤ Real.pi / 2 by positivity)
      have hsimp : (Real.pi / 2) * (2 / Real.pi * α s) = α s := by field_simp [Real.pi_ne_zero]
      linarith only [hmul, hsimp]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    calc α s ≤ (Real.pi / 2) * (c * w s) := hle
      _ ≤ (Real.pi / 2) * (Real.pi * (2 / (z : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hcpi (hw_hi s) (hw_pos s).le Real.pi_pos.le) (by positivity)
      _ = Real.pi * (Real.pi / (z : ℝ)) := by ring
      _ ≤ Real.pi * (4 / (z : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpi4.le hzp.le) Real.pi_pos.le
      _ = 4 * Real.pi / (z : ℝ) := by ring
  let φ : ℕ → ℝ := fun k => 2 * ∑ s ∈ Finset.univ.filter (fun s : Fin z => s.val < k), α s
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφz : φ z = 2 * Real.pi := by
    dsimp [φ]; rw [show Finset.univ.filter (fun s : Fin z => s.val < z) = Finset.univ by
      ext s; simp [s.isLt], hα_sum]
  have hφ_step : ∀ s : Fin z, φ (s.val + 1) - φ s.val = 2 * α s := fun s => by
    dsimp [φ]
    have hins : Finset.univ.filter (fun r : Fin z => r.val < s.val + 1) =
        insert s (Finset.univ.filter (fun r : Fin z => r.val < s.val)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hins, Finset.sum_insert (by simp)]; ring
  let θ : Fin z → ℝ := fun s => (φ s.val + φ (s.val + 1)) / 2
  let ω : Fin z → ℂ := fun s => Complex.exp (Complex.I * ((θ s + Real.pi / 2 : ℝ) : ℂ))
  have hω_re : ∀ s, (ω s).re = -Real.sin (θ s) := fun s => by
    dsimp [ω]; rw [show Complex.I * ((θ s + Real.pi / 2 : ℝ) : ℂ) = ((θ s + Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_add_pi_div_two]
  have hω_im : ∀ s, (ω s).im = Real.cos (θ s) := fun s => by
    dsimp [ω]; rw [show Complex.I * ((θ s + Real.pi / 2 : ℝ) : ℂ) = ((θ s + Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_add_pi_div_two]
  have hnorm : ∀ s, ‖ω s‖ = 1 := fun s => Complex.norm_exp_I_mul_ofReal _
  have hstep_eq : ∀ s : Fin z,
      Complex.exp (Complex.I * (φ (s.val + 1) : ℂ)) - Complex.exp (Complex.I * (φ s.val : ℂ)) =
      ((2 * c * w s : ℝ) : ℂ) * ω s := fun s => by
    have hs := hφ_step s
    have hmid1 : φ (s.val + 1) = θ s + α s := by dsimp [θ]; linarith only [hs]
    have hmid2 : φ s.val = θ s - α s := by dsimp [θ]; linarith only [hs]
    rw [hmid1, hmid2,
      show Complex.I * ((θ s + α s : ℝ) : ℂ) = Complex.I * (θ s : ℂ) + Complex.I * (α s : ℂ) by push_cast; ring,
      show Complex.I * ((θ s - α s : ℝ) : ℂ) = Complex.I * (θ s : ℂ) - Complex.I * (α s : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_sub, div_eq_mul_inv, ← mul_sub]
    have hsin : Complex.exp (Complex.I * (α s : ℂ)) - (Complex.exp (Complex.I * (α s : ℂ)))⁻¹ =
        (2 * Real.sin (α s) : ℝ) * Complex.I := by
      rw [← Complex.exp_neg, show -(Complex.I * (α s : ℂ)) = ((-α s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * (α s : ℂ) = (α s : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
    rw [hsin]
    have hI : Complex.I = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hsin_eq : Real.sin (α s) = c * w s := by
      obtain ⟨h0, h1⟩ := hcw_le c hc0 hcpi s; exact Real.sin_arcsin (by linarith) h1
    dsimp [ω]; rw [show Complex.I * ((θ s + Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * (θ s : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, ← hI, hsin_eq]; push_cast; ring
  have hsum0 : ∑ s : Fin z, (w s : ℂ) * ω s = 0 := by
    have htel : ∑ s : Fin z, (Complex.exp (Complex.I * (φ (s.val + 1) : ℂ)) -
        Complex.exp (Complex.I * (φ s.val : ℂ))) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => Complex.exp (Complex.I * (φ (k + 1) : ℂ)) -
        Complex.exp (Complex.I * (φ k : ℂ))), Finset.sum_range_sub (fun k => Complex.exp (Complex.I * (φ k : ℂ))),
        hφz, hφ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, sub_self]
    simp_rw [hstep_eq] at htel
    have hfac : ((2 * c : ℝ) : ℂ) * ∑ s : Fin z, (w s : ℂ) * ω s = 0 := by
      rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun s _ => ?_).trans htel; push_cast; ring
    have hc_ne : ((2 * c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 2 * c ≠ 0)
    exact (mul_eq_zero.mp hfac).resolve_left hc_ne
  have hdiff_exp : ∀ a b : ℝ,
      ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := fun a b => by
    rw [show Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
      norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    have hns : Complex.normSq (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) =
        (2 * Real.sin ((a - b) / 2)) ^ 2 := by
      rw [show Complex.I * ((a - b : ℝ) : ℂ) = ((a - b : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re,
        Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
      have hc' := Real.cos_two_mul ((a - b) / 2)
      have hs' := Real.sin_two_mul ((a - b) / 2)
      have hp' := Real.sin_sq_add_cos_sq ((a - b) / 2)
      rw [show 2 * ((a - b) / 2) = a - b by ring] at hc' hs'
      rw [hc', hs']
      have h1 : 2 * Real.cos ((a - b) / 2) ^ 2 - 1 - 1 = -2 * Real.sin ((a - b) / 2) ^ 2 := by
        linarith only [hp']
      rw [h1]
      nlinarith only [hp', sq_nonneg (Real.sin ((a - b) / 2))]
    have hsq := congrArg Real.sqrt hns
    rw [show Real.sqrt (Complex.normSq (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1)) =
        ‖Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1‖ by
          rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)],
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    rw [hsq]; linarith only [Real.abs_sin_le_abs (x := (a - b) / 2),
      show |(a - b) / 2| = |a - b| / 2 by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
  have hstep_ω : ∀ s : Fin z,
      ‖ω ⟨(s.val + 1) % z, Nat.mod_lt _ (by omega)⟩ - ω s‖ ≤ 8 * Real.pi / (z : ℝ) := fun s => by
    let s' : Fin z := ⟨(s.val + 1) % z, Nat.mod_lt _ (by omega)⟩
    have h1 : ‖ω s' - ω s‖ ≤ |θ s' - θ s| := by
      dsimp [ω]; refine (hdiff_exp _ _).trans_eq (by congr 1; ring)
    by_cases hlast : s.val + 1 < z
    · have hs' : s'.val = s.val + 1 := Nat.mod_eq_of_lt hlast
      have hdiff : θ s' - θ s = α s + α s' := by
        dsimp [θ]; have h2 := hφ_step s'; rw [hs'] at h2 ⊢; linarith only [hφ_step s, h2]
      rw [hdiff, abs_of_pos (add_pos (hα_pos s) (hα_pos s'))] at h1
      linarith only [h1, hα_bd s, hα_bd s', show 8 * Real.pi / (z : ℝ) = 4 * Real.pi / (z : ℝ) + 4 * Real.pi / (z : ℝ) by ring]
    · have hs_eq : s.val + 1 = z := by have := s.isLt; omega
      have hs'0 : s'.val = 0 := by dsimp [s']; rw [hs_eq, Nat.mod_self]
      have hθ_wrap : θ s' + 2 * Real.pi - θ s = α s + α s' := by
        dsimp [θ]; rw [hs'0, hs_eq, hφz, hφ0]
        have hs1 := hφ_step s'; rw [hs'0, hφ0] at hs1
        have hs2 := hφ_step s; rw [hs_eq, hφz] at hs2
        linarith only [hs1, hs2]
      have hper : ω s' = Complex.exp (Complex.I * ((θ s' + 2 * Real.pi + Real.pi / 2 : ℝ) : ℂ)) := by
        dsimp [ω]; rw [show Complex.I * ((θ s' + 2 * Real.pi + Real.pi / 2 : ℝ) : ℂ) =
            Complex.I * ((θ s' + Real.pi / 2 : ℝ) : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have h1' : ‖ω s' - ω s‖ ≤ |θ s' + 2 * Real.pi - θ s| := by
        rw [hper]; dsimp [ω]; refine (hdiff_exp _ _).trans_eq (by congr 1; ring)
      rw [hθ_wrap, abs_of_pos (add_pos (hα_pos s) (hα_pos s'))] at h1'
      linarith only [h1', hα_bd s, hα_bd s', show 8 * Real.pi / (z : ℝ) = 4 * Real.pi / (z : ℝ) + 4 * Real.pi / (z : ℝ) by ring]
  -- Riemann-sum bound for `∑ w_s e^{2 i θ_s}` via `|c w_s - α s| ≤ α s^3 / 6` and exact telescoping!
  have h2θ_bd : ‖∑ s : Fin z, (w s : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))‖ ≤
      64 * Real.pi / (z : ℝ) := by
    have htel : ∑ s : Fin z, (Complex.exp (Complex.I * ((2 * φ (s.val + 1) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((2 * φ s.val : ℝ) : ℂ))) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => Complex.exp (Complex.I * ((2 * φ (k + 1) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((2 * φ k : ℝ) : ℂ))),
        Finset.sum_range_sub (fun k => Complex.exp (Complex.I * ((2 * φ k : ℝ) : ℂ))),
        hφz, hφ0, show 2 * (0 : ℝ) = 0 by ring, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        show Complex.I * ((2 * (2 * Real.pi) : ℝ) : ℂ) = (2 : ℕ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul_two_pi_mul_I 2, sub_self]
    -- Compare `2 * c * w s * exp(2 i θ s)` with `∫_{φ s}^{φ (s+1)} exp(2 i t) dt = (e^{2 i φ(s+1)} - e^{2 i φ s}) / (2 i)`.
    have hα_to_w : ∀ s : Fin z, |α s - c * w s| ≤ (4 * Real.pi / (z : ℝ)) * α s := fun s => by
      obtain ⟨h0, h1⟩ := hcw_le c hc0 hcpi s
      have hs : Real.sin (α s) = c * w s := Real.sin_arcsin (by linarith) h1
      have hlo : α s - α s ^ 3 / 6 ≤ Real.sin (α s) := by
        let g : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 6
        have hg' : ∀ t, HasDerivAt g (Real.cos t - 1 + t ^ 2 / 2) t := fun t =>
          ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
            (((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by norm_num; ring))
        have hm : Monotone g := monotone_of_deriv_nonneg (fun t => (hg' t).differentiableAt) fun t => by
          rw [(hg' t).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
        have := hm (Real.arcsin_nonneg.mpr h0); simp only [g, Real.sin_zero] at this; linarith
      have hhi : Real.sin (α s) ≤ α s := Real.sin_le (Real.arcsin_nonneg.mpr h0)
      rw [← hs, abs_of_nonneg (by linarith)]
      have hα_le1 : α s ≤ 2 := by
        have := hα_bd s; have hz8 : (8 : ℝ) ≤ z := by exact_mod_cast hz
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have : 4 * Real.pi / (z : ℝ) ≤ 2 := (div_le_iff₀ hzp).mpr (by nlinarith)
        linarith
      have hsq : α s ^ 2 / 6 ≤ 4 * Real.pi / (z : ℝ) := by
        have := hα_bd s; nlinarith [Real.arcsin_nonneg.mpr h0]
      nlinarith [Real.arcsin_nonneg.mpr h0]
    have hpt : ∀ s : Fin z,
        ‖((2 * α s : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ)) -
          (Complex.exp (Complex.I * ((2 * φ (s.val + 1) : ℝ) : ℂ)) -
           Complex.exp (Complex.I * ((2 * φ s.val : ℝ) : ℂ))) / (2 * Complex.I)‖ ≤
        (16 * Real.pi / (z : ℝ)) * α s := fun s => by
      have hs := hφ_step s
      have hm1 : 2 * φ (s.val + 1) = 2 * θ s + 2 * α s := by dsimp [θ]; linarith only [hs]
      have hm2 : 2 * φ s.val = 2 * θ s - 2 * α s := by dsimp [θ]; linarith only [hs]
      rw [hm1, hm2,
        show Complex.I * ((2 * θ s + 2 * α s : ℝ) : ℂ) = Complex.I * ((2 * θ s : ℝ) : ℂ) + Complex.I * ((2 * α s : ℝ) : ℂ) by push_cast; ring,
        show Complex.I * ((2 * θ s - 2 * α s : ℝ) : ℂ) = Complex.I * ((2 * θ s : ℝ) : ℂ) - Complex.I * ((2 * α s : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, Complex.exp_sub,
        show Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ)) / Complex.exp (Complex.I * ((2 * α s : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ)) * (Complex.exp (Complex.I * ((2 * α s : ℝ) : ℂ)))⁻¹ from
          div_eq_mul_inv _ _, ← mul_sub]
      have hsin : (Complex.exp (Complex.I * ((2 * α s : ℝ) : ℂ)) - (Complex.exp (Complex.I * ((2 * α s : ℝ) : ℂ)))⁻¹) / (2 * Complex.I) =
          (Real.sin (2 * α s) : ℂ) := by
        rw [← Complex.exp_neg, show -(Complex.I * ((2 * α s : ℝ) : ℂ)) = ((-(2 * α s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          show Complex.I * ((2 * α s : ℝ) : ℂ) = ((2 * α s : ℝ) : ℂ) * Complex.I by ring,
          Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        field_simp [Complex.I_ne_zero]; push_cast; ring
      rw [mul_div_assoc, hsin, mul_comm (Complex.exp _), ← sub_mul, norm_mul,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      have he : ‖((2 * α s : ℝ) : ℂ) - (Real.sin (2 * α s) : ℂ)‖ = 2 * α s - Real.sin (2 * α s) := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Real.sin_le (by linarith [hα_pos s])))]
      rw [he]
      have hlo : 2 * α s - (2 * α s) ^ 3 / 6 ≤ Real.sin (2 * α s) := by
        let g : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 6
        have hg' : ∀ t, HasDerivAt g (Real.cos t - 1 + t ^ 2 / 2) t := fun t =>
          ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
            (((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by norm_num; ring))
        have hm : Monotone g := monotone_of_deriv_nonneg (fun t => (hg' t).differentiableAt) fun t => by
          rw [(hg' t).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
        have := hm (show 0 ≤ 2 * α s by linarith [hα_pos s]); simp only [g, Real.sin_zero] at this; linarith
      have hα_le : α s ≤ 4 * Real.pi / (z : ℝ) := hα_bd s
      have hα_le2 : α s ≤ 2 := by
        have hz8 : (8 : ℝ) ≤ z := by exact_mod_cast hz
        have hpi : Real.pi < 4 := Real.pi_lt_four
        exact hα_le.trans ((div_le_iff₀ hzp).mpr (by nlinarith))
      have hsq : (2 * α s) ^ 3 / 6 ≤ (16 * Real.pi / (z : ℝ)) * α s := by
        have hmul := mul_le_mul hα_le hα_le2 (hα_pos s).le (by positivity)
        have h1 : (2 * α s) ^ 2 / 6 ≤ 8 * Real.pi / (z : ℝ) := by
          linarith only [hmul, show (2 * α s) ^ 2 / 6 = (2 / 3 : ℝ) * (α s * α s) by ring,
            show (4 * Real.pi / (z : ℝ)) * 2 = 8 * Real.pi / (z : ℝ) by ring,
            show (0 : ℝ) ≤ 4 * Real.pi / (z : ℝ) by positivity]
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * α s by linarith only [hα_pos s])
        linarith only [h2, show (2 * α s) ^ 2 / 6 * (2 * α s) = (2 * α s) ^ 3 / 6 by ring,
          show (8 * Real.pi / (z : ℝ)) * (2 * α s) = (16 * Real.pi / (z : ℝ)) * α s by ring]
      linarith only [hlo, hsq]
    have hsum1 : ‖∑ s : Fin z, ((2 * α s : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))‖ ≤
        16 * Real.pi ^ 2 / (z : ℝ) := by
      have hzero : ∑ s : Fin z, (Complex.exp (Complex.I * ((2 * φ (s.val + 1) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((2 * φ s.val : ℝ) : ℂ))) / (2 * Complex.I) = 0 := by
        rw [← Finset.sum_div, htel, zero_div]
      rw [show (∑ s : Fin z, ((2 * α s : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))) =
          ∑ s : Fin z, (((2 * α s : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ)) -
            (Complex.exp (Complex.I * ((2 * φ (s.val + 1) : ℝ) : ℂ)) -
             Complex.exp (Complex.I * ((2 * φ s.val : ℝ) : ℂ))) / (2 * Complex.I)) by
        rw [Finset.sum_sub_distrib, hzero, sub_zero]]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => hpt s).trans_eq (by
        rw [← Finset.mul_sum, hα_sum]; ring))
    have hsum2 : ‖∑ s : Fin z, ((2 * c * w s : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))‖ ≤
        16 * Real.pi ^ 2 / (z : ℝ) + 8 * Real.pi ^ 2 / (z : ℝ) := by
      have hdiff : ‖∑ s : Fin z, (((2 * c * w s : ℝ) : ℂ) - ((2 * α s : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))‖ ≤ 8 * Real.pi ^ 2 / (z : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ s : Fin z, 2 * ((4 * Real.pi / (z : ℝ)) * α s) := Finset.sum_le_sum fun s _ => by
              rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
                Real.norm_eq_abs, show 2 * c * w s - 2 * α s = -(2 * (α s - c * w s)) by ring,
                abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              exact mul_le_mul_of_nonneg_left (hα_to_w s) (by norm_num)
          _ = 8 * Real.pi ^ 2 / (z : ℝ) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, hα_sum]; ring
      have heq : ∑ s : Fin z, ((2 * c * w s : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ)) =
          (∑ s : Fin z, (((2 * c * w s : ℝ) : ℂ) - ((2 * α s : ℝ) : ℂ)) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))) +
          (∑ s : Fin z, ((2 * α s : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have htr := norm_add_le
        (∑ s : Fin z, (((2 * c * w s : ℝ) : ℂ) - ((2 * α s : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ)))
        (∑ s : Fin z, ((2 * α s : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ)))
      rw [heq]; linarith only [htr, hdiff, hsum1]
    have hfac : 2 * c * ‖∑ s : Fin z, (w s : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))‖ =
        ‖∑ s : Fin z, ((2 * c * w s : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))‖ := by
      conv_lhs => rw [show 2 * c = ‖((2 * c : ℝ) : ℂ)‖ by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
      rw [← norm_mul, Finset.mul_sum]
      refine congrArg (fun u : ℂ => ‖u‖) (Finset.sum_congr rfl fun s _ => ?_)
      rw [← mul_assoc]; congr 1; push_cast; ring
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h24 : 2 * c * ‖∑ s : Fin z, (w s : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))‖ ≤
        24 * Real.pi ^ 2 / (z : ℝ) := by
      linarith only [hfac, hsum2, show 16 * Real.pi ^ 2 / (z : ℝ) + 8 * Real.pi ^ 2 / (z : ℝ) = 24 * Real.pi ^ 2 / (z : ℝ) by ring]
    have h12 : 12 * Real.pi ^ 2 / (z : ℝ) ≤ 64 * Real.pi / (z : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith only [Real.pi_pos, hpi4]) hzp.le
    have hnn := norm_nonneg (∑ s : Fin z, (w s : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ)))
    have h2l : 2 * ‖∑ s : Fin z, (w s : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))‖ ≤
        24 * Real.pi ^ 2 / (z : ℝ) := by nlinarith only [h24, hc_ge, hnn]
    linarith only [h2l, h12, show 24 * Real.pi ^ 2 / (z : ℝ) = 2 * (12 * Real.pi ^ 2 / (z : ℝ)) by ring]
  have hre_bd : |∑ s, w s * Real.cos (2 * θ s)| ≤ 64 * Real.pi / (z : ℝ) := by
    have hre : (∑ s : Fin z, (w s : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))).re =
        ∑ s, w s * Real.cos (2 * θ s) := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [show Complex.I * ((2 * θ s : ℝ) : ℂ) = ((2 * θ s : ℝ) : ℂ) * Complex.I by ring,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [← hre]; exact (Complex.abs_re_le_norm _).trans h2θ_bd
  have him_bd : |∑ s, w s * Real.sin (2 * θ s)| ≤ 64 * Real.pi / (z : ℝ) := by
    have him : (∑ s : Fin z, (w s : ℂ) * Complex.exp (Complex.I * ((2 * θ s : ℝ) : ℂ))).im =
        ∑ s, w s * Real.sin (2 * θ s) := by
      rw [Complex.im_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [show Complex.I * ((2 * θ s : ℝ) : ℂ) = ((2 * θ s : ℝ) : ℂ) * Complex.I by ring,
        Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rw [← him]; exact (Complex.abs_im_le_norm _).trans h2θ_bd
  refine ⟨ω, hnorm, hsum0, hstep_ω, ?_, ?_, ?_⟩
  · have he : ∑ s, w s * (ω s).re ^ 2 - 1 / 2 = -(1 / 2) * ∑ s, w s * Real.cos (2 * θ s) := by
      have h1 : ∀ s, (ω s).re ^ 2 = (1 - Real.cos (2 * θ s)) / 2 := fun s => by
        rw [hω_re, neg_sq]; have := Real.cos_two_mul (θ s); have := Real.sin_sq_add_cos_sq (θ s); linarith
      simp_rw [h1]
      calc ∑ s, w s * ((1 - Real.cos (2 * θ s)) / 2) - 1 / 2
          = (1 / 2) * (∑ s, w s) - (1 / 2) * (∑ s, w s * Real.cos (2 * θ s)) - 1 / 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hw_sum]; ring
    rw [he, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    linarith only [hre_bd, show 32 * Real.pi / (z : ℝ) = (1 / 2) * (64 * Real.pi / (z : ℝ)) by ring]
  · have he : ∑ s, w s * (ω s).im ^ 2 - 1 / 2 = (1 / 2) * ∑ s, w s * Real.cos (2 * θ s) := by
      have h1 : ∀ s, (ω s).im ^ 2 = (1 + Real.cos (2 * θ s)) / 2 := fun s => by
        rw [hω_im]; have := Real.cos_two_mul (θ s); linarith
      simp_rw [h1]
      calc ∑ s, w s * ((1 + Real.cos (2 * θ s)) / 2) - 1 / 2
          = (1 / 2) * (∑ s, w s) + (1 / 2) * (∑ s, w s * Real.cos (2 * θ s)) - 1 / 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hw_sum]; ring
    rw [he, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    linarith only [hre_bd, show 32 * Real.pi / (z : ℝ) = (1 / 2) * (64 * Real.pi / (z : ℝ)) by ring]
  · have he : ∑ s, w s * (ω s).re * (ω s).im = -(1 / 2) * ∑ s, w s * Real.sin (2 * θ s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [hω_re, hω_im, Real.sin_two_mul]; ring
    rw [he, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    linarith only [him_bd, show 32 * Real.pi / (z : ℝ) = (1 / 2) * (64 * Real.pi / (z : ℝ)) by ring]

/-! ### 2. Exact `SU(2)` highest-weight single-site compression (`(FnS2)`–`(FnS3)`) -/

def indB {B : Type*} [DecidableEq B] (A : Finset B) (x : B) : Fin 2 :=
  if x ∈ A then 1 else 0

noncomputable def cinnerB {B : Type*} [Fintype B] (φ ψ : Finset B → ℂ) : ℂ :=
  ∑ A : Finset B, star (φ A) * ψ A

noncomputable def actAllB {B : Type*} [Fintype B] [DecidableEq B]
    (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Finset B → ℂ) : Finset B → ℂ :=
  fun A => ∑ C : Finset B, (∏ x : B, g (indB A x) (indB C x)) * ψ C

noncomputable def actSiteB {B : Type*} [DecidableEq B]
    (M : Matrix (Fin 2) (Fin 2) ℂ) (x : B) (ψ : Finset B → ℂ) : Finset B → ℂ :=
  fun A => ∑ i : Fin 2, M (indB A x) i * ψ (if i = 1 then insert x A else A.erase x)

lemma sum_finset_prodB {B : Type*} [Fintype B] [DecidableEq B] (f : B → Fin 2 → ℂ) :
    ∑ C : Finset B, ∏ x : B, f x (indB C x) = ∏ x : B, (f x 0 + f x 1) := by
  let e : (B → Fin 2) ≃ Finset B :=
    { toFun := fun σ => Finset.univ.filter fun x => σ x = 1
      invFun := indB
      left_inv := fun σ => funext fun x => by
        unfold indB; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases hx : σ x using Fin.cases with
        | zero => simp [hx]
        | succ j =>
          have hj : j = 0 := Fin.eq_zero j; subst hj; simp [hx]
      right_inv := fun C => by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, indB]
        by_cases h : x ∈ C <;> simp [h] }
  rw [← Equiv.sum_comp e]
  have he : ∀ σ : B → Fin 2, ∏ x : B, f x (indB (e σ) x) = ∏ x : B, f x (σ x) := fun σ =>
    Finset.prod_congr rfl fun x _ => congrArg (f x) (congr_fun (e.left_inv σ) x)
  simp_rw [he, ← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun x _ => by rw [Fin.sum_univ_two]

lemma actAllB_one {B : Type*} [Fintype B] [DecidableEq B] (ψ : Finset B → ℂ) :
    actAllB (1 : Matrix (Fin 2) (Fin 2) ℂ) ψ = ψ := by
  funext A; unfold actAllB
  rw [Finset.sum_eq_single A]
  · simp [Matrix.one_apply]
  · intro C _ hne
    have hex : ∃ x : B, indB A x ≠ indB C x := by
      by_contra hall; push Not at hall; apply hne; ext x
      have hx := hall x; unfold indB at hx
      by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ C <;> simp_all
    obtain ⟨x, hx⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [Matrix.one_apply, hx]), zero_mul]
  · intro h; exact absurd (Finset.mem_univ A) h

lemma actAllB_mul {B : Type*} [Fintype B] [DecidableEq B]
    (g1 g2 : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Finset B → ℂ) :
    actAllB g1 (actAllB g2 ψ) = actAllB (g1 * g2) ψ := by
  funext A; unfold actAllB
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1
  calc ∑ D : Finset B, (∏ x, g1 (indB A x) (indB D x)) * ∏ x, g2 (indB D x) (indB C x)
      = ∑ D : Finset B, ∏ x, g1 (indB A x) (indB D x) * g2 (indB D x) (indB C x) :=
          Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm
    _ = ∏ x, (g1 (indB A x) 0 * g2 0 (indB C x) + g1 (indB A x) 1 * g2 1 (indB C x)) :=
          sum_finset_prodB fun x i => g1 (indB A x) i * g2 i (indB C x)
    _ = ∏ x, (g1 * g2) (indB A x) (indB C x) :=
          Finset.prod_congr rfl fun x _ => by simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma cinnerB_actAllB {B : Type*} [Fintype B] [DecidableEq B]
    (g : Matrix (Fin 2) (Fin 2) ℂ) (φ ψ : Finset B → ℂ) :
    cinnerB φ (actAllB g ψ) = cinnerB (actAllB gᴴ φ) ψ := by
  unfold cinnerB actAllB
  simp_rw [Finset.mul_sum, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun A _ => ?_
  simp only [star_mul, star_prod, Matrix.conjTranspose_apply, star_star]; ring

lemma actAllB_actSiteB_comm {B : Type*} [Fintype B] [DecidableEq B]
    (g M : Matrix (Fin 2) (Fin 2) ℂ) (x : B) (ψ : Finset B → ℂ) :
    actAllB g (actSiteB M x ψ) = actSiteB (g * M) x (fun C =>
      ∑ D : Finset B, (∏ y ∈ Finset.univ.erase x, g (indB C y) (indB D y)) *
        (if indB C x = indB D x then ψ D else 0)) := by
  funext A; unfold actAllB actSiteB
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hL : ∑ j : Fin 2, ∑ C : Finset B, (∏ y, g (indB A y) (indB C y)) * (M (indB C x) j *
        ψ (if j = 1 then insert x C else C.erase x)) =
      ∑ j : Fin 2, ∑ D : Finset B,
        (if indB D x = j then (∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y)) * (g * M) (indB A x) j * ψ D else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    let eC : (Fin 2 × {D : Finset B // indB D x = j}) ≃ {C : Finset B // indB C x = 0 ∨ indB C x = 1} :=
      { toFun := fun ⟨i, ⟨D, _⟩⟩ => ⟨if i = 1 then insert x D else D.erase x, by
          by_cases h : i = 1 <;> simp [indB, h]⟩
        invFun := fun ⟨C, _⟩ => (indB C x, ⟨if j = 1 then insert x C else C.erase x, by
          fin_cases j <;> simp [indB]⟩)
        left_inv := fun ⟨i, ⟨D, hD⟩⟩ => Prod.ext (by
          fin_cases i <;> simp [indB]) (Subtype.ext (by
          ext y; by_cases hy : y = x
          · subst hy; unfold indB at hD
            fin_cases j
            · have hny : y ∉ D := by intro hm; simp [hm] at hD
              by_cases hi : i = 1 <;> simp [hi, hny]
            · have hhy : y ∈ D := by by_contra hm; simp [hm] at hD
              by_cases hi : i = 1 <;> simp [hi, hhy]
          · by_cases hj : j = 1 <;> by_cases hi : i = 1 <;> simp [hj, hi, hy]))
        right_inv := fun ⟨C, _⟩ => Subtype.ext (by
          ext y; by_cases hy : y = x
          · subst hy; unfold indB; fin_cases j <;> (by_cases hc : y ∈ C <;> simp [hc])
          · by_cases hj : j = 1 <;> by_cases hc : x ∈ C <;> simp [indB, hj, hc, hy]) }
    have hsplit_C : ∑ C : Finset B, (∏ y, g (indB A y) (indB C y)) * (M (indB C x) j *
          ψ (if j = 1 then insert x C else C.erase x)) =
        ∑ p : Fin 2 × {D : Finset B // indB D x = j},
          (∏ y ∈ Finset.univ.erase x, g (indB A y) (indB p.2.1 y)) *
          (g (indB A x) p.1 * M p.1 j) * ψ p.2.1 := by
      have hu : ∑ C : Finset B, (∏ y, g (indB A y) (indB C y)) * (M (indB C x) j *
            ψ (if j = 1 then insert x C else C.erase x)) =
          ∑ C : {C : Finset B // indB C x = 0 ∨ indB C x = 1},
            (∏ y, g (indB A y) (indB C.1 y)) * (M (indB C.1 x) j * ψ (if j = 1 then insert x C.1 else C.1.erase x)) :=
        (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun C => by
          cases h : indB C x using Fin.cases with
          | zero => left; rfl
          | succ k => right; exact congrArg Fin.succ (Fin.eq_zero k)) _ _ fun _ => rfl).symm
      rw [hu, ← Equiv.sum_comp eC]
      refine Finset.sum_congr rfl fun ⟨i, ⟨D, hD⟩⟩ _ => ?_
      have hi : indB (eC (i, ⟨D, hD⟩)).1 x = i := by
        dsimp [eC]; fin_cases i <;> simp [indB]
      have hrest : ∏ y ∈ Finset.univ.erase x, g (indB A y) (indB (eC (i, ⟨D, hD⟩)).1 y) =
          ∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y) :=
        Finset.prod_congr rfl fun y hy => by
          have hne : y ≠ x := (Finset.mem_erase.mp hy).1
          have hi_eq : indB (eC (i, ⟨D, hD⟩)).1 y = indB D y := by
            fin_cases i
            · change indB (D.erase x) y = indB D y; simp [indB, hne]
            · change indB (insert x D) y = indB D y; simp [indB, hne]
          rw [hi_eq]
      have hset : (if j = 1 then insert x (eC (i, ⟨D, hD⟩)).1 else (eC (i, ⟨D, hD⟩)).1.erase x) = D := by
        ext y; by_cases hy : y = x
        · subst hy; unfold indB at hD
          fin_cases j
          · have hny : y ∉ D := by intro hm; simp [hm] at hD
            fin_cases i
            · change y ∈ (D.erase y).erase y ↔ y ∈ D; simp [hny]
            · change y ∈ (insert y D).erase y ↔ y ∈ D; simp [hny]
          · have hhy : y ∈ D := by by_contra hm; simp [hm] at hD
            fin_cases i
            · change y ∈ insert y (D.erase y) ↔ y ∈ D; simp [hhy]
            · change y ∈ insert y (insert y D) ↔ y ∈ D; simp [hhy]
        · fin_cases j <;> fin_cases i <;> simp [eC, hy]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), hi, hrest, hset]; ring
    rw [hsplit_C, Fintype.sum_prod_type, Finset.sum_comm]
    have hlhs : ∑ D : {D : Finset B // indB D x = j}, ∑ i : Fin 2,
          (∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D.1 y)) * (g (indB A x) i * M i j) * ψ D.1 =
        ∑ D : {D : Finset B // indB D x = j},
          (∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D.1 y)) * (g * M) (indB A x) j * ψ D.1 :=
      Finset.sum_congr rfl fun D _ => by
        rw [Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hlhs, ← Finset.sum_filter]
    exact Finset.sum_bij (fun D _ => D.1) (fun D _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun D hD => ⟨⟨D, (Finset.mem_filter.mp hD).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hL]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hj : indB D x = j
  · simp only [hj, ite_true]
    have hD_ind : indB (if j = 1 then insert x A else A.erase x) x = indB D x := by
      rw [hj]; fin_cases j <;> simp [indB]
    have hrest : ∏ y ∈ Finset.univ.erase x, g (indB (if j = 1 then insert x A else A.erase x) y) (indB D y) =
        ∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y) :=
      Finset.prod_congr rfl fun y hy => by
        have hne : y ≠ x := (Finset.mem_erase.mp hy).1
        rw [show indB (if j = 1 then insert x A else A.erase x) y = indB A y by
          fin_cases j <;> simp [indB, hne]]
    rw [hD_ind, hj, ite_eq_left rfl, hrest]; ring
  · have hD_ne : indB (if j = 1 then insert x A else A.erase x) x ≠ indB D x := by
      intro he; apply hj; rw [← he]; fin_cases j <;> simp [indB]
    simp [hj, hD_ne]

lemma actAllB_conj_actSiteB {B : Type*} [Fintype B] [DecidableEq B]
    (g h M : Matrix (Fin 2) (Fin 2) ℂ) (hhg : h * g = 1) (x : B) (ψ : Finset B → ℂ) :
    actAllB g (actSiteB M x ψ) = actSiteB (g * M * h) x (actAllB g ψ) := by
  have heq : (g * M * h) * g = g * M := by rw [Matrix.mul_assoc, hhg, Matrix.mul_one]
  rw [actAllB_actSiteB_comm g M x ψ]
  have hrew : actSiteB (g * M * h) x (actAllB g ψ) =
      actSiteB ((g * M * h) * g) x (fun C =>
        ∑ D : Finset B, (∏ y ∈ Finset.univ.erase x, g (indB C y) (indB D y)) *
          (if indB C x = indB D x then ψ D else 0)) := by
    funext A; unfold actSiteB actAllB
    have hsplit_j : ∀ j : Fin 2, ∑ D : Finset B,
          (∏ y, g (indB (if j = 1 then insert x A else A.erase x) y) (indB D y)) * ψ D =
        ∑ i : Fin 2, g j i * ∑ D : Finset B,
          (∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y)) *
          (if i = indB D x then ψ D else 0) := fun j => by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => ?_
      have hAj : indB (if j = 1 then insert x A else A.erase x) x = j := by fin_cases j <;> simp [indB]
      have hrest : ∏ y ∈ Finset.univ.erase x, g (indB (if j = 1 then insert x A else A.erase x) y) (indB D y) =
          ∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y) :=
        Finset.prod_congr rfl fun y hy => by
          have hne : y ≠ x := (Finset.mem_erase.mp hy).1
          rw [show indB (if j = 1 then insert x A else A.erase x) y = indB A y by
            fin_cases j <;> simp [indB, hne]]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), hAj, hrest, Fin.sum_univ_two]
      generalize indB D x = d; fin_cases d <;> simp <;> ring
    simp_rw [hsplit_j, Finset.mul_sum]
    have hsw : ∑ j : Fin 2, ∑ i : Fin 2, ∑ D : Finset B,
          (g * M * h) (indB A x) j * (g j i * ((∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y)) *
            if i = indB D x then ψ D else 0)) =
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ D : Finset B,
          (g * M * h) (indB A x) j * (g j i * ((∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y)) *
            if i = indB D x then ψ D else 0)) := Finset.sum_comm
    refine hsw.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Fin.sum_univ_two]
    have h0 : indB (A.erase x) x = 0 := by simp [indB]
    have h1 : indB (insert x A) x = 1 := by simp [indB]
    have hsum_eq : (∑ D : Finset B, (g * M * h) (indB A x) 0 * (g 0 i *
          ((∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y)) * (if i = indB D x then ψ D else 0)))) +
        (∑ D : Finset B, (g * M * h) (indB A x) 1 * (g 1 i *
          ((∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y)) * (if i = indB D x then ψ D else 0)))) =
        ∑ D : Finset B, ((g * M * h) (indB A x) 0 * (g 0 i *
          ((∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y)) * (if i = indB D x then ψ D else 0))) +
        (g * M * h) (indB A x) 1 * (g 1 i *
          ((∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y)) * (if i = indB D x then ψ D else 0)))) :=
      (Finset.sum_add_distrib).symm
    refine hsum_eq.trans ?_
    have hrest_e : ∀ D : Finset B, ∏ y ∈ Finset.univ.erase x, g (indB (A.erase x) y) (indB D y) =
        ∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y) := fun D =>
      Finset.prod_congr rfl fun y hy => by
        rw [show indB (A.erase x) y = indB A y by simp [indB, (Finset.mem_erase.mp hy).1]]
    have hrest_i : ∀ D : Finset B, ∏ y ∈ Finset.univ.erase x, g (indB (insert x A) y) (indB D y) =
        ∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y) := fun D =>
      Finset.prod_congr rfl fun y hy => by
        rw [show indB (insert x A) y = indB A y by simp [indB, (Finset.mem_erase.mp hy).1]]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hmul : (g * M * h * g) (indB A x) i =
        (g * M * h) (indB A x) 0 * g 0 i + (g * M * h) (indB A x) 1 * g 1 i := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul]
    fin_cases i
    · change (g * M * h) (indB A x) 0 * (g 0 0 * ((∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y)) * if 0 = indB D x then ψ D else 0)) +
          (g * M * h) (indB A x) 1 * (g 1 0 * ((∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y)) * if 0 = indB D x then ψ D else 0)) =
        ((g * M * h) (indB A x) 0 * g 0 0 + (g * M * h) (indB A x) 1 * g 1 0) *
          ((∏ y ∈ Finset.univ.erase x, g (indB (A.erase x) y) (indB D y)) * if indB (A.erase x) x = indB D x then ψ D else 0)
      rw [h0, hrest_e]; ring
    · change (g * M * h) (indB A x) 0 * (g 0 1 * ((∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y)) * if 1 = indB D x then ψ D else 0)) +
          (g * M * h) (indB A x) 1 * (g 1 1 * ((∏ y ∈ Finset.univ.erase x, g (indB A y) (indB D y)) * if 1 = indB D x then ψ D else 0)) =
        ((g * M * h) (indB A x) 0 * g 0 1 + (g * M * h) (indB A x) 1 * g 1 1) *
          ((∏ y ∈ Finset.univ.erase x, g (indB (insert x A) y) (indB D y)) * if indB (insert x A) x = indB D x then ψ D else 0)
      rw [h1, hrest_i]; ring
  rw [hrew, heq]

/-- Raising operator on an arbitrary finite site type `B`. -/
noncomputable def LpB {B : Type*} [Fintype B] [DecidableEq B] (ψ : Finset B → ℂ) : Finset B → ℂ :=
  fun A => ∑ x : B, if x ∈ A then 0 else ψ (insert x A)

lemma actAllB_upper {B : Type*} [Fintype B] [DecidableEq B]
    (t : ℂ) {k : ℕ} {φ : Finset B → ℂ}
    (hsupp : ∀ A : Finset B, A.card ≠ k → φ A = 0) (htop : LpB φ = 0) :
    actAllB !![1, t; 0, 1] φ = φ := by
  funext A; unfold actAllB
  have hprod : ∀ C : Finset B,
      ∏ x : B, (!![(1 : ℂ), t; 0, 1] (indB A x) (indB C x)) =
      if A ⊆ C then t ^ (C.card - A.card) else 0 := fun C => by
    by_cases hsub : A ⊆ C
    · rw [ite_eq_left hsub]
      have hent : ∀ x : B, !![(1 : ℂ), t; 0, 1] (indB A x) (indB C x) =
          if x ∈ C \ A then t else 1 := fun x => by
        unfold indB; by_cases hA : x ∈ A <;> by_cases hC : x ∈ C
        · simp [hA, hC, Finset.mem_sdiff]
        · exact absurd (hsub hA) hC
        · simp [hA, hC, Finset.mem_sdiff]
        · simp [hA, hC, Finset.mem_sdiff]
      have hfs : Finset.univ.filter (fun x : B => x ∈ C \ A) = C \ A := by ext x; simp
      rw [show (∏ x : B, !![(1 : ℂ), t; 0, 1] (indB A x) (indB C x)) =
          ∏ x : B, if x ∈ C \ A then t else 1 from Finset.prod_congr rfl fun x _ => hent x,
        Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hfs,
        Finset.card_sdiff_of_subset hsub]
    · rw [ite_eq_right hsub]
      obtain ⟨x, hxA, hxC⟩ := Finset.not_subset.mp hsub
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [indB, hxA, hxC])
  simp_rw [hprod]
  by_cases hle : A.card ≤ k
  · have hsum_k : ∑ C : Finset B, (if A ⊆ C then t ^ (C.card - A.card) else 0) * φ C =
        t ^ (k - A.card) * ∑ C ∈ Finset.univ.filter (fun C : Finset B => A ⊆ C ∧ C.card = k), φ C := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun C _ => ?_
      by_cases hC : C.card = k
      · by_cases hs : A ⊆ C <;> simp [hs, hC]
      · simp [hsupp C hC, hC]
    rw [hsum_k]
    by_cases heq : A.card = k
    · have hfilt : Finset.univ.filter (fun C : Finset B => A ⊆ C ∧ C.card = k) = {A} := by
        ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hs, hc⟩ => (Finset.eq_of_subset_of_card_le hs (by omega)).symm,
          fun h => by subst h; exact ⟨le_rfl, heq⟩⟩
      rw [hfilt, Finset.sum_singleton, heq, Nat.sub_self, pow_zero, one_mul]
    · have hr : 1 ≤ k - A.card := by omega
      have hzero : ∑ C ∈ Finset.univ.filter (fun C : Finset B => A ⊆ C ∧ C.card = k), φ C = 0 := by
        have hdbl : ((k - A.card : ℕ) : ℂ) * ∑ C ∈ Finset.univ.filter (fun C : Finset B => A ⊆ C ∧ C.card = k), φ C =
            ∑ D ∈ Finset.univ.filter (fun D : Finset B => A ⊆ D ∧ D.card = k - 1), LpB φ D := by
          have h1 : ∀ D ∈ Finset.univ.filter (fun D : Finset B => A ⊆ D ∧ D.card = k - 1),
              LpB φ D = ∑ x ∈ Finset.univ.filter (fun x : B => x ∉ D), φ (insert x D) := fun D _ => by
            unfold LpB; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ => by by_cases h : x ∈ D <;> simp [h]
          rw [Finset.sum_congr rfl h1]
          have hsigR : ∑ D ∈ Finset.univ.filter (fun D : Finset B => A ⊆ D ∧ D.card = k - 1),
              ∑ x ∈ Finset.univ.filter (fun x : B => x ∉ D), φ (insert x D) =
              ∑ p ∈ (Finset.univ.filter fun D : Finset B => A ⊆ D ∧ D.card = k - 1).sigma
                (fun D => Finset.univ.filter fun x : B => x ∉ D), φ (insert p.2 p.1) :=
            (Finset.sum_sigma _ _ (fun p : (_ : Finset B) × B => φ (insert p.2 p.1))).symm
          rw [hsigR]
          have h2 : ∑ C ∈ Finset.univ.filter (fun C : Finset B => A ⊆ C ∧ C.card = k),
                ((k - A.card : ℕ) : ℂ) * φ C =
              ∑ p ∈ (Finset.univ.filter fun C : Finset B => A ⊆ C ∧ C.card = k).sigma (fun C => C \ A), φ p.1 := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun C hC => ?_
            obtain ⟨hs, hc⟩ := (Finset.mem_filter.mp hC).2
            dsimp only
            rw [Finset.sum_const, Finset.card_sdiff_of_subset hs, hc, nsmul_eq_mul]
          rw [Finset.mul_sum, h2]
          exact Finset.sum_bij (fun ⟨C, x⟩ _ => ⟨C.erase x, x⟩)
            (fun ⟨C, x⟩ hp => by
              obtain ⟨hC, hx⟩ := Finset.mem_sigma.mp hp
              obtain ⟨hs, hc⟩ := (Finset.mem_filter.mp hC).2
              obtain ⟨hxC, hxA⟩ := Finset.mem_sdiff.mp hx
              exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun a ha => Finset.mem_erase.mpr ⟨fun he => hxA (he ▸ ha), hs ha⟩,
                by rw [Finset.card_erase_of_mem hxC, hc]⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase x C⟩⟩)
            (fun ⟨C1, x1⟩ hp1 ⟨C2, x2⟩ hp2 he => by
              have hx : x1 = x2 := congrArg Sigma.snd he
              have hD : C1.erase x1 = C2.erase x2 := congrArg Sigma.fst he
              subst hx
              have hx1 : x1 ∈ C1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp1).2).1
              have hx2 : x1 ∈ C2 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp2).2).1
              have hC : C1 = C2 := by rw [← Finset.insert_erase hx1, hD, Finset.insert_erase hx2]
              subst hC; rfl)
            (fun ⟨D, x⟩ hp => by
              obtain ⟨hD, hx⟩ := Finset.mem_sigma.mp hp
              obtain ⟨hs, hc⟩ := (Finset.mem_filter.mp hD).2
              have hxD : x ∉ D := (Finset.mem_filter.mp hx).2
              exact ⟨⟨insert x D, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hs.trans (Finset.subset_insert x D),
                by rw [Finset.card_insert_of_notMem hxD, hc]; omega⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self x D, fun h => hxD (hs h)⟩⟩,
                Sigma.ext (Finset.erase_insert hxD) HEq.rfl⟩)
            (fun ⟨C, x⟩ hp => by
              have hxC := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).2).1
              simp [Finset.insert_erase hxC])
        rw [htop] at hdbl; simp only [Pi.zero_apply, Finset.sum_const_zero] at hdbl
        exact (mul_eq_zero.mp hdbl).resolve_left (by exact_mod_cast (by omega : k - A.card ≠ 0))
      rw [hzero, mul_zero, hsupp A heq]
  · rw [hsupp A (by omega)]
    exact Finset.sum_eq_zero fun C _ => by
      by_cases hC : C.card = k
      · have hns : ¬(A ⊆ C) := fun h => by have := Finset.card_le_card h; omega
        simp [hns]
      · simp [hsupp C hC]

lemma actAllB_diag {B : Type*} [Fintype B] [DecidableEq B]
    (a : ℂ) (ha : a ≠ 0) {k : ℕ} (hk : 2 * k ≤ Fintype.card B)
    {φ : Finset B → ℂ} (hsupp : ∀ A : Finset B, A.card ≠ k → φ A = 0) :
    actAllB !![a, 0; 0, a⁻¹] φ = (a ^ (Fintype.card B - 2 * k)) • φ := by
  funext A; unfold actAllB; simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single A]
  · by_cases hA : A.card = k
    · have hp : ∏ x : B, !![a, 0; 0, a⁻¹] (indB A x) (indB A x) = a ^ (Fintype.card B - 2 * k) := by
        have he : ∀ x : B, !![a, 0; 0, a⁻¹] (indB A x) (indB A x) = if x ∈ A then a⁻¹ else a :=
          fun x => by unfold indB; by_cases hx : x ∈ A <;> simp [hx]
        simp_rw [he, Finset.prod_ite, Finset.prod_const,
          show Finset.univ.filter (fun x : B => x ∈ A) = A by ext x; simp,
          show (Finset.univ.filter fun x : B => x ∉ A).card = Fintype.card B - k by
            have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x : B => x ∈ A)
            rw [show Finset.univ.filter (fun x : B => x ∈ A) = A by ext x; simp, Finset.card_univ, hA] at this
            omega, hA, inv_pow]
        have hspl : a ^ (Fintype.card B - k) = a ^ k * a ^ (Fintype.card B - 2 * k) := by
          rw [← pow_add]; congr 1; omega
        rw [hspl]; field_simp [pow_ne_zero k ha]
      rw [hp]
    · simp [hsupp A hA]
  · intro C _ hne
    have hex : ∃ x : B, indB A x ≠ indB C x := by
      by_contra hall; push Not at hall; apply hne; ext x
      have hx := hall x; unfold indB at hx
      by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ C <;> simp_all
    obtain ⟨x, hx⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (by
      generalize h1 : indB A x = i1 at hx
      generalize h2 : indB C x = i2 at hx
      fin_cases i1 <;> fin_cases i2 <;> simp_all), zero_mul]
  · intro h; exact absurd (Finset.mem_univ A) h

/-- Exact highest-weight expectation: `⟨φ, g^{⊗ B} φ⟩ = (g 0 0)^{|B| - 2k} ‖φ‖²` for `g ∈ SL(2, ℂ)`. -/
lemma actAllB_highest_weight {B : Type*} [Fintype B] [DecidableEq B]
    (g : Matrix (Fin 2) (Fin 2) ℂ) (hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    {k : ℕ} (hk : 2 * k ≤ Fintype.card B)
    {φ : Finset B → ℂ} (hsupp : ∀ A : Finset B, A.card ≠ k → φ A = 0) (htop : LpB φ = 0) :
    cinnerB φ (actAllB g φ) = (g 0 0) ^ (Fintype.card B - 2 * k) * cinnerB φ φ := by
  have hmain : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ), M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 → M 0 0 ≠ 0 →
      cinnerB φ (actAllB M φ) = (M 0 0) ^ (Fintype.card B - 2 * k) * cinnerB φ φ := fun M hMd ha => by
    let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; M 1 0 / M 0 0, 1]
    let D : Matrix (Fin 2) (Fin 2) ℂ := !![M 0 0, 0; 0, (M 0 0)⁻¹]
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, M 0 1 / M 0 0; 0, 1]
    have hfac : M = L * D * U := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, D, U, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [ha]
      linear_combination hMd
    have hLh : Lᴴ = !![1, star (M 1 0 / M 0 0); 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L]
    conv_lhs => rw [hfac]
    rw [← actAllB_mul, ← actAllB_mul, cinnerB_actAllB, hLh,
      actAllB_upper _ hsupp htop, actAllB_upper _ hsupp htop, actAllB_diag _ ha hk hsupp]
    unfold cinnerB; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  by_cases ha : g 0 0 ≠ 0
  · exact hmain g hdet ha
  · push Not at ha
    have hb : g 0 1 ≠ 0 := fun h => by rw [ha, h] at hdet; norm_num at hdet
    let gn : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun n =>
      !![((n : ℂ) + 1)⁻¹, g 0 1; ((((n : ℂ) + 1)⁻¹) * g 1 1 - 1) / g 0 1, g 1 1]
    have hgn_det : ∀ n, gn n 0 0 * gn n 1 1 - gn n 0 1 * gn n 1 0 = 1 := fun n => by
      dsimp [gn]; field_simp [hb]; ring
    have hgn_0 : ∀ n, gn n 0 0 ≠ 0 := fun n => inv_ne_zero (by
      exact_mod_cast (by omega : n + 1 ≠ 0))
    have hinv_t : Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹)) atTop (𝓝 (0 : ℂ)) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      exact hc.congr fun n => by push_cast; rfl
    have hgn_t : ∀ i j, Tendsto (fun n => gn n i j) atTop (𝓝 (g i j)) := fun i j => by
      fin_cases i <;> fin_cases j
      · show Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹)) atTop (𝓝 (g 0 0))
        rw [ha]; exact hinv_t
      · exact tendsto_const_nhds
      · change Tendsto (fun n : ℕ => ((((n : ℂ) + 1)⁻¹) * g 1 1 - 1) / g 0 1) atTop (𝓝 (g 1 0))
        have he : g 1 0 = -1 / g 0 1 := by
          rw [ha, zero_mul, zero_sub] at hdet
          field_simp [hb]; linear_combination -hdet
        rw [he]
        have h1 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ * g 1 1 - 1) atTop (𝓝 (0 * g 1 1 - 1)) :=
          (hinv_t.mul_const (g 1 1)).sub tendsto_const_nhds
        simpa only [zero_mul, zero_sub] using h1.div_const (g 0 1)
      · exact tendsto_const_nhds
    have hcont : Continuous (fun M : Fin 2 → Fin 2 → ℂ =>
        cinnerB φ (actAllB (Matrix.of M) φ)) := by
      unfold cinnerB actAllB
      have hcs : ∀ (s : Finset (Finset B)) (f : Finset B → (Fin 2 → Fin 2 → ℂ) → ℂ),
          (∀ i ∈ s, Continuous (f i)) → Continuous (fun M => ∑ i ∈ s, f i M) := fun s f hf => by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert i t hi ih =>
          simp only [Finset.sum_insert hi]
          exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hcp : ∀ (s : Finset B) (f : B → (Fin 2 → Fin 2 → ℂ) → ℂ),
          (∀ i ∈ s, Continuous (f i)) → Continuous (fun M => ∏ i ∈ s, f i M) := fun s f hf => by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert i t hi ih =>
          simp only [Finset.prod_insert hi]
          exact (hf i (Finset.mem_insert_self i t)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
      refine hcs _ _ fun A _ => continuous_const.mul (hcs _ _ fun C _ => (hcp _ _ fun x _ => ?_).mul continuous_const)
      exact (continuous_apply (indB C x)).comp (continuous_apply (indB A x))
    have hgn_t' : Tendsto (fun n => fun i j => gn n i j) atTop (𝓝 (fun i j => g i j)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hgn_t i j
    have hL : Tendsto (fun n => cinnerB φ (actAllB (gn n) φ)) atTop (𝓝 (cinnerB φ (actAllB g φ))) :=
      (hcont.tendsto _).comp hgn_t'
    have hR : Tendsto (fun n => (gn n 0 0) ^ (Fintype.card B - 2 * k) * cinnerB φ φ) atTop
        (𝓝 ((g 0 0) ^ (Fintype.card B - 2 * k) * cinnerB φ φ)) :=
      ((hgn_t 0 0).pow _).mul_const _
    exact tendsto_nhds_unique hL (hR.congr fun n => (hmain (gn n) (hgn_det n) (hgn_0 n)).symm)

/-- Exact single-site compression `(FnS2)` for arbitrary `g ∈ SL(2, ℂ)` and `M ∈ {S³, E₊, E₋}`! -/
lemma actAllB_single_site_S {B : Type*} [Fintype B] [DecidableEq B]
    (g : Matrix (Fin 2) (Fin 2) ℂ) (hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    {k : ℕ} (hk : 2 * k + 1 ≤ Fintype.card B)
    {φ : Finset B → ℂ} (hsupp : ∀ A : Finset B, A.card ≠ k → φ A = 0) (htop : LpB φ = 0)
    (x : B) :
    let m : ℕ := Fintype.card B - 2 * k
    let dx : ℂ := ∑ A ∈ Finset.univ.filter (fun A : Finset B => x ∈ A), star (φ A) * φ A
    let S3 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, -(1 / 2 : ℂ)]
    let Ep : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let Em : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    let w := cinnerB φ φ - 2 * dx
    cinnerB φ (actAllB g (actSiteB S3 x φ)) = (g 0 0) ^ m * (w / 2) ∧
    cinnerB φ (actAllB g (actSiteB Ep x φ)) = 0 ∧
    cinnerB φ (actAllB g (actSiteB Em x φ)) = (g 0 0) ^ (m - 1) * g 0 1 * w := by
  intro m dx S3 Ep Em w
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hS3_ev : cinnerB φ (actSiteB S3 x φ) = w / 2 := by
    unfold cinnerB actSiteB
    have hpt : ∀ A : Finset B, star (φ A) * (∑ i : Fin 2, S3 (indB A x) i * φ (if i = 1 then insert x A else A.erase x)) =
        (if x ∈ A then (-(1 / 2 : ℂ)) else (1 / 2 : ℂ)) * (star (φ A) * φ A) := fun A => by
      rw [Fin.sum_univ_two]; unfold indB S3
      by_cases hx : x ∈ A <;> simp [hx, Finset.insert_eq_of_mem, Finset.erase_eq_of_notMem] <;> ring
    simp_rw [hpt]
    have hsp : ∀ A : Finset B, (if x ∈ A then (-(1 / 2 : ℂ)) else (1 / 2 : ℂ)) * (star (φ A) * φ A) =
        (1 / 2 : ℂ) * (star (φ A) * φ A) - (if x ∈ A then star (φ A) * φ A else 0) := fun A => by
      by_cases hx : x ∈ A <;> simp [hx]; ring
    simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]; dsimp [w, dx, cinnerB]; ring
  have hEp_ev : cinnerB φ (actSiteB Ep x φ) = 0 := by
    unfold cinnerB actSiteB; refine Finset.sum_eq_zero fun A _ => ?_
    rw [Fin.sum_univ_two]; unfold indB Ep
    by_cases hx : x ∈ A
    · simp [hx]
    · simp only [hx, ite_false, ite_true, show ¬((0 : Fin 2) = 1) by decide,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]
      by_cases hA : A.card = k
      · have hc : (insert x A).card ≠ k := by rw [Finset.card_insert_of_notMem hx, hA]; omega
        rw [hsupp (insert x A) hc, mul_zero]
      · rw [hsupp A hA, star_zero, zero_mul]
  have hEm_ev : cinnerB φ (actSiteB Em x φ) = 0 := by
    unfold cinnerB actSiteB; refine Finset.sum_eq_zero fun A _ => ?_
    rw [Fin.sum_univ_two]; unfold indB Em
    by_cases hx : x ∈ A
    · simp only [hx, ite_true, show ¬((0 : Fin 2) = 1) by decide, ite_false,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, add_zero]
      by_cases hA : A.card = k
      · have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩
        have hc : (A.erase x).card ≠ k := by rw [Finset.card_erase_of_mem hx, hA]; omega
        rw [hsupp (A.erase x) hc, mul_zero]
      · rw [hsupp A hA, star_zero, zero_mul]
    · simp [hx]
  have hmain : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ), M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 → M 0 0 ≠ 0 →
      cinnerB φ (actAllB M (actSiteB S3 x φ)) = (M 0 0) ^ m * (w / 2) ∧
      cinnerB φ (actAllB M (actSiteB Ep x φ)) = 0 ∧
      cinnerB φ (actAllB M (actSiteB Em x φ)) = (M 0 0) ^ (m - 1) * M 0 1 * w := fun M hMd ha => by
    let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; M 1 0 / M 0 0, 1]
    let D : Matrix (Fin 2) (Fin 2) ℂ := !![M 0 0, 0; 0, (M 0 0)⁻¹]
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, M 0 1 / M 0 0; 0, 1]
    let Ui : Matrix (Fin 2) (Fin 2) ℂ := !![1, -(M 0 1 / M 0 0); 0, 1]
    have hUiU : Ui * U = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [U, Ui, Matrix.mul_apply, Fin.sum_univ_two]
    have hfac : M = L * D * U := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L, D, U, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [ha]
      calc M 1 1 * M 0 0 = M 0 0 * M 1 1 := mul_comm _ _
        _ = 1 + M 0 1 * M 1 0 := eq_add_of_sub_eq hMd
        _ = M 1 0 * M 0 1 + 1 := by ring
    have hLh : Lᴴ = !![1, star (M 1 0 / M 0 0); 0, 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [L]
    have hred : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        cinnerB φ (actAllB M (actSiteB A x φ)) =
        (M 0 0) ^ m * cinnerB φ (actSiteB (U * A * Ui) x φ) := fun A => by
      conv_lhs => rw [hfac]
      rw [← actAllB_mul, ← actAllB_mul, cinnerB_actAllB, hLh, actAllB_upper _ hsupp htop,
        actAllB_conj_actSiteB U Ui A hUiU x φ, actAllB_upper _ hsupp htop,
        show cinnerB φ (actAllB D (actSiteB (U * A * Ui) x φ)) =
          cinnerB (actAllB Dᴴ φ) (actSiteB (U * A * Ui) x φ) from cinnerB_actAllB D φ _]
      have hDh : Dᴴ = !![star (M 0 0), 0; 0, (star (M 0 0))⁻¹] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D]
      rw [hDh, actAllB_diag _ (star_ne_zero.mpr ha) (by omega) hsupp]
      unfold cinnerB; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      change star (star (M 0 0) ^ m * φ C) * _ = _
      rw [star_mul', star_pow, star_star]; ring
    have hlin : ∀ (c1 c2 c3 : ℂ),
        actSiteB (c1 • S3 + c2 • Ep + c3 • Em) x φ =
        c1 • actSiteB S3 x φ + c2 • actSiteB Ep x φ + c3 • actSiteB Em x φ := fun c1 c2 c3 => by
      funext A; unfold actSiteB; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two]; ring
    have hce : ∀ (c1 c2 c3 : ℂ),
        cinnerB φ (c1 • actSiteB S3 x φ + c2 • actSiteB Ep x φ + c3 • actSiteB Em x φ) =
        c1 * (w / 2) := fun c1 c2 c3 => by
      unfold cinnerB; simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        mul_left_comm _ c1, mul_left_comm _ c2, mul_left_comm _ c3, ← Finset.mul_sum]
      change c1 * cinnerB φ (actSiteB S3 x φ) + c2 * cinnerB φ (actSiteB Ep x φ) + c3 * cinnerB φ (actSiteB Em x φ) = _
      rw [hS3_ev, hEp_ev, hEm_ev]; ring
    set t : ℂ := M 0 1 / M 0 0
    refine ⟨?_, ?_, ?_⟩
    · rw [hred S3, show U * S3 * Ui = (1 : ℂ) • S3 + (-t) • Ep + (0 : ℂ) • Em by
        ext i j; fin_cases i <;> fin_cases j <;> simp [U, Ui, S3, Ep, Em, t, Matrix.mul_apply, Fin.sum_univ_two] <;> ring,
        hlin, hce, one_mul]
    · rw [hred Ep, show U * Ep * Ui = (0 : ℂ) • S3 + (1 : ℂ) • Ep + (0 : ℂ) • Em by
        ext i j; fin_cases i <;> fin_cases j <;> simp [U, Ui, S3, Ep, Em, Matrix.mul_apply, Fin.sum_univ_two],
        hlin, hce, zero_mul, mul_zero]
    · rw [hred Em, show U * Em * Ui = (2 * t) • S3 + (-(t ^ 2)) • Ep + (1 : ℂ) • Em by
        ext i j; fin_cases i <;> fin_cases j <;> simp [U, Ui, S3, Ep, Em, t, Matrix.mul_apply, Fin.sum_univ_two] <;> ring,
        hlin, hce]
      have hpow : (M 0 0) ^ m = (M 0 0) ^ (m - 1) * M 0 0 := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      dsimp [t]; rw [hpow]; field_simp [ha]
  by_cases ha : g 0 0 ≠ 0
  · exact hmain g hdet ha
  · push Not at ha
    have hb : g 0 1 ≠ 0 := fun h => by rw [ha, h] at hdet; norm_num at hdet
    let gn : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun n =>
      !![((n : ℂ) + 1)⁻¹, g 0 1; ((((n : ℂ) + 1)⁻¹) * g 1 1 - 1) / g 0 1, g 1 1]
    have hgn_det : ∀ n, gn n 0 0 * gn n 1 1 - gn n 0 1 * gn n 1 0 = 1 := fun n => by dsimp [gn]; field_simp [hb]; ring
    have hgn_0 : ∀ n, gn n 0 0 ≠ 0 := fun n => inv_ne_zero (by exact_mod_cast (by omega : n + 1 ≠ 0))
    have hinv_t : Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹)) atTop (𝓝 (0 : ℂ)) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      exact hc.congr fun n => by push_cast; rfl
    have hgn_t : ∀ i j, Tendsto (fun n => gn n i j) atTop (𝓝 (g i j)) := fun i j => by
      fin_cases i <;> fin_cases j
      · show Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹)) atTop (𝓝 (g 0 0))
        rw [ha]; exact hinv_t
      · exact tendsto_const_nhds
      · change Tendsto (fun n : ℕ => ((((n : ℂ) + 1)⁻¹) * g 1 1 - 1) / g 0 1) atTop (𝓝 (g 1 0))
        have he : g 1 0 = -1 / g 0 1 := by rw [ha, zero_mul, zero_sub] at hdet; field_simp [hb]; linear_combination -hdet
        rw [he]
        have h1 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ * g 1 1 - 1) atTop (𝓝 (0 * g 1 1 - 1)) :=
          (hinv_t.mul_const (g 1 1)).sub tendsto_const_nhds
        simpa only [zero_mul, zero_sub] using h1.div_const (g 0 1)
      · exact tendsto_const_nhds
    have hgn_t' : Tendsto (fun n => fun i j => gn n i j) atTop (𝓝 (fun i j => g i j)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hgn_t i j
    have ht_lhs : ∀ A, Tendsto (fun n => cinnerB φ (actAllB (gn n) (actSiteB A x φ))) atTop
        (𝓝 (cinnerB φ (actAllB g (actSiteB A x φ)))) := fun A => by
      have hcs : ∀ (s : Finset (Finset B)) (f : Finset B → (Fin 2 → Fin 2 → ℂ) → ℂ),
          (∀ i ∈ s, Continuous (f i)) → Continuous (fun M => ∑ i ∈ s, f i M) := fun s f hf => by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert i t hi ih =>
          simp only [Finset.sum_insert hi]
          exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hcp : ∀ (s : Finset B) (f : B → (Fin 2 → Fin 2 → ℂ) → ℂ),
          (∀ i ∈ s, Continuous (f i)) → Continuous (fun M => ∏ i ∈ s, f i M) := fun s f hf => by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert i t hi ih =>
          simp only [Finset.prod_insert hi]
          exact (hf i (Finset.mem_insert_self i t)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hcont : Continuous (fun M : Fin 2 → Fin 2 → ℂ =>
          cinnerB φ (actAllB (Matrix.of M) (actSiteB A x φ))) := by
        unfold cinnerB actAllB
        refine hcs _ _ fun C _ => continuous_const.mul (hcs _ _ fun D _ => (hcp _ _ fun y _ => ?_).mul continuous_const)
        exact (continuous_apply (indB D y)).comp (continuous_apply (indB C y))
      exact (hcont.tendsto _).comp hgn_t'
    exact ⟨tendsto_nhds_unique (ht_lhs S3) ((((hgn_t 0 0).pow m).mul_const _).congr fun n => (hmain (gn n) (hgn_det n) (hgn_0 n)).1.symm),
      tendsto_nhds_unique (ht_lhs Ep) (tendsto_const_nhds.congr fun n => (hmain (gn n) (hgn_det n) (hgn_0 n)).2.1.symm),
      tendsto_nhds_unique (ht_lhs Em) (((((hgn_t 0 0).pow (m - 1)).mul (hgn_t 0 1)).mul_const _).congr fun n => (hmain (gn n) (hgn_det n) (hgn_0 n)).2.2.symm)⟩

/-- For any traceless `2 × 2` matrix `A`, `R ∈ SU(2)`, `v = R ![1, 0]`, and `φ ∈ Top k`,
`⟨R φ, g^{⊗ B} A_x (R φ)⟩ = ⟨v, g v⟩^{m - 1} (1 - 2 d_x) ⟨v, g A v⟩ ‖φ‖²`. -/
lemma actAllB_rot_traceless {B : Type*} [Fintype B] [DecidableEq B]
    (R g A : Matrix (Fin 2) (Fin 2) ℂ)
    (hRu : Rᴴ * R = 1) (hRdet : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1)
    (hgdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    (htr : A 0 0 + A 1 1 = 0)
    {k : ℕ} (hk : 2 * k + 1 ≤ Fintype.card B)
    {φ : Finset B → ℂ} (hsupp : ∀ S : Finset B, S.card ≠ k → φ S = 0) (htop : LpB φ = 0)
    (x : B) :
    let v : Fin 2 → ℂ := fun i => R i 0
    let q : ℂ := ∑ i : Fin 2, ∑ j : Fin 2, star (v i) * g i j * v j
    let m : ℕ := Fintype.card B - 2 * k
    let dx : ℂ := ∑ S ∈ Finset.univ.filter (fun S : Finset B => x ∈ S), star (φ S) * φ S
    cinnerB (actAllB R φ) (actAllB g (actSiteB A x (actAllB R φ))) =
      q ^ (m - 1) * (cinnerB φ φ - 2 * dx) *
      (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * (g * A) i j * v j) := by
  intro v q m dx
  have hRRh : R * Rᴴ = 1 := by
    have hinv : Rᴴ = !![R 1 1, -R 0 1; -R 1 0, R 0 0] := by
      have hmul : !![R 1 1, -R 0 1; -R 1 0, R 0 0] * R = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | linear_combination hRdet | ring
      have : Rᴴ = Rᴴ * (R * !![R 1 1, -R 0 1; -R 1 0, R 0 0]) := by
        rw [show R * !![R 1 1, -R 0 1; -R 1 0, R 0 0] = 1 by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
            first | linear_combination hRdet | ring, Matrix.mul_one]
      rw [this, ← Matrix.mul_assoc, hRu, Matrix.one_mul]
    rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hRdet | ring
  let g' : Matrix (Fin 2) (Fin 2) ℂ := Rᴴ * g * R
  let A' : Matrix (Fin 2) (Fin 2) ℂ := Rᴴ * A * R
  have hg'_det : g' 0 0 * g' 1 1 - g' 0 1 * g' 1 0 = 1 := by
    have hd : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ),
        (M * N) 0 0 * (M * N) 1 1 - (M * N) 0 1 * (M * N) 1 0 =
        (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (N 0 0 * N 1 1 - N 0 1 * N 1 0) := fun M N => by
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hRh_det : Rᴴ 0 0 * Rᴴ 1 1 - Rᴴ 0 1 * Rᴴ 1 0 = 1 := by
      have h1 := hd Rᴴ R; rw [hRu] at h1
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, sub_zero] at h1
      rw [hRdet, mul_one] at h1; exact h1.symm
    dsimp [g']; rw [hd, hd, hRh_det, hgdet, hRdet]; ring
  have hg'_00 : g' 0 0 = q := by
    dsimp [g', q, v]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]; ring
  have htr' : A' 0 0 + A' 1 1 = 0 := by
    have hcyc : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ), (M * N) 0 0 + (M * N) 1 1 = (N * M) 0 0 + (N * M) 1 1 :=
      fun M N => by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    dsimp [A']; rw [Matrix.mul_assoc, hcyc (Rᴴ) (A * R), Matrix.mul_assoc, hRRh, Matrix.mul_one, htr]
  have hv_gA : ∑ i : Fin 2, ∑ j : Fin 2, star (v i) * (g * A) i j * v j =
      g' 0 0 * A' 0 0 + g' 0 1 * A' 1 0 := by
    have hmat : g' * A' = Rᴴ * (g * A) * R := by
      dsimp [g', A']; simp only [Matrix.mul_assoc]
      have h1 : R * (Rᴴ * (A * R)) = A * R := by rw [← Matrix.mul_assoc, hRRh, Matrix.one_mul]
      rw [h1]
    have h00 : (g' * A') 0 0 = g' 0 0 * A' 0 0 + g' 0 1 * A' 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [← h00, hmat]; dsimp [v]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]; ring
  have hLHS : cinnerB (actAllB R φ) (actAllB g (actSiteB A x (actAllB R φ))) =
      cinnerB φ (actAllB g' (actSiteB A' x φ)) := by
    have hcomm : actSiteB A x (actAllB R φ) = actAllB R (actSiteB A' x φ) := by
      rw [actAllB_conj_actSiteB R Rᴴ A' hRu x φ]
      congr 1; dsimp [A']; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRRh, Matrix.one_mul,
        Matrix.mul_assoc, hRRh, Matrix.mul_one]
    have h2 : cinnerB (actAllB R φ) (actAllB g (actSiteB A x (actAllB R φ))) =
        cinnerB φ (actAllB Rᴴ (actAllB g (actSiteB A x (actAllB R φ)))) := by
      have := cinnerB_actAllB Rᴴ φ (actAllB g (actSiteB A x (actAllB R φ)))
      simpa [Matrix.conjTranspose_conjTranspose] using this.symm
    rw [h2, hcomm, actAllB_mul, actAllB_mul]
  rw [hLHS]
  let S3 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, -(1 / 2 : ℂ)]
  let Ep : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let Em : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  have hA'_exp : A' = (2 * A' 0 0) • S3 + (A' 0 1) • Ep + (A' 1 0) • Em := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S3, Ep, Em]
    · ring
    · rw [show (2 : ℂ) * A' 0 0 * 2⁻¹ = A' 0 0 by ring]
      exact eq_neg_of_add_eq_zero_right htr'
  have hlin : actSiteB A' x φ =
      (2 * A' 0 0) • actSiteB S3 x φ + (A' 0 1) • actSiteB Ep x φ + (A' 1 0) • actSiteB Em x φ := by
    conv_lhs => rw [hA'_exp]
    funext S; unfold actSiteB
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply,
      Fin.sum_univ_two]; ring
  have hact_lin : actAllB g' (actSiteB A' x φ) =
      (2 * A' 0 0) • actAllB g' (actSiteB S3 x φ) +
      (A' 0 1) • actAllB g' (actSiteB Ep x φ) +
      (A' 1 0) • actAllB g' (actSiteB Em x φ) := by
    rw [hlin]; funext S; unfold actAllB; simp [Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_left_comm]
  rw [hact_lin]
  have hc_lin : cinnerB φ ((2 * A' 0 0) • actAllB g' (actSiteB S3 x φ) +
        (A' 0 1) • actAllB g' (actSiteB Ep x φ) + (A' 1 0) • actAllB g' (actSiteB Em x φ)) =
      (2 * A' 0 0) * cinnerB φ (actAllB g' (actSiteB S3 x φ)) +
      (A' 0 1) * cinnerB φ (actAllB g' (actSiteB Ep x φ)) +
      (A' 1 0) * cinnerB φ (actAllB g' (actSiteB Em x φ)) := by
    unfold cinnerB; simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  rw [hc_lin]
  obtain ⟨hS3, hEp, hEm⟩ := actAllB_single_site_S g' hg'_det hk hsupp htop x
  rw [hS3, hEp, hEm, hv_gA, ← hg'_00]
  have hpow : (g' 0 0) ^ m = (g' 0 0) ^ (m - 1) * g' 0 0 := by
    conv_lhs => rw [show m = (m - 1) + 1 by dsimp [m]; omega, pow_succ]
  rw [hpow]; ring

end LowerB1

end FerroHelix



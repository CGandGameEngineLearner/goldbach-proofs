import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB2a

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip V card_X R_pos

/-!
Window lower bound Case B2 (`η * V ≤ p ≤ V / 2`, `R^{3/5} ≤ β ≤ C' * R^{4/5}`), Part 2:
site-by-site spiral phases `ωSite l u = exp(2π i (u 0).val / R l)`,
exact geometric sums (1st & 2nd harmonics = 0), good-slab counting,
uniform Gaussian decay across all `g ∈ SU(2)`, and Gaussian main-ball lower bound.
-/

namespace FerroHelix

section LowerB2b

/-! ### 1. Site-by-site spiral phases `ωSite` and exact cancellation sums -/

/-- Smooth site-by-site spiral phase `exp(2π i u_0 / (l + 3))` on `T_l`. -/
noncomputable def ωSite (l : ℕ) (u : X (torus l)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((u 0).val : ℝ) : ℂ) / ((l + 3 : ℕ) : ℂ))

lemma ωSite_norm (l : ℕ) (u : X (torus l)) : ‖ωSite l u‖ = 1 := by
  unfold ωSite
  rw [show 2 * Real.pi * Complex.I * (((u 0).val : ℝ) : ℂ) / ((l + 3 : ℕ) : ℂ) =
      Complex.I * ((2 * Real.pi * (u 0).val / (l + 3) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal]

lemma ωSite_re_im (l : ℕ) (u : X (torus l)) :
    (ωSite l u).re = Real.cos (2 * Real.pi * (u 0).val / (l + 3)) ∧
    (ωSite l u).im = Real.sin (2 * Real.pi * (u 0).val / (l + 3)) := by
  unfold ωSite
  set θ : ℝ := 2 * Real.pi * (u 0).val / (l + 3)
  have harg : 2 * Real.pi * Complex.I * (((u 0).val : ℝ) : ℂ) / ((l + 3 : ℕ) : ℂ) = (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact ⟨by rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring,
    by rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring⟩

lemma ωSite_diff_le (l : ℕ) (u v : X (torus l)) :
    ‖ωSite l u - ωSite l v‖ ≤ 2 * Real.pi * |((u 0).val : ℝ) - ((v 0).val : ℝ)| / (R l) := by
  have h1 : ∀ a b : ℝ, ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
    intro a b
    have he : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      show Complex.I * ((a - b : ℝ) : ℂ) = ((a - b : ℝ) : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      show Complex.cos (((a - b : ℝ) : ℂ)) + Complex.sin (((a - b : ℝ) : ℂ)) * Complex.I - 1 =
        ((Real.cos (a - b) - 1 : ℝ) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I by
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring]
    have hsq : ‖((Real.cos (a - b) - 1 : ℝ) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I‖ ^ 2 =
        4 * Real.sin ((a - b) / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (((Real.cos (a - b) - 1 : ℝ) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I).re = Real.cos (a - b) - 1 := by
        rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      have him : (((Real.cos (a - b) - 1 : ℝ) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I).im = Real.sin (a - b) := by
        rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [hre, him]
      have hcos : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
        have := Real.cos_two_mul ((a - b) / 2)
        have hpy := Real.sin_sq_add_cos_sq ((a - b) / 2)
        rw [show 2 * ((a - b) / 2) = a - b by ring] at this; linarith
      have hsin : Real.sin (a - b) = 2 * Real.sin ((a - b) / 2) * Real.cos ((a - b) / 2) := by
        have := Real.sin_two_mul ((a - b) / 2)
        rwa [show 2 * ((a - b) / 2) = a - b by ring] at this
      rw [hcos, hsin]; nlinarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
    have hle : 4 * Real.sin ((a - b) / 2) ^ 2 ≤ (a - b) ^ 2 := by
      have hs := Real.abs_sin_le_abs (x := (a - b) / 2)
      have hsq' := pow_le_pow_left₀ (abs_nonneg _) hs 2
      rw [sq_abs, sq_abs] at hsq'; linarith
    nlinarith [hsq, hle, norm_nonneg (((Real.cos (a - b) - 1 : ℝ) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I), sq_abs (a - b), abs_nonneg (a - b)]
  have hR : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; ring
  have h := h1 (2 * Real.pi * (u 0).val / (l + 3)) (2 * Real.pi * (v 0).val / (l + 3))
  have hrw : ∀ w : X (torus l), ωSite l w = Complex.exp (Complex.I * ((2 * Real.pi * (w 0).val / (l + 3) : ℝ) : ℂ)) :=
    fun w => by unfold ωSite; congr 1; push_cast; ring
  rw [hrw u, hrw v]
  refine h.trans_eq ?_
  rw [show 2 * Real.pi * (u 0).val / (l + 3 : ℝ) - 2 * Real.pi * (v 0).val / (l + 3 : ℝ) =
      (2 * Real.pi * (((u 0).val : ℝ) - ((v 0).val : ℝ))) / (l + 3 : ℝ) by ring,
    abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_of_pos (by positivity : 0 < (l + 3 : ℝ)), hR]; push_cast; rfl

lemma ωSite_step_norm_sq (l : ℕ) (u : X (torus l)) (d : Fin 3) :
    ‖ωSite l (tip (u, d)) - ωSite l u‖ ^ 2 = if d = 0 then 2 * FerroSpinGap.gap l else 0 := by
  by_cases hd : d = 0
  · subst hd; rw [ite_eq_left rfl]
    have hR : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; ring
    let δ : ℝ := 2 * Real.pi / ((l + 3 : ℕ) : ℝ)
    have htip : ωSite l (tip (u, 0)) = ωSite l u * Complex.exp (Complex.I * (δ : ℂ)) := by
      unfold ωSite
      have h0 : tip (u, 0) 0 = u 0 + 1 := by change u 0 + (if (0 : Fin 3) = 0 then 1 else 0) = u 0 + 1; simp
      have hv : (tip (u, 0) 0).val = ((u 0).val + 1) % (l + 3) := by
        rw [h0, ZMod.val_add, ZMod.val_one'' (by omega)]
      rw [← Complex.exp_add]
      by_cases hlt : (u 0).val + 1 < l + 3
      · rw [hv, Nat.mod_eq_of_lt hlt]; congr 1; dsimp [δ]; push_cast; ring
      · have heq : (u 0).val + 1 = l + 3 := by have := (u 0).val_lt; omega
        rw [hv, heq, Nat.mod_self, Nat.cast_zero, Complex.ofReal_zero, mul_zero, zero_div]
        have hadd : 2 * Real.pi * Complex.I * (((u 0).val : ℝ) : ℂ) / ((l + 3 : ℕ) : ℂ) + Complex.I * (δ : ℂ) =
            2 * Real.pi * Complex.I := by
          dsimp [δ]
          have h1 : (((u 0).val : ℕ) : ℂ) + 1 = ((l + 3 : ℕ) : ℂ) := by exact_mod_cast heq
          have hne : ((l + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : l + 3 ≠ 0)
          calc 2 * Real.pi * Complex.I * (((u 0).val : ℝ) : ℂ) / ((l + 3 : ℕ) : ℂ) +
                  Complex.I * ((2 * Real.pi / ((l + 3 : ℕ) : ℝ) : ℝ) : ℂ)
              = 2 * Real.pi * Complex.I * ((((u 0).val : ℕ) : ℂ) + 1) / ((l + 3 : ℕ) : ℂ) := by push_cast; ring
            _ = 2 * Real.pi * Complex.I * ((l + 3 : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ) := by rw [h1]
            _ = 2 * Real.pi * Complex.I := mul_div_cancel_right₀ _ hne
        rw [hadd, Complex.exp_zero, Complex.exp_two_pi_mul_I]
    rw [htip, show ωSite l u * Complex.exp (Complex.I * (δ : ℂ)) - ωSite l u =
        ωSite l u * (Complex.exp (Complex.I * (δ : ℂ)) - 1) by ring,
      norm_mul, ωSite_norm, one_mul,
      show Complex.I * (δ : ℂ) = (δ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      show Complex.cos (δ : ℂ) + Complex.sin (δ : ℂ) * Complex.I - 1 =
        ((Real.cos δ - 1 : ℝ) : ℂ) + (Real.sin δ : ℂ) * Complex.I by
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (((Real.cos δ - 1 : ℝ) : ℂ) + (Real.sin δ : ℂ) * Complex.I).re = Real.cos δ - 1 := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have him : (((Real.cos δ - 1 : ℝ) : ℂ) + (Real.sin δ : ℂ) * Complex.I).im = Real.sin δ := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre, him]; unfold FerroSpinGap.gap
    have hδ : 2 * Real.pi / FerroSpinGap.R l = δ := by dsimp [δ]; rw [show FerroSpinGap.R l = ((l + 3 : ℕ) : ℝ) by unfold FerroSpinGap.R; push_cast; ring]
    rw [hδ]; nlinarith [Real.sin_sq_add_cos_sq δ]
  · rw [ite_eq_right hd]
    have h0 : tip (u, d) 0 = u 0 := by change u 0 + (if (0 : Fin 3) = d then 1 else 0) = u 0; simp [Ne.symm hd]
    unfold ωSite; rw [h0, sub_self, norm_zero, zero_pow (by decide)]

lemma ωSite_sum_zero (l : ℕ) : ∑ u : X (torus l), ωSite l u = 0 := by
  let q : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((l + 3 : ℕ) : ℂ))
  have hq_ne : q ≠ 1 := fun h => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have hne : ((l + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : l + 3 ≠ 0)
    have h3 : (1 : ℂ) = (n : ℂ) * ((l + 3 : ℕ) : ℂ) := by
      have := congrArg (· * ((l + 3 : ℕ) : ℂ)) hn; field_simp [hne] at this
      exact this.trans (mul_comm _ _)
    have h4 : (1 : ℤ) = n * ((l + 3 : ℕ) : ℤ) := by exact_mod_cast h3
    have h5 : ((l + 3 : ℕ) : ℤ) ∣ 1 := ⟨n, by linarith⟩
    have h6 : l + 3 ≤ 1 := by exact_mod_cast Int.le_of_dvd one_pos h5
    omega
  have hq_pow : q ^ (l + 3) = 1 := by
    dsimp [q]; rw [← Complex.exp_nat_mul]
    have hne : ((l + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : l + 3 ≠ 0)
    rw [show ((l + 3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((l + 3 : ℕ) : ℂ)) = 2 * Real.pi * Complex.I by field_simp [hne]]
    exact Complex.exp_two_pi_mul_I
  have hsum_q : ∑ t : ZMod (l + 3), q ^ t.val = 0 := by
    have he : ∑ t : ZMod (l + 3), q ^ t.val = ∑ k ∈ Finset.range (l + 3), q ^ k :=
      Finset.sum_bij (fun t _ => t.val) (fun t _ => Finset.mem_range.mpr t.val_lt)
        (fun _ _ _ _ h => ZMod.val_injective _ h)
        (fun k hk => ⟨(k : ZMod (l + 3)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ => rfl)
    rw [he, geom_sum_eq hq_ne, hq_pow, sub_self, zero_div]
  let eX : (ZMod (l + 3) × ZMod (l + 3) × ZMod (l + 3)) ≃ X (torus l) :=
    { toFun := fun ⟨x0, x1, x2⟩ d => if d = 0 then x0 else if d = 1 then x1 else x2
      invFun := fun u => (u 0, u 1, u 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun u => funext fun d => by fin_cases d <;> rfl }
  rw [← Equiv.sum_comp eX, Fintype.sum_prod_type]
  have hrow : ∀ x0 : ZMod (l + 3), ∑ p : ZMod (l + 3) × ZMod (l + 3), ωSite l (eX (x0, p)) =
      ((l + 3) ^ 2 : ℕ) * q ^ x0.val := fun x0 => by
    have h1 : ∀ p : ZMod (l + 3) × ZMod (l + 3), ωSite l (eX (x0, p)) = q ^ x0.val := fun p => by
      unfold ωSite; dsimp [eX, q]; rw [← Complex.exp_nat_mul]; congr 1
      change 2 * Real.pi * Complex.I * (((if (0 : Fin 3) = 0 then x0 else if (0 : Fin 3) = 1 then p.1 else p.2).val : ℝ) : ℂ) /
          ((l + 3 : ℕ) : ℂ) = _
      simp only [ite_true]; push_cast; ring
    simp_rw [h1]; simp [Finset.sum_const, Fintype.card_prod, ZMod.card, sq, nsmul_eq_mul]
  simp_rw [hrow, ← Finset.mul_sum, hsum_q, mul_zero]

lemma ωSite_harmonics (l : ℕ) :
    (∑ u : X (torus l), ωSite l u = 0) ∧
    (∑ u : X (torus l), (ωSite l u).re ^ 2 = (V (torus l) : ℝ) / 2) ∧
    (∑ u : X (torus l), (ωSite l u).im ^ 2 = (V (torus l) : ℝ) / 2) ∧
    (∑ u : X (torus l), (ωSite l u).re * (ωSite l u).im = 0) := by
  have hgeom : ∀ (k : ℕ), 1 ≤ k → k < l + 3 →
      ∑ t : ZMod (l + 3), Complex.exp (2 * Real.pi * Complex.I * ((k * t.val : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ)) = 0 := by
    intro k hk1 hk2
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((l + 3 : ℕ) : ℂ))
    have hq_ne : q ≠ 1 := fun h => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
      have hne : ((l + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : l + 3 ≠ 0)
      have h2 := congrArg (· * ((l + 3 : ℕ) : ℂ)) hn; field_simp [hne] at h2
      have h3 : (k : ℂ) = (n : ℂ) * ((l + 3 : ℕ) : ℂ) := h2.trans (mul_comm _ _)
      have h4 : (k : ℤ) = n * ((l + 3 : ℕ) : ℤ) := by exact_mod_cast h3
      have h5 : ((l + 3 : ℕ) : ℤ) ∣ (k : ℤ) := ⟨n, by linarith⟩
      have h6 : l + 3 ≤ k := by exact_mod_cast Int.le_of_dvd (by exact_mod_cast hk1) h5
      omega
    have hq_pow : q ^ (l + 3) = 1 := by
      dsimp [q]; rw [← Complex.exp_nat_mul]
      have hne : ((l + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : l + 3 ≠ 0)
      rw [show ((l + 3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / ((l + 3 : ℕ) : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hne],
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have he : ∑ t : ZMod (l + 3), Complex.exp (2 * Real.pi * Complex.I * ((k * t.val : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ)) =
        ∑ j ∈ Finset.range (l + 3), q ^ j :=
      Finset.sum_bij (fun t _ => t.val) (fun t _ => Finset.mem_range.mpr t.val_lt)
        (fun _ _ _ _ h => ZMod.val_injective _ h)
        (fun j hj => ⟨(j : ZMod (l + 3)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun t _ => by dsimp [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring)
    rw [he, geom_sum_eq hq_ne, hq_pow, sub_self, zero_div]
  let eX : (ZMod (l + 3) × ZMod (l + 3) × ZMod (l + 3)) ≃ X (torus l) :=
    { toFun := fun ⟨x0, x1, x2⟩ d => if d = 0 then x0 else if d = 1 then x1 else x2
      invFun := fun u => (u 0, u 1, u 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun u => funext fun d => by fin_cases d <;> rfl }
  have hsum_t : ∀ (f : ZMod (l + 3) → ℂ), ∑ u : X (torus l), f (u 0) = ((l + 3) ^ 2 : ℕ) * ∑ t : ZMod (l + 3), f t := fun f => by
    rw [← Equiv.sum_comp eX, Fintype.sum_prod_type]
    have h1 : ∀ t : ZMod (l + 3), ∑ p : ZMod (l + 3) × ZMod (l + 3), f ((eX (t, p)) 0) = ((l + 3) ^ 2 : ℕ) * f t := fun t => by
      have he : ∀ p : ZMod (l + 3) × ZMod (l + 3), (eX (t, p)) 0 = t := fun p => by
        change (if (0 : Fin 3) = 0 then t else if (0 : Fin 3) = 1 then p.1 else p.2) = t; simp
      simp_rw [he]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]; push_cast; ring
    simp_rw [h1, ← Finset.mul_sum]
  have h1 : ∑ u : X (torus l), ωSite l u = 0 := by
    have := hsum_t (fun t => Complex.exp (2 * Real.pi * Complex.I * ((1 * t.val : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ)))
    rw [hgeom 1 (by omega) (by omega), mul_zero] at this
    exact (Finset.sum_congr rfl fun u _ => by unfold ωSite; congr 1; push_cast; ring).trans this
  have h2 : ∑ u : X (torus l), (ωSite l u) ^ 2 = 0 := by
    have := hsum_t (fun t => Complex.exp (2 * Real.pi * Complex.I * ((2 * t.val : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ)))
    rw [hgeom 2 (by omega) (by omega), mul_zero] at this
    exact (Finset.sum_congr rfl fun u _ => by unfold ωSite; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring).trans this
  have hre2_sub : (∑ u : X (torus l), (ωSite l u).re ^ 2) - (∑ u : X (torus l), (ωSite l u).im ^ 2) = 0 := by
    have := congrArg Complex.re h2; rw [Complex.re_sum, Complex.zero_re] at this
    rw [← Finset.sum_sub_distrib]; exact (Finset.sum_congr rfl fun u _ => by
      rw [sq (ωSite l u), Complex.mul_re, ← sq, ← sq]).trans this
  have hadd : (∑ u : X (torus l), (ωSite l u).re ^ 2) + (∑ u : X (torus l), (ωSite l u).im ^ 2) = (V (torus l) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ u : X (torus l), (ωSite l u).re ^ 2 + (ωSite l u).im ^ 2 = 1 := fun u => by
      have := congrArg (· ^ 2) (ωSite_norm l u)
      rwa [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one]
  have him2 : ∑ u : X (torus l), (ωSite l u).re * (ωSite l u).im = 0 := by
    have := congrArg Complex.im h2; rw [Complex.im_sum, Complex.zero_im] at this
    have he : ∑ u : X (torus l), ((ωSite l u) ^ 2).im = 2 * ∑ u : X (torus l), (ωSite l u).re * (ωSite l u).im := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by rw [sq, Complex.mul_im]; ring
    linarith
  exact ⟨h1, by linarith, by linarith, him2⟩

/-- Geometric sum bound for cube base phases `∑_{j0 < z} exp(2π i j0 m / (l + 3))`. -/
lemma cube_base_phase_sum_le {l m z r : ℕ} (hm : 1 ≤ m) (hz : 1 ≤ z)
    (hzm : z * m + r = l + 3) (hml : 2 * m ≤ l + 3) (hrm : r ≤ m) :
    ‖∑ j0 : Fin z, Complex.exp (2 * Real.pi * Complex.I * ((j0.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ))‖ ≤ 2 := by
  let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / ((l + 3 : ℕ) : ℂ))
  have hRp : (0 : ℝ) < (l + 3 : ℕ) := by exact_mod_cast (by omega : 0 < l + 3)
  have hRp' : (0 : ℝ) < (l + 3 : ℝ) := by exact_mod_cast (by omega : 0 < l + 3)
  have hφ : 0 < 2 * Real.pi * (m : ℝ) / (l + 3 : ℝ) ∧ 2 * Real.pi * (m : ℝ) / (l + 3 : ℝ) ≤ Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ hRp']
      have : 2 * (m : ℝ) ≤ (l + 3 : ℝ) := by exact_mod_cast hml
      nlinarith [Real.pi_pos]
  have hnorm_e : ∀ θ : ℝ, ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := fun θ => by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      show Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1 =
        ((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I by
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring]
    have hsq : ‖((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, sq_abs]
      have hre : (((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I).re = Real.cos θ - 1 := by
        rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      have him : (((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I).im = Real.sin θ := by
        rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [hre, him]
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul (θ / 2); have hpy := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at this; linarith
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
      rw [hcos, hsin]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    nlinarith [hsq, norm_nonneg (((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I), abs_nonneg (Real.sin (θ / 2))]
  have hden_ge : 4 * (m : ℝ) / (l + 3 : ℝ) ≤ ‖q - 1‖ := by
    have hq_eq : q = Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (l + 3 : ℝ) : ℝ) : ℂ)) := by
      dsimp [q]; congr 1; push_cast; ring
    rw [hq_eq, hnorm_e]
    have hhalf_pos : 0 ≤ Real.pi * (m : ℝ) / (l + 3 : ℝ) := by positivity
    have hhalf_le : Real.pi * (m : ℝ) / (l + 3 : ℝ) ≤ Real.pi / 2 := by
      rw [show Real.pi * (m : ℝ) / (l + 3 : ℝ) = (2 * Real.pi * (m : ℝ) / (l + 3 : ℝ)) / 2 by ring]; linarith [hφ.2]
    have hj := Real.mul_le_sin hhalf_pos hhalf_le
    rw [show 2 * Real.pi * (m : ℝ) / (l + 3 : ℝ) / 2 = Real.pi * (m : ℝ) / (l + 3 : ℝ) by ring,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hhalf_pos (by linarith [Real.pi_pos, hhalf_le]))]
    have hsimp : 2 * (2 / Real.pi * (Real.pi * (m : ℝ) / (l + 3 : ℝ))) = 4 * (m : ℝ) / (l + 3 : ℝ) := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  have hq_ne : q ≠ 1 := fun h => by
    have hmp : 0 < 4 * (m : ℝ) / (l + 3 : ℝ) := by positivity
    rw [h, sub_self, norm_zero] at hden_ge; linarith
  have heq : ∑ j0 : Fin z, Complex.exp (2 * Real.pi * Complex.I * ((j0.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ)) =
      ∑ j ∈ Finset.range z, q ^ j :=
    Finset.sum_bij (fun j0 _ => j0.val) (fun j0 _ => Finset.mem_range.mpr j0.isLt)
      (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
      (fun j0 _ => by dsimp [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring)
  rw [heq, geom_sum_eq hq_ne, norm_div]
  have hnum_le : ‖q ^ z - 1‖ ≤ 2 * Real.pi * (r : ℝ) / (l + 3 : ℝ) := by
    have hqz : q ^ z = Complex.exp (Complex.I * ((-(2 * Real.pi * (r : ℝ) / (l + 3 : ℝ)) : ℝ) : ℂ)) := by
      dsimp [q]; rw [← Complex.exp_nat_mul]
      have hne : ((l + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : l + 3 ≠ 0)
      have hz_eq : ((z : ℂ) * (m : ℂ)) = ((l + 3 : ℕ) : ℂ) - (r : ℂ) := by
        have : (z * m : ℕ) + r = l + 3 := hzm
        have : ((z * m : ℕ) : ℂ) + (r : ℂ) = ((l + 3 : ℕ) : ℂ) := by exact_mod_cast this
        push_cast at this ⊢; linear_combination this
      have harg : (z : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / ((l + 3 : ℕ) : ℂ)) =
          2 * Real.pi * Complex.I + Complex.I * ((-(2 * Real.pi * (r : ℝ) / (l + 3 : ℝ)) : ℝ) : ℂ) := by
        calc (z : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / ((l + 3 : ℕ) : ℂ))
            = 2 * Real.pi * Complex.I * ((z : ℂ) * (m : ℂ)) / ((l + 3 : ℕ) : ℂ) := by ring
          _ = 2 * Real.pi * Complex.I * (((l + 3 : ℕ) : ℂ) - (r : ℂ)) / ((l + 3 : ℕ) : ℂ) := by rw [hz_eq]
          _ = 2 * Real.pi * Complex.I * ((l + 3 : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ) -
                2 * Real.pi * Complex.I * (r : ℂ) / ((l + 3 : ℕ) : ℂ) := by ring
          _ = 2 * Real.pi * Complex.I - 2 * Real.pi * Complex.I * (r : ℂ) / ((l + 3 : ℕ) : ℂ) := by
                rw [mul_div_cancel_right₀ _ hne]
          _ = _ := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    rw [hqz, hnorm_e]
    have hs := Real.abs_sin_le_abs (x := -(2 * Real.pi * (r : ℝ) / (l + 3 : ℝ)) / 2)
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (r : ℝ) / (l + 3 : ℝ)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
    linarith
  have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
  exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans (by
    rw [div_div_div_cancel_right₀ hRp'.ne', div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four, hr_le])

/-! ### 2. Good-slab counting and pointwise site decay -/

/-- On any site `u` with `|sin(θ_u - γ)| ≤ 1/4`, `1 - |polyF|² ≥ c0 * vNorm²`. -/
lemma polyF_deficit_good {x c0 : ℝ} (hc0 : 0 < c0) (hx_lo : c0 ≤ x) (hx_hi : x ≤ 1 / 2)
    {ω : ℂ} (hω : ‖ω‖ = 1) (α β γ : ℝ)
    (hs : |ω.im * Real.cos γ - ω.re * Real.sin γ| ≤ 1 / 4) :
    c0 * vNorm α β ^ 2 ≤ 1 - ‖polyF x ω α β γ‖ ^ 2 := by
  set cθ : ℝ := 1 - 2 * x
  set sθ : ℝ := 2 * Real.sqrt (x * (1 - x))
  set su : ℝ := ω.im * Real.cos γ - ω.re * Real.sin γ
  have hsθ_sq : sθ ^ 2 = 4 * x * (1 - x) := by dsimp [sθ]; rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
  have hsθ_lo : 2 * c0 ≤ sθ ^ 2 := by rw [hsθ_sq]; nlinarith
  have hsθ_le1 : sθ ^ 2 ≤ 1 := by rw [hsθ_sq]; nlinarith [sq_nonneg (x - 1 / 2)]
  have hcθ_le1 : cθ ^ 2 ≤ 1 := by dsimp [cθ]; nlinarith
  have hcsθ : cθ ^ 2 + sθ ^ 2 = 1 := by rw [hsθ_sq]; dsimp [cθ]; ring
  have hsu_sq : su ^ 2 ≤ 1 / 16 := by nlinarith [sq_abs su, abs_nonneg su, hs]
  have hx_eq : 1 - ‖polyF x ω α β γ‖ ^ 2 =
      Real.sin α ^ 2 + sθ ^ 2 * (Real.cos α * Real.sin β) ^ 2 +
      2 * cθ * sθ * (Real.cos α * Real.sin β) * Real.sin α * su -
      sθ ^ 2 * Real.sin α ^ 2 * su ^ 2 := by
    rw [polyF_norm_sq x (by linarith) (by linarith) ω hω]
    linear_combination (Real.cos α ^ 2) * (Real.cos_sq_add_sin_sq β).symm +
      (Real.cos_sq_add_sin_sq α).symm - (Real.cos α * Real.sin β) ^ 2 * hcsθ
  have ham : -(2 * cθ * sθ * (Real.cos α * Real.sin β) * Real.sin α * su) ≤
      (1 / 2 : ℝ) * sθ ^ 2 * (Real.cos α * Real.sin β) ^ 2 + 2 * cθ ^ 2 * su ^ 2 * Real.sin α ^ 2 := by
    have := sq_nonneg (sθ * (Real.cos α * Real.sin β) + 2 * cθ * su * Real.sin α)
    nlinarith
  have h1 : 2 * cθ ^ 2 * su ^ 2 ≤ 1 / 8 := by nlinarith [sq_nonneg cθ, sq_nonneg su, hcθ_le1, hsu_sq]
  have h2 : sθ ^ 2 * su ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg sθ, sq_nonneg su, hsθ_le1, hsu_sq]
  have hlb : (1 / 2 : ℝ) * (sθ ^ 2 * (Real.cos α * Real.sin β) ^ 2 + Real.sin α ^ 2) ≤ 1 - ‖polyF x ω α β γ‖ ^ 2 := by
    rw [hx_eq]; nlinarith [ham, h1, h2, sq_nonneg (Real.sin α)]
  have hv_le : sθ ^ 2 * vNorm α β ^ 2 ≤ sθ ^ 2 * (Real.cos α * Real.sin β) ^ 2 + Real.sin α ^ 2 := by
    rw [vNorm_sq]; nlinarith [hsθ_le1, sq_nonneg (Real.sin α)]
  nlinarith [hlb, hv_le, hsθ_lo, sq_nonneg (vNorm α β)]

/-- At least `z / 64` slabs `j0 ∈ Fin z` have `|sin(θ_u - γ)| ≤ 1/4` for EVERY site `u` in the slab! -/
lemma good_slabs_card {l m z r : ℕ} (hm : 1 ≤ m) (hz : 64 ≤ z)
    (hzm : z * m + r = l + 3) (hstep : 2 * Real.pi * (m : ℝ) / (l + 3 : ℝ) ≤ 1 / 16)
    (hrm : r ≤ m) (γ : ℝ) :
    let good : Finset (Fin z) := Finset.univ.filter fun j0 : Fin z =>
      ∀ a0 : Fin m,
        |Real.sin (2 * Real.pi * ((j0.val * m + a0.val : ℕ) : ℝ) / (l + 3 : ℝ) - γ)| ≤ 1 / 4
    z ≤ 64 * good.card := by
  intro good
  have hRp : (0 : ℝ) < (l + 3 : ℝ) := by exact_mod_cast (by omega : 0 < l + 3)
  let δ : ℝ := 2 * Real.pi * (m : ℝ) / (l + 3 : ℝ)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  -- Shift `γ` into `[0, π)` via `n := ⌊γ / π⌋`.
  let n0 : ℤ := ⌊γ / Real.pi⌋
  let γ0 : ℝ := γ - (n0 : ℝ) * Real.pi
  have hγ0_lo : 0 ≤ γ0 := by
    have := Int.floor_le (γ / Real.pi)
    have := mul_le_mul_of_nonneg_right this Real.pi_pos.le
    rw [div_mul_cancel₀ _ Real.pi_ne_zero] at this; dsimp [γ0]; linarith
  have hγ0_hi : γ0 < Real.pi := by
    have := Int.lt_floor_add_one (γ / Real.pi)
    have := mul_lt_mul_of_pos_right this Real.pi_pos
    rw [div_mul_cancel₀ _ Real.pi_ne_zero] at this; dsimp [γ0]; linarith
  -- Choose `a ∈ [0, 2π - 1/8]` such that `a` or `a + 1/8` equals `γ0` or `γ0 + π`.
  have hwin : ∃ (a : ℝ) (k0 : ℤ), 0 ≤ a ∧ a + 3 / 8 < 2 * Real.pi * ((z * m : ℕ) : ℝ) / (l + 3 : ℝ) ∧
      ∀ θ ∈ Set.Icc a (a + 3 / 8), -(1 / 4 : ℝ) ≤ θ - (γ0 + (k0 : ℝ) * Real.pi) ∧
        θ - (γ0 + (k0 : ℝ) * Real.pi) ≤ 1 / 8 := by
    have hz_end : 2 * Real.pi - 1 / 16 ≤ 2 * Real.pi * ((z * m : ℕ) : ℝ) / (l + 3 : ℝ) := by
      have : ((z * m : ℕ) : ℝ) = (l + 3 : ℝ) - (r : ℝ) := by
        have h1 : ((z * m : ℕ) : ℝ) + (r : ℝ) = (l + 3 : ℝ) := by exact_mod_cast hzm
        linarith
      rw [this, show 2 * Real.pi * ((l + 3 : ℝ) - (r : ℝ)) / (l + 3 : ℝ) =
          2 * Real.pi - 2 * Real.pi * (r : ℝ) / (l + 3 : ℝ) by field_simp [hRp.ne']]
      have hr : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
      have : 2 * Real.pi * (r : ℝ) / (l + 3 : ℝ) ≤ δ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) hRp.le
      linarith [hstep]
    by_cases h1 : 1 / 4 ≤ γ0
    · refine ⟨γ0 - 1 / 4, 0, by linarith, by linarith [hγ0_hi, hz_end, Real.pi_gt_three], fun θ hθ => ?_⟩
      simp only [Int.cast_zero, zero_mul, add_zero]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · refine ⟨γ0 + Real.pi - 1 / 4, 1, by linarith [hγ0_lo, Real.pi_gt_three],
        by linarith [hγ0_hi, hz_end, Real.pi_gt_three], fun θ hθ => ?_⟩
      simp only [Int.cast_one, one_mul]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨a, k0, ha0, ha_hi, ha_bd⟩ := hwin
  let j_lo : ℕ := Nat.ceil (a / δ)
  let j_hi : ℕ := Nat.floor ((a + 3 / 8) / δ)
  have hsub : Finset.univ.filter (fun j0 : Fin z => j_lo ≤ j0.val ∧ j0.val ≤ j_hi) ⊆ good := by
    intro j0 hj0; obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hj0).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a0 => ?_⟩
    have hj_lo : a ≤ (j0.val : ℝ) * δ := by
      have := (Nat.le_ceil (a / δ)).trans (by exact_mod_cast hlo : (j_lo : ℝ) ≤ j0.val)
      exact (div_le_iff₀ hδ_pos).mp this
    have hj_hi : (j0.val : ℝ) * δ ≤ a + 3 / 8 := by
      have := (by exact_mod_cast hhi : (j0.val : ℝ) ≤ j_hi).trans (Nat.floor_le (by positivity))
      exact (le_div_iff₀ hδ_pos).mp this
    have ⟨hd_lo, hd_hi⟩ := ha_bd _ ⟨hj_lo, hj_hi⟩
    have hstep_eq : 2 * Real.pi * ((j0.val * m + a0.val : ℕ) : ℝ) / (l + 3 : ℝ) - (j0.val : ℝ) * δ =
        2 * Real.pi * (a0.val : ℝ) / (l + 3 : ℝ) := by dsimp [δ]; push_cast; ring
    have hstep_nn : 0 ≤ 2 * Real.pi * (a0.val : ℝ) / (l + 3 : ℝ) :=
      div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hRp.le
    have hstep_hi : 2 * Real.pi * (a0.val : ℝ) / (l + 3 : ℝ) ≤ 1 / 16 := by
      have ha_le : (a0.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast a0.isLt.le
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le (by positivity)) hRp.le).trans hstep
    have hper : ∀ (x : ℝ) (k : ℤ), |Real.sin (x + (k : ℝ) * Real.pi)| = |Real.sin x| := fun x k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        push_cast; rw [show x + ((n : ℝ) + 1) * Real.pi = (x + (n : ℝ) * Real.pi) + Real.pi by ring,
          Real.sin_add_pi, abs_neg]; exact ih
      | pred n ih =>
        push_cast; rw [show x + (-(n : ℝ) - 1) * Real.pi = (x + (-(n : ℝ)) * Real.pi) - Real.pi by ring,
          Real.sin_sub_pi, abs_neg]; exact ih
    have harg : 2 * Real.pi * ((j0.val * m + a0.val : ℕ) : ℝ) / (l + 3 : ℝ) - γ =
        (2 * Real.pi * ((j0.val * m + a0.val : ℕ) : ℝ) / (l + 3 : ℝ) - (γ0 + (k0 : ℝ) * Real.pi)) +
        ((k0 - n0 : ℤ) : ℝ) * Real.pi := by dsimp [γ0]; push_cast; ring
    rw [harg, hper]
    have htri : |2 * Real.pi * ((j0.val * m + a0.val : ℕ) : ℝ) / (l + 3 : ℝ) - (γ0 + (k0 : ℝ) * Real.pi)| ≤ 1 / 4 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact Real.abs_sin_le_abs.trans htri
  have hj_hi_lt : j_hi < z := by
    have : (j_hi : ℝ) < (z : ℝ) := by
      have h1 : (j_hi : ℝ) ≤ (a + 3 / 8) / δ := Nat.floor_le (by positivity)
      have h2 : (a + 3 / 8) / δ < (z : ℝ) := by
        rw [div_lt_iff₀ hδ_pos]; exact ha_hi.trans_eq (by dsimp [δ]; push_cast; ring)
      linarith
    exact_mod_cast this
  have hcard_int : j_hi + 1 - j_lo ≤ good.card := by
    have hle : (Finset.Icc j_lo j_hi).card ≤
        (Finset.univ.filter (fun j0 : Fin z => j_lo ≤ j0.val ∧ j0.val ≤ j_hi)).card :=
      Finset.card_le_card_of_injOn (fun j => ⟨min j (z - 1), by omega⟩)
        (fun j hj => by
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          omega)
        (fun j1 h1 j2 h2 he => by
          have hv := congrArg Fin.val he; dsimp at hv
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).2; omega)
    rw [Nat.card_Icc] at hle
    exact hle.trans (Finset.card_le_card hsub)
  have hlen : (3 / 8 : ℝ) / δ - 1 ≤ ((j_hi + 1 - j_lo : ℕ) : ℝ) := by
    have h1 := Nat.sub_one_lt_floor ((a + 3 / 8) / δ)
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ a / δ by positivity)
    have hsub_r : ((j_hi : ℝ) + 1) - (j_lo : ℝ) ≥ (a + 3 / 8) / δ - a / δ - 1 := by linarith
    have : (a + 3 / 8) / δ - a / δ = (3 / 8) / δ := by ring
    have hle_c : (j_hi : ℝ) + 1 - (j_lo : ℝ) ≤ ((j_hi + 1 - j_lo : ℕ) : ℝ) := by
      by_cases h : j_lo ≤ j_hi + 1
      · rw [Nat.cast_sub h]; push_cast; rfl
      · push Not at h
        have hr : (j_hi : ℝ) + 1 < (j_lo : ℝ) := by exact_mod_cast h
        linarith [Nat.cast_nonneg (α := ℝ) (j_hi + 1 - j_lo)]
    linarith
  have hz_le : (z : ℝ) ≤ 64 * ((3 / 8 : ℝ) / δ - 1) := by
    have hzδ : (z : ℝ) * δ ≤ 2 * Real.pi := by
      dsimp [δ]
      have : ((z * m : ℕ) : ℝ) ≤ (l + 3 : ℝ) := by exact_mod_cast (by omega : z * m ≤ l + 3)
      rw [mul_div_assoc', div_le_iff₀ hRp]; push_cast at this; nlinarith [Real.pi_pos]
    have h1 : (z : ℝ) / 18 ≤ (3 / 8 : ℝ) / δ := by
      rw [div_le_div_iff₀ (by norm_num) hδ_pos]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [hzδ, show (0 : ℝ) ≤ z from Nat.cast_nonneg z]
    linarith [show (64 : ℝ) ≤ z by exact_mod_cast hz, h1]
  have hfin : (z : ℝ) ≤ 64 * (good.card : ℝ) :=
    hz_le.trans (mul_le_mul_of_nonneg_left (hlen.trans (by exact_mod_cast hcard_int)) (by norm_num))
  exact_mod_cast hfin

/-! ### 3. Elementary Gaussian tail integral on `lgvol3` and `site_hopf_bounds` -/

/-- For any `a > 0`, `∫ β in (-π/2)..(π/2), exp(-a sin² β) ≤ 2π / √a`. -/
private lemma exp_neg_sin_sq_int_le {a : ℝ} (ha : 0 < a) :
    ∫ β in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-a * Real.sin β ^ 2) ≤ 2 * Real.pi / Real.sqrt a := by
  have heven : ∫ β in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-a * Real.sin β ^ 2) =
      2 * ∫ β in (0 : ℝ)..(Real.pi / 2), Real.exp (-a * Real.sin β ^ 2) := by
    have hci : Continuous (fun β : ℝ => Real.exp (-a * Real.sin β ^ 2)) := by continuity
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hci.intervalIntegrable (μ := MeasureTheory.volume) (-(Real.pi / 2)) 0)
      (hci.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))).symm
    rw [hsplit]
    have hneg : ∫ β in (-(Real.pi / 2))..(0 : ℝ), Real.exp (-a * Real.sin β ^ 2) =
        ∫ β in (0 : ℝ)..(Real.pi / 2), Real.exp (-a * Real.sin β ^ 2) := by
      have := intervalIntegral.integral_comp_neg (f := fun β : ℝ => Real.exp (-a * Real.sin β ^ 2))
        (a := -(Real.pi / 2)) (b := 0)
      simpa [Real.sin_neg, neg_sq] using this
    rw [hneg]; ring
  rw [heven]
  have hle : ∫ β in (0 : ℝ)..(Real.pi / 2), Real.exp (-a * Real.sin β ^ 2) ≤
      ∫ β in (0 : ℝ)..(Real.pi / 2), Real.exp (-(a * (4 / Real.pi ^ 2)) * β ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (Continuous.intervalIntegrable (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_sin.pow 2))) _ _)
      (Continuous.intervalIntegrable (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))) _ _) fun β hβ => ?_
    refine Real.exp_le_exp.mpr ?_
    have hj := Real.mul_le_sin hβ.1 hβ.2
    have hsq := pow_le_pow_left₀ (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) hβ.1) hj 2
    rw [mul_pow, div_pow] at hsq
    nlinarith [ha]
  have h1 : ∀ t : ℝ, 0 < t → ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-t * x ^ 2) ≤ 1 / Real.sqrt t + 1 / Real.sqrt t := by
    intro t ht
    set s := 1 / Real.sqrt t
    have hs : 0 < s := by positivity
    by_cases hcap : Real.pi / 2 ≤ s
    · calc ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-t * x ^ 2)
          ≤ ∫ _x in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by positivity) (Continuous.intervalIntegrable (by continuity) _ _)
                intervalIntegrable_const fun x _ => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
        _ = Real.pi / 2 := by simp
        _ ≤ s + s := by linarith
    · push Not at hcap
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by continuity) 0 s)
        (Continuous.intervalIntegrable (by continuity) s (Real.pi / 2))]
      have hp1 : ∫ x in (0 : ℝ)..s, Real.exp (-t * x ^ 2) ≤ s :=
        (intervalIntegral.integral_mono_on hs.le (Continuous.intervalIntegrable (by continuity) _ _)
          intervalIntegrable_const fun x _ => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])).trans_eq (by simp)
      have hp2 : ∫ x in s..(Real.pi / 2), Real.exp (-t * x ^ 2) ≤ s := by
        have hdom : ∫ x in s..(Real.pi / 2), Real.exp (-t * x ^ 2) ≤
            ∫ x in s..(Real.pi / 2), Real.exp (-Real.sqrt t * x) :=
          intervalIntegral.integral_mono_on hcap.le (Continuous.intervalIntegrable (by continuity) _ _)
            (Continuous.intervalIntegrable (by continuity) _ _) fun x hx =>
            Real.exp_le_exp.mpr (by
              have hxs : 1 ≤ Real.sqrt t * x := by
                have := mul_le_mul_of_nonneg_left hx.1 (Real.sqrt_pos.mpr ht).le
                rwa [show Real.sqrt t * s = 1 by dsimp [s]; field_simp [(Real.sqrt_pos.mpr ht).ne']] at this
              have hsq := Real.sq_sqrt ht.le
              nlinarith [hx.1, Real.sqrt_pos.mpr ht, hxs])
        have hftc : ∫ x in s..(Real.pi / 2), Real.exp (-Real.sqrt t * x) =
            (Real.exp (-Real.sqrt t * s) - Real.exp (-Real.sqrt t * (Real.pi / 2))) / Real.sqrt t := by
          have hd : ∀ x ∈ Set.uIcc s (Real.pi / 2),
              HasDerivAt (fun y => -Real.exp (-Real.sqrt t * y) / Real.sqrt t) (Real.exp (-Real.sqrt t * x)) x :=
            fun x _ => (((Real.hasDerivAt_exp _).comp x ((hasDerivAt_id x).const_mul (-Real.sqrt t))).neg.div_const
              (Real.sqrt t)).congr_deriv (by dsimp; field_simp [(Real.sqrt_pos.mpr ht).ne'])
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by continuity) _ _)]
          ring
        rw [hftc] at hdom
        have hle1 : Real.exp (-Real.sqrt t * s) - Real.exp (-Real.sqrt t * (Real.pi / 2)) ≤ 1 := by
          linarith [Real.exp_le_one_iff.mpr (show -Real.sqrt t * s ≤ 0 by nlinarith [Real.sqrt_pos.mpr ht, hs]),
            Real.exp_pos (-Real.sqrt t * (Real.pi / 2))]
        exact hdom.trans (div_le_div_of_nonneg_right hle1 (Real.sqrt_pos.mpr ht).le)
      linarith
  have h2 := h1 (a * (4 / Real.pi ^ 2)) (by positivity)
  have hsq : Real.sqrt (a * (4 / Real.pi ^ 2)) = 2 * Real.sqrt a / Real.pi := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_div (by norm_num), Real.sqrt_sq Real.pi_pos.le,
      show Real.sqrt 4 = 2 by norm_num]; ring
  rw [hsq] at h2
  have hsimp : 2 * (1 / (2 * Real.sqrt a / Real.pi) + 1 / (2 * Real.sqrt a / Real.pi)) = 2 * Real.pi / Real.sqrt a := by
    field_simp [(Real.sqrt_pos.mpr ha).ne', Real.pi_ne_zero]; ring
  linarith [hle, h2, hsimp]

private lemma lg_vnorm_full_le {c Vn : ℝ} (hc : 0 < c) (hV : 0 < Vn)
    (hcont_v : Continuous (fun q : ℝ × ℝ × ℝ => vNorm q.1 q.2.1))
    (hint_f : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ =>
      Real.sin (2 * q.1) * Real.exp (-(c * Vn / 2) * vNorm q.1 q.2.1 ^ 2)) lgvol3) :
    ∫ q, Real.sin (2 * q.1) * Real.exp (-(c * Vn / 2) * vNorm q.1 q.2.1 ^ 2) ∂lgvol3 ≤
    16 * Real.pi ^ 2 / (c * Vn * Real.sqrt (c * Vn)) + 2 * Real.pi ^ 2 * Real.exp (-(c * Vn) / 4) := by
  set d := c * Vn / 2
  have hd : 0 < d := by positivity
  have hcont_f : Continuous (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * Real.exp (-d * vNorm q.1 q.2.1 ^ 2)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_exp.comp (continuous_const.mul (hcont_v.pow 2)))
  unfold lgvol3 at hint_f ⊢
  rw [MeasureTheory.integral_prod _ hint_f]
  have hinner : ∀ α : ℝ,
      ∫ p : ℝ × ℝ, Real.sin (2 * α) * Real.exp (-d * vNorm α p.1 ^ 2)
        ∂((MeasureTheory.volume.restrict (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2))).prod
          (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))) =
      2 * Real.pi * Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2) *
        ∫ β in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-(d * Real.cos α ^ 2) * Real.sin β ^ 2) := by
    intro α
    have hci : MeasureTheory.Integrable (fun p : ℝ × ℝ => Real.sin (2 * α) * Real.exp (-d * vNorm α p.1 ^ 2))
        ((MeasureTheory.volume.restrict (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2))).prod
         (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact ((hcont_f.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [MeasureTheory.integral_prod _ hci]
    have hγ : ∀ β : ℝ, ∫ _γ in Set.Ioc (0 : ℝ) (2 * Real.pi), Real.sin (2 * α) * Real.exp (-d * vNorm α β ^ 2) =
        (2 * Real.pi) * (Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2) *
          Real.exp (-(d * Real.cos α ^ 2) * Real.sin β ^ 2)) := fun β => by
      rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), sub_zero,
        show -d * vNorm α β ^ 2 = -d * Real.sin α ^ 2 + -(d * Real.cos α ^ 2) * Real.sin β ^ 2 by
          rw [vNorm_sq]; ring, Real.exp_add]; ring
    simp_rw [hγ, MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)]; ring
  simp_rw [hinner]
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)]
  have hc_pref : Continuous (fun α : ℝ => 2 * Real.pi * Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2)) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_sin.pow 2)))
  have hc_int : Continuous (fun α : ℝ =>
      ∫ β in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-(d * Real.cos α ^ 2) * Real.sin β ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun α β => Real.exp (-(d * Real.cos α ^ 2) * Real.sin β ^ 2))
      (Real.continuous_exp.comp
        ((continuous_const.mul ((Real.continuous_cos.comp continuous_fst).pow 2)).neg.mul
          ((Real.continuous_sin.comp continuous_snd).pow 2))) _ _
  have hc_outer : Continuous (fun α : ℝ => 2 * Real.pi * Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2) *
      ∫ β in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-(d * Real.cos α ^ 2) * Real.sin β ^ 2)) :=
    hc_pref.mul hc_int
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc_outer.intervalIntegrable 0 (Real.pi / 4))
    (hc_outer.intervalIntegrable (Real.pi / 4) (Real.pi / 2))]
  have hcont_s2e : Continuous (fun α : ℝ => Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_sin.pow 2)))
  have hcont_s2 : Continuous (fun α : ℝ => Real.sin (2 * α)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hp1 : ∫ α in (0 : ℝ)..(Real.pi / 4), 2 * Real.pi * Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2) *
        ∫ β in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-(d * Real.cos α ^ 2) * Real.sin β ^ 2) ≤
      16 * Real.pi ^ 2 / (c * Vn * Real.sqrt (c * Vn)) := by
    have hbd : ∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
        2 * Real.pi * Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2) *
          ∫ β in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-(d * Real.cos α ^ 2) * Real.sin β ^ 2) ≤
        (4 * Real.pi ^ 2 * Real.sqrt 2 / Real.sqrt d) * (Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2)) := by
      intro α hα
      have hcos : 1 / 2 ≤ Real.cos α ^ 2 := by
        have hc4 := Real.cos_le_cos_of_nonneg_of_le_pi hα.1 (by linarith [Real.pi_pos]) hα.2
        rw [Real.cos_pi_div_four] at hc4
        have := pow_le_pow_left₀ (by positivity) hc4 2
        rwa [div_pow, Real.sq_sqrt (by norm_num)] at this |> fun h => by norm_num at h; exact h
      have hbi := exp_neg_sin_sq_int_le (show 0 < d * Real.cos α ^ 2 by nlinarith)
      have hsq_lo : Real.sqrt (d / 2) ≤ Real.sqrt (d * Real.cos α ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hbi' : ∫ β in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-(d * Real.cos α ^ 2) * Real.sin β ^ 2) ≤
          2 * Real.pi * Real.sqrt 2 / Real.sqrt d :=
        hbi.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_lo).trans_eq (by
          rw [Real.sqrt_div hd.le]; field_simp [(Real.sqrt_pos.mpr hd).ne']))
      have hsn : 0 ≤ Real.sin (2 * α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
      calc _ ≤ 2 * Real.pi * Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2) * (2 * Real.pi * Real.sqrt 2 / Real.sqrt d) :=
              mul_le_mul_of_nonneg_left hbi' (by positivity)
        _ = _ := by ring
    have hftc : ∫ α in (0 : ℝ)..(Real.pi / 4), Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2) ≤ 1 / d := by
      have hd_a : ∀ α ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
          HasDerivAt (fun x => -Real.exp (-d * Real.sin x ^ 2) / d) (Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2)) α :=
        fun α _ => (((Real.hasDerivAt_exp _).comp α (((Real.hasDerivAt_sin α).pow 2).const_mul (-d))).neg.div_const d).congr_deriv (by
          dsimp only [Pi.pow_apply]; rw [Real.sin_two_mul]; field_simp [hd.ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_a (hcont_s2e.intervalIntegrable _ _)]
      simp only [Real.sin_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero]
      have hnum : 1 - Real.exp (-d * Real.sin (Real.pi / 4) ^ 2) ≤ 1 := by
        linarith [Real.exp_pos (-d * Real.sin (Real.pi / 4) ^ 2)]
      rw [show -Real.exp (-d * Real.sin (Real.pi / 4) ^ 2) / d - -1 / d =
          (1 - Real.exp (-d * Real.sin (Real.pi / 4) ^ 2)) / d by ring]
      exact div_le_div_of_nonneg_right hnum hd.le
    calc _ ≤ ∫ α in (0 : ℝ)..(Real.pi / 4), (4 * Real.pi ^ 2 * Real.sqrt 2 / Real.sqrt d) *
              (Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2)) :=
            intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hc_outer.intervalIntegrable _ _)
              ((continuous_const.mul hcont_s2e).intervalIntegrable _ _) hbd
      _ = (4 * Real.pi ^ 2 * Real.sqrt 2 / Real.sqrt d) *
            ∫ α in (0 : ℝ)..(Real.pi / 4), Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2) :=
            intervalIntegral.integral_const_mul _ _
      _ ≤ (4 * Real.pi ^ 2 * Real.sqrt 2 / Real.sqrt d) * (1 / d) := mul_le_mul_of_nonneg_left hftc (by positivity)
      _ = 16 * Real.pi ^ 2 / (c * Vn * Real.sqrt (c * Vn)) := by
            dsimp [d]; rw [Real.sqrt_div (by positivity)]
            have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            field_simp [(Real.sqrt_pos.mpr (mul_pos hc hV)).ne', (mul_pos hc hV).ne']
            nlinarith [hs2]
  have hp2 : ∫ α in (Real.pi / 4)..(Real.pi / 2), 2 * Real.pi * Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2) *
        ∫ β in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-(d * Real.cos α ^ 2) * Real.sin β ^ 2) ≤
      2 * Real.pi ^ 2 * Real.exp (-(c * Vn) / 4) := by
    have hbd : ∀ α ∈ Set.Icc (Real.pi / 4) (Real.pi / 2),
        2 * Real.pi * Real.sin (2 * α) * Real.exp (-d * Real.sin α ^ 2) *
          ∫ β in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-(d * Real.cos α ^ 2) * Real.sin β ^ 2) ≤
        2 * Real.pi ^ 2 * Real.exp (-(c * Vn) / 4) * Real.sin (2 * α) := by
      intro α hα
      have hsin_lo : 1 / 2 ≤ Real.sin α ^ 2 := by
        have hs4 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hα.2 hα.1
        rw [Real.sin_pi_div_four] at hs4
        have := pow_le_pow_left₀ (by positivity) hs4 2
        rwa [div_pow, Real.sq_sqrt (by norm_num)] at this |> fun h => by norm_num at h; exact h
      have hexp : Real.exp (-d * Real.sin α ^ 2) ≤ Real.exp (-(c * Vn) / 4) :=
        Real.exp_le_exp.mpr (by dsimp [d]; nlinarith [mul_pos hc hV, hsin_lo])
      have hbi : ∫ β in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-(d * Real.cos α ^ 2) * Real.sin β ^ 2) ≤ Real.pi :=
        (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          ((Real.continuous_exp.comp (continuous_const.mul (Real.continuous_sin.pow 2))).intervalIntegrable _ _)
          intervalIntegrable_const fun β _ => Real.exp_le_one_iff.mpr (by
            dsimp only [Pi.mul_apply, Pi.pow_apply]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hd.le (sq_nonneg _))) (sq_nonneg _))).trans_eq
          (by simp)
      have hsn : 0 ≤ Real.sin (2 * α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα.1, Real.pi_pos]) (by linarith [hα.2])
      calc _ ≤ 2 * Real.pi * Real.sin (2 * α) * Real.exp (-(c * Vn) / 4) * Real.pi :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hbi
                (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => (Real.exp_pos _).le)
                (by positivity)
        _ = _ := by ring
    have hftc : ∫ α in (Real.pi / 4)..(Real.pi / 2), Real.sin (2 * α) ≤ 1 := by
      have hd_a : ∀ α ∈ Set.uIcc (Real.pi / 4) (Real.pi / 2),
          HasDerivAt (fun x => -Real.cos (2 * x) / 2) (Real.sin (2 * α)) α :=
        fun α _ => (((Real.hasDerivAt_cos (2 * α)).comp α ((hasDerivAt_id α).const_mul 2)).neg.div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_a (hcont_s2.intervalIntegrable _ _)]
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi,
        show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]; norm_num
    calc _ ≤ ∫ α in (Real.pi / 4)..(Real.pi / 2), 2 * Real.pi ^ 2 * Real.exp (-(c * Vn) / 4) * Real.sin (2 * α) :=
            intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hc_outer.intervalIntegrable _ _)
              ((continuous_const.mul hcont_s2).intervalIntegrable _ _) hbd
      _ = 2 * Real.pi ^ 2 * Real.exp (-(c * Vn) / 4) * ∫ α in (Real.pi / 4)..(Real.pi / 2), Real.sin (2 * α) :=
            intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * Real.pi ^ 2 * Real.exp (-(c * Vn) / 4) * 1 := mul_le_mul_of_nonneg_left hftc (by positivity)
      _ = _ := mul_one _
  linarith only [hp1, hp2]

/-- Tail Gaussian integral `∫_{vNorm ≥ R0} sin(2α) exp(-c V vNorm²) d(lgvol3)`. -/
lemma lg_vnorm_tail_le {c Vn R0 : ℝ} (hc : 0 < c) (hV : 0 < Vn) (hR0 : 0 ≤ R0) :
    ∫ q in {q : ℝ × ℝ × ℝ | R0 ≤ vNorm q.1 q.2.1},
      Real.sin (2 * q.1) * Real.exp (-c * Vn * vNorm q.1 q.2.1 ^ 2) ∂lgvol3 ≤
    (16 * Real.pi ^ 2 / (c * Vn * Real.sqrt (c * Vn)) +
      2 * Real.pi ^ 2 * Real.exp (-(c * Vn) / 4)) * Real.exp (-(c * Vn) * R0 ^ 2 / 2) := by
  let S : Set (ℝ × ℝ × ℝ) := {q | R0 ≤ vNorm q.1 q.2.1}
  have hcont_v : Continuous (fun q : ℝ × ℝ × ℝ => vNorm q.1 q.2.1) := by
    have h1 : Continuous (fun q : ℝ × ℝ × ℝ => Real.sin q.1 ^ 2 + (Real.cos q.1 * Real.sin q.2.1) ^ 2) :=
      ((Real.continuous_sin.comp continuous_fst).pow 2).add
        (((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).pow 2)
    have he : (fun q : ℝ × ℝ × ℝ => vNorm q.1 q.2.1) =
        fun q => Real.sqrt (Real.sin q.1 ^ 2 + (Real.cos q.1 * Real.sin q.2.1) ^ 2) := by
      funext q; exact congrArg Real.sqrt (vNorm_sq q.1 q.2.1) |>.symm.trans (Real.sqrt_sq (vNorm_nonneg q.1 q.2.1))
    rw [he]; exact Real.continuous_sqrt.comp h1
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const hcont_v.measurable
  let dom := Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hae : ∀ᵐ q ∂lgvol3, q ∈ dom := by
    unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have hpt : ∀ q ∈ dom,
      S.indicator (fun q => Real.sin (2 * q.1) * Real.exp (-c * Vn * vNorm q.1 q.2.1 ^ 2)) q ≤
      Real.exp (-(c * Vn) * R0 ^ 2 / 2) * (Real.sin (2 * q.1) * Real.exp (-(c * Vn / 2) * vNorm q.1 q.2.1 ^ 2)) := by
    intro q hq; by_cases hmem : q ∈ S
    · rw [Set.indicator_of_mem hmem]
      have hv : R0 ^ 2 ≤ vNorm q.1 q.2.1 ^ 2 := pow_le_pow_left₀ hR0 hmem 2
      have hsn : 0 ≤ Real.sin (2 * q.1) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hq.1.1]) (by linarith [hq.1.2])
      have hexp : Real.exp (-c * Vn * vNorm q.1 q.2.1 ^ 2) ≤
          Real.exp (-(c * Vn) * R0 ^ 2 / 2) * Real.exp (-(c * Vn / 2) * vNorm q.1 q.2.1 ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hc hV, hv])
      calc _ ≤ Real.sin (2 * q.1) * (Real.exp (-(c * Vn) * R0 ^ 2 / 2) * Real.exp (-(c * Vn / 2) * vNorm q.1 q.2.1 ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp hsn
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hmem]
      have hsn : 0 ≤ Real.sin (2 * q.1) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hq.1.1]) (by linarith [hq.1.2])
      positivity
  have hcont_f : Continuous (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * Real.exp (-(c * Vn / 2) * vNorm q.1 q.2.1 ^ 2)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_exp.comp (continuous_const.mul (hcont_v.pow 2)))
  have hint_f : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ =>
      Real.sin (2 * q.1) * Real.exp (-(c * Vn / 2) * vNorm q.1 q.2.1 ^ 2)) lgvol3 := by
    unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact (hcont_f.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  have hfull := lg_vnorm_full_le hc hV hcont_v hint_f
  have h1 : ∫ q in S, Real.sin (2 * q.1) * Real.exp (-c * Vn * vNorm q.1 q.2.1 ^ 2) ∂lgvol3 =
      ∫ q, S.indicator (fun q => Real.sin (2 * q.1) * Real.exp (-c * Vn * vNorm q.1 q.2.1 ^ 2)) q ∂lgvol3 :=
    (MeasureTheory.integral_indicator hS_meas).symm
  rw [h1]
  have hint_ind : MeasureTheory.Integrable (S.indicator fun q : ℝ × ℝ × ℝ =>
      Real.sin (2 * q.1) * Real.exp (-c * Vn * vNorm q.1 q.2.1 ^ 2)) lgvol3 := by
    refine MeasureTheory.Integrable.indicator ?_ hS_meas
    have hcont_g : Continuous (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * Real.exp (-c * Vn * vNorm q.1 q.2.1 ^ 2)) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
        (Real.continuous_exp.comp (continuous_const.mul (hcont_v.pow 2)))
    unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact (hcont_g.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  calc _ ≤ ∫ q, Real.exp (-(c * Vn) * R0 ^ 2 / 2) * (Real.sin (2 * q.1) * Real.exp (-(c * Vn / 2) * vNorm q.1 q.2.1 ^ 2)) ∂lgvol3 :=
          MeasureTheory.integral_mono_ae hint_ind (hint_f.const_mul _) (by filter_upwards [hae] with q hq; exact hpt q hq)
    _ = Real.exp (-(c * Vn) * R0 ^ 2 / 2) * ∫ q, Real.sin (2 * q.1) * Real.exp (-(c * Vn / 2) * vNorm q.1 q.2.1 ^ 2) ∂lgvol3 :=
          MeasureTheory.integral_const_mul _ _
    _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hfull (Real.exp_pos (-(c * Vn) * R0 ^ 2 / 2)).le
          linarith only [this]

end LowerB2b

end FerroHelix

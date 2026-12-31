import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB1

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

/-!
Window lower bound Case B1, Part 2: general closed-polygon Hopf-integral bounds
(`poly_hopf_lower`, `poly_hopf_del2_ratio`), adapting the Hopf-coordinate `SU(2)`
measure of `FerroSpinGapUniformSectors.Hopf` and `Large` to unequal slice weights
`w_s = M_s / M` with closed-polygon phases `ω_s`.
-/

namespace FerroHelix

section LowerB1b

open FerroSpinGap

/-- Inner product `⟨v_ω, su2 α β γ v_ω⟩` for `v_ω = (√(1 - x), √x ω)^T`, `‖ω‖ = 1`. -/
noncomputable def polyF (x : ℝ) (ω : ℂ) (α β γ : ℝ) : ℂ :=
  let v : Fin 2 → ℂ := fun i => if i = 0 then (Real.sqrt (1 - x) : ℂ) else (Real.sqrt x : ℂ) * ω
  ∑ i : Fin 2, ∑ j : Fin 2, star (v i) * su2 α β γ i j * v j

lemma polyF_eq (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ω : ℂ) (hω : ‖ω‖ = 1) (α β γ : ℝ) :
    polyF x ω α β γ =
      (Real.cos α * Real.cos β : ℂ) +
      Complex.I * (((1 - 2 * x) * Real.cos α * Real.sin β -
        (2 * Real.sqrt (x * (1 - x))) * Real.sin α *
          ((ω.im) * Real.cos γ - (ω.re) * Real.sin γ) : ℝ) : ℂ) := by
  unfold polyF su2
  have h1 : (Real.sqrt (1 - x) : ℂ) ^ 2 = ((1 - x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have h2 : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx0]
  have hωs : star ω * ω = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; simp
  have hsq : Real.sqrt x * Real.sqrt (1 - x) = Real.sqrt (x * (1 - x)) :=
    (Real.sqrt_mul hx0 (1 - x)).symm
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, ite_false, one_ne_zero,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, Complex.conj_ofReal, map_mul]
  rw [show (Real.sqrt (1 - x) : ℂ) * ((Real.cos α : ℂ) * Complex.exp (Complex.I * β)) * (Real.sqrt (1 - x) : ℂ) =
      ((1 - x : ℝ) : ℂ) * (Real.cos α : ℂ) * Complex.exp (Complex.I * β) by
        rw [show (Real.sqrt (1 - x) : ℂ) * ((Real.cos α : ℂ) * Complex.exp (Complex.I * β)) * (Real.sqrt (1 - x) : ℂ) =
          (Real.sqrt (1 - x) : ℂ) ^ 2 * ((Real.cos α : ℂ) * Complex.exp (Complex.I * β)) by ring, h1]; ring]
  rw [show Complex.exp (Complex.I * (β : ℂ)) = Complex.cos β + Complex.sin β * Complex.I by
      rw [show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring, Complex.exp_mul_I],
    show Complex.exp (-Complex.I * (β : ℂ)) = Complex.cos β - Complex.sin β * Complex.I by
      rw [show -Complex.I * (β : ℂ) = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring,
    show Complex.exp (-Complex.I * (γ : ℂ)) = Complex.cos γ - Complex.sin γ * Complex.I by
      rw [show -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring,
    show Complex.exp (Complex.I * (γ : ℂ)) = Complex.cos γ + Complex.sin γ * Complex.I by
      rw [show Complex.I * (γ : ℂ) = (γ : ℂ) * Complex.I by ring, Complex.exp_mul_I]]
  have hω_re_im : ω = (ω.re : ℂ) + (ω.im : ℂ) * Complex.I := (Complex.re_add_im ω).symm
  have hωc_re_im : starRingEnd ℂ ω = (ω.re : ℂ) - (ω.im : ℂ) * Complex.I := by
    conv_lhs => rw [hω_re_im]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have h22 : (Real.sqrt x : ℂ) * starRingEnd ℂ ω * ((Real.cos α : ℂ) * (Complex.cos β - Complex.sin β * Complex.I)) *
      ((Real.sqrt x : ℂ) * ω) =
      (x : ℂ) * (Real.cos α : ℂ) * (Complex.cos β - Complex.sin β * Complex.I) := by
    have hωs' : starRingEnd ℂ ω * ω = 1 := hωs
    calc _ = (Real.sqrt x : ℂ) ^ 2 * (starRingEnd ℂ ω * ω) * (Real.cos α : ℂ) * (Complex.cos β - Complex.sin β * Complex.I) := by ring
      _ = _ := by rw [h2, hωs', mul_one]
  have hre_ω : ω.re = (ω.re : ℝ) := rfl
  have him_ω : ω.im = (ω.im : ℝ) := rfl
  generalize hwre : ω.re = a at hω_re_im hωc_re_im ⊢
  generalize hwim : ω.im = b at hω_re_im hωc_re_im ⊢
  rw [h22, hωc_re_im, hω_re_im]
  have hsqC : (Real.sqrt x : ℂ) * (Real.sqrt (1 - x) : ℂ) = (Real.sqrt (x * (1 - x)) : ℂ) := by
    exact_mod_cast hsq
  have hcos_b : Complex.cos (β : ℂ) = (Real.cos β : ℂ) := (Complex.ofReal_cos β).symm
  have hsin_b : Complex.sin (β : ℂ) = (Real.sin β : ℂ) := (Complex.ofReal_sin β).symm
  have hcos_g : Complex.cos (γ : ℂ) = (Real.cos γ : ℂ) := (Complex.ofReal_cos γ).symm
  have hsin_g : Complex.sin (γ : ℂ) = (Real.sin γ : ℂ) := (Complex.ofReal_sin γ).symm
  rw [hcos_b, hsin_b, hcos_g, hsin_g]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  linear_combination
    -(Real.sin α : ℂ) * (2 * Complex.I * ((b : ℂ) * (Real.cos γ : ℂ) - (a : ℂ) * (Real.sin γ : ℂ))) * hsqC

lemma polyF_norm_sq (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ω : ℂ) (hω : ‖ω‖ = 1) (α β γ : ℝ) :
    ‖polyF x ω α β γ‖ ^ 2 =
      (Real.cos α * Real.cos β) ^ 2 +
      ((1 - 2 * x) * Real.cos α * Real.sin β -
        2 * Real.sqrt (x * (1 - x)) * Real.sin α * (ω.im * Real.cos γ - ω.re * Real.sin γ)) ^ 2 := by
  rw [polyF_eq x hx0 hx1 ω hω, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((Real.cos α * Real.cos β : ℂ) +
      Complex.I * (((1 - 2 * x) * Real.cos α * Real.sin β -
        2 * Real.sqrt (x * (1 - x)) * Real.sin α * (ω.im * Real.cos γ - ω.re * Real.sin γ) : ℝ) : ℂ)).re =
      Real.cos α * Real.cos β := by
    simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : ((Real.cos α * Real.cos β : ℂ) +
      Complex.I * (((1 - 2 * x) * Real.cos α * Real.sin β -
        2 * Real.sqrt (x * (1 - x)) * Real.sin α * (ω.im * Real.cos γ - ω.re * Real.sin γ) : ℝ) : ℂ)).im =
      (1 - 2 * x) * Real.cos α * Real.sin β -
        2 * Real.sqrt (x * (1 - x)) * Real.sin α * (ω.im * Real.cos γ - ω.re * Real.sin γ) := by
    simp [Complex.add_im, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hre, him]; ring

lemma polyF_norm_le_one (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ω : ℂ) (hω : ‖ω‖ = 1) (α β γ : ℝ) :
    ‖polyF x ω α β γ‖ ≤ 1 := by
  have hsq : ‖polyF x ω α β γ‖ ^ 2 ≤ 1 := by
    rw [polyF_norm_sq x hx0 hx1 ω hω]
    have h1 : ω.re ^ 2 + ω.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hω; rwa [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
    have hcs1 : (ω.im * Real.cos γ - ω.re * Real.sin γ) ^ 2 ≤ 1 := by
      have := sq_nonneg (ω.re * Real.cos γ + ω.im * Real.sin γ)
      nlinarith [Real.sin_sq_add_cos_sq γ, h1]
    set s := ω.im * Real.cos γ - ω.re * Real.sin γ
    set cθ := 1 - 2 * x
    set sθ := 2 * Real.sqrt (x * (1 - x))
    have hθ : cθ ^ 2 + sθ ^ 2 = 1 := by
      dsimp [cθ, sθ]; rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
    have hcs2 : (cθ * (Real.cos α * Real.sin β) - sθ * (Real.sin α * s)) ^ 2 ≤
        (Real.cos α * Real.sin β) ^ 2 + (Real.sin α * s) ^ 2 := by
      have := sq_nonneg (sθ * (Real.cos α * Real.sin β) + cθ * (Real.sin α * s))
      nlinarith [hθ]
    have hcs3 : (Real.sin α * s) ^ 2 ≤ Real.sin α ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (Real.sin α), hcs1]
    have htot : (Real.cos α * Real.cos β) ^ 2 + (Real.cos α * Real.sin β) ^ 2 + Real.sin α ^ 2 = 1 := by
      linear_combination (Real.cos α ^ 2) * Real.cos_sq_add_sin_sq β + Real.cos_sq_add_sin_sq α
    nlinarith only [hcs2, hcs3, htot]
  nlinarith [norm_nonneg (polyF x ω α β γ)]

/-- Folding `hopfInt` onto `lgvol3` for any continuous function invariant under `(β, γ) ↦ (β + π, γ + π)` and `2π`-periodic in `β, γ`. -/
lemma hopfInt_eq_lgvol3 (F : ℝ → ℝ → ℝ → ℂ)
    (hc : Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2))
    (hshift : ∀ α β γ, F α (β + Real.pi) (γ + Real.pi) = F α β γ)
    (_hperβ : ∀ α β γ, F α (β + 2 * Real.pi) γ = F α β γ)
    (hperγ : ∀ α β γ, F α β (γ + 2 * Real.pi) = F α β γ) :
    (hopfInt F).re = lgμ * ∫ q, Real.sin (2 * q.1) * (F q.1 q.2.1 q.2.2).re ∂lgvol3 := by
  have hγ_per : ∀ α β, ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β (γ + Real.pi) =
      ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ := fun α β => by
    have hp : Function.Periodic (fun γ => F α β γ) (2 * Real.pi) := fun γ => hperγ α β γ
    have hcγ : Continuous (fun γ => F α β γ) := hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    calc ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β (γ + Real.pi)
        = ∫ γ in Real.pi..(Real.pi + 2 * Real.pi), F α β γ := by
            simpa [add_comm] using intervalIntegral.integral_comp_add_right (fun γ => F α β γ) Real.pi (a := 0) (b := 2 * Real.pi)
      _ = ∫ γ in (0 : ℝ)..(0 + 2 * Real.pi), F α β γ := hp.intervalIntegral_add_eq Real.pi 0
      _ = ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ := by simp
  have hβ_half : ∀ α, ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ =
      2 * ∫ β in (-(Real.pi / 2))..(Real.pi / 2), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ := fun α => by
    let g : ℝ → ℂ := fun β => ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ
    have hgc : Continuous g := by
      have huc : Continuous (fun p : ℝ × ℝ => F α p.1 p.2) := hc.comp (continuous_const.prodMk continuous_id)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' huc 0 (2 * Real.pi)
    have hgp : Function.Periodic g Real.pi := fun β => by
      dsimp [g]; rw [← hγ_per α (β + Real.pi)]
      exact intervalIntegral.integral_congr fun γ _ => hshift α β γ
    have h1 : ∫ β in (0 : ℝ)..(2 * Real.pi), g β = ∫ β in (-(Real.pi / 2))..(3 * Real.pi / 2), g β := by
      have hp2 : Function.Periodic g (2 * Real.pi) := fun β => by
        simpa [two_mul, add_assoc] using (hgp (β + Real.pi)).trans (hgp β)
      simpa [show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring] using hp2.intervalIntegral_add_eq 0 (-(Real.pi / 2))
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (-(Real.pi / 2)) (Real.pi / 2))
      (hgc.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))]
    have h2 : ∫ β in (Real.pi / 2)..(3 * Real.pi / 2), g β = ∫ β in (-(Real.pi / 2))..(Real.pi / 2), g β := by
      have := intervalIntegral.integral_comp_add_right g Real.pi (a := -(Real.pi / 2)) (b := Real.pi / 2)
      rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
        show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring] at this
      rw [← this]; exact intervalIntegral.integral_congr fun β _ => hgp β
    rw [h2]; ring
  have hre_int : ∀ (f : ℝ → ℂ) (a b : ℝ), Continuous f → (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re :=
    fun f a b hf => (Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm
  unfold hopfInt
  rw [show ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) = (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  have hinner_c : Continuous (fun α : ℝ => ∫ β in (-(Real.pi / 2))..(Real.pi / 2), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    exact hc.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  simp_rw [hβ_half, show ∀ α : ℝ, (Real.sin (2 * α) : ℂ) * (2 * ∫ β in (-(Real.pi / 2))..(Real.pi / 2),
      ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ) =
    (2 : ℂ) * ((Real.sin (2 * α) : ℂ) * ∫ β in (-(Real.pi / 2))..(Real.pi / 2),
      ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ) from fun _ => by ring]
  rw [intervalIntegral.integral_const_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    hre_int (fun α : ℝ => (Real.sin (2 * α) : ℂ) * ∫ β in (-(Real.pi / 2))..(Real.pi / 2), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ)
      0 (Real.pi / 2) ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul hinner_c)]
  have hrew : (4 * Real.pi ^ 2 : ℝ)⁻¹ * (2 * ∫ α in (0 : ℝ)..(Real.pi / 2),
        ((Real.sin (2 * α) : ℂ) * ∫ β in (-(Real.pi / 2))..(Real.pi / 2), ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ).re) =
      lgμ * ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * α) *
        ∫ β in (-(Real.pi / 2))..(Real.pi / 2), ∫ γ in (0 : ℝ)..(2 * Real.pi), (F α β γ).re := by
    unfold lgμ; rw [← mul_assoc]; congr 1
    · ring
    · refine intervalIntegral.integral_congr fun α _ => ?_
      rw [Complex.re_ofReal_mul]; congr 1
      have huc : Continuous (fun p : ℝ × ℝ => F α p.1 p.2) := hc.comp (continuous_const.prodMk continuous_id)
      have hβc : Continuous (fun β => ∫ γ in (0 : ℝ)..(2 * Real.pi), F α β γ) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' huc 0 (2 * Real.pi)
      rw [hre_int _ _ _ hβc]
      exact intervalIntegral.integral_congr fun β _ =>
        hre_int _ _ _ (hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  rw [hrew, lg_hopf_vol3 F hc]

private lemma poly_prod_decay {z : ℕ} (hz : 1600 ≤ z)
    (M_s : Fin z → ℕ) (hM_pos : ∀ s, 4 ≤ M_s s)
    (ω : Fin z → ℂ) (hω_n : ∀ s, ‖ω s‖ = 1)
    (w_sum0 : ∑ s, (M_s s : ℂ) * ω s = 0)
    {M : ℕ} (hM_cast : (M : ℝ) = ∑ r, (M_s r : ℝ)) (hM_nn : (0 : ℝ) < M)
    (hre2 : |∑ s, ((M_s s : ℝ) / M) * (ω s).re ^ 2 - 1 / 2| ≤ 32 * Real.pi / (z : ℝ))
    (him2 : |∑ s, ((M_s s : ℝ) / M) * (ω s).im ^ 2 - 1 / 2| ≤ 32 * Real.pi / (z : ℝ))
    (hreim : |∑ s, ((M_s s : ℝ) / M) * (ω s).re * (ω s).im| ≤ 32 * Real.pi / (z : ℝ))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (s1 s2 : Fin z) (α β γ : ℝ) :
    let sθ : ℝ := 2 * Real.sqrt (x * (1 - x))
    let Qp : ℝ := sθ ^ 2 * (Real.cos α * Real.sin β) ^ 2 + Real.sin α ^ 2
    ∏ s : Fin z, ‖polyF x (ω s) α β γ‖ ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) ≤
      Real.exp (-(M : ℝ) / 16 * Qp) := by
  intro sθ Qp
  set cθ : ℝ := 1 - 2 * x
  have hsθ_sq : sθ ^ 2 = 4 * x * (1 - x) := by dsimp [sθ]; rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
  have hsθ_nn : 0 ≤ sθ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hsθ_le1 : sθ ≤ 1 := by nlinarith [hsθ_sq, sq_nonneg (x - 1 / 2)]
  have hcsθ : cθ ^ 2 + sθ ^ 2 = 1 := by rw [hsθ_sq]; dsimp [cθ]; ring
  have hsin_sq_bd : ∑ s : Fin z, ((M_s s : ℝ) / M) * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) ^ 2 ≤ 3 / 4 := by
    have hexp : ∑ s : Fin z, ((M_s s : ℝ) / M) * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) ^ 2 =
        Real.cos γ ^ 2 * (∑ s, ((M_s s : ℝ) / M) * (ω s).im ^ 2) +
        Real.sin γ ^ 2 * (∑ s, ((M_s s : ℝ) / M) * (ω s).re ^ 2) -
        2 * Real.cos γ * Real.sin γ * (∑ s, ((M_s s : ℝ) / M) * (ω s).re * (ω s).im) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hexp]
    have hε : 32 * Real.pi / (z : ℝ) ≤ 1 / 12 := by
      have hz' : (1600 : ℝ) ≤ z := by exact_mod_cast hz
      have hpi : Real.pi < 4 := Real.pi_lt_four
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h1 : ∑ s, ((M_s s : ℝ) / M) * (ω s).im ^ 2 ≤ 1 / 2 + 1 / 12 := by linarith [(abs_le.mp him2).2, hε]
    have h2 : ∑ s, ((M_s s : ℝ) / M) * (ω s).re ^ 2 ≤ 1 / 2 + 1 / 12 := by linarith [(abs_le.mp hre2).2, hε]
    have h3 : |∑ s, ((M_s s : ℝ) / M) * (ω s).re * (ω s).im| ≤ 1 / 12 := hreim.trans hε
    have hcs : |2 * Real.cos γ * Real.sin γ| ≤ 1 := by
      have := sq_nonneg (|Real.cos γ| - |Real.sin γ|)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [Real.sin_sq_add_cos_sq γ, sq_abs (Real.cos γ), sq_abs (Real.sin γ)]
    have hcr : -(2 * Real.cos γ * Real.sin γ * ∑ s, ((M_s s : ℝ) / M) * (ω s).re * (ω s).im) ≤ 1 / 12 := by
      calc _ ≤ |2 * Real.cos γ * Real.sin γ * ∑ s, ((M_s s : ℝ) / M) * (ω s).re * (ω s).im| := neg_le_abs _
        _ = |2 * Real.cos γ * Real.sin γ| * |∑ s, ((M_s s : ℝ) / M) * (ω s).re * (ω s).im| := abs_mul _ _
        _ ≤ 1 * (1 / 12) := mul_le_mul hcs h3 (abs_nonneg _) zero_le_one
        _ = 1 / 12 := one_mul _
    nlinarith [Real.sin_sq_add_cos_sq γ, sq_nonneg (Real.cos γ), sq_nonneg (Real.sin γ)]
  have hM_sub : ∀ s : Fin z, (M_s s : ℝ) / 2 ≤ ((M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0) : ℕ) : ℝ) :=
    fun s => by
      have h4 := hM_pos s
      have hn : M_s s ≤ 2 * (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) := by split_ifs <;> omega
      have : (M_s s : ℝ) ≤ 2 * ((M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0) : ℕ) : ℝ) := by exact_mod_cast hn
      linarith
  have hdef_sum : (M : ℝ) / 4 * Qp ≤ ∑ s : Fin z, (M_s s : ℝ) * (1 - ‖polyF x (ω s) α β γ‖ ^ 2) := by
    have hterm : ∀ s : Fin z, 1 - ‖polyF x (ω s) α β γ‖ ^ 2 =
        Real.sin α ^ 2 + sθ ^ 2 * (Real.cos α * Real.sin β) ^ 2 +
        2 * cθ * sθ * (Real.cos α * Real.sin β) * Real.sin α * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) -
        sθ ^ 2 * Real.sin α ^ 2 * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) ^ 2 := fun s => by
      rw [polyF_norm_sq x hx0 hx1 (ω s) (hω_n s)]
      linear_combination (Real.cos α ^ 2) * (Real.cos_sq_add_sin_sq β).symm +
        (Real.cos_sq_add_sin_sq α).symm - (Real.cos α * Real.sin β) ^ 2 * hcsθ
    have hlin0 : ∑ s : Fin z, (M_s s : ℝ) * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) = 0 := by
      have hre0 : ∑ s, (M_s s : ℝ) * (ω s).re = 0 := by have := congrArg Complex.re w_sum0; simp [Complex.re_sum] at this; exact this
      have him0 : ∑ s, (M_s s : ℝ) * (ω s).im = 0 := by have := congrArg Complex.im w_sum0; simp [Complex.im_sum] at this; exact this
      calc _ = Real.cos γ * (∑ s, (M_s s : ℝ) * (ω s).im) - Real.sin γ * (∑ s, (M_s s : ℝ) * (ω s).re) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [him0, hre0]; ring
    have hq_bd : ∑ s : Fin z, (M_s s : ℝ) * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) ^ 2 ≤ (3 / 4 : ℝ) * M := by
      have h := mul_le_mul_of_nonneg_right hsin_sq_bd hM_nn.le
      rw [Finset.sum_mul] at h
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => by field_simp [hM_nn.ne'])) h
    have hconst : ∑ s : Fin z, (M_s s : ℝ) * (Real.sin α ^ 2 + sθ ^ 2 * (Real.cos α * Real.sin β) ^ 2) =
        (M : ℝ) * Qp := by
      rw [← Finset.sum_mul, ← hM_cast]; dsimp [Qp]; ring
    have hlin_t : ∑ s : Fin z, (M_s s : ℝ) * (2 * cθ * sθ * (Real.cos α * Real.sin β) * Real.sin α *
          ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ)) = 0 := by
      have : ∑ s, (M_s s : ℝ) * (2 * cθ * sθ * (Real.cos α * Real.sin β) * Real.sin α *
            ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ)) =
          (2 * cθ * sθ * (Real.cos α * Real.sin β) * Real.sin α) *
            ∑ s, (M_s s : ℝ) * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hlin0, mul_zero]
    have hq_t : ∑ s : Fin z, (M_s s : ℝ) * (sθ ^ 2 * Real.sin α ^ 2 *
          ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) ^ 2) ≤ (3 / 4 : ℝ) * (M : ℝ) * Real.sin α ^ 2 := by
      have : ∑ s, (M_s s : ℝ) * (sθ ^ 2 * Real.sin α ^ 2 * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) ^ 2) =
          (sθ ^ 2 * Real.sin α ^ 2) * ∑ s, (M_s s : ℝ) * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
      have h1 := mul_le_mul_of_nonneg_left hq_bd (show 0 ≤ sθ ^ 2 * Real.sin α ^ 2 by positivity)
      have hs2 : sθ ^ 2 ≤ 1 := by nlinarith only [hsθ_le1, hsθ_nn]
      calc (sθ ^ 2 * Real.sin α ^ 2) * ∑ s, (M_s s : ℝ) * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) ^ 2
          ≤ (sθ ^ 2 * Real.sin α ^ 2) * ((3 / 4 : ℝ) * M) := h1
        _ ≤ (1 * Real.sin α ^ 2) * ((3 / 4 : ℝ) * M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2 (sq_nonneg _)) (by positivity)
        _ = (3 / 4 : ℝ) * (M : ℝ) * Real.sin α ^ 2 := by ring
    have hrew : ∑ s : Fin z, (M_s s : ℝ) * (1 - ‖polyF x (ω s) α β γ‖ ^ 2) =
        ∑ s : Fin z, (M_s s : ℝ) * (Real.sin α ^ 2 + sθ ^ 2 * (Real.cos α * Real.sin β) ^ 2) +
        ∑ s : Fin z, (M_s s : ℝ) * (2 * cθ * sθ * (Real.cos α * Real.sin β) * Real.sin α *
          ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ)) -
        ∑ s : Fin z, (M_s s : ℝ) * (sθ ^ 2 * Real.sin α ^ 2 *
          ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [hterm s]; ring
    rw [hrew, hconst, hlin_t, add_zero]
    dsimp [Qp]
    have hs1 : (1 - (3 / 4 : ℝ)) * ((M : ℝ) * Real.sin α ^ 2) = (M : ℝ) / 4 * Real.sin α ^ 2 := by ring
    have hsub1 : (M : ℝ) / 4 * (sθ ^ 2 * (Real.cos α * Real.sin β) ^ 2) ≤
        (M : ℝ) * (sθ ^ 2 * (Real.cos α * Real.sin β) ^ 2) := by
      nlinarith only [hM_nn, mul_nonneg (sq_nonneg sθ) (sq_nonneg (Real.cos α * Real.sin β))]
    linarith only [hq_t, hs1, hsub1]
  have hsq : (∏ s : Fin z, ‖polyF x (ω s) α β γ‖ ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0))) ^ 2 ≤
      (Real.exp (-(M : ℝ) / 16 * Qp)) ^ 2 := by
    rw [← Finset.prod_pow]
    calc ∏ s, (‖polyF x (ω s) α β γ‖ ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0))) ^ 2
        = ∏ s, (‖polyF x (ω s) α β γ‖ ^ 2) ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) :=
            Finset.prod_congr rfl fun _ _ => by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ∏ s : Fin z, Real.exp (-((M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0) : ℕ) : ℝ) *
            (1 - ‖polyF x (ω s) α β γ‖ ^ 2)) := by
            have hpt : ∀ s : Fin z,
                (‖polyF x (ω s) α β γ‖ ^ 2) ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) ≤
                Real.exp (-((M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0) : ℕ) : ℝ) *
                  (1 - ‖polyF x (ω s) α β γ‖ ^ 2)) := fun s => by
              have h1 := pow_le_pow_left₀ (sq_nonneg _)
                (show ‖polyF x (ω s) α β γ‖ ^ 2 ≤ Real.exp (-(1 - ‖polyF x (ω s) α β γ‖ ^ 2)) by
                  linarith [Real.add_one_le_exp (-(1 - ‖polyF x (ω s) α β γ‖ ^ 2))])
                (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0))
              exact h1.trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
            exact Finset.induction_on (Finset.univ : Finset (Fin z)) (by simp) fun a s ha ih => by
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hpt a) ih (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
      _ = Real.exp (-∑ s, ((M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0) : ℕ) : ℝ) *
            (1 - ‖polyF x (ω s) α β γ‖ ^ 2)) := by
            rw [← Real.exp_sum, ← Finset.sum_neg_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Real.exp (-(M : ℝ) / 8 * Qp) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : (1 / 2 : ℝ) * ∑ s : Fin z, (M_s s : ℝ) * (1 - ‖polyF x (ω s) α β γ‖ ^ 2) ≤
                ∑ s : Fin z, ((M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0) : ℕ) : ℝ) *
                  (1 - ‖polyF x (ω s) α β γ‖ ^ 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
              have hle1 := polyF_norm_le_one x hx0 hx1 (ω s) (hω_n s) α β γ
              have hnn : 0 ≤ 1 - ‖polyF x (ω s) α β γ‖ ^ 2 := by
                have hsq1 : ‖polyF x (ω s) α β γ‖ ^ 2 ≤ 1 := by
                  have := mul_le_mul hle1 hle1 (norm_nonneg _) zero_le_one
                  simpa only [← sq, one_mul, one_pow] using this
                linarith only [hsq1]
              have hhalf : (1 / 2 : ℝ) * (M_s s : ℝ) ≤
                  ((M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0) : ℕ) : ℝ) := by
                have := hM_sub s; linarith only [this]
              simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hhalf hnn
            linarith only [h1, hdef_sum]
      _ = (Real.exp (-(M : ℝ) / 16 * Qp)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  nlinarith only [hsq, Finset.prod_nonneg (s := Finset.univ)
    (f := fun s : Fin z => ‖polyF x (ω s) α β γ‖ ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)))
    fun s _ => pow_nonneg (norm_nonneg _) _, Real.exp_pos (-(M : ℝ) / 16 * Qp)]

private lemma re_mul_exp_I_ge_half {r Φ : ℝ} (hr : 0 ≤ r) (hΦ : |Φ| ≤ Real.pi / 3) :
    (1 / 2 : ℝ) * r ≤ ((r : ℂ) * Complex.exp (Complex.I * (Φ : ℂ))).re := by
  rw [show Complex.I * (Φ : ℂ) = (Φ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul, sub_zero]
  have hpi_le : Real.pi / 3 ≤ Real.pi := by linarith only [Real.pi_pos]
  have hcos : (1 / 2 : ℝ) ≤ Real.cos Φ := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg Φ) hpi_le hΦ
    rw [Real.cos_abs, Real.cos_pi_div_three] at h; exact h
  nlinarith only [hcos, hr]

/-- On the small-quadratic ball `Bset`, `Re g ≥ ‖g‖ / 2` and `‖hdel s1 s2‖ ≤ 8 Re g`. -/
private lemma poly_hopf_B_bound {z : ℕ} (hz : 1600 ≤ z)
    (M_s : Fin z → ℕ) (hM_pos : ∀ s, 4 ≤ M_s s)
    (ω : Fin z → ℂ) (hω_n : ∀ s, ‖ω s‖ = 1)
    (w_sum0 : ∑ s, (M_s s : ℂ) * ω s = 0)
    {k M : ℕ} {x c0 δB : ℝ}
    (hM_def : M = ∑ r, M_s r) (hM_nn : (0 : ℝ) < M)
    (hc0 : 0 < c0) (hc0_le1 : c0 ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hk_eq : (k : ℝ) = (M : ℝ) * (1 - 2 * x))
    (hM_big : (10 ^ 24 : ℝ) / c0 ^ 12 ≤ (M : ℝ))
    (hδB_pos : 0 < δB) (hδB_le : δB ≤ 1920 * (M : ℝ) ^ (-(11 : ℝ) / 12))
    (hδB_c0 : δB / c0 ≤ 1 / 8)
    (hsθ_lo : 2 * c0 ≤ (2 * Real.sqrt (x * (1 - x))) ^ 2)
    (hsθ_pos : 0 < 2 * Real.sqrt (x * (1 - x)))
    (hsθ_le1 : 2 * Real.sqrt (x * (1 - x)) ≤ 1)
    (α β γ : ℝ)
    (hq : (α, β, γ) ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)))
    (hQ : (2 * Real.sqrt (x * (1 - x))) ^ 2 * (Real.cos α * Real.sin β) ^ 2 + Real.sin α ^ 2 ≤ δB) :
    let g := (star (su2 α β γ 0 0)) ^ k * ∏ s : Fin z, (polyF x (ω s) α β γ) ^ M_s s
    (1 / 2 : ℝ) * ‖g‖ ≤ g.re ∧
    ∀ s1 s2 : Fin z,
      ‖(star (su2 α β γ 0 0)) ^ k *
        ∏ s : Fin z, (polyF x (ω s) α β γ) ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0))‖ ≤
      8 * g.re := by
  intro g
  set cθ : ℝ := 1 - 2 * x
  set sθ : ℝ := 2 * Real.sqrt (x * (1 - x))
  have hcθ0 : 0 ≤ cθ := by
    by_contra hneg; push Not at hneg
    have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith only [hk_eq, hkn, hM_nn, hneg]
  have hcθ1 : cθ ≤ 1 := by dsimp [cθ]; linarith only [hx0]
  set r : ℝ := Real.sin α
  set x0 : ℝ := Real.cos α * Real.cos β
  set x3 : ℝ := Real.cos α * Real.sin β
  have hr_nn : 0 ≤ r := Real.sin_nonneg_of_nonneg_of_le_pi hq.1.1.le (by linarith [hq.1.2, Real.pi_pos])
  have hx0_nn : 0 ≤ x0 := mul_nonneg
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hq.1.1, Real.pi_pos], hq.1.2⟩)
    (Real.cos_nonneg_of_mem_Icc ⟨hq.2.1.1.le, hq.2.1.2⟩)
  have hr_sq : r ^ 2 ≤ δB := by
    have hQ' : sθ ^ 2 * x3 ^ 2 + r ^ 2 ≤ δB := hQ
    linarith [mul_nonneg (sq_nonneg sθ) (sq_nonneg x3)]
  have hx3_sq : x3 ^ 2 ≤ δB / (2 * c0) := by
    have hQ' : sθ ^ 2 * x3 ^ 2 + r ^ 2 ≤ δB := hQ
    have : sθ ^ 2 * x3 ^ 2 ≤ δB := by linarith [sq_nonneg r]
    rw [le_div_iff₀ (by positivity)]; nlinarith [hsθ_lo, sq_nonneg x3]
  have hx0_ge : 1 / 2 ≤ x0 := by
    have hsum : x0 ^ 2 + x3 ^ 2 + r ^ 2 = 1 := by
      dsimp [x0, x3, r]; linear_combination (Real.cos α ^ 2) * Real.cos_sq_add_sin_sq β + Real.cos_sq_add_sin_sq α
    have : x3 ^ 2 + r ^ 2 ≤ 2 * (δB / c0) := by
      have h1 : δB ≤ δB / c0 := (le_div_iff₀ hc0).mpr (by nlinarith [hc0_le1, hδB_pos])
      have h2 : δB / (2 * c0) ≤ δB / c0 := div_le_div_of_nonneg_left hδB_pos.le hc0 (by linarith)
      linarith only [hx3_sq, hr_sq, h1, h2]
    nlinarith only [hδB_c0, hsum, hx0_nn, this]
  have hx0_pos : 0 < x0 := by linarith
  -- Exact polar phase sum `Φ = -k arctan(x3/x0) + ∑ M_s arctan(y_s/x0)`.
  let ys : Fin z → ℝ := fun s => cθ * x3 - sθ * r * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ)
  have hf_pol : ∀ s, polyF x (ω s) α β γ =
      (‖polyF x (ω s) α β γ‖ : ℂ) * Complex.exp (Complex.I * (Real.arctan (ys s / x0) : ℂ)) := fun s => by
    have heq_f : polyF x (ω s) α β γ = (x0 : ℂ) + (ys s : ℂ) * Complex.I := by
      rw [polyF_eq x hx0 hx1 (ω s) (hω_n s)]
      dsimp only [ys, cθ, sθ, x0, x3, r]; push_cast; ring
    have hc := complex_eq_norm_mul_exp_arctan x0 (ys s) hx0_pos
    rw [mul_comm Complex.I (ys s : ℂ)] at hc
    rw [heq_f, hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have ha_pol : starRingEnd ℂ (su2 α β γ 0 0) =
      (‖starRingEnd ℂ (su2 α β γ 0 0)‖ : ℂ) * Complex.exp (Complex.I * (-(Real.arctan (x3 / x0)) : ℂ)) := by
    have ha_eq : starRingEnd ℂ (su2 α β γ 0 0) = (x0 : ℂ) + ((-x3 : ℝ) : ℂ) * Complex.I := by
      unfold su2; dsimp only [Matrix.of_apply, Matrix.cons_val_zero]
      rw [map_mul, Complex.conj_ofReal,
        show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      dsimp only [x0, x3]; push_cast; ring
    have hc := complex_eq_norm_mul_exp_arctan x0 (-x3) hx0_pos
    rw [mul_comm Complex.I ((-x3 : ℝ) : ℂ)] at hc
    rw [ha_eq, hc, neg_div, Real.arctan_neg,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp_I_mul_ofReal, mul_one, Complex.ofReal_neg]
  let Φ : ℝ := -(k : ℝ) * Real.arctan (x3 / x0) + ∑ s : Fin z, (M_s s : ℝ) * Real.arctan (ys s / x0)
  have hg_pol : g = (‖g‖ : ℂ) * Complex.exp (Complex.I * (Φ : ℂ)) := by
    dsimp [g]; rw [ha_pol, mul_pow, ← Complex.exp_nat_mul]
    have hp : ∏ s : Fin z, polyF x (ω s) α β γ ^ M_s s =
        ((∏ s, ‖polyF x (ω s) α β γ‖ ^ M_s s : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((∑ s, (M_s s : ℝ) * Real.arctan (ys s / x0) : ℝ) : ℂ)) := by
      conv_lhs => arg 2; ext s; rw [hf_pol s, mul_pow, ← Complex.exp_nat_mul]
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]; push_cast; congr 2
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hr_eq : (‖starRingEnd ℂ (su2 α β γ 0 0)‖ : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (-(Real.arctan (x3 / x0)) : ℂ))) *
          (((∏ s, ‖polyF x (ω s) α β γ‖ ^ M_s s : ℝ) : ℂ) * Complex.exp (Complex.I * ((∑ s, (M_s s : ℝ) * Real.arctan (ys s / x0) : ℝ) : ℂ))) =
        ((‖starRingEnd ℂ (su2 α β γ 0 0)‖ ^ k * ∏ s, ‖polyF x (ω s) α β γ‖ ^ M_s s : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Φ : ℂ)) := by
      rw [show (‖starRingEnd ℂ (su2 α β γ 0 0)‖ : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (-(Real.arctan (x3 / x0)) : ℂ))) *
            (((∏ s, ‖polyF x (ω s) α β γ‖ ^ M_s s : ℝ) : ℂ) * Complex.exp (Complex.I * ((∑ s, (M_s s : ℝ) * Real.arctan (ys s / x0) : ℝ) : ℂ))) =
          ((‖starRingEnd ℂ (su2 α β γ 0 0)‖ ^ k * ∏ s, ‖polyF x (ω s) α β γ‖ ^ M_s s : ℝ) : ℂ) *
          (Complex.exp ((k : ℂ) * (Complex.I * (-(Real.arctan (x3 / x0)) : ℂ))) *
           Complex.exp (Complex.I * ((∑ s, (M_s s : ℝ) * Real.arctan (ys s / x0) : ℝ) : ℂ))) by push_cast; ring,
        ← Complex.exp_add]; congr 2; dsimp [Φ]; push_cast; ring
    rw [hp, hr_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
        (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)),
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hlin_zero : -(k : ℝ) * (x3 / x0) + ∑ s : Fin z, (M_s s : ℝ) * (ys s / x0) = 0 := by
    have hre0 : ∑ s, (M_s s : ℝ) * (ω s).re = 0 := by have := congrArg Complex.re w_sum0; simp [Complex.re_sum] at this; exact this
    have him0 : ∑ s, (M_s s : ℝ) * (ω s).im = 0 := by have := congrArg Complex.im w_sum0; simp [Complex.im_sum] at this; exact this
    have h1 : ∑ s : Fin z, (M_s s : ℝ) * (ys s / x0) = (M : ℝ) * cθ * (x3 / x0) := by
      have h1_rw : ∀ s : Fin z, (M_s s : ℝ) * (ys s / x0) =
          (M_s s : ℝ) * (cθ * x3 / x0) - (M_s s : ℝ) * (sθ * r * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) / x0) :=
        fun s => by dsimp [ys]; ring
      simp_rw [h1_rw, Finset.sum_sub_distrib]
      have ha : ∑ s : Fin z, (M_s s : ℝ) * (cθ * x3 / x0) = (M : ℝ) * cθ * (x3 / x0) := by
        rw [← Finset.sum_mul, show ∑ s, (M_s s : ℝ) = M by rw [hM_def]; push_cast; rfl]; ring
      have hb : ∑ s : Fin z, (M_s s : ℝ) * (sθ * r * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) / x0) = 0 := by
        calc _ = (sθ * r / x0) * (Real.cos γ * (∑ s, (M_s s : ℝ) * (ω s).im) - Real.sin γ * (∑ s, (M_s s : ℝ) * (ω s).re)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [him0, hre0]; ring
      rw [ha, hb, sub_zero]
    rw [h1, hk_eq]; dsimp [cθ]; ring
  have hΦ_le : |Φ| ≤ Real.pi / 3 := by
    have hΦ_rw : Φ = -(k : ℝ) * (Real.arctan (x3 / x0) - x3 / x0) +
        ∑ s : Fin z, (M_s s : ℝ) * (Real.arctan (ys s / x0) - ys s / x0) := by
      dsimp [Φ]; rw [← sub_zero (-(k : ℝ) * _ + _), ← hlin_zero]
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    have hu_bd : ∀ s, |ys s / x0| ≤ 4 * Real.sqrt (δB / c0) := fun s => by
      have hcs : |(ω s).im * Real.cos γ - (ω s).re * Real.sin γ| ≤ 1 := by
        have h1 : (ω s).re ^ 2 + (ω s).im ^ 2 = 1 := by
          have := congrArg (· ^ 2) (hω_n s); rwa [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
        have hsq := sq_nonneg ((ω s).re * Real.cos γ + (ω s).im * Real.sin γ)
        have hcs_sq : ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) ^ 2 ≤ 1 := by
          have heq : ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ) ^ 2 +
              ((ω s).re * Real.cos γ + (ω s).im * Real.sin γ) ^ 2 =
              ((ω s).re ^ 2 + (ω s).im ^ 2) * (Real.cos γ ^ 2 + Real.sin γ ^ 2) := by ring
          rw [h1, Real.cos_sq_add_sin_sq, mul_one] at heq; linarith only [heq, hsq]
        nlinarith only [hcs_sq, sq_abs ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ),
          abs_nonneg ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ)]
      have hys : |ys s| ≤ |x3| + r := by
        dsimp [ys]; refine (abs_sub _ _).trans ?_
        have h1 : |cθ * x3| ≤ |x3| := by rw [abs_mul, abs_of_nonneg hcθ0]; nlinarith only [hcθ1, abs_nonneg x3]
        have h2 : |sθ * r * ((ω s).im * Real.cos γ - (ω s).re * Real.sin γ)| ≤ r := by
          rw [abs_mul, abs_mul, abs_of_pos hsθ_pos, abs_of_nonneg hr_nn]
          calc _ ≤ (1 * r) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hsθ_le1 hr_nn) hcs (abs_nonneg _) (by linarith only [hr_nn])
            _ = r := by ring
        linarith only [h1, h2]
      have hx3_bd : |x3| ≤ Real.sqrt (δB / c0) := by
        have : |x3| ^ 2 ≤ δB / c0 := by rw [sq_abs]; exact hx3_sq.trans (div_le_div_of_nonneg_left hδB_pos.le hc0 (by linarith only [hc0]))
        exact (Real.sqrt_sq (abs_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt this)
      have hr_bd : r ≤ Real.sqrt (δB / c0) := by
        have : r ^ 2 ≤ δB / c0 := hr_sq.trans ((le_div_iff₀ hc0).mpr (by nlinarith only [hc0_le1, hδB_pos]))
        exact (Real.sqrt_sq hr_nn).symm.le.trans (Real.sqrt_le_sqrt this)
      rw [abs_div, abs_of_pos hx0_pos, div_le_iff₀ hx0_pos]
      nlinarith only [hys, hx3_bd, hr_bd, hx0_ge, Real.sqrt_nonneg (δB / c0)]
    have huk_bd : |x3 / x0| ≤ 4 * Real.sqrt (δB / c0) := by
      have hx3_bd : |x3| ≤ Real.sqrt (δB / c0) := by
        have : |x3| ^ 2 ≤ δB / c0 := by rw [sq_abs]; exact hx3_sq.trans (div_le_div_of_nonneg_left hδB_pos.le hc0 (by linarith only [hc0]))
        exact (Real.sqrt_sq (abs_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt this)
      rw [abs_div, abs_of_pos hx0_pos, div_le_iff₀ hx0_pos]
      nlinarith only [hx3_bd, hx0_ge, Real.sqrt_nonneg (δB / c0)]
    have hcub_bd : (M : ℝ) * (4 * Real.sqrt (δB / c0)) ^ 3 ≤ 1 := by
      have hM38 : (10 ^ 9 : ℝ) / c0 ^ ((9 : ℝ) / 2) ≤ (M : ℝ) ^ ((3 : ℝ) / 8) := by
        have h1 := Real.rpow_le_rpow (by positivity) hM_big (by norm_num : (0 : ℝ) ≤ 3 / 8)
        rw [Real.div_rpow (by positivity) (by positivity),
          show (10 ^ 24 : ℝ) ^ ((3 : ℝ) / 8) = 10 ^ 9 by
            rw [show (10 ^ 24 : ℝ) = (10 : ℝ) ^ (24 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num,
          show (c0 ^ 12) ^ ((3 : ℝ) / 8) = c0 ^ ((9 : ℝ) / 2) by
            rw [← Real.rpow_natCast c0 12, ← Real.rpow_mul hc0.le]; norm_num] at h1
        exact h1
      have hpow_d : (Real.sqrt (δB / c0)) ^ 3 ≤ (1920 : ℝ) ^ ((3 : ℝ) / 2) * (M : ℝ) ^ (-(11 : ℝ) / 8) / c0 ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 by push_cast; norm_num]
        calc (δB / c0) ^ ((3 : ℝ) / 2)
            ≤ (1920 * (M : ℝ) ^ (-(11 : ℝ) / 12) / c0) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hδB_le hc0.le) (by norm_num)
          _ = (1920 * (M : ℝ) ^ (-(11 : ℝ) / 12)) ^ ((3 : ℝ) / 2) / c0 ^ ((3 : ℝ) / 2) :=
              Real.div_rpow (by positivity) hc0.le _
          _ = 1920 ^ ((3 : ℝ) / 2) * ((M : ℝ) ^ (-(11 : ℝ) / 12)) ^ ((3 : ℝ) / 2) / c0 ^ ((3 : ℝ) / 2) := by
              rw [Real.mul_rpow (by norm_num) (by positivity)]
          _ = 1920 ^ ((3 : ℝ) / 2) * (M : ℝ) ^ (-(11 : ℝ) / 8) / c0 ^ ((3 : ℝ) / 2) := by
              rw [← Real.rpow_mul hM_nn.le, show (-(11 : ℝ) / 12) * (3 / 2) = -(11 : ℝ) / 8 by norm_num]
      have hM_comb : (M : ℝ) * (M : ℝ) ^ (-(11 : ℝ) / 8) = ((M : ℝ) ^ ((3 : ℝ) / 8))⁻¹ := by
        conv_lhs => enter [1]; rw [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_add hM_nn, show (1 : ℝ) + -(11 : ℝ) / 8 = -((3 : ℝ) / 8) by norm_num, Real.rpow_neg hM_nn.le]
      have h1920 : (1920 : ℝ) ^ ((3 : ℝ) / 2) ≤ 10 ^ 5 := by
        have : (1920 : ℝ) ^ 3 ≤ (10 ^ 5 : ℝ) ^ 2 := by norm_num
        have hsq := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast 1920 3, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (10 ^ 5 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at hsq
        norm_num at hsq ⊢; exact hsq
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 10 ^ 9 / c0 ^ ((9 : ℝ) / 2)) hM38
      rw [inv_div] at hinv
      have hc3 : c0 ^ ((9 : ℝ) / 2) / c0 ^ ((3 : ℝ) / 2) ≤ 1 := by
        rw [← Real.rpow_sub hc0, show (9 : ℝ) / 2 - 3 / 2 = (3 : ℝ) by norm_num]
        exact Real.rpow_le_one hc0.le hc0_le1 (by norm_num)
      calc (M : ℝ) * (4 * Real.sqrt (δB / c0)) ^ 3
          = 64 * (M : ℝ) * (Real.sqrt (δB / c0)) ^ 3 := by ring
        _ ≤ 64 * (M : ℝ) * ((1920 : ℝ) ^ ((3 : ℝ) / 2) * (M : ℝ) ^ (-(11 : ℝ) / 8) / c0 ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hpow_d (by positivity)
        _ = 64 * (1920 : ℝ) ^ ((3 : ℝ) / 2) * ((M : ℝ) * (M : ℝ) ^ (-(11 : ℝ) / 8)) / c0 ^ ((3 : ℝ) / 2) := by ring
        _ = 64 * (1920 : ℝ) ^ ((3 : ℝ) / 2) * ((M : ℝ) ^ ((3 : ℝ) / 8))⁻¹ / c0 ^ ((3 : ℝ) / 2) := by rw [hM_comb]
        _ ≤ 64 * 10 ^ 5 * (c0 ^ ((9 : ℝ) / 2) / 10 ^ 9) / c0 ^ ((3 : ℝ) / 2) := by
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left h1920 (by norm_num : (0 : ℝ) ≤ 64)) hinv
              (by positivity) (by positivity)
            exact div_le_div_of_nonneg_right h1 (by positivity)
        _ = (64 * 10 ^ 5 / 10 ^ 9) * (c0 ^ ((9 : ℝ) / 2) / c0 ^ ((3 : ℝ) / 2)) := by ring
        _ ≤ 1 * 1 := mul_le_mul (by norm_num) hc3 (by positivity) zero_le_one
        _ = 1 := one_mul _
    have hk_le_M : (k : ℝ) ≤ M := by rw [hk_eq]; nlinarith only [hcθ1, hM_nn]
    rw [hΦ_rw]; refine (abs_add_le _ _).trans ?_
    have h1 : |-(k : ℝ) * (Real.arctan (x3 / x0) - x3 / x0)| ≤ (M : ℝ) * (4 * Real.sqrt (δB / c0)) ^ 3 / 3 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      calc _ ≤ (M : ℝ) * (|x3 / x0| ^ 3 / 3) := mul_le_mul hk_le_M (abs_arctan_sub_self_le _) (abs_nonneg _) hM_nn.le
        _ ≤ (M : ℝ) * ((4 * Real.sqrt (δB / c0)) ^ 3 / 3) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) huk_bd 3) (by norm_num)) hM_nn.le
        _ = _ := by ring
    have h2 : |∑ s : Fin z, (M_s s : ℝ) * (Real.arctan (ys s / x0) - ys s / x0)| ≤
        (M : ℝ) * (4 * Real.sqrt (δB / c0)) ^ 3 / 3 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ s : Fin z, (M_s s : ℝ) * ((4 * Real.sqrt (δB / c0)) ^ 3 / 3) :=
            Finset.sum_le_sum fun s _ => by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left ((abs_arctan_sub_self_le _).trans
                (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hu_bd s) 3) (by norm_num)))
                (Nat.cast_nonneg _)
        _ = _ := by rw [← Finset.sum_mul, show ∑ s, (M_s s : ℝ) = M by rw [hM_def]; push_cast; rfl]; ring
    have hpi3 : (2 / 3 : ℝ) ≤ Real.pi / 3 := by linarith only [Real.pi_gt_three]
    linarith only [h1, h2, hcub_bd, hpi3]
  have hg_re : (1 / 2 : ℝ) * ‖g‖ ≤ g.re := by
    conv_rhs => rw [hg_pol]
    exact re_mul_exp_I_ge_half (norm_nonneg g) hΦ_le
  refine ⟨hg_re, fun s1 s2 => ?_⟩
  have hf_ge : ∀ s, 1 / 2 ≤ ‖polyF x (ω s) α β γ‖ := fun s => by
    have : x0 ^ 2 ≤ ‖polyF x (ω s) α β γ‖ ^ 2 := by rw [polyF_norm_sq x hx0 hx1 (ω s) (hω_n s)]; linarith only [sq_nonneg (ys s)]
    nlinarith only [this, norm_nonneg (polyF x (ω s) α β γ), hx0_ge]
  set hd := (star (su2 α β γ 0 0)) ^ k * ∏ s : Fin z, (polyF x (ω s) α β γ) ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0))
  have hh_le : ‖hd‖ ≤ 4 * ‖g‖ := by
    have hrat : ‖g‖ = ‖hd‖ *
        (‖polyF x (ω s1) α β γ‖ * ‖polyF x (ω s2) α β γ‖) := by
      dsimp [g, hd]; rw [norm_mul, norm_mul, norm_prod, norm_prod]
      have hps : ∏ s : Fin z, ‖polyF x (ω s) α β γ ^ M_s s‖ =
          (∏ s : Fin z, ‖polyF x (ω s) α β γ ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0))‖) *
          (‖polyF x (ω s1) α β γ‖ * ‖polyF x (ω s2) α β γ‖) := by
        simp_rw [norm_pow]
        have h1 : ∏ s : Fin z, ‖polyF x (ω s) α β γ‖ ^ M_s s =
            ∏ s : Fin z, (‖polyF x (ω s) α β γ‖ ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) *
              ‖polyF x (ω s) α β γ‖ ^ ((if s = s1 then 1 else 0) + (if s = s2 then 1 else 0))) :=
          Finset.prod_congr rfl fun s _ => by rw [← pow_add]; congr 1; have := hM_pos s; split_ifs <;> omega
        rw [h1, Finset.prod_mul_distrib]; congr 1
        simp_rw [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      rw [hps]; ring
    have hp_ge : (1 / 4 : ℝ) ≤ ‖polyF x (ω s1) α β γ‖ * ‖polyF x (ω s2) α β γ‖ := by
      nlinarith only [hf_ge s1, hf_ge s2]
    nlinarith [hrat, hp_ge, norm_nonneg (hd)]
  linarith only [hh_le, hg_re]

private lemma poly_hopf_combine {z M : ℕ}
    (hM_nn : (0 : ℝ) < M) (hM_ge_24 : (10 ^ 24 : ℝ) ≤ M)
    (g : ℝ → ℝ → ℝ → ℂ) (hdel : Fin z → Fin z → ℝ → ℝ → ℝ → ℂ)
    (hg_cont : Continuous fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2)
    (hh_cont : ∀ s1 s2, Continuous fun q : ℝ × ℝ × ℝ => hdel s1 s2 q.1 q.2.1 q.2.2)
    (hg_shift : ∀ α β γ, g α (β + Real.pi) (γ + Real.pi) = g α β γ)
    (hg_perβ : ∀ α β γ, g α (β + 2 * Real.pi) γ = g α β γ)
    (hg_perγ : ∀ α β γ, g α β (γ + 2 * Real.pi) = g α β γ)
    (hh_shift : ∀ s1 s2 α β γ, hdel s1 s2 α (β + Real.pi) (γ + Real.pi) = hdel s1 s2 α β γ)
    (hh_perβ : ∀ s1 s2 α β γ, hdel s1 s2 α (β + 2 * Real.pi) γ = hdel s1 s2 α β γ)
    (hh_perγ : ∀ s1 s2 α β γ, hdel s1 s2 α β (γ + 2 * Real.pi) = hdel s1 s2 α β γ)
    (Bset Sin : Set (ℝ × ℝ × ℝ)) (aM tM : ℝ)
    (hBmeas : MeasurableSet Bset) (hSin_meas : MeasurableSet Sin)
    (hSin_eq : Sin = Set.Ioc 0 aM ×ˢ Set.Ioc (-aM) aM ×ˢ Set.Ioc 0 (2 * Real.pi))
    (htM_pos : 0 < tM) (htM_le : tM ≤ 1 / 2) (haM_eq : aM = Real.arcsin tM)
    (haM_pos : 0 < aM) (haM_le : aM ≤ Real.pi / 2) (haM_ge : tM ≤ aM)
    (htM_def : tM = 1 / (2 * Real.sqrt M))
    (hSin_sub : Sin ⊆ Bset)
    (hSin_lb : ∀ q ∈ Sin, (1 / 6 : ℝ) ≤ (g q.1 q.2.1 q.2.2).re)
    (hB_bound : ∀ q ∈ Set.Ioc 0 (Real.pi / 2) ×ˢ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc 0 (2 * Real.pi),
      q ∈ Bset →
      (1 / 2 : ℝ) * ‖g q.1 q.2.1 q.2.2‖ ≤ (g q.1 q.2.1 q.2.2).re ∧
      ∀ s1 s2 : Fin z, ‖hdel s1 s2 q.1 q.2.1 q.2.2‖ ≤ 8 * (g q.1 q.2.1 q.2.2).re)
    (htail_g : ∫ q in Bsetᶜ, Real.sin (2 * q.1) * ‖g q.1 q.2.1 q.2.2‖ ∂lgvol3 ≤ (M : ℝ) ^ (-(10 : ℝ)) / lgμ)
    (htail_h : ∀ s1 s2 : Fin z,
      ∫ q in Bsetᶜ, Real.sin (2 * q.1) * ‖hdel s1 s2 q.1 q.2.1 q.2.2‖ ∂lgvol3 ≤ (M : ℝ) ^ (-(10 : ℝ)) / lgμ) :
    1 / (200 * (M : ℝ) * Real.sqrt M) ≤ (hopfInt g).re ∧
    ∀ s1 s2 : Fin z, ‖hopfInt (hdel s1 s2)‖ ≤ 10 * (hopfInt g).re := by
  let dom : Set (ℝ × ℝ × ℝ) := Set.Ioc 0 (Real.pi / 2) ×ˢ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc 0 (2 * Real.pi)
  have hsub : Sin ⊆ dom := fun ⟨α, β, γ⟩ hq => by
    rw [hSin_eq] at hq
    exact ⟨⟨hq.1.1, hq.1.2.trans haM_le⟩, ⟨⟨by linarith only [hq.2.1.1, haM_le], hq.2.1.2.trans haM_le⟩, hq.2.2⟩⟩
  have hSin_vol : Real.pi / (2 * (M : ℝ) * Real.sqrt M) ≤ ∫ q in Sin, Real.sin (2 * q.1) ∂lgvol3 := by
    have hres : lgvol3.restrict Sin =
        (MeasureTheory.volume.restrict (Set.Ioc 0 aM)).prod
        ((MeasureTheory.volume.restrict (Set.Ioc (-aM) aM)).prod
         (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict,
        MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict,
        MeasureTheory.Measure.restrict_restrict hSin_meas, Set.inter_eq_left.mpr hsub, hSin_eq]
    rw [hres]
    have hint : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1))
        ((MeasureTheory.volume.restrict (Set.Ioc 0 aM)).prod
         ((MeasureTheory.volume.restrict (Set.Ioc (-aM) aM)).prod
          (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))))) := by
      rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
      exact (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) |>.mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
    rw [MeasureTheory.integral_prod _ hint]
    have hc : ∀ α : ℝ, ∫ _p : ℝ × ℝ, Real.sin (2 * α)
          ∂((MeasureTheory.volume.restrict (Set.Ioc (-aM) aM)).prod
            (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))) =
        Real.sin (2 * α) * ((2 * aM) * (2 * Real.pi)) := fun α => by
      rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        show (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,
        MeasureTheory.Measure.prod_prod,
        MeasureTheory.Measure.restrict_apply_univ, MeasureTheory.Measure.restrict_apply_univ,
        Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith only [haM_pos]),
        ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]; ring
    simp_rw [hc, MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le haM_pos.le]
    have hs_val : ∫ α in (0 : ℝ)..aM, Real.sin (2 * α) = tM ^ 2 := by
      have hd : ∀ α ∈ Set.uIcc (0 : ℝ) aM, HasDerivAt (fun x => -Real.cos (2 * x) / 2) (Real.sin (2 * α)) α :=
        fun α _ => (((Real.hasDerivAt_cos (2 * α)).comp α ((hasDerivAt_id α).const_mul 2)).neg.div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have hcos : Real.cos (2 * aM) = 1 - 2 * Real.sin aM ^ 2 := by
        have hc := Real.cos_two_mul aM; have hp := Real.sin_sq_add_cos_sq aM; linarith only [hc, hp]
      rw [hcos, haM_eq, Real.sin_arcsin (by linarith only [htM_pos]) (by linarith only [htM_le])]; simp; ring
    rw [hs_val]
    have hcalc : tM ^ 2 * (2 * tM) * (2 * Real.pi) ≤ tM ^ 2 * ((2 * aM) * (2 * Real.pi)) :=
      calc tM ^ 2 * (2 * tM) * (2 * Real.pi) = (4 * Real.pi * tM ^ 2) * tM := by ring
        _ ≤ (4 * Real.pi * tM ^ 2) * aM := mul_le_mul_of_nonneg_left haM_ge (by positivity)
        _ = tM ^ 2 * ((2 * aM) * (2 * Real.pi)) := by ring
    have ht3 : tM ^ 2 * (2 * tM) * (2 * Real.pi) = Real.pi / (2 * (M : ℝ) * Real.sqrt M) := by
      rw [htM_def, div_pow, mul_pow, Real.sq_sqrt hM_nn.le]; field_simp
    linarith only [hcalc, ht3]
  have hae_dom : ∀ᵐ q ∂lgvol3, q ∈ dom := by
    unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have hint_g : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re) lgvol3 := by
    unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul (Complex.continuous_re.comp hg_cont)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  have hIB_lo : Real.pi / (12 * (M : ℝ) * Real.sqrt M) ≤ ∫ q in Bset, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3 := by
    have h1 : ∫ q in Sin, Real.sin (2 * q.1) * (1 / 6 : ℝ) ∂lgvol3 ≤
        ∫ q in Sin, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3 :=
      MeasureTheory.integral_mono_ae
        (by
          refine MeasureTheory.Integrable.mono_measure ?_ MeasureTheory.Measure.restrict_le_self
          unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
          exact (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul continuous_const).continuousOn.integrableOn_compact
            (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)))
        (hint_g.mono_measure MeasureTheory.Measure.restrict_le_self)
        (by filter_upwards [MeasureTheory.ae_restrict_mem hSin_meas] with q hq
            exact mul_le_mul_of_nonneg_left (hSin_lb q hq) (lg_sin_nn q (hsub hq)))
    have h2 : ∫ q in Sin, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3 ≤
        ∫ q in Bset, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3 :=
      MeasureTheory.setIntegral_mono_set (hint_g.mono_measure MeasureTheory.Measure.restrict_le_self)
        (by filter_upwards [MeasureTheory.ae_restrict_of_ae hae_dom, MeasureTheory.ae_restrict_mem hBmeas] with q hd hq
            exact mul_nonneg (lg_sin_nn q hd) (le_trans (by positivity) (hB_bound q hd hq).1))
        (Filter.Eventually.of_forall hSin_sub)
    rw [MeasureTheory.integral_mul_const] at h1
    have := mul_le_mul_of_nonneg_right hSin_vol (by norm_num : (0 : ℝ) ≤ 1 / 6)
    linarith only [h1, h2, this, show Real.pi / (2 * (M : ℝ) * Real.sqrt M) * (1 / 6) = Real.pi / (12 * (M : ℝ) * Real.sqrt M) by ring]
  have hIg_eq : (hopfInt g).re = lgμ * (∫ q in Bset, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3 +
      ∫ q in Bsetᶜ, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3) := by
    rw [hopfInt_eq_lgvol3 g hg_cont hg_shift hg_perβ hg_perγ,
      ← MeasureTheory.integral_add_compl hBmeas hint_g]
  have htail_ga : |∫ q in Bsetᶜ, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3| ≤ (M : ℝ) ^ (-(10 : ℝ)) / lgμ := by
    calc _ ≤ ∫ q in Bsetᶜ, ‖Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re‖ ∂lgvol3 := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ q in Bsetᶜ, Real.sin (2 * q.1) * ‖g q.1 q.2.1 q.2.2‖ ∂lgvol3 :=
          MeasureTheory.integral_mono_ae
            (hint_g.norm.mono_measure MeasureTheory.Measure.restrict_le_self)
            (by
              refine MeasureTheory.Integrable.mono_measure ?_ MeasureTheory.Measure.restrict_le_self
              unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
              exact (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul hg_cont.norm).continuousOn.integrableOn_compact
                (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
                (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)))
            (by filter_upwards [MeasureTheory.ae_restrict_of_ae hae_dom] with q hd
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lg_sin_nn q hd)]
                exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (lg_sin_nn q hd))
      _ ≤ _ := htail_g
  have hμ_pos : 0 < lgμ := by unfold lgμ; positivity
  have htail_tiny : (M : ℝ) ^ (-(10 : ℝ)) ≤ 1 / (2000 * (M : ℝ) * Real.sqrt M) := by
    have h1 : (M : ℝ) ^ (-(10 : ℝ)) = 1 / (M : ℝ) ^ 10 := by rw [Real.rpow_neg hM_nn.le, one_div]; norm_cast
    rw [h1, div_le_div_iff₀ (pow_pos hM_nn 10) (by positivity)]
    have hsq : Real.sqrt M ≤ M := by nlinarith only [Real.sq_sqrt hM_nn.le, Real.sqrt_nonneg M, hM_ge_24]
    have hM2 : 2000 * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 10 := by
      have h8 : (2000 : ℝ) ≤ (M : ℝ) ^ 8 :=
        (by linarith only [hM_ge_24] : (2000 : ℝ) ≤ M).trans (le_self_pow₀ (by linarith only [hM_ge_24]) (by norm_num))
      have := mul_le_mul_of_nonneg_right h8 (pow_nonneg hM_nn.le 2)
      linarith only [this, show (M : ℝ) ^ 8 * (M : ℝ) ^ 2 = (M : ℝ) ^ 10 by ring]
    nlinarith only [hsq, hM2, hM_nn]
  have hIg_lo : 1 / (200 * (M : ℝ) * Real.sqrt M) ≤ (hopfInt g).re := by
    rw [hIg_eq]
    have h1 := mul_le_mul_of_nonneg_left hIB_lo hμ_pos.le
    have h2 : -(M : ℝ) ^ (-(10 : ℝ)) ≤ lgμ * ∫ q in Bsetᶜ, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3 := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp htail_ga).1 hμ_pos.le
      rwa [mul_neg, mul_div_cancel₀ _ hμ_pos.ne'] at this
    have hMs : 0 < (M : ℝ) * Real.sqrt M := mul_pos hM_nn (Real.sqrt_pos.mpr hM_nn)
    have h3 : 1 / (96 * (M : ℝ) * Real.sqrt M) ≤ lgμ * (Real.pi / (12 * (M : ℝ) * Real.sqrt M)) := by
      unfold lgμ
      rw [show 2 / (4 * Real.pi ^ 2) * (Real.pi / (12 * (M : ℝ) * Real.sqrt M)) =
          1 / (24 * Real.pi * ((M : ℝ) * Real.sqrt M)) by field_simp [Real.pi_ne_zero]; ring,
        show 96 * (M : ℝ) * Real.sqrt M = 96 * ((M : ℝ) * Real.sqrt M) by ring]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos (mul_pos (by norm_num) Real.pi_pos) hMs)
        (by nlinarith only [Real.pi_lt_four, hMs])
    have h4 : 1 / (200 * (M : ℝ) * Real.sqrt M) ≤ 1 / (96 * (M : ℝ) * Real.sqrt M) - 1 / (2000 * (M : ℝ) * Real.sqrt M) := by
      have hmul := mul_le_mul_of_nonneg_right (by norm_num : (1 / 200 : ℝ) ≤ 1 / 96 - 1 / 2000) (div_nonneg zero_le_one hMs.le)
      linarith only [hmul, show (1 / 200 : ℝ) * (1 / ((M : ℝ) * Real.sqrt M)) = 1 / (200 * (M : ℝ) * Real.sqrt M) by ring,
        show (1 / 96 : ℝ) * (1 / ((M : ℝ) * Real.sqrt M)) = 1 / (96 * (M : ℝ) * Real.sqrt M) by ring,
        show (1 / 2000 : ℝ) * (1 / ((M : ℝ) * Real.sqrt M)) = 1 / (2000 * (M : ℝ) * Real.sqrt M) by ring]
    linarith only [h1, h2, h3, h4, htail_tiny]
  refine ⟨hIg_lo, fun s1 s2 => ?_⟩
  have hnorm_hopf : ‖hopfInt (hdel s1 s2)‖ ≤ lgμ * ∫ q, Real.sin (2 * q.1) * ‖hdel s1 s2 q.1 q.2.1 q.2.2‖ ∂lgvol3 := by
    have hfold : ∀ (θ : ℝ), (Complex.exp (Complex.I * (-θ : ℂ)) * hopfInt (hdel s1 s2)).re ≤
        lgμ * ∫ q, Real.sin (2 * q.1) * ‖hdel s1 s2 q.1 q.2.1 q.2.2‖ ∂lgvol3 := fun θ => by
      have hc_mul : Complex.exp (Complex.I * (-θ : ℂ)) * hopfInt (hdel s1 s2) =
          hopfInt (fun α β γ => Complex.exp (Complex.I * (-θ : ℂ)) * hdel s1 s2 α β γ) := by
        unfold hopfInt
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc]; congr 1
        rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro α _; dsimp only
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc]; congr 1
        rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro β _; dsimp only
        rw [← intervalIntegral.integral_const_mul]
      rw [hc_mul, hopfInt_eq_lgvol3 _ (continuous_const.mul (hh_cont s1 s2))
        (fun α β γ => by rw [hh_shift s1 s2]) (fun α β γ => by rw [hh_perβ s1 s2]) (fun α β γ => by rw [hh_perγ s1 s2])]
      refine mul_le_mul_of_nonneg_left (MeasureTheory.integral_mono_ae
        (by
          unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
          exact (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
            (Complex.continuous_re.comp (continuous_const.mul (hh_cont s1 s2)))).continuousOn.integrableOn_compact
            (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)))
        (by
          unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
          exact (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul (hh_cont s1 s2).norm).continuousOn.integrableOn_compact
            (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)))
        (by filter_upwards [hae_dom] with q hd
            refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans_eq ?_) (lg_sin_nn q hd)
            rw [norm_mul, show Complex.I * (-θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_exp_I_mul_ofReal, one_mul])) hμ_pos.le
    by_cases hz0 : hopfInt (hdel s1 s2) = 0
    · rw [hz0, norm_zero]; exact mul_nonneg hμ_pos.le (MeasureTheory.integral_nonneg_of_ae (by
        filter_upwards [hae_dom] with q hd; exact mul_nonneg (lg_sin_nn q hd) (norm_nonneg _)))
    · have h := hfold (Complex.arg (hopfInt (hdel s1 s2)))
      rwa [show Complex.exp (Complex.I * (-(Complex.arg (hopfInt (hdel s1 s2))) : ℂ)) * hopfInt (hdel s1 s2) =
          (‖hopfInt (hdel s1 s2)‖ : ℂ) by
            conv_lhs => enter [2]; rw [← Complex.norm_mul_exp_arg_mul_I (hopfInt (hdel s1 s2))]
            rw [show Complex.exp (Complex.I * (-(Complex.arg (hopfInt (hdel s1 s2))) : ℂ)) *
                  ((‖hopfInt (hdel s1 s2)‖ : ℂ) * Complex.exp ((Complex.arg (hopfInt (hdel s1 s2)) : ℂ) * Complex.I)) =
                (‖hopfInt (hdel s1 s2)‖ : ℂ) *
                  (Complex.exp (Complex.I * (-(Complex.arg (hopfInt (hdel s1 s2))) : ℂ)) *
                   Complex.exp ((Complex.arg (hopfInt (hdel s1 s2)) : ℂ) * Complex.I)) by ring,
              ← Complex.exp_add,
              show Complex.I * (-(Complex.arg (hopfInt (hdel s1 s2))) : ℂ) +
                  (Complex.arg (hopfInt (hdel s1 s2)) : ℂ) * Complex.I = 0 by ring,
              Complex.exp_zero, mul_one], Complex.ofReal_re] at h
  have hint_h : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * ‖hdel s1 s2 q.1 q.2.1 q.2.2‖) lgvol3 := by
    unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul (hh_cont s1 s2).norm).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  rw [← MeasureTheory.integral_add_compl hBmeas hint_h] at hnorm_hopf
  have hB_le : ∫ q in Bset, Real.sin (2 * q.1) * ‖hdel s1 s2 q.1 q.2.1 q.2.2‖ ∂lgvol3 ≤
      8 * ∫ q in Bset, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3 := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono_ae (hint_h.mono_measure MeasureTheory.Measure.restrict_le_self)
      ((hint_g.mono_measure MeasureTheory.Measure.restrict_le_self).const_mul 8)
      (by filter_upwards [MeasureTheory.ae_restrict_of_ae hae_dom, MeasureTheory.ae_restrict_mem hBmeas] with q hd hq
          have := mul_le_mul_of_nonneg_left ((hB_bound q hd hq).2 s1 s2) (lg_sin_nn q hd)
          linarith only [this])
  have hI0_lo : lgμ * ∫ q in Bset, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3 ≤
      (hopfInt g).re + (M : ℝ) ^ (-(10 : ℝ)) := by
    rw [hIg_eq]
    have := mul_le_mul_of_nonneg_left (abs_le.mp htail_ga).1 hμ_pos.le
    rw [mul_neg, mul_div_cancel₀ _ hμ_pos.ne'] at this
    linarith only [this]
  have htot := hnorm_hopf.trans (mul_le_mul_of_nonneg_left (by linarith only [hB_le, htail_h s1 s2] :
    (∫ q in Bset, Real.sin (2 * q.1) * ‖hdel s1 s2 q.1 q.2.1 q.2.2‖ ∂lgvol3) +
    (∫ q in Bsetᶜ, Real.sin (2 * q.1) * ‖hdel s1 s2 q.1 q.2.1 q.2.2‖ ∂lgvol3) ≤
    8 * (∫ q in Bset, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3) + (M : ℝ) ^ (-(10 : ℝ)) / lgμ) hμ_pos.le)
  rw [mul_add, mul_div_cancel₀ _ hμ_pos.ne'] at htot
  have hcomm : lgμ * (8 * ∫ q in Bset, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3) =
      8 * (lgμ * ∫ q in Bset, Real.sin (2 * q.1) * (g q.1 q.2.1 q.2.2).re ∂lgvol3) := by ring
  rw [hcomm] at htot
  have h9 : 9 * (M : ℝ) ^ (-(10 : ℝ)) ≤ 2 * (hopfInt g).re := by
    have hfrac : 9 * (1 / (2000 * (M : ℝ) * Real.sqrt M)) ≤ 2 * (1 / (200 * (M : ℝ) * Real.sqrt M)) := by
      have hm := mul_le_mul_of_nonneg_right (by norm_num : (9 / 2000 : ℝ) ≤ 2 / 200)
        (div_nonneg zero_le_one (mul_pos hM_nn (Real.sqrt_pos.mpr hM_nn)).le)
      linarith only [hm,
        show (9 / 2000 : ℝ) * (1 / ((M : ℝ) * Real.sqrt M)) = 9 * (1 / (2000 * (M : ℝ) * Real.sqrt M)) by ring,
        show (2 / 200 : ℝ) * (1 / ((M : ℝ) * Real.sqrt M)) = 2 * (1 / (200 * (M : ℝ) * Real.sqrt M)) by ring]
    linarith only [htail_tiny, hIg_lo, hfrac]
  linarith only [htot, hI0_lo, h9]

/-- Closed-polygon Gaussian decay + main-ball lower bound + deleted-2-factor ratio bound! -/
lemma poly_hopf_bounds {z : ℕ} (hz : 1600 ≤ z)
    (M_s : Fin z → ℕ) (hM_pos : ∀ s, 4 ≤ M_s s)
    (ω : Fin z → ℂ) (hω_n : ∀ s, ‖ω s‖ = 1)
    (w_sum0 : ∑ s, (M_s s : ℂ) * ω s = 0)
    (hre2 : |∑ s, ((M_s s : ℝ) / (∑ r, M_s r : ℝ)) * (ω s).re ^ 2 - 1 / 2| ≤ 32 * Real.pi / (z : ℝ))
    (him2 : |∑ s, ((M_s s : ℝ) / (∑ r, M_s r : ℝ)) * (ω s).im ^ 2 - 1 / 2| ≤ 32 * Real.pi / (z : ℝ))
    (hreim : |∑ s, ((M_s s : ℝ) / (∑ r, M_s r : ℝ)) * (ω s).re * (ω s).im| ≤ 32 * Real.pi / (z : ℝ))
    {k : ℕ} {x c0 : ℝ} (hc0 : 0 < c0) (hx_lo : c0 ≤ x) (hx_hi : x ≤ 1 / 2)
    (hk_eq : (k : ℝ) = (∑ r, M_s r : ℝ) * (1 - 2 * x))
    (heven : Even (k + ∑ r, M_s r))
    (hM_big : (10 ^ 24 : ℝ) / c0 ^ 12 ≤ (∑ r, M_s r : ℝ)) :
    let M : ℕ := ∑ r, M_s r
    let g : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
      (star (su2 α β γ 0 0)) ^ k * ∏ s : Fin z, (polyF x (ω s) α β γ) ^ M_s s
    let hdel : Fin z → Fin z → ℝ → ℝ → ℝ → ℂ := fun s1 s2 α β γ =>
      (star (su2 α β γ 0 0)) ^ k *
        ∏ s : Fin z, (polyF x (ω s) α β γ) ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0))
    (1 / (200 * (M : ℝ) * Real.sqrt (M : ℝ)) ≤ (hopfInt g).re) ∧
    (∀ s1 s2 : Fin z, ‖hopfInt (hdel s1 s2)‖ ≤ 10 * (hopfInt g).re) := by
  intro M g hdel
  have hM_cast : (M : ℝ) = ∑ r, (M_s r : ℝ) := by dsimp [M]; push_cast; rfl
  rw [← hM_cast] at hM_big hre2 him2 hreim hk_eq
  have hM_nn : (0 : ℝ) < M := lt_of_lt_of_le (show (0 : ℝ) < (10 ^ 24 : ℝ) / c0 ^ 12 by positivity) hM_big
  have hc0_le1 : c0 ≤ 1 := by linarith
  have hM_ge_24 : (10 ^ 24 : ℝ) ≤ M := by
    have hc12 : c0 ^ 12 ≤ 1 := pow_le_one₀ hc0.le hc0_le1
    exact ((le_div_iff₀ (pow_pos hc0 12)).mpr (by nlinarith)).trans hM_big
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 := by linarith
  set cθ : ℝ := 1 - 2 * x
  set sθ : ℝ := 2 * Real.sqrt (x * (1 - x))
  have hcθ0 : 0 ≤ cθ := by dsimp [cθ]; linarith
  have hcθ1 : cθ ≤ 1 := by dsimp [cθ]; linarith
  have hsθ_sq : sθ ^ 2 = 4 * x * (1 - x) := by dsimp [sθ]; rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
  have hsθ_lo : 2 * c0 ≤ sθ ^ 2 := by rw [hsθ_sq]; nlinarith
  have hsθ_pos : 0 < sθ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by nlinarith))
  have hsθ_le1 : sθ ≤ 1 := by nlinarith [hsθ_sq, sq_nonneg (x - 1 / 2)]
  have hcsθ : cθ ^ 2 + sθ ^ 2 = 1 := by rw [hsθ_sq]; dsimp [cθ]; ring
  let Qp : ℝ → ℝ → ℝ := fun α β => sθ ^ 2 * (Real.cos α * Real.sin β) ^ 2 + Real.sin α ^ 2
  have hprod_decay : ∀ s1 s2 α β γ,
      ∏ s : Fin z, ‖polyF x (ω s) α β γ‖ ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) ≤
      Real.exp (-(M : ℝ) / 16 * Qp α β) :=
    fun s1 s2 α β γ => poly_prod_decay hz M_s hM_pos ω hω_n w_sum0 hM_cast hM_nn hre2 him2 hreim hx0 hx1 s1 s2 α β γ
  have hg_norm_le : ∀ α β γ, ‖g α β γ‖ ≤ Real.exp (-(M : ℝ) / 16 * Qp α β) := fun α β γ => by
    dsimp [g]; rw [norm_mul, norm_pow, norm_prod]
    calc ‖star (su2 α β γ 0 0)‖ ^ k * ∏ s, ‖polyF x (ω s) α β γ ^ M_s s‖
        ≤ 1 * ∏ s, ‖polyF x (ω s) α β γ‖ ^ (M_s s - (if s = ⟨0, by omega⟩ then 1 else 0) - (if s = ⟨0, by omega⟩ then 1 else 0)) := by
          refine mul_le_mul (pow_le_one₀ (norm_nonneg _) (lg_ha_norm_le_one α β γ)) ?_
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
          exact Finset.induction_on (Finset.univ : Finset (Fin z)) (by simp) fun a s ha ih => by
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have ha_le : ‖polyF x (ω a) α β γ ^ M_s a‖ ≤
                ‖polyF x (ω a) α β γ‖ ^ (M_s a - (if a = ⟨0, by omega⟩ then 1 else 0) - (if a = ⟨0, by omega⟩ then 1 else 0)) := by
              rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) (polyF_norm_le_one x hx0 hx1 (ω a) (hω_n a) α β γ) (by omega)
            exact mul_le_mul ha_le ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ _ := by rw [one_mul]; exact hprod_decay ⟨0, by omega⟩ ⟨0, by omega⟩ α β γ
  have hh_norm_le : ∀ s1 s2 α β γ, ‖hdel s1 s2 α β γ‖ ≤ Real.exp (-(M : ℝ) / 16 * Qp α β) := fun s1 s2 α β γ => by
    dsimp [hdel]; rw [norm_mul, norm_pow, norm_prod]
    calc _ ≤ 1 * ∏ s, ‖polyF x (ω s) α β γ‖ ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) (lg_ha_norm_le_one α β γ))
            (le_of_eq (Finset.prod_congr rfl fun _ _ => norm_pow _ _))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact hprod_decay s1 s2 α β γ
  -- Continuity and `(β, γ)` shift/periodicity of `g` and `hdel`.
  have hpoly_cont : ∀ s : Fin z, Continuous (fun q : ℝ × ℝ × ℝ => polyF x (ω s) q.1 q.2.1 q.2.2) := fun s => by
    have heq : (fun q : ℝ × ℝ × ℝ => polyF x (ω s) q.1 q.2.1 q.2.2) = fun q =>
        (Real.cos q.1 * Real.cos q.2.1 : ℂ) +
        Complex.I * (((1 - 2 * x) * Real.cos q.1 * Real.sin q.2.1 -
          (2 * Real.sqrt (x * (1 - x))) * Real.sin q.1 *
            ((ω s).im * Real.cos q.2.2 - (ω s).re * Real.sin q.2.2) : ℝ) : ℂ) :=
      funext fun q => polyF_eq x hx0 hx1 (ω s) (hω_n s) q.1 q.2.1 q.2.2
    rw [heq]; fun_prop
  have hsu0_cont : Continuous (fun q : ℝ × ℝ × ℝ => star (su2 q.1 q.2.1 q.2.2 0 0)) := by
    have heq : (fun q : ℝ × ℝ × ℝ => star (su2 q.1 q.2.1 q.2.2 0 0)) = fun q =>
        star ((Real.cos q.1 : ℂ) * Complex.exp (Complex.I * q.2.1)) := by
      funext q; simp [su2]
    rw [heq]; fun_prop
  have hcp : ∀ (S : Finset (Fin z)) (F : Fin z → ℝ × ℝ × ℝ → ℂ),
      (∀ s ∈ S, Continuous (F s)) → Continuous (fun q => ∏ s ∈ S, F s q) := fun S F hF => by
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a t ha ih =>
      have : (fun q => ∏ s ∈ insert a t, F s q) = fun q => F a q * ∏ s ∈ t, F s q :=
        funext fun q => Finset.prod_insert ha
      rw [this]; exact (hF a (Finset.mem_insert_self a t)).mul (ih fun s hs => hF s (Finset.mem_insert_of_mem hs))
  have hg_cont : Continuous (fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2) := by
    unfold g
    exact (hsu0_cont.pow k).mul (hcp _ _ fun s _ => (hpoly_cont s).pow _)
  have hh_cont : ∀ s1 s2, Continuous (fun q : ℝ × ℝ × ℝ => hdel s1 s2 q.1 q.2.1 q.2.2) := fun s1 s2 => by
    unfold hdel
    exact (hsu0_cont.pow k).mul (hcp _ _ fun s _ => (hpoly_cont s).pow _)
  have hpoly_perβ : ∀ s α β γ, polyF x (ω s) α (β + 2 * Real.pi) γ = polyF x (ω s) α β γ := fun s α β γ => by
    rw [polyF_eq x hx0 hx1 (ω s) (hω_n s), polyF_eq x hx0 hx1 (ω s) (hω_n s),
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpoly_perγ : ∀ s α β γ, polyF x (ω s) α β (γ + 2 * Real.pi) = polyF x (ω s) α β γ := fun s α β γ => by
    rw [polyF_eq x hx0 hx1 (ω s) (hω_n s), polyF_eq x hx0 hx1 (ω s) (hω_n s),
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hg_perβ : ∀ α β γ, g α (β + 2 * Real.pi) γ = g α β γ := fun α β γ => by
    dsimp [g]; rw [su2_periodic_beta]
    exact congrArg (star (su2 α β γ 0 0) ^ k * ·)
      (Finset.prod_congr rfl fun s _ => congrArg (· ^ M_s s) (hpoly_perβ s α β γ))
  have hg_perγ : ∀ α β γ, g α β (γ + 2 * Real.pi) = g α β γ := fun α β γ => by
    dsimp [g]; rw [su2_periodic_gamma]
    exact congrArg (star (su2 α β γ 0 0) ^ k * ·)
      (Finset.prod_congr rfl fun s _ => congrArg (· ^ M_s s) (hpoly_perγ s α β γ))
  have hpoly_shift : ∀ s α β γ, polyF x (ω s) α (β + Real.pi) (γ + Real.pi) = -polyF x (ω s) α β γ := fun s α β γ => by
    rw [polyF_eq x hx0 hx1 (ω s) (hω_n s), polyF_eq x hx0 hx1 (ω s) (hω_n s),
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_pi]; push_cast; ring
  have hg_shift : ∀ α β γ, g α (β + Real.pi) (γ + Real.pi) = g α β γ := fun α β γ => by
    dsimp [g]
    have ha : starRingEnd ℂ (su2 α (β + Real.pi) (γ + Real.pi) 0 0) = -starRingEnd ℂ (su2 α β γ 0 0) := by
      have h := congrFun (congrFun (su2_shift_pi α β γ) 0) 0
      change su2 α (β + Real.pi) (γ + Real.pi) 0 0 = -su2 α β γ 0 0 at h; rw [h, map_neg]
    rw [ha, neg_eq_neg_one_mul, mul_pow]
    have hp : ∏ s : Fin z, polyF x (ω s) α (β + Real.pi) (γ + Real.pi) ^ M_s s =
        (-1 : ℂ) ^ M * ∏ s : Fin z, polyF x (ω s) α β γ ^ M_s s := by
      have h1 : ∀ s : Fin z, polyF x (ω s) α (β + Real.pi) (γ + Real.pi) ^ M_s s =
          (-1 : ℂ) ^ M_s s * polyF x (ω s) α β γ ^ M_s s := fun s => by
        rw [hpoly_shift, neg_eq_neg_one_mul, mul_pow]
      rw [Finset.prod_congr rfl fun s _ => h1 s, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hp, show (-1 : ℂ) ^ k * starRingEnd ℂ (su2 α β γ 0 0) ^ k * ((-1 : ℂ) ^ M * ∏ s, polyF x (ω s) α β γ ^ M_s s) =
        (-1 : ℂ) ^ (k + M) * (starRingEnd ℂ (su2 α β γ 0 0) ^ k * ∏ s, polyF x (ω s) α β γ ^ M_s s) by rw [pow_add]; ring,
      heven.neg_one_pow, one_mul]
  have hh_perβ : ∀ s1 s2 α β γ, hdel s1 s2 α (β + 2 * Real.pi) γ = hdel s1 s2 α β γ := fun s1 s2 α β γ => by
    dsimp [hdel]; rw [su2_periodic_beta]
    exact congrArg (star (su2 α β γ 0 0) ^ k * ·)
      (Finset.prod_congr rfl fun s _ => congrArg (· ^ _) (hpoly_perβ s α β γ))
  have hh_perγ : ∀ s1 s2 α β γ, hdel s1 s2 α β (γ + 2 * Real.pi) = hdel s1 s2 α β γ := fun s1 s2 α β γ => by
    dsimp [hdel]; rw [su2_periodic_gamma]
    exact congrArg (star (su2 α β γ 0 0) ^ k * ·)
      (Finset.prod_congr rfl fun s _ => congrArg (· ^ _) (hpoly_perγ s α β γ))
  have hh_shift : ∀ s1 s2 α β γ, hdel s1 s2 α (β + Real.pi) (γ + Real.pi) = hdel s1 s2 α β γ := fun s1 s2 α β γ => by
    dsimp [hdel]
    have ha : starRingEnd ℂ (su2 α (β + Real.pi) (γ + Real.pi) 0 0) = -starRingEnd ℂ (su2 α β γ 0 0) := by
      have h := congrFun (congrFun (su2_shift_pi α β γ) 0) 0
      change su2 α (β + Real.pi) (γ + Real.pi) 0 0 = -su2 α β γ 0 0 at h; rw [h, map_neg]
    rw [ha, neg_eq_neg_one_mul, mul_pow]
    have hsum_d : ∑ s : Fin z, (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) = M - 2 := by
      have hle : ∀ s : Fin z, (if s = s1 then 1 else 0) + (if s = s2 then 1 else 0) ≤ M_s s := fun s => by
        have := hM_pos s; split_ifs <;> omega
      have heq1 : ∀ s, M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0) +
          ((if s = s1 then 1 else 0) + (if s = s2 then 1 else 0)) = M_s s := fun s => by have := hle s; omega
      have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => heq1 s
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
      change ∑ s, (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) + 2 = M at hs; omega
    have hp : ∏ s : Fin z, polyF x (ω s) α (β + Real.pi) (γ + Real.pi) ^
          (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) =
        (-1 : ℂ) ^ (M - 2) * ∏ s : Fin z, polyF x (ω s) α β γ ^
          (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) := by
      have h1 : ∀ s : Fin z,
          polyF x (ω s) α (β + Real.pi) (γ + Real.pi) ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) =
          (-1 : ℂ) ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) *
            polyF x (ω s) α β γ ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) := fun s => by
        rw [hpoly_shift, neg_eq_neg_one_mul, mul_pow]
      rw [Finset.prod_congr rfl fun s _ => h1 s, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_d]
    set Pdel := ∏ s : Fin z, polyF x (ω s) α β γ ^ (M_s s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0))
    rw [hp, show (-1 : ℂ) ^ k * starRingEnd ℂ (su2 α β γ 0 0) ^ k * ((-1 : ℂ) ^ (M - 2) * Pdel) =
        (-1 : ℂ) ^ (k + (M - 2)) * (starRingEnd ℂ (su2 α β γ 0 0) ^ k * Pdel) by rw [pow_add]; ring]
    have hev2 : Even (k + (M - 2)) := by
      have hM2 : 2 ≤ M := by
        have := Finset.single_le_sum (f := M_s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
        have := hM_pos ⟨0, by omega⟩; omega
      obtain ⟨t, ht⟩ := heven; exact ⟨t - 1, by omega⟩
    rw [hev2.neg_one_pow, one_mul]
  -- Define `B_set := {Qp ≤ δB}` with `δB := 160 * log M / M`.
  let δB : ℝ := 160 * Real.log M / M
  have hlog_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hδB_pos : 0 < δB := by positivity
  have hlog_bd : Real.log M ≤ 12 * (M : ℝ) ^ ((1 : ℝ) / 12) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hM_nn ((1 : ℝ) / 12))
    rw [Real.log_rpow hM_nn] at h; linarith
  have hδB_le : δB ≤ 1920 * (M : ℝ) ^ (-(11 : ℝ) / 12) := by
    dsimp [δB]
    have h1 : (M : ℝ) ^ ((1 : ℝ) / 12) / (M : ℝ) = (M : ℝ) ^ (-(11 : ℝ) / 12) := by
      conv_lhs => enter [2]; rw [show (M : ℝ) = (M : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_sub hM_nn]; norm_num
    calc 160 * Real.log M / M ≤ 160 * (12 * (M : ℝ) ^ ((1 : ℝ) / 12)) / M :=
          div_le_div_of_nonneg_right (by linarith) hM_nn.le
      _ = 1920 * ((M : ℝ) ^ ((1 : ℝ) / 12) / M) := by ring
      _ = _ := by rw [h1]
  have hδB_c0 : δB / c0 ≤ 1 / 8 := by
    have hM11 : (10 ^ 22 : ℝ) / c0 ^ 11 ≤ (M : ℝ) ^ ((11 : ℝ) / 12) := by
      have h1 := Real.rpow_le_rpow (by positivity) hM_big (by norm_num : (0 : ℝ) ≤ 11 / 12)
      rw [Real.div_rpow (by positivity) (by positivity),
        show (10 ^ 24 : ℝ) ^ ((11 : ℝ) / 12) = 10 ^ 22 by
          rw [show (10 ^ 24 : ℝ) = (10 : ℝ) ^ (24 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num,
        show (c0 ^ 12) ^ ((11 : ℝ) / 12) = c0 ^ 11 by
          rw [← Real.rpow_natCast c0 12, ← Real.rpow_mul hc0.le]; norm_num] at h1
      exact h1
    have hc10 : c0 ^ 10 ≤ 1 := pow_le_one₀ hc0.le hc0_le1
    have hinv : (M : ℝ) ^ (-(11 : ℝ) / 12) = ((M : ℝ) ^ ((11 : ℝ) / 12))⁻¹ := by
      rw [show -(11 : ℝ) / 12 = -((11 : ℝ) / 12) by ring, Real.rpow_neg hM_nn.le]
    have h2 : ((M : ℝ) ^ ((11 : ℝ) / 12))⁻¹ ≤ c0 ^ 11 / 10 ^ 22 := by
      have := inv_anti₀ (by positivity : (0 : ℝ) < 10 ^ 22 / c0 ^ 11) hM11
      rwa [inv_div] at this
    calc δB / c0 ≤ (1920 * (M : ℝ) ^ (-(11 : ℝ) / 12)) / c0 := div_le_div_of_nonneg_right hδB_le hc0.le
      _ = 1920 * (((M : ℝ) ^ ((11 : ℝ) / 12))⁻¹ / c0) := by rw [hinv, mul_div_assoc]
      _ ≤ 1920 * ((c0 ^ 11 / 10 ^ 22) / c0) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hc0.le) (by norm_num)
      _ = (1920 / 10 ^ 22) * c0 ^ 10 := by field_simp [hc0.ne']
      _ ≤ (1920 / 10 ^ 22) * 1 := mul_le_mul_of_nonneg_left hc10 (by norm_num)
      _ ≤ 1 / 8 := by norm_num
  let Bset : Set (ℝ × ℝ × ℝ) := {q | Qp q.1 q.2.1 ≤ δB}
  have hBmeas : MeasurableSet Bset := (isClosed_le (by unfold Qp; fun_prop) continuous_const).measurableSet
  have hB_bound : ∀ q ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)),
      q ∈ Bset → (1 / 2 : ℝ) * ‖g q.1 q.2.1 q.2.2‖ ≤ (g q.1 q.2.1 q.2.2).re ∧
        ∀ s1 s2, ‖hdel s1 s2 q.1 q.2.1 q.2.2‖ ≤ 8 * (g q.1 q.2.1 q.2.2).re := fun ⟨α, β, γ⟩ hq hQ =>
    poly_hopf_B_bound hz M_s hM_pos ω hω_n w_sum0 rfl hM_nn hc0 hc0_le1 hx0 hx1 hk_eq hM_big
      hδB_pos hδB_le hδB_c0 hsθ_lo hsθ_pos hsθ_le1 α β γ hq hQ
  -- Evaluate `I_0` lower bound and `|I_del|` upper bound using `lgvol3`!
  let dom : Set (ℝ × ℝ × ℝ) := Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))
  have htail_val : ∀ (F : ℝ → ℝ → ℝ → ℂ), Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2) →
      (∀ α β γ, ‖F α β γ‖ ≤ Real.exp (-(M : ℝ) / 16 * Qp α β)) →
      ∫ q in Bsetᶜ, Real.sin (2 * q.1) * ‖F q.1 q.2.1 q.2.2‖ ∂lgvol3 ≤ (M : ℝ) ^ (-(10 : ℝ)) / lgμ := fun F hFc hFn => by
    have hae : ∀ᵐ q ∂lgvol3, q ∈ dom := by
      unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
      exact MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
    have hle_ae : ∀ᵐ q ∂(lgvol3.restrict Bsetᶜ),
        Real.sin (2 * q.1) * ‖F q.1 q.2.1 q.2.2‖ ≤ Real.sin (2 * q.1) * (M : ℝ) ^ (-(10 : ℝ)) := by
      filter_upwards [MeasureTheory.ae_restrict_of_ae hae, MeasureTheory.ae_restrict_mem hBmeas.compl] with q hd hq
      refine mul_le_mul_of_nonneg_left ((hFn q.1 q.2.1 q.2.2).trans ?_) (lg_sin_nn q hd)
      have hgt : δB < Qp q.1 q.2.1 := lt_of_not_ge hq
      have hexp : -(M : ℝ) / 16 * Qp q.1 q.2.1 ≤ -10 * Real.log M := by
        dsimp [δB] at hgt; have := mul_lt_mul_of_pos_left hgt (show 0 < (M : ℝ) / 16 by positivity)
        have hsimp : (M : ℝ) / 16 * (160 * Real.log M / M) = 10 * Real.log M := by field_simp [hM_nn.ne']; ring
        linarith only [this, hsimp]
      exact (Real.exp_le_exp.mpr hexp).trans_eq (by
        rw [show -10 * Real.log M = Real.log M * (-10) by ring, ← Real.rpow_def_of_pos hM_nn])
    have hint1 : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * ‖F q.1 q.2.1 q.2.2‖) (lgvol3.restrict Bsetᶜ) := by
      refine MeasureTheory.Integrable.mono_measure ?_ MeasureTheory.Measure.restrict_le_self
      unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
      exact (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul hFc.norm).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
    have hint2 : MeasureTheory.Integrable (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (M : ℝ) ^ (-(10 : ℝ))) lgvol3 := by
      unfold lgvol3; rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
      exact (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul continuous_const).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
    have h1 := MeasureTheory.integral_mono_ae hint1 (hint2.mono_measure MeasureTheory.Measure.restrict_le_self) hle_ae
    have h2 : ∫ q in Bsetᶜ, Real.sin (2 * q.1) * (M : ℝ) ^ (-(10 : ℝ)) ∂lgvol3 ≤
        ∫ q, Real.sin (2 * q.1) * (M : ℝ) ^ (-(10 : ℝ)) ∂lgvol3 :=
      MeasureTheory.setIntegral_le_integral hint2 (by filter_upwards [hae] with q hd; exact mul_nonneg (lg_sin_nn q hd) (by positivity))
    have h3 : ∫ q, Real.sin (2 * q.1) * (M : ℝ) ^ (-(10 : ℝ)) ∂lgvol3 = (M : ℝ) ^ (-(10 : ℝ)) / lgμ := by
      have hv := lg_hopf_vol3 (fun _ _ _ => (((M : ℝ) ^ (-(10 : ℝ)) : ℝ) : ℂ)) continuous_const
      simp only [Complex.ofReal_re] at hv
      have hu := lg_vol_unit
      have hmul : ∫ q, Real.sin (2 * q.1) * (M : ℝ) ^ (-(10 : ℝ)) ∂lgvol3 =
          (∫ q, Real.sin (2 * q.1) * (1 : ℝ) ∂lgvol3) * (M : ℝ) ^ (-(10 : ℝ)) := by
        rw [← MeasureTheory.integral_mul_const]; congr 1; funext q; ring
      have hv1 := lg_hopf_vol3 (fun _ _ _ => (1 : ℂ)) continuous_const
      simp only [Complex.one_re] at hv1
      rw [hmul, ← hv1]; have hμp : 0 < lgμ := by unfold lgμ; positivity
      field_simp [hμp.ne']; linarith only [hu]
    exact h1.trans (h2.trans_eq h3)
  -- Main-ball lower bound on `Sin := (0, arcsin(1/(2√M))] × (-arcsin(1/(2√M)), arcsin(1/(2√M))] × (0, 2π]`.
  set tM : ℝ := 1 / (2 * Real.sqrt M)
  have htM_pos : 0 < tM := by positivity
  have htM_le : tM ≤ 1 / 2 := by
    dsimp [tM]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  set aM : ℝ := Real.arcsin tM
  have haM_pos : 0 < aM := Real.arcsin_pos.mpr htM_pos
  have haM_le : aM ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have haM_ge : tM ≤ aM := by
    have := Real.sin_le haM_pos.le; rwa [Real.sin_arcsin (by linarith) (by linarith)] at this
  let Sin : Set (ℝ × ℝ × ℝ) := Set.Ioc 0 aM ×ˢ (Set.Ioc (-aM) aM ×ˢ Set.Ioc 0 (2 * Real.pi))
  have hSin_meas : MeasurableSet Sin := measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hSin_sub : Sin ⊆ Bset := fun ⟨α, β, γ⟩ hq => by
    have hsα : Real.sin α ≤ tM := by
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hq.1.1, Real.pi_pos]) haM_le hq.1.2
      rwa [Real.sin_arcsin (by linarith) (by linarith)] at this
    have hsα0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hq.1.1.le (by linarith [hq.1.2, Real.pi_pos])
    have hsβ : |Real.sin β| ≤ tM := by
      have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [haM_le, hq.2.1.1]) haM_le hq.2.1.2
      have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [haM_le]) (by linarith only [hq.2.1.2, haM_le]) hq.2.1.1.le
      rw [Real.sin_arcsin (by linarith only [htM_pos]) (by linarith only [htM_le])] at h1
      rw [Real.sin_neg, Real.sin_arcsin (by linarith only [htM_pos]) (by linarith only [htM_le])] at h2
      exact abs_le.mpr ⟨h2, h1⟩
    have hq_le : Qp α β ≤ 2 * tM ^ 2 := by
      dsimp [Qp]
      have h1 : Real.sin α ^ 2 ≤ tM ^ 2 := pow_le_pow_left₀ hsα0 hsα 2
      have h2 : sθ ^ 2 * (Real.cos α * Real.sin β) ^ 2 ≤ tM ^ 2 := by
        have hc1 : Real.cos α ^ 2 ≤ 1 := by nlinarith only [Real.sin_sq_add_cos_sq α]
        have hs1 : sθ ^ 2 ≤ 1 := by nlinarith only [hsθ_le1, hsθ_pos]
        have hb1 : Real.sin β ^ 2 ≤ tM ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsβ 2
        calc _ ≤ 1 * (1 * tM ^ 2) := mul_le_mul hs1 (by rw [mul_pow]; exact mul_le_mul hc1 hb1 (sq_nonneg _) zero_le_one) (by positivity) zero_le_one
          _ = tM ^ 2 := by ring
      linarith only [h1, h2]
    have htM_sq : 2 * tM ^ 2 = 1 / (2 * M) := by dsimp [tM]; rw [div_pow, mul_pow, Real.sq_sqrt hM_nn.le]; field_simp
    have hδ_ge : 1 / (2 * M) ≤ δB := by
      dsimp [δB]
      have hlog1 : 1 ≤ Real.log M := by
        have he : Real.exp 1 ≤ (M : ℝ) := by linarith only [Real.exp_one_lt_d9, hM_ge_24]
        have hl := Real.log_le_log (Real.exp_pos 1) he
        rwa [Real.log_exp] at hl
      rw [div_le_div_iff₀ (by positivity) hM_nn]; nlinarith only [hlog1, hM_nn]
    exact hq_le.trans (htM_sq.le.trans hδ_ge)
  have hSin_lb : ∀ q ∈ Sin, (1 / 6 : ℝ) ≤ (g q.1 q.2.1 q.2.2).re := fun q hq => by
    have hdom_q : q ∈ dom := ⟨⟨hq.1.1, hq.1.2.trans haM_le⟩, ⟨⟨by linarith only [haM_le, hq.2.1.1], hq.2.1.2.trans haM_le⟩, hq.2.2⟩⟩
    have hre := (hB_bound q hdom_q (hSin_sub hq)).1
    have hsα : Real.sin q.1 ≤ tM := by
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hq.1.1, Real.pi_pos]) haM_le hq.1.2
      rwa [Real.sin_arcsin (by linarith only [htM_pos]) (by linarith only [htM_le])] at this
    have hsα0 : 0 ≤ Real.sin q.1 := Real.sin_nonneg_of_nonneg_of_le_pi hq.1.1.le (by linarith only [hq.1.2, haM_le, Real.pi_pos])
    have hsβ : |Real.sin q.2.1| ≤ tM := by
      have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [haM_le, hq.2.1.1]) haM_le hq.2.1.2
      have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [haM_le]) (by linarith only [hq.2.1.2, haM_le]) hq.2.1.1.le
      rw [Real.sin_arcsin (by linarith only [htM_pos]) (by linarith only [htM_le])] at h1
      rw [Real.sin_neg, Real.sin_arcsin (by linarith only [htM_pos]) (by linarith only [htM_le])] at h2
      exact abs_le.mpr ⟨h2, h1⟩
    have htM_sq : 2 * tM ^ 2 = 1 / (2 * M) := by dsimp [tM]; rw [div_pow, mul_pow, Real.sq_sqrt hM_nn.le]; field_simp
    have hdef_le : 1 - 2 * tM ^ 2 ≤ ‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ 2 ∧
        ∀ s, 1 - 2 * tM ^ 2 ≤ ‖polyF x (ω s) q.1 q.2.1 q.2.2‖ ^ 2 := by
      have hsum : (Real.cos q.1 * Real.cos q.2.1) ^ 2 + (Real.cos q.1 * Real.sin q.2.1) ^ 2 + Real.sin q.1 ^ 2 = 1 := by
        linear_combination (Real.cos q.1 ^ 2) * Real.cos_sq_add_sin_sq q.2.1 + Real.cos_sq_add_sin_sq q.1
      have h1 : Real.sin q.1 ^ 2 ≤ tM ^ 2 := pow_le_pow_left₀ hsα0 hsα 2
      have h2 : (Real.cos q.1 * Real.sin q.2.1) ^ 2 ≤ tM ^ 2 := by
        rw [mul_pow]; have hc1 : Real.cos q.1 ^ 2 ≤ 1 := by nlinarith only [Real.sin_sq_add_cos_sq q.1]
        have hb1 : Real.sin q.2.1 ^ 2 ≤ tM ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsβ 2
        exact mul_le_mul hc1 hb1 (sq_nonneg _) zero_le_one |>.trans_eq (one_mul _)
      constructor
      · have hns : ‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ 2 = Real.cos q.1 ^ 2 := by
          simp only [su2, Matrix.of_apply, Matrix.cons_val_zero, norm_star, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, show Complex.I * (q.2.1 : ℂ) = (q.2.1 : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
        rw [hns]; linarith only [Real.sin_sq_add_cos_sq q.1, h1, sq_nonneg tM]
      · intro s; rw [polyF_norm_sq x hx0 hx1 (ω s) (hω_n s)]
        have hsqn := sq_nonneg ((1 - 2 * x) * Real.cos q.1 * Real.sin q.2.1 -
          2 * Real.sqrt (x * (1 - x)) * Real.sin q.1 * ((ω s).im * Real.cos q.2.2 - (ω s).re * Real.sin q.2.2))
        linarith only [hsum, h1, h2, hsqn]
    have hexp_ge : Real.exp (-(1 / (M : ℝ))) ≤ 1 - 2 * tM ^ 2 := by
      rw [htM_sq]
      have h := Real.exp_bound (x := -(1 / (M : ℝ))) (by rw [abs_neg, abs_of_pos (by positivity)]; exact div_le_one_of_le₀ (by linarith only [hM_ge_24]) hM_nn.le) (n := 2) (by norm_num)
      have h1 : Real.exp (-(1 / (M : ℝ))) ≤ 1 - 1 / (M : ℝ) + (1 / (M : ℝ)) ^ 2 := by
        have h' := (abs_le.mp h).2; simp [Finset.sum_range_succ] at h'
        have hrew : (M : ℝ)⁻¹ = 1 / (M : ℝ) ∧ ((M : ℝ) ^ 2)⁻¹ = (1 / (M : ℝ)) ^ 2 := ⟨by ring, by ring⟩
        rw [hrew.1, hrew.2] at h'
        have hM1 : (1 / (M : ℝ)) ^ 2 * (3 / (2 * 2)) ≤ (1 / (M : ℝ)) ^ 2 := by nlinarith only [sq_nonneg (1 / (M : ℝ))]
        linarith only [h', hM1]
      have h2 : (1 / (M : ℝ)) ^ 2 ≤ 1 / (2 * M) := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hM_nn 2) (by positivity)]; nlinarith only [hM_ge_24, hM_nn]
      have hhalf : (1 : ℝ) - 1 / (M : ℝ) + 1 / (2 * M) = 1 - 1 / (2 * M) := by ring
      linarith only [h1, h2, hhalf]
    have hgn_sq : (1 / 3 : ℝ) ^ 2 ≤ ‖g q.1 q.2.1 q.2.2‖ ^ 2 := by
      dsimp [g]; rw [norm_mul, norm_pow, norm_prod, mul_pow, ← Finset.prod_pow]
      have h1 := pow_le_pow_left₀ (Real.exp_pos _).le (hexp_ge.trans hdef_le.1) k
      have h2 : Real.exp (-(1 / (M : ℝ))) ^ M ≤ ∏ s : Fin z, ‖polyF x (ω s) q.1 q.2.1 q.2.2‖ ^ (2 * M_s s) := by
        rw [show (M : ℕ) = ∑ s : Fin z, M_s s from rfl, ← Finset.prod_pow_eq_pow_sum]
        have hstep : ∀ S : Finset (Fin z),
            ∏ s ∈ S, Real.exp (-(1 / (M : ℝ))) ^ M_s s ≤
            ∏ s ∈ S, ‖polyF x (ω s) q.1 q.2.1 q.2.2‖ ^ (2 * M_s s) := fun S => by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (by
              rw [pow_mul]
              exact pow_le_pow_left₀ (Real.exp_pos _).le (hexp_ge.trans (hdef_le.2 a)) _) ih
              (Finset.prod_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _)
              (pow_nonneg (norm_nonneg _) _)
        exact hstep Finset.univ
      have heq_p : (∏ s : Fin z, ‖polyF x (ω s) q.1 q.2.1 q.2.2 ^ M_s s‖ ^ 2) =
          ∏ s : Fin z, ‖polyF x (ω s) q.1 q.2.1 q.2.2‖ ^ (2 * M_s s) :=
        Finset.prod_congr rfl fun s _ => by rw [norm_pow, ← pow_mul, mul_comm]
      rw [← pow_mul, mul_comm k 2, pow_mul, heq_p]
      have hprod_ge := mul_le_mul h1 h2 (pow_nonneg (Real.exp_pos _).le _)
        (pow_nonneg (by nlinarith only [hdef_le.1, Real.exp_pos (-(1 / (M : ℝ))), hexp_ge]) _)
      have he_val : Real.exp (-(1 / (M : ℝ))) ^ k * Real.exp (-(1 / (M : ℝ))) ^ M =
          Real.exp (-((k + M : ℕ) : ℝ) / M) := by
        rw [← pow_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [he_val] at hprod_ge
      have hkM : (k : ℝ) + M ≤ 2 * M := by rw [hk_eq]; nlinarith only [hcθ1, hM_nn]
      have he2 : Real.exp (-2) ≤ Real.exp (-((k + M : ℕ) : ℝ) / M) := Real.exp_le_exp.mpr (by
        rw [le_div_iff₀ hM_nn]; push_cast; linarith only [hkM])
      have he_num : (1 / 3 : ℝ) ^ 2 ≤ Real.exp (-2) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
        have he1 := Real.exp_one_lt_d9
        have hsq2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hsq2]; nlinarith only [he1, Real.exp_pos 1]
      exact he_num.trans (he2.trans hprod_ge)
    have hgn : (1 / 3 : ℝ) ≤ ‖g q.1 q.2.1 q.2.2‖ := by nlinarith only [hgn_sq, norm_nonneg (g q.1 q.2.1 q.2.2)]
    linarith only [hre, hgn]
  exact poly_hopf_combine hM_nn hM_ge_24 g hdel hg_cont hh_cont hg_shift hg_perβ hg_perγ
    hh_shift hh_perβ hh_perγ Bset Sin aM tM hBmeas hSin_meas rfl htM_pos htM_le rfl haM_pos haM_le haM_ge rfl
    hSin_sub hSin_lb hB_bound (htail_val g hg_cont hg_norm_le) (fun s1 s2 => htail_val (hdel s1 s2) (hh_cont s1 s2) (hh_norm_le s1 s2))

end LowerB1b

end FerroHelix

import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.FreeBoson

namespace Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit

open scoped BigOperators
open Filter Topology MeasureTheory
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section

abbrev KLat := Fin 3 → ℤ

def epsK (k : KLat) : ℝ := 2 * Real.pi ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2

def phiFactor (v : ℝ) (k : KLat) : ℂ :=
  if k = 0 then (1 : ℂ) else
    Complex.exp (-Complex.I * ((v / epsK k : ℝ) : ℂ)) / (1 - Complex.I * ((v / epsK k : ℝ) : ℂ))

def phi (v : ℝ) : ℂ := ∏' k : KLat, phiFactor v k

def fLim (z : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ v : ℝ, (Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) * phi v).re

/-! ### Part 1: Exact log-factor, `HasProd` for `phi`, rapid decay, and `ContDiff ℝ ⊤ fLim` -/

lemma epsK_ge_two_pi_sq {k : KLat} (hk : k ≠ 0) : 2 * Real.pi ^ 2 ≤ epsK k := by
  unfold epsK
  have h1 : (1 : ℝ) ≤ ∑ i : Fin 3, (k i : ℝ) ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, k i ≠ 0 := by
      by_contra hall; push Not at hall; exact hk (funext hall)
    have hki : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (k i) ^ 2 := by
        have := pow_ne_zero 2 hi; have := sq_nonneg (k i); omega
      exact_mod_cast this
    exact hki.trans (Finset.single_le_sum (f := fun j : Fin 3 => (k j : ℝ) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  nlinarith [Real.pi_pos]

lemma epsK_pos {k : KLat} (hk : k ≠ 0) : 0 < epsK k :=
  lt_of_lt_of_le (by positivity) (epsK_ge_two_pi_sq hk)

/-- Explicit logarithm of `exp(-i y) / (1 - i y)` valid for all `y : ℝ` without branch cuts. -/
def logFactor (y : ℝ) : ℂ :=
  ((-(1 / 2 : ℝ) * Real.log (1 + y ^ 2) : ℝ) : ℂ) + Complex.I * ((Real.arctan y - y : ℝ) : ℂ)

lemma cexp_logFactor (y : ℝ) :
    Complex.exp (logFactor y) = Complex.exp (-Complex.I * (y : ℂ)) / (1 - Complex.I * (y : ℂ)) := by
  have hden_ne : (1 - Complex.I * (y : ℂ)) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
  rw [eq_div_iff hden_ne]
  unfold logFactor
  rw [Complex.exp_add, ← Complex.ofReal_exp, mul_assoc]
  have hphase : Complex.exp (Complex.I * ((Real.arctan y - y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.arctan y : ℝ) : ℂ)) * Complex.exp (-Complex.I * (y : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hphase]
  have hcos : Real.cos (Real.arctan y) = (Real.sqrt (1 + y ^ 2))⁻¹ := by
    rw [Real.cos_arctan, one_div]
  have hsin : Real.sin (Real.arctan y) = y / Real.sqrt (1 + y ^ 2) := Real.sin_arctan y
  have h1y_pos : 0 < 1 + y ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr h1y_pos
  have hexp_real : Real.exp (-(1 / 2 : ℝ) * Real.log (1 + y ^ 2)) = (Real.sqrt (1 + y ^ 2))⁻¹ := by
    rw [neg_mul, Real.exp_neg, ← Real.log_rpow h1y_pos,
      Real.exp_log (Real.rpow_pos_of_pos h1y_pos _), ← Real.sqrt_eq_rpow]
  rw [hexp_real]
  have heuler : Complex.exp (Complex.I * ((Real.arctan y : ℝ) : ℂ)) =
      (((Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ) * (1 + Complex.I * (y : ℂ)) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    rw [div_eq_inv_mul, Complex.ofReal_mul]; ring
  rw [heuler]
  have hsq : (((Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ) =
      (((1 + y ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h1y_pos.le]
  have hprod : (1 + Complex.I * (y : ℂ)) * (1 - Complex.I * (y : ℂ)) = ((1 + y ^ 2 : ℝ) : ℂ) := by
    have : (1 + Complex.I * (y : ℂ)) * (1 - Complex.I * (y : ℂ)) = 1 - (Complex.I ^ 2) * (y : ℂ) ^ 2 := by ring
    rw [this, Complex.I_sq]; push_cast; ring
  calc (((Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ) * (1 + Complex.I * (y : ℂ)) *
          Complex.exp (-Complex.I * (y : ℂ)) * (1 - Complex.I * (y : ℂ)))
      = ((((Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ)) *
          ((1 + Complex.I * (y : ℂ)) * (1 - Complex.I * (y : ℂ))) * Complex.exp (-Complex.I * (y : ℂ)) := by ring
    _ = (((1 + y ^ 2)⁻¹ : ℝ) : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (y : ℂ)) := by rw [hsq, hprod]
    _ = Complex.exp (-Complex.I * (y : ℂ)) := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ h1y_pos.ne', Complex.ofReal_one, one_mul]

lemma abs_arctan_sub_le_sq (y : ℝ) : |Real.arctan y - y| ≤ y ^ 2 / 4 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.arctan x ∧ x - Real.arctan x ≤ x ^ 2 / 4 := by
    intro x hx
    have hmon1 : MonotoneOn (fun t : ℝ => t - Real.arctan t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_id.sub Real.continuous_arctan).continuousOn
      · exact (differentiable_id.sub Real.differentiable_arctan).differentiableOn
      · intro t _
        have hd : HasDerivAt (fun s : ℝ => s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t :=
          (hasDerivAt_id t).fun_sub (Real.hasDerivAt_arctan t)
        rw [hd.deriv, one_div]
        have h1 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        linarith
    have hmon2 : MonotoneOn (fun t : ℝ => t ^ 2 / 4 - (t - Real.arctan t)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_pow 2).div_const 4).sub (continuous_id.sub Real.continuous_arctan)).continuousOn
      · exact ((((differentiable_pow 2).div_const 4).sub (differentiable_id.sub Real.differentiable_arctan))).differentiableOn
      · intro t ht
        have ht0 : 0 ≤ t := (Set.mem_Ioi.mp (by rwa [interior_Ici] at ht)).le
        have hd : HasDerivAt (fun s : ℝ => s ^ 2 / 4 - (s - Real.arctan s))
            (t / 2 - (1 - (1 + t ^ 2)⁻¹)) t := by
          have d1 : HasDerivAt (fun s : ℝ => s ^ 2 / 4) ((2 : ℕ) * t ^ (2 - 1) / 4) t :=
            (hasDerivAt_pow 2 t).div_const 4
          have d2 : HasDerivAt (fun s : ℝ => s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t :=
            (hasDerivAt_id t).fun_sub (Real.hasDerivAt_arctan t)
          convert d1.fun_sub d2 using 1; rw [one_div]; norm_num; ring
        rw [hd.deriv]
        have hpos : 0 < 1 + t ^ 2 := by positivity
        have hsub : t / 2 - (1 - (1 + t ^ 2)⁻¹) = t * (t - 1) ^ 2 / (2 * (1 + t ^ 2)) := by
          field_simp [hpos.ne']; ring
        rw [hsub]; positivity
    have h1 := hmon1 (Set.mem_Ici.mpr le_rfl) hx hx
    have h2 := hmon2 (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [Real.arctan_zero, sub_zero, zero_pow two_ne_zero, zero_div] at h1 h2
    exact ⟨h1, by linarith⟩
  rcases le_or_gt 0 y with hy | hy
  · have ⟨h1, h2⟩ := hnonneg y hy
    rw [abs_sub_comm, abs_of_nonneg h1]; exact h2
  · have ⟨h1, h2⟩ := hnonneg (-y) (by linarith)
    rw [Real.arctan_neg] at h1 h2
    have heq : Real.arctan y - y = -y - (-Real.arctan y) := by ring
    rw [heq, abs_of_nonneg h1]
    simpa [neg_sq] using h2

lemma norm_logFactor_le (y : ℝ) : ‖logFactor y‖ ≤ y ^ 2 := by
  unfold logFactor
  have h1 : ‖((-(1 / 2 : ℝ) * Real.log (1 + y ^ 2) : ℝ) : ℂ)‖ ≤ y ^ 2 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 1 + y ^ 2))]
    have hlog : Real.log (1 + y ^ 2) ≤ y ^ 2 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + y ^ 2)
      linarith
    linarith
  have h2 : ‖Complex.I * ((Real.arctan y - y : ℝ) : ℂ)‖ ≤ y ^ 2 / 4 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_arctan_sub_le_sq y
  calc ‖((-(1 / 2 : ℝ) * Real.log (1 + y ^ 2) : ℝ) : ℂ) + Complex.I * ((Real.arctan y - y : ℝ) : ℂ)‖
      ≤ ‖((-(1 / 2 : ℝ) * Real.log (1 + y ^ 2) : ℝ) : ℂ)‖ + ‖Complex.I * ((Real.arctan y - y : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ y ^ 2 / 2 + y ^ 2 / 4 := by linarith
    _ ≤ y ^ 2 := by nlinarith

lemma summable_logFactor (v : ℝ) :
    Summable (fun k : KLat => ‖if k = 0 then (0 : ℂ) else logFactor (v / epsK k)‖) := by
  have hbase := sum_int_rpow_neg_four_lt
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (hbase.mul_left (v ^ 2 / (2 * Real.pi ^ 2) ^ 2))
  split_ifs with hk
  · simp
  · refine (norm_logFactor_le (v / epsK k)).trans_eq ?_
    unfold epsK
    rw [div_pow, mul_pow, zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring

/-- Conclusion 2: Infinite product convergence `HasProd (phiFactor v) (phi v)` for all `v : ℝ`. -/
theorem hasProd_phi (v : ℝ) : HasProd (phiFactor v) (phi v) := by
  have hs_norm := summable_logFactor v
  have hs : Summable (fun k : KLat => if k = 0 then (0 : ℂ) else logFactor (v / epsK k)) :=
    hs_norm.of_norm
  have hprod : HasProd (Complex.exp ∘ fun k : KLat => if k = 0 then (0 : ℂ) else logFactor (v / epsK k))
      (Complex.exp (∑' k : KLat, if k = 0 then (0 : ℂ) else logFactor (v / epsK k))) :=
    hs.hasSum.cexp
  have hfun : (Complex.exp ∘ fun k : KLat => if k = 0 then (0 : ℂ) else logFactor (v / epsK k)) =
      phiFactor v := by
    funext k
    simp only [Function.comp_apply]
    unfold phiFactor
    split_ifs with hk
    · simp
    · exact cexp_logFactor (v / epsK k)
  rw [hfun] at hprod
  unfold phi
  rwa [hprod.tprod_eq]

lemma phi_eq_cexp_tsum (v : ℝ) :
    phi v = Complex.exp (∑' k : KLat, if k = 0 then (0 : ℂ) else logFactor (v / epsK k)) := by
  have hs := (summable_logFactor v).of_norm
  have hprod := hs.hasSum.cexp
  have hfun : (Complex.exp ∘ fun k : KLat => if k = 0 then (0 : ℂ) else logFactor (v / epsK k)) =
      phiFactor v := by
    funext k; simp only [Function.comp_apply]; unfold phiFactor
    split_ifs with hk <;> [simp; exact cexp_logFactor (v / epsK k)]
  rw [hfun] at hprod
  exact hprod.tprod_eq

lemma norm_phi_eq_exp_tsum (v : ℝ) :
    ‖phi v‖ = Real.exp (∑' k : KLat, if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2)) := by
  rw [phi_eq_cexp_tsum v, Complex.norm_exp]
  congr 1
  have hs := (summable_logFactor v).of_norm
  have hre := Complex.reCLM.hasSum hs.hasSum
  change Complex.reCLM (∑' k : KLat, if k = 0 then (0 : ℂ) else logFactor (v / epsK k)) = _
  rw [← hre.tsum_eq]
  congr 1; funext k
  split_ifs with hk
  · simp
  · simp only [logFactor, Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring

lemma norm_phi_le_one (v : ℝ) : ‖phi v‖ ≤ 1 := by
  rw [norm_phi_eq_exp_tsum v, Real.exp_le_one_iff]
  refine tsum_nonpos fun k => ?_
  split_ifs with hk
  · exact le_rfl
  · have hlog : 0 ≤ Real.log (1 + (v / epsK k) ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg (v / epsK k)])
    linarith

/-- Rapid decay of `phi`: for every `m : ℕ`, `‖phi v‖ ≤ C_m * (1 + |v|)^{-m}`. -/
lemma norm_phi_rapid_decay (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ‖phi v‖ ≤ C * (1 + |v|) ^ (-(m : ℝ)) := by
  -- Use the `m` distinct lattice points `k_r = (r + 1, 0, 0)` for `r ∈ Finset.range m`!
  let mode : ℕ → KLat := fun r i => if i = 0 then ((r + 1 : ℕ) : ℤ) else 0
  have hmode_inj : Function.Injective mode := by
    intro r₁ r₂ h
    have := congr_fun h 0
    simp only [mode, ↓reduceIte] at this
    have h1 : r₁ + 1 = r₂ + 1 := by exact_mod_cast this
    omega
  have hmode_ne0 : ∀ r : ℕ, mode r ≠ 0 := by
    intro r h
    have := congr_fun h 0
    simp [mode] at this
    omega
  set S : Finset KLat := (Finset.range m).image mode
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ hmode_inj, Finset.card_range]
  set Emax : ℝ := 2 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2
  have hEmax_pos : 0 < Emax := by positivity
  have heps_le : ∀ k ∈ S, epsK k ≤ Emax := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
    have hrm : r < m := Finset.mem_range.mp hr
    unfold epsK Emax
    have hsum : ∑ i : Fin 3, (mode r i : ℝ) ^ 2 = ((r + 1 : ℕ) : ℝ) ^ 2 := by
      simp [mode]
    rw [hsum]
    have hrle : ((r + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ m + 1)
    have hsq : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hrle 2
    nlinarith [Real.pi_pos]
  set C1 : ℝ := Real.sqrt 2 * max 1 Emax
  have hC1_pos : 0 < C1 := by positivity
  refine ⟨C1 ^ m, pow_pos hC1_pos m, fun v => ?_⟩
  rw [norm_phi_eq_exp_tsum v]
  have hs_real : Summable (fun k : KLat => if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2)) := by
    have hre := Complex.reCLM.summable ((summable_logFactor v).of_norm)
    refine hre.congr fun k => ?_
    split_ifs with hk
    · simp
    · simp only [logFactor, Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
  have hneg_le : (∑' k : KLat, if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2)) ≤
      ∑ k ∈ S, (if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2)) := by
    have hpos_sum := hs_real.neg.sum_le_tsum S (fun k _ => by
      split_ifs with hk
      · simp
      · have := Real.log_nonneg (by nlinarith [sq_nonneg (v / epsK k)] : (1 : ℝ) ≤ 1 + (v / epsK k) ^ 2)
        linarith)
    rw [Finset.sum_neg_distrib, tsum_neg] at hpos_sum
    linarith
  have hexp_le : Real.exp (∑ k ∈ S, if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2)) ≤
      ∏ k ∈ S, (C1 * (1 + |v|)⁻¹) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) fun k hk => ?_
    rcases Finset.mem_image.mp hk with ⟨r, _, rfl⟩
    have hne : mode r ≠ 0 := hmode_ne0 r
    simp only [hne, ↓reduceIte]
    have h1y_pos : 0 < 1 + (v / epsK (mode r)) ^ 2 := by positivity
    have heq : Real.exp (-(1 / 2 : ℝ) * Real.log (1 + (v / epsK (mode r)) ^ 2)) =
        (Real.sqrt (1 + (v / epsK (mode r)) ^ 2))⁻¹ := by
      rw [neg_mul, Real.exp_neg, ← Real.log_rpow h1y_pos,
        Real.exp_log (Real.rpow_pos_of_pos h1y_pos _), ← Real.sqrt_eq_rpow]
    rw [heq]
    have h1v_pos : 0 < 1 + |v| := by positivity
    have hfac : 1 + |v| ≤ C1 * Real.sqrt (1 + (v / epsK (mode r)) ^ 2) := by
      have hsq_le : (1 + |v|) ^ 2 ≤ 2 * (max 1 Emax) ^ 2 * (1 + (v / epsK (mode r)) ^ 2) := by
        have hE : epsK (mode r) ≤ max 1 Emax := (heps_le _ hk).trans (le_max_right 1 Emax)
        have hEpos : 0 < epsK (mode r) := epsK_pos hne
        have h1M : 1 ≤ max 1 Emax := le_max_left 1 Emax
        have hv_le : |v| / max 1 Emax ≤ |v| / epsK (mode r) :=
          div_le_div_of_nonneg_left (abs_nonneg v) hEpos hE
        have hv2 : v ^ 2 ≤ (max 1 Emax) ^ 2 * (v / epsK (mode r)) ^ 2 := by
          have h1 : (|v| / max 1 Emax) ^ 2 ≤ (|v| / epsK (mode r)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hv_le 2
          rw [div_pow, div_pow, sq_abs] at h1
          have hMpos : 0 < (max 1 Emax) ^ 2 := by positivity
          have h2 := (div_le_iff₀ hMpos).mp h1
          rw [div_pow]
          linarith
        have h12 : (1 : ℝ) ≤ (max 1 Emax) ^ 2 := by nlinarith
        have hcs : (1 + |v|) ^ 2 ≤ 2 * (1 + v ^ 2) := by
          have : 0 ≤ (1 - |v|) ^ 2 := sq_nonneg _
          nlinarith [sq_abs v]
        nlinarith
      have hsqrt_le := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq h1v_pos.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ max 1 Emax)] at hsqrt_le
      simpa [C1, mul_assoc] using hsqrt_le
    rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr h1y_pos)]
    have hdiv : 1 ≤ C1 * (1 + |v|)⁻¹ * Real.sqrt (1 + (v / epsK (mode r)) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hfac (inv_pos.mpr h1v_pos).le
      rw [inv_mul_cancel₀ h1v_pos.ne'] at h1
      linarith
    exact hdiv
  calc Real.exp (∑' k : KLat, if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2))
      ≤ Real.exp (∑ k ∈ S, if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2)) :=
        Real.exp_le_exp.mpr hneg_le
    _ ≤ ∏ k ∈ S, (C1 * (1 + |v|)⁻¹) := hexp_le
    _ = (C1 * (1 + |v|)⁻¹) ^ m := by rw [Finset.prod_const, hS_card]
    _ = C1 ^ m * (1 + |v|) ^ (-(m : ℝ)) := by
        rw [mul_pow, inv_pow, ← Real.rpow_natCast (1 + |v|) m, ← Real.rpow_neg (by positivity)]

lemma continuous_phi : Continuous phi := by
  rw [show phi = fun v => Complex.exp (∑' k : KLat, if k = 0 then (0 : ℂ) else logFactor (v / epsK k))
    from funext phi_eq_cexp_tsum]
  refine Complex.continuous_exp.comp ?_
  rw [continuous_iff_continuousAt]
  intro v₀
  -- On `|v - v₀| < 1`, `‖logFactor (v / epsK k)‖ ≤ (|v₀| + 1)² / (epsK k)²` (uniformly summable)!
  set M : ℝ := |v₀| + 1
  have hcont_k : ∀ k : KLat, ContinuousOn (fun v : ℝ => if k = 0 then (0 : ℂ) else logFactor (v / epsK k))
      (Metric.ball v₀ 1) := by
    intro k
    split_ifs with hk
    · exact continuousOn_const
    · have hcont : Continuous (fun v : ℝ => logFactor (v / epsK k)) := by
        unfold logFactor
        have h1 : Continuous (fun v : ℝ => -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2)) :=
          continuous_const.mul (Continuous.log (continuous_const.add ((continuous_id.div_const _).pow 2)) fun v => by positivity)
        have h2 : Continuous (fun v : ℝ => Real.arctan (v / epsK k) - v / epsK k) :=
          (Real.continuous_arctan.comp (continuous_id.div_const _)).sub (continuous_id.div_const _)
        exact (Complex.continuous_ofReal.comp h1).add (continuous_const.mul (Complex.continuous_ofReal.comp h2))
      exact hcont.continuousOn
  have hbound : ∀ k : KLat, ∀ v ∈ Metric.ball v₀ 1,
      ‖if k = 0 then (0 : ℂ) else logFactor (v / epsK k)‖ ≤
        (M ^ 2 / (2 * Real.pi ^ 2) ^ 2) * (if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) := by
    intro k v hv
    split_ifs with hk
    · simp
    · have hvM : |v| ≤ M := by
        have hd : |v - v₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hv
        have := abs_sub_abs_le_abs_sub v v₀
        dsimp [M]; linarith
      have hv2 : v ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hvM 2
      refine (norm_logFactor_le (v / epsK k)).trans ?_
      have heq : M ^ 2 / (2 * Real.pi ^ 2) ^ 2 * (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ) =
          (M / epsK k) ^ 2 := by
        unfold epsK
        rw [div_pow, mul_pow, zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      rw [heq, div_pow, div_pow]
      exact div_le_div_of_nonneg_right hv2 (sq_nonneg _)
  have hcont_on := continuousOn_tsum hcont_k (sum_int_rpow_neg_four_lt.mul_left _) hbound
  exact hcont_on.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))

lemma integrable_inv_one_add_abs_sq : Integrable (fun v : ℝ => (1 + |v|) ^ (-(2 : ℝ))) volume := by
  have h1 : Integrable (fun v : ℝ => (1 + v ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  refine h1.mono' (Continuous.aestronglyMeasurable (by
    exact (continuous_const.add continuous_abs).rpow_const fun v =>
      Or.inl (by positivity : (0 : ℝ) < 1 + |v|).ne')) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : 1 + v ^ 2 ≤ (1 + |v|) ^ 2 := by
    have : 0 ≤ 2 * |v| := by positivity
    nlinarith [sq_abs v]
  rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact inv_anti₀ (by positivity) hle

lemma integrable_pow_mul_phi (n : ℕ) :
    Integrable (fun v : ℝ => |v| ^ n * ‖phi v‖) volume := by
  obtain ⟨C, hC, hdec⟩ := norm_phi_rapid_decay (n + 2)
  refine (integrable_inv_one_add_abs_sq.const_mul C).mono'
    (((continuous_abs.pow n).mul continuous_phi.norm).aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := hdec v
  have hv_le : |v| ^ n ≤ (1 + |v|) ^ n := pow_le_pow_left₀ (abs_nonneg v) (by linarith) n
  have hpos : 0 < 1 + |v| := by positivity
  calc |v| ^ n * ‖phi v‖
      ≤ (1 + |v|) ^ n * (C * (1 + |v|) ^ (-((n + 2 : ℕ) : ℝ))) :=
        mul_le_mul hv_le h1 (norm_nonneg _) (by positivity)
    _ = C * ((1 + |v|) ^ (n : ℝ) * (1 + |v|) ^ (-((n + 2 : ℕ) : ℝ))) := by
        rw [Real.rpow_natCast]; ring
    _ = C * (1 + |v|) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hpos]; congr 2; push_cast; ring

/-- `n`-th derivative integrand for `fLim`. -/
def fLimDeriv (n : ℕ) (z : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ v : ℝ,
    ((-Complex.I * (v : ℂ)) ^ n * Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) * phi v).re

lemma fLimDeriv_zero : fLimDeriv 0 = fLim := by
  funext z; simp [fLimDeriv, fLim]

lemma hasDerivAt_fLimDeriv (n : ℕ) (z : ℝ) :
    HasDerivAt (fLimDeriv n) (fLimDeriv (n + 1) z) z := by
  unfold fLimDeriv
  refine HasDerivAt.const_mul (2 * Real.pi)⁻¹ ?_
  let F : ℝ → ℝ → ℝ := fun w v =>
    ((-Complex.I * (v : ℂ)) ^ n * Complex.exp (-Complex.I * ((v * w : ℝ) : ℂ)) * phi v).re
  let F' : ℝ → ℝ → ℝ := fun w v =>
    ((-Complex.I * (v : ℂ)) ^ (n + 1) * Complex.exp (-Complex.I * ((v * w : ℝ) : ℂ)) * phi v).re
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) volume :=
    Eventually.of_forall fun w => by
      have hcont : Continuous (F w) := by
        refine Complex.continuous_re.comp ?_
        have h1 : Continuous (fun v : ℝ => (-Complex.I * (v : ℂ)) ^ n) :=
          (continuous_const.mul Complex.continuous_ofReal).pow n
        have h2 : Continuous (fun v : ℝ => Complex.exp (-Complex.I * ((v * w : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
        exact (h1.mul h2).mul continuous_phi
      exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F z) volume := by
    refine (integrable_pow_mul_phi n).mono' (by
      have hcont : Continuous (F z) := by
        refine Complex.continuous_re.comp ?_
        have h1 : Continuous (fun v : ℝ => (-Complex.I * (v : ℂ)) ^ n) :=
          (continuous_const.mul Complex.continuous_ofReal).pow n
        have h2 : Continuous (fun v : ℝ => Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
        exact (h1.mul h2).mul continuous_phi
      exact hcont.aestronglyMeasurable) ?_
    filter_upwards with v
    have hnorm : ‖F z v‖ ≤ ‖(-Complex.I * (v : ℂ)) ^ n * Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) * phi v‖ :=
      Complex.abs_re_le_norm _
    refine hnorm.trans_eq ?_
    have hexp1 : ‖Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ))‖ = 1 := by
      have : -Complex.I * ((v * z : ℝ) : ℂ) = ((-(v * z) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, hexp1, mul_one]
  have hF'_meas : AEStronglyMeasurable (F' z) volume := by
    have hcont : Continuous (F' z) := by
      refine Complex.continuous_re.comp ?_
      have h1 : Continuous (fun v : ℝ => (-Complex.I * (v : ℂ)) ^ (n + 1)) :=
        (continuous_const.mul Complex.continuous_ofReal).pow (n + 1)
      have h2 : Continuous (fun v : ℝ => Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
      exact (h1.mul h2).mul continuous_phi
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ v : ℝ ∂volume, ∀ w ∈ Metric.ball z 1, ‖F' w v‖ ≤ |v| ^ (n + 1) * ‖phi v‖ := by
    filter_upwards with v w _
    have hnorm : ‖F' w v‖ ≤ ‖(-Complex.I * (v : ℂ)) ^ (n + 1) * Complex.exp (-Complex.I * ((v * w : ℝ) : ℂ)) * phi v‖ :=
      Complex.abs_re_le_norm _
    refine hnorm.trans_eq ?_
    have hexp1 : ‖Complex.exp (-Complex.I * ((v * w : ℝ) : ℂ))‖ = 1 := by
      have : -Complex.I * ((v * w : ℝ) : ℂ) = ((-(v * w) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, hexp1, mul_one]
  have hderiv : ∀ᵐ v : ℝ ∂volume, ∀ w ∈ Metric.ball z 1, HasDerivAt (fun x => F x v) (F' w v) w := by
    filter_upwards with v w _
    have hlin : HasDerivAt (fun x : ℝ => -Complex.I * ((v * x : ℝ) : ℂ)) (-Complex.I * (v : ℂ)) w := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) w := Complex.ofRealCLM.hasDerivAt
      have h2 := h1.const_mul (-Complex.I * (v : ℂ))
      convert h2 using 1
      · funext x; push_cast; ring
      · ring
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * ((v * x : ℝ) : ℂ)))
        (Complex.exp (-Complex.I * ((v * w : ℝ) : ℂ)) * (-Complex.I * (v : ℂ))) w :=
      HasDerivAt.cexp hlin
    have hmul := (hexp.const_mul ((-Complex.I * (v : ℂ)) ^ n)).mul_const (phi v)
    have hre : HasDerivAt (fun x => F x v)
        (Complex.reCLM ((-Complex.I * (v : ℂ)) ^ n *
          (Complex.exp (-Complex.I * ((v * w : ℝ) : ℂ)) * (-Complex.I * (v : ℂ))) * phi v)) w :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt w hmul
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply, F', pow_succ]
    congr 1; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z (by norm_num))
    hF_meas hF_int hF'_meas hbound (integrable_pow_mul_phi (n + 1)) hderiv).2

/-- Exponential decay of `phi`: `‖phi v‖ ≤ exp (2 * 10^10) * exp (-2 * |v|)` for all `v : ℝ`. -/
lemma norm_phi_exp_decay (v : ℝ) :
    ‖phi v‖ ≤ Real.exp (2 * (10 : ℝ) ^ 10) * Real.exp (-2 * |v|) := by
  by_cases hv : |v| < (10 : ℝ) ^ 10
  · refine (norm_phi_le_one v).trans ?_
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  · push Not at hv
    set K : ℕ := Nat.floor (Real.sqrt (|v| / (6 * Real.pi ^ 2)))
    set I : Finset ℤ := Finset.Icc (1 : ℤ) (K : ℤ)
    set S : Finset KLat := Fintype.piFinset fun _ : Fin 3 => I
    have hI_card : I.card = K := by
      dsimp [I]; rw [Int.card_Icc]; omega
    have hS_card : S.card = K ^ 3 := by
      dsimp [S]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hI_card]
    have hs_real : Summable (fun k : KLat => if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2)) := by
      have hre := Complex.reCLM.summable ((summable_logFactor v).of_norm)
      refine hre.congr fun k => ?_
      split_ifs with hk
      · simp
      · simp only [logFactor, Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
        ring
    have hneg_le : (∑' k : KLat, if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2)) ≤
        ∑ k ∈ S, (if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2)) := by
      have hpos_sum := hs_real.neg.sum_le_tsum S (fun k _ => by
        split_ifs with hk
        · simp
        · have := Real.log_nonneg (by nlinarith [sq_nonneg (v / epsK k)] : (1 : ℝ) ≤ 1 + (v / epsK k) ^ 2)
          linarith)
      rw [Finset.sum_neg_distrib, tsum_neg] at hpos_sum
      linarith
    have hterm_le : ∀ k ∈ S,
        (if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2)) ≤
          -(1 / 2 : ℝ) * Real.log 2 := by
      intro k hk
      have hmem : ∀ i : Fin 3, (1 : ℤ) ≤ k i ∧ k i ≤ (K : ℤ) := fun i =>
        Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hk) i)
      have hne : k ≠ 0 := by
        intro h0
        have h1 := (hmem 0).1
        rw [h0] at h1
        norm_num at h1
      simp only [hne, ↓reduceIte]
      have heps_le_v : epsK k ≤ |v| := by
        have hsum_le : ∑ i : Fin 3, (k i : ℝ) ^ 2 ≤ 3 * (K : ℝ) ^ 2 := by
          have h1 : ∀ i : Fin 3, (k i : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := fun i => by
            have hlo : (0 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast (le_trans (by norm_num : (0 : ℤ) ≤ 1) (hmem i).1)
            have hhi : (k i : ℝ) ≤ (K : ℝ) := by exact_mod_cast (hmem i).2
            exact pow_le_pow_left₀ hlo hhi 2
          calc ∑ i : Fin 3, (k i : ℝ) ^ 2
              ≤ ∑ _i : Fin 3, (K : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => h1 i
            _ = 3 * (K : ℝ) ^ 2 := by simp
        have hK_le : (K : ℝ) ≤ Real.sqrt (|v| / (6 * Real.pi ^ 2)) :=
          Nat.floor_le (Real.sqrt_nonneg _)
        have hK2 : (K : ℝ) ^ 2 ≤ |v| / (6 * Real.pi ^ 2) := by
          calc (K : ℝ) ^ 2
              ≤ (Real.sqrt (|v| / (6 * Real.pi ^ 2))) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2
            _ = |v| / (6 * Real.pi ^ 2) := Real.sq_sqrt (by positivity)
        have h6pi : 0 < 6 * Real.pi ^ 2 := by positivity
        unfold epsK
        have hmul : 6 * Real.pi ^ 2 * (K : ℝ) ^ 2 ≤ |v| := by
          calc 6 * Real.pi ^ 2 * (K : ℝ) ^ 2
              ≤ 6 * Real.pi ^ 2 * (|v| / (6 * Real.pi ^ 2)) :=
                mul_le_mul_of_nonneg_left hK2 h6pi.le
            _ = |v| := mul_div_cancel₀ _ h6pi.ne'
        nlinarith [Real.pi_pos]
      have h1_le_ratio : 1 ≤ (v / epsK k) ^ 2 := by
        have heps_pos : 0 < epsK k := epsK_pos hne
        have habs : 1 ≤ |v / epsK k| := by
          rw [abs_div, abs_of_pos heps_pos, one_le_div heps_pos]
          exact heps_le_v
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) habs 2
        simpa [sq_abs] using hsq
      have hlog : Real.log 2 ≤ Real.log (1 + (v / epsK k) ^ 2) :=
        Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hsum_le : (∑ k ∈ S, if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2)) ≤
        -((K : ℝ) ^ 3 * (Real.log 2 / 2)) := by
      calc (∑ k ∈ S, if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2))
          ≤ ∑ _k ∈ S, (-(1 / 2 : ℝ) * Real.log 2) := Finset.sum_le_sum hterm_le
        _ = (S.card : ℝ) * (-(1 / 2 : ℝ) * Real.log 2) := by simp
        _ = -((K : ℝ) ^ 3 * (Real.log 2 / 2)) := by rw [hS_card, Nat.cast_pow]; ring
    have hpi_sq : 6 * Real.pi ^ 2 ≤ 64 := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
      nlinarith
    have hsqrt_v : (10 : ℝ) ^ 5 ≤ Real.sqrt |v| := by
      calc (10 : ℝ) ^ 5 = Real.sqrt (((10 : ℝ) ^ 5) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt |v| := Real.sqrt_le_sqrt (by norm_num at hv ⊢; linarith)
    have hsqrt_div : Real.sqrt |v| / 8 ≤ Real.sqrt (|v| / (6 * Real.pi ^ 2)) := by
      have h1 : |v| / 64 ≤ |v| / (6 * Real.pi ^ 2) :=
        div_le_div_of_nonneg_left (abs_nonneg v) (by positivity) hpi_sq
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_div (abs_nonneg v), show Real.sqrt 64 = 8 by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      exact h2
    have hK_ge : Real.sqrt |v| / 16 ≤ (K : ℝ) := by
      have hlt : Real.sqrt (|v| / (6 * Real.pi ^ 2)) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hK3_ge : 24 * |v| ≤ (K : ℝ) ^ 3 := by
      have h1 : (Real.sqrt |v| / 16) ^ 3 ≤ (K : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hK_ge 3
      have h2 : (Real.sqrt |v| / 16) ^ 3 = |v| * Real.sqrt |v| / 4096 := by
        rw [div_pow, pow_succ, Real.sq_sqrt (abs_nonneg v)]; norm_num
      rw [h2] at h1
      have h3 : 24 * |v| ≤ |v| * Real.sqrt |v| / 4096 := by
        have hv0 : 0 ≤ |v| := abs_nonneg v
        nlinarith
      exact h3.trans h1
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; exact hexp1
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hlt := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp_half
      rw [Real.log_exp] at hlt
      exact hlt.le
    have hfinal_exp : -((K : ℝ) ^ 3 * (Real.log 2 / 2)) ≤ -2 * |v| := by
      have hK3_nn : 0 ≤ (K : ℝ) ^ 3 := by positivity
      have hmul : 24 * |v| * (1 / 4 : ℝ) ≤ (K : ℝ) ^ 3 * (Real.log 2 / 2) :=
        mul_le_mul hK3_ge (by linarith) (by norm_num) hK3_nn
      linarith
    rw [norm_phi_eq_exp_tsum v]
    calc Real.exp (∑' k : KLat, if k = 0 then (0 : ℝ) else -(1 / 2 : ℝ) * Real.log (1 + (v / epsK k) ^ 2))
        ≤ Real.exp (-2 * |v|) := Real.exp_le_exp.mpr ((hneg_le.trans hsum_le).trans hfinal_exp)
      _ = 1 * Real.exp (-2 * |v|) := (one_mul _).symm
      _ ≤ Real.exp (2 * (10 : ℝ) ^ 10) * Real.exp (-2 * |v|) :=
          mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (Real.exp_nonneg _)

lemma integrable_exp_abs_mul_phi :
    Integrable (fun v : ℝ => Real.exp |v| * ‖phi v‖) volume := by
  refine (integrable_inv_one_add_abs_sq.const_mul (2 * Real.exp (2 * (10 : ℝ) ^ 10))).mono'
    (((Real.continuous_exp.comp continuous_abs).mul continuous_phi.norm).aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (by positivity)]
  have hdec := norm_phi_exp_decay v
  have hexp_inv : Real.exp (-|v|) ≤ 2 * (1 + |v|) ^ (-(2 : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg v) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hpoly : (1 + |v|) ^ 2 / 2 ≤ Real.exp |v| := by nlinarith [sq_abs v]
    have h1v_pos : 0 < 1 + |v| := by positivity
    rw [Real.exp_neg, Real.rpow_neg h1v_pos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (1 + |v|) ^ 2 / 2) hpoly
    rw [inv_div] at hinv
    simpa [div_eq_mul_inv] using hinv
  calc Real.exp |v| * ‖phi v‖
      ≤ Real.exp |v| * (Real.exp (2 * (10 : ℝ) ^ 10) * Real.exp (-2 * |v|)) :=
        mul_le_mul_of_nonneg_left hdec (Real.exp_nonneg _)
    _ = Real.exp (2 * (10 : ℝ) ^ 10) * (Real.exp |v| * Real.exp (-2 * |v|)) := by ring
    _ = Real.exp (2 * (10 : ℝ) ^ 10) * Real.exp (-|v|) := by
        rw [← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (2 * (10 : ℝ) ^ 10) * (2 * (1 + |v|) ^ (-(2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_inv (Real.exp_nonneg _)
    _ = 2 * Real.exp (2 * (10 : ℝ) ^ 10) * (1 + |v|) ^ (-(2 : ℝ)) := by ring

/-- Conclusion 3a: `fLim` is real-analytic (`C^ω`, hence `ContDiff ℝ ⊤ fLim` in Mathlib 4.36). -/
theorem contDiff_fLim : ContDiff ℝ ⊤ fLim := by
  have han : AnalyticOnNhd ℝ fLim Set.univ := by
    intro z₀ _
    let c : ℕ → ℝ := fun n => fLimDeriv n z₀ / (n.factorial : ℝ)
    let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
    refine ⟨p, (1 : ENNReal), ?_⟩
    have hr_le : (1 : ENNReal) ≤ p.radius := by
      set M : ℝ := (2 * Real.pi)⁻¹ * ∫ v : ℝ, Real.exp |v| * ‖phi v‖
      have hbd := p.le_radius_of_bound M (r := (1 : NNReal)) fun n => by
        rw [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm,
          Real.norm_eq_abs]
        dsimp [c, fLimDeriv]
        rw [abs_div, Nat.abs_cast,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
          mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hterm_le : ∀ v : ℝ, |v| ^ n / (n.factorial : ℝ) ≤ Real.exp |v| := fun v => by
          have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg v) (n + 1)
          exact (Finset.single_le_sum (f := fun i => |v| ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans hsum
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
        have hle_int : |∫ v : ℝ, ((-Complex.I * (v : ℂ)) ^ n *
            Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v).re| ≤
            ∫ v : ℝ, |v| ^ n * ‖phi v‖ := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ (integrable_pow_mul_phi n) fun v => ?_)
          · exact (integrable_pow_mul_phi n).mono' (by
              have hc : Continuous (fun v : ℝ =>
                  ((-Complex.I * (v : ℂ)) ^ n *
                    Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v).re) :=
                Complex.continuous_re.comp (((continuous_const.mul Complex.continuous_ofReal).pow n |>.mul
                  (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                    (continuous_id.mul continuous_const))))).mul continuous_phi)
              exact hc.norm.aestronglyMeasurable) (Eventually.of_forall fun v => by
                rw [norm_norm]
                refine (Complex.abs_re_le_norm _).trans_eq ?_
                have hexp1 : ‖Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ))‖ = 1 := by
                  have : -Complex.I * ((v * z₀ : ℝ) : ℂ) = ((-(v * z₀) : ℝ) : ℂ) * Complex.I := by push_cast; ring
                  rw [this, Complex.norm_exp_ofReal_mul_I]
                rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
                  Complex.norm_real, Real.norm_eq_abs, hexp1, mul_one])
          · refine (Complex.abs_re_le_norm _).trans_eq ?_
            have hexp1 : ‖Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ))‖ = 1 := by
              have : -Complex.I * ((v * z₀ : ℝ) : ℂ) = ((-(v * z₀) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs, hexp1, mul_one]
        have hmono : ∫ v : ℝ, |v| ^ n * ‖phi v‖ ≤
            (∫ v : ℝ, Real.exp |v| * ‖phi v‖) * (n.factorial : ℝ) := by
          rw [← integral_mul_const]
          refine integral_mono (integrable_pow_mul_phi n)
            (integrable_exp_abs_mul_phi.mul_const _) fun v => ?_
          have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp (hterm_le v)
          have hmul := mul_le_mul_of_nonneg_right h1 (norm_nonneg (phi v))
          linarith
        exact hle_int.trans hmono
      simpa using hbd
    refine ⟨hr_le, zero_lt_one, ?_⟩
    intro y hy
    have hy1 : |y| < 1 := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
      have : ‖y‖₊ < (1 : NNReal) := by exact_mod_cast hy
      simpa [Real.norm_eq_abs] using (show ‖y‖ < 1 from this)
    have hsum_int : HasSum
        (fun n : ℕ => ∫ v : ℝ,
          (((-Complex.I * (v : ℂ)) ^ n * Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v).re /
            (n.factorial : ℝ)) * y ^ n)
        (∫ v : ℝ, (Complex.exp (-Complex.I * ((v * (z₀ + y) : ℝ) : ℂ)) * phi v).re) := by
      refine hasSum_integral_of_dominated_convergence
        (fun n v => (|v| ^ n / (n.factorial : ℝ)) * ‖phi v‖) ?_ ?_ ?_ ?_ ?_
      · intro n
        have hc : Continuous (fun v : ℝ =>
            (((-Complex.I * (v : ℂ)) ^ n * Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v).re /
              (n.factorial : ℝ)) * y ^ n) :=
          ((Complex.continuous_re.comp (((continuous_const.mul Complex.continuous_ofReal).pow n |>.mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_id.mul continuous_const))))).mul continuous_phi)).div_const _).mul continuous_const
        exact hc.aestronglyMeasurable
      · intro n
        filter_upwards with v
        rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_pow]
        have hre_le : |((-Complex.I * (v : ℂ)) ^ n *
            Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v).re| ≤ |v| ^ n * ‖phi v‖ := by
          refine (Complex.abs_re_le_norm _).trans_eq ?_
          have hexp1 : ‖Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ))‖ = 1 := by
            have : -Complex.I * ((v * z₀ : ℝ) : ℂ) = ((-(v * z₀) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, hexp1, mul_one]
        have hy_pow : |y| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg y) hy1.le
        calc |((-Complex.I * (v : ℂ)) ^ n * Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v).re| /
              (n.factorial : ℝ) * |y| ^ n
            ≤ (|v| ^ n * ‖phi v‖) / (n.factorial : ℝ) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hre_le (by positivity)) hy_pow (by positivity) (by positivity)
          _ = (|v| ^ n / (n.factorial : ℝ)) * ‖phi v‖ := by ring
      · filter_upwards with v
        have hs : HasSum (fun n : ℕ => |v| ^ n / (n.factorial : ℝ)) (Real.exp |v|) := by
          simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp |v|
        exact (hs.mul_right ‖phi v‖).summable
      · have htsum_eq : (fun v : ℝ => ∑' n : ℕ, (|v| ^ n / (n.factorial : ℝ)) * ‖phi v‖) =
            fun v : ℝ => Real.exp |v| * ‖phi v‖ := by
          funext v
          have hs : HasSum (fun n : ℕ => |v| ^ n / (n.factorial : ℝ)) (Real.exp |v|) := by
            simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp |v|
          exact (hs.mul_right ‖phi v‖).tsum_eq
        rw [htsum_eq]
        exact integrable_exp_abs_mul_phi
      · filter_upwards with v
        have hexp_sum : HasSum (fun n : ℕ => (-Complex.I * (v : ℂ) * (y : ℂ)) ^ n / (n.factorial : ℂ))
            (Complex.exp (-Complex.I * (v : ℂ) * (y : ℂ))) := by
          simpa [Complex.exp_eq_exp_ℂ] using
            NormedSpace.expSeries_div_hasSum_exp (-Complex.I * (v : ℂ) * (y : ℂ))
        have hmul_sum := hexp_sum.mul_right (Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v)
        have hre_sum := Complex.reCLM.hasSum hmul_sum
        have hfun_eq : (fun n : ℕ =>
            Complex.reCLM ((-Complex.I * (v : ℂ) * (y : ℂ)) ^ n / (n.factorial : ℂ) *
              (Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v))) =
            fun n : ℕ =>
              (((-Complex.I * (v : ℂ)) ^ n * Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v).re /
                (n.factorial : ℝ)) * y ^ n := by
          funext n
          simp only [Complex.reCLM_apply]
          have h1 : (-Complex.I * (v : ℂ) * (y : ℂ)) ^ n / (n.factorial : ℂ) *
              (Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v) =
              ((-Complex.I * (v : ℂ)) ^ n * Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v) *
                (((y ^ n / (n.factorial : ℝ) : ℝ) : ℂ)) := by
            rw [mul_pow]; push_cast; ring
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          ring
        have hval_eq : Complex.reCLM (Complex.exp (-Complex.I * (v : ℂ) * (y : ℂ)) *
              (Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v)) =
            (Complex.exp (-Complex.I * ((v * (z₀ + y) : ℝ) : ℂ)) * phi v).re := by
          simp only [Complex.reCLM_apply]
          congr 1
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        rwa [hfun_eq, hval_eq] at hre_sum
    have hscaled := hsum_int.mul_left (2 * Real.pi)⁻¹
    have hfun_p : (fun n : ℕ =>
        (2 * Real.pi)⁻¹ * ∫ v : ℝ,
          (((-Complex.I * (v : ℂ)) ^ n * Complex.exp (-Complex.I * ((v * z₀ : ℝ) : ℂ)) * phi v).re /
            (n.factorial : ℝ)) * y ^ n) =
        fun n : ℕ => p n fun _ : Fin n => y := by
      funext n
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      dsimp [c, fLimDeriv]
      rw [integral_mul_const, integral_div]
      ring
    rwa [hfun_p] at hscaled
  exact han.contDiff

lemma fLim_abs_le (z : ℝ) : |fLim z| ≤ (2 * Real.pi)⁻¹ * ∫ v : ℝ, ‖phi v‖ := by
  unfold fLim
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_norm : Integrable (fun v : ℝ => ‖phi v‖) volume := by
    simpa using integrable_pow_mul_phi 0
  calc |∫ v : ℝ, (Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) * phi v).re|
      ≤ ∫ v : ℝ, ‖(Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) * phi v).re‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ v : ℝ, ‖phi v‖ := by
        refine integral_mono ?_ hint_norm fun v => ?_
        · exact ((Complex.continuous_re.comp ((Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).mul
            continuous_phi)).norm.aestronglyMeasurable |> fun hm =>
              hint_norm.mono' hm (Eventually.of_forall fun v => by
                rw [norm_norm]
                refine (Complex.abs_re_le_norm _).trans_eq ?_
                have hexp1 : ‖Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ))‖ = 1 := by
                  have : -Complex.I * ((v * z : ℝ) : ℂ) = ((-(v * z) : ℝ) : ℂ) * Complex.I := by push_cast; ring
                  rw [this, Complex.norm_exp_ofReal_mul_I]
                rw [norm_mul, hexp1, one_mul]))
        · refine (Complex.abs_re_le_norm _).trans_eq ?_
          have hexp1 : ‖Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ))‖ = 1 := by
            have : -Complex.I * ((v * z : ℝ) : ℂ) = ((-(v * z) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp1, one_mul]

lemma fLim_lipschitz : ∃ CL : ℝ, 0 < CL ∧ ∀ z₁ z₂ : ℝ, |fLim z₁ - fLim z₂| ≤ CL * |z₁ - z₂| := by
  set CL : ℝ := (2 * Real.pi)⁻¹ * (∫ v : ℝ, |v| * ‖phi v‖) + 1
  have hCL : 0 < CL := by
    have hnn : 0 ≤ ∫ v : ℝ, |v| * ‖phi v‖ := integral_nonneg fun v => by positivity
    dsimp [CL]; positivity
  refine ⟨CL, hCL, fun z₁ z₂ => ?_⟩
  have hderiv_bd : ∀ z : ℝ, ‖deriv fLim z‖ ≤ CL := by
    intro z
    have hd : deriv fLim z = fLimDeriv 1 z := by
      rw [← fLimDeriv_zero]; exact (hasDerivAt_fLimDeriv 0 z).deriv
    rw [hd, Real.norm_eq_abs]
    unfold fLimDeriv
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
    have hint1 : Integrable (fun v : ℝ => |v| * ‖phi v‖) volume := by
      simpa using integrable_pow_mul_phi 1
    have hle : |∫ v : ℝ, ((-Complex.I * (v : ℂ)) ^ 1 * Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) * phi v).re| ≤
        ∫ v : ℝ, |v| * ‖phi v‖ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ hint1 fun v => ?_)
      · exact hint1.mono' (by
          have hc : Continuous (fun v : ℝ =>
              ((-Complex.I * (v : ℂ)) ^ 1 * Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) * phi v).re) :=
            Complex.continuous_re.comp (((continuous_const.mul Complex.continuous_ofReal).pow 1 |>.mul
              (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_id.mul continuous_const))))).mul continuous_phi)
          exact hc.norm.aestronglyMeasurable) (Eventually.of_forall fun v => by
            rw [norm_norm]
            refine (Complex.abs_re_le_norm _).trans_eq ?_
            have hexp1 : ‖Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ))‖ = 1 := by
              have : -Complex.I * ((v * z : ℝ) : ℂ) = ((-(v * z) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, norm_mul, pow_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs, hexp1, mul_one])
      · refine (Complex.abs_re_le_norm _).trans_eq ?_
        have hexp1 : ‖Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ))‖ = 1 := by
          have : -Complex.I * ((v * z : ℝ) : ℂ) = ((-(v * z) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, pow_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, hexp1, mul_one]
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
    dsimp [CL]; linarith
  have hdiff : Differentiable ℝ fLim := fun z => by
    rw [← fLimDeriv_zero]; exact (hasDerivAt_fLimDeriv 0 z).differentiableAt
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hdiff z)
    (fun z _ => hderiv_bd z) convex_univ (Set.mem_univ z₂) (Set.mem_univ z₁)
  simpa [Real.norm_eq_abs] using hmvt

end
end Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit

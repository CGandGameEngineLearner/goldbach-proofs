import Mathlib
import Conjectures.Oeis.A002145.MiddleChi4Core

/- Explicit log-hat sums for chi4 and zeta and middle_mod4_1e12_to_1e18.
   Reuses Upper02..09 (Apache-2.0) and RhSchoenfeldPsi (Apache-2.0). -/

noncomputable section
open Real Complex MeasureTheory Filter Topology Set Finset ArithmeticFunction TernaryGoldbach.Explicit
open scoped ArithmeticFunction Interval

namespace A002145Mid

open A002145Poisson A002145Bin

theorem right_line_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    -(1 / (2 * π) : ℂ) * ∫ t : ℝ,
      logDeriv χ.LFunction ((3 / 2 : ℂ) + (t : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I) =
    ∑' m : ℕ, ((Λ m : ℂ) * χ (m : ZMod q) * (logHat c η m : ℂ)) := by
  have hint_m : Integrable (fun t : ℝ => ‖hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I)‖) := by
    refine (integrable_inv_one_add_sq.const_mul (c ^ (3 / 2 : ℝ) * ((Real.exp (η * (3 / 2)) + 2 + Real.exp (-η * (3 / 2))) / η))).mono'
      ((differentiable_hatMellin hc hη).continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const))).norm.aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hm := norm_hatMellin_gen hc hη (σ := 3 / 2) (t := t) (Or.inl (by norm_num))
        push_cast at hm
        refine hm.trans ?_
        rw [show c ^ (3 / 2 : ℝ) * ((Real.exp (η * (3 / 2)) + 2 + Real.exp (-η * (3 / 2))) / η) * (1 + t ^ 2)⁻¹ =
          c ^ (3 / 2 : ℝ) * ((Real.exp (η * (3 / 2)) + 2 + Real.exp (-η * (3 / 2))) / (η * (1 + t ^ 2))) by
            field_simp [hη.ne'] ]
        gcongr; norm_num)
  have hsum_L : Summable (fun m : ℕ => Λ m * (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
    TernaryGoldbach.Explicit.summable_C3
  have hpt : ∀ t : ℝ,
      -logDeriv χ.LFunction ((3 / 2 : ℂ) + (t : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I) =
      ∑' m : ℕ, ((Λ m : ℂ) * χ (m : ZMod q) * (m : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * I)) *
        hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I)) := by
    intro t
    have hsre : 1 < ((3 / 2 : ℂ) + (t : ℂ) * I).re := by simp; norm_num
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hsre
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hsre,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hsre] at hL
    have he : -logDeriv χ.LFunction ((3 / 2 : ℂ) + (t : ℂ) * I) =
        LSeries ((fun n : ℕ => χ n) * fun n : ℕ => (Λ n : ℂ)) ((3 / 2 : ℂ) + (t : ℂ) * I) := by
      rw [logDeriv_apply, hL]; ring
    rw [he, LSeries, ← tsum_mul_right]
    congr 1; ext m
    rw [LSeries.term_def]
    split_ifs with h0
    · simp [h0]
    · rw [Pi.mul_apply, Complex.cpow_neg, div_eq_mul_inv]; ring
  rw [show -(1 / (2 * π) : ℂ) * ∫ t : ℝ, logDeriv χ.LFunction ((3 / 2 : ℂ) + (t : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I) =
    (1 / (2 * π) : ℂ) * ∫ t : ℝ, -logDeriv χ.LFunction ((3 / 2 : ℂ) + (t : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I) by
      have hneg : ∫ t : ℝ, -logDeriv χ.LFunction ((3 / 2 : ℂ) + (t : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I) =
          -(∫ t : ℝ, logDeriv χ.LFunction ((3 / 2 : ℂ) + (t : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I)) := by
        rw [← integral_neg]; congr 1; ext t; ring
      rw [hneg]; ring]
  simp_rw [hpt]
  have hfub : ∫ t : ℝ, ∑' m : ℕ, ((Λ m : ℂ) * χ (m : ZMod q) * (m : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * I)) *
      hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑' m : ℕ, ∫ t : ℝ, ((Λ m : ℂ) * χ (m : ZMod q) * (m : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * I)) *
        hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I)) := by
    refine MeasureTheory.integral_tsum ?_ ?_
    · intro m
      by_cases hm : m = 0
      · subst hm; simp [aestronglyMeasurable_const]
      · exact (continuous_const.mul (Continuous.cpow continuous_const
          ((continuous_const.add (continuous_ofReal.mul continuous_const)).neg)
          (fun _ => Or.inl (by simpa using Nat.pos_of_ne_zero hm))) |>.mul
          ((differentiable_hatMellin hc hη).continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const)))).aestronglyMeasurable
    · have hfin_sum : (∑' m : ℕ, ENNReal.ofReal (Λ m * (m : ℝ) ^ (-(3 / 2 : ℝ)))) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun m => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) hsum_L]
        exact ENNReal.ofReal_ne_top
      have hfin_int : (∫⁻ t : ℝ, ENNReal.ofReal ‖hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I)‖) ≠ ⊤ := by
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ fun _ => norm_nonneg _)]
        exact ENNReal.ofReal_ne_top
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin_sum hfin_int) ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun m => ?_
      calc ∫⁻ t : ℝ, ‖(Λ m : ℂ) * χ (m : ZMod q) * (m : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * I)) *
              hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I)‖ₑ
          ≤ ∫⁻ t : ℝ, ENNReal.ofReal (Λ m * (m : ℝ) ^ (-(3 / 2 : ℝ))) *
              ENNReal.ofReal ‖hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I)‖ := by
            refine MeasureTheory.lintegral_mono fun t => ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm_eq_enorm]
            apply ENNReal.ofReal_le_ofReal
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hchi : ‖χ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ m
            have hpow : ‖(m : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
              by_cases hm : m = 0
              · subst hm
                have hne : -((3 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
                  intro h; have := congrArg Complex.re h
                  simp only [Complex.neg_re, Complex.add_re, Complex.div_ofNat_re, Complex.re_ofNat,
                    Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im] at this
                  norm_num at this
                rw [Nat.cast_zero, Complex.zero_cpow hne, norm_zero]
                exact Real.rpow_nonneg (Nat.cast_nonneg 0) _
              · rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm)]; simp
            have h1 : Λ m * ‖χ (m : ZMod q)‖ ≤ Λ m := mul_le_of_le_one_right vonMangoldt_nonneg hchi
            exact mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hpow vonMangoldt_nonneg))
              (norm_nonneg _)
        _ = ENNReal.ofReal (Λ m * (m : ℝ) ^ (-(3 / 2 : ℝ))) *
              ∫⁻ t : ℝ, ENNReal.ofReal ‖hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I)‖ :=
            MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hfub, ← tsum_mul_left]
  congr 1; ext m
  by_cases hm : m = 0
  · subst hm; simp
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hinv := hatMellin_inversion hc hη hm0
    have hpull : ∫ t : ℝ, (Λ m : ℂ) * χ (m : ZMod q) * (m : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * I)) *
        hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I) =
        (Λ m : ℂ) * χ (m : ZMod q) * ∫ t : ℝ, hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I) *
          (m : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * I)) := by
      rw [← integral_const_mul]; congr 1; ext t; ring
    have hassoc : (1 / (2 * π) : ℂ) * ((Λ m : ℂ) * χ (m : ZMod q) *
        ∫ t : ℝ, hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I) * (m : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * I))) =
        (Λ m : ℂ) * χ (m : ZMod q) * ((1 / (2 * π) : ℂ) *
          ∫ t : ℝ, hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I) * (m : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * I))) := by ring
    rw [hpull, hassoc]
    push_cast at hinv
    rw [hinv]

/-- Horizontal sides decay to `0` under polynomial `BP 4` bounds since `O((log k)^2 / k^2) → 0`. -/
private theorem horiz_tendsto_zero {f : ℂ → ℂ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (T : ℕ → ℝ) (hT : ∀ k : ℕ, T k ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 2))
    (hbd : ∀ (k : ℕ) (σ : ℝ), σ ∈ [[(-1 / 2 : ℝ), 3 / 2]] →
      ‖logDeriv f ((σ : ℂ) + (T k : ℂ) * I)‖ ≤
        (65 + 11 * Real.sqrt ((k : ℝ) + 2)) *
          ((2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8) ∧
      ‖logDeriv f ((σ : ℂ) + ((-T k : ℝ) : ℂ) * I)‖ ≤
        (65 + 11 * Real.sqrt ((k : ℝ) + 2)) *
          ((2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8)) :
    Tendsto (fun k : ℕ =>
      (1 / (2 * π * I)) *
        ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), logDeriv f ((x : ℂ) + ((-T k : ℝ) : ℂ) * I) * hatMellin c η ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)) -
         (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), logDeriv f ((x : ℂ) + (T k : ℂ) * I) * hatMellin c η ((x : ℂ) + (T k : ℂ) * I))))
      atTop (𝓝 0) := by
  have hM : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (σ t : ℝ), σ ∈ Icc (-1 / 2 : ℝ) (3 / 2) → t ≠ 0 →
      ‖hatMellin c η ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C₀ / t ^ 2 := by
    let Cmax : ℝ := max (c ^ (-1 / 2 : ℝ)) (c ^ (3 / 2 : ℝ))
    let Emax : ℝ := Real.exp (η * (3 / 2)) + 2 + Real.exp (η / 2)
    have hCmax0 : 0 ≤ Cmax := (Real.rpow_nonneg hc.le (-1 / 2 : ℝ)).trans (le_max_left _ _)
    have hEmax0 : 0 ≤ Emax := add_nonneg (add_nonneg (Real.exp_pos _).le (by norm_num)) (Real.exp_pos _).le
    refine ⟨Cmax * (Emax / η), mul_nonneg hCmax0 (div_nonneg hEmax0 hη.le), fun σ t hσ ht => ?_⟩
    have hm := norm_hatMellin_gen hc hη (σ := σ) (t := t) (Or.inr ht)
    have hc_le : c ^ σ ≤ Cmax := by
      rcases le_or_gt 1 c with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_le h1 hσ.2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hc h1.le hσ.1).trans (le_max_left _ _)
    have he_le : Real.exp (η * σ) + 2 + Real.exp (-η * σ) ≤ Emax := by
      have e1 : Real.exp (η * σ) ≤ Real.exp (η * (3 / 2)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσ.2 hη.le)
      have e2 : Real.exp (-η * σ) ≤ Real.exp (η / 2) :=
        Real.exp_le_exp.mpr (by
          have h1 : η * (-1 / 2 : ℝ) ≤ η * σ := mul_le_mul_of_nonneg_left hσ.1 hη.le
          linarith only [h1])
      exact add_le_add (add_le_add e1 le_rfl) e2
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have hden_le : η * t ^ 2 ≤ η * (σ ^ 2 + t ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg σ)) hη.le
    have hdiv_le : (Real.exp (η * σ) + 2 + Real.exp (-η * σ)) / (η * (σ ^ 2 + t ^ 2)) ≤ Emax / (η * t ^ 2) :=
      div_le_div₀ hEmax0 he_le (mul_pos hη ht2) hden_le
    have hnum_nn : 0 ≤ (Real.exp (η * σ) + 2 + Real.exp (-η * σ)) / (η * (σ ^ 2 + t ^ 2)) :=
      div_nonneg (add_nonneg (add_nonneg (Real.exp_pos _).le (by norm_num)) (Real.exp_pos _).le)
        (mul_nonneg hη.le (add_nonneg (sq_nonneg σ) (sq_nonneg t)))
    have hmul : c ^ σ * ((Real.exp (η * σ) + 2 + Real.exp (-η * σ)) / (η * (σ ^ 2 + t ^ 2))) ≤
        Cmax * (Emax / (η * t ^ 2)) :=
      mul_le_mul hc_le hdiv_le hnum_nn hCmax0
    exact (hm.trans hmul).trans_eq (by field_simp [hη.ne', ht])
  obtain ⟨C₀, hC₀, hMbd⟩ := hM
  have hlog106 : 0 < Real.log (10 / 6) := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdom : Tendsto (fun k : ℕ => (2 * C₀ / π) * (10000 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht2 := ht1.const_mul ((2 * C₀ / π) * 10000)
    rw [mul_zero] at ht2
    refine ht2.congr fun k => ?_
    have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := add_nonneg (Nat.cast_nonneg k) zero_le_one
    rw [Real.rpow_neg hk0, div_eq_mul_inv]
    ring
  refine squeeze_zero_norm' ?_ hdom
  refine Filter.eventually_atTop.mpr ⟨10000, fun k hk => ?_⟩
  have hTk : (k : ℝ) + 1 ≤ T k := (hT k).1
  have hTpos : 0 < T k := by linarith
  have hk_bd : (65 + 11 * Real.sqrt ((k : ℝ) + 2)) *
      ((2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8) ≤
      10000 * ((k : ℝ) + 1) := by
    have hsq : Real.sqrt ((k : ℝ) + 2) ≤ 2 * Real.sqrt ((k : ℝ) + 1) :=
      (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)])
    have h1 : 65 + 11 * Real.sqrt ((k : ℝ) + 2) ≤ 23 * Real.sqrt ((k : ℝ) + 1) := by
      have : 100 ≤ Real.sqrt ((k : ℝ) + 1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast (by omega : 10000 ≤ k + 1))
      linarith
    have h2 : (2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8 ≤
        400 * Real.sqrt ((k : ℝ) + 1) := by
      have hl1 : 0.5 ≤ Real.log (10 / 6) := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact exp_le_pow_taylor 0.5 0 0.5 (10 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hl2 : 0.69 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have : 100 ≤ Real.sqrt ((k : ℝ) + 1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast (by omega : 10000 ≤ k + 1))
      have : 2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6) ≤ 92 * Real.sqrt ((k : ℝ) + 1) := by
        rw [div_le_iff₀ hlog106]; nlinarith
      have hdiv : (2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 ≤
          390 * Real.sqrt ((k : ℝ) + 1) := by
        rw [div_le_iff₀ hlog2]; nlinarith
      linarith
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    calc _ ≤ 23 * Real.sqrt ((k : ℝ) + 1) * (400 * Real.sqrt ((k : ℝ) + 1)) := hprod
      _ = 9200 * ((k : ℝ) + 1) := by ring_nf; rw [Real.sq_sqrt (by positivity)]; ring
      _ ≤ 10000 * ((k : ℝ) + 1) := by nlinarith
  have hi_bd : ∀ S : ℝ, (S = T k ∨ S = -T k) →
      ‖∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), logDeriv f ((x : ℂ) + (S : ℂ) * I) * hatMellin c η ((x : ℂ) + (S : ℂ) * I)‖ ≤
      2 * (10000 * ((k : ℝ) + 1) * (C₀ / ((k : ℝ) + 1) ^ 2)) := by
    intro S hS
    have hlen : |(3 / 2 : ℝ) - (-1 / 2)| = 2 := by norm_num
    calc _ ≤ (10000 * ((k : ℝ) + 1) * (C₀ / ((k : ℝ) + 1) ^ 2)) * |(3 / 2 : ℝ) - (-1 / 2)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
          have hxm : x ∈ [[(-1 / 2 : ℝ), 3 / 2]] := Set.uIoc_subset_uIcc hx
          have hxi : x ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by rwa [Set.uIcc_of_le (by norm_num)] at hxm
          rw [norm_mul]
          have hf1 := (hbd k x hxm)
          have hld' : ‖logDeriv f ((x : ℂ) + (S : ℂ) * I)‖ ≤ 10000 * ((k : ℝ) + 1) := by
            rcases hS with rfl | rfl <;> linarith [hf1.1, hf1.2]
          have hS2 : ((k : ℝ) + 1) ^ 2 ≤ S ^ 2 := by rcases hS with rfl | rfl <;> nlinarith
          have hSne : S ≠ 0 := by rcases hS with rfl | rfl <;> linarith
          exact mul_le_mul hld' ((hMbd x S hxi hSne).trans (div_le_div_of_nonneg_left hC₀ (by positivity) hS2))
            (norm_nonneg _) (by positivity)
      _ = _ := by rw [hlen]; ring
  rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  calc _ ≤ (1 / (2 * π)) * (2 * (10000 * ((k : ℝ) + 1) * (C₀ / ((k : ℝ) + 1) ^ 2)) +
          2 * (10000 * ((k : ℝ) + 1) * (C₀ / ((k : ℝ) + 1) ^ 2))) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hi_bd (-T k) (Or.inr rfl)) (hi_bd (T k) (Or.inl rfl))))
          (by positivity)
    _ = (2 * C₀ / π) * (10000 / ((k : ℝ) + 1)) := by field_simp [Real.pi_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
    _ ≤ (2 * C₀ / π) * (10000 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
        gcongr
        calc ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ ((k : ℝ) + 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
          _ = (k : ℝ) + 1 := Real.rpow_one _

/-- Transfer `multRect` / `multRectD` to `analyticOrderNatAt` for critical-line zeros. -/
private theorem multRect_eq_completed_order {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hχ1 : χ ≠ 1) {T : ℝ} {u : ℂ} (hu : u ∈ zerosRect χ T) (hre : u.re = 1 / 2) :
    multRect χ T u = analyticOrderNatAt (DirichletCharacter.completedLFunction χ) u := by
  have hf := DirichletCharacter.differentiable_LFunction hχ1
  have huB : u ∈ Metric.closedBall (2 : ℂ) (RT T) := by
    have hmem := (mem_filter.mp hu).1
    have hrect := (mem_filter.mp hu).2
    have hTpos : 0 < T := by
      have h1 : (zT T).im < u.im := hrect.2.2.1
      have h2 : u.im < (wT T).im := hrect.2.2.2
      simp only [zT, wT, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
        Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at h1 h2
      linarith
    have hlt := (mem_zerosIn hmem).1
    have hRT0 : 0 ≤ RT T := by unfold RT; linarith
    exact Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)
  have hdiv : (divB χ.LFunction 2 (RT T) u).toNat = analyticOrderNatAt χ.LFunction u := by
    rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun w _ => hf.analyticAt w : AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall 2 (RT T))) huB]
    cases hk : analyticOrderAt χ.LFunction u with
    | top => simp [analyticOrderNatAt, hk]
    | coe m => simp [analyticOrderNatAt, hk]
  rw [multRect, hdiv]
  have hGne : DirichletCharacter.gammaFactor χ u ≠ 0 := by
    have h1 : 0 < u.re := by linarith
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hGan : AnalyticAt ℂ (DirichletCharacter.gammaFactor χ) u := by
    have h1 : 0 < u.re := by linarith
    have hdiffG : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ Complex.Gammaℝ w := by
      intro w hw
      have hno : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := fun m h => by
        have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      have ha : DifferentiableAt ℂ (fun s : ℂ => (π : ℂ) ^ (-s / 2)) w :=
        (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
      have hb : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) w :=
        (Complex.differentiableAt_Gamma (w / 2) hno).comp w (differentiableAt_id.div_const 2)
      exact (ha.mul hb).congr_of_eventuallyEq (Eventually.of_forall fun s => by rw [Complex.Gammaℝ_def]; rfl)
    exact Complex.analyticAt_iff_eventually_differentiableAt.mpr (by
      have hmem : u ∈ {b : ℂ | (0 : ℝ) < b.re} := h1
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem] with w hw
      rcases χ.even_or_odd with he | ho
      · exact (hdiffG w hw).congr_of_eventuallyEq (Eventually.of_forall fun s => by rw [he.gammaFactor_def])
      · exact ((hdiffG (w + 1) (by simp; linarith)).comp w (differentiableAt_id.add_const 1)).congr_of_eventuallyEq
          (Eventually.of_forall fun s => by rw [ho.gammaFactor_def]; rfl))
  have hCan : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ) u :=
    (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt u
  have hev : χ.LFunction =ᶠ[𝓝 u] fun w => DirichletCharacter.completedLFunction χ w * (DirichletCharacter.gammaFactor χ w)⁻¹ := by
    have hmem : u ∈ {b : ℂ | (0 : ℝ) < b.re} := by change 0 < u.re; linarith [hre]
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem] with w hw
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ w (Or.inl (fun h0 => by rw [h0] at hw; simp at hw)), div_eq_mul_inv]
  have hord_eq : analyticOrderAt χ.LFunction u =
      analyticOrderAt (fun w => DirichletCharacter.completedLFunction χ w * (DirichletCharacter.gammaFactor χ w)⁻¹) u :=
    analyticOrderAt_congr hev
  have hnat_eq : analyticOrderNatAt χ.LFunction u =
      analyticOrderNatAt (DirichletCharacter.completedLFunction χ * (DirichletCharacter.gammaFactor χ)⁻¹) u := by
    unfold analyticOrderNatAt; rw [hord_eq]; rfl
  have hCan_nt : analyticOrderAt (DirichletCharacter.completedLFunction χ) u ≠ ⊤ := by
    have h2L : χ.LFunction 2 ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
    have h2G : DirichletCharacter.gammaFactor χ 2 ≠ 0 := by
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
      · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    have h2C : DirichletCharacter.completedLFunction χ 2 ≠ 0 := fun h0 => h2L (by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inl (by norm_num)), h0, zero_div])
    have hanC : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction χ) Set.univ :=
      fun w _ => (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt w
    exact hanC.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 2) (Set.mem_univ u)
      (by rw [((DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt 2).analyticOrderAt_eq_zero.mpr h2C]; simp)
  have hGinv_nt : analyticOrderAt (DirichletCharacter.gammaFactor χ)⁻¹ u ≠ ⊤ := by
    rw [(hGan.inv hGne).analyticOrderAt_eq_zero.mpr (inv_ne_zero hGne)]; simp
  have hz_inv : analyticOrderNatAt (DirichletCharacter.gammaFactor χ)⁻¹ u = 0 := by
    unfold analyticOrderNatAt
    rw [(hGan.inv hGne).analyticOrderAt_eq_zero.mpr (inv_ne_zero hGne)]; simp
  rw [hnat_eq, analyticOrderNatAt_mul hCan (hGan.inv hGne) hCan_nt hGinv_nt, hz_inv, add_zero]

private theorem multRectD_eq_zeta_order {T : ℝ} {u : ℂ} (hu : u ∈ zerosRectD zetaF T) (hre : u.re = 1 / 2) :
    multRectD zetaF T u = analyticOrderNatAt riemannZeta u := by
  have huB : u ∈ Metric.closedBall (2 : ℂ) (RT T) := by
    have hmem := (mem_filter.mp hu).1
    have hrect := (mem_filter.mp hu).2
    have hTpos : 0 < T := by
      have h1 : (zT T).im < u.im := hrect.2.2.1
      have h2 : u.im < (wT T).im := hrect.2.2.2
      simp only [zT, wT, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
        Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at h1 h2
      linarith
    have hlt := (mem_zerosIn hmem).1
    have hRT0 : 0 ≤ RT T := by unfold RT; linarith
    exact Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)
  have hdiv : (divB zetaF 2 (RT T) u).toNat = analyticOrderNatAt zetaF u := by
    rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun w _ => differentiable_zetaF.analyticAt w : AnalyticOnNhd ℂ zetaF (Metric.closedBall 2 (RT T))) huB]
    cases hk : analyticOrderAt zetaF u with
    | top => simp [analyticOrderNatAt, hk]
    | coe m => simp [analyticOrderNatAt, hk]
  rw [multRectD, hdiv]
  have hu1 : u ≠ 1 := fun h => by rw [h] at hre; norm_num at hre
  have hev : zetaF =ᶠ[𝓝 u] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [isOpen_ne.mem_nhds hu1] with w hw using zetaF_of_ne hw
  have hzan_at : ∀ w : ℂ, w ≠ 1 → AnalyticAt ℂ riemannZeta w := fun w hw =>
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (by filter_upwards [isOpen_ne.mem_nhds hw] with z hz using differentiableAt_riemannZeta hz)
  have hzan : AnalyticAt ℂ riemannZeta u := hzan_at u hu1
  have hlin : AnalyticAt ℂ (fun w : ℂ => w - 1) u := analyticAt_id.sub analyticAt_const
  have hord_eq : analyticOrderAt zetaF u = analyticOrderAt ((fun w : ℂ => w - 1) * riemannZeta) u :=
    analyticOrderAt_congr hev
  have hnat_eq : analyticOrderNatAt zetaF u = analyticOrderNatAt ((fun w : ℂ => w - 1) * riemannZeta) u := by
    unfold analyticOrderNatAt; rw [hord_eq]
  have hlin_nt : analyticOrderAt (fun w : ℂ => w - 1) u ≠ ⊤ := by
    rw [hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hu1)]; simp
  have hzan_nt : analyticOrderAt riemannZeta u ≠ ⊤ := by
    have h2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
    have hanZ : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun w hw => hzan_at w (by simpa using hw)
    have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ) (1 : ℂ)).isPreconnected
    exact hanZ.analyticOrderAt_ne_top_of_isPreconnected (x := (2 : ℂ)) (y := u) hconn
      (by rw [Set.mem_compl_iff, Set.mem_singleton_iff]; norm_num)
      (by simpa using hu1)
      (by rw [(hzan_at 2 (by norm_num : (2 : ℂ) ≠ 1)).analyticOrderAt_eq_zero.mpr h2]; simp)
  have hz_lin : analyticOrderNatAt (fun w : ℂ => w - 1) u = 0 := by
    unfold analyticOrderNatAt; rw [hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hu1)]; simp
  rw [hnat_eq, analyticOrderNatAt_mul hlin hzan hlin_nt hzan_nt, hz_lin, zero_add]

private theorem sum_mult_le_tsum_inf {S : Finset ℂ} {ord : ℂ → ℕ} {a : ℕ → ℂ} {f : ℝ → ℝ}
    (hpos : ∀ u ∈ S, 0 < ord u) (hnc : ∀ u ∈ S, {n | a n = u}.ncard = ord u)
    (hf : ∀ x, 0 ≤ f x) (hs : Summable (fun n : ℕ => f (a n).im)) :
    ∑ u ∈ S, (ord u : ℝ) * f u.im ≤ ∑' n : ℕ, f (a n).im := by
  classical
  have hfin : ∀ u ∈ S, Set.Finite {n : ℕ | a n = u} := fun u hu =>
    Set.finite_of_ncard_pos (by rw [hnc u hu]; exact hpos u hu)
  let F : ℂ → Finset ℕ := fun u => if h : u ∈ S then (hfin u h).toFinset else ∅
  have hdisj : (S : Set ℂ).PairwiseDisjoint F := by
    intro u hu v hv huv
    change Disjoint (F u) (F v)
    rw [Finset.disjoint_left]; intro n hnu hnv
    have h1 : a n = u := by
      simp only [F, Finset.mem_coe.mp hu, ↓reduceDIte] at hnu
      exact (Set.Finite.mem_toFinset _).mp hnu
    have h2 : a n = v := by
      simp only [F, Finset.mem_coe.mp hv, ↓reduceDIte] at hnv
      exact (Set.Finite.mem_toFinset _).mp hnv
    exact huv (h1.symm.trans h2)
  calc ∑ u ∈ S, (ord u : ℝ) * f u.im
      = ∑ u ∈ S, ∑ n ∈ F u, f (a n).im := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hcard : (F u).card = ord u := by
          simp only [F, hu, ↓reduceDIte]
          rw [← hnc u hu]
          exact (Set.ncard_eq_toFinset_card {n | a n = u} (hfin u hu)).symm
        rw [Finset.sum_congr rfl fun n hn => by
          simp only [F, hu, ↓reduceDIte, Set.Finite.mem_toFinset, mem_setOf_eq] at hn; rw [hn] ]
        simp [hcard]
    _ = ∑ n ∈ S.biUnion F, f (a n).im := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' n : ℕ, f (a n).im := hs.sum_le_tsum _ (fun _ _ => hf _)

private theorem sum_mult_le_list {S : Finset ℂ} {ord : ℂ → ℕ} {zs : List ℂ} {f : ℝ → ℝ}
    (hcnt : ∀ u ∈ S, List.count u zs = ord u) (hf : ∀ x, 0 ≤ f x) :
    ∑ u ∈ S, (ord u : ℝ) * f u.im ≤ (zs.map fun z => f z.im).sum := by
  classical
  have h1 : ∀ (l : List ℂ) (T : Finset ℂ),
      ∑ u ∈ T, (List.count u l : ℝ) * f u.im ≤ (l.map fun z => f z.im).sum := by
    intro l; induction l with
    | nil => intro T; simp
    | cons z zs ih =>
      intro T
      have hterm : ∑ u ∈ T, (List.count u (z :: zs) : ℝ) * f u.im =
          (∑ u ∈ T, (if u = z then f z.im else 0)) + ∑ u ∈ T, (List.count u zs : ℝ) * f u.im := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases he : u = z
        · subst he; simp [List.count_cons_self]; ring
        · simp [List.count_cons_of_ne (Ne.symm he), he]
      rw [hterm, List.map_cons, List.sum_cons]
      have hhead : ∑ u ∈ T, (if u = z then f z.im else 0) ≤ f z.im := by
        rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; exact hf _]
      exact add_le_add hhead (ih T)
  rw [Finset.sum_congr rfl fun u hu => by rw [← hcnt u hu] ]
  exact h1 zs S

/-- Explicit formula for `∑ Λ(m) χ₄(m) logHat(c, η, m)` under GRH for `χ₄`. -/
theorem explicit_sum_chi4 {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hη_hi : η ≤ 0.13)
    (grh4 : ∀ s : ℂ, 0 < s.re → s.re < 1 → chi4.LFunction s = 0 → s.re = 1 / 2) :
    |∑' m : ℕ, (Λ m * (chi4 (m : ZMod 4)).re * logHat c η m)| ≤
      Real.sqrt c * 1.005 * (2 * Real.log (4 * (2 / η + 3) / (2 * π)) + 2.64) +
      3000 / (η * Real.sqrt c) := by
  haveI : NeZero 4 := ⟨by decide⟩
  set b : ℝ := 2 / η
  have hb : 2 ≤ b := by dsimp [b]; rw [le_div_iff₀ hη]; linarith
  have hge := norm_L_center_ge chi4
  have hbd : ∀ y : ℝ, ∀ w ∈ Metric.closedBall (2 + y * I) 10, ‖chi4.LFunction w‖ ≤ BP 4 y :=
    fun _ _ hw => norm_L_le_BP chi4_isPrimitive chi4_ne_one hw
  have hstrip : ∀ s : ℂ, -1 < s.re → s.re < 0 → chi4.LFunction s ≠ 0 :=
    fun _ h1 h2 => LFunction_ne_zero_strip chi4_isPrimitive chi4_ne_one h1 h2
  have hright : ∀ s : ℂ, 1 < s.re → chi4.LFunction s ≠ 0 := fun _ h =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (Or.inl chi4_ne_one) (by linarith)
  have hL_ld := norm_logDeriv_left_of_BP (DirichletCharacter.differentiable_LFunction chi4_ne_one) hge hbd hstrip
  have hleft := norm_left_integral_logHat hc hη hη_hi hL_ld
  have hgh := fun k => good_height_of_BP (DirichletCharacter.differentiable_LFunction chi4_ne_one) hge hbd hstrip hright k
  let T : ℕ → ℝ := fun k => Classical.choose (hgh k)
  have hTspec : ∀ k : ℕ, T k ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 2) ∧ NoZerosOnSides chi4.LFunction (zT (T k)) (wT (T k)) ∧
      ∀ σ ∈ [[(-1 / 2 : ℝ), 3 / 2]],
        ‖logDeriv chi4.LFunction ((σ : ℂ) + (T k : ℂ) * I)‖ ≤
          (65 + 11 * Real.sqrt ((k : ℝ) + 2)) *
            ((2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8) ∧
        ‖logDeriv chi4.LFunction ((σ : ℂ) + ((-T k : ℝ) : ℂ) * I)‖ ≤
          (65 + 11 * Real.sqrt ((k : ℝ) + 2)) *
            ((2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8) :=
    fun k => Classical.choose_spec (hgh k)
  have hzero_bd : ∀ k : ℕ, ‖∑ u ∈ zerosRect chi4 (T k), (multRect chi4 (T k) u : ℂ) * hatMellin c η u‖ ≤
      Real.sqrt c * 1.005 * (2 * Real.log (4 * (b + 3) / (2 * π)) + 2.64) := by
    intro k
    have hline : ∀ u ∈ zerosRect chi4 (T k), u.re = 1 / 2 := fun u hu => by
      have hm := (mem_filter.mp hu).1
      have hfu := eq_zero_of_mem_zerosIn (DirichletCharacter.differentiable_LFunction chi4_ne_one) hm
      have hre0 : 0 < u.re := by
        have hb' := (mem_filter.mp hu).2
        have hgt : -1 / 2 < u.re := by simpa [zT] using hb'.1
        have hne_s : ¬ (u.re < 0) := fun h => hstrip u (by linarith) h hfu
        by_contra hle; push_neg at hle
        have he0 : u.re = 0 := by linarith
        by_cases hu0 : u = 0
        · subst hu0
          have hL0 : chi4.LFunction 0 ≠ 0 := by
            have hχi : chi4⁻¹ ≠ 1 := fun h => chi4_ne_one (inv_eq_one.mp h)
            have ho : chi4.Odd := by
              change chi4 (-1 : ZMod 4) = -1
              rw [show (-1 : ZMod 4) = ((3 : ℕ) : ZMod 4) by decide, chi4_apply_nat]; norm_num
            have hGs0 : DirichletCharacter.gammaFactor chi4⁻¹ 1 ≠ 0 := by
              rcases chi4⁻¹.even_or_odd with he | ho'
              · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
              · rw [ho'.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
            have hΛ : DirichletCharacter.completedLFunction chi4⁻¹ 1 =
                DirichletCharacter.gammaFactor chi4⁻¹ 1 * chi4⁻¹.LFunction 1 := by
              rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi4⁻¹ 1 (Or.inr (by decide))]
              field_simp
            have hL : chi4.LFunction 0 = (4 : ℂ) ^ ((1 : ℂ) - 1 / 2) * DirichletCharacter.rootNumber chi4 *
                (DirichletCharacter.gammaFactor chi4⁻¹ 1 * chi4⁻¹.LFunction 1) /
                DirichletCharacter.gammaFactor chi4 0 := by
              rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi4 0 (Or.inr (by decide)),
                show (0 : ℂ) = 1 - 1 by norm_num, chi4_isPrimitive.completedLFunction_one_sub 1, hΛ]
              simp only [Nat.cast_ofNat]
            rw [hL]
            have h4p : (4 : ℂ) ^ ((1 : ℂ) - 1 / 2) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; left; norm_num
            have hε : DirichletCharacter.rootNumber chi4 ≠ 0 := by
              intro h; have := norm_rootNumber chi4_isPrimitive; rw [h, norm_zero] at this; exact zero_ne_one this
            have hLs : chi4⁻¹.LFunction 1 ≠ 0 :=
              DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4⁻¹ (Or.inl hχi) (by norm_num)
            have hG0 : DirichletCharacter.gammaFactor chi4 0 ≠ 0 := by
              rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
            exact div_ne_zero (mul_ne_zero (mul_ne_zero h4p hε) (mul_ne_zero hGs0 hLs)) hG0
          exact hL0 hfu
        · exact LFunction_ne_zero_re_zero chi4_isPrimitive chi4_ne_one he0 hu0 hfu
      have hre1 : u.re < 1 := by
        by_contra h; push_neg at h
        by_cases h1 : 1 < u.re
        · exact hright u h1 hfu
        · have he1 : u.re = 1 := by linarith
          exact DirichletCharacter.LFunction_ne_zero_of_re_eq_one chi4 he1 (Or.inl chi4_ne_one) hfu
      exact grh4 u hre0 hre1 hfu
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ u ∈ zerosRect chi4 (T k), (multRect chi4 (T k) u : ℝ) *
            (Real.sqrt c * 1.005 * (4 * b / (b ^ 2 + u.im ^ 2))) :=
          Finset.sum_le_sum fun u hu => by
            rw [norm_mul, Complex.norm_natCast]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hnc' : ‖hatMellin c η u‖ ≤ Real.sqrt c * 1.005 * (4 * (2 / η) / ((2 / η) ^ 2 + u.im ^ 2)) := by
              have hu_eq : u = (1 / 2 : ℂ) + (u.im : ℂ) * I := by apply Complex.ext <;> simp [hline u hu]
              have h0 := norm_hatMellin_critical hc hη hη_hi u.im
              rw [← hu_eq] at h0
              linarith only [h0]
            dsimp [b]; exact hnc'
      _ = Real.sqrt c * 1.005 * ∑ u ∈ zerosRect chi4 (T k), (multRect chi4 (T k) u : ℝ) * (4 * b / (b ^ 2 + u.im ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      _ ≤ Real.sqrt c * 1.005 * (2 * Real.log (4 * (b + 3) / (2 * π)) + 2.64) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hf_nn : ∀ x : ℝ, 0 ≤ 4 * b / (b ^ 2 + x ^ 2) := fun x => div_nonneg (by linarith only [hb]) (by nlinarith only [hb, sq_nonneg x])
          rcases middle_zero_sum_bound chi4_isPrimitive (by decide : 2 ≤ 4) grh4 hb with
            ⟨a, _, _, hnc, hs, hsum⟩ | ⟨zs, _, _, hcnt, hsum⟩
          · refine (sum_mult_le_tsum_inf (fun u hu => ?_) (fun u hu => ?_) hf_nn hs).trans hsum
            · have hm := (mem_filter.mp hu).1
              have hne := (mem_zerosIn hm).2
              have hnn := MeromorphicOn.AnalyticOnNhd.divisor_nonneg
                (fun w _ => (DirichletCharacter.differentiable_LFunction chi4_ne_one).analyticAt w :
                  AnalyticOnNhd ℂ chi4.LFunction (Metric.closedBall 2 (RT (T k)))) u
              exact Nat.pos_of_ne_zero fun hz => hne (by
                have hle0 : divB chi4.LFunction 2 (RT (T k)) u ≤ 0 := Int.toNat_eq_zero.mp hz
                exact le_antisymm hle0 hnn)
            · rw [multRect_eq_completed_order chi4_isPrimitive chi4_ne_one hu (hline u hu)]
              exact hnc u (fun h => by have := hline u hu; rw [h] at this; norm_num at this)
          · refine (sum_mult_le_list (fun u hu => ?_) hf_nn).trans hsum
            rw [multRect_eq_completed_order chi4_isPrimitive chi4_ne_one hu (hline u hu)]
            exact hcnt u (fun h => by have := hline u hu; rw [h] at this; norm_num at this)
  have hrect_eq : ∀ k : ℕ,
      ∑ u ∈ zerosRect chi4 (T k), (multRect chi4 (T k) u : ℂ) * hatMellin c η u =
      (1 / (2 * π) : ℂ) * (∫ y : ℝ in (-T k)..(T k), logDeriv chi4.LFunction ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * π) : ℂ) * (∫ y : ℝ in (-T k)..(T k), logDeriv chi4.LFunction (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
      (1 / (2 * π * I)) *
        ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), logDeriv chi4.LFunction ((x : ℂ) + ((-T k : ℝ) : ℂ) * I) * hatMellin c η ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)) -
         (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), logDeriv chi4.LFunction ((x : ℂ) + (T k : ℂ) * I) * hatMellin c η ((x : ℂ) + (T k : ℂ) * I))) := by
    intro k
    have hTpos : 0 < T k := by linarith [(hTspec k).1.1]
    have hsub : [[(zT (T k)).re, (wT (T k)).re]] ×ℂ [[(zT (T k)).im, (wT (T k)).im]] ⊆ Metric.ball (2 : ℂ) (RT (T k) / 2) := by
      intro s hs; rw [Metric.mem_ball, dist_eq_norm]
      have hre : s.re ∈ [[-1 / 2, 3 / 2]] := by simpa [zT, wT] using hs.1
      have him : s.im ∈ [[-T k, T k]] := by simpa [zT, wT] using hs.2
      rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)] at hre
      rw [uIcc_of_le (by linarith : -T k ≤ T k)] at him
      have hn := Complex.norm_le_abs_re_add_abs_im (s - 2)
      simp only [Complex.sub_re, Complex.re_ofNat, Complex.sub_im, Complex.im_ofNat, sub_zero] at hn
      have h1 : |s.re - 2| ≤ 5 / 2 := abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
      have h2 : |s.im| ≤ T k := abs_le.mpr ⟨him.1, him.2⟩
      unfold RT; linarith only [hn, h1, h2]
    have hr := rectInt_logDeriv_mul (DirichletCharacter.differentiable_LFunction chi4_ne_one)
      (by unfold RT; linarith) (hright 2 (by norm_num))
      (by simp [zT, wT]; norm_num) (by simp [zT, wT]; linarith) hsub (hTspec k).2.1 isOpen_univ (subset_univ _)
      (differentiable_hatMellin hc hη).differentiableOn
    unfold rectInt at hr; simp only [zT_re, zT_im, wT_re, wT_im, smul_eq_mul] at hr
    have heqS : (zerosIn chi4.LFunction 2 (RT (T k)) (RT (T k) / 2)).filter
        (fun u => (-1 / 2 : ℝ) < u.re ∧ u.re < 3 / 2 ∧ -T k < u.im ∧ u.im < T k) = zerosRect chi4 (T k) := by
      ext x; simp [zerosRect, zT, wT]
    rw [heqS] at hr
    have h2piI : (2 * π * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I
    have hdiv := congrArg (fun z : ℂ => z / (2 * π * I)) hr
    have hrhs : (2 * π * I * ∑ x ∈ zerosRect chi4 (T k), ((divB chi4.LFunction 2 (RT (T k))) x).toNat * hatMellin c η x) / (2 * π * I) =
        ∑ u ∈ zerosRect chi4 (T k), (multRect chi4 (T k) u : ℂ) * hatMellin c η u := by
      rw [mul_div_cancel_left₀ _ h2piI]; rfl
    rw [hrhs] at hdiv
    rw [← hdiv]
    have hdivI : ∀ A : ℂ, (I * A) / (2 * π * I) = (1 / (2 * π) : ℂ) * A := fun A => by
      field_simp [hpi, Complex.I_ne_zero]
    rw [sub_div, add_div, sub_div, hdivI, hdivI]
    push_cast; ring
  have hC3_nn : 0 ≤ C3 := tsum_nonneg fun n => mul_nonneg vonMangoldt_nonneg (by positivity)
  have hint_R : Integrable (fun y : ℝ => logDeriv chi4.LFunction ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    refine (integrable_inv_one_add_sq.const_mul (C3 * (c ^ (3 / 2 : ℝ) * ((Real.exp (η * (3 / 2)) + 2 + Real.exp (-η * (3 / 2))) / η)))).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((Continuous.div (DirichletCharacter.differentiable_LFunction chi4_ne_one |>.deriv.continuous.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)))
        (DirichletCharacter.differentiable_LFunction chi4_ne_one |>.continuous.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)))
        (fun y => hright _ (by simp; norm_num))).mul
        ((differentiable_hatMellin hc hη).continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const)))).aestronglyMeasurable
    · rw [norm_mul]
      have hldR : ‖logDeriv chi4.LFunction ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ C3 := by
        simpa using TernaryGoldbach.Explicit.norm_logDeriv_L_right chi4 y
      have hm := norm_hatMellin_gen hc hη (σ := 3 / 2) (t := y) (Or.inl (by norm_num))
      push_cast at hm
      refine (mul_le_mul hldR hm (norm_nonneg _) hC3_nn).trans ?_
      have heq_f : C3 * (c ^ (3 / 2 : ℝ) * ((Real.exp (η * (3 / 2)) + 2 + Real.exp (-η * (3 / 2))) / η)) * (1 + y ^ 2)⁻¹ =
          C3 * (c ^ (3 / 2 : ℝ) * ((Real.exp (η * (3 / 2)) + 2 + Real.exp (-η * (3 / 2))) / (η * (1 + y ^ 2)))) := by
        field_simp [hη.ne']
      rw [heq_f]
      gcongr; norm_num
  have hint_L : Integrable (fun y : ℝ => logDeriv chi4.LFunction (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have h1_int : Integrable (fun y : ℝ => (1 : ℝ) / (1 / 4 + y ^ 2)) :=
      ((integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul 4).congr (ae_of_all _ fun y => by field_simp; ring)
    refine (((h1_int.const_mul 65).add (integrable_sqrt_abs_div.1.const_mul 11)).const_mul
      ((2 / Real.log 2 + 4.8) * ((c ^ (-(1 / 2 : ℝ))) * ((Real.exp (η * (-1 / 2)) + 2 + Real.exp (-η * (-1 / 2))) / η)))).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((Continuous.div (DirichletCharacter.differentiable_LFunction chi4_ne_one |>.deriv.continuous.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)))
        (DirichletCharacter.differentiable_LFunction chi4_ne_one |>.continuous.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)))
        (fun y => hstrip _ (by simp; norm_num) (by simp; norm_num))).mul
        ((differentiable_hatMellin hc hη).continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const)))).aestronglyMeasurable
    · rw [norm_mul]
      have hm := norm_hatMellin_gen hc hη (σ := -1 / 2) (t := y) (Or.inl (by norm_num))
      rw [show (-1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hm
      exact (mul_le_mul (hL_ld y) hm (norm_nonneg _) (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)).trans_eq (by
        simp only [Pi.add_apply]; field_simp [hη.ne'])
  have hT_top : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun k => (hTspec k).1.1) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hT_bot : Tendsto (fun k => -T k) atTop atBot := tendsto_neg_atTop_atBot.comp hT_top
  have ht_lim : Tendsto (fun k : ℕ => ∑ u ∈ zerosRect chi4 (T k), (multRect chi4 (T k) u : ℂ) * hatMellin c η u)
      atTop (𝓝 ((1 / (2 * π) : ℂ) * (∫ y : ℝ, logDeriv chi4.LFunction ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * π) : ℂ) * (∫ y : ℝ, logDeriv chi4.LFunction (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)))) := by
    have h1 := (MeasureTheory.intervalIntegral_tendsto_integral hint_R hT_bot hT_top).const_mul (1 / (2 * π) : ℂ)
    have h2 := (MeasureTheory.intervalIntegral_tendsto_integral hint_L hT_bot hT_top).const_mul (1 / (2 * π) : ℂ)
    have h3 := horiz_tendsto_zero hc hη T (fun k => (hTspec k).1) (fun k σ hσ => (hTspec k).2.2 σ hσ)
    simpa [hrect_eq] using (h1.sub h2).add h3
  have hnorm_lim := le_of_tendsto' ((continuous_norm.tendsto _).comp ht_lim) hzero_bd
  have hS_eq : ((∑' m : ℕ, (Λ m * (chi4 (m : ZMod 4)).re * logHat c η m) : ℝ) : ℂ) =
      ∑' m : ℕ, ((Λ m : ℂ) * chi4 (m : ZMod 4) * (logHat c η m : ℂ)) := by
    have hre_c : ∀ m : ℕ, ((Λ m * (chi4 (m : ZMod 4)).re * logHat c η m : ℝ) : ℂ) =
        (Λ m : ℂ) * chi4 (m : ZMod 4) * (logHat c η m : ℂ) := by
      intro m; rw [chi4_apply_nat]; split_ifs <;> simp [Complex.one_re, Complex.neg_re, Complex.zero_re]
    rw [Complex.ofReal_tsum]; congr 1; ext m; exact hre_c m
  have hnorm_eq : |∑' m : ℕ, (Λ m * (chi4 (m : ZMod 4)).re * logHat c η m)| =
      ‖(1 / (2 * π) : ℂ) * ∫ y : ℝ, logDeriv chi4.LFunction ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hS_eq, ← right_line_identity chi4 hc hη, neg_mul, norm_neg]
  rw [hnorm_eq]
  have htri := norm_add_le
    ((1 / (2 * π) : ℂ) * (∫ y : ℝ, logDeriv chi4.LFunction ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * π) : ℂ) * (∫ y : ℝ, logDeriv chi4.LFunction (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)))
    ((1 / (2 * π) : ℂ) * (∫ y : ℝ, logDeriv chi4.LFunction (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)))
  rw [sub_add_cancel] at htri
  linarith

private theorem norm_logDeriv_zetaF_left_tight
    (hlog_bd1 : ∀ y : ℝ, Real.log ((BP 1 y + 1) / 0.355) ≤ 60 + 11 * Real.sqrt |y|) (y : ℝ) :
    ‖logDeriv zetaF (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ (2 / Real.log 2 + 4.8) * (60 + 11 * Real.sqrt |y|) := by
  have hbd1 : ∀ w ∈ Metric.closedBall (2 + y * I) 10, ‖zetaF w‖ ≤ BP 1 y + 1 :=
    fun _ hw => ((norm_zetaF_le_BPz2 y hw).trans (GoldbachEnergy.zeta_growth_le_conductor_one y)).trans (by linarith)
  set z : ℂ := ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  have hc0 : zetaF (2 + y * I) ≠ 0 := fun h => by have := zetaF_center_ge y; rw [h, norm_zero] at this; norm_num at this
  have hB1 : 1 ≤ BP 1 y := by linarith [one_le_BP (N := 1) y]
  have hzc : z ∈ Metric.closedBall (2 + y * I) (10 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm, show z - (2 + y * I) = ((-5 / 2 : ℝ) : ℂ) by dsimp [z]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hfz : zetaF z ≠ 0 := zetaF_ne_zero_strip (by simp [z]; norm_num) (by simp [z]; norm_num)
  have hlt : ‖zetaF (2 + y * I)‖ < BP 1 y + 1 :=
    lt_of_le_of_lt ((norm_zetaF_le_BPz2 y (Metric.mem_closedBall_self (by norm_num))).trans (GoldbachEnergy.zeta_growth_le_conductor_one y)) (by linarith)
  have hlan := landau differentiable_zetaF hc0 (by norm_num : (0 : ℝ) < 10) hbd1 hlt hzc hfz
  have hcnt : ((∑ᶠ u, MeromorphicOn.divisor zetaF (Metric.closedBall (2 + y * I) |(10 / 2 : ℝ)|) u : ℤ) : ℝ) ≤
      Real.log ((BP 1 y + 1) / 0.355) / Real.log 2 := by
    have hfa : AnalyticOnNhd ℂ zetaF (Metric.closedBall (2 + y * I) |(10 : ℝ)|) := fun w _ => differentiable_zetaF.analyticAt w
    have h := hfa.sum_divisor_le (r := 10 / 2) (R := 10) (by norm_num) (by norm_num) (by linarith) hc0
      (fun w hw => hbd1 w (Metric.sphere_subset_closedBall (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hw)))
    have hratio : Real.log ((BP 1 y + 1) / ‖zetaF (2 + y * I)‖) ≤ Real.log ((BP 1 y + 1) / 0.355) :=
      Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hc0))
        (div_le_div_of_nonneg_left (by linarith) (by norm_num) (zetaF_center_ge y))
    have hd2 : Real.log (10 / (10 / 2)) = Real.log 2 := by norm_num
    rw [hd2] at h; exact h.trans (div_le_div_of_nonneg_right hratio (Real.log_pos (by norm_num)).le)
  have hlog : Real.log ((BP 1 y + 1) / ‖zetaF (2 + y * I)‖) ≤ 60 + 11 * Real.sqrt |y| :=
    (Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hc0))
      (div_le_div_of_nonneg_left (by linarith) (by norm_num) (zetaF_center_ge y))).trans (hlog_bd1 y)
  have hsum_bd : ‖∑ u ∈ zerosIn zetaF (2 + y * I) 10 (10 / 2), ((divB zetaF (2 + y * I) 10 u).toNat : ℂ) / (z - u)‖ ≤
      (2 / Real.log 2) * (60 + 11 * Real.sqrt |y|) := by
    calc _ ≤ ∑ u ∈ zerosIn zetaF (2 + y * I) 10 (10 / 2), ((divB zetaF (2 + y * I) 10 u).toNat : ℝ) / (1 / 2) :=
          (norm_sum_le _ _).trans (sum_le_sum fun u hu => by
            rw [norm_div, Complex.norm_natCast]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by
              have hfu : zetaF u = 0 := eq_zero_of_mem_zerosIn differentiable_zetaF hu
              have hre_ge : 1 / 2 ≤ |z.re - u.re| := by
                have hzre : z.re = -1 / 2 := by simp [z]
                rw [hzre]
                by_cases hle : u.re ≤ -1
                · rw [abs_of_nonneg (by linarith)]; linarith
                · by_cases hlt : u.re < 0
                  · exact absurd hfu (zetaF_ne_zero_strip (by linarith) hlt)
                  · rw [abs_of_nonpos (by linarith)]; linarith
              exact hre_ge.trans (Complex.abs_re_le_norm (z - u))))
      _ = 2 * ∑ u ∈ zerosIn zetaF (2 + y * I) 10 (10 / 2), ((divB zetaF (2 + y * I) 10 u).toNat : ℝ) := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun u _ => by ring
      _ ≤ 2 * (Real.log ((BP 1 y + 1) / 0.355) / Real.log 2) := by
          gcongr
          rw [← Nat.cast_sum]
          exact (sum_zerosIn_le differentiable_zetaF (c := 2 + y * I) (R := 10) (r := 10 / 2) (by norm_num) (by norm_num)).trans hcnt
      _ ≤ (2 / Real.log 2) * (60 + 11 * Real.sqrt |y|) := by
          rw [show 2 * (Real.log ((BP 1 y + 1) / 0.355) / Real.log 2) = (2 / Real.log 2) * Real.log ((BP 1 y + 1) / 0.355) by ring]
          exact mul_le_mul_of_nonneg_left (hlog_bd1 y) (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  have htri := norm_add_le
    (logDeriv zetaF z - ∑ u ∈ zerosIn zetaF (2 + y * I) 10 (10 / 2), ((divB zetaF (2 + y * I) 10 u).toNat : ℂ) / (z - u))
    (∑ u ∈ zerosIn zetaF (2 + y * I) 10 (10 / 2), ((divB zetaF (2 + y * I) 10 u).toNat : ℂ) / (z - u))
  rw [sub_add_cancel] at htri
  have hlan' : ‖logDeriv zetaF z - ∑ u ∈ zerosIn zetaF (2 + y * I) 10 (10 / 2), ((divB zetaF (2 + y * I) 10 u).toNat : ℂ) / (z - u)‖ ≤
      4.8 * (60 + 11 * Real.sqrt |y|) := by
    have h2 : 48 * Real.log ((BP 1 y + 1) / ‖zetaF (2 + y * I)‖) / 10 =
        4.8 * Real.log ((BP 1 y + 1) / ‖zetaF (2 + y * I)‖) := by ring
    linarith only [hlan, h2, hlog]
  linarith only [htri, hlan', hsum_bd]

/-- Explicit formula for `∑ Λ(m) logHat(c, η, m)` under RH. -/
theorem explicit_sum_zeta {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hη_hi : η ≤ 0.13)
    (rh : RiemannHypothesis) :
    η * c - (Real.sqrt c * 1.005 * (2 * Real.log ((2 / η + 4) / (2 * π)) + 3.2) +
      3000 / (η * Real.sqrt c)) ≤
      ∑' m : ℕ, (Λ m * logHat c η m) := by
  set b : ℝ := 2 / η
  have hb : 10 ≤ b := by dsimp [b]; rw [le_div_iff₀ hη]; linarith
  have hBP14 : ∀ y : ℝ, BP 1 y ≤ BP 4 y := fun y => by unfold BP; gcongr <;> norm_num
  have hbd : ∀ y : ℝ, ∀ w ∈ Metric.closedBall (2 + y * I) 10, ‖zetaF w‖ ≤ BP 4 y :=
    fun y _ hw => (norm_zetaF_le_BPz2 y hw).trans ((GoldbachEnergy.zeta_growth_le_conductor_one y).trans (hBP14 y))
  have hlog_bd : ∀ y : ℝ, Real.log (BP 4 y / 0.355) ≤ 65 + 11 * Real.sqrt |y| := fun y =>
    (Real.log_le_log (div_pos (by linarith [one_le_BP (N := 4) y]) (by norm_num))
      (div_le_div_of_nonneg_right (by linarith) (by norm_num))).trans (log_BP4_le_sqrt y)
  have hlog_bd1 : ∀ y : ℝ, Real.log ((BP 1 y + 1) / 0.355) ≤ 60 + 11 * Real.sqrt |y| := fun y => by
    have h1 : (BP 1 y + 1) / 0.355 ≤ ((BP 4 y + 1) / 0.355) / 1000 := by
      have hb1 : 1 ≤ BP 1 y := by linarith [one_le_BP (N := 1) y]
      have hratio : 1000 * (BP 1 y + 1) ≤ BP 4 y := by
        unfold BP; push_cast
        have h1 : (1 : ℝ) ≤ 1.25 * (|y| + 11) := by linarith [abs_nonneg y]
        have h2 : (1 : ℝ) ≤ (1.25 * (|y| + 11)) ^ (10 : ℝ) := Real.one_le_rpow h1 (by norm_num)
        have hge1 : (1 : ℝ) ≤ (|y| + 22) * (1.25 * (|y| + 11)) ^ (10 : ℝ) := by nlinarith [abs_nonneg y, h2]
        nlinarith only [hge1]
      rw [div_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith only [hratio]
    have hl := Real.log_le_log (div_pos (by linarith [one_le_BP (N := 1) y]) (by norm_num)) h1
    rw [Real.log_div (div_pos (by linarith [one_le_BP (N := 4) y]) (by norm_num)).ne' (by norm_num)] at hl
    have hl1000 : 5 ≤ Real.log (1000 : ℝ) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact exp_le_pow_taylor 5 5 0 1000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith [log_BP4_le_sqrt y]
  have hZ_ld := norm_logDeriv_left_of_BP differentiable_zetaF zetaF_center_ge hbd (fun _ h1 h2 => zetaF_ne_zero_strip h1 h2)
  have hleft := norm_left_integral_logHat hc hη hη_hi hZ_ld
  have hgh := fun k => good_height_of_BP differentiable_zetaF zetaF_center_ge hbd (fun _ h1 h2 => zetaF_ne_zero_strip h1 h2) (fun _ h => zetaF_ne_zero_right h) k
  let T : ℕ → ℝ := fun k => Classical.choose (hgh k)
  have hTspec : ∀ k : ℕ, T k ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 2) ∧ NoZerosOnSides zetaF (zT (T k)) (wT (T k)) ∧
      ∀ σ ∈ [[(-1 / 2 : ℝ), 3 / 2]],
        ‖logDeriv zetaF ((σ : ℂ) + (T k : ℂ) * I)‖ ≤
          (65 + 11 * Real.sqrt ((k : ℝ) + 2)) *
            ((2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8) ∧
        ‖logDeriv zetaF ((σ : ℂ) + ((-T k : ℝ) : ℂ) * I)‖ ≤
          (65 + 11 * Real.sqrt ((k : ℝ) + 2)) *
            ((2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8) :=
    fun k => Classical.choose_spec (hgh k)
  have hzero_bd : ∀ k : ℕ, ‖∑ u ∈ zerosRectD zetaF (T k), (multRectD zetaF (T k) u : ℂ) * hatMellin c η u‖ ≤
      Real.sqrt c * 1.005 * (2 * Real.log ((b + 4) / (2 * π)) + 3.2) := by
    intro k
    have hline : ∀ u ∈ zerosRectD zetaF (T k), u.re = 1 / 2 := fun u hu => by
      have hm := (mem_filter.mp hu).1
      have hfu := eq_zero_of_mem_zerosIn differentiable_zetaF hm
      rcases GoldbachEnergy.zeta_critical_or_zero rh hu with rfl | hre
      · exfalso; have h0 := zetaF_of_ne (by norm_num : (0 : ℂ) ≠ 1)
        simp only [zero_sub, neg_mul, one_mul] at h0
        have := riemannZeta_zero; rw [h0, this] at hfu; norm_num at hfu
      · exact hre
    obtain ⟨a, _, _, hnc, hs, hsum⟩ := middle_zero_sum_zeta rh hb
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ Real.sqrt c * 1.005 * ∑ u ∈ zerosRectD zetaF (T k), (multRectD zetaF (T k) u : ℝ) * (4 * b / (b ^ 2 + u.im ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu => ?_
          rw [norm_mul, Complex.norm_natCast]
          have hnc' : ‖hatMellin c η u‖ ≤ Real.sqrt c * 1.005 * (4 * (2 / η) / ((2 / η) ^ 2 + u.im ^ 2)) := by
            have hu_eq : u = (1 / 2 : ℂ) + (u.im : ℂ) * I := by apply Complex.ext <;> simp [hline u hu]
            have h0 := norm_hatMellin_critical hc hη hη_hi u.im
            rw [← hu_eq] at h0
            linarith only [h0]
          have hmul := mul_le_mul_of_nonneg_left hnc' (Nat.cast_nonneg (multRectD zetaF (T k) u))
          dsimp [b]; linarith only [hmul]
      _ ≤ Real.sqrt c * 1.005 * (2 * Real.log ((b + 4) / (2 * π)) + 3.2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hf_nn : ∀ x : ℝ, 0 ≤ 4 * b / (b ^ 2 + x ^ 2) := fun x => div_nonneg (by linarith only [hb]) (by nlinarith only [hb, sq_nonneg x])
          refine (sum_mult_le_tsum_inf (fun u hu => by
            have hne := (mem_zerosIn (mem_filter.mp hu).1).2
            have hnn := MeromorphicOn.AnalyticOnNhd.divisor_nonneg
              (fun w _ => differentiable_zetaF.analyticAt w :
                AnalyticOnNhd ℂ zetaF (Metric.closedBall 2 (RT (T k)))) u
            exact Nat.pos_of_ne_zero fun hz => hne (by
              have hle0 : divB zetaF 2 (RT (T k)) u ≤ 0 := Int.toNat_eq_zero.mp hz
              exact le_antisymm hle0 hnn))
            (fun u hu => by
              rw [multRectD_eq_zeta_order hu (hline u hu)]
              have hu1 : u ≠ 1 := fun h => by have := hline u hu; rw [h] at this; norm_num at this
              have hz : riemannZeta u = 0 := by
                have h := eq_zero_of_mem_zerosIn differentiable_zetaF (mem_filter.mp hu).1
                rw [zetaF_of_ne hu1] at h
                exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hu1)
              exact hnc u ⟨hz, by linarith [hline u hu], by linarith [hline u hu]⟩)
            hf_nn hs).trans hsum
  have hrect_eq : ∀ k : ℕ,
      ∑ u ∈ zerosRectD zetaF (T k), (multRectD zetaF (T k) u : ℂ) * hatMellin c η u =
      (1 / (2 * π) : ℂ) * (∫ y : ℝ in (-T k)..(T k), logDeriv zetaF ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * π) : ℂ) * (∫ y : ℝ in (-T k)..(T k), logDeriv zetaF (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
      (1 / (2 * π * I)) *
        ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), logDeriv zetaF ((x : ℂ) + ((-T k : ℝ) : ℂ) * I) * hatMellin c η ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)) -
         (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), logDeriv zetaF ((x : ℂ) + (T k : ℂ) * I) * hatMellin c η ((x : ℂ) + (T k : ℂ) * I))) := by
    intro k
    have hTpos : 0 < T k := by linarith [(hTspec k).1.1]
    have hsub : [[(zT (T k)).re, (wT (T k)).re]] ×ℂ [[(zT (T k)).im, (wT (T k)).im]] ⊆ Metric.ball (2 : ℂ) (RT (T k) / 2) := by
      intro s hs; rw [Metric.mem_ball, dist_eq_norm]
      have hre : s.re ∈ [[-1 / 2, 3 / 2]] := by simpa [zT, wT] using hs.1
      have him : s.im ∈ [[-T k, T k]] := by simpa [zT, wT] using hs.2
      rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)] at hre
      rw [uIcc_of_le (by linarith : -T k ≤ T k)] at him
      have hn := Complex.norm_le_abs_re_add_abs_im (s - 2)
      simp only [Complex.sub_re, Complex.re_ofNat, Complex.sub_im, Complex.im_ofNat, sub_zero] at hn
      have h1 : |s.re - 2| ≤ 5 / 2 := abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
      have h2 : |s.im| ≤ T k := abs_le.mpr ⟨him.1, him.2⟩
      unfold RT; linarith only [hn, h1, h2]
    have hr := rectInt_logDeriv_mul differentiable_zetaF
      (by unfold RT; linarith) (zetaF_ne_zero_right (by norm_num))
      (by simp [zT, wT]; norm_num) (by simp [zT, wT]; linarith) hsub (hTspec k).2.1 isOpen_univ (subset_univ _)
      (differentiable_hatMellin hc hη).differentiableOn
    unfold rectInt at hr; simp only [zT_re, zT_im, wT_re, wT_im, smul_eq_mul] at hr
    have heqS : (zerosIn zetaF 2 (RT (T k)) (RT (T k) / 2)).filter
        (fun u => (-1 / 2 : ℝ) < u.re ∧ u.re < 3 / 2 ∧ -T k < u.im ∧ u.im < T k) = zerosRectD zetaF (T k) := by
      ext x; simp [zerosRectD, zT, wT]
    rw [heqS] at hr
    have h2piI : (2 * π * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hdiv := congrArg (fun z : ℂ => z / (2 * π * I)) hr
    have hrhs : (2 * π * I * ∑ x ∈ zerosRectD zetaF (T k), ((divB zetaF 2 (RT (T k))) x).toNat * hatMellin c η x) / (2 * π * I) =
        ∑ u ∈ zerosRectD zetaF (T k), (multRectD zetaF (T k) u : ℂ) * hatMellin c η u := by
      rw [mul_div_cancel_left₀ _ h2piI]; rfl
    rw [hrhs] at hdiv
    rw [← hdiv]
    have hdivI : ∀ A : ℂ, (I * A) / (2 * π * I) = (1 / (2 * π) : ℂ) * A := fun A => by
      field_simp [hpi, Complex.I_ne_zero]
    rw [sub_div, add_div, sub_div, hdivI, hdivI]
    push_cast; ring
  have hC3_nn : 0 ≤ C3 := tsum_nonneg fun n => mul_nonneg vonMangoldt_nonneg (by positivity)
  -- Wait: keep `hint_zR` above `hpole_id` so `hsplitR` uses it directly!
  have hint_zR : Integrable (fun y : ℝ => logDeriv zetaF ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    refine (integrable_inv_one_add_sq.const_mul ((C3 + 2) * (c ^ (3 / 2 : ℝ) * ((Real.exp (η * (3 / 2)) + 2 + Real.exp (-η * (3 / 2))) / η)))).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((Continuous.div (differentiable_zetaF.deriv.continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const)))
        (differentiable_zetaF.continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const)))
        (fun y => zetaF_ne_zero_right (by simp; norm_num))).mul
        ((differentiable_hatMellin hc hη).continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const)))).aestronglyMeasurable
    · rw [norm_mul]
      have hldR : ‖logDeriv zetaF ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ C3 + 2 := by
        simpa using norm_logDeriv_zetaF_right y
      have hm := norm_hatMellin_gen hc hη (σ := 3 / 2) (t := y) (Or.inl (by norm_num))
      push_cast at hm
      refine (mul_le_mul hldR hm (norm_nonneg _) (by linarith)).trans ?_
      have heq_f : (C3 + 2) * (c ^ (3 / 2 : ℝ) * ((Real.exp (η * (3 / 2)) + 2 + Real.exp (-η * (3 / 2))) / η)) * (1 + y ^ 2)⁻¹ =
          (C3 + 2) * (c ^ (3 / 2 : ℝ) * ((Real.exp (η * (3 / 2)) + 2 + Real.exp (-η * (3 / 2))) / (η * (1 + y ^ 2)))) := by
        field_simp [hη.ne']
      rw [heq_f]
      gcongr; norm_num
  -- Pole contribution: (1/(2π)) * ∫ (1/(s-1)) * hatMellin s on Re s = 3/2 = hatMellin 1 + (1/(2π)) * ∫ on Re s = -1/2!
  have hpole_id : (1 / (2 * π) : ℂ) * (∫ y : ℝ, logDeriv zetaF ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) =
      hatMellin c η 1 - ∑' m : ℕ, ((Λ m : ℂ) * (logHat c η m : ℂ)) +
      (1 / (2 * π) : ℂ) * (∫ y : ℝ, (1 / (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hlin : ∀ k : ℕ,
        hatMellin c η 1 =
        (1 / (2 * π) : ℂ) * (∫ y : ℝ in (-T k)..(T k), (1 / ((3 / 2 : ℂ) + (y : ℂ) * I - 1)) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * π) : ℂ) * (∫ y : ℝ in (-T k)..(T k), (1 / (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
        (1 / (2 * π * I)) *
          ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), (1 / ((x : ℂ) + ((-T k : ℝ) : ℂ) * I - 1)) * hatMellin c η ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)) -
           (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), (1 / ((x : ℂ) + (T k : ℂ) * I - 1)) * hatMellin c η ((x : ℂ) + (T k : ℂ) * I))) := by
      intro k
      have hTpos : 0 < T k := by linarith [(hTspec k).1.1]
      have hsub : [[(zT (T k)).re, (wT (T k)).re]] ×ℂ [[(zT (T k)).im, (wT (T k)).im]] ⊆ Metric.ball (2 : ℂ) (RT (T k) / 2) := by
        intro s hs; rw [Metric.mem_ball, dist_eq_norm]
        have hre : s.re ∈ [[-1 / 2, 3 / 2]] := by simpa [zT, wT] using hs.1
        have him : s.im ∈ [[-T k, T k]] := by simpa [zT, wT] using hs.2
        rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)] at hre
        rw [uIcc_of_le (by linarith : -T k ≤ T k)] at him
        have hn := Complex.norm_le_abs_re_add_abs_im (s - 2)
        simp only [Complex.sub_re, Complex.re_ofNat, Complex.sub_im, Complex.im_ofNat, sub_zero] at hn
        have h1 : |s.re - 2| ≤ 5 / 2 := abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
        have h2 : |s.im| ≤ T k := abs_le.mpr ⟨him.1, him.2⟩
        unfold RT; linarith only [hn, h1, h2]
      have hside : NoZerosOnSides (fun s : ℂ => s - 1) (zT (T k)) (wT (T k)) :=
        ⟨fun x _ h => by have := congrArg Complex.im h; simp [zT] at this; linarith,
         fun x _ h => by have := congrArg Complex.im h; simp [wT] at this; linarith,
         fun y _ h => by have := congrArg Complex.re h; simp [wT] at this; norm_num at this,
         fun y _ h => by have := congrArg Complex.re h; simp [zT] at this; norm_num at this⟩
      have hr := rectInt_logDeriv_mul (f := fun s : ℂ => s - 1) (differentiable_id.sub_const 1)
        (by unfold RT; linarith) (by norm_num)
        (by simp [zT, wT]; norm_num) (by simp [zT, wT]; linarith) hsub hside isOpen_univ (subset_univ _)
        (differentiable_hatMellin hc hη).differentiableOn
      have hord1 : divB (fun s : ℂ => s - 1) 2 (RT (T k)) 1 = 1 := by
        rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply (f := fun s : ℂ => s - 1)
          (fun w _ => (differentiable_id.sub_const 1).analyticAt w)
          (Metric.mem_closedBall.mpr (by rw [dist_eq_norm, show ‖(1 : ℂ) - 2‖ = 1 by norm_num]; unfold RT; linarith))]
        have h1_ord : analyticOrderAt (fun s : ℂ => s - 1) 1 = 1 := by
          simpa using analyticOrderAt_id_sub_const (1 : ℂ)
        rw [h1_ord]; rfl
      have hsum1 : ∑ u ∈ (zerosIn (fun s : ℂ => s - 1) 2 (RT (T k)) (RT (T k) / 2)).filter
          (fun u => (zT (T k)).re < u.re ∧ u.re < (wT (T k)).re ∧ (zT (T k)).im < u.im ∧ u.im < (wT (T k)).im),
          ((divB (fun s : ℂ => s - 1) 2 (RT (T k)) u).toNat : ℂ) * hatMellin c η u = hatMellin c η 1 := by
        have h1mem : (1 : ℂ) ∈ (zerosIn (fun s : ℂ => s - 1) 2 (RT (T k)) (RT (T k) / 2)).filter
            (fun u => (zT (T k)).re < u.re ∧ u.re < (wT (T k)).re ∧ (zT (T k)).im < u.im ∧ u.im < (wT (T k)).im) := by
          rw [mem_filter, zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support]
          refine ⟨⟨by rw [hord1]; norm_num, by rw [show ‖(1 : ℂ) - 2‖ = 1 by norm_num]; unfold RT; linarith⟩,
            by simp [zT, wT]; norm_num; linarith⟩
        rw [Finset.sum_eq_single (1 : ℂ)]
        · rw [hord1]; simp
        · intro u hu hne
          have h0 := eq_zero_of_mem_zerosIn (differentiable_id.sub_const 1) (mem_filter.mp hu).1
          exact absurd (sub_eq_zero.mp h0) hne
        · intro h; exact absurd h1mem h
      have hld1 : ∀ s : ℂ, logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
        intro s; rw [logDeriv_apply, deriv_sub_const, deriv_id'']
      rw [hsum1] at hr; simp_rw [hld1] at hr
      unfold rectInt at hr; simp only [zT_re, zT_im, wT_re, wT_im, smul_eq_mul] at hr
      have h2piI : (2 * π * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hdiv := congrArg (fun z : ℂ => z / (2 * π * I)) hr
      rw [mul_div_cancel_left₀ _ h2piI] at hdiv
      rw [← hdiv]
      have hdivI : ∀ A : ℂ, (I * A) / (2 * π * I) = (1 / (2 * π) : ℂ) * A := fun A => by
        field_simp [hpi, Complex.I_ne_zero]
      rw [sub_div, add_div, sub_div, hdivI, hdivI]
      push_cast; ring
    have hint_pR : Integrable (fun y : ℝ => (1 / ((3 / 2 : ℂ) + (y : ℂ) * I - 1)) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
      refine (integrable_inv_one_add_sq.const_mul (2 * (c ^ (3 / 2 : ℝ) * ((Real.exp (η * (3 / 2)) + 2 + Real.exp (-η * (3 / 2))) / η)))).mono'
        (((continuous_const.div ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const)
          (fun y h => by have := congrArg Complex.re h; simp at this; norm_num at this)).mul
          ((differentiable_hatMellin hc hη).continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const))))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [norm_mul, norm_div, norm_one]
          have h1 : 1 / 2 ≤ ‖(3 / 2 : ℂ) + (y : ℂ) * I - 1‖ := by
            have := Complex.abs_re_le_norm ((3 / 2 : ℂ) + (y : ℂ) * I - 1); simp at this; norm_num at this; exact this
          have hm := norm_hatMellin_gen hc hη (σ := 3 / 2) (t := y) (Or.inl (by norm_num))
          push_cast at hm
          have h12 : 1 / ‖(3 / 2 : ℂ) + (y : ℂ) * I - 1‖ ≤ 2 := by
            calc 1 / ‖(3 / 2 : ℂ) + (y : ℂ) * I - 1‖ ≤ 1 / (1 / 2) :=
                  div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
              _ = 2 := by norm_num
          refine (mul_le_mul h12 hm (norm_nonneg _) (by norm_num)).trans ?_
          have heq_f : 2 * (c ^ (3 / 2 : ℝ) * ((Real.exp (η * (3 / 2)) + 2 + Real.exp (-η * (3 / 2))) / η)) * (1 + y ^ 2)⁻¹ =
              2 * (c ^ (3 / 2 : ℝ) * ((Real.exp (η * (3 / 2)) + 2 + Real.exp (-η * (3 / 2))) / (η * (1 + y ^ 2)))) := by
            field_simp [hη.ne']
          rw [heq_f]
          gcongr; norm_num)
    have hint_pL : Integrable (fun y : ℝ => (1 / (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      have h1_int : Integrable (fun y : ℝ => (1 : ℝ) / (1 / 4 + y ^ 2)) :=
        ((integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul 4).congr (ae_of_all _ fun y => by field_simp; ring)
      refine (h1_int.const_mul (c ^ (-(1 / 2 : ℝ)) * ((Real.exp (η * (-1 / 2)) + 2 + Real.exp (-η * (-1 / 2))) / η))).mono'
        (((continuous_const.div ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const)
          (fun y h => by have := congrArg Complex.re h; simp at this; norm_num at this)).mul
          ((differentiable_hatMellin hc hη).continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const))))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [norm_mul, norm_div, norm_one]
          have h1 : 1 ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1‖ := by
            have := Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)
            have hre : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1).re = -3 / 2 := by simp; norm_num
            rw [hre] at this; norm_num at this; push_cast; linarith only [this]
          have hm := norm_hatMellin_gen hc hη (σ := -1 / 2) (t := y) (Or.inl (by norm_num))
          rw [show (-1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hm
          refine (mul_le_mul (div_le_one_of_le₀ h1 (norm_nonneg _)) hm (norm_nonneg _) (by norm_num)).trans_eq ?_
          field_simp [hη.ne'])
    have hT_top : Tendsto T atTop atTop :=
      tendsto_atTop_mono (fun k => (hTspec k).1.1) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hT_bot : Tendsto (fun k => -T k) atTop atBot := tendsto_neg_atTop_atBot.comp hT_top
    have hhz : Tendsto (fun k : ℕ => (1 / (2 * π * I)) *
        ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), (1 / ((x : ℂ) + ((-T k : ℝ) : ℂ) * I - 1)) * hatMellin c η ((x : ℂ) + ((-T k : ℝ) : ℂ) * I)) -
         (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), (1 / ((x : ℂ) + (T k : ℂ) * I - 1)) * hatMellin c η ((x : ℂ) + (T k : ℂ) * I))))
        atTop (𝓝 0) := by
      have := horiz_tendsto_zero (f := fun s : ℂ => s - 1) hc hη T (fun k => (hTspec k).1)
        (fun k σ _ => by
          have h1 : ∀ S : ℝ, (S = T k ∨ S = -T k) → ‖logDeriv (fun w : ℂ => w - 1) ((σ : ℂ) + (S : ℂ) * I)‖ ≤
              (65 + 11 * Real.sqrt ((k : ℝ) + 2)) * ((2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8) := by
            intro S hS; rw [logDeriv_apply, deriv_sub_const, deriv_id'', norm_div, norm_one]
            have hge1 : 1 ≤ ‖(σ : ℂ) + (S : ℂ) * I - 1‖ := by
              have hT1 : 1 ≤ T k := by linarith [(hTspec k).1.1]
              have him_eq : ((σ : ℂ) + (S : ℂ) * I - 1).im = S := by simp
              have hle := Complex.abs_im_le_norm ((σ : ℂ) + (S : ℂ) * I - 1)
              rw [him_eq] at hle
              have hSabs : T k ≤ |S| := by
                rcases hS with rfl | rfl
                · rw [abs_of_pos (by linarith : 0 < T k)]
                · rw [abs_neg, abs_of_pos (by linarith : 0 < T k)]
              linarith only [hT1, hSabs, hle]
            have hl1 : 0 < Real.log (10 / 6) := Real.log_pos (by norm_num)
            have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have ha : 1 ≤ 65 + 11 * Real.sqrt ((k : ℝ) + 2) := by linarith [Real.sqrt_nonneg ((k : ℝ) + 2)]
            have hb' : 1 ≤ (2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8 := by
              have : 0 ≤ 2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2 := by positivity
              linarith [div_nonneg this hl2.le]
            exact (div_le_one_of_le₀ hge1 (norm_nonneg _)).trans (by nlinarith only [ha, hb'])
          exact ⟨h1 _ (Or.inl rfl), h1 _ (Or.inr rfl)⟩)
      simpa [logDeriv_apply, deriv_sub_const, deriv_id''] using this
    have hp_eq := tendsto_nhds_unique tendsto_const_nhds
      (((MeasureTheory.intervalIntegral_tendsto_integral hint_pR hT_bot hT_top).const_mul (1 / (2 * π) : ℂ) |>.sub
        ((MeasureTheory.intervalIntegral_tendsto_integral hint_pL hT_bot hT_top).const_mul (1 / (2 * π) : ℂ)) |>.add hhz).congr
        (fun k => (hlin k).symm))
    have hZ_R : -(1 / (2 * π) : ℂ) * (∫ y : ℝ, logDeriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) =
        ∑' m : ℕ, ((Λ m : ℂ) * (logHat c η m : ℂ)) := by
      have h0 := right_line_identity (1 : DirichletCharacter ℂ 1) hc hη
      rw [TernaryGoldbach.Explicit.LFunction_one_mod_one] at h0
      rw [h0]; congr 1; ext m
      rw [show (m : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, mul_one]
    have hsplitR : ∫ y : ℝ, logDeriv zetaF ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I) =
        (∫ y : ℝ, (1 / ((3 / 2 : ℂ) + (y : ℂ) * I - 1)) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) +
        (∫ y : ℝ, logDeriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
      have hptR : ∀ y : ℝ, logDeriv zetaF ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I) =
          (1 / ((3 / 2 : ℂ) + (y : ℂ) * I - 1)) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I) +
          logDeriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I) := fun y => by
        have h1 : (3 / 2 : ℂ) + (y : ℂ) * I ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; norm_num at this
        have h2 : riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) ≠ 0 :=
          riemannZeta_ne_zero_of_one_lt_re (by simp; norm_num)
        rw [logDeriv_zetaF_eq h1 h2, add_mul]
      have hint_rzR : Integrable (fun y : ℝ => logDeriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) :=
        (hint_zR.sub hint_pR).congr (ae_of_all _ fun y => by
          change logDeriv zetaF ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I) -
            (1 / ((3 / 2 : ℂ) + (y : ℂ) * I - 1)) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I) = _
          rw [hptR y]; ring)
      rw [← integral_add hint_pR hint_rzR]
      exact integral_congr_ae (ae_of_all _ hptR)
    rw [add_zero] at hp_eq
    rw [hsplitR, mul_add]
    have hZ_R' : (1 / (2 * π) : ℂ) * ∫ (y : ℝ), logDeriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I) =
        -(∑' m : ℕ, ((Λ m : ℂ) * (logHat c η m : ℂ))) := by linear_combination -hZ_R
    rw [hZ_R']; linear_combination -hp_eq
  -- Apply same limit to `zetaF` and subtract `1/(s-1)` on `Re s = -1/2`!
  have hT_top : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun k => (hTspec k).1.1) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hT_bot : Tendsto (fun k => -T k) atTop atBot := tendsto_neg_atTop_atBot.comp hT_top
  have hint_zL : Integrable (fun y : ℝ => logDeriv zetaF (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have h1_int : Integrable (fun y : ℝ => (1 : ℝ) / (1 / 4 + y ^ 2)) :=
      ((integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul 4).congr (ae_of_all _ fun y => by field_simp; ring)
    refine (((h1_int.const_mul 65).add (integrable_sqrt_abs_div.1.const_mul 11)).const_mul
      ((2 / Real.log 2 + 4.8) * (c ^ (-(1 / 2 : ℝ)) * ((Real.exp (η * (-1 / 2)) + 2 + Real.exp (-η * (-1 / 2))) / η)))).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((Continuous.div (differentiable_zetaF.deriv.continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const)))
        (differentiable_zetaF.continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const)))
        (fun y => zetaF_ne_zero_strip (by simp; norm_num) (by simp; norm_num))).mul
        ((differentiable_hatMellin hc hη).continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const)))).aestronglyMeasurable
    · rw [norm_mul]
      have hm := norm_hatMellin_gen hc hη (σ := -1 / 2) (t := y) (Or.inl (by norm_num))
      rw [show (-1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hm
      exact (mul_le_mul (hZ_ld y) hm (norm_nonneg _) (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)).trans_eq (by
        simp only [Pi.add_apply]; field_simp [hη.ne'])
  have ht_lim := ((MeasureTheory.intervalIntegral_tendsto_integral hint_zR hT_bot hT_top).const_mul (1 / (2 * π) : ℂ) |>.sub
    ((MeasureTheory.intervalIntegral_tendsto_integral hint_zL hT_bot hT_top).const_mul (1 / (2 * π) : ℂ)) |>.add
    (horiz_tendsto_zero hc hη T (fun k => (hTspec k).1) (fun k σ hσ => (hTspec k).2.2 σ hσ))).congr (fun k => (hrect_eq k).symm)
  have hnorm_lim : ‖(1 / (2 * π) : ℂ) * (∫ y : ℝ, logDeriv zetaF ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * π) : ℂ) * (∫ y : ℝ, logDeriv zetaF (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
      Real.sqrt c * 1.005 * (2 * Real.log ((b + 4) / (2 * π)) + 3.2) := by
    rw [add_zero] at ht_lim
    exact le_of_tendsto' ((continuous_norm.tendsto _).comp ht_lim) hzero_bd
  have hleft_zeta : ‖(1 / (2 * π) : ℂ) * ∫ y : ℝ, logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
      hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 3000 / (η * Real.sqrt c) :=
    norm_left_integral_logHat hc hη hη_hi (fun y => by
      have h1 : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; norm_num at this
      have hz : riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0 :=
        zeta_ne_zero_of_zetaF h1 (zetaF_ne_zero_strip (by simp; norm_num) (by simp; norm_num))
      have heq : logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
          logDeriv zetaF (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - 1 / (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1) := by
        rw [logDeriv_zetaF_eq h1 hz]; ring
      rw [heq]
      have hp1 : ‖1 / (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)‖ ≤ 1 := by
        rw [norm_div, norm_one]; apply div_le_one_of_le₀ _ (norm_nonneg _)
        have hle := Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)
        have hre : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1).re = -3 / 2 := by simp; norm_num
        rw [hre] at hle; norm_num at hle; push_cast; linarith only [hle]
      have hldZ' := norm_logDeriv_zetaF_left_tight hlog_bd1 y
      have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have h15 : (1 : ℝ) ≤ 5 * (2 / Real.log 2 + 4.8) := by
        have := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl2.le; linarith
      exact (norm_sub_le _ _).trans (by linarith only [hp1, hldZ', h15]))
  have hdiff_eq : hatMellin c η 1 - ((∑' m : ℕ, Λ m * logHat c η m : ℝ) : ℂ) =
      (((1 / (2 * π) : ℂ) * (∫ y : ℝ, logDeriv zetaF ((3 / 2 : ℂ) + (y : ℂ) * I) * hatMellin c η ((3 / 2 : ℂ) + (y : ℂ) * I))) -
        ((1 / (2 * π) : ℂ) * (∫ y : ℝ, logDeriv zetaF (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)))) +
      (1 / (2 * π) : ℂ) * (∫ y : ℝ, logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    rw [Complex.ofReal_tsum]
    have hpL_sub : ∫ y : ℝ, logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
        (∫ y : ℝ, logDeriv zetaF (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, (1 / (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      have hint_pL : Integrable (fun y : ℝ => (1 / (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
        have h1_int : Integrable (fun y : ℝ => (1 : ℝ) / (1 / 4 + y ^ 2)) :=
          ((integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul 4).congr (ae_of_all _ fun y => by field_simp; ring)
        refine (h1_int.const_mul (c ^ (-(1 / 2 : ℝ)) * ((Real.exp (η * (-1 / 2)) + 2 + Real.exp (-η * (-1 / 2))) / η))).mono'
          (((continuous_const.div ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const)
            (fun y h => by have := congrArg Complex.re h; simp at this; norm_num at this)).mul
            ((differentiable_hatMellin hc hη).continuous.comp (continuous_const.add (continuous_ofReal.mul continuous_const))))).aestronglyMeasurable
          (ae_of_all _ fun y => by
            rw [norm_mul, norm_div, norm_one]
            have h1 : 1 ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1‖ := by
              have hle := Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)
              have hre : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1).re = -3 / 2 := by simp; norm_num
              rw [hre] at hle; norm_num at hle; push_cast; linarith only [hle]
            have hm := norm_hatMellin_gen hc hη (σ := -1 / 2) (t := y) (Or.inl (by norm_num))
            rw [show (-1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hm
            refine (mul_le_mul (div_le_one_of_le₀ h1 (norm_nonneg _)) hm (norm_nonneg _) (by norm_num)).trans_eq ?_
            field_simp [hη.ne'])
      rw [← integral_sub hint_zL hint_pL]; congr 1; ext y
      have h1 : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; norm_num at this
      have hz : riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0 :=
        zeta_ne_zero_of_zetaF h1 (zetaF_ne_zero_strip (by simp; norm_num) (by simp; norm_num))
      rw [logDeriv_zetaF_eq h1 hz]; ring
    rw [hpL_sub]; push_cast at hpole_id ⊢; linear_combination -hpole_id
  have hre_bd : (hatMellin c η 1).re - ∑' m : ℕ, Λ m * logHat c η m ≤
      Real.sqrt c * 1.005 * (2 * Real.log ((b + 4) / (2 * π)) + 3.2) + 3000 / (η * Real.sqrt c) := by
    have h1 := Complex.re_le_norm (hatMellin c η 1 - ((∑' m : ℕ, Λ m * logHat c η m : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re, hdiff_eq] at h1
    exact h1.trans ((norm_add_le _ _).trans (add_le_add hnorm_lim hleft_zeta))
  linarith [hatMellin_one_ge hc hη]

private theorem middle_num_ineq {c η : ℝ} {n : ℕ} (hc0 : 0 < c) (hη0 : 0 < η)
    (hc_lo : (8.749e11 : ℝ) ≤ c) (hc_hi : c ≤ (10 : ℝ) ^ 18) (hhi : n ≤ 10 ^ 18)
    (hηc : η * c = (45 / 100 : ℝ) * (Bmid : ℝ)) :
    Real.sqrt c * 1.005 * (2 * Real.log (4 * (2 / η + 3) / (2 * π)) + 2.64) +
    Real.sqrt c * 1.005 * (2 * Real.log ((2 / η + 4) / (2 * π)) + 3.2) +
    6000 / (η * Real.sqrt c) + 9 * Real.sqrt (n : ℝ) < η * c := by
  have hη_eq : η = 0.45 * (Bmid : ℝ) / c := by rw [eq_div_iff hc0.ne']; linarith only [hηc]
  have hbc : 2 / η = (2 / (0.45 * (Bmid : ℝ))) * c := by rw [hη_eq]; field_simp [hc0.ne']
  have hlog1 : Real.log (4 * (2 / η + 3) / (2 * π)) ≤ 16.4 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have : 2 / η ≤ 1.8e7 := by rw [hbc]; dsimp [Bmid]; nlinarith
    have h1 : 4 * (2 / η + 3) / (2 * π) ≤ 1.2e7 := by rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_d6]
    exact h1.trans (exp_ge_pow_taylor 16.4 16 0.4 1.2e7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hlog2 : Real.log ((2 / η + 4) / (2 * π)) ≤ 15.0 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have : 2 / η ≤ 1.8e7 := by rw [hbc]; dsimp [Bmid]; nlinarith
    have h1 : (2 / η + 4) / (2 * π) ≤ 3e6 := by rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_d6]
    exact h1.trans (exp_ge_pow_taylor 15.0 15 0 3e6 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hsqc : Real.sqrt c ≤ 1e9 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have hsqn : Real.sqrt (n : ℝ) ≤ 1e9 := (Real.sqrt_le_left (by norm_num)).mpr (by
    have h18 : (n : ℝ) ≤ 10 ^ 18 := by exact_mod_cast hhi
    linarith [h18, (by norm_num : (10 : ℝ) ^ 18 = (1e9 : ℝ) ^ 2)])
  have hleft : 6000 / (η * Real.sqrt c) ≤ 100 := by
    rw [div_le_iff₀ (by positivity)]
    have hsc0 : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
    have heq : η * Real.sqrt c = 0.45 * (Bmid : ℝ) / Real.sqrt c := by
      rw [eq_div_iff hsc0.ne', mul_assoc, Real.mul_self_sqrt hc0.le]; linarith only [hηc]
    rw [heq]; dsimp [Bmid]; push_cast
    calc (6000 : ℝ) ≤ 100 * (0.45 * 250022462726 / 1e9) := by norm_num
      _ ≤ 100 * (0.45 * 250022462726 / Real.sqrt c) := by gcongr
  have h2η_ge : (10 : ℝ) ≤ 2 / η := by rw [le_div_iff₀ hη0]; dsimp [Bmid] at hηc; nlinarith only [hηc, hc_lo]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hlog1_nn : 0 ≤ 2 * Real.log (4 * (2 / η + 3) / (2 * π)) + 2.64 := by
    have hl1 : 0 ≤ Real.log (4 * (2 / η + 3) / (2 * π)) :=
      Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith only [hpi4, h2η_ge])
    linarith only [hl1]
  have hlog2_nn : 0 ≤ 2 * Real.log ((2 / η + 4) / (2 * π)) + 3.2 := by
    have hl2 : 0 ≤ Real.log ((2 / η + 4) / (2 * π)) :=
      Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith only [hpi4, h2η_ge])
    linarith only [hl2]
  have ht1 : Real.sqrt c * 1.005 * (2 * Real.log (4 * (2 / η + 3) / (2 * π)) + 2.64) ≤ 1e9 * 1.005 * (2 * 16.4 + 2.64) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hsqc (by norm_num)) (by linarith only [hlog1]) hlog1_nn (by norm_num)
  have ht2 : Real.sqrt c * 1.005 * (2 * Real.log ((2 / η + 4) / (2 * π)) + 3.2) ≤ 1e9 * 1.005 * (2 * 15.0 + 3.2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hsqc (by norm_num)) (by linarith only [hlog2]) hlog2_nn (by norm_num)
  have hconst : (1e9 : ℝ) * 1.005 * (2 * 16.4 + 2.64) + 1e9 * 1.005 * (2 * 15.0 + 3.2) + 100 + 9 * 1e9 <
      45 / 100 * (250022462726 : ℝ) := by norm_num
  have hBval : (Bmid : ℝ) = 250022462726 := by norm_num [Bmid]
  rw [hηc, hBval]; linarith only [ht1, ht2, hleft, hsqn, hconst]

/-- Master middle-range theorem: every prime `n ≡ 3 (mod 4)` in `(10^12, 10^18]` is a sum of 3 primes `≡ 1 (mod 4)`. -/
theorem middle_mod4_1e12_to_1e18 (rh : RiemannHypothesis)
    (grh4 : ∀ s : ℂ, 0 < s.re → s.re < 1 → chi4.LFunction s = 0 → s.re = 1 / 2)
    {n : ℕ} (hm : n % 4 = 3) (hlo : 10 ^ 12 < n) (hhi : n ≤ 10 ^ 18) : Triple1 n := by
  set c : ℝ := (n : ℝ) - 66 - (Bmid : ℝ) / 2
  set η : ℝ := (9 / 10 : ℝ) * (Bmid : ℝ) / (2 * c)
  have hc_lo : (8.749e11 : ℝ) ≤ c := by
    dsimp [c, Bmid]; have hloR : (10 ^ 12 : ℝ) < n := by exact_mod_cast hlo
    push_cast at hloR ⊢; linarith
  have hc_hi : c ≤ (10 : ℝ) ^ 18 := by
    dsimp [c, Bmid]; have hhiR : (n : ℝ) ≤ 10 ^ 18 := by exact_mod_cast hhi
    push_cast at hhiR ⊢; linarith
  have hc0 : 0 < c := by linarith
  have hη0 : 0 < η := by dsimp [η, Bmid]; positivity
  have hη_hi : η ≤ 0.13 := by dsimp [η, Bmid]; rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have hηc : η * c = (45 / 100 : ℝ) * (Bmid : ℝ) := by dsimp [η]; field_simp [hc0.ne']; ring
  have hsup_hi : c * Real.exp η ≤ (n : ℝ) - 66 := by
    have he := exp_le_pow_taylor η 0 η (1 + η + 0.54 * η ^ 2) (by simp) hη0.le (by linarith)
      (by simp; nlinarith [pow_nonneg hη0.le 2, pow_nonneg hη0.le 3, pow_nonneg hη0.le 4, pow_nonneg hη0.le 5])
    have hη_eq : η = 0.45 * (Bmid : ℝ) / c := by
      rw [eq_div_iff hc0.ne']; linarith only [hηc]
    have hmul_eq : c * (1 + η + 0.54 * η ^ 2) = c + 0.45 * (Bmid : ℝ) + 0.54 * (0.45 * (Bmid : ℝ)) ^ 2 / c := by
      rw [hη_eq]; field_simp [hc0.ne']
    have hrem : 0.54 * (0.45 * (Bmid : ℝ)) ^ 2 / c ≤ 0.05 * (Bmid : ℝ) := by
      rw [div_le_iff₀ hc0]; dsimp [Bmid] at hc_lo ⊢; norm_num at hc_lo ⊢; linarith
    have hc_def : c = (n : ℝ) - 66 - (Bmid : ℝ) / 2 := rfl
    linarith only [mul_le_mul_of_nonneg_left he hc0.le, hmul_eq, hrem, hc_def]
  have hsup_lo : (n : ℝ) - (Bmid : ℝ) ≤ c * Real.exp (-η) := by
    have he : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    have hmul_eq : c * (1 - η) = c - 0.45 * (Bmid : ℝ) := by linarith only [hηc]
    have hc_def : c = (n : ℝ) - 66 - (Bmid : ℝ) / 2 := rfl
    have hBge : (66 : ℝ) ≤ 0.05 * (Bmid : ℝ) := by dsimp [Bmid]; push_cast; norm_num
    linarith only [mul_le_mul_of_nonneg_left he hc0.le, hmul_eq, hc_def, hBge]
  have hsupp : ∀ m : ℕ, n < m → logHat c η (m : ℝ) = 0 := fun m hmn =>
    logHat_eq_zero_of_ge hc0 hη0 (by exact_mod_cast (by omega : 0 < m))
      (hsup_hi.trans (by linarith [(by exact_mod_cast hmn : (n : ℝ) < m)]))
  have hpp_le : ∑ m ∈ (Finset.Icc 1 n).filter (fun m => ¬ m.Prime), Λ m ≤ 3.0 * Real.sqrt (n : ℝ) := by
    have hsub : ∑ m ∈ (Finset.Icc 1 n).filter (fun m => ¬ m.Prime), Λ m = Chebyshev.psi n - Chebyshev.theta n := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
        show Finset.Ioc 0 n = Finset.Icc 1 n by ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
    rw [hsub]
    have hnR : (10 : ℝ) ^ 12 ≤ (n : ℝ) := by exact_mod_cast hlo.le
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsq_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt (n : ℝ) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hr3 : (n : ℝ) ^ (3 : ℝ)⁻¹ ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hr5 : (n : ℝ) ^ (5 : ℝ)⁻¹ ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hr3_sm : (n : ℝ) ^ (3 : ℝ)⁻¹ ≤ Real.sqrt (n : ℝ) / 100 := by
      have hp6 : ((n : ℝ) ^ (3 : ℝ)⁻¹) ^ 6 ≤ (Real.sqrt (n : ℝ) / 100) ^ 6 := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by linarith), show (3 : ℝ)⁻¹ * (6 : ℕ) = 2 by norm_num,
          Real.rpow_two, div_pow, show Real.sqrt (n : ℝ) ^ 6 = ((Real.sqrt (n : ℝ) ^ 2) ^ 3) by ring,
          Real.sq_sqrt (by linarith)]
        nlinarith only [hnR, sq_nonneg (n : ℝ)]
      exact le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity) hp6
    have hr5_sm : (n : ℝ) ^ (5 : ℝ)⁻¹ ≤ (n : ℝ) ^ (3 : ℝ)⁻¹ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hpsi_bd := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (n : ℝ)
    rw [show (n : ℝ) ^ (2 : ℝ)⁻¹ = Real.sqrt (n : ℝ) by rw [Real.sqrt_eq_rpow]; norm_num] at hpsi_bd
    have h1 := GoldbachEnergy.psi_affine (Real.sqrt_nonneg (n : ℝ))
    have h2 := GoldbachEnergy.psi_affine (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ n) (3 : ℝ)⁻¹)
    have h3 := GoldbachEnergy.psi_affine (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ n) (5 : ℝ)⁻¹)
    linarith only [hpsi_bd, h1, h2, h3, hr3_sm, hr5_sm, hsq_ge]
  have hpos_sum : 0 < ∑ m ∈ (Finset.Icc 1 n).filter (fun m => m.Prime ∧ m % 4 = 1),
      Real.log (m : ℝ) * logHat c η (m : ℝ) := by
    have hmain := explicit_sum_zeta hc0 hη0 hη_hi rh
    have hchi := explicit_sum_chi4 hc0 hη0 hη_hi grh4
    have htsum_eq : ∀ f : ℕ → ℝ, (∀ m, n < m → f m = 0) → ∑' m : ℕ, f m = ∑ m ∈ Finset.Icc 1 n, f m + f 0 := by
      intro f hf
      rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun m hm => hf m (by simp only [Finset.mem_range] at hm; omega))]
      have : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [this, Finset.sum_insert (by simp), add_comm]
    have hZ_fin : ∑' m : ℕ, Λ m * logHat c η m = ∑ m ∈ Finset.Icc 1 n, Λ m * logHat c η m := by
      rw [htsum_eq _ (fun m hm => by simp [hsupp m hm])]; simp
    have hC_fin : ∑' m : ℕ, Λ m * (chi4 (m : ZMod 4)).re * logHat c η m =
        ∑ m ∈ Finset.Icc 1 n, Λ m * (chi4 (m : ZMod 4)).re * logHat c η m := by
      rw [htsum_eq _ (fun m hm => by simp [hsupp m hm])]; simp
    rw [hZ_fin] at hmain; rw [hC_fin] at hchi
    have hcomb : (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 1 n, Λ m * logHat c η m +
        ∑ m ∈ Finset.Icc 1 n, Λ m * (chi4 (m : ZMod 4)).re * logHat c η m) =
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m => m % 4 = 1), Λ m * logHat c η m +
        (1 / 2 : ℝ) * ∑ m ∈ (Finset.Icc 1 n).filter (fun m => m % 2 = 0), Λ m * logHat c η m := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [chi4_apply_nat]
      have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hm4 with h0 | h1 | h2 | h3
      · simp [h0, show m % 2 = 0 by omega]
      · simp [h1, show m % 2 ≠ 0 by omega]; ring
      · simp [h2, show m % 2 = 0 by omega]
      · simp [h3, show m % 2 ≠ 0 by omega]
    have heven_le : ∑ m ∈ (Finset.Icc 1 n).filter (fun m => m % 2 = 0), Λ m * logHat c η m ≤
        3.0 * Real.sqrt (n : ℝ) := by
      have hhat2 : logHat c η 2 = 0 := by
        by_contra hne
        have hp : 0 < logHat c η 2 := lt_of_le_of_ne (logHat_nonneg _ _ _) (Ne.symm hne)
        have hl := (logHat_pos_imp hc0 hη0 (by norm_num) hp).1
        have hloR : (10 ^ 12 : ℝ) < n := by exact_mod_cast hlo
        dsimp [Bmid] at hsup_lo; push_cast at hloR; linarith
      calc _ = ∑ m ∈ ((Finset.Icc 1 n).filter (fun m => m % 2 = 0)).filter (fun m => m ≠ 2), Λ m * logHat c η m := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro m hm hnf
            have h2 : m = 2 := by
              by_contra hne; exact hnf (mem_filter.mpr ⟨hm, hne⟩)
            subst h2; simp [hhat2]
        _ ≤ ∑ m ∈ (Finset.Icc 1 n).filter (fun m => ¬ m.Prime), Λ m := by
            refine (Finset.sum_le_sum fun m _ => mul_le_of_le_one_right vonMangoldt_nonneg (logHat_le_one hη0)).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => vonMangoldt_nonneg))
            obtain ⟨hm1, hne2⟩ := mem_filter.mp hm
            obtain ⟨hI, he⟩ := mem_filter.mp hm1
            exact mem_filter.mpr ⟨hI, fun hp => hne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
              (Nat.dvd_of_mod_eq_zero he) |>.symm)⟩
        _ ≤ 3.0 * Real.sqrt (n : ℝ) := hpp_le
    have hsplit_p1 : ∑ m ∈ (Finset.Icc 1 n).filter (fun m => m % 4 = 1), Λ m * logHat c η m ≤
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m => m.Prime ∧ m % 4 = 1), Real.log (m : ℝ) * logHat c η m +
        3.0 * Real.sqrt (n : ℝ) := by
      have h1 : (Finset.Icc 1 n).filter (fun m => m % 4 = 1) =
          (Finset.Icc 1 n).filter (fun m => m.Prime ∧ m % 4 = 1) ∪
          (Finset.Icc 1 n).filter (fun m => ¬ m.Prime ∧ m % 4 = 1) := by
        ext m; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint ((Finset.Icc 1 n).filter (fun m => m.Prime ∧ m % 4 = 1))
          ((Finset.Icc 1 n).filter (fun m => ¬ m.Prime ∧ m % 4 = 1)) := by
        rw [Finset.disjoint_left]; intro m h1 h2; exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
      rw [h1, Finset.sum_union hdisj]
      refine add_le_add ?_ ?_
      · exact Finset.sum_le_sum fun m hm => by rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hm).2.1]
      · calc _ ≤ ∑ m ∈ (Finset.Icc 1 n).filter (fun m => ¬ m.Prime), Λ m :=
              (Finset.sum_le_sum fun m _ => mul_le_of_le_one_right vonMangoldt_nonneg (logHat_le_one hη0)).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
                  obtain ⟨hI, hnp, _⟩ := mem_filter.mp hm; exact mem_filter.mpr ⟨hI, hnp⟩)
                  (fun _ _ _ => vonMangoldt_nonneg))
          _ ≤ 3.0 * Real.sqrt (n : ℝ) := hpp_le
    have hnum := middle_num_ineq hc0 hη0 hc_lo hc_hi hhi hηc
    have h6000 : 3000 / (η * Real.sqrt c) + 3000 / (η * Real.sqrt c) = 6000 / (η * Real.sqrt c) := by ring
    linarith only [hmain, (abs_le.mp hchi).1, hcomb, heven_le, hsplit_p1, hnum, h6000]
  have hex : ∃ p₃ ∈ (Finset.Icc 1 n).filter (fun m => m.Prime ∧ m % 4 = 1),
      0 < Real.log (p₃ : ℝ) * logHat c η (p₃ : ℝ) := by
    by_contra hall; push_neg at hall
    linarith only [hpos_sum, Finset.sum_nonpos hall]
  obtain ⟨p₃, hp₃mem, hp₃pos⟩ := hex
  obtain ⟨_, hp₃, hm₃⟩ := mem_filter.mp hp₃mem
  have hhat_pos : 0 < logHat c η (p₃ : ℝ) :=
    pos_of_mul_pos_right hp₃pos (Real.log_nonneg (by exact_mod_cast hp₃.one_le))
  obtain ⟨hl, hu⟩ := logHat_pos_imp hc0 hη0 (by exact_mod_cast hp₃.pos) hhat_pos
  have hp₃_lo : p₃ + 66 ≤ n := by
    have : p₃ + 66 < n := by exact_mod_cast (by linarith [hu.trans_le hsup_hi] : (p₃ : ℝ) + 66 < (n : ℝ))
    omega
  have hp₃_hi : n < p₃ + Bmid :=
    by exact_mod_cast (by linarith [hsup_lo.trans_lt hl] : (n : ℝ) < (p₃ : ℝ) + (Bmid : ℝ))
  exact triple_of_pair hp₃ hm₃ hm hp₃_lo hp₃_hi

end A002145Mid

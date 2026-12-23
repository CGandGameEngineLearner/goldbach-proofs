import Mathlib
import Conjectures.TriangleLogSaving.Fb10.MajorStepA

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open Finset MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory

private lemma rpow_sum_q_neg14 (M : ℕ) :
    ∑ q₀ ∈ Finset.Icc 1 M, (q₀ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * (M : ℝ) ^ (3 / 4 : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : ((m + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        2 * (((m + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) - (m : ℝ) ^ (3 / 4 : ℝ)) := by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        set a : ℝ := (m : ℝ) ^ (1 / 4 : ℝ)
        set b : ℝ := ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
        have ha_pos : 0 < a := Real.rpow_pos_of_pos hm_pos _
        have hb_pos : 0 < b := Real.rpow_pos_of_pos hm1_pos _
        have hab_le : a ≤ b := Real.rpow_le_rpow hm_pos.le (by push_cast; linarith) (by norm_num)
        have ha4 : a ^ 4 = (m : ℝ) := by
          dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
        have hb4 : b ^ 4 = ((m + 1 : ℕ) : ℝ) := by
          dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm1_pos.le]; norm_num
        have ha3 : a ^ 3 = (m : ℝ) ^ (3 / 4 : ℝ) := by
          dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
        have hb3 : b ^ 3 = ((m + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
          dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm1_pos.le]; norm_num
        have hbinv : ((m + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) = b⁻¹ := by
          dsimp [b]; rw [Real.rpow_neg hm1_pos.le]
        rw [hbinv, ← ha3, ← hb3]
        have hdiff4 : b ^ 4 - a ^ 4 = 1 := by rw [hb4, ha4]; push_cast; ring
        have hid : (b ^ 3 - a ^ 3) * (b + a) = (b ^ 4 - a ^ 4) + a * b * (b ^ 2 - a ^ 2) := by ring
        have hge1 : 1 ≤ (b ^ 3 - a ^ 3) * (2 * b) := by
          have h1 : 0 ≤ a * b * (b ^ 2 - a ^ 2) := mul_nonneg (by positivity) (by nlinarith)
          have h2 : 1 ≤ (b ^ 3 - a ^ 3) * (b + a) := by linarith
          have h3 : 0 ≤ b ^ 3 - a ^ 3 := by nlinarith
          nlinarith
        rw [inv_le_iff_one_le_mul₀ hb_pos]
        linarith
    linarith

set_option maxHeartbeats 600000 in
private lemma majorConv_stepB {Y a b c d n : ℕ} (hY : 1025 ≤ Y) (hab : a ≤ b)
    (hc : 1 ≤ c) (hdY : d ≤ Y)
    (g : ℕ → ℝ) (hg_bd : ∀ x ∈ Ioc c d, |g x| ≤ 4 / Real.log (Y : ℝ)) :
    ‖((1 / (Real.log (Y : ℝ) : ℂ)) * ∑ q₀ ∈ majorArcDenoms (arcP Y), ∑ a₀ ∈ coprimeResidues q₀,
        ∫ β in (-(1 / ((q₀ : ℝ) * arcQ Y)))..(1 / ((q₀ : ℝ) * arcQ Y)),
          (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum a b β *
            (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d g β)) *
            e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ))) -
      ((∑ q₀ ∈ majorArcDenoms (arcP Y), singularTermBinary q₀ n) * smoothConv Y a b c d g n : ℂ)‖ ≤
      256 * (Y : ℝ) ^ (99 / 100 : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 4 := by
  set P := arcP Y
  set Q := arcQ Y
  set L := Real.log (Y : ℝ)
  set L2 := Real.log (2 * (Y : ℝ) ^ 2)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hL_ge1 : 1 ≤ L := by
    rw [Real.le_log_iff_exp_le hY_pos]
    have : (1025 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    linarith [Real.exp_one_lt_d9]
  have hL2_ge1 : 1 ≤ L2 := by
    have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
    have : (Y : ℝ) ≤ 2 * (Y : ℝ) ^ 2 := by nlinarith
    exact hL_ge1.trans (Real.log_le_log hY_pos this)
  have hP_pos : 0 < P := Real.rpow_pos_of_pos hY_pos _
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hY_pos _
  have hP1 : 1 ≤ P := arcP_ge_one (by omega)
  have hPQ : 2 * P ≤ Q := two_mul_arcP_le_arcQ (by omega)
  have happrox_rew :
      (1 / (L : ℂ)) * ∑ q₀ ∈ majorArcDenoms P, ∑ a₀ ∈ coprimeResidues q₀,
        ∫ β in (-(1 / ((q₀ : ℝ) * Q)))..(1 / ((q₀ : ℝ) * Q)),
          (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum a b β *
            (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d g β)) *
            e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ)) =
      ∑ q₀ ∈ majorArcDenoms P, ((singularTermBinary q₀ n : ℝ) : ℂ) *
        ((1 / (L : ℂ)) * ∫ β in (-(1 / ((q₀ : ℝ) * Q)))..(1 / ((q₀ : ℝ) * Q)),
          (Vsum a b β * expFn c d g β) * e (-β * (n : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₀ hq₀ => ?_
    have hq1 : 1 ≤ q₀ := (mem_Icc.mp hq₀).1
    have hq_ne : q₀ ≠ 0 := by omega
    have hfactor : ∀ a₀ ∈ coprimeResidues q₀,
        (∫ β in (-(1 / ((q₀ : ℝ) * Q)))..(1 / ((q₀ : ℝ) * Q)),
          (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum a b β *
            (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d g β)) *
            e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ))) =
        (((μ q₀ : ℂ) / (q₀.totient : ℂ)) ^ 2 * e ((a₀ : ℝ) * (-(n : ℤ) : ℝ) / (q₀ : ℝ))) *
          (∫ β in (-(1 / ((q₀ : ℝ) * Q)))..(1 / ((q₀ : ℝ) * Q)),
            (Vsum a b β * expFn c d g β) * e (-β * (n : ℝ))) := by
      intro a₀ _
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun β _ => ?_
      have he : e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ)) =
          e ((a₀ : ℝ) * (-(n : ℤ) : ℝ) / (q₀ : ℝ)) * e (-β * (n : ℝ)) := by
        rw [← e_add]; congr 1; push_cast; ring
      rw [he]; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsing : ((μ q₀ : ℂ) / (q₀.totient : ℂ)) ^ 2 *
        ∑ a₀ ∈ coprimeResidues q₀, e ((a₀ : ℝ) * (-(n : ℤ) : ℝ) / (q₀ : ℝ)) =
        ((singularTermBinary q₀ n : ℝ) : ℂ) := by
      have hram_def : ∑ a₀ ∈ coprimeResidues q₀, e ((a₀ : ℝ) * (-(n : ℤ) : ℝ) / (q₀ : ℝ)) =
          ramanujanSum q₀ (-(n : ℤ)) := by
        unfold ramanujanSum
        refine Finset.sum_congr rfl fun _ _ => rfl
      rw [hram_def, ramanujanSum_eq_ofReal_re hq1, singularTermBinary, ite_eq_right hq_ne]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_intCast, Complex.ofReal_natCast]
      ring
    rw [hsing]; ring
  rw [happrox_rew, Complex.ofReal_sum, smoothConv_eq_integral hc g, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hq_tail : ∀ q₀ ∈ majorArcDenoms P,
      ‖((singularTermBinary q₀ n : ℝ) : ℂ) *
          ((1 / (L : ℂ)) * ∫ β in (-(1 / ((q₀ : ℝ) * Q)))..(1 / ((q₀ : ℝ) * Q)),
            (Vsum a b β * expFn c d g β) * e (-β * (n : ℝ))) -
        ((singularTermBinary q₀ n : ℝ) : ℂ) *
          ((1 / (L : ℂ)) * ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
            (Vsum a b β * expFn c d g β) * e (-β * (n : ℝ)))‖ ≤
        16 * (q₀ : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (Q * (Y : ℝ)) := by
    intro q₀ hq₀
    have hq1 : 1 ≤ q₀ := (mem_Icc.mp hq₀).1
    have hqR_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
    have hq_ne : q₀ ≠ 0 := by omega
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hL_pos.le, norm_sub_rev]
    set δ : ℝ := 1 / ((q₀ : ℝ) * Q)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_half : δ ≤ 1 / 2 := by
      dsimp [δ]
      have : (2 : ℝ) ≤ (q₀ : ℝ) * Q := by
        have : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq1
        have : (2 : ℝ) ≤ Q := by linarith
        nlinarith
      exact one_div_le_one_div_of_le (by norm_num) this
    have htail := norm_beta_tail_le (n := n) (by omega) hab hdY g hg_bd hδ_pos hδ_half
    have hsing_le : |singularTermBinary q₀ n| ≤ 4 * (q₀ : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [singularTermBinary, ite_eq_right hq_ne, abs_mul, abs_div, abs_pow, abs_pow]
      have htot_pos : (0 : ℝ) < (q₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hmu : |(μ q₀ : ℝ)| ^ 2 ≤ 1 := by
        have : |(μ q₀ : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q₀)
        nlinarith [abs_nonneg (μ q₀ : ℝ)]
      have hram : |(ramanujanSum q₀ (-(n : ℤ))).re| ≤ (q₀.totient : ℝ) :=
        (Complex.abs_re_le_norm _).trans (norm_ramanujanSum_le_totient q₀ _)
      have h34 := rpow_three_quarters_le_four_mul_totient hq1
      calc |(μ q₀ : ℝ)| ^ 2 / |(q₀.totient : ℝ)| ^ 2 * |(ramanujanSum q₀ (-(n : ℤ))).re|
          ≤ (1 / (q₀.totient : ℝ) ^ 2) * (q₀.totient : ℝ) := by
            rw [abs_of_pos htot_pos]
            exact mul_le_mul (div_le_div_of_nonneg_right hmu (by positivity)) hram (abs_nonneg _) (by positivity)
        _ = 1 / (q₀.totient : ℝ) := by field_simp [htot_pos.ne']
        _ ≤ 4 / (q₀ : ℝ) ^ (3 / 4 : ℝ) := by
            rw [div_le_div_iff₀ htot_pos (by positivity)]; linarith
        _ = 4 * (q₀ : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_neg hqR_pos.le, div_eq_mul_inv]
    have hsq_inv : 1 / Real.sqrt δ = Real.sqrt (q₀ : ℝ) * Real.sqrt Q := by
      dsimp [δ]
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div, Real.sqrt_mul hqR_pos.le]
    have hq_pow : (q₀ : ℝ) ^ (-(3 / 4 : ℝ)) * Real.sqrt (q₀ : ℝ) = (q₀ : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hqR_pos]; norm_num
    have hLsq1 : 1 ≤ L ^ 2 := by nlinarith
    calc _ ≤ (4 * (q₀ : ℝ) ^ (-(3 / 4 : ℝ))) * ((1 / L) * (4 * Real.sqrt (Y : ℝ) / (Real.sqrt δ * L))) :=
          mul_le_mul hsing_le (mul_le_mul_of_nonneg_left htail (by positivity)) (by positivity) (by positivity)
      _ = (16 / L ^ 2) * ((q₀ : ℝ) ^ (-(3 / 4 : ℝ)) * (1 / Real.sqrt δ)) * Real.sqrt (Y : ℝ) := by ring
      _ = (16 / L ^ 2) * ((q₀ : ℝ) ^ (-(3 / 4 : ℝ)) * Real.sqrt (q₀ : ℝ)) *
            (Real.sqrt Q * Real.sqrt (Y : ℝ)) := by rw [hsq_inv]; ring
      _ = (16 / L ^ 2) * (q₀ : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (Q * (Y : ℝ)) := by
          rw [hq_pow, ← Real.sqrt_mul hQ_pos.le]
      _ ≤ 16 * (q₀ : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (Q * (Y : ℝ)) := by
          have : 16 / L ^ 2 ≤ 16 := div_le_self (by norm_num) hLsq1
          gcongr
  have hL24 : (1 : ℝ) ≤ L2 ^ 4 := one_le_pow₀ hL2_ge1
  have hpow : Real.sqrt (Q * (Y : ℝ)) * P ^ (3 / 4 : ℝ) = (Y : ℝ) ^ (99 / 100 : ℝ) := by
    dsimp [P, Q, arcP, arcQ]
    calc Real.sqrt ((Y : ℝ) ^ (23 / 25 : ℝ) * (Y : ℝ)) * ((Y : ℝ) ^ (1 / 25 : ℝ)) ^ (3 / 4 : ℝ)
        = (((Y : ℝ) ^ (23 / 25 : ℝ) * (Y : ℝ) ^ (1 : ℝ)) ^ (1 / 2 : ℝ)) *
            ((Y : ℝ) ^ (1 / 25 : ℝ)) ^ (3 / 4 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
      _ = (Y : ℝ) ^ (((23 / 25 : ℝ) + 1) * (1 / 2 : ℝ) + (1 / 25 : ℝ) * (3 / 4 : ℝ)) := by
          rw [← Real.rpow_add hY_pos, ← Real.rpow_mul hY_pos.le, ← Real.rpow_mul hY_pos.le,
            ← Real.rpow_add hY_pos]
      _ = (Y : ℝ) ^ (99 / 100 : ℝ) := by norm_num
  calc ∑ q₀ ∈ majorArcDenoms P, _
      ≤ ∑ q₀ ∈ majorArcDenoms P, 16 * (q₀ : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (Q * (Y : ℝ)) :=
        Finset.sum_le_sum hq_tail
    _ = 16 * Real.sqrt (Q * (Y : ℝ)) * ∑ q₀ ∈ Finset.Icc 1 ⌊P⌋₊, (q₀ : ℝ) ^ (-(1 / 4 : ℝ)) := by
        unfold majorArcDenoms; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 16 * Real.sqrt (Q * (Y : ℝ)) * (2 * (⌊P⌋₊ : ℝ) ^ (3 / 4 : ℝ)) := by
        gcongr; exact rpow_sum_q_neg14 ⌊P⌋₊
    _ ≤ 16 * Real.sqrt (Q * (Y : ℝ)) * (2 * P ^ (3 / 4 : ℝ)) := by
        gcongr; exact Nat.floor_le hP_pos.le
    _ = 32 * (Real.sqrt (Q * (Y : ℝ)) * P ^ (3 / 4 : ℝ)) := by ring
    _ = 32 * (Y : ℝ) ^ (99 / 100 : ℝ) := by rw [hpow]
    _ ≤ 256 * (Y : ℝ) ^ (99 / 100 : ℝ) * L2 ^ 4 := by
        have hnn : 0 ≤ (Y : ℝ) ^ (99 / 100 : ℝ) := by positivity
        nlinarith

/-- Master major-arc theorem: compares `majorConv` to `(∑_{q≤P} singularTermBinary q n) * smoothConv`. -/
theorem majorConv_approx_singular_mul_smooth {C : ℝ} (hC : 0 < C)
    (hAP : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q), Λ k) -
        (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {Y a b c d n : ℕ} (hY : 1025 ≤ Y) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ Y)
    (hc : 1 ≤ c) (hdY : d ≤ Y)
    (f g : ℕ → ℝ) (Cf : ℝ) (hCf : 0 < Cf)
    (hf_maj : ∀ q₀ a₀ : ℕ, 1 ≤ q₀ → (q₀ : ℝ) ≤ arcP Y → Nat.Coprime a₀ q₀ → ∀ β : ℝ,
      ‖expFn c d f ((a₀ : ℝ) / (q₀ : ℝ) + β) - ((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d g β‖ ≤
        Cf * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
          (Y : ℝ) ^ (3 / 4 : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2)
    (hg_bd : ∀ x ∈ Ioc c d, |g x| ≤ 4 / Real.log (Y : ℝ)) :
    ‖majorConv Y a b c d f n -
      ((∑ q₀ ∈ majorArcDenoms (arcP Y), singularTermBinary q₀ n) * smoothConv Y a b c d g n : ℂ)‖ ≤
      (64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf + 256) *
        (Y : ℝ) ^ (99 / 100 : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 4 := by
  have hA := majorConv_stepA (n := n) hC hAP hY ha hab hb hdY f g Cf hCf hf_maj hg_bd
  have hB := majorConv_stepB (n := n) hY hab hc hdY g hg_bd
  calc ‖majorConv Y a b c d f n - _‖
      ≤ _ + _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

end
end Fb10

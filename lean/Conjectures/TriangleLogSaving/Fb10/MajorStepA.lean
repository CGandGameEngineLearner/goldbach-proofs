import Mathlib
import Conjectures.TriangleLogSaving.Fb10.MajorSemi

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open Finset MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory


set_option maxHeartbeats 800000 in
lemma majorConv_stepA {C : ℝ} (hC : 0 < C)
    (hAP : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q), Λ k) -
        (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {Y a b c d n : ℕ} (hY : 1025 ≤ Y) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ Y)
    (hdY : d ≤ Y)
    (f g : ℕ → ℝ) (Cf : ℝ) (hCf : 0 < Cf)
    (hf_maj : ∀ q₀ a₀ : ℕ, 1 ≤ q₀ → (q₀ : ℝ) ≤ arcP Y → Nat.Coprime a₀ q₀ → ∀ β : ℝ,
      ‖expFn c d f ((a₀ : ℝ) / (q₀ : ℝ) + β) - ((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d g β‖ ≤
        Cf * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
          (Y : ℝ) ^ (3 / 4 : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2)
    (hg_bd : ∀ x ∈ Ioc c d, |g x| ≤ 4 / Real.log (Y : ℝ)) :
    ‖majorConv Y a b c d f n -
      ((1 / (Real.log (Y : ℝ) : ℂ)) * ∑ q₀ ∈ majorArcDenoms (arcP Y), ∑ a₀ ∈ coprimeResidues q₀,
        ∫ β in (-(1 / ((q₀ : ℝ) * arcQ Y)))..(1 / ((q₀ : ℝ) * arcQ Y)),
          (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum a b β *
            (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d g β)) *
            e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ)))‖ ≤
      (64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf) *
        (Y : ℝ) ^ (99 / 100 : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 4 := by
  set P := arcP Y
  set Q := arcQ Y
  set L := Real.log (Y : ℝ)
  set L2 := Real.log (2 * (Y : ℝ) ^ 2)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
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
  have hF_cont : Continuous (fun α => (SLam a b α * expFn c d f α) * e (-α * (n : ℝ))) :=
    ((continuous_SLam a b).mul (continuous_expFn c d f)).mul
      (continuous_e.comp (continuous_neg.mul continuous_const))
  have hmaj_sum : majorConv Y a b c d f n =
      (1 / (L : ℂ)) * ∑ q₀ ∈ majorArcDenoms P, ∑ a₀ ∈ coprimeResidues q₀,
        ∫ β in (-(1 / ((q₀ : ℝ) * Q)))..(1 / ((q₀ : ℝ) * Q)),
          (SLam a b ((a₀ : ℝ) / (q₀ : ℝ) + β) * expFn c d f ((a₀ : ℝ) / (q₀ : ℝ) + β)) *
            e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ)) := by
    unfold majorConv
    congr 1
    change majorArcIntegral (fun α => (SLam a b α * expFn c d f α) * e (-α * (n : ℝ))) P Q = _
    rw [majorArcIntegral_eq_sum_of_continuous hF_cont hPQ]
    refine Finset.sum_congr rfl fun q₀ hq₀ => Finset.sum_congr rfl fun a₀ _ => ?_
    have hq1 : 1 ≤ q₀ := (mem_Icc.mp hq₀).1
    have h := setIntegral_majorArc_eq (fun α => (SLam a b α * expFn c d f α) * e (-α * (n : ℝ)))
      hq1 (a₀ : ℤ) hQ_pos
    simpa only [Int.cast_natCast] using h
  rw [hmaj_sum, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one,
    Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
  have hinvL : 1 / L ≤ 1 := div_le_one_of_le₀ hL_ge1 hL_pos.le
  refine (mul_le_of_le_one_left (norm_nonneg _) hinvL).trans ?_
  refine (norm_sum_le _ _).trans ?_
  have hY_div_Q : (Y : ℝ) / Q = (Y : ℝ) ^ (2 / 25 : ℝ) := by
    dsimp [Q, arcQ]
    calc (Y : ℝ) / (Y : ℝ) ^ (23 / 25 : ℝ)
        = (Y : ℝ) ^ (1 : ℝ) / (Y : ℝ) ^ (23 / 25 : ℝ) := by rw [Real.rpow_one]
      _ = (Y : ℝ) ^ ((1 : ℝ) - 23 / 25) := (Real.rpow_sub hY_pos _ _).symm
      _ = (Y : ℝ) ^ (2 / 25 : ℝ) := by norm_num
  have hq_bound : ∀ q₀ ∈ majorArcDenoms P,
      ‖∑ a₀ ∈ coprimeResidues q₀,
          (∫ β in (-(1 / ((q₀ : ℝ) * Q)))..(1 / ((q₀ : ℝ) * Q)),
            (SLam a b ((a₀ : ℝ) / (q₀ : ℝ) + β) * expFn c d f ((a₀ : ℝ) / (q₀ : ℝ) + β)) *
              e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ))) -
        ∑ a₀ ∈ coprimeResidues q₀,
          (∫ β in (-(1 / ((q₀ : ℝ) * Q)))..(1 / ((q₀ : ℝ) * Q)),
            (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum a b β *
              (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d g β)) *
              e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ)))‖ ≤
        (64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf) *
          (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := by
    intro q₀ hq₀
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hq1 : 1 ≤ q₀ := (mem_Icc.mp hq₀).1
    have hqP : (q₀ : ℝ) ≤ P := (Nat.le_floor_iff hP_pos.le).mp (mem_Icc.mp hq₀).2
    have hqR_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
    have hqY : q₀ ≤ Y := by
      have : (q₀ : ℝ) ≤ (Y : ℝ) := hqP.trans (by
        dsimp [P, arcP]
        simpa using Real.rpow_le_rpow_of_exponent_le hY1 (show (1 / 25 : ℝ) ≤ 1 by norm_num))
      exact_mod_cast this
    set δ : ℝ := 1 / ((q₀ : ℝ) * Q)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_half : δ ≤ 1 / 2 := by
      dsimp [δ]
      have : (2 : ℝ) ≤ (q₀ : ℝ) * Q := by
        have hq1R : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq1
        have hQ2 : 2 ≤ Q := by linarith
        nlinarith
      exact one_div_le_one_div_of_le (by norm_num) this
    have ha_bd : ∀ a₀ ∈ coprimeResidues q₀,
        ‖(∫ β in (-δ)..δ, (SLam a b ((a₀ : ℝ) / (q₀ : ℝ) + β) * expFn c d f ((a₀ : ℝ) / (q₀ : ℝ) + β)) *
            e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ))) -
          (∫ β in (-δ)..δ, (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum a b β *
            (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d g β)) *
            e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ)))‖ ≤
          (1 / (q₀.totient : ℝ)) * (64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf) *
            (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := by
      intro a₀ ha₀
      have hacop : Nat.Coprime a₀ q₀ := (mem_filter.mp ha₀).2
      have hcont1 : Continuous fun β =>
          (SLam a b ((a₀ : ℝ) / (q₀ : ℝ) + β) * expFn c d f ((a₀ : ℝ) / (q₀ : ℝ) + β)) *
            e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ)) :=
        hF_cont.comp (continuous_const.add continuous_id)
      have hcont2 : Continuous fun β =>
          (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum a b β *
            (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d g β)) *
            e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ)) :=
        (((continuous_const.mul (continuous_Vsum a b)).mul
          (continuous_const.mul (continuous_expFn c d g))).mul
          (continuous_e.comp ((continuous_const.add continuous_id).neg.mul continuous_const)))
      rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
      have htot_pos : (0 : ℝ) < (q₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hmu_le : ‖(μ q₀ : ℂ) / (q₀.totient : ℂ)‖ ≤ 1 / (q₀.totient : ℝ) := by
        rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
        have : |(μ q₀ : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q₀)
        exact div_le_div_of_nonneg_right this htot_pos.le
      have htot_le_q : (q₀.totient : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.totient_le q₀
      have hpt : ∀ β ∈ Set.uIoc (-δ) δ,
          ‖(SLam a b ((a₀ : ℝ) / (q₀ : ℝ) + β) * expFn c d f ((a₀ : ℝ) / (q₀ : ℝ) + β)) *
              e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ)) -
            (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum a b β *
              (((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d g β)) *
              e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ))‖ ≤
            (1 / (q₀.totient : ℝ)) *
              (32 * Cf + 64 * (2 * C + 4) + 64 * (2 * C + 4) * Cf) *
              ((q₀ : ℝ) * Q) * (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := by
        intro β hβ
        rw [Set.uIoc_of_le (by linarith)] at hβ
        have hβ_le : |β| ≤ δ := abs_le.mpr ⟨by linarith [hβ.1], hβ.2⟩
        have hβ_half : |β| ≤ 1 / 2 := hβ_le.trans hδ_half
        have h12 : 1 + 2 * Real.pi * (Y : ℝ) * |β| ≤ 8 * ((Y : ℝ) / ((q₀ : ℝ) * Q)) := by
          have hpi : Real.pi < 7 / 2 := by linarith [Real.pi_lt_d2]
          have hYβ : (Y : ℝ) * |β| ≤ (Y : ℝ) / ((q₀ : ℝ) * Q) := by
            calc (Y : ℝ) * |β| ≤ (Y : ℝ) * (1 / ((q₀ : ℝ) * Q)) :=
                  mul_le_mul_of_nonneg_left hβ_le hY_pos.le
              _ = (Y : ℝ) / ((q₀ : ℝ) * Q) := by ring
          have hge1 : 1 ≤ (Y : ℝ) / ((q₀ : ℝ) * Q) := by
            rw [one_le_div (by positivity)]
            calc (q₀ : ℝ) * Q ≤ P * Q := by gcongr
              _ = (Y : ℝ) ^ (24 / 25 : ℝ) := by
                  dsimp [P, Q, arcP, arcQ]; rw [← Real.rpow_add hY_pos]; norm_num
              _ ≤ (Y : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
              _ = (Y : ℝ) := Real.rpow_one _
          have hterm_le : 2 * Real.pi * (Y : ℝ) * |β| ≤ 7 * ((Y : ℝ) / ((q₀ : ℝ) * Q)) := by
            calc 2 * Real.pi * (Y : ℝ) * |β| = (2 * Real.pi) * ((Y : ℝ) * |β|) := by ring
              _ ≤ 7 * ((Y : ℝ) / ((q₀ : ℝ) * Q)) :=
                  mul_le_mul (by linarith) hYβ (by positivity) (by norm_num)
          linarith
        set S1 := SLam a b ((a₀ : ℝ) / (q₀ : ℝ) + β)
        set M1 := ((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum a b β
        set S2 := expFn c d f ((a₀ : ℝ) / (q₀ : ℝ) + β)
        set M2 := ((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d g β
        have hfac : (S1 * S2) * e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ)) -
            (M1 * M2) * e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ)) =
            (M1 * (S2 - M2) + (S1 - M1) * M2 + (S1 - M1) * (S2 - M2)) *
              e (-((a₀ : ℝ) / (q₀ : ℝ) + β) * (n : ℝ)) := by ring
        rw [hfac, norm_mul, norm_e, mul_one]
        have hE1 : ‖S1 - M1‖ ≤ (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
            Real.sqrt (Y : ℝ) * L2 ^ 2 := by
          have h1 := norm_SLam_major_err hC hAP hq1 hacop hab (ha.trans hab) β
          have hbY : (b : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hb
          have hsq : Real.sqrt (b : ℝ) ≤ Real.sqrt (Y : ℝ) := Real.sqrt_le_sqrt hbY
          have hlog_le : Real.log (2 * (q₀ : ℝ) * (b : ℝ)) ≤ L2 := by
            have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
            refine Real.log_le_log (by positivity) ?_
            have hq_le : (q₀ : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hqY
            nlinarith
          have hlog_nn : 0 ≤ Real.log (2 * (q₀ : ℝ) * (b : ℝ)) :=
            Real.log_nonneg (by
              have : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq1
              have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha.trans hab)
              nlinarith)
          exact h1.trans (by gcongr)
        have hE2 : ‖S2 - M2‖ ≤ Cf * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
            (Y : ℝ) ^ (3 / 4 : ℝ) * L2 ^ 2 := hf_maj q₀ a₀ hq1 hqP hacop β
        have hE1_bd : ‖S1 - M1‖ ≤ 8 * (2 * C + 4) * ((Y : ℝ) / Q) * Real.sqrt (Y : ℝ) * L2 ^ 2 := by
          calc ‖S1 - M1‖ ≤ (2 * C + 4) * (q₀ : ℝ) * (8 * ((Y : ℝ) / ((q₀ : ℝ) * Q))) *
                Real.sqrt (Y : ℝ) * L2 ^ 2 := hE1.trans (by gcongr)
            _ = 8 * (2 * C + 4) * ((Y : ℝ) / Q) * Real.sqrt (Y : ℝ) * L2 ^ 2 := by
                field_simp [hqR_pos.ne', hQ_pos.ne']
        have hE2_bd : ‖S2 - M2‖ ≤ 8 * Cf * ((Y : ℝ) / Q) * (Y : ℝ) ^ (3 / 4 : ℝ) * L2 ^ 2 := by
          calc ‖S2 - M2‖ ≤ Cf * (q₀ : ℝ) * (8 * ((Y : ℝ) / ((q₀ : ℝ) * Q))) *
                (Y : ℝ) ^ (3 / 4 : ℝ) * L2 ^ 2 := hE2.trans (by gcongr)
            _ = 8 * Cf * ((Y : ℝ) / Q) * (Y : ℝ) ^ (3 / 4 : ℝ) * L2 ^ 2 := by
                field_simp [hqR_pos.ne', hQ_pos.ne']
        have hL24 : L2 ^ 2 ≤ L2 ^ 4 := pow_le_pow_right₀ hL2_ge1 (by norm_num)
        have hT1 : ‖M1 * (S2 - M2)‖ ≤
            (1 / (q₀.totient : ℝ)) * (32 * Cf) * ((q₀ : ℝ) * Q) * (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := by
          rw [norm_mul]
          have hM1_norm : ‖M1‖ ≤ (1 / (q₀.totient : ℝ)) * ‖Vsum a b β‖ := by
            dsimp [M1]; rw [norm_mul]; exact mul_le_mul_of_nonneg_right hmu_le (norm_nonneg _)
          have hVmul := norm_Vsum_mul_one_add_le hab hb hβ_half
          have hY74 : (Y : ℝ) * (Y : ℝ) ^ (3 / 4 : ℝ) = (Y : ℝ) ^ (7 / 4 : ℝ) := by
            calc (Y : ℝ) * (Y : ℝ) ^ (3 / 4 : ℝ)
                = (Y : ℝ) ^ (1 : ℝ) * (Y : ℝ) ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
              _ = (Y : ℝ) ^ ((1 : ℝ) + 3 / 4) := (Real.rpow_add hY_pos _ _).symm
              _ = (Y : ℝ) ^ (7 / 4 : ℝ) := by norm_num
          have hpow1 : (Y : ℝ) ^ (7 / 4 : ℝ) ≤ Q * (Y : ℝ) ^ (95 / 100 : ℝ) := by
            dsimp [Q, arcQ]; rw [← Real.rpow_add hY_pos]
            exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
          calc ‖M1‖ * ‖S2 - M2‖
              ≤ ((1 / (q₀.totient : ℝ)) * ‖Vsum a b β‖) *
                  (Cf * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
                    (Y : ℝ) ^ (3 / 4 : ℝ) * L2 ^ 2) :=
                mul_le_mul hM1_norm hE2 (norm_nonneg _) (by positivity)
            _ = (1 / (q₀.totient : ℝ)) * Cf * (q₀ : ℝ) *
                  ((1 + 2 * Real.pi * (Y : ℝ) * |β|) * ‖Vsum a b β‖) *
                  (Y : ℝ) ^ (3 / 4 : ℝ) * L2 ^ 2 := by ring
            _ ≤ (1 / (q₀.totient : ℝ)) * Cf * (q₀ : ℝ) * (8 * (Y : ℝ)) *
                  (Y : ℝ) ^ (3 / 4 : ℝ) * L2 ^ 2 := by gcongr
            _ = (1 / (q₀.totient : ℝ)) * (8 * Cf) * (q₀ : ℝ) *
                  ((Y : ℝ) * (Y : ℝ) ^ (3 / 4 : ℝ)) * L2 ^ 2 := by ring
            _ = (1 / (q₀.totient : ℝ)) * (8 * Cf) * (q₀ : ℝ) * (Y : ℝ) ^ (7 / 4 : ℝ) * L2 ^ 2 := by
                rw [hY74]
            _ ≤ (1 / (q₀.totient : ℝ)) * (32 * Cf) * (q₀ : ℝ) * (Q * (Y : ℝ) ^ (95 / 100 : ℝ)) * L2 ^ 4 := by
                gcongr; linarith
            _ = (1 / (q₀.totient : ℝ)) * (32 * Cf) * ((q₀ : ℝ) * Q) * (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := by ring
        have hM2_norm : ‖M2‖ ≤ (1 / (q₀.totient : ℝ)) * (4 * (Y : ℝ)) := by
          dsimp [M2]; rw [norm_mul]
          have hE_triv : ‖expFn c d g β‖ ≤ 4 * (Y : ℝ) := by
            unfold expFn
            refine (norm_sum_le _ _).trans ?_
            calc ∑ x ∈ Ioc c d, ‖(g x : ℂ) * e (β * (x : ℝ))‖
                ≤ ∑ _x ∈ Ioc c d, (4 : ℝ) := by
                  refine Finset.sum_le_sum fun x hx => ?_
                  rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
                  exact (hg_bd x hx).trans (div_le_self (by norm_num) hL_ge1)
              _ = ((Ioc c d).card : ℝ) * 4 := by simp [nsmul_eq_mul]
              _ ≤ (Y : ℝ) * 4 := by
                  gcongr; exact_mod_cast (show (Ioc c d).card ≤ Y by rw [Nat.card_Ioc]; omega)
              _ = 4 * (Y : ℝ) := by ring
          exact mul_le_mul hmu_le hE_triv (norm_nonneg _) (by positivity)
        have hT2 : ‖(S1 - M1) * M2‖ ≤
            (1 / (q₀.totient : ℝ)) * (64 * (2 * C + 4)) * ((q₀ : ℝ) * Q) * (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := by
          rw [norm_mul]
          have hpow2 : ((Y : ℝ) / Q) * Real.sqrt (Y : ℝ) * (Y : ℝ) ≤ (q₀ : ℝ) * Q * (Y : ℝ) ^ (95 / 100 : ℝ) := by
            have hq1R : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq1
            have hl : ((Y : ℝ) / Q) * Real.sqrt (Y : ℝ) * (Y : ℝ) = (Y : ℝ) ^ (158 / 100 : ℝ) := by
              calc ((Y : ℝ) / Q) * Real.sqrt (Y : ℝ) * (Y : ℝ)
                  = (Y : ℝ) ^ (2 / 25 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 : ℝ) := by
                    rw [hY_div_Q, Real.sqrt_eq_rpow, Real.rpow_one]
                _ = (Y : ℝ) ^ ((2 / 25 : ℝ) + 1 / 2 + 1) := by
                    rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
                _ = (Y : ℝ) ^ (158 / 100 : ℝ) := by norm_num
            have hr : Q * (Y : ℝ) ^ (95 / 100 : ℝ) = (Y : ℝ) ^ (187 / 100 : ℝ) := by
              dsimp [Q, arcQ]; rw [← Real.rpow_add hY_pos]; norm_num
            rw [hl]
            calc (Y : ℝ) ^ (158 / 100 : ℝ) ≤ (Y : ℝ) ^ (187 / 100 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
              _ = 1 * (Q * (Y : ℝ) ^ (95 / 100 : ℝ)) := by rw [one_mul, hr]
              _ ≤ (q₀ : ℝ) * (Q * (Y : ℝ) ^ (95 / 100 : ℝ)) := by gcongr
              _ = (q₀ : ℝ) * Q * (Y : ℝ) ^ (95 / 100 : ℝ) := by ring
          calc ‖S1 - M1‖ * ‖M2‖
              ≤ (8 * (2 * C + 4) * ((Y : ℝ) / Q) * Real.sqrt (Y : ℝ) * L2 ^ 2) *
                  ((1 / (q₀.totient : ℝ)) * (4 * (Y : ℝ))) :=
                mul_le_mul hE1_bd hM2_norm (norm_nonneg _) (by positivity)
            _ = (1 / (q₀.totient : ℝ)) * (32 * (2 * C + 4)) *
                  (((Y : ℝ) / Q) * Real.sqrt (Y : ℝ) * (Y : ℝ)) * L2 ^ 2 := by ring
            _ ≤ (1 / (q₀.totient : ℝ)) * (64 * (2 * C + 4)) *
                  ((q₀ : ℝ) * Q * (Y : ℝ) ^ (95 / 100 : ℝ)) * L2 ^ 4 := by gcongr; linarith
            _ = (1 / (q₀.totient : ℝ)) * (64 * (2 * C + 4)) *
                  ((q₀ : ℝ) * Q) * (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := by ring
        have hT3 : ‖(S1 - M1) * (S2 - M2)‖ ≤
            (1 / (q₀.totient : ℝ)) * (64 * (2 * C + 4) * Cf) *
              ((q₀ : ℝ) * Q) * (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := by
          rw [norm_mul]
          have hpow3 : ((Y : ℝ) / Q) * Real.sqrt (Y : ℝ) * (((Y : ℝ) / Q) * (Y : ℝ) ^ (3 / 4 : ℝ)) ≤
              (1 / (q₀.totient : ℝ)) * ((q₀ : ℝ) * Q) * (Y : ℝ) ^ (95 / 100 : ℝ) := by
            have hq_phi : (1 : ℝ) ≤ (q₀ : ℝ) / (q₀.totient : ℝ) := (one_le_div htot_pos).mpr htot_le_q
            have hleft_eq : ((Y : ℝ) / Q) * Real.sqrt (Y : ℝ) * (((Y : ℝ) / Q) * (Y : ℝ) ^ (3 / 4 : ℝ)) =
                (Y : ℝ) ^ (141 / 100 : ℝ) := by
              calc ((Y : ℝ) / Q) * Real.sqrt (Y : ℝ) * (((Y : ℝ) / Q) * (Y : ℝ) ^ (3 / 4 : ℝ))
                  = (Y : ℝ) ^ (2 / 25 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) *
                      ((Y : ℝ) ^ (2 / 25 : ℝ) * (Y : ℝ) ^ (3 / 4 : ℝ)) := by
                    rw [hY_div_Q, Real.sqrt_eq_rpow]
                _ = (Y : ℝ) ^ (((2 / 25 : ℝ) + 1 / 2) + ((2 / 25 : ℝ) + 3 / 4)) := by
                    rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
                _ = (Y : ℝ) ^ (141 / 100 : ℝ) := by norm_num
            have hright_eq : Q * (Y : ℝ) ^ (95 / 100 : ℝ) = (Y : ℝ) ^ (187 / 100 : ℝ) := by
              dsimp [Q, arcQ]; rw [← Real.rpow_add hY_pos]; norm_num
            rw [hleft_eq]
            calc (Y : ℝ) ^ (141 / 100 : ℝ) ≤ (Y : ℝ) ^ (187 / 100 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
              _ = Q * (Y : ℝ) ^ (95 / 100 : ℝ) := hright_eq.symm
              _ = 1 * (Q * (Y : ℝ) ^ (95 / 100 : ℝ)) := (one_mul _).symm
              _ ≤ ((q₀ : ℝ) / (q₀.totient : ℝ)) * (Q * (Y : ℝ) ^ (95 / 100 : ℝ)) := by gcongr
              _ = (1 / (q₀.totient : ℝ)) * ((q₀ : ℝ) * Q) * (Y : ℝ) ^ (95 / 100 : ℝ) := by ring
          calc ‖S1 - M1‖ * ‖S2 - M2‖
              ≤ (8 * (2 * C + 4) * ((Y : ℝ) / Q) * Real.sqrt (Y : ℝ) * L2 ^ 2) *
                  (8 * Cf * ((Y : ℝ) / Q) * (Y : ℝ) ^ (3 / 4 : ℝ) * L2 ^ 2) :=
                mul_le_mul hE1_bd hE2_bd (norm_nonneg _) (by positivity)
            _ = (64 * (2 * C + 4) * Cf) *
                  (((Y : ℝ) / Q) * Real.sqrt (Y : ℝ) * (((Y : ℝ) / Q) * (Y : ℝ) ^ (3 / 4 : ℝ))) * L2 ^ 4 := by ring
            _ ≤ (64 * (2 * C + 4) * Cf) *
                  ((1 / (q₀.totient : ℝ)) * ((q₀ : ℝ) * Q) * (Y : ℝ) ^ (95 / 100 : ℝ)) * L2 ^ 4 := by gcongr
            _ = (1 / (q₀.totient : ℝ)) * (64 * (2 * C + 4) * Cf) *
                  ((q₀ : ℝ) * Q) * (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := by ring
        calc ‖M1 * (S2 - M2) + (S1 - M1) * M2 + (S1 - M1) * (S2 - M2)‖
            ≤ ‖M1 * (S2 - M2)‖ + ‖(S1 - M1) * M2‖ + ‖(S1 - M1) * (S2 - M2)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ _ := by linarith
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have hlen : |δ - (-δ)| = 2 / ((q₀ : ℝ) * Q) := by
        rw [show δ - (-δ) = 2 * δ by ring, abs_of_pos (by positivity)]
        dsimp [δ]; ring
      rw [hlen] at hint_le
      calc _ ≤ ((1 / (q₀.totient : ℝ)) * (32 * Cf + 64 * (2 * C + 4) + 64 * (2 * C + 4) * Cf) *
            ((q₀ : ℝ) * Q) * (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4) * (2 / ((q₀ : ℝ) * Q)) := hint_le
        _ = (1 / (q₀.totient : ℝ)) * (64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf) *
            (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := by
            field_simp [hqR_pos.ne', hQ_pos.ne', htot_pos.ne']; ring
    have hcard_cop : ((coprimeResidues q₀).card : ℝ) = (q₀.totient : ℝ) := by
      unfold coprimeResidues
      have htot_eq : ((Finset.range q₀).filter (fun a => Nat.Coprime a q₀)).card = q₀.totient := by
        rw [Nat.totient_eq_card_coprime]
        congr 1; ext a; simp [Nat.coprime_comm]
      exact_mod_cast htot_eq
    have htot_ne : (q₀.totient : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))).ne'
    calc ∑ a₀ ∈ coprimeResidues q₀, _
        ≤ ∑ _a₀ ∈ coprimeResidues q₀,
            (1 / (q₀.totient : ℝ)) * (64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf) *
              (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := Finset.sum_le_sum ha_bd
      _ = ((coprimeResidues q₀).card : ℝ) *
            ((1 / (q₀.totient : ℝ)) * (64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf) *
              (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4) := by simp [nsmul_eq_mul]
      _ = (64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf) *
            (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := by rw [hcard_cop]; field_simp [htot_ne]
  have hP95 : P * (Y : ℝ) ^ (95 / 100 : ℝ) = (Y : ℝ) ^ (99 / 100 : ℝ) := by
    dsimp [P, arcP]; rw [← Real.rpow_add hY_pos]; norm_num
  calc ∑ q₀ ∈ majorArcDenoms P, _
      ≤ ∑ _q₀ ∈ majorArcDenoms P,
          (64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf) *
            (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4 := Finset.sum_le_sum hq_bound
    _ = ((majorArcDenoms P).card : ℝ) *
          ((64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf) *
            (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4) := by simp [nsmul_eq_mul]
    _ ≤ P * ((64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf) *
          (Y : ℝ) ^ (95 / 100 : ℝ) * L2 ^ 4) := by
        gcongr
        unfold majorArcDenoms; rw [Nat.card_Icc]
        have : (⌊P⌋₊ + 1 - 1 : ℕ) = ⌊P⌋₊ := by omega
        rw [this]; exact Nat.floor_le hP_pos.le
    _ = (64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf) *
          (P * (Y : ℝ) ^ (95 / 100 : ℝ)) * L2 ^ 4 := by ring
    _ = (64 * Cf + 128 * (2 * C + 4) + 128 * (2 * C + 4) * Cf) *
          (Y : ℝ) ^ (99 / 100 : ℝ) * L2 ^ 4 := by rw [hP95]


end
end Fb10

import Conjectures.Goldbach.BsdClosureExportArithTests

/-!
Reference: openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0), OAI/NumberTheory/RankCircuits/Assembly/Cost.lean:28--95.
The logarithm is split at the palette period; the short-strip factor is
bounded using log t ≤ t-1, and the ceiling and remaining logs are bounded
directly from the given resolution and round-count hypotheses.
-/

open Conjectures.Bsd.SeedTests.Window
open Real

theorem Conjectures.Bsd.ClosureHwJitterPeriodTaxBound : (∀ (P : Conjectures.Bsd.SeedTests.Window.Palette) (X : ℝ) (N : ℕ) (ℓ : ℝ), 1 ≤ X → (P.n : ℝ) ≤ Real.exp (2 * X) → 1 ≤ N → (N : ℝ) ≤ X ^ 13 → 0 < ℓ → ℓ ≤ P.period → ℓ * Real.log (2 * (N : ℝ) / (Conjectures.Bsd.SeedTests.Window.jitter X * ℓ)) ≤ P.period * (137 * X)) := by
  intro P X N ℓ hX hn hN hNX hℓ hℓp
  have hX0 : 0 < X := by linarith
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hn0 : (0:ℝ) < P.n := by exact_mod_cast P.np
  have hp := P.period_pos
  let c : ℝ := (⌈exp (100*X)⌉₊ : ℝ)
  have hc : 0<c := lt_of_lt_of_le (exp_pos _) (Nat.le_ceil _)
  have he : 1≤exp (100*X) := one_le_exp (by positivity)
  have hc2 : c ≤ 2*exp (100*X) := by
    have h := Nat.ceil_lt_add_one (exp_pos (100*X)).le
    dsimp [c]
    linarith
  have hj : 0<jitter X := by
    change 0<(2*c)⁻¹
    positivity
  have hlog2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog40 : log 40 ≤ 6 := by
    calc
      _ ≤ log ((2:ℝ)^6) := log_le_log (by norm_num) (by norm_num)
      _ = 6*log 2 := by rw [log_pow]; norm_num
      _ ≤ _ := by linarith
  have hlogN : log (N:ℝ) ≤ 13*X := by
    calc
      _ ≤ log (X^13) := log_le_log hN0 hNX
      _ = 13*log X := by rw [log_pow]; norm_num
      _ ≤ _ := by linarith [log_le_sub_one_of_pos hX0]
  have hlogn : log (P.n:ℝ) ≤ 2*X := by
    simpa using log_le_log hn0 hn
  have hlogc : log c ≤ 1+100*X := by
    calc
      _ ≤ log (2*exp (100*X)) := log_le_log hc hc2
      _ = log 2+100*X := by rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
      _ ≤ _ := by linarith
  let Y := 2*(N:ℝ)/(jitter X * P.period)
  have hY : 0<Y := by dsimp [Y]; positivity
  have hYeq : Y=40*(N:ℝ)*c*(P.n:ℝ) := by
    change 2*(N:ℝ)/((2*c)⁻¹ * ((1/10:ℝ)/(P.n:ℝ))) = _
    field_simp
    <;> ring
  have hlogY : log Y ≤ 136*X := by
    rw [hYeq, log_mul (by positivity : 40*(N:ℝ)*c ≠ 0) hn0.ne',
      log_mul (by positivity : 40*(N:ℝ) ≠ 0) hc.ne',
      log_mul (by norm_num : (40:ℝ)≠0) hN0.ne']
    linarith
  have hshort : ℓ*log (P.period/ℓ) ≤ P.period := by
    calc
      _ ≤ ℓ*(P.period/ℓ-1) :=
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hℓ)) hℓ.le
      _ = P.period-ℓ := by field_simp
      _ ≤ _ := by linarith
  have hsplit : 2*(N:ℝ)/(jitter X*ℓ) = Y*(P.period/ℓ) := by
    dsimp [Y]
    field_simp
  rw [hsplit, log_mul hY.ne' (div_pos hp hℓ).ne']
  calc
    _ = ℓ*log Y + ℓ*log (P.period/ℓ) := by ring
    _ ≤ ℓ*(136*X)+P.period :=
      by linarith [mul_le_mul_of_nonneg_left hlogY hℓ.le, hshort]
    _ ≤ P.period*(136*X)+P.period :=
      by linarith [mul_le_mul_of_nonneg_right hℓp (by positivity : (0:ℝ)≤136*X)]
    _ ≤ _ := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hX)]

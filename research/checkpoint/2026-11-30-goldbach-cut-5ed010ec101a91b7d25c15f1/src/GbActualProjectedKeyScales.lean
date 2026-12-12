import GbActualSixthProjectionMask
import GbProjectedRayNormColumns

namespace GoldbachActualProjectedKeyScales

open OAI OAI.ActualEisensteinCubic OAI.EisensteinEPrimaryPhase
open OAI.CompletedGauss (norm_at_least_one)
open OAI.CanonicalQuadraticSieve (Supported)
open GoldbachActualSixthProjectionMask GoldbachProjectedRayNormColumns GoldbachProjectedCommonDivisor
open GoldbachProjectedLargeDualBand GoldbachActualFarGramShift
open scoped Classical BigOperators

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" a "]" => Ideal.span ({a} : Set O)

theorem actual_shift_key_cap (Z L ν g : ℝ) (hZ : 1 ≤ Z) (hLL : L ≤ Z ^ (1 / 4000 : ℝ))
    (G : Id) (f e v : O) (he : e ≠ 0) (hDiv : N[J[v]] * N[J[e]] = N[G])
    (hf : N[J[f]] ≤ Z ^ ν) (hG : N[G] ≤ Z ^ g) :
    L * N[J[f ^ 2 * e * v ^ 2]] ≤ Z ^ (2 * ν + 2 * g + 1 / 4000) := by
  have hz := zero_lt_one.trans_le hZ
  have he1 := norm_at_least_one _ (Ideal.span_singleton_eq_bot.not.mpr he)
  have hV : N[J[e]] * N[J[v]] ^ 2 ≤ N[G] ^ 2 := by
    calc
      _ ≤ N[J[e]] ^ 2 * N[J[v]] ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right he1 (Nat.cast_nonneg _)
      _ = _ := by rw [← mul_pow, mul_comm (N[J[e]]) (N[J[v]]), hDiv]
  rw [norm_combined_dual_shift]
  calc
    _ = L * (N[J[f]] ^ 2 * (N[J[e]] * N[J[v]] ^ 2)) := by ring
    _ ≤ Z ^ (1 / 4000 : ℝ) * (Z ^ (2 * ν) * Z ^ (2 * g)) := by
      apply mul_le_mul hLL _ (by positivity) (by positivity)
      refine mul_le_mul ((pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2).trans_eq ?_)
        (hV.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hG 2).trans_eq ?_)) (by positivity) (by positivity)
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
        congr 1
        push_cast
        ring
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
        congr 1
        push_cast
        ring
    _ = _ := by rw [← Real.rpow_add hz, ← Real.rpow_add hz]; congr 1; ring

theorem actual_sixth_root_key_cap {Z x : ℝ} (hZ : 1 ≤ Z) (hx : x ≤ 1009 / 1000)
    {d u : O} (hd : d ≠ 0) (hh : N[J[d * u ^ 6]] ≤ Z ^ x) : N[J[u]] ≤ Z ^ (1 / 5 : ℝ) := by
  have hd1 := norm_at_least_one _ (Ideal.span_singleton_eq_bot.not.mpr hd)
  have hProd : N[J[d]] * N[J[u]] ^ 6 = N[J[d * u ^ 6]] := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, map_mul, map_pow,
      Nat.cast_mul, Nat.cast_pow]
  have hle : N[J[u]] ^ 6 ≤ Z ^ x := (le_mul_of_one_le_left (by positivity) hd1).trans (hProd.trans_le hh)
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity : 0 ≤ Z ^ (1 / 5 : ℝ))
    (by decide : (6 : ℕ) ≠ 0)).mp
  rw [← Real.rpow_natCast (Z ^ (1 / 5 : ℝ)), ← Real.rpow_mul (zero_le_one.trans hZ)]
  exact hle.trans (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num; linarith only [hx]))

theorem actual_projected_mask_key_cap {Z g : ℝ} (hZ : 1 ≤ Z) (hg : g ≤ 17 / 20000)
    (G Q : Id) (s u : O) (hG : N[G] ≤ Z ^ g) (hQ : N[Q] ≤ Z ^ (2 : ℝ))
    (hs : N[J[s]] ≤ Z ^ (1 / 100 : ℝ)) (hu : N[J[u]] ≤ Z ^ (1 / 5 : ℝ)) :
    N[Q * actualProjectionMask G s u] ^ (2 * (1 / 5000 : ℝ)) ≤ Z ^ (1 / 400 : ℝ) := by
  have hz := zero_lt_one.trans_le hZ
  have hP : N[Q * actualProjectionMask G s u] ≤ Z ^ (3 : ℝ) := by
    rw [map_mul, Nat.cast_mul, norm_actualProjectionMask]
    calc
      _ ≤ Z ^ (2 : ℝ) * (Z ^ g * Z ^ (1 / 100 : ℝ) * Z ^ (1 / 5 : ℝ)) := by gcongr
      _ = Z ^ (2 + (g + 1 / 100 + 1 / 5)) := by rw [← Real.rpow_add hz, ← Real.rpow_add hz, ← Real.rpow_add hz]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hg])
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hP (by norm_num)).trans
  rw [← Real.rpow_mul hz.le]
  exact Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)

#print axioms actual_shift_key_cap
#print axioms actual_sixth_root_key_cap
#print axioms actual_projected_mask_key_cap

end GoldbachActualProjectedKeyScales

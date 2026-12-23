import Mathlib
import Conjectures.TriangleLogSaving.Fb10.SmoothAsymp

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Finset Filter
open LixiangAnalyticNumberTheory.AdditiveNumberTheory

/-- Pure algebraic closure: if `wConv` for `G, D, A` are close to their main terms, then `n` is NOT bad! -/
lemma not_bad_of_wConv_approx {Y s n : ℕ} (hY : 1025 ≤ Y) (hs : 1 ≤ s) (h100s : 100 * s ≤ Y)
    (hnlo : Y ≤ n) (hnhi : n < Y + s) (hneven : Even n)
    (hlogY_ge : (500 : ℝ) ≤ Real.log (Y : ℝ))
    (hfreeze_small : 6 * (s : ℝ) + 3 * (Y : ℝ) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (Y : ℝ) + 12 ≤
      (1 / 1000 : ℝ) * scale Y)
    (hpp_small : 16 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) ≤ (1 / 1000 : ℝ) * scale Y)
    (hWG : |wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fG Y) n -
        (1 / 4 : ℝ) * goldbachBinarySingularSeries n * scale Y| ≤
      (5 / 1000 : ℝ) * goldbachBinarySingularSeries n * scale Y)
    (hWD : |wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fD Y (boxC Y) (boxD Y s)) n -
        (Real.log 2 / 4) * goldbachBinarySingularSeries n * scale Y| ≤
      (5 / 1000 : ℝ) * goldbachBinarySingularSeries n * scale Y)
    (hWA : |wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fA Y (boxC Y) (boxD Y s)) n -
        (Real.log (4 / 3) / 4) * goldbachBinarySingularSeries n * scale Y| ≤
      (5 / 1000 : ℝ) * goldbachBinarySingularSeries n * scale Y) :
    ¬ (((Rset n).card : ℝ) < (1 / 10 : ℝ) * scale n ∨
       (Rset n).card < 4 * (Aset n).card ∨
       30 * (Aset n).card + (Rset n).card < 10 * (Dset n).card) := by
  set S := goldbachBinarySingularSeries n
  set Z := scale Y
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hZ_pos : 0 < Z := div_pos hY_pos (sq_pos_of_pos hlogY_pos)
  have hS_ge1 : 1 ≤ S := one_le_goldbachBinarySingularSeries_of_even hneven (by omega)
  have hSZ_pos : 0 < S * Z := mul_pos (by linarith) hZ_pos
  have hZ_le_SZ : Z ≤ S * Z := le_mul_of_one_le_left hZ_pos.le hS_ge1
  obtain ⟨hFG, hFD, hFA⟩ := freezing_pointwise_bounds hY hs h100s hnlo hnhi
  obtain ⟨hSG_lo, hSG_hi⟩ := wConv_fG_sandwich hY h100s hnlo hnhi
  obtain ⟨hSD_lo, hSD_hi⟩ := wConv_fD_sandwich hY h100s hnlo hnhi
  obtain ⟨hSA_lo, hSA_hi⟩ := wConv_fA_sandwich hY h100s hnlo hnhi
  have h5log : 5 / Real.log (Y : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hlogY_pos (by norm_num)]; linarith
  have h099 : (99 / 100 : ℝ) ≤ 1 - 5 / Real.log (Y : ℝ) := by linarith
  have hsqrt_le_34 : 4 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) ≤
      16 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) := by
    have h1 : Real.sqrt (Y : ℝ) ≤ (Y : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num)
    have h2 : Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) ≤ (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hlogY_pos.le
    have h3 : 0 ≤ Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) := by positivity
    linarith only [h2, h3]
  have hG_lo : (243 / 1000 : ℝ) * (S * Z) ≤ ((Gset n).card : ℝ) := by
    have h1 : (1 / 4 : ℝ) * S * Z - (5 / 1000 : ℝ) * S * Z ≤
        wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fG Y) n :=
      by linarith only [(abs_le.mp hWG).1]
    have h2 : (Grect Y s n : ℝ) - (4 * (s : ℝ) + 2 * (Y : ℝ) ^ (2 / 3 : ℝ) + 10) ≤ ((Gset n).card : ℝ) :=
      by linarith only [(abs_le.mp hFG).1]
    have hnn1 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hnn2 : (0 : ℝ) ≤ (Y : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have hnn3 : (0 : ℝ) ≤ Real.sqrt (Y : ℝ) := Real.sqrt_nonneg _
    linarith only [h1, h2, hSG_hi, hsqrt_le_34, hpp_small, hfreeze_small, hZ_le_SZ, hnn1, hnn2, hnn3]
  have hD_lo : (165 / 1000 : ℝ) * (S * Z) ≤ ((Dset n).card : ℝ) := by
    have hlog2_mul : (69 / 100 : ℝ) / 4 * (S * Z) ≤ (Real.log 2 / 4) * S * Z := by
      have h := log_two_bounds.1; nlinarith only [h, hSZ_pos]
    have h1 : (Real.log 2 / 4) * S * Z - (5 / 1000 : ℝ) * S * Z ≤
        wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fD Y (boxC Y) (boxD Y s)) n :=
      by linarith only [(abs_le.mp hWD).1]
    have h2 : (Drect Y s n : ℝ) - (4 * (s : ℝ) + 2 * (Y : ℝ) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (Y : ℝ) + 10) ≤
        ((Dset n).card : ℝ) := by linarith only [(abs_le.mp hFD).1]
    have hnn1 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hnn2 : (0 : ℝ) ≤ (Y : ℝ) ^ (2 / 3 : ℝ) := by positivity
    linarith only [hlog2_mul, h1, h2, hSD_hi, hpp_small, hfreeze_small, hZ_le_SZ, hnn1, hnn2]
  have hD_hi : ((Dset n).card : ℝ) ≤ (184 / 1000 : ℝ) * (S * Z) := by
    have hlog2_mul : (Real.log 2 / 4) * S * Z ≤ (70 / 100 : ℝ) / 4 * (S * Z) := by
      have h := log_two_bounds.2; nlinarith only [h, hSZ_pos]
    have h1 : wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fD Y (boxC Y) (boxD Y s)) n ≤
        (Real.log 2 / 4) * S * Z + (5 / 1000 : ℝ) * S * Z := by linarith only [(abs_le.mp hWD).2]
    have h2 : ((Dset n).card : ℝ) ≤ (Drect Y s n : ℝ) +
        (4 * (s : ℝ) + 2 * (Y : ℝ) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (Y : ℝ) + 10) :=
      by linarith only [(abs_le.mp hFD).2]
    have h3 : (99 / 100 : ℝ) * (Drect Y s n : ℝ) ≤ (180 / 1000 : ℝ) * (S * Z) := by
      have hmul : (99 / 100 : ℝ) * (Drect Y s n : ℝ) ≤ (1 - 5 / Real.log (Y : ℝ)) * (Drect Y s n : ℝ) :=
        mul_le_mul_of_nonneg_right h099 (Nat.cast_nonneg _)
      linarith only [hlog2_mul, h1, hSD_lo, hmul]
    have hnn1 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hnn2 : (0 : ℝ) ≤ (Y : ℝ) ^ (2 / 3 : ℝ) := by positivity
    linarith only [h2, h3, hfreeze_small, hZ_le_SZ, hnn1, hnn2, hSZ_pos]
  have hA_lo : (63 / 1000 : ℝ) * (S * Z) ≤ ((Aset n).card : ℝ) := by
    have hlog43_mul : (28 / 100 : ℝ) / 4 * (S * Z) ≤ (Real.log (4 / 3) / 4) * S * Z := by
      have h := log_four_thirds_bounds.1; nlinarith only [h, hSZ_pos]
    have h1 : (Real.log (4 / 3) / 4) * S * Z - (5 / 1000 : ℝ) * S * Z ≤
        wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fA Y (boxC Y) (boxD Y s)) n :=
      by linarith only [(abs_le.mp hWA).1]
    have h2 : (Arect Y s n : ℝ) - (6 * (s : ℝ) + 3 * (Y : ℝ) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (Y : ℝ) + 12) ≤
        ((Aset n).card : ℝ) := by linarith only [(abs_le.mp hFA).1]
    linarith only [hlog43_mul, h1, h2, hSA_hi, hpp_small, hfreeze_small, hZ_le_SZ]
  have hA_hi : ((Aset n).card : ℝ) ≤ (81 / 1000 : ℝ) * (S * Z) := by
    have hlog43_mul : (Real.log (4 / 3) / 4) * S * Z ≤ (29 / 100 : ℝ) / 4 * (S * Z) := by
      have h := log_four_thirds_bounds.2; nlinarith only [h, hSZ_pos]
    have h1 : wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fA Y (boxC Y) (boxD Y s)) n ≤
        (Real.log (4 / 3) / 4) * S * Z + (5 / 1000 : ℝ) * S * Z := by linarith only [(abs_le.mp hWA).2]
    have h2 : ((Aset n).card : ℝ) ≤ (Arect Y s n : ℝ) +
        (6 * (s : ℝ) + 3 * (Y : ℝ) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (Y : ℝ) + 12) :=
      by linarith only [(abs_le.mp hFA).2]
    have h3 : (99 / 100 : ℝ) * (Arect Y s n : ℝ) ≤ (78 / 1000 : ℝ) * (S * Z) := by
      have hmul : (99 / 100 : ℝ) * (Arect Y s n : ℝ) ≤ (1 - 5 / Real.log (Y : ℝ)) * (Arect Y s n : ℝ) :=
        mul_le_mul_of_nonneg_right h099 (Nat.cast_nonneg _)
      linarith only [hlog43_mul, h1, hSA_lo, hmul]
    linarith only [h2, h3, hfreeze_small, hZ_le_SZ, hSZ_pos]
  have hR_eq : ((Rset n).card : ℝ) = ((Gset n).card : ℝ) + ((Dset n).card : ℝ) := by
    exact_mod_cast card_Rset_eq_Gset_add_Dset n
  have hscale_n : scale n ≤ 2 * Z := by
    unfold Z scale
    have hn_le : (n : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast (show n ≤ 2 * Y by omega)
    have hlog_le : Real.log (Y : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hY_pos (by exact_mod_cast hnlo)
    have hsq_le : (Real.log (Y : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlogY_pos.le hlog_le 2
    calc (n : ℝ) / (Real.log (n : ℝ)) ^ 2
        ≤ (2 * (Y : ℝ)) / (Real.log (Y : ℝ)) ^ 2 :=
          div_le_div₀ (by positivity) hn_le (sq_pos_of_pos hlogY_pos) hsq_le
      _ = 2 * ((Y : ℝ) / (Real.log (Y : ℝ)) ^ 2) := by ring
  push Not
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hG_lo, hD_lo, hR_eq, hscale_n, hZ_le_SZ, hZ_pos]
  · have hreal : 4 * ((Aset n).card : ℝ) ≤ ((Rset n).card : ℝ) := by
      linarith only [hG_lo, hD_lo, hA_hi, hR_eq, hSZ_pos]
    exact_mod_cast hreal
  · have hreal : 10 * ((Dset n).card : ℝ) ≤ 30 * ((Aset n).card : ℝ) + ((Rset n).card : ℝ) := by
      linarith only [hG_lo, hD_lo, hD_hi, hA_lo, hR_eq, hSZ_pos]
    exact_mod_cast hreal

end
end Fb10

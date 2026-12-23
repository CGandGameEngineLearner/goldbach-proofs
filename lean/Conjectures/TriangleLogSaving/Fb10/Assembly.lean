import Mathlib
import Conjectures.TriangleLogSaving.Fb10.Thresholds

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Finset Filter
open LixiangAnalyticNumberTheory.AdditiveNumberTheory

set_option maxHeartbeats 1200000 in
/-- End-to-end assembly of the power-saving exceptional set bound for FB10. -/
theorem fb10_assembly :
    ∃ c δ C : ℝ, 0 < c ∧ 0 < δ ∧ 0 < C ∧
    ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    let E := (Finset.Ico X (2 * X)).filter Even
    let bad := E.filter fun n =>
      ((Rset n).card : ℝ) < c * scale n ∨ (Rset n).card < 4 * (Aset n).card ∨
      30 * (Aset n).card + (Rset n).card < 10 * (Dset n).card
    (bad.card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨Cgrh, hCgrh, hAP⟩ := grh_ap_error
  obtain ⟨YD0, hYD0, hSmoothD⟩ := smoothConv_gD_approx_asymp
  obtain ⟨YA0, hYA0, hSmoothA⟩ := smoothConv_gA_approx_asymp
  set Cf : ℝ := 4 * (2 * Cgrh + 4)
  have hCf_pos : 0 < Cf := by dsimp [Cf]; positivity
  set Cmaj : ℝ := 64 * Cf + 128 * (2 * Cgrh + 4) + 128 * (2 * Cgrh + 4) * Cf + 256
  have hCmaj_pos : 0 < Cmaj := by dsimp [Cmaj]; positivity
  set Cmin : ℝ := (60000 * 4 / (1 / 1000 : ℝ)) ^ 2
  have hCmin_pos : 0 < Cmin := by dsimp [Cmin]; positivity
  have hev := eventually_fb10_thresholds Cmaj Cmin hCmaj_pos hCmin_pos
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1 / 10, 1 / 500, 1, by norm_num, by norm_num, by norm_num,
    max 10000 (max YD0 (max YA0 ⌈X1⌉₊)), le_trans (by omega : 1025 ≤ 10000) (le_max_left _ _), ?_⟩
  intro X hX
  dsimp only
  set E := (Finset.Ico X (2 * X)).filter Even
  set bad := E.filter fun n =>
    ((Rset n).card : ℝ) < (1 / 10 : ℝ) * scale n ∨ (Rset n).card < 4 * (Aset n).card ∨
    30 * (Aset n).card + (Rset n).card < 10 * (Dset n).card
  have hX10k : 10000 ≤ X := (le_max_left _ _).trans hX
  have hXYD0 : YD0 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXYA0 : YA0 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  obtain ⟨hlogX500, hX100_ge4, h4000s, hfr_bd, hpp_bd, hmaj_bd, hsg_bd, htail_bd, hbad_sum_bd⟩ :=
    hX1 (X : ℝ) ((Nat.le_ceil X1).trans (by
      exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))))
  set M : ℕ := ⌊(X : ℝ) ^ (1 / 100 : ℝ)⌋₊
  set s : ℕ := X / M + 1
  have hM_ge4 : 4 ≤ M := Nat.le_floor hX100_ge4
  have hM_le : (M : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hM_ge_half : (X : ℝ) ^ (1 / 100 : ℝ) / 2 ≤ (M : ℝ) := by
    linarith [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 100 : ℝ))]
  have hs_le : (s : ℝ) ≤ 4 * (X : ℝ) ^ (99 / 100 : ℝ) := by
    have h1 : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < M by omega))]
      exact_mod_cast Nat.div_mul_le_self X M
    have h2 : (X : ℝ) / (M : ℝ) ≤ 2 * (X : ℝ) ^ (99 / 100 : ℝ) := by
      calc (X : ℝ) / (M : ℝ) ≤ (X : ℝ) / ((X : ℝ) ^ (1 / 100 : ℝ) / 2) :=
            div_le_div_of_nonneg_left hX_pos.le (by positivity) hM_ge_half
        _ = 2 * ((X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ)) := by ring
        _ = 2 * (X : ℝ) ^ (99 / 100 : ℝ) := by
            congr 1
            calc (X : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ)
                = (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (1 / 100 : ℝ) := by rw [Real.rpow_one]
              _ = (X : ℝ) ^ ((1 : ℝ) - 1 / 100) := (Real.rpow_sub hX_pos _ _).symm
              _ = (X : ℝ) ^ (99 / 100 : ℝ) := by norm_num
    have h3 : (1 : ℝ) ≤ (X : ℝ) ^ (99 / 100 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
    have hs_cast : (s : ℝ) = ((X / M : ℕ) : ℝ) + 1 := by unfold s; push_cast; rfl
    linarith
  have h1000s : 1000 * s ≤ X := by
    have hR : 1000 * (s : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast hR
  set J : Finset ℕ := (Finset.range M).filter fun j => X + j * s < 2 * X
  set B_div : Finset ℕ := (Finset.Ico X (2 * X)).filter fun n => (X : ℝ) ^ (1 / 200 : ℝ) < (n.divisors.card : ℝ)
  let Yj : ℕ → ℕ := fun j => X + j * s
  let BG : ℕ → Finset ℕ := fun j =>
    ((Finset.Ico (Yj j) (Yj j + s)).filter Even).filter fun n =>
      (1 / 1000 : ℝ) * scale (Yj j) < ‖minorConv (Yj j) (boxA (Yj j) s) (boxB (Yj j)) (boxC (Yj j)) (boxD (Yj j) s) (fG (Yj j)) n‖
  let BD : ℕ → Finset ℕ := fun j =>
    ((Finset.Ico (Yj j) (Yj j + s)).filter Even).filter fun n =>
      (1 / 1000 : ℝ) * scale (Yj j) < ‖minorConv (Yj j) (boxA (Yj j) s) (boxB (Yj j)) (boxC (Yj j)) (boxD (Yj j) s) (fD (Yj j) (boxC (Yj j)) (boxD (Yj j) s)) n‖
  let BA : ℕ → Finset ℕ := fun j =>
    ((Finset.Ico (Yj j) (Yj j + s)).filter Even).filter fun n =>
      (1 / 1000 : ℝ) * scale (Yj j) < ‖minorConv (Yj j) (boxA (Yj j) s) (boxB (Yj j)) (boxC (Yj j)) (boxD (Yj j) s) (fA (Yj j) (boxC (Yj j)) (boxD (Yj j) s)) n‖
  have hbad_sub : bad ⊆ B_div ∪ J.biUnion BG ∪ J.biUnion BD ∪ J.biUnion BA := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnE, hbad_cond⟩
    rcases mem_filter.mp hnE with ⟨hnI, hneven⟩
    obtain ⟨hnX, hn2X⟩ := mem_Ico.mp hnI
    by_cases hdiv : (X : ℝ) ^ (1 / 200 : ℝ) < (n.divisors.card : ℝ)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnI, hdiv⟩)))
    · push Not at hdiv
      set j := (n - X) / s
      have hs_pos : 0 < s := Nat.succ_pos _
      have hjs_le : j * s ≤ n - X := Nat.div_mul_le_self (n - X) s
      have hjs_lt : n - X < (j + 1) * s := by
        have hlt : n - X < j * s + s := Nat.lt_div_mul_add (a := n - X) (b := s) hs_pos
        linarith [show (j + 1) * s = j * s + s by ring]
      have hj_lt_M : j < M := by
        by_contra hge; push Not at hge
        have hMs : X < M * s := by
          have hdiv : X < X / M * M + M := Nat.lt_div_mul_add (a := X) (b := M) (by omega)
          have h1 : M * s = X / M * M + M := by unfold s; ring
          omega
        have : M * s ≤ j * s := Nat.mul_le_mul_right s hge
        omega
      set Y := Yj j
      have hY_ge_X : X ≤ Y := by dsimp [Y, Yj]; omega
      have hY_lt_2X : Y < 2 * X := by dsimp [Y, Yj]; omega
      have hj_mem : j ∈ J := mem_filter.mpr ⟨mem_range.mpr hj_lt_M, hY_lt_2X⟩
      have hnlo : Y ≤ n := by dsimp [Y, Yj]; omega
      have hnhi : n < Y + s := by
        have hmul : (j + 1) * s = j * s + s := by ring
        dsimp [Y, Yj]; omega
      have hnIj : n ∈ (Finset.Ico Y (Y + s)).filter Even := mem_filter.mpr ⟨mem_Ico.mpr ⟨hnlo, hnhi⟩, hneven⟩
      set a := boxA Y s; set b := boxB Y; set c := boxC Y; set d := boxD Y s
      by_cases hmG : (1 / 1000 : ℝ) * scale Y < ‖minorConv Y a b c d (fG Y) n‖
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j, hj_mem, mem_filter.mpr ⟨hnIj, hmG⟩⟩)))
      · by_cases hmD : (1 / 1000 : ℝ) * scale Y < ‖minorConv Y a b c d (fD Y c d) n‖
        · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j, hj_mem, mem_filter.mpr ⟨hnIj, hmD⟩⟩))
        · by_cases hmA : (1 / 1000 : ℝ) * scale Y < ‖minorConv Y a b c d (fA Y c d) n‖
          · exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj_mem, mem_filter.mpr ⟨hnIj, hmA⟩⟩)
          · exfalso
            push Not at hmG hmD hmA
            have hY1025 : 1025 ≤ Y := by omega
            have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
            have hYR_le_2X : (Y : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hY_lt_2X.le
            have hXR_le_Y : (X : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge_X
            have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
            have hlogY_le_2X : Real.log (Y : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log hY_pos hYR_le_2X
            have hscale_ge : (X : ℝ) / (Real.log (2 * (X : ℝ))) ^ 2 ≤ scale Y := by
              unfold scale
              exact div_le_div₀ (by positivity) hXR_le_Y (sq_pos_of_pos hlogY_pos)
                (pow_le_pow_left₀ hlogY_pos.le hlogY_le_2X 2)
            have hlogY_500 : 500 ≤ Real.log (Y : ℝ) := hlogX500.trans (Real.log_le_log hX_pos hXR_le_Y)
            have hfreeze_Y : 6 * (s : ℝ) + 3 * (Y : ℝ) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (Y : ℝ) + 12 ≤
                (1 / 1000 : ℝ) * scale Y := by
              have h1 : (Y : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * (X : ℝ)) ^ (2 / 3 : ℝ) :=
                Real.rpow_le_rpow hY_pos.le hYR_le_2X (by norm_num)
              have h2 : Real.sqrt (Y : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := Real.sqrt_le_sqrt hYR_le_2X
              have hsc := mul_le_mul_of_nonneg_left hscale_ge (by norm_num : (0 : ℝ) ≤ 1 / 1000)
              linarith only [hs_le, h1, h2, hfr_bd, hsc]
            have hpp_Y : 16 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) ≤ (1 / 1000 : ℝ) * scale Y := by
              have h1 : (Y : ℝ) ^ (3 / 4 : ℝ) ≤ (2 * (X : ℝ)) ^ (3 / 4 : ℝ) :=
                Real.rpow_le_rpow hY_pos.le hYR_le_2X (by norm_num)
              have h2 : 16 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) ≤
                  16 * (2 * (X : ℝ)) ^ (3 / 4 : ℝ) * Real.log (2 * (X : ℝ)) := by gcongr
              linarith [mul_le_mul_of_nonneg_left hscale_ge (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
            have hmaj_Y : Cmaj * (Y : ℝ) ^ (99 / 100 : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 4 ≤
                (1 / 1000 : ℝ) * scale Y := by
              have h1 : (Y : ℝ) ^ (99 / 100 : ℝ) ≤ (2 * (X : ℝ)) ^ (99 / 100 : ℝ) :=
                Real.rpow_le_rpow hY_pos.le hYR_le_2X (by norm_num)
              have h2 : Real.log (2 * (Y : ℝ) ^ 2) ≤ Real.log (2 * (2 * (X : ℝ)) ^ 2) :=
                Real.log_le_log (by positivity) (by nlinarith)
              have h3 : (Real.log (2 * (Y : ℝ) ^ 2)) ^ 4 ≤ (Real.log (2 * (2 * (X : ℝ)) ^ 2)) ^ 4 :=
                pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) h2 4
              have h4 : Cmaj * (Y : ℝ) ^ (99 / 100 : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 4 ≤
                  Cmaj * (2 * (X : ℝ)) ^ (99 / 100 : ℝ) * (Real.log (2 * (2 * (X : ℝ)) ^ 2)) ^ 4 := by gcongr
              linarith [mul_le_mul_of_nonneg_left hscale_ge (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
            -- Singular series tail bound at `M = ⌊arcP Y⌋₊`:
            have htail_Y : |goldbachBinarySingularSeries n -
                ∑ q₀ ∈ majorArcDenoms (arcP Y), singularTermBinary q₀ n| ≤ (1 / 2000 : ℝ) := by
              have hP_ge4 : 4 ≤ arcP Y := by
                unfold arcP
                exact hX100_ge4.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num : (1 / 100 : ℝ) ≤ 1 / 25)).trans
                  (Real.rpow_le_rpow hX_pos.le hXR_le_Y (by norm_num)))
              have hfl1 : 1 ≤ ⌊arcP Y⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith)
              have h1 := abs_singular_tail_le hfl1 (by omega : 1 ≤ n)
              have hfl_ge : (X : ℝ) ^ (1 / 25 : ℝ) / 2 ≤ (⌊arcP Y⌋₊ : ℝ) := by
                have hPY_ge : (X : ℝ) ^ (1 / 25 : ℝ) ≤ arcP Y :=
                  Real.rpow_le_rpow hX_pos.le hXR_le_Y (by norm_num)
                have hfl_gt : arcP Y - 1 < (⌊arcP Y⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (arcP Y)]
                linarith
              have hpow_le : (⌊arcP Y⌋₊ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((X : ℝ) ^ (1 / 25 : ℝ) / 2) ^ (-(1 / 4 : ℝ)) := by
                rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
                exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hfl_ge (by norm_num))
              calc |goldbachBinarySingularSeries n - ∑ q₀ ∈ majorArcDenoms (arcP Y), singularTermBinary q₀ n|
                  ≤ 1024 * (⌊arcP Y⌋₊ : ℝ) ^ (-(1 / 4 : ℝ)) * (n.divisors.card : ℝ) := h1
                _ ≤ 1024 * ((X : ℝ) ^ (1 / 25 : ℝ) / 2) ^ (-(1 / 4 : ℝ)) * (X : ℝ) ^ (1 / 200 : ℝ) := by gcongr
                _ ≤ 1 / 2000 := htail_bd
            -- Major-arc + smooth bounds for G, D, A
            have ha2 : 2 ≤ a := by unfold a boxA; omega
            have hab : a ≤ b := by unfold a b boxA boxB; omega
            have hbY : b ≤ Y := by unfold b boxB; omega
            have hc1 : 1 ≤ c := by unfold c boxC; omega
            have hcd : c ≤ d := by unfold c d boxC boxD; omega
            have hd2 : 2 ≤ d := by unfold d boxD; omega
            have hdY : d ≤ Y := by unfold d boxD; omega
            have hP_le_Y : ∀ q₀ : ℕ, (q₀ : ℝ) ≤ arcP Y → q₀ ≤ Y := fun q₀ hqP => by
              have : (q₀ : ℝ) ≤ (Y : ℝ) := hqP.trans (by
                unfold arcP
                simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num : (1 / 25 : ℝ) ≤ 1))
              exact_mod_cast this
            have hmajG : ‖majorConv Y a b c d (fG Y) n -
                ((∑ q₀ ∈ majorArcDenoms (arcP Y), singularTermBinary q₀ n) * smoothConv Y a b c d (gG Y) n : ℂ)‖ ≤
                (1 / 1000 : ℝ) * scale Y := by
              have h1 := majorConv_approx_singular_mul_smooth (n := n) hCgrh hAP hY1025 ha2 hab hbY hc1 hdY
                (fG Y) (gG Y) Cf hCf_pos
                (fun q₀ a₀ hq1 hqP ha_cop β =>
                  (norm_expFn_fG_major_err hCgrh hAP (by omega) hcd hd2 hdY hq1 (hP_le_Y q₀ hqP) ha_cop β).trans (by
                    dsimp [Cf]; gcongr; linarith))
                (fun _ _ => by unfold gG; rw [abs_of_pos (by positivity)]; gcongr; norm_num)
              exact h1.trans hmaj_Y
            have hmajD : ‖majorConv Y a b c d (fD Y c d) n -
                ((∑ q₀ ∈ majorArcDenoms (arcP Y), singularTermBinary q₀ n) * smoothConv Y a b c d (gD Y c d) n : ℂ)‖ ≤
                (1 / 1000 : ℝ) * scale Y := by
              have hP_spec : ∀ p ∈ PsetD Y d, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < d := fun p hp => by
                rcases mem_filter.mp hp with ⟨hpI, hpp, hsq⟩
                exact ⟨hpp, gt_cube_iff_floor_lt.mp (mem_Ioc.mp hpI).1, hsq⟩
              have h1 := majorConv_approx_singular_mul_smooth (n := n) hCgrh hAP hY1025 ha2 hab hbY hc1 hdY
                (fD Y c d) (gD Y c d) Cf hCf_pos
                (fun q₀ a₀ hq1 hqP ha_cop β =>
                  norm_expFn_fSemi_major_err hCgrh hAP (by omega) hdY (PsetD Y d) hP_spec hq1 hqP ha_cop β)
                (fun x hx => by
                  unfold gD
                  rw [abs_of_nonneg (gSemi_nonneg (by omega) hdY _ hP_spec x)]
                  exact gSemi_le_four_div_log (by omega) hdY _ hP_spec
                    (by have := (mem_Ioc.mp hx).1; omega) ((mem_Ioc.mp hx).2.trans hdY))
              exact h1.trans hmaj_Y
            have hmajA : ‖majorConv Y a b c d (fA Y c d) n -
                ((∑ q₀ ∈ majorArcDenoms (arcP Y), singularTermBinary q₀ n) * smoothConv Y a b c d (gA Y c d) n : ℂ)‖ ≤
                (1 / 1000 : ℝ) * scale Y := by
              have hP_spec : ∀ p ∈ PsetA Y d, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < d := fun p hp => by
                rcases mem_filter.mp hp with ⟨hpI, hpp, _, hsq⟩
                exact ⟨hpp, gt_cube_iff_floor_lt.mp (mem_Ioc.mp hpI).1, hsq⟩
              have h1 := majorConv_approx_singular_mul_smooth (n := n) hCgrh hAP hY1025 ha2 hab hbY hc1 hdY
                (fA Y c d) (gA Y c d) Cf hCf_pos
                (fun q₀ a₀ hq1 hqP ha_cop β =>
                  norm_expFn_fSemi_major_err hCgrh hAP (by omega) hdY (PsetA Y d) hP_spec hq1 hqP ha_cop β)
                (fun x hx => by
                  unfold gA
                  rw [abs_of_nonneg (gSemi_nonneg (by omega) hdY _ hP_spec x)]
                  exact gSemi_le_four_div_log (by omega) hdY _ hP_spec
                    (by have := (mem_Ioc.mp hx).1; omega) ((mem_Ioc.mp hx).2.trans hdY))
              exact h1.trans hmaj_Y
            have hsmG_err : |smoothConv Y a b c d (gG Y) n - (1 / 4 : ℝ) * scale Y| ≤ (1 / 500 : ℝ) * scale Y := by
              have h1 := smoothConv_gG_approx hY1025 (by omega) hnlo hnhi
              have h2 : (s : ℝ) + 4 ≤ (1 / 500 : ℝ) * (Y : ℝ) := by linarith only [hs_le, hsg_bd, hXR_le_Y]
              calc _ ≤ ((s : ℝ) + 4) / (Real.log (Y : ℝ)) ^ 2 := h1
                _ ≤ ((1 / 500 : ℝ) * (Y : ℝ)) / (Real.log (Y : ℝ)) ^ 2 := by gcongr
                _ = (1 / 500 : ℝ) * scale Y := by unfold scale; ring
            have hsmD_err := hSmoothD Y s n (hXYD0.trans hY_ge_X) (by omega) (by omega) hnlo hnhi
            have hsmA_err := hSmoothA Y s n (hXYA0.trans hY_ge_X) (by omega) (by omega) hnlo hnhi
            have hZ_pos : 0 < scale Y := div_pos hY_pos (sq_pos_of_pos hlogY_pos)
            have hsmG_abs : |smoothConv Y a b c d (gG Y) n| ≤ 2 * scale Y := by
              rw [abs_le] at hsmG_err ⊢; constructor <;> linarith only [hsmG_err.1, hsmG_err.2, hZ_pos]
            have hsmD_abs : |smoothConv Y a b c d (gD Y c d) n| ≤ 2 * scale Y := by
              have hlog2 := log_two_bounds
              rw [abs_le] at hsmD_err ⊢
              constructor <;> nlinarith only [hsmD_err.1, hsmD_err.2, hlog2.1, hlog2.2, hZ_pos]
            have hsmA_abs : |smoothConv Y a b c d (gA Y c d) n| ≤ 2 * scale Y := by
              have hlog43 := log_four_thirds_bounds
              rw [abs_le] at hsmA_err ⊢
              constructor <;> nlinarith only [hsmA_err.1, hsmA_err.2, hlog43.1, hlog43.2, hZ_pos]
            have hWG := wConv_approx_of_parts (by omega) hc1 hneven (by omega) (fG Y) (gG Y) (1 / 4)
              hmG hmajG htail_Y hsmG_abs hsmG_err
            have hWD := wConv_approx_of_parts (by omega) hc1 hneven (by omega) (fD Y c d) (gD Y c d) (Real.log 2 / 4)
              hmD hmajD htail_Y hsmD_abs hsmD_err
            have hWA := wConv_approx_of_parts (by omega) hc1 hneven (by omega) (fA Y c d) (gA Y c d) (Real.log (4 / 3) / 4)
              hmA hmajA htail_Y hsmA_abs hsmA_err
            exact not_bad_of_wConv_approx hY1025 (by omega) (by omega) hnlo hnhi hneven
              hlogY_500 hfreeze_Y hpp_Y hWG hWD hWA hbad_cond
  -- Cardinality bound from `hbad_sub`:
  have hcard_bad : (bad.card : ℝ) ≤ (B_div.card : ℝ) +
      (∑ j ∈ J, ((BG j).card : ℝ)) + (∑ j ∈ J, ((BD j).card : ℝ)) + (∑ j ∈ J, ((BA j).card : ℝ)) := by
    have h1 : bad.card ≤ B_div.card + (J.biUnion BG).card + (J.biUnion BD).card + (J.biUnion BA).card :=
      (card_le_card hbad_sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    have h2 : (J.biUnion BG).card ≤ ∑ j ∈ J, (BG j).card := card_biUnion_le
    have h3 : (J.biUnion BD).card ≤ ∑ j ∈ J, (BD j).card := card_biUnion_le
    have h4 : (J.biUnion BA).card ≤ ∑ j ∈ J, (BA j).card := card_biUnion_le
    have htot : bad.card ≤ B_div.card + (∑ j ∈ J, (BG j).card) + (∑ j ∈ J, (BD j).card) + (∑ j ∈ J, (BA j).card) := by
      omega
    exact_mod_cast htot
  have hBdiv_le : (B_div.card : ℝ) ≤ 4 * (X : ℝ) ^ (199 / 200 : ℝ) * Real.log (2 * (X : ℝ)) :=
    card_large_divisors_le (by omega)
  have hminor_each : ∀ j ∈ J,
      ((BG j).card : ℝ) ≤ Cmin * (2 * (X : ℝ)) ^ (24 / 25 : ℝ) * (Real.log (2 * (X : ℝ))) ^ 10 ∧
      ((BD j).card : ℝ) ≤ Cmin * (2 * (X : ℝ)) ^ (24 / 25 : ℝ) * (Real.log (2 * (X : ℝ))) ^ 10 ∧
      ((BA j).card : ℝ) ≤ Cmin * (2 * (X : ℝ)) ^ (24 / 25 : ℝ) * (Real.log (2 * (X : ℝ))) ^ 10 := by
    intro j hj
    set Y := Yj j
    have hY_ge_X : X ≤ Y := by dsimp [Y, Yj]; omega
    have hY_lt_2X : Y < 2 * X := (mem_filter.mp hj).2
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have hYR_le_2X : (Y : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hY_lt_2X.le
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
    have hlogY_le : Real.log (Y : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log hY_pos hYR_le_2X
    have hmon : Cmin * (Y : ℝ) ^ (24 / 25 : ℝ) * (Real.log (Y : ℝ)) ^ 10 ≤
        Cmin * (2 * (X : ℝ)) ^ (24 / 25 : ℝ) * (Real.log (2 * (X : ℝ))) ^ 10 := by
      have h1 : (Y : ℝ) ^ (24 / 25 : ℝ) ≤ (2 * (X : ℝ)) ^ (24 / 25 : ℝ) :=
        Real.rpow_le_rpow hY_pos.le hYR_le_2X (by norm_num)
      have h2 : (Real.log (Y : ℝ)) ^ 10 ≤ (Real.log (2 * (X : ℝ))) ^ 10 :=
        pow_le_pow_left₀ hlogY_pos.le hlogY_le 10
      gcongr
    set a := boxA Y s; set b := boxB Y; set c := boxC Y; set d := boxD Y s
    have ha2 : 2 ≤ a := by unfold a boxA; omega
    have hab : a ≤ b := by unfold a b boxA boxB; omega
    have hbY : b ≤ Y := by unfold b boxB; omega
    have hdY : d ≤ Y := by unfold d boxD; omega
    have hG_bd : ∀ x ∈ Ioc c d, |fG Y x| ≤ 4 := fun x hx => by
      unfold fG
      rw [abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogY_pos.le)]
      have hx_pos : 0 < x := by have := (mem_Ioc.mp hx).1; unfold c boxC at this; omega
      have h1 : Λ x / Real.log (Y : ℝ) ≤ 1 := by
        rw [div_le_one hlogY_pos]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hx_pos) (by exact_mod_cast ((mem_Ioc.mp hx).2.trans hdY)))
      linarith
    have hD_bd : ∀ x ∈ Ioc c d, |fD Y c d x| ≤ 4 := fun x hx => by
      have hP_spec : ∀ p ∈ PsetD Y d, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < d := fun p hp => by
        rcases mem_filter.mp hp with ⟨hpI, hpp, hsq⟩
        exact ⟨hpp, gt_cube_iff_floor_lt.mp (mem_Ioc.mp hpI).1, hsq⟩
      unfold fD
      rw [abs_of_nonneg (fSemi_nonneg (by omega) hdY _ hP_spec x)]
      exact fSemi_le_four (by omega) hdY _ hP_spec (by have := (mem_Ioc.mp hx).1; unfold c boxC at this; omega)
        ((mem_Ioc.mp hx).2.trans hdY)
    have hA_bd : ∀ x ∈ Ioc c d, |fA Y c d x| ≤ 4 := fun x hx => by
      have hP_spec : ∀ p ∈ PsetA Y d, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < d := fun p hp => by
        rcases mem_filter.mp hp with ⟨hpI, hpp, _, hsq⟩
        exact ⟨hpp, gt_cube_iff_floor_lt.mp (mem_Ioc.mp hpI).1, hsq⟩
      unfold fA
      rw [abs_of_nonneg (fSemi_nonneg (by omega) hdY _ hP_spec x)]
      exact fSemi_le_four (by omega) hdY _ hP_spec (by have := (mem_Ioc.mp hx).1; unfold c boxC at this; omega)
        ((mem_Ioc.mp hx).2.trans hdY)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := card_minor_bad_interval_le (by omega) ha2 hab hbY hdY (fG Y) (by norm_num : (0 : ℝ) ≤ 4)
        (by norm_num : (0 : ℝ) < 1 / 1000) hG_bd ((Finset.Ico Y (Y + s)).filter Even)
      simpa only [BG, scale, mul_div_assoc', Cmin] using h1.trans hmon
    · have h1 := card_minor_bad_interval_le (by omega) ha2 hab hbY hdY (fD Y c d) (by norm_num : (0 : ℝ) ≤ 4)
        (by norm_num : (0 : ℝ) < 1 / 1000) hD_bd ((Finset.Ico Y (Y + s)).filter Even)
      simpa only [BD, scale, mul_div_assoc', Cmin] using h1.trans hmon
    · have h1 := card_minor_bad_interval_le (by omega) ha2 hab hbY hdY (fA Y c d) (by norm_num : (0 : ℝ) ≤ 4)
        (by norm_num : (0 : ℝ) < 1 / 1000) hA_bd ((Finset.Ico Y (Y + s)).filter Even)
      simpa only [BA, scale, mul_div_assoc', Cmin] using h1.trans hmon
  have hJ_card : (J.card : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := by
    have hc : J.card ≤ M := (card_filter_le _ _).trans (by rw [Finset.card_range])
    exact (Nat.cast_le.mpr hc).trans hM_le
  set Bmin : ℝ := Cmin * (2 * (X : ℝ)) ^ (24 / 25 : ℝ) * (Real.log (2 * (X : ℝ))) ^ 10
  have hBmin_nn : 0 ≤ Bmin := by
    dsimp [Bmin]
    have hlog2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hsumG : ∑ j ∈ J, ((BG j).card : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) * Bmin := by
    calc ∑ j ∈ J, ((BG j).card : ℝ)
        ≤ ∑ _j ∈ J, Bmin := Finset.sum_le_sum fun j hj => (hminor_each j hj).1
      _ = (J.card : ℝ) * Bmin := by simp [nsmul_eq_mul]
      _ ≤ (X : ℝ) ^ (1 / 100 : ℝ) * Bmin := mul_le_mul_of_nonneg_right hJ_card hBmin_nn
  have hsumD : ∑ j ∈ J, ((BD j).card : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) * Bmin := by
    calc ∑ j ∈ J, ((BD j).card : ℝ)
        ≤ ∑ _j ∈ J, Bmin := Finset.sum_le_sum fun j hj => (hminor_each j hj).2.1
      _ = (J.card : ℝ) * Bmin := by simp [nsmul_eq_mul]
      _ ≤ (X : ℝ) ^ (1 / 100 : ℝ) * Bmin := mul_le_mul_of_nonneg_right hJ_card hBmin_nn
  have hsumA : ∑ j ∈ J, ((BA j).card : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) * Bmin := by
    calc ∑ j ∈ J, ((BA j).card : ℝ)
        ≤ ∑ _j ∈ J, Bmin := Finset.sum_le_sum fun j hj => (hminor_each j hj).2.2
      _ = (J.card : ℝ) * Bmin := by simp [nsmul_eq_mul]
      _ ≤ (X : ℝ) ^ (1 / 100 : ℝ) * Bmin := mul_le_mul_of_nonneg_right hJ_card hBmin_nn
  have hpow_eq : (1 : ℝ) - (1 / 500 : ℝ) = (499 / 500 : ℝ) := by norm_num
  rw [hpow_eq, one_mul]
  linarith only [hcard_bad, hBdiv_le, hsumG, hsumD, hsumA, hbad_sum_bd]

end
end Fb10


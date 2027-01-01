import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TransverseExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRow
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2Upper

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace IntProj

open WeightedX

/-! ### Global positive smooth extension of `a` (leaves values on `closure Ω` unchanged) -/

private lemma extend_pos_coeff {Ω : Set ℂ} (hΩ : SmoothDom Ω) {a : ℂ → ℝ}
    (ha_cd : ContDiff ℝ smTop a) (ha_pos : ∀ z ∈ closure Ω, 0 < a z) :
    ∃ a_ext : ℂ → ℝ, ContDiff ℝ smTop a_ext ∧ (∀ z : ℂ, 0 < a_ext z) ∧
      (∀ z ∈ closure Ω, a_ext z = a z) := by
  let W : Set ℂ := {z : ℂ | 0 < a z}
  by_cases hWc : Wᶜ.Nonempty
  · have hW_open : IsOpen W := isOpen_lt continuous_const ha_cd.continuous
    have ⟨d, hd_pos, hd⟩ : ∃ d > 0, ∀ z ∈ closure Ω, d ≤ Metric.infDist z Wᶜ := by
      have hcl_ne : (closure Ω).Nonempty := (frontier_nonempty_of_smoothDom hΩ).mono frontier_subset_closure
      obtain ⟨z₀, hz₀, hmin⟩ := hΩ.2.2.1.exists_isMinOn hcl_ne (Metric.continuous_infDist_pt Wᶜ).continuousOn
      have hpos : 0 < Metric.infDist z₀ Wᶜ :=
        (hW_open.isClosed_compl.notMem_iff_infDist_pos hWc).mp (fun h => h (ha_pos z₀ hz₀))
      exact ⟨Metric.infDist z₀ Wᶜ, hpos, fun z hz => hmin hz⟩
    let W' : Set ℂ := {z : ℂ | d / 2 < Metric.infDist z Wᶜ}
    have hW'_open : IsOpen W' := isOpen_lt continuous_const (Metric.continuous_infDist_pt Wᶜ)
    obtain ⟨ψ, hψ_cd, hψ_rg, hψ_one, _, hψ_zero⟩ := Mollify.exists_smooth_cutoff hΩ.2.2.1 hW'_open
      (fun z hz => lt_of_lt_of_le (half_lt_self hd_pos) (hd z hz))
    refine ⟨fun z => ψ z * a z + (1 - ψ z),
      (hψ_cd.mul ha_cd).add (contDiff_const.sub hψ_cd),
      fun z => ?_, fun z hz => by change ψ z * a z + (1 - ψ z) = a z; rw [hψ_one z hz]; ring⟩
    by_cases hzW : z ∈ W
    · have ha' : 0 < a z := hzW
      have h0 : 0 ≤ ψ z := (hψ_rg z).1
      have h1 : ψ z ≤ 1 := (hψ_rg z).2
      by_cases hψ0 : ψ z = 0
      · dsimp only; rw [hψ0]; norm_num
      · have hψp : 0 < ψ z := lt_of_le_of_ne h0 (Ne.symm hψ0)
        linarith only [mul_pos hψp ha', (by linarith only [h1] : 0 ≤ 1 - ψ z)]
    · have hzW' : z ∉ W' := fun hm => by
        have h0 : Metric.infDist z Wᶜ = 0 := Metric.infDist_zero_of_mem hzW
        change d / 2 < Metric.infDist z Wᶜ at hm
        linarith only [hm, h0, hd_pos]
      dsimp only; rw [hψ_zero z hzW']; norm_num
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hWc
    exact ⟨a, ha_cd, fun z => by
      have : z ∈ W := hWc ▸ Set.mem_univ z; exact this, fun _ _ => rfl⟩

/-! ### Continuity of energy under constant shift `P_* ↦ P_* - c` -/

lemma energy_shift_le {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {k a s q H : ℂ → ℝ} (hC : CoeffsOk Ω k a s q H)
    {U : Field} (hU : okS U) {τ : ℝ} (hτ : 0 < τ) :
    ∃ η > 0, ∀ c : ℂ, ‖c‖ < η →
      energy Ω k a s q H (fun z => U.1 z - c, U.2.1, U.2.2) ≤ energy Ω k a s q H U + τ := by
  have hcl_cpct : IsCompact (closure Ω) := hΩ.2.2.1
  have hvol_lt : volume Ω < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hcl_cpct.measure_lt_top
  let volR : ℝ := (volume Ω).toReal
  have hvolR_nn : 0 ≤ volR := ENNReal.toReal_nonneg
  obtain ⟨Mk0, hMk0⟩ := hcl_cpct.exists_bound_of_continuousOn hC.1.continuous.continuousOn
  obtain ⟨Ms0, hMs0⟩ := hcl_cpct.exists_bound_of_continuousOn hC.2.2.1.continuous.continuousOn
  obtain ⟨Mq0, hMq0⟩ := hcl_cpct.exists_bound_of_continuousOn hC.2.2.2.1.continuous.continuousOn
  obtain ⟨MP0, hMP0⟩ := hcl_cpct.exists_bound_of_continuousOn hU.1.continuous.norm.continuousOn
  obtain ⟨MA1, hMA1⟩ := hcl_cpct.exists_bound_of_continuousOn hU.2.1.continuous.continuousOn
  obtain ⟨MA2, hMA2⟩ := hcl_cpct.exists_bound_of_continuousOn hU.2.2.continuous.continuousOn
  obtain ⟨Mcx, hMcx⟩ := hcl_cpct.exists_bound_of_continuousOn (contDiff_covX hU).continuous.norm.continuousOn
  obtain ⟨Mcy, hMcy⟩ := hcl_cpct.exists_bound_of_continuousOn (contDiff_covY hU).continuous.norm.continuousOn
  let M_k := max Mk0 0; let M_s := max Ms0 0; let M_q := max Mq0 0
  let M_P := max MP0 0; let M_A := max (max MA1 MA2) 0; let M_c := max (max Mcx Mcy) 0
  let C_lin : ℝ := M_k * (4 * M_c * M_A + 2 * M_A ^ 2) +
    M_s / 4 * (2 * (M_q + (M_P + 1) ^ 2) * (2 * M_P + 1))
  have hClin_nn : 0 ≤ C_lin := by positivity
  let η : ℝ := min 1 (τ / ((C_lin + 1) * (volR + 1)))
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  refine ⟨η, hη_pos, fun c hc => ?_⟩
  have hc1 : ‖c‖ ≤ 1 := (hc.trans_le (min_le_left _ _)).le
  let Uc : Field := (fun z => U.1 z - c, U.2.1, U.2.2)
  have hUc_ok : okS Uc := ⟨hU.1.sub contDiff_const, hU.2.1, hU.2.2⟩
  have hpt : ∀ z ∈ Ω, dens k a s q H Uc z - dens k a s q H U z ≤ (1 / 2) * C_lin * ‖c‖ := fun z hz => by
    have hcl := subset_closure hz
    have hk_le : k z ≤ M_k := (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMk0 z hcl : |k z| ≤ Mk0).trans (le_max_left _ _))
    have hs_le : s z ≤ M_s := (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMs0 z hcl : |s z| ≤ Ms0).trans (le_max_left _ _))
    have hq_le : |q z| ≤ M_q := (by simpa [Real.norm_eq_abs] using hMq0 z hcl : |q z| ≤ Mq0).trans (le_max_left _ _)
    have hP_le : ‖U.1 z‖ ≤ M_P := (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hMP0 z hcl : ‖U.1 z‖ ≤ MP0).trans (le_max_left _ _)
    have hA1_le : |U.2.1 z| ≤ M_A := ((by simpa [Real.norm_eq_abs] using hMA1 z hcl : |U.2.1 z| ≤ MA1).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hA2_le : |U.2.2 z| ≤ M_A := ((by simpa [Real.norm_eq_abs] using hMA2 z hcl : |U.2.2 z| ≤ MA2).trans (le_max_right _ _)).trans (le_max_left _ _)
    have hcx_le : ‖covX U z‖ ≤ M_c := ((by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hMcx z hcl : ‖covX U z‖ ≤ Mcx).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hcy_le : ‖covY U z‖ ≤ M_c := ((by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hMcy z hcl : ‖covY U z‖ ≤ Mcy).trans (le_max_right _ _)).trans (le_max_left _ _)
    have hdx_eq : deriv (fun t : ℝ => Uc.1 (z + (t : ℂ))) 0 = deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0 := by
      rw [deriv_x_eq_fderiv (hUc_ok.1.differentiable smTop_ne_zero z),
          deriv_x_eq_fderiv (hU.1.differentiable smTop_ne_zero z)]
      change fderiv ℝ (fun w => U.1 w - c) z 1 = fderiv ℝ U.1 z 1
      rw [fderiv_sub_const]
    have hdy_eq : deriv (fun t : ℝ => Uc.1 (z + Complex.I * (t : ℂ))) 0 = deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0 := by
      rw [deriv_y_eq_fderiv (hUc_ok.1.differentiable smTop_ne_zero z),
          deriv_y_eq_fderiv (hU.1.differentiable smTop_ne_zero z)]
      change fderiv ℝ (fun w => U.1 w - c) z Complex.I = fderiv ℝ U.1 z Complex.I
      rw [fderiv_sub_const]
    have hcx_diff : ‖covX Uc z‖ ^ 2 - ‖covX U z‖ ^ 2 ≤ (2 * M_c * M_A + M_A ^ 2) * ‖c‖ := by
      have heq : covX Uc z = covX U z + Complex.I * (U.2.1 z : ℂ) * c := by
        dsimp [covX]; rw [hdx_eq]; change deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0 - Complex.I * ↑(U.2.1 z) * (U.1 z - c) = _; ring
      rw [heq]
      have ht : ‖covX U z + Complex.I * (U.2.1 z : ℂ) * c‖ ≤ ‖covX U z‖ + M_A * ‖c‖ := by
        calc _ ≤ ‖covX U z‖ + ‖Complex.I * (U.2.1 z : ℂ) * c‖ := norm_add_le _ _
          _ = ‖covX U z‖ + |U.2.1 z| * ‖c‖ := by simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ _ := by nlinarith only [hA1_le, norm_nonneg c]
      have hsq : ‖covX U z + Complex.I * (U.2.1 z : ℂ) * c‖ ^ 2 ≤ ‖covX U z‖ ^ 2 + 2 * M_c * M_A * ‖c‖ + M_A ^ 2 * ‖c‖ ^ 2 := by
        have hsq1 : ‖covX U z + Complex.I * (U.2.1 z : ℂ) * c‖ ^ 2 ≤ (‖covX U z‖ + M_A * ‖c‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ht 2
        have hsq2 : ‖covX U z‖ * (M_A * ‖c‖) ≤ M_c * (M_A * ‖c‖) :=
          mul_le_mul_of_nonneg_right hcx_le (mul_nonneg (by positivity) (norm_nonneg c))
        have hexp : (‖covX U z‖ + M_A * ‖c‖) ^ 2 =
            ‖covX U z‖ ^ 2 + 2 * (‖covX U z‖ * (M_A * ‖c‖)) + M_A ^ 2 * ‖c‖ ^ 2 := by ring
        linarith only [hsq1, hsq2, hexp]
      have hc2 : ‖c‖ ^ 2 ≤ ‖c‖ := by nlinarith only [hc1, norm_nonneg c]
      nlinarith only [hsq, hc2, sq_nonneg M_A]
    have hcy_diff : ‖covY Uc z‖ ^ 2 - ‖covY U z‖ ^ 2 ≤ (2 * M_c * M_A + M_A ^ 2) * ‖c‖ := by
      have heq : covY Uc z = covY U z + Complex.I * (U.2.2 z : ℂ) * c := by
        dsimp [covY]; rw [hdy_eq]; change deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0 - Complex.I * ↑(U.2.2 z) * (U.1 z - c) = _; ring
      rw [heq]
      have ht : ‖covY U z + Complex.I * (U.2.2 z : ℂ) * c‖ ≤ ‖covY U z‖ + M_A * ‖c‖ := by
        calc _ ≤ ‖covY U z‖ + ‖Complex.I * (U.2.2 z : ℂ) * c‖ := norm_add_le _ _
          _ = ‖covY U z‖ + |U.2.2 z| * ‖c‖ := by simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ _ := by nlinarith only [hA2_le, norm_nonneg c]
      have hsq : ‖covY U z + Complex.I * (U.2.2 z : ℂ) * c‖ ^ 2 ≤ ‖covY U z‖ ^ 2 + 2 * M_c * M_A * ‖c‖ + M_A ^ 2 * ‖c‖ ^ 2 := by
        have hsq1 : ‖covY U z + Complex.I * (U.2.2 z : ℂ) * c‖ ^ 2 ≤ (‖covY U z‖ + M_A * ‖c‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ht 2
        have hsq2 : ‖covY U z‖ * (M_A * ‖c‖) ≤ M_c * (M_A * ‖c‖) :=
          mul_le_mul_of_nonneg_right hcy_le (mul_nonneg (by positivity) (norm_nonneg c))
        have hexp : (‖covY U z‖ + M_A * ‖c‖) ^ 2 =
            ‖covY U z‖ ^ 2 + 2 * (‖covY U z‖ * (M_A * ‖c‖)) + M_A ^ 2 * ‖c‖ ^ 2 := by ring
        linarith only [hsq1, hsq2, hexp]
      have hc2 : ‖c‖ ^ 2 ≤ ‖c‖ := by nlinarith only [hc1, norm_nonneg c]
      nlinarith only [hsq, hc2, sq_nonneg M_A]
    have hpot_diff : (q z - ‖Uc.1 z‖ ^ 2) ^ 2 - (q z - ‖U.1 z‖ ^ 2) ^ 2 ≤
        2 * (M_q + (M_P + 1) ^ 2) * (2 * M_P + 1) * ‖c‖ := by
      have hnd : |‖Uc.1 z‖ - ‖U.1 z‖| ≤ ‖c‖ := by
        have := abs_norm_sub_norm_le (U.1 z - c) (U.1 z); simpa [Uc] using this
      have hUc_le : ‖Uc.1 z‖ ≤ M_P + 1 :=
        (norm_sub_le (U.1 z) c).trans (by linarith only [hP_le, hc1])
      have hsqd : |‖Uc.1 z‖ ^ 2 - ‖U.1 z‖ ^ 2| ≤ (2 * M_P + 1) * ‖c‖ := by
        have hfac : ‖Uc.1 z‖ ^ 2 - ‖U.1 z‖ ^ 2 = (‖Uc.1 z‖ + ‖U.1 z‖) * (‖Uc.1 z‖ - ‖U.1 z‖) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (by linarith only [hUc_le, hP_le]) hnd (abs_nonneg _) (by positivity)
      have hsum : |(q z - ‖Uc.1 z‖ ^ 2) + (q z - ‖U.1 z‖ ^ 2)| ≤ 2 * (M_q + (M_P + 1) ^ 2) := by
        have h1 : |q z - ‖Uc.1 z‖ ^ 2| ≤ M_q + (M_P + 1) ^ 2 :=
          (abs_sub _ _).trans (add_le_add hq_le (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [hUc_le, norm_nonneg (Uc.1 z), (by positivity : 0 ≤ M_P)]))
        have h2 : |q z - ‖U.1 z‖ ^ 2| ≤ M_q + (M_P + 1) ^ 2 :=
          (abs_sub _ _).trans (add_le_add hq_le (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [hP_le, norm_nonneg (U.1 z), (by positivity : 0 ≤ M_P)]))
        linarith only [abs_add_le (q z - ‖Uc.1 z‖ ^ 2) (q z - ‖U.1 z‖ ^ 2), h1, h2]
      have hfac2 : (q z - ‖Uc.1 z‖ ^ 2) ^ 2 - (q z - ‖U.1 z‖ ^ 2) ^ 2 =
          ((q z - ‖Uc.1 z‖ ^ 2) + (q z - ‖U.1 z‖ ^ 2)) * (‖U.1 z‖ ^ 2 - ‖Uc.1 z‖ ^ 2) := by ring
      calc (q z - ‖Uc.1 z‖ ^ 2) ^ 2 - (q z - ‖U.1 z‖ ^ 2) ^ 2
          ≤ |(q z - ‖Uc.1 z‖ ^ 2) ^ 2 - (q z - ‖U.1 z‖ ^ 2) ^ 2| := le_abs_self _
        _ = |(q z - ‖Uc.1 z‖ ^ 2) + (q z - ‖U.1 z‖ ^ 2)| * |‖Uc.1 z‖ ^ 2 - ‖U.1 z‖ ^ 2| := by
            rw [hfac2, abs_mul, abs_sub_comm]
        _ ≤ (2 * (M_q + (M_P + 1) ^ 2)) * ((2 * M_P + 1) * ‖c‖) := mul_le_mul hsum hsqd (abs_nonneg _) (by positivity)
        _ = 2 * (M_q + (M_P + 1) ^ 2) * (2 * M_P + 1) * ‖c‖ := by ring
    have hBeq : B Uc z = B U z := rfl
    have hk_t : k z * ((‖covX Uc z‖ ^ 2 + ‖covY Uc z‖ ^ 2) - (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2)) ≤
        M_k * ((4 * M_c * M_A + 2 * M_A ^ 2) * ‖c‖) := by
      have hpos : 0 ≤ (4 * M_c * M_A + 2 * M_A ^ 2) * ‖c‖ := by positivity
      calc k z * ((‖covX Uc z‖ ^ 2 + ‖covY Uc z‖ ^ 2) - (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2))
          ≤ k z * ((4 * M_c * M_A + 2 * M_A ^ 2) * ‖c‖) :=
            mul_le_mul_of_nonneg_left (by linarith only [hcx_diff, hcy_diff]) (hC.2.2.2.2.2 z hcl).1.le
        _ ≤ M_k * ((4 * M_c * M_A + 2 * M_A ^ 2) * ‖c‖) :=
            mul_le_mul_of_nonneg_right hk_le hpos
    have hs_t : s z / 4 * ((q z - ‖Uc.1 z‖ ^ 2) ^ 2 - (q z - ‖U.1 z‖ ^ 2) ^ 2) ≤
        M_s / 4 * (2 * (M_q + (M_P + 1) ^ 2) * (2 * M_P + 1) * ‖c‖) := by
      have hpos : 0 ≤ 2 * (M_q + (M_P + 1) ^ 2) * (2 * M_P + 1) * ‖c‖ := by positivity
      calc _ ≤ s z / 4 * (2 * (M_q + (M_P + 1) ^ 2) * (2 * M_P + 1) * ‖c‖) :=
            mul_le_mul_of_nonneg_left hpot_diff (div_nonneg (hC.2.2.2.2.2 z hcl).2.2.1.le (by norm_num))
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs_le (by norm_num)) hpos
    dsimp [dens, C_lin]; rw [hBeq]; linarith only [hk_t, hs_t]
  have hi_c : IntegrableOn (dens k a s q H Uc) Ω volume :=
    ((contOn_dens hC hUc_ok).integrableOn_compact hcl_cpct).mono_set subset_closure
  have hi_u : IntegrableOn (dens k a s q H U) Ω volume :=
    ((contOn_dens hC hU).integrableOn_compact hcl_cpct).mono_set subset_closure
  have hsub_le : energy Ω k a s q H Uc - energy Ω k a s q H U ≤ (1 / 2) * C_lin * ‖c‖ * volR := by
    unfold energy; rw [← integral_sub hi_c hi_u]
    calc ∫ z in Ω, (dens k a s q H Uc z - dens k a s q H U z)
        ≤ ∫ _z in Ω, (1 / 2) * C_lin * ‖c‖ :=
          setIntegral_mono_on (hi_c.sub hi_u) (integrableOn_const hvol_lt.ne) hΩ.1.measurableSet hpt
      _ = (1 / 2) * C_lin * ‖c‖ * volR := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
  have hbound : C_lin * ‖c‖ * volR ≤ τ := by
    have hc_le : ‖c‖ ≤ τ / ((C_lin + 1) * (volR + 1)) := (hc.trans_le (min_le_right _ _)).le
    have hprod : C_lin * volR ≤ (C_lin + 1) * (volR + 1) := by nlinarith only [hClin_nn, hvolR_nn]
    calc C_lin * ‖c‖ * volR = (C_lin * volR) * ‖c‖ := by ring
      _ ≤ ((C_lin + 1) * (volR + 1)) * ‖c‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg c)
      _ ≤ ((C_lin + 1) * (volR + 1)) * (τ / ((C_lin + 1) * (volR + 1))) :=
          mul_le_mul_of_nonneg_left hc_le (by positivity)
      _ = τ := mul_div_cancel₀ _ (by positivity)
  have hnn : 0 ≤ C_lin * ‖c‖ * volR := by positivity
  linarith only [hsub_le, hbound, hnn]

/-! ### Complete `MK2` + `MB2` bundle for any global minimizer `U_*` -/

theorem mk2_mb2_bundle_ext {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {k a s q H : ℂ → ℝ} (hC : CoeffsOk Ω k a s q H)
    {U_star : Field} (hU_ok : okS U_star)
    (hmin : ∀ U : Field, okS U → energy Ω k a s q H U_star ≤ energy Ω k a s q H U)
    {ε : ℝ} (hε : 0 < ε) {η_P δ_L2 : ℝ} (hηP : 0 < η_P) (hδL2 : 0 < δ_L2) :
    let Hε : ℂ → ℝ := fun z => H z + ε * a z * B U_star z
    ∃ (a_ext Hε_e : ℂ → ℝ) (hε_sup : ℝ) (c : ℂ) (D : WeightData Ω) (uH : XSub hΩ D) (d : Fin D.N → ℤ),
      CoeffsOk Ω k a_ext s q H ∧
      ContDiff ℝ smTop Hε_e ∧
      (∀ z : ℂ, 0 < a_ext z) ∧
      (∀ z ∈ closure Ω, a_ext z = a z) ∧
      (∀ z : ℂ, Hε_e z = H z + ε * a_ext z * B U_star z) ∧
      (∀ U : Field, energy Ω k a_ext s q H U = energy Ω k a s q H U) ∧
      0 ≤ hε_sup ∧
      (∀ z ∈ closure Ω, |Hε z| ≤ hε_sup) ∧
      (∀ z ∈ closure Ω, |Hε_e z| ≤ hε_sup) ∧
      (∀ h_val M_aB : ℝ, (∀ z ∈ closure Ω, H z = h_val) →
        (∀ z ∈ closure Ω, |a z * B U_star z| ≤ M_aB) →
        hε_sup ≤ |h_val| + ε * M_aB) ∧
      (∀ M_H : ℝ, (∀ z ∈ closure Ω, |H z| ≤ M_H) →
        ∀ M_aB : ℝ, (∀ z ∈ closure Ω, |a z * B U_star z| ≤ M_aB) →
        hε_sup ≤ M_H + ε * M_aB) ∧
      ‖c‖ < η_P ∧
      D.k = k ∧
      D.χ = (fun z => ((1 + ε) * a_ext z)⁻¹) ∧
      (∀ z ∈ closure Ω, D.χ z = ((1 + ε) * a z)⁻¹) ∧
      D.P = (fun z => U_star.1 z - c) ∧
      (∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε_e z * comp0 V.1 z ∂μχ D) ∧
      (∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε z * comp0 V.1 z ∂μχ D) ∧
      (∀ d' : Fin D.N → ℤ,
        ‖(∑ i, (d i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2 ≤ ‖(∑ i, (d' i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2) ∧
      (let Y : XSub hΩ D := (∑ i, (d i : ℝ) • Gvec hΩ D i) - uH
       let y : Fin D.N → ℝ := fun i => evalCLM hΩ D i Y
       (∀ i : Fin D.N, -(Gmat hΩ D i i) / 2 ≤ y i ∧ y i ≤ Gmat hΩ D i i / 2) ∧
       (∀ i j : Fin D.N, 2 * (y i - y j) + Gmat hΩ D i i + Gmat hΩ D j j - 2 * Gmat hΩ D i j ≥ 0) ∧
       (∀ i : Fin D.N, d i ≠ 0 → Gmat hΩ D i i ≤ 2 * hε_sup ∧ |y i| ≤ hε_sup) ∧
       (∀ᵐ z ∂μχ D, |comp0 Y.1 z| ≤ hε_sup) ∧
       ((∀ z ∈ closure Ω, 0 ≤ Hε z) →
         ∀ᵐ z ∂μχ D, ∀ M : ℝ, 0 ≤ M → (∀ i : Fin D.N, d i ≠ 0 → y i ≤ M) → comp0 Y.1 z ≤ M) ∧
       Real.pi * ‖Y‖ ^ 2 ≤ energy Ω k a s q H U_star + 1 ∧
       IntegrableOn (fun z => (comp0 Y.1 z - (a z * B U_star z - H z)) ^ 2) Ω volume ∧
       (∫ z in Ω, (comp0 Y.1 z - (a z * B U_star z - H z)) ^ 2) ≤ δ_L2) := by
  intro Hε
  have ha_pos : ∀ z ∈ closure Ω, 0 < a z := fun z hz => (hC.2.2.2.2.2 z hz).2.1
  obtain ⟨a_ext, hae_cd, hae_pos, hae_eq⟩ := extend_pos_coeff hΩ hC.2.1 ha_pos
  have hCe : CoeffsOk Ω k a_ext s q H :=
    ⟨hC.1, hae_cd, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, fun z hz => by
      rw [hae_eq z hz]; exact hC.2.2.2.2.2 z hz⟩
  have he_eq : ∀ U : Field, energy Ω k a_ext s q H U = energy Ω k a s q H U := fun U =>
    setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by dsimp [dens]; rw [hae_eq z (subset_closure hz)]
  have hmin_e : ∀ U : Field, okS U → energy Ω k a_ext s q H U_star ≤ energy Ω k a_ext s q H U := fun U hU => by
    rw [he_eq, he_eq]; exact hmin U hU
  let Hε_e : ℂ → ℝ := fun z => H z + ε * a_ext z * B U_star z
  have hHεe_cd : ContDiff ℝ smTop Hε_e :=
    hC.2.2.2.2.1.add ((contDiff_const.mul hae_cd).mul (contDiff_B hU_ok))
  have hHεe_eq : ∀ z ∈ closure Ω, Hε_e z = Hε z := fun z hz => by dsimp [Hε_e, Hε]; rw [hae_eq z hz]
  have hcl_ne : (closure Ω).Nonempty := (frontier_nonempty_of_smoothDom hΩ).mono frontier_subset_closure
  obtain ⟨za, hza, ha_min⟩ := hΩ.2.2.1.exists_isMinOn hcl_ne hC.2.1.continuous.continuousOn
  let c_a := a za
  have hca_pos : 0 < c_a := ha_pos za hza
  obtain ⟨Ma0, hMa0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hC.2.1.continuous.continuousOn
  let M_a := max Ma0 0
  have hMa_pos : 0 < M_a := lt_of_lt_of_le hca_pos
    ((le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMa0 za hza : |a za| ≤ Ma0).trans (le_max_left _ _)))
  obtain ⟨MHε, hMHε⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hHεe_cd.continuous.continuousOn
  let S_H : Set ℝ := (fun z => |Hε_e z|) '' closure Ω
  have hSH_ne : S_H.Nonempty := hcl_ne.image _
  have hSH_bdd : BddAbove S_H := ⟨max MHε 0, by
    rintro _ ⟨z, hz, rfl⟩
    exact (by simpa [Real.norm_eq_abs] using hMHε z hz : |Hε_e z| ≤ MHε).trans (le_max_left _ _)⟩
  let h_sup : ℝ := sSup S_H
  have hhsup_nn : 0 ≤ h_sup := by
    obtain ⟨z, hz⟩ := hcl_ne; exact (abs_nonneg (Hε_e z)).trans (le_csSup hSH_bdd ⟨z, hz, rfl⟩)
  have hhsup_bd_e : ∀ z ∈ closure Ω, |Hε_e z| ≤ h_sup := fun z hz => le_csSup hSH_bdd ⟨z, hz, rfl⟩
  have hhsup_bd : ∀ z ∈ closure Ω, |Hε z| ≤ h_sup := fun z hz => by rw [← hHεe_eq z hz]; exact hhsup_bd_e z hz
  let coeff_L2 : ℝ := ((1 + ε) * M_a) ^ 2 * (2 + 8 / (ε * c_a))
  have hcoef_pos : 0 < coeff_L2 := by positivity
  let τ : ℝ := min 1 (δ_L2 / coeff_L2)
  have hτ_pos : 0 < τ := lt_min one_pos (div_pos hδL2 hcoef_pos)
  obtain ⟨η_tr, hηtr_pos, hshift⟩ := energy_shift_le hΩ hCe hU_ok hτ_pos
  obtain ⟨c, N, zs, r, c_lo, c_hi, c_f, hc_lt, hzs_inj, hzs_mem, _, hr_pos, hclo_pos, hcle, hcf_pos,
    hball_sub, hdisj, hnear, hfar⟩ := Transverse.exists_transverse_shift hΩ hU_ok.1 (lt_min hηP hηtr_pos)
  let r' : ℝ := r / 3
  have hr'_pos : 0 < r' := by dsimp [r']; linarith only [hr_pos]
  let c_f' : ℝ := min c_f (c_lo * r')
  have hcf'_pos : 0 < c_f' := lt_min hcf_pos (mul_pos hclo_pos hr'_pos)
  have hχ_cd : ContDiff ℝ smTop (fun z => ((1 + ε) * a_ext z)⁻¹) :=
    (contDiff_const.mul hae_cd).inv fun z => (mul_pos (by linarith only [hε]) (hae_pos z)).ne'
  let D : WeightData Ω :=
    { χ := fun z => ((1 + ε) * a_ext z)⁻¹
      k := k
      P := fun z => U_star.1 z - c
      N := N
      zs := zs
      r := r'
      c_lo := c_lo
      c_hi := c_hi
      c_f := c_f'
      hχ_cd := hχ_cd
      hk_cd := hC.1
      hP_cd := hU_ok.1.sub contDiff_const
      hχ_pos := fun z _ => inv_pos.mpr (mul_pos (by linarith only [hε]) (hae_pos z))
      hk_pos := fun z hz => (hC.2.2.2.2.2 z hz).1
      hzs_inj := hzs_inj
      hzs_mem := hzs_mem
      hr_pos := hr'_pos
      hc_lo_pos := hclo_pos
      hc_le := hcle
      hc_f_pos := hcf'_pos
      hsep := fun i j hij => by
        by_contra hlt; push Not at hlt
        have hmem_i : zs i ∈ Metric.closedBall (zs i) r := Metric.mem_closedBall_self hr_pos.le
        have hmid : (zs i + zs j) / 2 ∈ Metric.closedBall (zs i) r ∩ Metric.closedBall (zs j) r := by
          have hd : dist (zs i) (zs j) < 2 * r := by dsimp [r'] at hlt; linarith only [hlt, hr_pos]
          constructor <;> rw [Metric.mem_closedBall, dist_eq_norm]
          · have : (zs i + zs j) / 2 - zs i = (zs j - zs i) / 2 := by ring
            rw [this, norm_div, Complex.norm_ofNat, ← dist_eq_norm, dist_comm]; linarith only [hd]
          · have : (zs i + zs j) / 2 - zs j = (zs i - zs j) / 2 := by ring
            rw [this, norm_div, Complex.norm_ofNat, ← dist_eq_norm]; linarith only [hd]
        exact Set.disjoint_left.mp (hdisj i j hij) hmid.1 hmid.2
      hball_sub := fun i => (Metric.closedBall_subset_closedBall (by dsimp [r']; linarith only [hr_pos])).trans (hball_sub i)
      hP_near := fun i w hw => hnear i w (Metric.closedBall_subset_closedBall (by dsimp [r']; linarith only [hr_pos]) hw)
      hP_far := fun z hz hall => by
        by_cases h1 : ∀ i, z ∉ Metric.ball (zs i) r
        · exact (min_le_left _ _).trans (hfar z hz h1)
        · push Not at h1; obtain ⟨i, hi⟩ := h1
          have hlo := (hnear i z (Metric.ball_subset_closedBall hi)).1
          have hge : r' ≤ ‖z - zs i‖ := by rw [← dist_eq_norm]; exact hall i
          exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hge hclo_pos.le).trans hlo) }
  obtain ⟨uH, huH⟩ := exists_riesz_H hΩ D hHεe_cd
  obtain ⟨d, hd_min⟩ := exists_discrete_minimizer (Gmat hΩ D) (Gmat_posDef hΩ D) (fun i => evalCLM hΩ D i uH)
  have hopt : ∀ d' : Fin D.N → ℤ,
      ‖(∑ i, (d i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2 ≤ ‖(∑ i, (d' i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2 := fun d' => by
    have hexp : ∀ e : Fin D.N → ℤ, ‖(∑ i, (e i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2 =
        (∑ i, ∑ j, (e i : ℝ) * Gmat hΩ D i j * (e j : ℝ) - 2 * ∑ i, (e i : ℝ) * evalCLM hΩ D i uH) + ‖uH‖ ^ 2 := fun e => by
      change ‖(∑ i, (e i : ℝ) • Gvec hΩ D i).1 - uH.1‖ ^ 2 = _
      rw [norm_sub_sq_real]
      have hU_val : (∑ i, (e i : ℝ) • Gvec hΩ D i).1 = ∑ i, (e i : ℝ) • (Gvec hΩ D i).1 := by
        change (XSub hΩ D).subtype _ = _; rw [map_sum]; rfl
      have hsq : ‖(∑ i, (e i : ℝ) • Gvec hΩ D i).1‖ ^ 2 =
          ∑ i, ∑ j, (e i : ℝ) * Gmat hΩ D i j * (e j : ℝ) := by
        rw [← real_inner_self_eq_norm_sq, hU_val, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        change (e i : ℝ) * ((e j : ℝ) * Gmat hΩ D i j) = _; ring
      have hcr : @inner ℝ (HSpace D) _ (∑ i, (e i : ℝ) • Gvec hΩ D i).1 uH.1 =
          ∑ i, (e i : ℝ) * evalCLM hΩ D i uH := by
        rw [hU_val, sum_inner]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_left]; congr 1
        exact inner_Gvec hΩ D i uH
      rw [hsq, hcr]
      change _ + ‖uH.1‖ ^ 2 = _ + ‖uH.1‖ ^ 2
      ring
    rw [hexp d, hexp d']; linarith only [hd_min d']
  obtain ⟨hsingle, hpair, hact, hY_bd, hY_cap⟩ :=
    discrete_opt_bounds hΩ D hHεe_cd hhsup_nn hhsup_bd_e uH huH d hopt
  let Y : XSub hΩ D := (∑ i, (d i : ℝ) • Gvec hΩ D i) - uH
  let f : ℂ → ℝ := fun z => ‖D.P z‖
  let C_const : ℝ := (1 / 2) * ∫ z in Ω,
    (k z * (dx f z ^ 2 + dy f z ^ 2) + s z / 4 * (q z - f z ^ 2) ^ 2 +
      ε / (1 + ε) * a_ext z * (B U_star z - H z / a_ext z) ^ 2)
  have hC_nn : 0 ≤ C_const := mul_nonneg (by norm_num) (setIntegral_nonneg hΩ.1.measurableSet fun z hz => by
    have hc := hCe.2.2.2.2.2 z (subset_closure hz)
    have h1 := hc.1.le; have h2 := hc.2.1.le; have h3 := hc.2.2.1.le; positivity)
  -- Direction 1: lower bound on `energy (D.P, A_*)`
  have hlow := fixed_mod_lower_bound hΩ hε hCe hHεe_cd (fun _ => rfl) (contDiff_B hU_ok).continuous.continuousOn
    D rfl rfl uH huH d hopt hU_ok.2.1 hU_ok.2.2
  have hB_same : B (D.P, U_star.2.1, U_star.2.2) = B U_star := rfl
  have hlow' : C_const + Real.pi * ‖Y‖ ^ 2 ≤ energy Ω k a_ext s q H U_star + τ := by
    have htr := hshift c (hc_lt.trans_le (min_le_right _ _))
    dsimp only at hlow
    rw [hB_same] at hlow; simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, integral_zero, add_zero] at hlow
    exact hlow.trans htr
  -- Direction 2: upper bound via trial smooth field
  obtain ⟨Pt, At1, At2, ht_ok, hup, hBt_diff, _, _⟩ :=
    fixed_mod_upper_bound hΩ hε hCe hHεe_cd (fun _ => rfl) (contDiff_B hU_ok).continuous.continuousOn
      D rfl rfl uH huH d hhsup_nn hY_bd hτ_pos
  have hBt_L2 : ∫ z in Ω, (B (Pt, At1, At2) z - B U_star z) ^ 2 ≤ 4 * τ / (ε * c_a) := by
    have hmin_t := hmin_e (Pt, At1, At2) ht_ok
    have hup' : energy Ω k a_ext s q H (Pt, At1, At2) +
        ε / 2 * ∫ z in Ω, a_ext z * (B (Pt, At1, At2) z - B U_star z) ^ 2 ≤
        C_const + Real.pi * ‖Y‖ ^ 2 + τ := hup
    have hmag_le : (ε / 2) * ∫ z in Ω, a_ext z * (B (Pt, At1, At2) z - B U_star z) ^ 2 ≤ 2 * τ := by
      linarith only [hup', hlow', hmin_t]
    have ha_lo : c_a * ∫ z in Ω, (B (Pt, At1, At2) z - B U_star z) ^ 2 ≤
        ∫ z in Ω, a_ext z * (B (Pt, At1, At2) z - B U_star z) ^ 2 := by
      have hi1 : IntegrableOn (fun z => (B (Pt, At1, At2) z - B U_star z) ^ 2) Ω volume :=
        (((contDiff_B ht_ok).continuous.sub (contDiff_B hU_ok).continuous).pow 2).continuousOn.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
      have hi2 : IntegrableOn (fun z => a_ext z * (B (Pt, At1, At2) z - B U_star z) ^ 2) Ω volume :=
        (hae_cd.continuous.mul (((contDiff_B ht_ok).continuous.sub (contDiff_B hU_ok).continuous).pow 2)).continuousOn.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hi1.const_mul c_a) hi2 hΩ.1.measurableSet fun z hz => by
        rw [hae_eq z (subset_closure hz)]; exact mul_le_mul_of_nonneg_right (ha_min (subset_closure hz)) (sq_nonneg _)
    have hmul : (ε * c_a / 2) * ∫ z in Ω, (B (Pt, At1, At2) z - B U_star z) ^ 2 ≤ 2 * τ := by
      linarith only [mul_le_mul_of_nonneg_left ha_lo (by positivity : 0 ≤ ε / 2), hmag_le]
    rw [le_div_iff₀ (mul_pos hε hca_pos)]; linarith only [hmul]
  have hY_L2 : IntegrableOn (fun z => (comp0 Y.1 z - (a z * B U_star z - H z)) ^ 2) Ω volume ∧
      ∫ z in Ω, (comp0 Y.1 z - (a z * B U_star z - H z)) ^ 2 ≤ δ_L2 := by
    have hχ_lo : ∀ z ∈ Ω, ((1 + ε) * M_a)⁻¹ ≤ D.χ z := fun z hz => by
      change ((1 + ε) * M_a)⁻¹ ≤ ((1 + ε) * a_ext z)⁻¹
      rw [hae_eq z (subset_closure hz)]
      exact inv_anti₀ (mul_pos (by linarith only [hε]) (ha_pos z (subset_closure hz)))
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMa0 z (subset_closure hz) : |a z| ≤ Ma0).trans (le_max_left _ _))) (by linarith only [hε]))
    have hpt : ∀ z ∈ Ω, (comp0 Y.1 z - (a z * B U_star z - H z)) ^ 2 ≤
        ((1 + ε) * M_a) ^ 2 * (2 * (B (Pt, At1, At2) z - D.χ z * (comp0 Y.1 z + Hε_e z)) ^ 2 +
          2 * (B (Pt, At1, At2) z - B U_star z) ^ 2) := fun z hz => by
      have haz : a z ≠ 0 := (ha_pos z (subset_closure hz)).ne'
      have h1e : 1 + ε ≠ 0 := by linarith only [hε]
      have hid : D.χ z * (comp0 Y.1 z + Hε_e z) - B U_star z = D.χ z * (comp0 Y.1 z - (a z * B U_star z - H z)) := by
        dsimp only [Hε_e]
        have hχz : D.χ z = ((1 + ε) * a z)⁻¹ := by
          change ((1 + ε) * a_ext z)⁻¹ = _; rw [hae_eq z (subset_closure hz)]
        rw [hae_eq z (subset_closure hz), hχz]; field_simp [h1e, haz]; ring
      have hsq1 : (D.χ z * (comp0 Y.1 z + Hε_e z) - B U_star z) ^ 2 ≤
          2 * (B (Pt, At1, At2) z - D.χ z * (comp0 Y.1 z + Hε_e z)) ^ 2 +
          2 * (B (Pt, At1, At2) z - B U_star z) ^ 2 := by
        nlinarith only [sq_nonneg ((B (Pt, At1, At2) z - D.χ z * (comp0 Y.1 z + Hε_e z)) + (B (Pt, At1, At2) z - B U_star z))]
      have hχ2 : ((1 + ε) * M_a)⁻¹ ^ 2 ≤ D.χ z ^ 2 := by
        have hlo := hχ_lo z hz
        nlinarith only [hlo, (by positivity : 0 ≤ ((1 + ε) * M_a)⁻¹)]
      have hfac : ((1 + ε) * M_a) ^ 2 * ((1 + ε) * M_a)⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (mul_pos (by linarith only [hε]) hMa_pos).ne', one_pow]
      calc (comp0 Y.1 z - (a z * B U_star z - H z)) ^ 2
          = ((1 + ε) * M_a) ^ 2 * (((1 + ε) * M_a)⁻¹ ^ 2 * (comp0 Y.1 z - (a z * B U_star z - H z)) ^ 2) := by
            rw [← mul_assoc, hfac, one_mul]
        _ ≤ ((1 + ε) * M_a) ^ 2 * (D.χ z ^ 2 * (comp0 Y.1 z - (a z * B U_star z - H z)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hχ2 (sq_nonneg _)) (by positivity)
        _ = ((1 + ε) * M_a) ^ 2 * (D.χ z * (comp0 Y.1 z + Hε_e z) - B U_star z) ^ 2 := by
            rw [hid]; rw [mul_pow (D.χ z)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq1 (by positivity)
    have hac_Ω : volume.restrict Ω ≪ μχ D := Measure.AbsolutelyContinuous.mk fun s hs h0 => by
      unfold μχ at h0
      have hm : Measurable (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z)) :=
        (D.hχ_cd.continuous.measurable.const_mul (2 * Real.pi)⁻¹).ennreal_ofReal
      rw [withDensity_apply _ hs, lintegral_eq_zero_iff hm] at h0
      have ha := ae_iff.mp h0
      rw [Measure.restrict_restrict hs, Measure.restrict_apply' (hs.inter hΩ.1.measurableSet)] at ha
      rw [Measure.restrict_apply hs]
      refine measure_mono_null (fun z hz => by
        refine ⟨?_, hz⟩
        change ¬ (ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) = 0)
        exact (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (D.hχ_pos z (subset_closure hz.2)))).ne') ha
    have hY0_l2 : MemLp (comp0 Y.1) 2 (volume.restrict Ω) := by
      have h1 := memLp_comp0 Y.1
      have hi : Integrable (fun z => comp0 Y.1 z ^ 2) (μχ D) := h1.integrable_sq
      have h2 := (integrable_withDensity_iff_integrable_smul₀'
        (ENNReal.measurable_ofReal.comp (measurable_const.mul D.hχ_cd.continuous.measurable)).aemeasurable
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
      have h3 : Integrable (fun z => comp0 Y.1 z ^ 2) (volume.restrict Ω) := by
        refine (h2.const_mul (2 * Real.pi * ((1 + ε) * M_a))).mono' ?_ ?_
        · exact (h1.aestronglyMeasurable.mono_ac hac_Ω).pow 2
        · exact (ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
            have hlo := hχ_lo z hz
            have hnn : 0 ≤ D.χ z := (D.hχ_pos z (subset_closure hz)).le
            simp only [Function.comp_apply, Pi.mul_apply, smul_eq_mul]
            rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hnn),
                Real.norm_of_nonneg (sq_nonneg _)]
            have hfac : 2 * Real.pi * ((1 + ε) * M_a) * ((2 * Real.pi)⁻¹ * ((1 + ε) * M_a)⁻¹) = 1 := by
              field_simp [Real.pi_ne_zero, (mul_pos (by linarith only [hε]) hMa_pos).ne']
            calc comp0 Y.1 z ^ 2
                = 2 * Real.pi * ((1 + ε) * M_a) * ((2 * Real.pi)⁻¹ * ((1 + ε) * M_a)⁻¹ * comp0 Y.1 z ^ 2) := by
                  rw [← mul_assoc, hfac, one_mul]
              _ ≤ 2 * Real.pi * ((1 + ε) * M_a) * ((2 * Real.pi)⁻¹ * D.χ z * comp0 Y.1 z ^ 2) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hlo (by positivity)) (sq_nonneg _)) (by positivity)
              _ = _ := by ring
      exact memLp_two_iff_integrable_sq (h1.aestronglyMeasurable.mono_ac hac_Ω) |>.mpr h3
    have hi_L : IntegrableOn (fun z => (comp0 Y.1 z - (a z * B U_star z - H z)) ^ 2) Ω volume := by
      have : IsFiniteMeasure (volume.restrict Ω) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top⟩
      have hc : Continuous (fun z => a z * B U_star z - H z) :=
        (hC.2.1.continuous.mul (contDiff_B hU_ok).continuous).sub hC.2.2.2.2.1.continuous
      obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.continuousOn
      exact (hY0_l2.sub (MemLp.of_bound hc.aestronglyMeasurable (max M 0)
        ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _)))).integrable_sq
    have hi_t1 : IntegrableOn (fun z => (B (Pt, At1, At2) z - D.χ z * (comp0 Y.1 z + Hε_e z)) ^ 2) Ω volume := by
      have : IsFiniteMeasure (volume.restrict Ω) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top⟩
      have hB_l2 : MemLp (B (Pt, At1, At2)) 2 (volume.restrict Ω) := by
        obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (contDiff_B ht_ok).continuous.continuousOn
        exact MemLp.of_bound (contDiff_B ht_ok).continuous.aestronglyMeasurable (max M 0)
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _))
      have hH_l2 : MemLp Hε_e 2 (volume.restrict Ω) := by
        obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hHεe_cd.continuous.continuousOn
        exact MemLp.of_bound hHεe_cd.continuous.aestronglyMeasurable (max M 0)
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _))
      have hχ_bd : ∀ z ∈ Ω, ‖D.χ z‖ ≤ ((1 + ε) * c_a)⁻¹ := fun z hz => by
        change ‖((1 + ε) * a_ext z)⁻¹‖ ≤ _
        rw [hae_eq z (subset_closure hz), Real.norm_of_nonneg (inv_pos.mpr (mul_pos (by linarith only [hε]) (ha_pos z (subset_closure hz)))).le]
        exact inv_anti₀ (mul_pos (by linarith only [hε]) hca_pos)
          (mul_le_mul_of_nonneg_left (ha_min (subset_closure hz)) (by linarith only [hε]))
      have hprod_l2 : MemLp (fun z => D.χ z * (comp0 Y.1 z + Hε_e z)) 2 (volume.restrict Ω) :=
        ((hY0_l2.add hH_l2).norm.const_mul (((1 + ε) * c_a)⁻¹)).mono'
          (D.hχ_cd.continuous.aestronglyMeasurable.mul (hY0_l2.add hH_l2).aestronglyMeasurable)
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hχ_bd z hz) (norm_nonneg _))
      exact (hB_l2.sub hprod_l2).integrable_sq
    have hi_t2 : IntegrableOn (fun z => (B (Pt, At1, At2) z - B U_star z) ^ 2) Ω volume :=
      (((contDiff_B ht_ok).continuous.sub (contDiff_B hU_ok).continuous).pow 2).continuousOn.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
    have hmono := setIntegral_mono_on hi_L (((hi_t1.const_mul 2).add (hi_t2.const_mul 2)).const_mul (((1 + ε) * M_a) ^ 2)) hΩ.1.measurableSet hpt
    have hrew : (∫ z in Ω, ((1 + ε) * M_a) ^ 2 *
          (2 * (B (Pt, At1, At2) z - D.χ z * (comp0 Y.1 z + Hε_e z)) ^ 2 +
            2 * (B (Pt, At1, At2) z - B U_star z) ^ 2)) =
        ((1 + ε) * M_a) ^ 2 * (2 * (∫ z in Ω, (B (Pt, At1, At2) z - D.χ z * (comp0 Y.1 z + Hε_e z)) ^ 2) +
          2 * (∫ z in Ω, (B (Pt, At1, At2) z - B U_star z) ^ 2)) := by
      rw [integral_const_mul]
      congr 1
      have h1 := integral_add (hi_t1.const_mul 2) (hi_t2.const_mul 2)
      rw [h1, integral_const_mul, integral_const_mul]
    change ∫ x in Ω, (comp0 Y.1 x - (a x * B U_star x - H x)) ^ 2 ≤
        ∫ x in Ω, ((1 + ε) * M_a) ^ 2 *
          (2 * (B (Pt, At1, At2) x - D.χ x * (comp0 Y.1 x + Hε_e x)) ^ 2 +
            2 * (B (Pt, At1, At2) x - B U_star x) ^ 2) at hmono
    rw [hrew] at hmono
    have hτ_le : coeff_L2 * τ ≤ δ_L2 := by
      have h1 : τ ≤ δ_L2 / coeff_L2 := min_le_right _ _
      calc coeff_L2 * τ ≤ coeff_L2 * (δ_L2 / coeff_L2) := mul_le_mul_of_nonneg_left h1 hcoef_pos.le
        _ = δ_L2 := mul_div_cancel₀ _ hcoef_pos.ne'
    have hBt_diff' : ∫ z in Ω, (B (Pt, At1, At2) z - D.χ z * (comp0 Y.1 z + Hε_e z)) ^ 2 ≤ τ := hBt_diff
    exact ⟨hi_L, by
      calc ∫ z in Ω, (comp0 Y.1 z - (a z * B U_star z - H z)) ^ 2
          ≤ ((1 + ε) * M_a) ^ 2 * (2 * τ + 2 * (4 * τ / (ε * c_a))) :=
            hmono.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hBt_diff' (by norm_num : (0 : ℝ) ≤ 2))
              (mul_le_mul_of_nonneg_left hBt_L2 (by norm_num : (0 : ℝ) ≤ 2))) (sq_nonneg _))
        _ = coeff_L2 * τ := by dsimp [coeff_L2]; ring
        _ ≤ δ_L2 := hτ_le⟩
  refine ⟨a_ext, Hε_e, h_sup, c, D, uH, d, hCe, hHεe_cd, hae_pos, hae_eq, fun _ => rfl, he_eq,
    hhsup_nn, hhsup_bd, hhsup_bd_e, ?_, ?_, hc_lt.trans_le (min_le_left _ _),
    rfl, rfl, fun z hz => by dsimp [D]; rw [hae_eq z hz], rfl, huH,
    fun V => by rw [huH V]; exact integral_congr_ae (by
      have hae_Ω : ∀ᵐ z ∂μχ D, z ∈ Ω := by
        unfold μχ; exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΩ.1.measurableSet)
      exact hae_Ω.mono fun z hz => by dsimp only; rw [hHεe_eq z (subset_closure hz)]),
    hopt, hsingle, hpair, hact, hY_bd,
    fun hnn => hY_cap fun z hz => by rw [hHεe_eq z hz]; exact hnn z hz,
    by rw [he_eq] at hlow'; linarith only [hlow', hC_nn, (min_le_left 1 (δ_L2 / coeff_L2) : τ ≤ 1)],
    hY_L2.1, hY_L2.2⟩
  · intro h_val M_aB hHv haB
    refine csSup_le hSH_ne ?_; rintro _ ⟨z, hz, rfl⟩
    dsimp only; rw [hHεe_eq z hz]; dsimp [Hε]; rw [hHv z hz, mul_assoc]
    calc |h_val + ε * (a z * B U_star z)| ≤ |h_val| + |ε * (a z * B U_star z)| := abs_add_le _ _
      _ = |h_val| + ε * |a z * B U_star z| := by rw [abs_mul, abs_of_pos hε]
      _ ≤ |h_val| + ε * M_aB := by linarith only [mul_le_mul_of_nonneg_left (haB z hz) hε.le]
  · intro M_H hMH M_aB haB
    refine csSup_le hSH_ne ?_; rintro _ ⟨z, hz, rfl⟩
    dsimp only; rw [hHεe_eq z hz]; dsimp [Hε]; rw [mul_assoc]
    calc |H z + ε * (a z * B U_star z)| ≤ |H z| + |ε * (a z * B U_star z)| := abs_add_le _ _
      _ = |H z| + ε * |a z * B U_star z| := by rw [abs_mul, abs_of_pos hε]
      _ ≤ M_H + ε * M_aB := add_le_add (hMH z hz) (mul_le_mul_of_nonneg_left (haB z hz) hε.le)

theorem mk2_mb2_bundle {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {k a s q H : ℂ → ℝ} (hC : CoeffsOk Ω k a s q H)
    {U_star : Field} (hU_ok : okS U_star)
    (hmin : ∀ U : Field, okS U → energy Ω k a s q H U_star ≤ energy Ω k a s q H U)
    {ε : ℝ} (hε : 0 < ε) {η_P δ_L2 : ℝ} (hηP : 0 < η_P) (hδL2 : 0 < δ_L2) :
    let Hε : ℂ → ℝ := fun z => H z + ε * a z * B U_star z
    ∃ (hε_sup : ℝ) (c : ℂ) (D : WeightData Ω) (uH : XSub hΩ D) (d : Fin D.N → ℤ),
      0 ≤ hε_sup ∧
      (∀ z ∈ closure Ω, |Hε z| ≤ hε_sup) ∧
      (∀ h_val M_aB : ℝ, (∀ z ∈ closure Ω, H z = h_val) →
        (∀ z ∈ closure Ω, |a z * B U_star z| ≤ M_aB) →
        hε_sup ≤ |h_val| + ε * M_aB) ∧
      (∀ M_H : ℝ, (∀ z ∈ closure Ω, |H z| ≤ M_H) →
        ∀ M_aB : ℝ, (∀ z ∈ closure Ω, |a z * B U_star z| ≤ M_aB) →
        hε_sup ≤ M_H + ε * M_aB) ∧
      ‖c‖ < η_P ∧
      D.k = k ∧
      (∀ z ∈ closure Ω, D.χ z = ((1 + ε) * a z)⁻¹) ∧
      D.P = (fun z => U_star.1 z - c) ∧
      (∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε z * comp0 V.1 z ∂μχ D) ∧
      (∀ d' : Fin D.N → ℤ,
        ‖(∑ i, (d i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2 ≤ ‖(∑ i, (d' i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2) ∧
      (let Y : XSub hΩ D := (∑ i, (d i : ℝ) • Gvec hΩ D i) - uH
       let y : Fin D.N → ℝ := fun i => evalCLM hΩ D i Y
       (∀ i : Fin D.N, -(Gmat hΩ D i i) / 2 ≤ y i ∧ y i ≤ Gmat hΩ D i i / 2) ∧
       (∀ i j : Fin D.N, 2 * (y i - y j) + Gmat hΩ D i i + Gmat hΩ D j j - 2 * Gmat hΩ D i j ≥ 0) ∧
       (∀ i : Fin D.N, d i ≠ 0 → Gmat hΩ D i i ≤ 2 * hε_sup ∧ |y i| ≤ hε_sup) ∧
       (∀ᵐ z ∂μχ D, |comp0 Y.1 z| ≤ hε_sup) ∧
       ((∀ z ∈ closure Ω, 0 ≤ Hε z) →
         ∀ᵐ z ∂μχ D, ∀ M : ℝ, 0 ≤ M → (∀ i : Fin D.N, d i ≠ 0 → y i ≤ M) → comp0 Y.1 z ≤ M) ∧
       Real.pi * ‖Y‖ ^ 2 ≤ energy Ω k a s q H U_star + 1 ∧
       IntegrableOn (fun z => (comp0 Y.1 z - (a z * B U_star z - H z)) ^ 2) Ω volume ∧
       (∫ z in Ω, (comp0 Y.1 z - (a z * B U_star z - H z)) ^ 2) ≤ δ_L2) := by
  obtain ⟨_, _, hε_sup, c, D, uH, d, _, _, _, _, _, _, h0, h1, h2, h3, h4, h5, h6, _, h7, h8, _, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ :=
    mk2_mb2_bundle_ext hΩ hC hU_ok hmin hε hηP hδL2
  exact ⟨hε_sup, c, D, uH, d, h0, h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

/-! ### Main Theorem `MB1`: `|a B_* - H| ≤ ‖H‖_∞` everywhere on `closure Ω` -/

theorem mb1_pointwise_barrier {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {k a s q H : ℂ → ℝ} (hC : CoeffsOk Ω k a s q H)
    {U_star : Field} (hU_ok : okS U_star)
    (hmin : ∀ U : Field, okS U → energy Ω k a s q H U_star ≤ energy Ω k a s q H U)
    {M_H : ℝ} (_hMH_nn : 0 ≤ M_H) (hMH : ∀ z ∈ closure Ω, |H z| ≤ M_H) :
    ∀ z ∈ closure Ω, |a z * B U_star z - H z| ≤ M_H := by
  let g : ℂ → ℝ := fun z => a z * B U_star z - H z
  have hg_c : Continuous g := (hC.2.1.continuous.mul (contDiff_B hU_ok).continuous).sub hC.2.2.2.2.1.continuous
  obtain ⟨M_aB0, hMaB0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn
    (hC.2.1.continuous.mul (contDiff_B hU_ok).continuous).continuousOn
  let M_aB : ℝ := max M_aB0 0
  have haB_bd : ∀ z ∈ closure Ω, |a z * B U_star z| ≤ M_aB := fun z hz =>
    (show |a z * B U_star z| ≤ M_aB0 by simpa [Real.norm_eq_abs] using hMaB0 z hz).trans (le_max_left _ _)
  have hg_open : ∀ z₀ ∈ Ω, |g z₀| ≤ M_H := fun z₀ hz₀ => by
    by_contra hgt; push Not at hgt
    let δ : ℝ := (|g z₀| - M_H) / 3
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith only [hgt]
    obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.isOpen_iff.mp hΩ.1 z₀ hz₀
    obtain ⟨ρ₂, hρ₂, hρ₂_c⟩ := Metric.continuousAt_iff.mp hg_c.continuousAt δ hδ_pos
    let ρ : ℝ := min ρ₁ ρ₂
    have hρ_pos : 0 < ρ := lt_min hρ₁ hρ₂
    have hball_sub : Metric.ball z₀ ρ ⊆ Ω := (Metric.ball_subset_ball (min_le_left _ _)).trans hρ₁_sub
    have hvol_pos : 0 < (volume (Metric.ball z₀ ρ)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume z₀ hρ_pos).ne' measure_ball_lt_top.ne
    let ε : ℝ := δ / (M_aB + 1)
    have hε_pos : 0 < ε := by positivity
    let δ_L2 : ℝ := (volume (Metric.ball z₀ ρ)).toReal * δ ^ 2 / 2
    have hδL2_pos : 0 < δ_L2 := by positivity
    obtain ⟨hε_sup, _, D, uH, d, _, _, _, hhsup_le, _, _, _, _, _, _, _, _, _, hY_bd, _, _, hi_Ω, hY_L2⟩ :=
      mk2_mb2_bundle hΩ hC hU_ok hmin hε_pos one_pos hδL2_pos
    have hhε_lt : hε_sup ≤ M_H + δ := by
      have h1 := hhsup_le M_H hMH M_aB haB_bd
      have h2 : ε * M_aB ≤ δ := by
        calc ε * M_aB ≤ ε * (M_aB + 1) := mul_le_mul_of_nonneg_left (by linarith only []) hε_pos.le
          _ = δ := div_mul_cancel₀ _ (by positivity)
      linarith only [h1, h2]
    let Y : XSub hΩ D := (∑ i, (d i : ℝ) • Gvec hΩ D i) - uH
    have hac : volume.restrict Ω ≪ μχ D := Measure.AbsolutelyContinuous.mk fun s hs h0 => by
      unfold μχ at h0
      rw [withDensity_apply _ hs, lintegral_eq_zero_iff (D.hχ_cd.continuous.measurable.const_mul _ |>.ennreal_ofReal)] at h0
      have ha := ae_iff.mp h0
      rw [Measure.restrict_restrict hs, Measure.restrict_apply' (hs.inter hΩ.1.measurableSet)] at ha
      rw [Measure.restrict_apply hs]
      refine measure_mono_null (fun z hz => by
        refine ⟨?_, hz⟩
        change ¬ (ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) = 0)
        exact (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (D.hχ_pos z (subset_closure hz.2)))).ne') ha
    have hae_ball : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ ρ)), |comp0 Y.1 z| ≤ hε_sup :=
      (Measure.restrict_mono hball_sub le_rfl).absolutelyContinuous.ae_le (hac.ae_le hY_bd)
    have hex_pt : ∃ z ∈ Metric.ball z₀ ρ, |comp0 Y.1 z| ≤ hε_sup ∧ |comp0 Y.1 z - g z| ≤ δ := by
      by_contra hno; push Not at hno
      have hae_gt : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ ρ)), δ ^ 2 ≤ (comp0 Y.1 z - g z) ^ 2 :=
        ((ae_restrict_mem Metric.isOpen_ball.measurableSet).and hae_ball).mono fun z ⟨hzb, hzbd⟩ => by
          have h := hno z hzb hzbd
          calc δ ^ 2 ≤ |comp0 Y.1 z - g z| ^ 2 := by nlinarith only [h, hδ_pos]
            _ = (comp0 Y.1 z - g z) ^ 2 := sq_abs _
      have hlo : (volume (Metric.ball z₀ ρ)).toReal * δ ^ 2 ≤ ∫ z in Metric.ball z₀ ρ, (comp0 Y.1 z - g z) ^ 2 := by
        calc (volume (Metric.ball z₀ ρ)).toReal * δ ^ 2
            = ∫ _z in Metric.ball z₀ ρ, δ ^ 2 := by rw [setIntegral_const, smul_eq_mul]; rfl
          _ ≤ ∫ z in Metric.ball z₀ ρ, (comp0 Y.1 z - g z) ^ 2 :=
              integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) (hi_Ω.mono_set hball_sub) hae_gt
      have hle_Ω : ∫ z in Metric.ball z₀ ρ, (comp0 Y.1 z - g z) ^ 2 ≤ ∫ z in Ω, (comp0 Y.1 z - g z) ^ 2 :=
        setIntegral_mono_set hi_Ω (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hball_sub)
      have hlt_val : δ_L2 < (volume (Metric.ball z₀ ρ)).toReal * δ ^ 2 := by
        dsimp [δ_L2]; linarith only [mul_pos hvol_pos (sq_pos_of_pos hδ_pos)]
      linarith only [hlo, hle_Ω, hY_L2, hlt_val]
    obtain ⟨z, hzb, hz_bd, hz_diff⟩ := hex_pt
    have hgc : |g z - g z₀| < δ := by
      simpa [Real.dist_eq] using hρ₂_c (lt_of_lt_of_le (Metric.mem_ball.mp hzb) (min_le_right _ _))
    have htri : |g z₀| ≤ |g z - g z₀| + |comp0 Y.1 z - g z| + |comp0 Y.1 z| := by
      have h1 : g z₀ = (g z₀ - g z) + (g z - comp0 Y.1 z) + comp0 Y.1 z := by ring
      calc |g z₀| = |(g z₀ - g z) + (g z - comp0 Y.1 z) + comp0 Y.1 z| := by rw [← h1]
        _ ≤ |(g z₀ - g z) + (g z - comp0 Y.1 z)| + |comp0 Y.1 z| := abs_add_le _ _
        _ ≤ |g z₀ - g z| + |g z - comp0 Y.1 z| + |comp0 Y.1 z| := by linarith only [abs_add_le (g z₀ - g z) (g z - comp0 Y.1 z)]
        _ = |g z - g z₀| + |comp0 Y.1 z - g z| + |comp0 Y.1 z| := by
            rw [abs_sub_comm (g z₀) (g z), abs_sub_comm (g z) (comp0 Y.1 z)]
    dsimp [δ] at htri hhε_lt hgc hz_diff; linarith only [htri, hhε_lt, hgc, hz_diff, hz_bd]
  exact closure_minimal (s := Ω) (fun z hz => hg_open z hz) (isClosed_le hg_c.abs continuous_const)

end IntProj
end GeoFreeBdy

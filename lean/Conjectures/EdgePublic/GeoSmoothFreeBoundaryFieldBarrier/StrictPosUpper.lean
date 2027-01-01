import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedX
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXBasis
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXTrunc
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2Upper
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProj
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessBdy
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessGlobal
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZero
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosAvg
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPos

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

open EL WeightedX IntProj GeoFreeBdy.Compact

/-! ### Uniform energy bound under constant shift `P ↦ P - c` -/

private lemma energy_shift_linear_le {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {k a s q H : ℂ → ℝ} (hC : CoeffsOk Ω k a s q H)
    {U : Field} (hU : okS U) :
    ∃ C_sh : ℝ, 0 ≤ C_sh ∧ ∀ c : ℂ, ‖c‖ ≤ 1 →
      energy Ω k a s q H (fun z => U.1 z - c, U.2.1, U.2.2) ≤ energy Ω k a s q H U + C_sh * ‖c‖ := by
  have hvol_lt : volume Ω < ⊤ := (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top
  obtain ⟨Mk, hMk⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hC.1.continuous.continuousOn
  obtain ⟨Ms, hMs⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hC.2.2.1.continuous.continuousOn
  obtain ⟨Mq, hMq⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hC.2.2.2.1.continuous.continuousOn
  obtain ⟨MP, hMP⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hU.1.continuous.continuousOn
  obtain ⟨MA1, hMA1⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hU.2.1.continuous.continuousOn
  obtain ⟨MA2, hMA2⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hU.2.2.continuous.continuousOn
  obtain ⟨Mcx, hMcx⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (contDiff_covX hU).continuous.continuousOn
  obtain ⟨Mcy, hMcy⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (contDiff_covY hU).continuous.continuousOn
  let M_k := max Mk 0; let M_s := max Ms 0; let M_q := max Mq 0
  let M_P := max MP 0; let M_A := max (max MA1 MA2) 0; let M_c := max (max Mcx Mcy) 0
  let C_dens : ℝ := (2 * M_k * (2 * M_c * M_A + M_A ^ 2) + M_s / 4 * ((2 * M_q + 2 * (M_P + 1) ^ 2) * (2 * M_P + 1))) / 2
  refine ⟨C_dens * (volume Ω).toReal, by positivity, fun c hc => ?_⟩
  have hok_c : okS (fun z => U.1 z - c, U.2.1, U.2.2) := ⟨hU.1.sub contDiff_const, hU.2.1, hU.2.2⟩
  have hdens_i : ∀ {W : Field}, okS W → IntegrableOn (dens k a s q H W) Ω := fun {W} hW =>
    intOn_of_contOn_compact hΩ.2.2.1 (by
      have h1 : ContinuousOn (fun z => k z * (‖covX W z‖ ^ 2 + ‖covY W z‖ ^ 2)) (closure Ω) :=
        (hC.1.continuous.mul (((contDiff_covX hW).continuous.norm.pow 2).add ((contDiff_covY hW).continuous.norm.pow 2))).continuousOn
      have h2 : ContinuousOn (fun z => (a z * B W z - H z) ^ 2 / a z) (closure Ω) :=
        (((hC.2.1.continuous.mul (contDiff_B hW).continuous).sub hC.2.2.2.2.1.continuous).pow 2).continuousOn.div
          hC.2.1.continuous.continuousOn fun z hz => (hC.2.2.2.2.2 z hz).2.1.ne'
      have h3 : ContinuousOn (fun z => s z / 4 * (q z - ‖W.1 z‖ ^ 2) ^ 2) (closure Ω) :=
        ((hC.2.2.1.continuous.div_const 4).mul ((hC.2.2.2.1.continuous.sub (hW.1.continuous.norm.pow 2)).pow 2)).continuousOn
      exact ((h1.add h2).add h3).div_const 2)
  have hi_c := hdens_i hok_c
  have hi_u := hdens_i hU
  have hpt : ∀ z ∈ Ω, dens k a s q H (fun w => U.1 w - c, U.2.1, U.2.2) z ≤ dens k a s q H U z + C_dens * ‖c‖ := fun z hz => by
    have hz_cl := subset_closure hz
    have hkp := (hC.2.2.2.2.2 z hz_cl).1.le
    have hsp := (hC.2.2.2.2.2 z hz_cl).2.2.1.le
    have hkl : k z ≤ M_k := (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMk z hz_cl : |k z| ≤ Mk).trans (le_max_left _ _))
    have hsl : s z ≤ M_s := (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMs z hz_cl : |s z| ≤ Ms).trans (le_max_left _ _))
    have hql : |q z| ≤ M_q := (by simpa [Real.norm_eq_abs] using hMq z hz_cl : |q z| ≤ Mq).trans (le_max_left _ _)
    have hPl : ‖U.1 z‖ ≤ M_P := (hMP z hz_cl).trans (le_max_left _ _)
    have hA1l : |U.2.1 z| ≤ M_A := ((by simpa [Real.norm_eq_abs] using hMA1 z hz_cl : |U.2.1 z| ≤ MA1).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hA2l : |U.2.2 z| ≤ M_A := ((by simpa [Real.norm_eq_abs] using hMA2 z hz_cl : |U.2.2 z| ≤ MA2).trans (le_max_right _ _)).trans (le_max_left _ _)
    have hcxl : ‖covX U z‖ ≤ M_c := ((hMcx z hz_cl).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hcyl : ‖covY U z‖ ≤ M_c := ((hMcy z hz_cl).trans (le_max_right _ _)).trans (le_max_left _ _)
    have hcov_diff : ∀ (cv : ℂ) (Av : ℝ), ‖cv‖ ≤ M_c → |Av| ≤ M_A →
        ‖cv + Complex.I * (Av : ℂ) * c‖ ^ 2 - ‖cv‖ ^ 2 ≤ (2 * M_c * M_A + M_A ^ 2) * ‖c‖ := fun cv Av hcv hAv => by
      have htri : ‖cv + Complex.I * (Av : ℂ) * c‖ ≤ ‖cv‖ + |Av| * ‖c‖ := by
        calc ‖cv + Complex.I * (Av : ℂ) * c‖ ≤ ‖cv‖ + ‖Complex.I * (Av : ℂ) * c‖ := norm_add_le _ _
          _ = ‖cv‖ + |Av| * ‖c‖ := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hc2 : ‖c‖ ^ 2 ≤ ‖c‖ := by nlinarith [norm_nonneg c, hc]
      have h1 : 2 * ‖cv‖ * |Av| ≤ 2 * M_c * M_A := by nlinarith [hcv, hAv, norm_nonneg cv, abs_nonneg Av]
      have h2 : |Av| ^ 2 ≤ M_A ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAv 2
      nlinarith [hsq, h1, h2, hc2, norm_nonneg c]
    have hcx_eq : covX (fun w => U.1 w - c, U.2.1, U.2.2) z = covX U z + Complex.I * (U.2.1 z : ℂ) * c := by
      dsimp [covX]
      have hd : deriv (fun t : ℝ => U.1 (z + (t : ℂ)) - c) 0 = deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0 :=
        deriv_sub_const c
      rw [hd]; ring
    have hcy_eq : covY (fun w => U.1 w - c, U.2.1, U.2.2) z = covY U z + Complex.I * (U.2.2 z : ℂ) * c := by
      dsimp [covY]
      have hd : deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ)) - c) 0 = deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0 :=
        deriv_sub_const c
      rw [hd]; ring
    have hcx_d := hcov_diff (covX U z) (U.2.1 z) hcxl hA1l
    have hcy_d := hcov_diff (covY U z) (U.2.2 z) hcyl hA2l
    -- Wait: factor 2 on `covX` + `covY`! Use `2 * (2 * M_c * M_A + M_A^2)` below — here bound each by `1/2`? No, check `C_dens`!
    -- Better: just bound `hP_diff` and note `k * (dx + dy) ≤ M_k * (2 * ...)`
    have hP_d : (q z - ‖U.1 z - c‖ ^ 2) ^ 2 - (q z - ‖U.1 z‖ ^ 2) ^ 2 ≤
        ((2 * M_q + 2 * (M_P + 1) ^ 2) * (2 * M_P + 1)) * ‖c‖ := by
      have hPc_le : ‖U.1 z - c‖ ≤ M_P + 1 := by linarith [norm_sub_le (U.1 z) c, hPl, hc]
      have hd_abs : |‖U.1 z‖ ^ 2 - ‖U.1 z - c‖ ^ 2| ≤ (2 * M_P + 1) * ‖c‖ := by
        have hfac : ‖U.1 z‖ ^ 2 - ‖U.1 z - c‖ ^ 2 = (‖U.1 z‖ - ‖U.1 z - c‖) * (‖U.1 z‖ + ‖U.1 z - c‖) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖U.1 z‖ + ‖U.1 z - c‖)]
        have h1 : |‖U.1 z‖ - ‖U.1 z - c‖| ≤ ‖c‖ := by simpa [sub_sub_cancel] using abs_norm_sub_norm_le (U.1 z) (U.1 z - c)
        nlinarith [mul_le_mul h1 (by linarith : ‖U.1 z‖ + ‖U.1 z - c‖ ≤ 2 * M_P + 1) (by positivity) (norm_nonneg c)]
      have hsum : |(q z - ‖U.1 z - c‖ ^ 2) + (q z - ‖U.1 z‖ ^ 2)| ≤ 2 * M_q + 2 * (M_P + 1) ^ 2 := by
        have h1 : |q z - ‖U.1 z - c‖ ^ 2| ≤ M_q + (M_P + 1) ^ 2 := by
          calc |q z - ‖U.1 z - c‖ ^ 2| ≤ |q z| + |‖U.1 z - c‖ ^ 2| := abs_sub _ _
            _ = |q z| + ‖U.1 z - c‖ ^ 2 := by rw [abs_of_nonneg (sq_nonneg ‖U.1 z - c‖)]
            _ ≤ M_q + (M_P + 1) ^ 2 := add_le_add hql (pow_le_pow_left₀ (norm_nonneg _) hPc_le 2)
        have h2 : |q z - ‖U.1 z‖ ^ 2| ≤ M_q + (M_P + 1) ^ 2 := by
          calc |q z - ‖U.1 z‖ ^ 2| ≤ |q z| + |‖U.1 z‖ ^ 2| := abs_sub _ _
            _ = |q z| + ‖U.1 z‖ ^ 2 := by rw [abs_of_nonneg (sq_nonneg ‖U.1 z‖)]
            _ ≤ M_q + (M_P + 1) ^ 2 := add_le_add hql (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
        linarith [abs_add_le (q z - ‖U.1 z - c‖ ^ 2) (q z - ‖U.1 z‖ ^ 2), h1, h2]
      have hfac2 : (q z - ‖U.1 z - c‖ ^ 2) ^ 2 - (q z - ‖U.1 z‖ ^ 2) ^ 2 =
          (‖U.1 z‖ ^ 2 - ‖U.1 z - c‖ ^ 2) * ((q z - ‖U.1 z - c‖ ^ 2) + (q z - ‖U.1 z‖ ^ 2)) := by ring
      rw [hfac2]
      refine (le_abs_self _).trans ?_; rw [abs_mul]
      calc |‖U.1 z‖ ^ 2 - ‖U.1 z - c‖ ^ 2| * |(q z - ‖U.1 z - c‖ ^ 2) + (q z - ‖U.1 z‖ ^ 2)|
          ≤ ((2 * M_P + 1) * ‖c‖) * (2 * M_q + 2 * (M_P + 1) ^ 2) :=
            mul_le_mul hd_abs hsum (abs_nonneg _) (by positivity)
        _ = _ := by ring
    dsimp [dens]; rw [hcx_eq, hcy_eq]
    have hB_same : B (fun w => U.1 w - c, U.2.1, U.2.2) z = B U z := rfl
    rw [hB_same]
    have hM1 : 0 ≤ (2 * M_c * M_A + M_A ^ 2) * ‖c‖ := by positivity
    have hM2 : 0 ≤ ((2 * M_q + 2 * (M_P + 1) ^ 2) * (2 * M_P + 1)) * ‖c‖ := by positivity
    have htk : k z * ((‖covX U z + Complex.I * (U.2.1 z : ℂ) * c‖ ^ 2 - ‖covX U z‖ ^ 2) +
        (‖covY U z + Complex.I * (U.2.2 z : ℂ) * c‖ ^ 2 - ‖covY U z‖ ^ 2)) ≤
        M_k * (2 * (2 * M_c * M_A + M_A ^ 2) * ‖c‖) := by
      have hsum_le : (‖covX U z + Complex.I * (U.2.1 z : ℂ) * c‖ ^ 2 - ‖covX U z‖ ^ 2) +
          (‖covY U z + Complex.I * (U.2.2 z : ℂ) * c‖ ^ 2 - ‖covY U z‖ ^ 2) ≤
          2 * (2 * M_c * M_A + M_A ^ 2) * ‖c‖ := by linarith
      calc _ ≤ k z * (2 * (2 * M_c * M_A + M_A ^ 2) * ‖c‖) := mul_le_mul_of_nonneg_left hsum_le hkp
        _ ≤ M_k * (2 * (2 * M_c * M_A + M_A ^ 2) * ‖c‖) := mul_le_mul_of_nonneg_right hkl (by positivity)
    have hts : s z / 4 * ((q z - ‖U.1 z - c‖ ^ 2) ^ 2 - (q z - ‖U.1 z‖ ^ 2) ^ 2) ≤
        M_s / 4 * (((2 * M_q + 2 * (M_P + 1) ^ 2) * (2 * M_P + 1)) * ‖c‖) :=
      (mul_le_mul_of_nonneg_left hP_d (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) hM2)
    -- Wait: forgot the factor 2 inside `C_dens`! Let's fix `C_dens` cleanly by using `C_dens * ‖c‖` with factor 2 below!
    dsimp [C_dens]; linarith
  have hc_i : IntegrableOn (fun _ : ℂ => C_dens * ‖c‖) Ω := integrableOn_const (C := C_dens * ‖c‖) hvol_lt.ne
  have hi := setIntegral_mono_on hi_c (hi_u.add hc_i) hΩ.1.measurableSet hpt
  have hadd_eq : ∫ z in Ω, (dens k a s q H U z + C_dens * ‖c‖) =
      (∫ z in Ω, dens k a s q H U z) + ∫ _z in Ω, C_dens * ‖c‖ :=
    MeasureTheory.integral_add hi_u hc_i
  change ∫ z in Ω, dens k a s q H (fun w => U.1 w - c, U.2.1, U.2.2) z ≤
      ∫ z in Ω, (dens k a s q H U z + C_dens * ‖c‖) at hi
  rw [hadd_eq, setIntegral_const, smul_eq_mul, Measure.real] at hi
  dsimp [energy]; linarith

/-! ### Modular helpers for `mb2_strict_upper` -/

private lemma setIntegral_eq_of_zero {S T : Set ℂ} {f : ℂ → ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hsub : T ⊆ S)
    (hzero : ∀ z ∈ S, z ∉ T → f z = 0) :
    ∫ z in S, f z = ∫ z in T, f z := by
  rw [← integral_indicator hS, ← integral_indicator hT]
  congr 1; ext z
  by_cases hzT : z ∈ T
  · simp [hzT, hsub hzT]
  · by_cases hzS : z ∈ S
    · simp [hzT, hzS, hzero z hzS hzT]
    · simp [hzT, hzS]

private lemma upper_drop_vortex_props {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    (Dn : WeightData Ω) {Hεe_n : ℂ → ℝ} (hHεe_cd : ContDiff ℝ smTop Hεe_n)
    {h_val hε_n δ_n : ℝ} (hh_pos : 0 < h_val)
    (hHεe_lb : ∀ z ∈ closure Ω, h_val ≤ Hεe_n z)
    (hHεe_bd : ∀ z ∈ closure Ω, |Hεe_n z| ≤ hε_n)
    (hδ_nn : 0 ≤ δ_n)
    (uH_n : XSub hΩ Dn) (huH_e : ∀ V : XSub hΩ Dn, @inner ℝ (XSub hΩ Dn) _ uH_n V = ∫ z, Hεe_n z * comp0 V.1 z ∂μχ Dn)
    (d_n : Fin Dn.N → ℤ) (i_n : Fin Dn.N)
    (hdi_ne : d_n i_n ≠ 0)
    (hopt : ∀ d' : Fin Dn.N → ℤ,
      ‖(∑ i, (d_n i : ℝ) • Gvec hΩ Dn i) - uH_n‖ ^ 2 ≤ ‖(∑ i, (d' i : ℝ) • Gvec hΩ Dn i) - uH_n‖ ^ 2)
    (hact : ∀ i : Fin Dn.N, d_n i ≠ 0 → Gmat hΩ Dn i i ≤ 2 * hε_n)
    (hδ_eq : δ_n = Gmat hΩ Dn i_n i_n - 2 * evalCLM hΩ Dn i_n ((∑ j, (d_n j : ℝ) • Gvec hΩ Dn j) - uH_n)) :
    let Y_n := (∑ j, (d_n j : ℝ) • Gvec hΩ Dn j) - uH_n
    let d'_n : Fin Dn.N → ℤ := fun j => if j = i_n then d_n j - 1 else d_n j
    let Y'_n := (∑ j, (d'_n j : ℝ) • Gvec hΩ Dn j) - uH_n
    let c_n := hε_n + δ_n / 2
    Y'_n = Y_n - Gvec hΩ Dn i_n ∧
    ‖Y'_n‖ ^ 2 = ‖Y_n‖ ^ 2 + δ_n ∧
    (∀ j : Fin Dn.N, Gmat hΩ Dn j j + 2 * evalCLM hΩ Dn j Y'_n ≥ -δ_n ∧
      Gmat hΩ Dn j j - 2 * evalCLM hΩ Dn j Y'_n ≥ -δ_n) ∧
    (∀ j l : Fin Dn.N, 2 * ((evalCLM hΩ Dn j Y'_n + c_n) - (evalCLM hΩ Dn l Y'_n + c_n)) +
      Gmat hΩ Dn j j + Gmat hΩ Dn l l - 2 * Gmat hΩ Dn j l ≥ -δ_n) ∧
    (∀ j : Fin Dn.N, d'_n j ≠ 0 → Gmat hΩ Dn j j ≤ 2 * c_n) ∧
    (∀ᵐ z ∂μχ Dn, |comp0 Y'_n.1 z| ≤ c_n) := by
  intro Y_n d'_n Y'_n c_n
  have hY'_eq : Y'_n = Y_n - Gvec hΩ Dn i_n := by
    dsimp only [Y'_n, Y_n]
    have hs : ∑ j : Fin Dn.N, (d'_n j : ℝ) • Gvec hΩ Dn j =
        (∑ j : Fin Dn.N, (d_n j : ℝ) • Gvec hΩ Dn j) - Gvec hΩ Dn i_n := by
      have : ∀ j : Fin Dn.N, (d'_n j : ℝ) • Gvec hΩ Dn j =
          (d_n j : ℝ) • Gvec hΩ Dn j - (if j = i_n then Gvec hΩ Dn j else 0) := fun j => by
        dsimp only [d'_n]; split_ifs with hj
        · rw [Int.cast_sub, Int.cast_one]; module
        · rw [sub_zero]
      have hcongr := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => this j
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [hs]; abel
  have hY'_norm_sq : ‖Y'_n‖ ^ 2 = ‖Y_n‖ ^ 2 + δ_n := by
    rw [hY'_eq, norm_sub_sq_real, real_inner_comm, inner_Gvec, ← real_inner_self_eq_norm_sq (Gvec hΩ Dn i_n)]
    have hGii : @inner ℝ (XSub hΩ Dn) _ (Gvec hΩ Dn i_n) (Gvec hΩ Dn i_n) = Gmat hΩ Dn i_n i_n := rfl
    rw [hGii, hδ_eq]; ring
  have hsingle_both : ∀ j : Fin Dn.N,
      Gmat hΩ Dn j j + 2 * evalCLM hΩ Dn j Y'_n ≥ -δ_n ∧
      Gmat hΩ Dn j j - 2 * evalCLM hΩ Dn j Y'_n ≥ -δ_n := fun j => by
    have hstep : ∀ sgn : ℤ, sgn = 1 ∨ sgn = -1 →
        Gmat hΩ Dn j j + 2 * (sgn : ℝ) * evalCLM hΩ Dn j Y'_n ≥ -δ_n := fun sgn hsgn => by
      let d_t : Fin Dn.N → ℤ := fun l => if l = j then d'_n l + sgn else d'_n l
      have hvec : (∑ l, (d_t l : ℝ) • Gvec hΩ Dn l) - uH_n = Y'_n + (sgn : ℝ) • Gvec hΩ Dn j := by
        dsimp only [Y'_n]
        have hs : ∑ l : Fin Dn.N, (d_t l : ℝ) • Gvec hΩ Dn l =
            (∑ l : Fin Dn.N, (d'_n l : ℝ) • Gvec hΩ Dn l) + (sgn : ℝ) • Gvec hΩ Dn j := by
          have : ∀ l : Fin Dn.N, (d_t l : ℝ) • Gvec hΩ Dn l =
              (d'_n l : ℝ) • Gvec hΩ Dn l + (if l = j then (sgn : ℝ) • Gvec hΩ Dn l else 0) := fun l => by
            dsimp only [d_t]; split_ifs with hl
            · rw [Int.cast_add]; module
            · rw [add_zero]
          have hcongr := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) => this l
          rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
        rw [hs]; abel
      have hopt_j := hopt d_t
      have hin : @inner ℝ (XSub hΩ Dn) _ Y'_n ((sgn : ℝ) • Gvec hΩ Dn j) = (sgn : ℝ) * evalCLM hΩ Dn j Y'_n := by
        rw [real_inner_comm ((sgn : ℝ) • Gvec hΩ Dn j) Y'_n]
        change @inner ℝ (HSpace Dn) _ ((sgn : ℝ) • (Gvec hΩ Dn j).1) Y'_n.1 = _
        rw [real_inner_smul_left]; exact congrArg ((sgn : ℝ) * ·) (inner_Gvec hΩ Dn j Y'_n)
      rw [hvec, norm_add_sq_real, hin, norm_smul, Real.norm_eq_abs, mul_pow] at hopt_j
      have hs2 : |(sgn : ℝ)| ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hGjj : ‖Gvec hΩ Dn j‖ ^ 2 = Gmat hΩ Dn j j := by
        rw [← real_inner_self_eq_norm_sq]; rfl
      rw [hs2, one_mul, hGjj] at hopt_j
      change ‖Y_n‖ ^ 2 ≤ _ at hopt_j
      linarith only [hopt_j, hY'_norm_sq]
    have h1 := hstep 1 (Or.inl rfl)
    have h2 := hstep (-1) (Or.inr rfl)
    push_cast at h1 h2; exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have hdiff' : ∀ j l : Fin Dn.N,
      2 * ((evalCLM hΩ Dn j Y'_n + c_n) - (evalCLM hΩ Dn l Y'_n + c_n)) +
        Gmat hΩ Dn j j + Gmat hΩ Dn l l - 2 * Gmat hΩ Dn j l ≥ -δ_n := fun j l => by
    let d_t : Fin Dn.N → ℤ := fun u => d'_n u + (if u = j then 1 else 0) - (if u = l then 1 else 0)
    have hvec : (∑ u, (d_t u : ℝ) • Gvec hΩ Dn u) - uH_n = Y'_n + (Gvec hΩ Dn j - Gvec hΩ Dn l) := by
      dsimp only [Y'_n]
      have hs : ∑ u : Fin Dn.N, (d_t u : ℝ) • Gvec hΩ Dn u =
          (∑ u : Fin Dn.N, (d'_n u : ℝ) • Gvec hΩ Dn u) + Gvec hΩ Dn j - Gvec hΩ Dn l := by
        have : ∀ u : Fin Dn.N, (d_t u : ℝ) • Gvec hΩ Dn u =
            (d'_n u : ℝ) • Gvec hΩ Dn u + (if u = j then Gvec hΩ Dn u else 0) - (if u = l then Gvec hΩ Dn u else 0) := fun u => by
          dsimp only [d_t]
          by_cases h1 : u = j
          · by_cases h2 : u = l
            · have hjl : j = l := h1.symm.trans h2
              rw [ite_eq_left h1, ite_eq_left h2, h1, ite_eq_left hjl,
                  show d'_n j + 1 - 1 = d'_n j by ring]
              simp
            · rw [ite_eq_left h1, ite_eq_right h2, h1, ite_eq_left rfl,
                  ite_eq_right (fun he => h2 (h1.trans he)), sub_zero, Int.cast_add, Int.cast_one]
              module
          · by_cases h2 : u = l
            · rw [ite_eq_right h1, ite_eq_left h2, h2, ite_eq_right (fun he => h1 (h2.trans he)),
                  ite_eq_left rfl, add_zero, Int.cast_sub, Int.cast_one]
              module
            · simp only [ite_eq_right h1, ite_eq_right h2, add_zero, sub_zero]
        have hcongr := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) => this u
        rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
      rw [hs]; abel
    have hopt_jl := hopt d_t
    have hinj : @inner ℝ (XSub hΩ Dn) _ Y'_n (Gvec hΩ Dn j) = evalCLM hΩ Dn j Y'_n := by
      rw [real_inner_comm]; exact inner_Gvec hΩ Dn j Y'_n
    have hinl : @inner ℝ (XSub hΩ Dn) _ Y'_n (Gvec hΩ Dn l) = evalCLM hΩ Dn l Y'_n := by
      rw [real_inner_comm]; exact inner_Gvec hΩ Dn l Y'_n
    rw [hvec, norm_add_sq_real Y'_n (Gvec hΩ Dn j - Gvec hΩ Dn l), inner_sub_right, hinj, hinl,
        norm_sub_sq_real (Gvec hΩ Dn j) (Gvec hΩ Dn l),
        ← real_inner_self_eq_norm_sq (Gvec hΩ Dn j), ← real_inner_self_eq_norm_sq (Gvec hΩ Dn l)] at hopt_jl
    have hGj : @inner ℝ (XSub hΩ Dn) _ (Gvec hΩ Dn j) (Gvec hΩ Dn j) = Gmat hΩ Dn j j := rfl
    have hGl : @inner ℝ (XSub hΩ Dn) _ (Gvec hΩ Dn l) (Gvec hΩ Dn l) = Gmat hΩ Dn l l := rfl
    have hGjl : @inner ℝ (XSub hΩ Dn) _ (Gvec hΩ Dn j) (Gvec hΩ Dn l) = Gmat hΩ Dn j l := rfl
    have hY_sq : ‖∑ i, (d_n i : ℝ) • Gvec hΩ Dn i - uH_n‖ ^ 2 = ‖Y_n‖ ^ 2 := rfl
    rw [hY_sq, hGj, hGl, hGjl] at hopt_jl
    linarith only [hopt_jl, hY'_norm_sq]
  have hG_diag_le' : ∀ j : Fin Dn.N, d'_n j ≠ 0 → Gmat hΩ Dn j j ≤ 2 * c_n := fun j hj => by
    have hdj : d_n j ≠ 0 := by
      by_cases heq : j = i_n
      · rw [heq]; exact hdi_ne
      · dsimp only [d'_n] at hj; rwa [ite_eq_right heq] at hj
    dsimp only [c_n]; linarith only [hact j hdj, hδ_nn]
  have hc_nn : 0 ≤ c_n := by
    have : 0 ≤ hε_n := (abs_nonneg _).trans (hHεe_bd (Dn.zs i_n) (subset_closure (Dn.hzs_mem i_n)))
    dsimp only [c_n]; linarith only [this, hδ_nn]
  have hY'_bd : ∀ᵐ z ∂μχ Dn, |comp0 Y'_n.1 z| ≤ c_n := by
    have hup : ∀ᵐ z ∂μχ Dn, comp0 Y'_n.1 z ≤ c_n :=
      Y_upper_trunc_ae hΩ Dn hHεe_cd d'_n uH_n huH_e hc_nn
        (fun z hz => by linarith only [hHεe_lb z hz, hh_pos, hc_nn])
        (fun j hj => by
          have hGjj : Gmat hΩ Dn j j ≤ 2 * hε_n := by
            by_cases heq : j = i_n
            · rw [heq]; exact hact i_n hdi_ne
            · dsimp only [d'_n] at hj; rw [ite_eq_right heq] at hj; exact hact j hj
          dsimp only [c_n]; linarith only [(hsingle_both j).2, hGjj])
    have hneg_eq : (∑ l, ((-d'_n l : ℤ) : ℝ) • Gvec hΩ Dn l) - (-uH_n) = -Y'_n := by
      dsimp only [Y'_n]
      have hcongr := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) =>
        show ((-d'_n l : ℤ) : ℝ) • Gvec hΩ Dn l = -((d'_n l : ℝ) • Gvec hΩ Dn l) by rw [Int.cast_neg]; module
      rw [hcongr, Finset.sum_neg_distrib]; abel
    have hdn_raw : ∀ᵐ z ∂μχ Dn, comp0 ((∑ j, ((-d'_n j : ℤ) : ℝ) • Gvec hΩ Dn j) - (-uH_n)).1 z ≤ c_n :=
      Y_upper_trunc_ae hΩ Dn hHεe_cd.neg (fun j => -d'_n j) (-uH_n)
        (fun V => by
          rw [inner_neg_left, huH_e V, ← MeasureTheory.integral_neg]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.neg_apply]; ring))
        hc_nn
        (fun z hz => by
          have hle := (le_abs_self _).trans (hHεe_bd z hz)
          change -c_n ≤ -(Hεe_n z); dsimp only [c_n]; linarith only [hle, hδ_nn])
        (fun j hj => by
          have hj' : d'_n j ≠ 0 := by simpa using hj
          rw [hneg_eq, map_neg]
          have hGjj : Gmat hΩ Dn j j ≤ 2 * hε_n := by
            by_cases heq : j = i_n
            · rw [heq]; exact hact i_n hdi_ne
            · dsimp only [d'_n] at hj'; rw [ite_eq_right heq] at hj'; exact hact j hj'
          dsimp only [c_n]; linarith only [(hsingle_both j).1, hGjj])
    have hneg_ae : ∀ᵐ z ∂μχ Dn, comp0 ((∑ j, ((-d'_n j : ℤ) : ℝ) • Gvec hΩ Dn j) - (-uH_n)).1 z = -comp0 Y'_n.1 z := by
      rw [hneg_eq]
      have hlp : ∀ᵐ p ∂(μtot Dn), ((-Y'_n).1 : Fin 3 × ℂ → ℝ) p = -(Y'_n).1 p := Lp.coeFn_neg Y'_n.1
      have hmap : ∀ᵐ p ∂((μχ Dn).map (Prod.mk 0)), ((-Y'_n).1 : Fin 3 × ℂ → ℝ) p = -(Y'_n).1 p :=
        ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) hlp
      exact ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable hmap
    exact (hup.and (hdn_raw.and hneg_ae)).mono fun z ⟨hu, hd, he⟩ => abs_le.mpr ⟨by linarith only [hd, he], hu⟩
  exact ⟨hY'_eq, hY'_norm_sq, hsingle_both, hdiff', hG_diag_le', hY'_bd⟩

private lemma upper_haBsm_zlim_zero {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h_val L_P k_hi a_hi C_Y' : ℝ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    (hLP_pos : 0 < L_P) (hk_hi_pos : 0 < k_hi) (ha_hi_pos : 0 < a_hi)
    (hCY'_nn : 0 ≤ C_Y')
    (hk_hi_bd : ∀ z ∈ closure Ω, k z ≤ k_hi)
    {B_lim B_sm : ℂ → ℝ} (hBsm_cd : ContDiffOn ℝ smTop B_sm Ω)
    (hBsm_ae : B_lim =ᵐ[volume.restrict Ω] B_sm)
    (haBsm_nn : ∀ z ∈ Ω, 0 ≤ a z * B_sm z)
    {z_lim : ℂ} (hz_lim_in : z_lim ∈ Ω)
    (D : ℕ → WeightData Ω) (Hε_e : ℕ → ℂ → ℝ) (hε_bd δ : ℕ → ℝ)
    (i_m : ∀ m, Fin (D m).N)
    (Y Y' : ∀ m, XSub hΩ (D m))
    (hDk : ∀ m, (D m).k = k)
    (hχ_lo_min : ∀ m, ∀ z ∈ closure Ω, (2 * a_hi)⁻¹ ≤ (D m).χ z)
    (hLP_all : ∀ m, ∀ z ∈ Ω, ‖(D m).P z‖ ≤ L_P * ‖z - (D m).zs (i_m m)‖)
    (hHεe_cd : ∀ m, ContDiff ℝ smTop (Hε_e m))
    (hHεe_bd : ∀ m, ∀ z ∈ closure Ω, |Hε_e m z| ≤ hε_bd m)
    (hY'_eq : ∀ m, Y' m = Y m - Gvec hΩ (D m) (i_m m))
    (hY'_norm : ∀ m, ‖Y' m‖ ≤ C_Y')
    (hδ_eq : ∀ m, δ m = Gmat hΩ (D m) (i_m m) (i_m m) - 2 * evalCLM hΩ (D m) (i_m m) (Y m))
    (hδ_t : Tendsto δ atTop (𝓝 0))
    (hhε_t : Tendsto hε_bd atTop (𝓝 h_val))
    (hy_m_t : Tendsto (fun m => evalCLM hΩ (D m) (i_m m) (Y m)) atTop (𝓝 h_val))
    (hz_lim_t : Tendsto (fun m => (D m).zs (i_m m)) atTop (𝓝 z_lim))
    (hY'_l2_weak : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
      Tendsto (fun m => ∫ z in Ω, g z * (comp0 (Y' m).1 z + Hε_e m z)) atTop
        (𝓝 (∫ z in Ω, g z * (a z * B_lim z)))) :
    a z_lim * B_sm z_lim = 0 := by
  refine le_antisymm ?_ (haBsm_nn z_lim hz_lim_in)
  by_contra hgt; push Not at hgt
  let γ : ℝ := a z_lim * B_sm z_lim
  have hγ_pos : 0 < γ := hgt
  obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.isOpen_iff.mp hΩ.1 z_lim hz_lim_in
  have hc_ab : ContinuousAt (fun w => a w * B_sm w) z_lim :=
    (hc.2.1.continuous.continuousOn.mul hBsm_cd.continuousOn).continuousAt (hΩ.1.mem_nhds hz_lim_in)
  obtain ⟨ρ₂, hρ₂, hρ₂_c⟩ := Metric.continuousAt_iff.mp hc_ab (γ / 2) (half_pos hγ_pos)
  let R₁ : ℝ := min (ρ₁ / 2) (ρ₂ / 2)
  let R : ℝ := min R₁ ((γ / 8) / (2 * L_P * Real.sqrt k_hi * C_Y' + 1))
  have hR_pos : 0 < R := lt_min (lt_min (half_pos hρ₁) (half_pos hρ₂)) (by positivity)
  have hcl_R_Ω : Metric.closedBall z_lim R ⊆ Ω :=
    (Metric.closedBall_subset_ball (by
      have h1 : R ≤ R₁ := min_le_left _ _
      have h2 : R₁ ≤ ρ₁ / 2 := min_le_left _ _
      linarith only [h1, h2, hρ₁])).trans hρ₁_sub
  have hR_err : (2 * R * L_P * Real.sqrt k_hi) * C_Y' ≤ γ / 8 := by
    have h1 := min_le_right R₁ ((γ / 8) / (2 * L_P * Real.sqrt k_hi * C_Y' + 1))
    have h2 : R * (2 * L_P * Real.sqrt k_hi * C_Y' + 1) ≤ γ / 8 :=
      (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
    nlinarith only [hR_pos, h2]
  have hχ_lo_min_pos : 0 < (2 * a_hi)⁻¹ := by positivity
  let K_sh : ℝ := (Real.pi * R ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / (2 * a_hi)⁻¹ * (8 * Real.pi * R)) * C_Y'
  let δ_z : ℝ := min (R / 2) (((γ / 8) / (K_sh + 1)) ^ 2)
  have hδz_pos : 0 < δ_z := lt_min (half_pos hR_pos) (by positivity)
  have hδz_lt : δ_z < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR_pos)
  have hsh_err : (Real.pi * R ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / (2 * a_hi)⁻¹ * (8 * Real.pi * R * δ_z)) * C_Y' ≤ γ / 8 := by
    have hfac : Real.sqrt (2 * Real.pi / (2 * a_hi)⁻¹ * (8 * Real.pi * R * δ_z)) =
        Real.sqrt (2 * Real.pi / (2 * a_hi)⁻¹ * (8 * Real.pi * R)) * Real.sqrt δ_z := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hsd : Real.sqrt δ_z ≤ (γ / 8) / (K_sh + 1) := by
      have := Real.sqrt_le_sqrt (min_le_right (R / 2) (((γ / 8) / (K_sh + 1)) ^ 2))
      rwa [Real.sqrt_sq (by positivity)] at this
    have hKnn : 0 ≤ K_sh := by dsimp [K_sh]; positivity
    rw [hfac]
    calc (Real.pi * R ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi / (2 * a_hi)⁻¹ * (8 * Real.pi * R)) * Real.sqrt δ_z) * C_Y'
        = K_sh * Real.sqrt δ_z := by dsimp [K_sh]; ring
      _ ≤ (K_sh + 1) * ((γ / 8) / (K_sh + 1)) := mul_le_mul (by linarith only []) hsd (Real.sqrt_nonneg _) (by positivity)
      _ = γ / 8 := mul_div_cancel₀ _ (by positivity)
  have hvol_B : (volume (Metric.closedBall z_lim R)).toReal = Real.pi * R ^ 2 := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR_pos.le]
    simp; ring
  have hcb_meas : MeasurableSet (Metric.closedBall z_lim R) := measurableSet_closedBall
  let ind : ℂ → ℝ := (Metric.closedBall z_lim R).indicator fun _ => (Real.pi * R ^ 2)⁻¹
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top⟩
  have hind_lp : MemLp ind 2 (volume.restrict Ω) :=
    MemLp.of_bound (stronglyMeasurable_const.indicator hcb_meas).aestronglyMeasurable (Real.pi * R ^ 2)⁻¹
      (Filter.Eventually.of_forall fun z => by
        by_cases h : z ∈ Metric.closedBall z_lim R
        · simp [ind, h]
        · simp [ind, h]; positivity)
  have hLHS_ge : γ / 2 ≤ ∫ z in Ω, ind z * (a z * B_lim z) := by
    have heq_i : ∫ z in Ω, ind z * (a z * B_lim z) =
        (Real.pi * R ^ 2)⁻¹ * ∫ z in Metric.closedBall z_lim R, a z * B_sm z := by
      calc _ = ∫ z in Ω, ind z * (a z * B_sm z) :=
            integral_congr_ae (hBsm_ae.mono fun z hz => by rw [hz])
        _ = ∫ z in Metric.closedBall z_lim R, (Real.pi * R ^ 2)⁻¹ * (a z * B_sm z) := by
            rw [show (fun z => ind z * (a z * B_sm z)) = (Metric.closedBall z_lim R).indicator (fun z => (Real.pi * R ^ 2)⁻¹ * (a z * B_sm z)) from
              funext fun z => by by_cases h : z ∈ Metric.closedBall z_lim R <;> simp [ind, h]]
            exact (setIntegral_indicator hcb_meas).trans (by rw [Set.inter_eq_self_of_subset_right hcl_R_Ω])
        _ = _ := integral_const_mul _ _
    rw [heq_i]
    have hlo : (volume (Metric.closedBall z_lim R)).toReal * (γ / 2) ≤
        ∫ z in Metric.closedBall z_lim R, a z * B_sm z := by
      calc _ = ∫ _z in Metric.closedBall z_lim R, γ / 2 := by rw [setIntegral_const, smul_eq_mul]; rfl
        _ ≤ ∫ z in Metric.closedBall z_lim R, a z * B_sm z :=
            setIntegral_mono_on (integrableOn_const (C := γ / 2) measure_closedBall_lt_top.ne)
              ((hc.2.1.continuous.continuousOn.mul (hBsm_cd.continuousOn.mono hcl_R_Ω)).integrableOn_compact (isCompact_closedBall z_lim R))
              hcb_meas fun z hz => by
                have hlt_c := hρ₂_c (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by
                  have h1 : R ≤ R₁ := min_le_left _ _
                  have h2 : R₁ ≤ ρ₂ / 2 := min_le_right _ _
                  linarith only [h1, h2, hρ₂]))
                rw [Real.dist_eq] at hlt_c; linarith only [neg_le_of_abs_le hlt_c.le]
    rw [hvol_B] at hlo
    have hpR : 0 < Real.pi * R ^ 2 := by positivity
    calc γ / 2 = (Real.pi * R ^ 2)⁻¹ * ((Real.pi * R ^ 2) * (γ / 2)) := by field_simp [hpR.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  have hy'_m_t : Tendsto (fun m => evalCLM hΩ (D m) (i_m m) (Y' m)) atTop (𝓝 (-h_val)) := by
    have heq_y : ∀ m, evalCLM hΩ (D m) (i_m m) (Y' m) =
        -(evalCLM hΩ (D m) (i_m m) (Y m)) - δ m := fun m => by
      rw [hY'_eq m, map_sub]
      have hev : evalCLM hΩ (D m) (i_m m) (Gvec hΩ (D m) (i_m m)) =
          Gmat hΩ (D m) (i_m m) (i_m m) := (inner_Gvec hΩ (D m) (i_m m) _).symm
      rw [hev, hδ_eq m]; ring
    simpa [heq_y] using hy_m_t.neg.sub hδ_t
  have hRHS_ev : ∀ᶠ m in atTop,
      ∫ z in Ω, ind z * (comp0 (Y' m).1 z + Hε_e m z) ≤
        evalCLM hΩ (D m) (i_m m) (Y' m) + hε_bd m + γ / 4 := by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hz_lim_t δ_z hδz_pos
    refine (eventually_atTop.mpr ⟨M, hM⟩).mono fun m hm => ?_
    have hd : ‖(D m).zs (i_m m) - z_lim‖ ≤ δ_z := by rw [← dist_eq_norm]; exact hm.le
    have htr := trace_avg_lipschitz_X hΩ (D m) (i_m m) hR_pos hLP_pos hk_hi_pos
      (fun z hz => by rw [hDk m]; exact hk_hi_bd z hz) (hLP_all m) (Y' m)
    have hsh := avg_ball_symmDiff_bound hΩ (D m) hχ_lo_min_pos (hχ_lo_min m) hδz_pos hδz_lt hd (Y' m)
    have hsplit : ∫ z in Ω, ind z * (comp0 (Y' m).1 z + Hε_e m z) =
        (Real.pi * R ^ 2)⁻¹ * (∫ z in Ω ∩ Metric.closedBall z_lim R, comp0 (Y' m).1 z) +
        (Real.pi * R ^ 2)⁻¹ * (∫ z in Metric.closedBall z_lim R, Hε_e m z) := by
      have hi_y := (setIntegral_abs_comp0_le hΩ (D m) hχ_lo_min_pos (hχ_lo_min m) hcb_meas hcl_R_Ω (Y' m).1).1
      have hi_h : IntegrableOn (Hε_e m) (Metric.closedBall z_lim R) volume :=
        (hHεe_cd m).continuous.continuousOn.integrableOn_compact (isCompact_closedBall z_lim R)
      have h1 : ∫ z in Ω, ind z * (comp0 (Y' m).1 z + Hε_e m z) =
          (Real.pi * R ^ 2)⁻¹ * ∫ z in Metric.closedBall z_lim R, (comp0 (Y' m).1 z + Hε_e m z) := by
        rw [show (fun z => ind z * (comp0 (Y' m).1 z + Hε_e m z)) =
              (Metric.closedBall z_lim R).indicator (fun z => (Real.pi * R ^ 2)⁻¹ * (comp0 (Y' m).1 z + Hε_e m z)) from
            funext fun z => by by_cases h : z ∈ Metric.closedBall z_lim R <;> simp [ind, h]]
        rw [(setIntegral_indicator hcb_meas).trans (by rw [Set.inter_eq_self_of_subset_right hcl_R_Ω]), integral_const_mul]
      rw [h1, MeasureTheory.integral_add hi_y hi_h, mul_add, Set.inter_eq_self_of_subset_right hcl_R_Ω]
    have hH_avg : (Real.pi * R ^ 2)⁻¹ * ∫ z in Metric.closedBall z_lim R, Hε_e m z ≤ hε_bd m := by
      have hi_h : IntegrableOn (Hε_e m) (Metric.closedBall z_lim R) volume :=
        (hHεe_cd m).continuous.continuousOn.integrableOn_compact (isCompact_closedBall z_lim R)
      have hm1 : ∫ z in Metric.closedBall z_lim R, Hε_e m z ≤ ∫ _z in Metric.closedBall z_lim R, hε_bd m :=
        setIntegral_mono_on hi_h (integrableOn_const (C := hε_bd m) measure_closedBall_lt_top.ne) hcb_meas fun z hz =>
          (le_abs_self _).trans (hHεe_bd m z (subset_closure (hcl_R_Ω hz)))
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_B] at hm1
      have hpR : 0 < Real.pi * R ^ 2 := by positivity
      calc (Real.pi * R ^ 2)⁻¹ * ∫ z in Metric.closedBall z_lim R, Hε_e m z
          ≤ (Real.pi * R ^ 2)⁻¹ * ((Real.pi * R ^ 2) * hε_bd m) := mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ = hε_bd m := by field_simp [hpR.ne']
    rw [hsplit]
    have ht1 : (Real.pi * R ^ 2)⁻¹ * (∫ z in Ω ∩ Metric.closedBall ((D m).zs (i_m m)) R, comp0 (Y' m).1 z) -
        evalCLM hΩ (D m) (i_m m) (Y' m) ≤ γ / 8 := by
      have hb := (mul_le_mul_of_nonneg_left (hY'_norm m) (by positivity : (0 : ℝ) ≤ 2 * R * L_P * Real.sqrt k_hi)).trans hR_err
      linarith only [(abs_le.mp htr).1, hb]
    have ht2 : (Real.pi * R ^ 2)⁻¹ * (∫ z in Ω ∩ Metric.closedBall z_lim R, comp0 (Y' m).1 z) -
        (Real.pi * R ^ 2)⁻¹ * (∫ z in Ω ∩ Metric.closedBall ((D m).zs (i_m m)) R, comp0 (Y' m).1 z) ≤ γ / 8 := by
      have hb := (mul_le_mul_of_nonneg_left (hY'_norm m)
        (by positivity : (0 : ℝ) ≤ (Real.pi * R ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / (2 * a_hi)⁻¹ * (8 * Real.pi * R * δ_z)))).trans hsh_err
      linarith only [(abs_le.mp hsh).1, hb]
    linarith only [ht1, ht2, hH_avg]
  have hRHS_lim : Tendsto (fun m => evalCLM hΩ (D m) (i_m m) (Y' m) + hε_bd m + γ / 4)
      atTop (𝓝 (γ / 4)) := by
    simpa using (hy'_m_t.add hhε_t).add tendsto_const_nhds
  have hle := le_of_tendsto_of_tendsto (hY'_l2_weak ind hind_lp) hRHS_lim hRHS_ev
  linarith only [hLHS_ge, hle, hγ_pos]

private lemma l2_cs_abs_le {Ω : Set ℂ} (hΩ : MeasurableSet Ω) {f g : ℂ → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    ∫ z in Ω, |f z * g z| ≤ Real.sqrt (∫ z in Ω, f z ^ 2) * Real.sqrt (∫ z in Ω, g z ^ 2) := by
  have hsq1 : IntegrableOn (fun z => f z ^ 2) Ω := hf.integrable_sq
  have hsq2 : IntegrableOn (fun z => g z ^ 2) Ω := hg.integrable_sq
  have hprod : IntegrableOn (fun z => |f z * g z|) Ω := (hf.integrable_mul hg).abs
  have hA : 0 ≤ ∫ z in Ω, f z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hgn : 0 ≤ ∫ z in Ω, g z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  by_cases h0 : ∫ z in Ω, f z ^ 2 = 0
  · have hae0 : (fun z => f z ^ 2) =ᵐ[volume.restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq1).mp h0
    rw [h0, Real.sqrt_zero, zero_mul]
    exact le_of_eq (integral_eq_zero_of_ae (hae0.mono fun z hz => by simp [sq_eq_zero_iff.mp hz]))
  · by_cases hg0 : ∫ z in Ω, g z ^ 2 = 0
    · have hae0 : (fun z => g z ^ 2) =ᵐ[volume.restrict Ω] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq2).mp hg0
      rw [hg0, Real.sqrt_zero, mul_zero]
      exact le_of_eq (integral_eq_zero_of_ae (hae0.mono fun z hz => by simp [sq_eq_zero_iff.mp hz]))
    · have hAp : 0 < ∫ z in Ω, f z ^ 2 := lt_of_le_of_ne hA (Ne.symm h0)
      have hgp : 0 < ∫ z in Ω, g z ^ 2 := lt_of_le_of_ne hgn (Ne.symm hg0)
      let t := Real.sqrt ((∫ z in Ω, f z ^ 2) / ∫ z in Ω, g z ^ 2)
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hAp hgp)
      have hm := setIntegral_mono_on hprod ((hsq1.const_mul (2 * t)⁻¹).add (hsq2.const_mul (t / 2)))
        hΩ fun z _ => by
          have h := sq_nonneg (Real.sqrt t⁻¹ * |f z| - Real.sqrt t * |g z|)
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ht.le, sq_abs, sq_abs] at h
          have hpr : Real.sqrt t⁻¹ * Real.sqrt t = 1 := by
            rw [← Real.sqrt_mul (by positivity), inv_mul_cancel₀ ht.ne', Real.sqrt_one]
          have hmid : 2 * (Real.sqrt t⁻¹ * |f z|) * (Real.sqrt t * |g z|) = 2 * |f z * g z| := by
            rw [abs_mul]; calc _ = 2 * |f z| * |g z| * (Real.sqrt t⁻¹ * Real.sqrt t) := by ring
              _ = 2 * |f z| * |g z| * 1 := by rw [hpr]
              _ = 2 * (|f z| * |g z|) := by ring
          have hsq_eq : (2 * t)⁻¹ * f z ^ 2 = (t⁻¹ * f z ^ 2) / 2 := by ring
          dsimp only [Pi.add_apply]; linarith only [h, hmid, hsq_eq]
      have hadd_eq : ∫ z in Ω, ((2 * t)⁻¹ * f z ^ 2 + (t / 2) * g z ^ 2) =
          (∫ z in Ω, (2 * t)⁻¹ * f z ^ 2) + ∫ z in Ω, (t / 2) * g z ^ 2 :=
        MeasureTheory.integral_add (hsq1.const_mul _) (hsq2.const_mul _)
      change ∫ z in Ω, |f z * g z| ≤ ∫ z in Ω, ((2 * t)⁻¹ * f z ^ 2 + (t / 2) * g z ^ 2) at hm
      rw [hadd_eq, integral_const_mul, integral_const_mul] at hm
      refine hm.trans_eq ?_
      dsimp only [t]; rw [Real.sqrt_div hAp.le]
      field_simp [(Real.sqrt_pos.mpr hAp).ne', (Real.sqrt_pos.mpr hgp).ne']
      rw [Real.sq_sqrt hAp.le, Real.sq_sqrt hgp.le]; ring

private lemma ae_nonneg_of_weak_lb {Ω : Set ℂ} {h_val : ℝ}
    (hΩ : SmoothDom Ω) (hvol_lt : volume Ω < ⊤)
    {f_lim : ℂ → ℝ} (hf_lp : MemLp f_lim 2 (volume.restrict Ω))
    (D : ℕ → WeightData Ω) (Hε_e : ℕ → ℂ → ℝ) (hε_bd c_bd : ℕ → ℝ) (Y' : ∀ m, XSub hΩ (D m))
    (χ_lo : ℝ) (hχ_lo_pos : 0 < χ_lo) (hχ_lo : ∀ m, ∀ z ∈ closure Ω, χ_lo ≤ (D m).χ z)
    (hc_bd_t : Tendsto c_bd atTop (𝓝 h_val))
    (hHεe_cd : ∀ m, ContDiff ℝ smTop (Hε_e m))
    (hHεe_lb : ∀ m, ∀ z ∈ closure Ω, h_val ≤ Hε_e m z)
    (hHεe_bd : ∀ m, ∀ z ∈ closure Ω, |Hε_e m z| ≤ hε_bd m)
    (hY'_bd : ∀ m, ∀ᵐ z ∂μχ (D m), |comp0 (Y' m).1 z| ≤ c_bd m)
    (hweak : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
      Tendsto (fun m => ∫ z in Ω, g z * (comp0 (Y' m).1 z + Hε_e m z)) atTop
        (𝓝 (∫ z in Ω, g z * f_lim z))) :
    ∀ᵐ z ∂(volume.restrict Ω), 0 ≤ f_lim z := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
  let f_m : ℂ → ℝ := hf_lp.aestronglyMeasurable.mk f_lim
  have hfm_meas : StronglyMeasurable f_m := hf_lp.aestronglyMeasurable.stronglyMeasurable_mk
  have hfm_ae : f_lim =ᵐ[volume.restrict Ω] f_m := hf_lp.aestronglyMeasurable.ae_eq_mk
  let T : Set ℂ := Ω ∩ {z | f_m z < 0}
  have hT_meas : MeasurableSet T := hΩ.1.measurableSet.inter (hfm_meas.measurableSet_lt stronglyMeasurable_const)
  have hT_lp : MemLp (T.indicator fun _ => (1 : ℝ)) 2 (volume.restrict Ω) :=
    MemLp.of_bound ((stronglyMeasurable_const.indicator hT_meas).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun z => by by_cases h : z ∈ T <;> simp [h])
  have hlo_t : Tendsto (fun m => (h_val - c_bd m) * (volume T).toReal) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul] using ((tendsto_const_nhds (x := h_val)).sub hc_bd_t).mul_const (volume T).toReal
  have hint_ge : 0 ≤ ∫ z in Ω, (T.indicator fun _ => (1 : ℝ)) z * f_lim z := by
    refine le_of_tendsto_of_tendsto hlo_t (hweak _ hT_lp) (Filter.Eventually.of_forall fun m => ?_)
    have hq_ac := volume_restrict_ac_much_gen hΩ (D m) hχ_lo_pos (hχ_lo m)
    have hi_rhs : IntegrableOn (fun z => (T.indicator fun _ => (1 : ℝ)) z * (comp0 (Y' m).1 z + Hε_e m z)) Ω := by
      have hbd_ae : ∀ᵐ z ∂(volume.restrict Ω), |comp0 (Y' m).1 z| ≤ c_bd m := hq_ac.ae_le (hY'_bd m)
      have hcy_lp : MemLp (comp0 (Y' m).1) 2 (volume.restrict Ω) :=
        MemLp.of_bound ((memLp_comp0 (Y' m).1).aestronglyMeasurable.mono_ac hq_ac) (c_bd m)
          (hbd_ae.mono fun z hz => by simpa [Real.norm_eq_abs] using hz)
      have hm_y : MemLp (fun z => comp0 (Y' m).1 z + Hε_e m z) 2 (volume.restrict Ω) :=
        hcy_lp.add
          (MemLp.of_bound (hHεe_cd m).continuous.aestronglyMeasurable (hε_bd m)
            ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
              simpa [Real.norm_eq_abs] using hHεe_bd m z (subset_closure hz)))
      exact hT_lp.integrable_mul hm_y
    have hi_lhs : IntegrableOn (fun z => (T.indicator fun _ => (1 : ℝ)) z * (h_val - c_bd m)) Ω :=
      ((integrableOn_const (C := (1 : ℝ)) hvol_lt.ne).norm.const_mul |h_val - c_bd m|).mono'
        (hT_lp.aestronglyMeasurable.mul aestronglyMeasurable_const)
        (Filter.Eventually.of_forall fun z => by
          by_cases h : z ∈ T
          · simp [h]
          · simp [h, abs_nonneg])
    calc (h_val - c_bd m) * (volume T).toReal
        = ∫ _z in T, (h_val - c_bd m) := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      _ = ∫ z in Ω, (T.indicator fun _ => (1 : ℝ)) z * (h_val - c_bd m) := by
          rw [show (fun z => (T.indicator fun _ => (1 : ℝ)) z * (h_val - c_bd m)) = T.indicator (fun _ => h_val - c_bd m) from
            funext fun z => by by_cases h : z ∈ T <;> simp [h]]
          rw [setIntegral_indicator hT_meas, Set.inter_eq_self_of_subset_right Set.inter_subset_left]
      _ ≤ ∫ z in Ω, (T.indicator fun _ => (1 : ℝ)) z * (comp0 (Y' m).1 z + Hε_e m z) :=
          integral_mono_ae hi_lhs hi_rhs
            (((ae_restrict_mem hΩ.1.measurableSet).and (hq_ac.ae_le (hY'_bd m))).mono fun z ⟨hz, hzb⟩ => by
              by_cases h : z ∈ T
              · simp only [Set.indicator_of_mem h, one_mul]
                linarith only [hHεe_lb m z (subset_closure hz), neg_le_of_abs_le hzb]
              · simp [h])
  have hT_eq0 : ∫ z in T, f_m z = 0 := by
    have h1 : ∫ z in Ω, (T.indicator fun _ => (1 : ℝ)) z * f_lim z = ∫ z in T, f_m z := by
      calc _ = ∫ z in Ω, (T.indicator fun _ => (1 : ℝ)) z * f_m z :=
            integral_congr_ae (hfm_ae.mono fun z hz => by rw [hz])
        _ = ∫ z in T, f_m z := by
            rw [show (fun z => (T.indicator fun _ => (1 : ℝ)) z * f_m z) = T.indicator f_m from
              funext fun z => by by_cases h : z ∈ T <;> simp [h]]
            rw [setIntegral_indicator hT_meas, Set.inter_eq_self_of_subset_right Set.inter_subset_left]
    have hle0 : ∫ z in T, f_m z ≤ 0 := integral_nonpos_of_ae
      ((ae_restrict_mem hT_meas).mono fun z hz => hz.2.le)
    linarith only [hint_ge, h1, hle0]
  have hfm_i : IntegrableOn f_m T volume :=
    ((hf_lp.integrable one_le_two).congr hfm_ae).mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have hneg_zero : (fun z => -f_m z) =ᵐ[volume.restrict T] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem hT_meas).mono fun z hz => neg_nonneg.mpr hz.2.le)
      hfm_i.neg).mp (show ∫ z in T, -f_m z = 0 by rw [MeasureTheory.integral_neg, hT_eq0, neg_zero])
  have hvol_T0 : volume T = 0 := by
    have hae_f : volume ({z | -f_m z ≠ 0} ∩ T) = 0 := by
      simpa only [Pi.zero_apply, Measure.restrict_apply' hT_meas] using ae_iff.mp hneg_zero
    exact measure_mono_null (fun z hz => Set.mem_inter (show -f_m z ≠ 0 from neg_ne_zero.mpr hz.2.ne) hz) hae_f
  have hfm_nn : ∀ᵐ z ∂(volume.restrict Ω), 0 ≤ f_m z := by
    rw [ae_iff, Measure.restrict_apply' hΩ.1.measurableSet]
    exact measure_mono_null (fun z hz => Set.mem_inter hz.2 (not_le.mp hz.1)) hvol_T0
  exact (hfm_ae.and hfm_nn).mono fun z ⟨heq, hnn⟩ => by rwa [heq]

private lemma upper_b_weak {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {g_seq : ℕ → ℂ → ℝ} {ε_s : ℕ → ℝ} {σ₂ : ℕ → ℕ} {B_lim : ℂ → ℝ} {U_seq : ℕ → Field}
    (hvol_fin : IsFiniteMeasure (volume.restrict Ω))
    (hσ₂_mono : StrictMono σ₂) (hεs_t : Tendsto ε_s atTop (𝓝 0))
    (hg_lp : ∀ m, MemLp (g_seq m) 2 (volume.restrict Ω))
    (hg_weak : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
      Tendsto (fun m => ∫ z in Ω, g_seq (σ₂ m) z * g z) atTop (𝓝 (∫ z in Ω, B_lim z * g z)))
    (hUseq_ok : ∀ m, okS (U_seq m))
    (hUseq_B : ∀ m, ∫ z in Ω, (B (U_seq m) z - g_seq m z) ^ 2 ≤ ε_s m)
    (g : ℂ → ℝ) (hg : MemLp g 2 (volume.restrict Ω)) :
    Tendsto (fun m => ∫ z in Ω, B (U_seq (σ₂ m)) z * g z) atTop (𝓝 (∫ z in Ω, B_lim z * g z)) := by
  have _ := hvol_fin
  have hBl_lp : ∀ m, MemLp (B (U_seq m)) 2 (volume.restrict Ω) := fun m => by
    obtain ⟨MB, hMB⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (contDiff_B (hUseq_ok m)).continuous.continuousOn
    exact MemLp.of_bound (contDiff_B (hUseq_ok m)).continuous.aestronglyMeasurable (max MB 0)
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => (hMB z (subset_closure hz)).trans (le_max_left _ _))
  have hdiff_t : Tendsto (fun m => ∫ z in Ω, (B (U_seq (σ₂ m)) z - g_seq (σ₂ m) z) * g z) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m => Real.sqrt (ε_s (σ₂ m)) * Real.sqrt (∫ z in Ω, g z ^ 2)) (fun m => ?_) ?_
    · have hcs := l2_cs_abs_le hΩ.1.measurableSet ((hBl_lp (σ₂ m)).sub (hg_lp (σ₂ m))) hg
      refine (norm_integral_le_integral_norm _).trans (hcs.trans ?_)
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hUseq_B (σ₂ m))) (Real.sqrt_nonneg _)
    · simpa only [Real.sqrt_zero, zero_mul, Function.comp_apply] using
        (hεs_t.comp hσ₂_mono.tendsto_atTop).sqrt.mul_const (Real.sqrt (∫ z in Ω, g z ^ 2))
  have hadd := hdiff_t.add (hg_weak g hg)
  rw [zero_add] at hadd
  refine hadd.congr fun m => ?_
  have hi1 : IntegrableOn (fun z => (B (U_seq (σ₂ m)) z - g_seq (σ₂ m) z) * g z) Ω :=
    ((hBl_lp (σ₂ m)).sub (hg_lp (σ₂ m))).integrable_mul hg
  have hi2 : IntegrableOn (fun z => g_seq (σ₂ m) z * g z) Ω := (hg_lp (σ₂ m)).integrable_mul hg
  rw [← MeasureTheory.integral_add hi1 hi2]
  exact setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring

private lemma upper_y'_l2_weak {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {a_hi : ℝ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    (_ha_hi_pos : 0 < a_hi) (ha_hi_bd : ∀ z ∈ closure Ω, a z ≤ a_hi)
    (D : ℕ → WeightData Ω) (Hε_e : ℕ → ℂ → ℝ) (ε_s : ℕ → ℝ) (Y' : ∀ m, XSub hΩ (D m))
    {σ₂ : ℕ → ℕ} {B_lim : ℂ → ℝ}
    (hσ₂_mono : StrictMono σ₂) (hεs_pos : ∀ m, 0 < ε_s m) (hεs_t : Tendsto ε_s atTop (𝓝 0))
    (hDχ : ∀ m, ∀ z ∈ closure Ω, (D m).χ z = ((1 + ε_s m) * a z)⁻¹)
    (hg_weak : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
      Tendsto (fun m => ∫ z in Ω, ((D (σ₂ m)).χ z * (comp0 (Y' (σ₂ m)).1 z + Hε_e (σ₂ m) z)) * g z) atTop
        (𝓝 (∫ z in Ω, B_lim z * g z)))
    (g : ℂ → ℝ) (hg : MemLp g 2 (volume.restrict Ω)) :
    Tendsto (fun m => ∫ z in Ω, g z * (comp0 (Y' (σ₂ m)).1 z + Hε_e (σ₂ m) z)) atTop
      (𝓝 (∫ z in Ω, g z * (a z * B_lim z))) := by
  have hag_lp : MemLp (fun z => a z * g z) 2 (volume.restrict Ω) :=
    (hg.norm.const_mul a_hi).mono' (hc.2.1.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
        rw [norm_mul, Real.norm_of_nonneg (hc.2.2.2.2.2 z (subset_closure hz)).2.1.le]
        exact mul_le_mul_of_nonneg_right (ha_hi_bd z (subset_closure hz)) (norm_nonneg _))
  have hε_comp : Tendsto (fun m => 1 + ε_s (σ₂ m)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hεs_t.comp hσ₂_mono.tendsto_atTop)
  have ht : Tendsto (fun m => (1 + ε_s (σ₂ m)) * ∫ z in Ω, ((D (σ₂ m)).χ z * (comp0 (Y' (σ₂ m)).1 z + Hε_e (σ₂ m) z)) * (a z * g z)) atTop
      (𝓝 (∫ z in Ω, B_lim z * (a z * g z))) := by
    simpa only [one_mul] using hε_comp.mul (hg_weak (fun z => a z * g z) hag_lp)
  have hlim_eq : ∫ z in Ω, B_lim z * (a z * g z) = ∫ z in Ω, g z * (a z * B_lim z) :=
    setIntegral_congr_fun hΩ.1.measurableSet fun _ _ => by ring
  rw [hlim_eq] at ht
  refine ht.congr fun m => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
  rw [hDχ (σ₂ m) z (subset_closure hz)]
  have ha_ne : a z ≠ 0 := (hc.2.2.2.2.2 z (subset_closure hz)).2.1.ne'
  have he_ne : 1 + ε_s (σ₂ m) ≠ 0 := by linarith only [hεs_pos (σ₂ m)]
  have hinv : (1 + ε_s (σ₂ m)) * ((1 + ε_s (σ₂ m)) * a z)⁻¹ * a z = 1 := by
    rw [mul_inv_rev, ← mul_assoc, mul_comm (1 + ε_s (σ₂ m)) (a z)⁻¹, mul_assoc (a z)⁻¹,
        mul_inv_cancel₀ he_ne, mul_one, inv_mul_cancel₀ ha_ne]
  calc (1 + ε_s (σ₂ m)) * (((1 + ε_s (σ₂ m)) * a z)⁻¹ * (comp0 (Y' (σ₂ m)).1 z + Hε_e (σ₂ m) z) * (a z * g z))
      = ((1 + ε_s (σ₂ m)) * ((1 + ε_s (σ₂ m)) * a z)⁻¹ * a z) * (g z * (comp0 (Y' (σ₂ m)).1 z + Hε_e (σ₂ m) z)) := by ring
    _ = g z * (comp0 (Y' (σ₂ m)).1 z + Hε_e (σ₂ m) z) := by rw [hinv, one_mul]

private lemma upper_weak_limit_and_nn {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h_val a_lo a_hi M_aB : ℝ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    (hvol_lt : volume Ω < ⊤) (_hh_pos : 0 < h_val)
    (ha_lo_pos : 0 < a_lo) (ha_hi_pos : 0 < a_hi) (_hMaB_nn : 0 ≤ M_aB)
    (ha_lo_bd : ∀ z ∈ closure Ω, a_lo ≤ a z) (ha_hi_bd : ∀ z ∈ closure Ω, a z ≤ a_hi)
    (D : ℕ → WeightData Ω) (Hε_e : ℕ → ℂ → ℝ) (hε_bd ε_s δ c_bd : ℕ → ℝ)
    (Y' : ∀ m, XSub hΩ (D m)) (U_seq : ℕ → Field)
    (hεs_pos : ∀ m, 0 < ε_s m) (hεs_le1 : ∀ m, ε_s m ≤ 1) (hεs_t : Tendsto ε_s atTop (𝓝 0))
    (_hδ_nn : ∀ m, 0 ≤ δ m) (hδ_le : ∀ m, δ m ≤ 2 * hε_bd m)
    (hhε_ub : ∀ m, hε_bd m ≤ h_val + M_aB)
    (hc_bd_def : ∀ m, c_bd m = hε_bd m + δ m / 2)
    (hc_bd_t : Tendsto c_bd atTop (𝓝 h_val))
    (hDχ : ∀ m, ∀ z ∈ closure Ω, (D m).χ z = ((1 + ε_s m) * a z)⁻¹)
    (hHεe_cd : ∀ m, ContDiff ℝ smTop (Hε_e m))
    (hHεe_lb : ∀ m, ∀ z ∈ closure Ω, h_val ≤ Hε_e m z)
    (hHεe_bd : ∀ m, ∀ z ∈ closure Ω, |Hε_e m z| ≤ hε_bd m)
    (hY'_bd : ∀ m, ∀ᵐ z ∂μχ (D m), |comp0 (Y' m).1 z| ≤ c_bd m)
    (hUseq_ok : ∀ m, okS (U_seq m))
    (hUseq_B : ∀ m, ∫ z in Ω, (B (U_seq m) z - (D m).χ z * (comp0 (Y' m).1 z + Hε_e m z)) ^ 2 ≤ ε_s m) :
    ∃ (σ₂ : ℕ → ℕ) (B_lim : ℂ → ℝ), StrictMono σ₂ ∧
      MemLp B_lim 2 (volume.restrict Ω) ∧
      (∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
        Tendsto (fun m => ∫ z in Ω, B (U_seq (σ₂ m)) z * g z) atTop (𝓝 (∫ z in Ω, B_lim z * g z))) ∧
      (∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
        Tendsto (fun m => ∫ z in Ω, g z * (comp0 (Y' (σ₂ m)).1 z + Hε_e (σ₂ m) z)) atTop
          (𝓝 (∫ z in Ω, g z * (a z * B_lim z)))) ∧
      MemLp (fun z => a z * B_lim z) 2 (volume.restrict Ω) ∧
      (∀ᵐ z ∂(volume.restrict Ω), 0 ≤ a z * B_lim z) := by
  have hvol_fin : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
  obtain ⟨χ_lo_m, hχ_lo_eq⟩ : ∃ x : ℝ, x = (2 * a_hi)⁻¹ := ⟨_, rfl⟩
  have hχ_lo_min_pos : 0 < χ_lo_m := by rw [hχ_lo_eq]; positivity
  have hχ_lo_min : ∀ m, ∀ z ∈ closure Ω, χ_lo_m ≤ (D m).χ z := fun m z hz => by
    rw [hχ_lo_eq, hDχ m z hz]
    refine inv_anti₀ (mul_pos (by linarith only [hεs_pos m]) ((hc.2.2.2.2.2 z hz).2.1)) ?_
    nlinarith only [hεs_le1 m, ha_hi_bd z hz, ha_hi_pos, (hc.2.2.2.2.2 z hz).2.1]
  obtain ⟨C_g, hCg_eq⟩ : ∃ x : ℝ, x = a_lo⁻¹ * (3 * (h_val + M_aB)) := ⟨_, rfl⟩
  let g_seq : ℕ → ℂ → ℝ := fun m z => (D m).χ z * (comp0 (Y' m).1 z + Hε_e m z)
  have hg_bd_ae : ∀ m, ∀ᵐ z ∂(volume.restrict Ω), |g_seq m z| ≤ C_g := fun m => by
    have hq_ac := volume_restrict_ac_much_gen hΩ (D m) hχ_lo_min_pos (hχ_lo_min m)
    exact ((ae_restrict_mem hΩ.1.measurableSet).and (hq_ac.ae_le (hY'_bd m))).mono fun z ⟨hz, hzb⟩ => by
      dsimp only [g_seq]
      have hz_cl := subset_closure hz
      rw [hDχ m z hz_cl, abs_mul, hCg_eq,
          abs_of_pos (inv_pos.mpr (mul_pos (by linarith only [hεs_pos m]) ((hc.2.2.2.2.2 z hz_cl).2.1)))]
      have hinv : ((1 + ε_s m) * a z)⁻¹ ≤ a_lo⁻¹ :=
        inv_anti₀ ha_lo_pos (by nlinarith only [hεs_pos m, ha_lo_bd z hz_cl, ha_lo_pos])
      have hsum : |comp0 (Y' m).1 z + Hε_e m z| ≤ 3 * (h_val + M_aB) := by
        have h1 := (abs_add_le _ _).trans (add_le_add hzb (hHεe_bd m z hz_cl))
        rw [hc_bd_def m] at h1; linarith only [h1, hδ_le m, hhε_ub m]
      exact mul_le_mul hinv hsum (abs_nonneg _) (by positivity)
  have hg_lp : ∀ m, MemLp (g_seq m) 2 (volume.restrict Ω) := fun m => by
    have hm_y : AEStronglyMeasurable (comp0 (Y' m).1) (volume.restrict Ω) :=
      ((memLp_comp0 (Y' m).1).aestronglyMeasurable.mono_ac
        (volume_restrict_ac_much_gen hΩ (D m) hχ_lo_min_pos (hχ_lo_min m)))
    exact MemLp.of_bound
      ((D m).hχ_cd.continuous.aestronglyMeasurable.mul (hm_y.add (hHεe_cd m).continuous.aestronglyMeasurable))
      C_g ((hg_bd_ae m).mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
  have hg_l2_bd : ∀ m, ∫ z in Ω, g_seq m z ^ 2 ≤ C_g ^ 2 * (volume Ω).toReal := fun m => by
    have h1 : ∫ z in Ω, g_seq m z ^ 2 ≤ ∫ _z in Ω, C_g ^ 2 :=
      integral_mono_ae (hg_lp m).integrable_sq (integrableOn_const (C := C_g ^ 2) hvol_lt.ne)
        ((hg_bd_ae m).mono fun z hz => by
          dsimp only; rw [← sq_abs (g_seq m z)]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2)
    rw [setIntegral_const, smul_eq_mul, Measure.real] at h1; linarith only [h1]
  obtain ⟨R_dom, hR_dom⟩ := hΩ.2.2.1.isBounded.subset_ball (0 : ℂ)
  obtain ⟨σ₂, B_lim, hσ₂_mono, hBlim_lp, _, hg_weak⟩ :=
    weak_l2_subseq_on_real hΩ.1 (lt_of_lt_of_le one_pos (le_max_right R_dom 1))
      (subset_closure.trans (hR_dom.trans (Metric.ball_subset_ball (le_max_left _ _))))
      (mul_nonneg (sq_nonneg C_g) ENNReal.toReal_nonneg) hg_lp hg_l2_bd
  have hB_weak := upper_b_weak hΩ hvol_fin hσ₂_mono hεs_t hg_lp hg_weak hUseq_ok hUseq_B
  have hY'_l2_weak := upper_y'_l2_weak hΩ hc ha_hi_pos ha_hi_bd D Hε_e ε_s Y' hσ₂_mono hεs_pos hεs_t hDχ hg_weak
  have haBlim_lp : MemLp (fun z => a z * B_lim z) 2 (volume.restrict Ω) :=
    (hBlim_lp.norm.const_mul a_hi).mono' (hc.2.1.continuous.aestronglyMeasurable.mul hBlim_lp.aestronglyMeasurable)
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
        rw [norm_mul, Real.norm_of_nonneg (hc.2.2.2.2.2 z (subset_closure hz)).2.1.le]
        exact mul_le_mul_of_nonneg_right (ha_hi_bd z (subset_closure hz)) (norm_nonneg _))
  have haBlim_nn_ae : ∀ᵐ z ∂(volume.restrict Ω), 0 ≤ a z * B_lim z :=
    ae_nonneg_of_weak_lb hΩ hvol_lt haBlim_lp
      (fun m => D (σ₂ m)) (fun m => Hε_e (σ₂ m)) (fun m => hε_bd (σ₂ m)) (fun m => c_bd (σ₂ m))
      (fun m => Y' (σ₂ m)) χ_lo_m hχ_lo_min_pos (fun m => hχ_lo_min (σ₂ m))
      (hc_bd_t.comp hσ₂_mono.tendsto_atTop)
      (fun m => hHεe_cd (σ₂ m)) (fun m => hHεe_lb (σ₂ m)) (fun m => hHεe_bd (σ₂ m))
      (fun m => hY'_bd (σ₂ m)) hY'_l2_weak
  exact ⟨σ₂, B_lim, hσ₂_mono, hBlim_lp, hB_weak, hY'_l2_weak, haBlim_lp, haBlim_nn_ae⟩

private lemma upper_norm_pref_tendsto {Ω : Set ℂ} {U_star : Field}
    (hΩ : SmoothDom Ω) (hvol_lt : volume Ω < ⊤) (hU_ok : okS U_star)
    (D : ℕ → WeightData Ω) (U_seq : ℕ → Field) (ε_s : ℕ → ℝ) (c : ℕ → ℂ) (σ₂ : ℕ → ℕ)
    (hσ₂_mono : StrictMono σ₂)
    (hεs_t : Tendsto ε_s atTop (𝓝 0)) (hc_t : Tendsto (fun m => ‖c m‖) atTop (𝓝 0))
    (hDP : ∀ m, ∀ z, (D m).P z = U_star.1 z - c m)
    (hUseq_ok : ∀ m, okS (U_seq m))
    (hUseq_Pdiff : ∀ m, ∫ z in Ω, (‖(U_seq m).1 z‖ - ‖(D m).P z‖) ^ 2 ≤ ε_s m) :
    Tendsto (fun m => ∫ z in Ω, (‖(U_seq (σ₂ m)).1 z‖ - ‖U_star.1 z‖) ^ 2) atTop (𝓝 0) := by
  have hlimP : Tendsto (fun m => 2 * ε_s (σ₂ m) + 2 * ‖c (σ₂ m)‖ ^ 2 * (volume Ω).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => 2 * ε_s (σ₂ m)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using (hεs_t.comp hσ₂_mono.tendsto_atTop).const_mul 2
    have h2 : Tendsto (fun m => 2 * ‖c (σ₂ m)‖ ^ 2 * (volume Ω).toReal) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, Function.comp_apply] using
        (((hc_t.comp hσ₂_mono.tendsto_atTop).pow 2).const_mul 2).mul_const (volume Ω).toReal
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero (g := fun m => 2 * ε_s (σ₂ m) + 2 * ‖c (σ₂ m)‖ ^ 2 * (volume Ω).toReal)
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun m => by
      have h1 : IntegrableOn (fun z => (‖(U_seq (σ₂ m)).1 z‖ - ‖(D (σ₂ m)).P z‖) ^ 2) Ω :=
        intOn_of_contOn_compact hΩ.2.2.1 (((hUseq_ok (σ₂ m)).1.continuous.norm.sub (D (σ₂ m)).hP_cd.continuous.norm).pow 2).continuousOn
      have h2 : IntegrableOn (fun z => (‖(U_seq (σ₂ m)).1 z‖ - ‖U_star.1 z‖) ^ 2) Ω :=
        intOn_of_contOn_compact hΩ.2.2.1 (((hUseq_ok (σ₂ m)).1.continuous.norm.sub hU_ok.1.continuous.norm).pow 2).continuousOn
      have hc_i : IntegrableOn (fun _ : ℂ => 2 * ‖c (σ₂ m)‖ ^ 2) Ω := integrableOn_const (C := 2 * ‖c (σ₂ m)‖ ^ 2) hvol_lt.ne
      have hm := setIntegral_mono_on h2 ((h1.const_mul 2).add hc_i)
        hΩ.1.measurableSet fun z _ => by
          have hd : |‖(D (σ₂ m)).P z‖ - ‖U_star.1 z‖| ≤ ‖c (σ₂ m)‖ := by
            rw [hDP (σ₂ m) z]; simpa [sub_sub_cancel] using abs_norm_sub_norm_le (U_star.1 z - c (σ₂ m)) (U_star.1 z)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2; rw [sq_abs] at hsq
          have ha := sq_nonneg ((‖(U_seq (σ₂ m)).1 z‖ - ‖(D (σ₂ m)).P z‖) - (‖(D (σ₂ m)).P z‖ - ‖U_star.1 z‖))
          dsimp only [Pi.add_apply]; nlinarith only [hsq, ha]
      have hadd_eq : ∫ z in Ω, (2 * (‖(U_seq (σ₂ m)).1 z‖ - ‖(D (σ₂ m)).P z‖) ^ 2 + 2 * ‖c (σ₂ m)‖ ^ 2) =
          (∫ z in Ω, 2 * (‖(U_seq (σ₂ m)).1 z‖ - ‖(D (σ₂ m)).P z‖) ^ 2) + ∫ _z in Ω, 2 * ‖c (σ₂ m)‖ ^ 2 :=
        MeasureTheory.integral_add (h1.const_mul 2) hc_i
      change ∫ z in Ω, (‖(U_seq (σ₂ m)).1 z‖ - ‖U_star.1 z‖) ^ 2 ≤
          ∫ z in Ω, (2 * (‖(U_seq (σ₂ m)).1 z‖ - ‖(D (σ₂ m)).P z‖) ^ 2 + 2 * ‖c (σ₂ m)‖ ^ 2) at hm
      rw [hadd_eq, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hm
      nlinarith only [hm, hUseq_Pdiff (σ₂ m)])
    hlimP

private lemma upper_build_one {Ω : Set ℂ} {k a s q H a_ext Hε_e : ℂ → ℝ}
    {U_star : Field} {ε_s_m δ_m c_bd_m C_sh M_P_star : ℝ} {c_m : ℂ}
    (hΩ : SmoothDom Ω) (hU_ok : okS U_star)
    (hεs_pos : 0 < ε_s_m) (hCe : CoeffsOk Ω k a_ext s q H)
    (hHεe_cd : ContDiff ℝ smTop Hε_e)
    (hHεe_eq : ∀ z, Hε_e z = H z + ε_s_m * a_ext z * B U_star z)
    (Dm : WeightData Ω) (hDk : Dm.k = k)
    (hDχ_all : Dm.χ = fun z => ((1 + ε_s_m) * a_ext z)⁻¹)
    (hDP : ∀ z, Dm.P z = U_star.1 z - c_m)
    (uH_m : XSub hΩ Dm)
    (huH_e : ∀ V : XSub hΩ Dm, @inner ℝ (XSub hΩ Dm) _ uH_m V = ∫ z, Hε_e z * comp0 V.1 z ∂μχ Dm)
    (d_m d'_m : Fin Dm.N → ℤ)
    (hopt : ∀ d' : Fin Dm.N → ℤ,
      ‖(∑ i, (d_m i : ℝ) • Gvec hΩ Dm i) - uH_m‖ ^ 2 ≤ ‖(∑ i, (d' i : ℝ) • Gvec hΩ Dm i) - uH_m‖ ^ 2)
    (hY'_norm_sq : ‖(∑ j, (d'_m j : ℝ) • Gvec hΩ Dm j) - uH_m‖ ^ 2 =
      ‖(∑ j, (d_m j : ℝ) • Gvec hΩ Dm j) - uH_m‖ ^ 2 + δ_m)
    (hc_bd_nn : 0 ≤ c_bd_m)
    (hY'_bd : ∀ᵐ z ∂μχ Dm, |comp0 ((∑ j, (d'_m j : ℝ) • Gvec hΩ Dm j) - uH_m).1 z| ≤ c_bd_m)
    (he_eq : ∀ W, okS W → energy Ω k a_ext s q H W = energy Ω k a s q H W)
    (hshift_Dm : energy Ω k a s q H (Dm.P, U_star.2.1, U_star.2.2) ≤
      energy Ω k a s q H U_star + C_sh * ‖c_m‖)
    (hae_pos : ∀ z, 0 < a_ext z)
    (hP_star_bd : ∀ z ∈ closure Ω, ‖U_star.1 z‖ ≤ M_P_star) (hc_lt1 : ‖c_m‖ < 1) :
    ∃ U_m : Field, okS U_m ∧
      energy Ω k a s q H U_m ≤ energy Ω k a s q H U_star + (C_sh * ‖c_m‖ + Real.pi * δ_m + ε_s_m) ∧
      (∫ z in Ω, (B U_m z - Dm.χ z * (comp0 ((∑ j, (d'_m j : ℝ) • Gvec hΩ Dm j) - uH_m).1 z + Hε_e z)) ^ 2 ≤ ε_s_m) ∧
      (∀ z ∈ Ω, ‖U_m.1 z‖ ≤ M_P_star + 1) ∧
      (∫ z in Ω, (‖U_m.1 z‖ - ‖Dm.P z‖) ^ 2 ≤ ε_s_m) := by
  have hlow := fixed_mod_lower_bound hΩ hεs_pos hCe hHεe_cd hHεe_eq
    (contDiff_B hU_ok).continuous.continuousOn Dm hDk hDχ_all uH_m huH_e d_m hopt hU_ok.2.1 hU_ok.2.2
  have hUc_ok : okS (Dm.P, U_star.2.1, U_star.2.2) := ⟨Dm.hP_cd, hU_ok.2.1, hU_ok.2.2⟩
  have hE_c : energy Ω k a_ext s q H (Dm.P, U_star.2.1, U_star.2.2) ≤
      energy Ω k a s q H U_star + C_sh * ‖c_m‖ := by
    rw [he_eq _ hUc_ok]; exact hshift_Dm
  have hlow' : ((1 / 2) * ∫ z in Ω,
      (k z * (dx (fun z => ‖Dm.P z‖) z ^ 2 + dy (fun z => ‖Dm.P z‖) z ^ 2) +
        s z / 4 * (q z - ‖Dm.P z‖ ^ 2) ^ 2 +
        ε_s_m / (1 + ε_s_m) * a_ext z * (B U_star z - H z / a_ext z) ^ 2)) +
      Real.pi * ‖(∑ j, (d_m j : ℝ) • Gvec hΩ Dm j) - uH_m‖ ^ 2 ≤
      energy Ω k a s q H U_star + C_sh * ‖c_m‖ := by
    dsimp only at hlow
    have hz0 : ∫ z in Ω, a_ext z * (B (Dm.P, U_star.2.1, U_star.2.2) z - B U_star z) ^ 2 = 0 := by
      have : ∀ z, B (Dm.P, U_star.2.1, U_star.2.2) z - B U_star z = 0 := fun _ => sub_self _
      simp_rw [this]; simp
    rw [hz0, mul_zero, add_zero] at hlow; exact hlow.trans hE_c
  obtain ⟨Pm, A1m, A2m, hUm_ok, hUm_E, hUm_B, hUm_Pbd, hUm_Pdiff⟩ :=
    fixed_mod_upper_bound hΩ hεs_pos hCe hHεe_cd hHεe_eq
      (contDiff_B hU_ok).continuous.continuousOn Dm hDk hDχ_all uH_m huH_e d'_m hc_bd_nn hY'_bd hεs_pos
  have hB_nn : 0 ≤ (ε_s_m / 2) * ∫ z in Ω, a_ext z * (B (Pm, A1m, A2m) z - B U_star z) ^ 2 :=
    mul_nonneg (by linarith only [hεs_pos]) (integral_nonneg fun z =>
      mul_nonneg (hae_pos z).le (sq_nonneg _))
  exact ⟨(Pm, A1m, A2m), hUm_ok, by
    rw [← he_eq _ hUm_ok]
    have hmul : Real.pi * ‖(∑ j, (d'_m j : ℝ) • Gvec hΩ Dm j) - uH_m‖ ^ 2 =
        Real.pi * ‖(∑ j, (d_m j : ℝ) • Gvec hΩ Dm j) - uH_m‖ ^ 2 + Real.pi * δ_m := by
      rw [hY'_norm_sq]; ring
    linarith only [hUm_E, hlow', hB_nn, hmul],
    hUm_B,
    hUm_Pbd (M_P_star + 1) fun z hz => by
      rw [hDP z]; linarith only [norm_sub_le (U_star.1 z) c_m, hP_star_bd z hz, hc_lt1],
    hUm_Pdiff⟩

private lemma upper_active_high {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h_val : ℝ} {U_star : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU_ok : okS U_star)
    (hH : ∀ z ∈ closure Ω, H z = h_val)
    {z_top : ℂ} (hz_top_in : z_top ∈ Ω) (htop_eq : a z_top * B U_star z_top = 2 * h_val)
    (D0 : ℕ → WeightData Ω) (Hεe0 : ℕ → ℂ → ℝ) (ae0 : ℕ → ℂ → ℝ) (ε0 : ℕ → ℝ)
    (uH0 : ∀ n, XSub hΩ (D0 n)) (d0 : ∀ n, Fin (D0 n).N → ℤ)
    (hε0_t : Tendsto ε0 atTop (𝓝 0))
    (hae_eq0 : ∀ n, ∀ z ∈ closure Ω, ae0 n z = a z)
    (hHεe_eq0 : ∀ n, ∀ z, Hεe0 n z = H z + ε0 n * ae0 n z * B U_star z)
    (hHεe0_lb : ∀ n, ∀ z ∈ closure Ω, h_val ≤ Hεe0 n z)
    (hY_cap0 : ∀ n, (∀ z ∈ closure Ω, 0 ≤ H z + ε0 n * a z * B U_star z) →
      ∀ᵐ z ∂μχ (D0 n), ∀ M : ℝ, 0 ≤ M →
        (∀ i : Fin (D0 n).N, d0 n i ≠ 0 →
          evalCLM hΩ (D0 n) i ((∑ j, (d0 n j : ℝ) • Gvec hΩ (D0 n) j) - uH0 n) ≤ M) →
        comp0 ((∑ j, (d0 n j : ℝ) • Gvec hΩ (D0 n) j) - uH0 n).1 z ≤ M)
    (hY_L2i0 : ∀ n, IntegrableOn
      (fun z => (comp0 ((∑ j, (d0 n j : ℝ) • Gvec hΩ (D0 n) j) - uH0 n).1 z - (a z * B U_star z - H z)) ^ 2) Ω)
    (hY_L20 : ∀ n, ∫ z in Ω,
      (comp0 ((∑ j, (d0 n j : ℝ) • Gvec hΩ (D0 n) j) - uH0 n).1 z - (a z * B U_star z - H z)) ^ 2 ≤ ε0 n)
    (t : ℝ) (ht_pos : 0 < t) (ht_lt : t < h_val) :
    ∀ᶠ n in atTop, ∃ i : Fin (D0 n).N, d0 n i ≠ 0 ∧
      h_val - t < evalCLM hΩ (D0 n) i ((∑ j, (d0 n j : ℝ) • Gvec hΩ (D0 n) j) - uH0 n) := by
  have hcaB : Continuous (fun z => a z * B U_star z) := hc.2.1.continuous.mul (contDiff_B hU_ok).continuous
  obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.isOpen_iff.mp hΩ.1 z_top hz_top_in
  obtain ⟨ρ₂, hρ₂, hρ₂_c⟩ := Metric.continuousAt_iff.mp (hcaB.continuousAt (x := z_top)) (t / 2) (half_pos ht_pos)
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min hρ₁ hρ₂
  have hball_sub : Metric.ball z_top ρ ⊆ Ω := (Metric.ball_subset_ball (min_le_left _ _)).trans hρ₁_sub
  have hvol_pos : 0 < (volume (Metric.ball z_top ρ)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z_top hρ_pos).ne' measure_ball_lt_top.ne
  have hthresh : 0 < (volume (Metric.ball z_top ρ)).toReal * (t / 2) ^ 2 := by positivity
  refine (hε0_t.eventually (gt_mem_nhds hthresh)).mono fun n hn_lt => ?_
  by_contra hno; push Not at hno
  let Yn : XSub hΩ (D0 n) := (∑ j, (d0 n j : ℝ) • Gvec hΩ (D0 n) j) - uH0 n
  have hcap := hY_cap0 n (fun z hz => by
    have hlb := hHεe0_lb n z hz
    rw [hHεe_eq0 n z, hae_eq0 n z hz] at hlb
    linarith only [hlb, ht_pos, ht_lt])
  have hae_le : ∀ᵐ z ∂μχ (D0 n), comp0 Yn.1 z ≤ h_val - t :=
    hcap.mono fun z hz => hz (h_val - t) (by linarith only [ht_lt]) hno
  obtain ⟨χl, hχl, hχlb⟩ := exists_chi_min hΩ (D0 n)
  have hac : volume.restrict Ω ≪ μχ (D0 n) := volume_restrict_ac_much_gen hΩ (D0 n) hχl hχlb
  have hae_ball : ∀ᵐ z ∂(volume.restrict (Metric.ball z_top ρ)), comp0 Yn.1 z ≤ h_val - t :=
    (Measure.restrict_mono hball_sub le_rfl).absolutelyContinuous.ae_le (hac.ae_le hae_le)
  have hae_sq : ∀ᵐ z ∂(volume.restrict (Metric.ball z_top ρ)),
      (t / 2) ^ 2 ≤ (comp0 Yn.1 z - (a z * B U_star z - H z)) ^ 2 :=
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet).and hae_ball).mono fun z ⟨hzb, hzle⟩ => by
      have hlt_c := hρ₂_c (lt_of_lt_of_le (Metric.mem_ball.mp hzb) (min_le_right _ _))
      rw [Real.dist_eq, htop_eq] at hlt_c
      rw [hH z (subset_closure (hball_sub hzb))]
      have hgap : t / 2 ≤ (a z * B U_star z - h_val) - comp0 Yn.1 z := by
        linarith only [neg_le_of_abs_le hlt_c.le, hzle]
      nlinarith only [hgap, ht_pos]
  have hlo : (volume (Metric.ball z_top ρ)).toReal * (t / 2) ^ 2 ≤
      ∫ z in Metric.ball z_top ρ, (comp0 Yn.1 z - (a z * B U_star z - H z)) ^ 2 := by
    calc (volume (Metric.ball z_top ρ)).toReal * (t / 2) ^ 2
        = ∫ _z in Metric.ball z_top ρ, (t / 2) ^ 2 := by rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ ∫ z in Metric.ball z_top ρ, (comp0 Yn.1 z - (a z * B U_star z - H z)) ^ 2 :=
          integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) ((hY_L2i0 n).mono_set hball_sub) hae_sq
  have hle_Ω : ∫ z in Metric.ball z_top ρ, (comp0 Yn.1 z - (a z * B U_star z - H z)) ^ 2 ≤
      ∫ z in Ω, (comp0 Yn.1 z - (a z * B U_star z - H z)) ^ 2 :=
    setIntegral_mono_set (hY_L2i0 n) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hball_sub)
  linarith only [hlo, hle_Ω, hY_L20 n, hn_lt]

private lemma upper_isolated_zero_and_flux {Ω : Set ℂ} {k a s q H a_ext0 : ℂ → ℝ} {h_val : ℝ}
    {U_star : Field} {B_lim B_sm : ℂ → ℝ} {z_star : ℂ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    (hH : ∀ z ∈ closure Ω, H z = h_val)
    (hU_ok : okS U_star)
    (hae_eq0 : ∀ z ∈ closure Ω, a_ext0 z = a z)
    (hBsm_cd : ContDiffOn ℝ smTop B_sm Ω)
    (hBsm_ae : B_sm =ᵐ[volume.restrict Ω] B_lim)
    (haBlim_lp : MemLp (fun z => a z * B_lim z) 2 (volume.restrict Ω))
    (haBsm_nn : ∀ z ∈ Ω, 0 ≤ a z * B_sm z)
    (hBsm_loc : ∀ z₀ ∈ Ω, ∀ r₀ > 0, Metric.closedBall z₀ r₀ ⊆ Ω →
      ∃ U_sm, okS U_sm ∧ (∀ z ∈ Metric.ball z₀ (3 * r₀ / 8), B U_sm z = B_sm z) ∧
        (∀ z ∈ Metric.ball z₀ (3 * r₀ / 8), ‖U_sm.1 z‖ = ‖U_star.1 z‖) ∧
        LocalEL (Metric.ball z₀ (3 * r₀ / 8)) k a s q H U_sm)
    (hz_star_Ω : z_star ∈ Ω)
    (hz_star_fr : z_star ∈ frontier {z ∈ Ω | a z * B_sm z = 0}) :
    ∃ (r : ℝ) (m : ℕ), 0 < r ∧ 1 ≤ m ∧ Metric.closedBall z_star r ⊆ Ω ∧
      U_star.1 z_star = 0 ∧
      (∀ z ∈ Metric.closedBall z_star r, z ≠ z_star → U_star.1 z ≠ 0) ∧
      IntegrableOn (fun z => a z * B_sm z) Ω ∧
      a z_star * B_sm z_star = 0 ∧
      (∀ ζ : ℂ → ℝ, ContDiff ℝ smTop ζ → HasCompactSupport ζ → (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
        (∀ z ∈ Metric.closedBall z_star (r / 2), ζ z = 1) →
        tsupport ζ ⊆ Metric.ball z_star (3 * r / 4) →
        ∫ z in Ω, ((a_ext0 z)⁻¹ * ζ z * (a z * B_sm z) -
          (dx (fun z => (k z * ‖U_star.1 z‖ ^ 2)⁻¹ * dx ζ z) z +
           dy (fun z => (k z * ‖U_star.1 z‖ ^ 2)⁻¹ * dy ζ z) z) * (a z * B_sm z)) =
          2 * Real.pi * -(m : ℝ)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top⟩
  let Z : Set ℂ := {z ∈ Ω | a z * B_sm z = 0}
  obtain ⟨ρ_s, hρ_s, hρ_s_sub⟩ := Metric.isOpen_iff.mp hΩ.1 z_star hz_star_Ω
  let r_s : ℝ := ρ_s / 2
  have hr_s_pos : 0 < r_s := half_pos hρ_s
  have hrad_le1 : r_s / 4 ≤ 3 * r_s / 8 := by linarith only [hr_s_pos]
  have hrad_le2 : 3 * r_s / 8 ≤ r_s := by linarith only [hr_s_pos]
  have hcl_rs : Metric.closedBall z_star r_s ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hρ_s)).trans hρ_s_sub
  obtain ⟨U_sm, hUsm_ok, hBsm_eq, hPsm_eq, hel_sm⟩ := hBsm_loc z_star hz_star_Ω r_s hr_s_pos hcl_rs
  have hdom_loc : SmoothDom (Metric.ball z_star (r_s / 4)) := smoothDom_ball z_star (by positivity)
  have hcl_loc_big : Metric.closedBall z_star (r_s / 4) ⊆ Metric.ball z_star (3 * r_s / 8) :=
    Metric.closedBall_subset_ball (by linarith only [hr_s_pos])
  have hbig_sub_Ω : Metric.ball z_star (3 * r_s / 8) ⊆ Ω :=
    (Metric.ball_subset_ball hrad_le2).trans (Metric.ball_subset_closedBall.trans hcl_rs)
  have hloc_sub_big : Metric.ball z_star (r_s / 4) ⊆ Metric.ball z_star (3 * r_s / 8) :=
    Metric.ball_subset_ball hrad_le1
  have hloc_sub_Ω : Metric.ball z_star (r_s / 4) ⊆ Ω := hloc_sub_big.trans hbig_sub_Ω
  have hcl_loc_Ω : closure (Metric.ball z_star (r_s / 4)) ⊆ Ω :=
    Metric.closure_ball_subset_closedBall.trans (hcl_loc_big.trans hbig_sub_Ω)
  have hc_loc : CoeffsOk (Metric.ball z_star (r_s / 4)) k a s q H :=
    ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
      fun z hz => hc.2.2.2.2.2 z (subset_closure (hcl_loc_Ω hz))⟩
  have hdx_zero_of_nmem : ∀ (f : ℂ → ℝ) (z : ℂ), z ∉ tsupport f → dx f z = 0 := fun f z hnt => by
    have hq : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
    have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa only [Complex.ofReal_zero, add_zero] using
        (tendsto_const_nhds (x := z)).add (Complex.continuous_ofReal.tendsto 0)
    have heq : (fun t : ℝ => f (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := ht.eventually hq
    dsimp [dx]; rw [heq.deriv_eq, deriv_const]
  have hdy_zero_of_nmem : ∀ (f : ℂ → ℝ) (z : ℂ), z ∉ tsupport f → dy f z = 0 := fun f z hnt => by
    have hq : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
    have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
        (tendsto_const_nhds (x := z)).add ((tendsto_const_nhds (x := Complex.I)).mul (Complex.continuous_ofReal.tendsto 0))
    have heq : (fun t : ℝ => f (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := ht.eventually hq
    dsimp [dy]; rw [heq.deriv_eq, deriv_const]
  have hel_loc : LocalEL (Metric.ball z_star (r_s / 4)) k a s q H U_sm :=
    ⟨fun Q hQ hcs hts => by
      have hts_big : tsupport Q ⊆ Metric.ball z_star (3 * r_s / 8) := hts.trans hloc_sub_big
      rw [← setIntegral_eq_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hloc_sub_big
        fun z _ hb => by
          have hnt : z ∉ tsupport Q := fun hm => hb (hts hm)
          have hQ0 : Q z = 0 := image_eq_zero_of_notMem_tsupport hnt
          have hq : Q =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
          have hcx0 : covX (Q, U_sm.2.1, U_sm.2.2) z = 0 := by
            have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
              simpa only [Complex.ofReal_zero, add_zero] using
                (tendsto_const_nhds (x := z)).add (Complex.continuous_ofReal.tendsto 0)
            have heq : (fun t : ℝ => Q (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := ht.eventually hq
            dsimp [covX]; rw [heq.deriv_eq, deriv_const, hQ0]; simp
          have hcy0 : covY (Q, U_sm.2.1, U_sm.2.2) z = 0 := by
            have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
              simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
                (tendsto_const_nhds (x := z)).add ((tendsto_const_nhds (x := Complex.I)).mul (Complex.continuous_ofReal.tendsto 0))
            have heq : (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := ht.eventually hq
            dsimp [covY]; rw [heq.deriv_eq, deriv_const, hQ0]; simp
          simp [hQ0, hcx0, hcy0]]
      exact hel_sm.hfvP Q hQ hcs hts_big,
     fun z hz => hel_sm.hdxY z (hloc_sub_big hz),
     fun z hz => hel_sm.hdyY z (hloc_sub_big hz)⟩
  have hZloc_fr : z_star ∈ frontier {z ∈ Metric.ball z_star (r_s / 4) | a z * B U_sm z = 0} := by
    have hZ_eq : ∀ z ∈ Metric.ball z_star (r_s / 4), a z * B U_sm z = a z * B_sm z := fun z hz => by
      rw [hBsm_eq z (hloc_sub_big hz)]
    have h0 : a z_star * B_sm z_star = 0 := by
      have hc_at : ContinuousAt (fun w => a w * B_sm w) z_star :=
        (hc.2.1.continuous.continuousOn.mul hBsm_cd.continuousOn).continuousAt (hΩ.1.mem_nhds hz_star_Ω)
      by_contra hne
      obtain ⟨δ', hδ', hδ'_c⟩ := Metric.continuousAt_iff.mp hc_at (|a z_star * B_sm z_star| / 2)
        (half_pos (abs_pos.mpr hne))
      obtain ⟨w, hw_Z, hw_b⟩ := Metric.mem_closure_iff.mp hz_star_fr.1 δ' hδ'
      have hd := hδ'_c (by rwa [dist_comm] : dist w z_star < δ')
      rw [Real.dist_eq, hw_Z.2, zero_sub, abs_neg] at hd
      linarith only [hd, abs_pos.mpr hne]
    refine ⟨subset_closure ⟨Metric.mem_ball_self (by positivity), by
        rw [hZ_eq _ (Metric.mem_ball_self (by positivity)), h0]⟩, fun hi => ?_⟩
    obtain ⟨ρ', hρ', hsub'⟩ := Metric.isOpen_iff.mp isOpen_interior z_star hi
    have hsub_Z : Metric.ball z_star (min ρ' (r_s / 4)) ⊆ Z := fun w hw =>
      ⟨hloc_sub_Ω (Metric.ball_subset_ball (min_le_right _ _) hw), by
        have h := (interior_subset (hsub' (Metric.ball_subset_ball (min_le_left _ _) hw))).2
        rwa [hZ_eq w (Metric.ball_subset_ball (min_le_right _ _) hw)] at h⟩
    exact hz_star_fr.2 (mem_interior.mpr ⟨_, hsub_Z, Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hρ' (by positivity))⟩)
  have hex_P1 : ∃ z₁ ∈ Metric.ball z_star (r_s / 4), U_sm.1 z₁ ≠ 0 := by
    by_contra hno; push Not at hno
    have hconst : ∀ z ∈ Metric.ball z_star (r_s / 4), Yfield a H U_sm z = Yfield a H U_sm z_star := fun z hz =>
      const_on_open_connected_of_grad_zero Metric.isOpen_ball
      ((convex_ball z_star (r_s / 4)).isConnected ⟨z_star, Metric.mem_ball_self (by positivity)⟩)
      (contDiff_Yfield hc_loc hUsm_ok)
      (fun w hw => by rw [hel_loc.hdxY w hw, hno w hw]; simp)
      (fun w hw => by rw [hel_loc.hdyY w hw, hno w hw]; simp)
      hz (Metric.mem_ball_self (by positivity))
    have h0 : a z_star * B U_sm z_star = 0 :=
      (isClosed_eq (hc.2.1.continuous.mul (contDiff_B hUsm_ok).continuous) continuous_const).closure_subset_iff.mpr
        (fun _ (h : _ ∈ {z ∈ Metric.ball z_star (r_s / 4) | a z * B U_sm z = 0}) => h.2) hZloc_fr.1
    have hsub_Z : Metric.ball z_star (r_s / 4) ⊆ {z ∈ Metric.ball z_star (r_s / 4) | a z * B U_sm z = 0} :=
      fun z hz => ⟨hz, by
        have hcz := hconst z hz; dsimp [Yfield] at hcz
        rw [hH z (subset_closure (hloc_sub_Ω hz)), hH z_star (subset_closure hz_star_Ω)] at hcz
        linarith only [hcz, h0]⟩
    exact hZloc_fr.2 (mem_interior.mpr ⟨_, hsub_Z, Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩)
  obtain ⟨z₁, hz₁, hP₁⟩ := hex_P1
  obtain ⟨hPsm_z0, r, m, hr_pos, hm_ge1, hcl_r_loc, hPsm_nz, hflux⟩ :=
    zero_set_isolated_neg_deg_local hdom_loc hc_loc
      (fun z hz => hH z (subset_closure (hcl_loc_Ω hz)))
      hUsm_ok hel_loc (fun z hz => by
        rw [hBsm_eq z (hloc_sub_big hz)]; exact haBsm_nn z (hloc_sub_Ω hz))
      hz₁ hP₁ (Metric.mem_ball_self (by positivity)) hZloc_fr
  have hcl_r_big : Metric.closedBall z_star r ⊆ Metric.ball z_star (3 * r_s / 8) :=
    hcl_r_loc.trans (Metric.ball_subset_closedBall.trans hcl_loc_big)
  have hcl_r_Ω : Metric.closedBall z_star r ⊆ Ω := hcl_r_big.trans hbig_sub_Ω
  have hP_z0 : U_star.1 z_star = 0 := norm_eq_zero.mp (by
    rw [← hPsm_eq z_star (Metric.mem_ball_self (by positivity)), hPsm_z0, norm_zero])
  have hP_nz : ∀ z ∈ Metric.closedBall z_star r, z ≠ z_star → U_star.1 z ≠ 0 := fun z hz hne =>
    norm_ne_zero_iff.mp (by
      rw [← hPsm_eq z (hcl_r_big hz)]; exact norm_ne_zero_iff.mpr (hPsm_nz z hz hne))
  let Y_lim : ℂ → ℝ := fun z => a z * B_sm z
  have hYlim_cd_loc : ContDiffOn ℝ smTop Y_lim (Metric.ball z_star r) :=
    (hc.2.1.mul (contDiff_B hUsm_ok)).contDiffOn.congr fun z hz => by
      dsimp [Y_lim]; rw [hBsm_eq z (hcl_r_big (Metric.ball_subset_closedBall hz))]
  have hYlim_i : IntegrableOn Y_lim Ω :=
    (haBlim_lp.integrable one_le_two).congr (hBsm_ae.symm.mono fun z hz => by dsimp [Y_lim]; rw [hz])
  have hYlim_z0 : Y_lim z_star = 0 := by
    dsimp [Y_lim]; rw [← hBsm_eq z_star (Metric.mem_ball_self (by positivity))]
    exact (isClosed_eq (hc.2.1.continuous.mul (contDiff_B hUsm_ok).continuous) continuous_const).closure_subset_iff.mpr
      (fun _ (h : _ ∈ {z ∈ Metric.ball z_star (r_s / 4) | a z * B U_sm z = 0}) => h.2) hZloc_fr.1
  refine ⟨r, m, hr_pos, hm_ge1, hcl_r_Ω, hP_z0, hP_nz, hYlim_i, hYlim_z0,
    fun ζ hζ_cd _ _ hζ_one hζ_ts => ?_⟩
  have heq_a : ∫ z in Ω, ((a_ext0 z)⁻¹ * ζ z * Y_lim z -
      (dx (fun z => (k z * ‖U_star.1 z‖ ^ 2)⁻¹ * dx ζ z) z +
       dy (fun z => (k z * ‖U_star.1 z‖ ^ 2)⁻¹ * dy ζ z) z) * Y_lim z) =
      ∫ z in Ω, ((a z)⁻¹ * ζ z * Y_lim z -
      (dx (fun z => (k z * ‖U_star.1 z‖ ^ 2)⁻¹ * dx ζ z) z +
       dy (fun z => (k z * ‖U_star.1 z‖ ^ 2)⁻¹ * dy ζ z) z) * Y_lim z) :=
    setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by rw [hae_eq0 z (subset_closure hz)]
  rw [heq_a]
  have hibp := flux_ibp_of_contDiffOn hΩ ⟨hc.1, hc.2.1, hc.2.1, hc.2.1, hc.2.1,
    fun z hz => ⟨(hc.2.2.2.2.2 z hz).1, (hc.2.2.2.2.2 z hz).2.1, (hc.2.2.2.2.2 z hz).2.1, (hc.2.2.2.2.2 z hz).2.1⟩⟩
    hU_ok.1 hr_pos hcl_r_Ω hP_nz hYlim_cd_loc hζ_cd hζ_one hζ_ts
  rw [hibp]
  have hts_loc : tsupport ζ ⊆ Metric.ball z_star (r_s / 4) :=
    hζ_ts.trans ((Metric.ball_subset_ball (by linarith only [hr_pos])).trans (Metric.ball_subset_closedBall.trans hcl_r_loc))
  rw [setIntegral_eq_of_zero hΩ.1.measurableSet Metric.isOpen_ball.measurableSet hloc_sub_Ω
    (fun z _ hb => by
      have hnt : z ∉ tsupport ζ := fun hm => hb (hts_loc hm)
      simp [image_eq_zero_of_notMem_tsupport hnt, hdx_zero_of_nmem ζ z hnt, hdy_zero_of_nmem ζ z hnt])]
  have hrew : ∫ z in Metric.ball z_star (r_s / 4), ((a z)⁻¹ * Y_lim z * ζ z +
      (dx Y_lim z * dx ζ z + dy Y_lim z * dy ζ z) / (k z * ‖U_star.1 z‖ ^ 2)) =
      ∫ z in Metric.ball z_star (r_s / 4), (B U_sm z * ζ z +
      (dx (fun w => a w * B U_sm w) z * dx ζ z + dy (fun w => a w * B U_sm w) z * dy ζ z) / (k z * ‖U_sm.1 z‖ ^ 2)) :=
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => by
      have hbz : z ∈ Metric.ball z_star (3 * r_s / 8) := hloc_sub_big hz
      have hev_eq : Y_lim =ᶠ[𝓝 z] fun w => a w * B U_sm w :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hbz) fun w hw => by
          dsimp [Y_lim]; rw [hBsm_eq w hw]
      have hdx_eq : dx Y_lim z = dx (fun w => a w * B U_sm w) z := by
        have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
          simpa only [Complex.ofReal_zero, add_zero] using
            (tendsto_const_nhds (x := z)).add (Complex.continuous_ofReal.tendsto 0)
        have heq : (fun t : ℝ => Y_lim (z + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => a (z + (t : ℂ)) * B U_sm (z + (t : ℂ)) := ht.eventually hev_eq
        exact heq.deriv_eq
      have hdy_eq : dy Y_lim z = dy (fun w => a w * B U_sm w) z := by
        have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
            (tendsto_const_nhds (x := z)).add ((tendsto_const_nhds (x := Complex.I)).mul (Complex.continuous_ofReal.tendsto 0))
        have heq : (fun t : ℝ => Y_lim (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => a (z + Complex.I * (t : ℂ)) * B U_sm (z + Complex.I * (t : ℂ)) := ht.eventually hev_eq
        exact heq.deriv_eq
      dsimp [Y_lim]; rw [← hBsm_eq z hbz,
        inv_mul_cancel_left₀ (hc.2.2.2.2.2 z (subset_closure (hbig_sub_Ω hbz))).2.1.ne',
        hdx_eq, hdy_eq, hPsm_eq z hbz]
  rw [hrew]
  exact hflux ζ hζ_cd (fun z hz => hζ_one z (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz)))
    (fun z hz => image_eq_zero_of_notMem_tsupport fun ht => by
      have := Metric.mem_ball.mp (hζ_ts ht); rw [dist_eq_norm] at this; linarith only [this, hz])

private lemma upper_finish_contra {Ω : Set ℂ} {k a s q H a_ext0 : ℂ → ℝ} {h_val C_Y' M_aB : ℝ}
    {U_star : Field} {B_lim B_sm : ℂ → ℝ} {z_lim : ℂ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h_val)
    (hh_pos : 0 < h_val) (hU_ok : okS U_star)
    (hmin : ∀ W, okS W → energy Ω k a s q H U_star ≤ energy Ω k a s q H W)
    (hmb1 : ∀ z ∈ closure Ω, |a z * B U_star z - H z| ≤ h_val)
    (ha_ext0_pos : ∀ z, 0 < a_ext0 z)
    (ha_ext0_eq : ∀ z ∈ closure Ω, a_ext0 z = a z)
    (hCe0_a : ContDiff ℝ smTop a_ext0)
    (haB_bd : ∀ z ∈ closure Ω, |a z * B U_star z| ≤ M_aB)
    (hCY'_nn : 0 ≤ C_Y') (hMaB_nn : 0 ≤ M_aB)
    (D2 : ℕ → WeightData Ω) (Hε2 : ℕ → ℂ → ℝ) (ae2 : ℕ → ℂ → ℝ)
    (uH2 : ∀ m, XSub hΩ (D2 m)) (d'2 : ∀ m, Fin (D2 m).N → ℤ)
    (c2 : ℕ → ℂ) (ε2 c_bd2 δ2 hε_bd2 : ℕ → ℝ)
    (U2 : ℕ → Field) (η2 : ℕ → ℝ)
    (M_P_bd E_max_bd : ℝ)
    (hU2_ok : ∀ m, okS (U2 m)) (hU2_Pbd : ∀ m, ∀ z ∈ Ω, ‖(U2 m).1 z‖ ≤ M_P_bd)
    (hU2_E_max : ∀ m, energy Ω k a s q H (U2 m) ≤ E_max_bd)
    (hη2_nn : ∀ m, 0 ≤ η2 m) (hη2_t : Tendsto η2 atTop (𝓝 0))
    (hU2_E : ∀ m, energy Ω k a s q H (U2 m) ≤ energy Ω k a s q H U_star + η2 m)
    (hBlim_lp : MemLp B_lim 2 (volume.restrict Ω))
    (hB_weak : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
      Tendsto (fun m => ∫ z in Ω, B (U2 m) z * g z) atTop (𝓝 (∫ z in Ω, B_lim z * g z)))
    (hBsm_cd : ContDiffOn ℝ smTop B_sm Ω) (hBsm_ae : B_sm =ᵐ[volume.restrict Ω] B_lim)
    (haBlim_lp : MemLp (fun z => a z * B_lim z) 2 (volume.restrict Ω))
    (haBsm_nn : ∀ z ∈ Ω, 0 ≤ a z * B_sm z) (hz_lim_in : z_lim ∈ Ω) (haBsm_zlim : a z_lim * B_sm z_lim = 0)
    (hBsm_loc : ∀ z₀ ∈ Ω, ∀ r₀ > 0, Metric.closedBall z₀ r₀ ⊆ Ω →
      ∃ U_sm, okS U_sm ∧ (∀ z ∈ Metric.ball z₀ (3 * r₀ / 8), B U_sm z = B_sm z) ∧
        (∀ z ∈ Metric.ball z₀ (3 * r₀ / 8), ‖U_sm.1 z‖ = ‖U_star.1 z‖) ∧
        LocalEL (Metric.ball z₀ (3 * r₀ / 8)) k a s q H U_sm)
    (hε2_pos : ∀ m, 0 < ε2 m) (hε2_t : Tendsto ε2 atTop (𝓝 0))
    (hc2_t : Tendsto (fun m => ‖c2 m‖) atTop (𝓝 0))
    (hhsup_bd2 : ∀ m, ∀ z ∈ closure Ω, |H z + ε2 m * a z * B U_star z| ≤ hε_bd2 m)
    (hc_bd2_def : ∀ m, c_bd2 m = hε_bd2 m + δ2 m / 2)
    (hc_bd2_t : Tendsto c_bd2 atTop (𝓝 h_val))
    (hδ2_nn : ∀ m, 0 ≤ δ2 m) (hδ2_t : Tendsto δ2 atTop (𝓝 0))
    (hDk2 : ∀ m, (D2 m).k = k)
    (hDχ2 : ∀ m, ∀ z ∈ closure Ω, (D2 m).χ z = ((1 + ε2 m) * a z)⁻¹)
    (hDP2 : ∀ m, (D2 m).P = fun z => U_star.1 z - c2 m)
    (huH2 : ∀ m, ∀ V : XSub hΩ (D2 m), @inner ℝ (XSub hΩ (D2 m)) _ (uH2 m) V =
      ∫ z, (H z + ε2 m * a z * B U_star z) * comp0 V.1 z ∂μχ (D2 m))
    (hdiff2 : ∀ m (j l : Fin (D2 m).N),
      2 * ((evalCLM hΩ (D2 m) j ((∑ i, (d'2 m i : ℝ) • Gvec hΩ (D2 m) i) - uH2 m) + c_bd2 m) -
           (evalCLM hΩ (D2 m) l ((∑ i, (d'2 m i : ℝ) • Gvec hΩ (D2 m) i) - uH2 m) + c_bd2 m)) +
        Gmat hΩ (D2 m) j j + Gmat hΩ (D2 m) l l - 2 * Gmat hΩ (D2 m) j l ≥ -δ2 m)
    (hsingle2 : ∀ m (j : Fin (D2 m).N), d'2 m j ≠ 0 →
      Gmat hΩ (D2 m) j j + 2 * evalCLM hΩ (D2 m) j ((∑ i, (d'2 m i : ℝ) • Gvec hΩ (D2 m) i) - uH2 m) ≥ -δ2 m)
    (hGdiag2 : ∀ m (j : Fin (D2 m).N), d'2 m j ≠ 0 → Gmat hΩ (D2 m) j j ≤ 2 * c_bd2 m)
    (hY'_bd2 : ∀ m, ∀ᵐ z ∂μχ (D2 m), |comp0 ((∑ i, (d'2 m i : ℝ) • Gvec hΩ (D2 m) i) - uH2 m).1 z| ≤ c_bd2 m)
    (hY'_norm2 : ∀ m, ‖(∑ i, (d'2 m i : ℝ) • Gvec hΩ (D2 m) i) - uH2 m‖ ≤ C_Y')
    (hHεe_eq2 : ∀ m z, Hε2 m z = H z + ε2 m * ae2 m z * B U_star z)
    (hae2_eq : ∀ m, ∀ z ∈ closure Ω, ae2 m z = a z)
    (hY'_l2_weak : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
      Tendsto (fun m => ∫ z in Ω, g z * (comp0 ((∑ i, (d'2 m i : ℝ) • Gvec hΩ (D2 m) i) - uH2 m).1 z + Hε2 m z)) atTop
        (𝓝 (∫ z in Ω, g z * (a z * B_lim z)))) :
    False := by
  obtain ⟨w_fr, hw_fr⟩ := frontier_nonempty_of_smoothDom hΩ
  have hbdy := boundary_exp_test hΩ hc hH hh_pos hU_ok hmin hU2_ok hU2_Pbd hU2_E_max
    hη2_nn hη2_t hU2_E hBlim_lp hB_weak hw_fr one_pos
  have hex_hi : ∃ z_hi ∈ Ω, 0 < a z_hi * B_sm z_hi := by
    by_contra hno; push Not at hno
    refine hbdy ((ae_restrict_mem (hΩ.1.measurableSet.inter measurableSet_ball)).and
      ((Measure.restrict_mono Set.inter_subset_left le_rfl).absolutelyContinuous.ae_le hBsm_ae) |>.mono ?_)
    intro z ⟨⟨hzΩ, _⟩, heq⟩
    rw [← heq]; linarith only [hno z hzΩ, hh_pos]
  obtain ⟨z_hi, hz_hi_Ω, hz_hi_pos⟩ := hex_hi
  let Z : Set ℂ := {z ∈ Ω | a z * B_sm z = 0}
  have hZ_rel : IsOpen (Ω \ Z) := by
    have : Ω \ Z = Ω ∩ (fun z => a z * B_sm z) ⁻¹' {0}ᶜ := by
      ext z; simp only [Z, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_compl_iff, Set.mem_singleton_iff]; tauto
    rw [this]; exact (hc.2.1.continuous.continuousOn.mul hBsm_cd.continuousOn).isOpen_inter_preimage hΩ.1 isOpen_compl_singleton
  obtain ⟨z_star, hz_star_Ω, hz_star_fr⟩ := exists_frontier_in_open_connected hΩ.1 hΩ.2.1
    (Z := Z) (fun _ h => h.1) ⟨z_lim, hz_lim_in, haBsm_zlim⟩ ⟨z_hi, hz_hi_Ω, fun ⟨_, h0⟩ => by linarith only [hz_hi_pos, h0]⟩ hZ_rel
  obtain ⟨r, m, hr_pos, hm_ge1, hcl_r_Ω, hP_z0, hP_nz, hYlim_i, hYlim_z0, hflux_lim⟩ :=
    upper_isolated_zero_and_flux hΩ hc hH hU_ok ha_ext0_eq hBsm_cd hBsm_ae haBlim_lp haBsm_nn hBsm_loc
      hz_star_Ω hz_star_fr
  let Y_lim : ℂ → ℝ := fun z => a z * B_sm z
  exact cluster_contradiction_core hΩ hc hh_pos hCe0_a
    ha_ext0_pos ha_ext0_eq hU_ok.1 hr_pos hm_ge1 hcl_r_Ω hP_z0 hP_nz
    hYlim_i (hc.2.1.continuous.continuousOn.mul hBsm_cd.continuousOn) haBsm_nn hYlim_z0 hflux_lim
    hCY'_nn hMaB_nn D2 (fun m z => H z + ε2 m * a z * B U_star z)
    uH2 d'2 c2 ε2 c_bd2 δ2 hε2_pos hε2_t hc2_t
    (fun m => (hc.2.2.2.2.1.continuous.add ((continuous_const.mul hc.2.1.continuous).mul (contDiff_B hU_ok).continuous)).continuousOn)
    (fun m z hz => by
      rw [hH z hz]; have := hmb1 z hz; rw [hH z hz] at this
      nlinarith only [hh_pos, hε2_pos m, neg_le_of_abs_le this])
    (fun m z hz => by
      have h1 := (le_abs_self _).trans (hhsup_bd2 m z hz)
      rw [hc_bd2_def m]; linarith only [h1, hδ2_nn m])
    (fun m z hz => by
      rw [hH z hz, show h_val + ε2 m * a z * B U_star z - h_val = ε2 m * (a z * B U_star z) by ring,
        abs_mul, abs_of_pos (hε2_pos m)]
      exact mul_le_mul_of_nonneg_left (haB_bd z hz) (hε2_pos m).le)
    hc_bd2_t hδ2_nn hδ2_t hDk2 hDχ2 hDP2 huH2 hdiff2 hsingle2 hGdiag2 hY'_bd2 hY'_norm2
    (fun g hg_cd _ _ => by
      have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top⟩
      have hg_lp : MemLp g 2 (volume.restrict Ω) := by
        obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hg_cd.continuous.continuousOn
        exact MemLp.of_bound hg_cd.continuous.aestronglyMeasurable (max M 0)
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _))
      have ht := hY'_l2_weak g hg_lp
      have heq_r : ∫ z in Ω, g z * (a z * B_lim z) = ∫ z in Ω, g z * Y_lim z :=
        integral_congr_ae (hBsm_ae.symm.mono fun z hz => by dsimp [Y_lim]; rw [hz])
      rw [heq_r] at ht
      refine ht.congr fun m => ?_
      exact integral_congr_ae ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
        dsimp only; rw [hHεe_eq2 m z, hae2_eq m z (subset_closure hz)]))

/-! ### `MB2` Strict Upper Bound: `a z * B U_star z < 2 * h_val` on `closure Ω` -/

theorem mb2_strict_upper {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h_val : ℝ} {U_star : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    (hH : ∀ z ∈ closure Ω, H z = h_val) (hh_pos : 0 < h_val)
    (hU_ok : okS U_star)
    (hmin : ∀ W, okS W → energy Ω k a s q H U_star ≤ energy Ω k a s q H W) :
    ∀ z ∈ closure Ω, a z * B U_star z < 2 * h_val := by
  have hmb1 := mb1_pointwise_barrier hΩ hc hU_ok hmin hh_pos.le
    (fun z hz => by rw [hH z hz, abs_of_pos hh_pos])
  have hle_cl : ∀ z ∈ closure Ω, a z * B U_star z ≤ 2 * h_val := fun z hz => by
    have := hmb1 z hz; rw [hH z hz] at this; linarith [le_of_abs_le this]
  have hfr_eq : ∀ z ∈ frontier Ω, a z * B U_star z = h_val := fun z hz => by
    have := Yfield_zero_on_frontier hΩ hc hU_ok hmin z hz
    dsimp [Yfield] at this; rw [hH z (frontier_subset_closure hz)] at this; linarith
  intro z_top hz_top
  refine lt_of_le_of_ne (hle_cl z_top hz_top) fun htop_eq => ?_
  have hz_top_in : z_top ∈ Ω := by
    by_contra hn
    have hfr : z_top ∈ frontier Ω := ⟨hz_top, by rwa [hΩ.1.interior_eq]⟩
    linarith [hfr_eq z_top hfr, htop_eq, hh_pos]
  -- Uniform coefficient & `U_star` bounds on compact nonempty `closure Ω`
  have hcl_ne : (closure Ω).Nonempty := ⟨z_top, hz_top⟩
  have hvol_lt : volume Ω < ⊤ := (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top
  have hvol_fin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
  obtain ⟨z_am, hz_am, ha_min⟩ := hΩ.2.2.1.exists_isMinOn hcl_ne hc.2.1.continuous.continuousOn
  let a_lo : ℝ := a z_am
  have ha_lo_pos : 0 < a_lo := (hc.2.2.2.2.2 z_am hz_am).2.1
  have ha_lo_bd : ∀ z ∈ closure Ω, a_lo ≤ a z := fun z hz => ha_min hz
  obtain ⟨Ma0, hMa0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.2.1.continuous.continuousOn
  let a_hi : ℝ := max Ma0 a_lo
  have ha_hi_pos : 0 < a_hi := lt_of_lt_of_le ha_lo_pos (le_max_right _ _)
  have ha_hi_bd : ∀ z ∈ closure Ω, a z ≤ a_hi := fun z hz =>
    (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMa0 z hz : |a z| ≤ Ma0).trans (le_max_left _ _))
  obtain ⟨Mk0, hMk0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.1.continuous.continuousOn
  let k_hi : ℝ := max Mk0 1
  have hk_hi_pos : 0 < k_hi := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hk_hi_bd : ∀ z ∈ closure Ω, k z ≤ k_hi := fun z hz =>
    (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMk0 z hz : |k z| ≤ Mk0).trans (le_max_left _ _))
  obtain ⟨MaB0, hMaB0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn
    (hc.2.1.continuous.mul (contDiff_B hU_ok).continuous).continuousOn
  let M_aB : ℝ := max MaB0 0
  have haB_bd : ∀ z ∈ closure Ω, |a z * B U_star z| ≤ M_aB := fun z hz =>
    (by simpa [Real.norm_eq_abs] using hMaB0 z hz : |a z * B U_star z| ≤ MaB0).trans (le_max_left _ _)
  obtain ⟨MP0, hMP0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hU_ok.1.continuous.continuousOn
  let M_P_star : ℝ := max MP0 0
  have hP_star_bd : ∀ z ∈ closure Ω, ‖U_star.1 z‖ ≤ M_P_star := fun z hz =>
    (hMP0 z hz).trans (le_max_left _ _)
  obtain ⟨L_P, hLP_pos, hLP_lip⟩ := exists_global_lipschitz_on_closure hΩ hU_ok.1
  obtain ⟨C_sh, hCsh_nn, hshift_le⟩ := energy_shift_linear_le hΩ hc hU_ok
  -- Bundle sequence with `ε n = 1 / (n + 1)`
  let ε0 : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε0_pos : ∀ n, 0 < ε0 n := fun n => by dsimp [ε0]; positivity
  have hε0_le1 : ∀ n, ε0 n ≤ 1 := fun n => by
    dsimp [ε0]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε0_t : Tendsto ε0 atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpack := fun n => mk2_mb2_bundle_ext hΩ hc hU_ok hmin (hε0_pos n) (hε0_pos n) (hε0_pos n)
  choose ae0 Hεe0 hε0_bd c0 D0 uH0 d0 hCe0 hHεe_cd0 hae_pos0 hae_eq0 hHεe_eq0 he_eq0
    hhsup_nn0 hhsup_bd0 hhsup_bd_e0 hhsup_h0 _ hc_lt0 hDk0 hDχ_all0 hDχ0 hDP0 huH_e0 huH0
    hopt0 hsingle0 hpair0 hact0 hY_bd0 hY_cap0 hY_en0 hY_L2i0 hY_L20 using hpack
  have hhε0_t : Tendsto hε0_bd atTop (𝓝 h_val) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (hε0_t.mul_const M_aB)) (fun n => ?_) (fun n => ?_)
    · obtain ⟨w, hw⟩ := frontier_nonempty_of_smoothDom hΩ
      have h1 := hhsup_bd0 n w (frontier_subset_closure hw)
      dsimp only at h1
      rw [hH w (frontier_subset_closure hw), mul_assoc, hfr_eq w hw] at h1
      nlinarith [le_abs_self (h_val + ε0 n * h_val), hε0_pos n, hh_pos]
    · have := hhsup_h0 n h_val M_aB hH haB_bd; rwa [abs_of_pos hh_pos] at this
  have hHεe0_lb : ∀ n, ∀ z ∈ closure Ω, h_val ≤ Hεe0 n z := fun n z hz => by
    rw [hHεe_eq0 n z, hae_eq0 n z hz, hH z hz, mul_assoc]
    have hnn : 0 ≤ a z * B U_star z := by
      have := hmb1 z hz; rw [hH z hz] at this; linarith [neg_le_of_abs_le this]
    nlinarith [hε0_pos n, hnn]
  -- Active sites approach value `h_val` near `z_top`
  have hex_active_high := fun t ht_pos ht_lt =>
    upper_active_high hΩ hc hU_ok hH hz_top_in htop_eq D0 Hεe0 ae0 ε0 uH0 d0
      hε0_t hae_eq0 hHεe_eq0 hHεe0_lb hY_cap0 hY_L2i0 hY_L20 t ht_pos ht_lt
  -- Shift past `N₀` so an active site with `y > h_val / 2` always exists, then pick the maximizer
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hex_active_high (h_val / 2) (half_pos hh_pos) (half_lt_self hh_pos))
  let n₀ : ℕ → ℕ := fun m => m + N₀
  have hS_ne : ∀ m, (Finset.univ.filter (fun i : Fin (D0 (n₀ m)).N => d0 (n₀ m) i ≠ 0)).Nonempty := fun m => by
    obtain ⟨i, hi, _⟩ := hN₀ (n₀ m) (Nat.le_add_left _ _)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let y0 : ∀ n, Fin (D0 n).N → ℝ := fun n i =>
    evalCLM hΩ (D0 n) i ((∑ j, (d0 n j : ℝ) • Gvec hΩ (D0 n) j) - uH0 n)
  have hmax_ex := fun m => Finset.exists_max_image _ (y0 (n₀ m)) (hS_ne m)
  choose i_star hi_mem hi_max using hmax_ex
  have hi_ne : ∀ m, d0 (n₀ m) (i_star m) ≠ 0 := fun m => (Finset.mem_filter.mp (hi_mem m)).2
  have hy_star_t : Tendsto (fun m => y0 (n₀ m) (i_star m)) atTop (𝓝 h_val) := by
    refine Metric.tendsto_atTop.mpr fun r hr => ?_
    let t := min (r / 2) (h_val / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hh_pos)
    have ht_lt : t < h_val := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hh_pos)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hex_active_high t ht_pos ht_lt)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hhε0_t r hr
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have hm1 : N₁ ≤ n₀ m := (le_max_left _ _).trans (hm.trans (Nat.le_add_right _ _))
    have hm2 : N₂ ≤ n₀ m := (le_max_right _ _).trans (hm.trans (Nat.le_add_right _ _))
    obtain ⟨j, hj_ne, hj_gt⟩ := hN₁ (n₀ m) hm1
    have hlo : h_val - t < y0 (n₀ m) (i_star m) := hj_gt.trans_le (hi_max m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩))
    have hhi : y0 (n₀ m) (i_star m) ≤ hε0_bd (n₀ m) := (le_abs_self _).trans (hact0 (n₀ m) (i_star m) (hi_ne m)).2
    have hbd_r := hN₂ (n₀ m) hm2
    rw [Real.dist_eq] at hbd_r ⊢
    rw [abs_lt]; constructor
    · linarith [min_le_left (r / 2) (h_val / 2), hlo, hr]
    · linarith [(abs_lt.mp hbd_r).2, hhi]
  have hδ0_nn : ∀ m, 0 ≤ Gmat hΩ (D0 (n₀ m)) (i_star m) (i_star m) - 2 * y0 (n₀ m) (i_star m) := fun m => by
    linarith [(hsingle0 (n₀ m) (i_star m)).2]
  have hδ0_t : Tendsto (fun m => Gmat hΩ (D0 (n₀ m)) (i_star m) (i_star m) - 2 * y0 (n₀ m) (i_star m)) atTop (𝓝 0) :=
    squeeze_zero (g := fun m => 2 * hε0_bd (n₀ m) - 2 * y0 (n₀ m) (i_star m)) hδ0_nn
      (fun m => by linarith [(hact0 (n₀ m) (i_star m) (hi_ne m)).1])
      (by simpa using (hhε0_t.comp (tendsto_add_atTop_nat N₀) |>.const_mul 2).sub (hy_star_t.const_mul 2))
  -- Extract convergent subsequence of `z_{i_star m} ∈ closure Ω`
  obtain ⟨z_lim, hz_lim_cl, σ₁, hσ₁_mono, hz_lim_t⟩ :=
    hΩ.2.2.1.tendsto_subseq fun m => subset_closure ((D0 (n₀ m)).hzs_mem (i_star m))
  let idx : ℕ → ℕ := fun m => n₀ (σ₁ m)
  let i_m : ∀ m, Fin (D0 (idx m)).N := fun m => i_star (σ₁ m)
  let a_ext : ℕ → ℂ → ℝ := fun m => ae0 (idx m)
  let Hε_e : ℕ → ℂ → ℝ := fun m => Hεe0 (idx m)
  let hε_bd : ℕ → ℝ := fun m => hε0_bd (idx m)
  let c : ℕ → ℂ := fun m => c0 (idx m)
  let D : ℕ → WeightData Ω := fun m => D0 (idx m)
  let uH : ∀ m, XSub hΩ (D m) := fun m => uH0 (idx m)
  let d : ∀ m, Fin (D m).N → ℤ := fun m => d0 (idx m)
  let ε_s : ℕ → ℝ := fun m => ε0 (idx m)
  let δ : ℕ → ℝ := fun m => Gmat hΩ (D m) (i_m m) (i_m m) - 2 * evalCLM hΩ (D m) (i_m m) ((∑ j, (d m j : ℝ) • Gvec hΩ (D m) j) - uH m)
  let Y : ∀ m, XSub hΩ (D m) := fun m => (∑ j, (d m j : ℝ) • Gvec hΩ (D m) j) - uH m
  let hidx_t : Tendsto idx atTop atTop := (tendsto_add_atTop_nat N₀).comp hσ₁_mono.tendsto_atTop
  have hεs_pos : ∀ m, 0 < ε_s m := fun m => hε0_pos (idx m)
  have hεs_le1 : ∀ m, ε_s m ≤ 1 := fun m => hε0_le1 (idx m)
  have hεs_t : Tendsto ε_s atTop (𝓝 0) := hε0_t.comp hidx_t
  have hc_lt1 : ∀ m, ‖c m‖ < 1 := fun m => (hc_lt0 (idx m)).trans_le (hεs_le1 m)
  have hc_t : Tendsto (fun m => ‖c m‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun m => (hc_lt0 (idx m)).le) hεs_t
  have hhε_t : Tendsto hε_bd atTop (𝓝 h_val) := hhε0_t.comp hidx_t
  have hδ_nn : ∀ m, 0 ≤ δ m := fun m => hδ0_nn (σ₁ m)
  have hδ_t : Tendsto δ atTop (𝓝 0) := hδ0_t.comp hσ₁_mono.tendsto_atTop
  have hy_m_t : Tendsto (fun m => evalCLM hΩ (D m) (i_m m) (Y m)) atTop (𝓝 h_val) :=
    hy_star_t.comp hσ₁_mono.tendsto_atTop
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
  have hχ_lo_min_pos : 0 < (2 * a_hi)⁻¹ := by positivity
  have hχ_lo_min : ∀ m, ∀ z ∈ closure Ω, (2 * a_hi)⁻¹ ≤ (D m).χ z := fun m z hz => by
    rw [hDχ0 (idx m) z hz]
    refine inv_anti₀ (mul_pos (by linarith [hεs_pos m]) ((hc.2.2.2.2.2 z hz).2.1)) ?_
    nlinarith [hεs_le1 m, ha_hi_bd z hz, ha_hi_pos, (hc.2.2.2.2.2 z hz).2.1]
  have hLP_all : ∀ m, ∀ z ∈ Ω, ‖(D m).P z‖ ≤ L_P * ‖z - (D m).zs (i_m m)‖ := fun m z hz => by
    rw [hDP0 (idx m)]
    have hp0 : U_star.1 ((D m).zs (i_m m)) - c m = 0 := by
      have := ((D m).hP_near (i_m m) ((D m).zs (i_m m)) (Metric.mem_closedBall_self (D m).hr_pos.le)).2
      simp at this; rwa [hDP0 (idx m)] at this
    calc ‖U_star.1 z - c m‖ = ‖U_star.1 z - U_star.1 ((D m).zs (i_m m))‖ := by
          rw [show U_star.1 z - c m = U_star.1 z - U_star.1 ((D m).zs (i_m m)) by
            have heq : c m = U_star.1 ((D m).zs (i_m m)) := (sub_eq_zero.mp hp0).symm
            rw [heq]]
      _ ≤ L_P * ‖z - (D m).zs (i_m m)‖ := hLP_lip z (subset_closure hz) _ (subset_closure ((D m).hzs_mem (i_m m)))
  let C_Y : ℝ := Real.sqrt ((energy Ω k a s q H U_star + 1) / Real.pi)
  have hCY_nn : 0 ≤ C_Y := Real.sqrt_nonneg _
  have hY_norm : ∀ m, ‖Y m‖ ≤ C_Y := fun m => by
    have hsq : ‖Y m‖ ^ 2 ≤ (energy Ω k a s q H U_star + 1) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; linarith [hY_en0 (idx m)]
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq
  -- Exclude `z_lim ∈ frontier Ω` using exterior measure + `trace_avg_lipschitz_X`
  have hz_lim_in : z_lim ∈ Ω := by
    by_contra hn
    have hz_fr : z_lim ∈ frontier Ω := ⟨hz_lim_cl, by rwa [hΩ.1.interior_eq]⟩
    obtain ⟨R₀, c₀, hR₀_pos, hc₀_pos, hvol_ext⟩ := frontier_ball_exterior_measure hΩ hz_fr
    let R : ℝ := min R₀ ((c₀ * h_val / 4) / (2 * L_P * Real.sqrt k_hi * C_Y + 1))
    have hR_pos : 0 < R := lt_min hR₀_pos (by positivity)
    have hR_le : R ≤ R₀ := min_le_left _ _
    have hR_err : (2 * R * L_P * Real.sqrt k_hi) * C_Y ≤ c₀ * h_val / 4 := by
      have h1 : R * (2 * L_P * Real.sqrt k_hi * C_Y + 1) ≤ c₀ * h_val / 4 := by
        have := min_le_right R₀ ((c₀ * h_val / 4) / (2 * L_P * Real.sqrt k_hi * C_Y + 1))
        calc R * (2 * L_P * Real.sqrt k_hi * C_Y + 1)
            ≤ ((c₀ * h_val / 4) / (2 * L_P * Real.sqrt k_hi * C_Y + 1)) * (2 * L_P * Real.sqrt k_hi * C_Y + 1) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = c₀ * h_val / 4 := div_mul_cancel₀ _ (by positivity)
      nlinarith [hR_pos, h1]
    let K_sh : ℝ := (Real.pi * R ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / (2 * a_hi)⁻¹ * (8 * Real.pi * R)) * C_Y
    let δ_z : ℝ := min (R / 2) (((c₀ * h_val / 4) / (K_sh + 1)) ^ 2)
    have hδz_pos : 0 < δ_z := lt_min (half_pos hR_pos) (by positivity)
    have hδz_lt : δ_z < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR_pos)
    have hsh_err : (Real.pi * R ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / (2 * a_hi)⁻¹ * (8 * Real.pi * R * δ_z)) * C_Y ≤ c₀ * h_val / 4 := by
      have hfac : Real.sqrt (2 * Real.pi / (2 * a_hi)⁻¹ * (8 * Real.pi * R * δ_z)) =
          Real.sqrt (2 * Real.pi / (2 * a_hi)⁻¹ * (8 * Real.pi * R)) * Real.sqrt δ_z := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hsd : Real.sqrt δ_z ≤ (c₀ * h_val / 4) / (K_sh + 1) := by
        have := Real.sqrt_le_sqrt (min_le_right (R / 2) (((c₀ * h_val / 4) / (K_sh + 1)) ^ 2))
        rwa [Real.sqrt_sq (by positivity)] at this
      have hKnn : 0 ≤ K_sh := by dsimp [K_sh]; positivity
      rw [hfac]
      calc (Real.pi * R ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi / (2 * a_hi)⁻¹ * (8 * Real.pi * R)) * Real.sqrt δ_z) * C_Y
          = K_sh * Real.sqrt δ_z := by dsimp [K_sh]; ring
        _ ≤ (K_sh + 1) * ((c₀ * h_val / 4) / (K_sh + 1)) :=
            mul_le_mul (by linarith) hsd (Real.sqrt_nonneg _) (by positivity)
        _ = c₀ * h_val / 4 := mul_div_cancel₀ _ (by positivity)
    have hvol_in : (volume (Ω ∩ Metric.closedBall z_lim R)).toReal ≤ (1 - c₀) * (Real.pi * R ^ 2) := by
      have hvol_B : (volume (Metric.closedBall z_lim R)).toReal = Real.pi * R ^ 2 := by
        rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR_pos.le]
        simp; ring
      have hadd := measure_inter_add_sdiff (Metric.closedBall z_lim R) hΩ.1.measurableSet (μ := volume)
      have hadd_r : (volume (Ω ∩ Metric.closedBall z_lim R)).toReal + (volume (Metric.closedBall z_lim R \ Ω)).toReal =
          (volume (Metric.closedBall z_lim R)).toReal := by
        rw [Set.inter_comm]
        rw [← ENNReal.toReal_add (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono Set.inter_subset_left))
          (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono Set.sdiff_subset))]
        exact congrArg ENNReal.toReal hadd
      linarith [hvol_ext R hR_pos hR_le, hvol_B, hadd_r]
    have hupper_ev : ∀ᶠ m in atTop,
        evalCLM hΩ (D m) (i_m m) (Y m) ≤ (1 - c₀) * hε_bd m + c₀ * h_val / 2 := by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hz_lim_t δ_z hδz_pos
      refine (eventually_atTop.mpr ⟨M, hM⟩).mono fun m hm => ?_
      have hd : ‖(D m).zs (i_m m) - z_lim‖ ≤ δ_z := by rw [← dist_eq_norm]; exact hm.le
      have htr := trace_avg_lipschitz_X hΩ (D m) (i_m m) hR_pos hLP_pos hk_hi_pos
        (fun z hz => by rw [hDk0 (idx m)]; exact hk_hi_bd z hz) (hLP_all m) (Y m)
      have hsh := avg_ball_symmDiff_bound hΩ (D m) hχ_lo_min_pos (hχ_lo_min m) hδz_pos hδz_lt hd (Y m)
      have hS_meas : MeasurableSet (Ω ∩ Metric.closedBall z_lim R) := hΩ.1.measurableSet.inter measurableSet_closedBall
      have hq_ac : volume.restrict (Ω ∩ Metric.closedBall z_lim R) ≪ μχ (D m) :=
        (Measure.restrict_mono Set.inter_subset_left le_rfl).absolutelyContinuous.trans
          (volume_restrict_ac_much_gen hΩ (D m) hχ_lo_min_pos (hχ_lo_min m))
      have havg_bd : (Real.pi * R ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall z_lim R, comp0 (Y m).1 z ≤ (1 - c₀) * hε_bd m := by
        have hS_fin : volume (Ω ∩ Metric.closedBall z_lim R) < ⊤ :=
          (measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top
        have hi := (setIntegral_abs_comp0_le hΩ (D m) hχ_lo_min_pos (hχ_lo_min m) hS_meas Set.inter_subset_left (Y m).1).1
        have hbd_ae : ∀ᵐ z ∂(volume.restrict (Ω ∩ Metric.closedBall z_lim R)), |comp0 (Y m).1 z| ≤ hε_bd m :=
          hq_ac.ae_le (hY_bd0 (idx m))
        have hle1 : ∫ z in Ω ∩ Metric.closedBall z_lim R, comp0 (Y m).1 z ≤
            ∫ _z in Ω ∩ Metric.closedBall z_lim R, hε_bd m :=
          integral_mono_ae hi (integrableOn_const (C := hε_bd m) hS_fin.ne)
            (hbd_ae.mono fun z hz => (le_abs_self _).trans hz)
        rw [setIntegral_const, smul_eq_mul, Measure.real] at hle1
        have hle2 : ∫ z in Ω ∩ Metric.closedBall z_lim R, comp0 (Y m).1 z ≤ (1 - c₀) * (Real.pi * R ^ 2) * hε_bd m :=
          hle1.trans (mul_le_mul_of_nonneg_right hvol_in (hhsup_nn0 (idx m)))
        have hpR : 0 < Real.pi * R ^ 2 := by positivity
        calc (Real.pi * R ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall z_lim R, comp0 (Y m).1 z
            ≤ (Real.pi * R ^ 2)⁻¹ * ((1 - c₀) * (Real.pi * R ^ 2) * hε_bd m) :=
              mul_le_mul_of_nonneg_left hle2 (by positivity)
          _ = (1 - c₀) * hε_bd m := by field_simp [hpR.ne']
      have ht1 : (evalCLM hΩ (D m) (i_m m) (Y m)) -
          (Real.pi * R ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall ((D m).zs (i_m m)) R, comp0 (Y m).1 z ≤ c₀ * h_val / 4 :=
        (le_of_abs_le htr).trans ((mul_le_mul_of_nonneg_left (hY_norm m) (by positivity : 0 ≤ 2 * R * L_P * Real.sqrt k_hi)).trans hR_err)
      have ht2 : ((Real.pi * R ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall ((D m).zs (i_m m)) R, comp0 (Y m).1 z) -
          (Real.pi * R ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall z_lim R, comp0 (Y m).1 z ≤ c₀ * h_val / 4 :=
        (le_of_abs_le hsh).trans ((mul_le_mul_of_nonneg_left (hY_norm m)
          (by positivity : 0 ≤ (Real.pi * R ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / (2 * a_hi)⁻¹ * (8 * Real.pi * R * δ_z)))).trans hsh_err)
      linarith only [ht1, ht2, havg_bd]
    have hlim_rhs : Tendsto (fun m => (1 - c₀) * hε_bd m + c₀ * h_val / 2) atTop
        (𝓝 ((1 - c₀) * h_val + c₀ * h_val / 2)) := (hhε_t.const_mul (1 - c₀)).add tendsto_const_nhds
    have hineq := le_of_tendsto_of_tendsto hy_m_t hlim_rhs hupper_ev
    nlinarith only [hineq, hc₀_pos, hh_pos]
  -- Drop one vortex at `i_m m`: `d' m := d m - e_{i_m m}`, `Y' m := Y m - G_{i_m m}`
  let d' : ∀ m, Fin (D m).N → ℤ := fun m j => if j = i_m m then d m j - 1 else d m j
  let Y' : ∀ m, XSub hΩ (D m) := fun m => (∑ j, (d' m j : ℝ) • Gvec hΩ (D m) j) - uH m
  let c_bd : ℕ → ℝ := fun m => hε_bd m + δ m / 2
  have hc_bd_nn : ∀ m, 0 ≤ c_bd m := fun m => by dsimp only [c_bd]; linarith only [hhsup_nn0 (idx m), hδ_nn m]
  have hc_bd_t : Tendsto c_bd atTop (𝓝 h_val) := by
    simpa [c_bd] using hhε_t.add (hδ_t.div_const 2)
  have hdrop : ∀ m,
      Y' m = Y m - Gvec hΩ (D m) (i_m m) ∧
      ‖Y' m‖ ^ 2 = ‖Y m‖ ^ 2 + δ m ∧
      (∀ j : Fin (D m).N, Gmat hΩ (D m) j j + 2 * evalCLM hΩ (D m) j (Y' m) ≥ -δ m ∧
        Gmat hΩ (D m) j j - 2 * evalCLM hΩ (D m) j (Y' m) ≥ -δ m) ∧
      (∀ j l : Fin (D m).N, 2 * ((evalCLM hΩ (D m) j (Y' m) + c_bd m) - (evalCLM hΩ (D m) l (Y' m) + c_bd m)) +
        Gmat hΩ (D m) j j + Gmat hΩ (D m) l l - 2 * Gmat hΩ (D m) j l ≥ -δ m) ∧
      (∀ j : Fin (D m).N, d' m j ≠ 0 → Gmat hΩ (D m) j j ≤ 2 * c_bd m) ∧
      (∀ᵐ z ∂μχ (D m), |comp0 (Y' m).1 z| ≤ c_bd m) := fun m =>
    upper_drop_vortex_props hΩ (D m) (hHεe_cd0 (idx m)) hh_pos (hHεe0_lb (idx m)) (hhsup_bd_e0 (idx m))
      (hδ_nn m) (uH m) (huH_e0 (idx m)) (d m) (i_m m) (hi_ne (σ₁ m)) (hopt0 (idx m))
      (fun j hj => (hact0 (idx m) j hj).1) rfl
  have hY'_eq : ∀ m, Y' m = Y m - Gvec hΩ (D m) (i_m m) := fun m => (hdrop m).1
  have hY'_norm_sq : ∀ m, ‖Y' m‖ ^ 2 = ‖Y m‖ ^ 2 + δ m := fun m => (hdrop m).2.1
  have hsingle_both := fun m => (hdrop m).2.2.1
  have hdiff' := fun m => (hdrop m).2.2.2.1
  have hG_diag_le' := fun m => (hdrop m).2.2.2.2.1
  have hY'_bd := fun m => (hdrop m).2.2.2.2.2
  have hδ_le : ∀ m, δ m ≤ 2 * hε_bd m := fun m => by
    have h1 := (hact0 (idx m) (i_m m) (hi_ne (σ₁ m))).1
    have h2 : 0 ≤ evalCLM hΩ (D m) (i_m m) (Y m) := by
      obtain ⟨j, hj_ne, hj_gt⟩ := hN₀ (idx m) (Nat.le_add_left _ _)
      have := hj_gt.trans_le (hi_max (σ₁ m) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩))
      linarith only [this, hh_pos]
    dsimp only [δ]; linarith only [h1, h2]
  have hhε_ub : ∀ m, hε_bd m ≤ h_val + M_aB := fun m => by
    have := hhsup_h0 (idx m) h_val M_aB hH haB_bd
    rw [abs_of_pos hh_pos] at this; nlinarith only [this, hεs_le1 m, le_max_right MaB0 0]
  let C_Y' : ℝ := Real.sqrt ((energy Ω k a s q H U_star + 1) / Real.pi + 2 * (h_val + M_aB))
  have hCY'_nn : 0 ≤ C_Y' := Real.sqrt_nonneg _
  have hY'_norm : ∀ m, ‖Y' m‖ ≤ C_Y' := fun m => by
    have hsq : ‖Y' m‖ ^ 2 ≤ (energy Ω k a s q H U_star + 1) / Real.pi + 2 * (h_val + M_aB) := by
      rw [hY'_norm_sq m]
      have h1 : ‖Y m‖ ^ 2 ≤ (energy Ω k a s q H U_star + 1) / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]; linarith only [hY_en0 (idx m)]
      linarith only [h1, hδ_le m, hhε_ub m]
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq
  -- Build approximating smooth fields `U_seq m` via `upper_build_one`
  have hbuild := fun m =>
    upper_build_one hΩ hU_ok (hεs_pos m) (hCe0 (idx m)) (hHεe_cd0 (idx m)) (hHεe_eq0 (idx m))
      (D m) (hDk0 (idx m)) (hDχ_all0 (idx m)) (congrFun (hDP0 (idx m))) (uH m) (huH_e0 (idx m))
      (d m) (d' m) (hopt0 (idx m)) (hY'_norm_sq m) (hc_bd_nn m) (hY'_bd m)
      (fun W _ => he_eq0 (idx m) W)
      (by rw [hDP0 (idx m)]; exact hshift_le (c m) (hc_lt1 m).le)
      (hae_pos0 (idx m)) hP_star_bd (hc_lt1 m)
  choose U_seq hUseq_ok hUseq_E hUseq_B hUseq_Pbd hUseq_Pdiff using hbuild
  let η : ℕ → ℝ := fun m => C_sh * ‖c m‖ + Real.pi * δ m + ε_s m
  have hη_nn : ∀ m, 0 ≤ η m := fun m => by
    dsimp [η]
    linarith only [mul_nonneg hCsh_nn (norm_nonneg (c m)), mul_nonneg Real.pi_pos.le (hδ_nn m), hεs_pos m]
  have hη_t : Tendsto η atTop (𝓝 0) := by
    simpa [η] using ((hc_t.const_mul C_sh).add (hδ_t.const_mul Real.pi)).add hεs_t
  have hE_max_bd : ∀ m, energy Ω k a s q H (U_seq m) ≤ energy Ω k a s q H U_star + (C_sh + Real.pi * 2 * (h_val + M_aB) + 1) := fun m => by
    have h1 := hc_lt1 m; have h2 := hδ_le m; have h3 := hhε_ub m; have h4 := hεs_le1 m
    nlinarith only [hUseq_E m, hCsh_nn, Real.pi_pos, h1, h2, h3, h4]
  -- Extract weak `L²(Ω)` limit `B_lim` and nonnegativity `0 ≤ a * B_lim` a.e.
  obtain ⟨σ₂, B_lim, hσ₂_mono, hBlim_lp, hB_weak, hY'_l2_weak, haBlim_lp, haBlim_nn_ae⟩ :=
    upper_weak_limit_and_nn hΩ hc hvol_lt hh_pos ha_lo_pos ha_hi_pos (le_max_right MaB0 0)
      ha_lo_bd ha_hi_bd D Hε_e hε_bd ε_s δ c_bd Y' U_seq
      hεs_pos hεs_le1 hεs_t hδ_nn hδ_le hhε_ub (fun _ => rfl) hc_bd_t
      (fun m => hDχ0 (idx m)) (fun m => hHεe_cd0 (idx m)) (fun m => hHεe0_lb (idx m))
      (fun m => hhsup_bd_e0 (idx m)) hY'_bd hUseq_ok hUseq_B
  have hPref_t := upper_norm_pref_tendsto hΩ hvol_lt hU_ok D U_seq ε_s c σ₂
    hσ₂_mono hεs_t hc_t (fun m => congrFun (hDP0 (idx m))) hUseq_ok hUseq_Pdiff
  -- Interior smooth Ginzburg–Landau limit
  obtain ⟨B_sm, hBsm_cd, hBsm_ae, hBsm_loc⟩ :=
    interior_gl_limit_from_seq hΩ hc hmin (fun m => hUseq_ok (σ₂ m)) (fun m => hUseq_Pbd (σ₂ m))
      (by linarith [le_max_right MP0 0]) (fun m => hE_max_bd (σ₂ m))
      (fun m => hη_nn (σ₂ m)) (hη_t.comp hσ₂_mono.tendsto_atTop) (fun m => hUseq_E (σ₂ m))
      hBlim_lp hB_weak hU_ok.1.continuous.norm.continuousOn hPref_t
  have haBsm_nn : ∀ z ∈ Ω, 0 ≤ a z * B_sm z := fun z hz => by
    by_contra hlt; push Not at hlt
    have hc_ab : ContinuousOn (fun w => a w * B_sm w) Ω := hc.2.1.continuous.continuousOn.mul hBsm_cd.continuousOn
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hΩ.1 z hz
    obtain ⟨δ', hδ', hδ'_c⟩ := Metric.continuousAt_iff.mp (hc_ab.continuousAt (hΩ.1.mem_nhds hz)) (-(a z * B_sm z) / 2) (by linarith)
    let r' := min ρ δ'
    have hr'_pos : 0 < r' := lt_min hρ hδ'
    have hb_sub : Metric.ball z r' ⊆ Ω := (Metric.ball_subset_ball (min_le_left _ _)).trans hρ_sub
    have hae_neg : ∀ᵐ w ∂(volume.restrict (Metric.ball z r')), a w * B_sm w < 0 :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun w hw => by
        have := hδ'_c (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))
        rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    have hae_nn : ∀ᵐ w ∂(volume.restrict (Metric.ball z r')), 0 ≤ a w * B_sm w :=
      (Measure.restrict_mono hb_sub le_rfl).absolutelyContinuous.ae_le
        ((hBsm_ae.and haBlim_nn_ae).mono fun w ⟨heq, hnn⟩ => by rwa [heq])
    have hfalse : ∀ᵐ _w ∂(volume.restrict (Metric.ball z r')), False :=
      (hae_neg.and hae_nn).mono fun _ ⟨h1, h2⟩ => by linarith only [h1, h2]
    have hfull : (volume.restrict (Metric.ball z r')) Set.univ = 0 := by
      simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse
    rw [Measure.restrict_apply_univ] at hfull
    exact (Metric.measure_ball_pos volume z hr'_pos).ne' hfull
  -- Prove `a z_lim * B_sm z_lim = 0` from `Y'_n` trace at `z_{i_m}`
  have haBsm_zlim : a z_lim * B_sm z_lim = 0 :=
    upper_haBsm_zlim_zero hΩ hc hLP_pos hk_hi_pos ha_hi_pos hCY'_nn hk_hi_bd
      hBsm_cd hBsm_ae.symm haBsm_nn hz_lim_in
      (fun m => D (σ₂ m)) (fun m => Hε_e (σ₂ m)) (fun m => hε_bd (σ₂ m)) (fun m => δ (σ₂ m))
      (fun m => i_m (σ₂ m)) (fun m => Y (σ₂ m)) (fun m => Y' (σ₂ m))
      (fun m => hDk0 (idx (σ₂ m))) (fun m => hχ_lo_min (σ₂ m)) (fun m => hLP_all (σ₂ m))
      (fun m => hHεe_cd0 (idx (σ₂ m))) (fun m => hhsup_bd_e0 (idx (σ₂ m)))
      (fun m => hY'_eq (σ₂ m)) (fun m => hY'_norm (σ₂ m)) (fun _ => rfl)
      (hδ_t.comp hσ₂_mono.tendsto_atTop) (hhε_t.comp hσ₂_mono.tendsto_atTop)
      (hy_m_t.comp hσ₂_mono.tendsto_atTop) (hz_lim_t.comp hσ₂_mono.tendsto_atTop) hY'_l2_weak
  -- Finish via boundary exponential test, isolated zero, and `cluster_contradiction_core`
  exact upper_finish_contra hΩ hc hH hh_pos hU_ok hmin hmb1
    (hae_pos0 (idx 0)) (hae_eq0 (idx 0)) (hCe0 (idx 0)).2.1 haB_bd hCY'_nn (le_max_right MaB0 0)
    (fun m => D (σ₂ m)) (fun m => Hε_e (σ₂ m)) (fun m => a_ext (σ₂ m))
    (fun m => uH (σ₂ m)) (fun m => d' (σ₂ m)) (fun m => c (σ₂ m))
    (fun m => ε_s (σ₂ m)) (fun m => c_bd (σ₂ m)) (fun m => δ (σ₂ m)) (fun m => hε_bd (σ₂ m))
    (fun m => U_seq (σ₂ m)) (fun m => η (σ₂ m))
    (M_P_star + 1) (energy Ω k a s q H U_star + (C_sh + Real.pi * 2 * (h_val + M_aB) + 1))
    (fun m => hUseq_ok (σ₂ m)) (fun m => hUseq_Pbd (σ₂ m)) (fun m => hE_max_bd (σ₂ m))
    (fun m => hη_nn (σ₂ m)) (hη_t.comp hσ₂_mono.tendsto_atTop) (fun m => hUseq_E (σ₂ m))
    hBlim_lp hB_weak hBsm_cd hBsm_ae haBlim_lp haBsm_nn hz_lim_in haBsm_zlim hBsm_loc
    (fun m => hεs_pos (σ₂ m)) (hεs_t.comp hσ₂_mono.tendsto_atTop) (hc_t.comp hσ₂_mono.tendsto_atTop)
    (fun m => hhsup_bd0 (idx (σ₂ m))) (fun _ => rfl) (hc_bd_t.comp hσ₂_mono.tendsto_atTop)
    (fun m => hδ_nn (σ₂ m)) (hδ_t.comp hσ₂_mono.tendsto_atTop)
    (fun m => hDk0 (idx (σ₂ m))) (fun m => hDχ0 (idx (σ₂ m))) (fun m => hDP0 (idx (σ₂ m)))
    (fun m => huH0 (idx (σ₂ m))) (fun m j l => hdiff' (σ₂ m) j l)
    (fun m j _ => (hsingle_both (σ₂ m) j).1) (fun m j hj => hG_diag_le' (σ₂ m) j hj)
    (fun m => hY'_bd (σ₂ m)) (fun m => hY'_norm (σ₂ m))
    (fun m => hHεe_eq0 (idx (σ₂ m))) (fun m => hae_eq0 (idx (σ₂ m))) hY'_l2_weak

end StrictPos
end GeoFreeBdy

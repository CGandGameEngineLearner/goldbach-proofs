import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegGL
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessBootAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessBoot
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Compactness

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace Compact

open EL IntReg StrictPos

private lemma pass_helP_local {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U_star : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    (hmin : ∀ W, okS W → energy Ω k a s q H U_star ≤ energy Ω k a s q H W)
    {U : ℕ → Field} {η : ℕ → ℝ} {M_P : ℝ} {B_lim : ℂ → ℝ}
    (hP_bd : ∀ n, ∀ z ∈ Ω, ‖(U n).1 z‖ ≤ M_P) (hMP_nn : 0 ≤ M_P)
    (hη_nn : ∀ n, 0 ≤ η n) (hη_t : Tendsto η atTop (𝓝 0))
    (hE_min : ∀ n, energy Ω k a s q H (U n) ≤ energy Ω k a s q H U_star + η n)
    {z₀ : ℂ} {r₀ : ℝ} (hcl_Ω : Metric.closedBall z₀ r₀ ⊆ Ω)
    {k_hi s_hi q_hi : ℝ} (hk_nn : 0 ≤ k_hi) (hs_nn : 0 ≤ s_hi) (hq_nn : 0 ≤ q_hi)
    (hk_hi_bd : ∀ z ∈ closure Ω, k z ≤ k_hi)
    (hs_hi_bd : ∀ z ∈ closure Ω, s z ≤ s_hi)
    (hq_hi_bd : ∀ z ∈ closure Ω, |q z| ≤ q_hi)
    (hk_hi_b : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ (3 * r₀ / 4))), ‖(k z : ℂ)‖ ≤ k_hi)
    (hr₀ : 0 < r₀)
    (D : LocalLimitData Ω k a s q H U M_P B_lim z₀ r₀) :
    ∀ Q : ℂ → ℂ, ContDiff ℝ smTop Q → HasCompactSupport Q → tsupport Q ⊆ Metric.ball z₀ (3 * r₀ / 4) →
      ∫ z in Metric.ball z₀ (3 * r₀ / 4),
        (k z * (((D.Px₀ z - Complex.I * D.A₁ z * D.P₀ z) *
            starRingEnd ℂ (deriv (fun t : ℝ => Q (z + (t : ℂ))) 0 - Complex.I * D.A₁ z * Q z)).re +
          ((D.Py₀ z - Complex.I * D.A₂ z * D.P₀ z) *
            starRingEnd ℂ (deriv (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) 0 - Complex.I * D.A₂ z * Q z)).re) -
        s z / 2 * (q z - ‖D.P₀ z‖ ^ 2) * (D.P₀ z * starRingEnd ℂ (Q z)).re) = 0 := by
  let r₁ : ℝ := 3 * r₀ / 4
  have hr₁_lt : r₁ < r₀ := by dsimp [r₁]; linarith
  have hB0_Ω : Metric.ball z₀ r₀ ⊆ Ω := Metric.ball_subset_closedBall.trans hcl_Ω
  have hB1_B0 : Metric.ball z₀ r₁ ⊆ Metric.ball z₀ r₀ := Metric.ball_subset_ball hr₁_lt.le
  have hB1_Ω : Metric.ball z₀ r₁ ⊆ Ω := hB1_B0.trans hB0_Ω
  have hσ_mono := D.hσ_mono; let σ := D.σ; let W := D.W; have hW_ok := D.hW_ok
  have hW_norm := D.hW_norm; have hW_E := D.hW_E
  let P₀ := D.P₀; let Px₀ := D.Px₀; let Py₀ := D.Py₀
  let A₁ := D.A₁; let A₂ := D.A₂
  let covX₀ := D.covX₀; let covY₀ := D.covY₀
  have hP0_lp := D.hP0_lp; have hA1_lp := D.hA1_lp; have hA2_lp := D.hA2_lp
  have hcovX0_lp := D.hcovX0_lp; have hcovY0_lp := D.hcovY0_lp
  have hP_s := D.hP_s; have hA1_s := D.hA1_s; have hA2_s := D.hA2_s
  have hcovX_w' := D.hcovX_w; have hcovY_w' := D.hcovY_w
  have hP0_bdd := D.hP0_bdd; have hP_bdd_n := D.hP_bdd_n
  have hcovX_eq := D.hcovX_eq; have hcovY_eq := D.hcovY_eq
  let C_A := D.C_A; let C_cov := D.C_cov
  have hCA_nn := D.hCA_nn; have hCcov_nn := D.hCcov_nn
  have hA_H1_bd := D.hA_r1; have hcov_r1 := D.hcov_r1
  intro Q hQ _ htsQ
  let Qx : ℂ → ℂ := fun z => deriv (fun t : ℝ => Q (z + (t : ℂ))) 0
  let Qy : ℂ → ℂ := fun z => deriv (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) 0
  have hQx_c : Continuous Qx := ((hQ.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_x_eq_fderiv (hQ.differentiable smTop_ne_zero z)).symm
  have hQy_c : Continuous Qy := ((hQ.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_y_eq_fderiv (hQ.differentiable smTop_ne_zero z)).symm
  have h0_Q : ∀ z, z ∉ Metric.ball z₀ r₁ → Q z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (htsQ hm)
  have h0_Qx : ∀ z, z ∉ Metric.ball z₀ r₁ → Qx z = 0 := fun z hz => by
    have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
    have hev : (fun t : ℝ => Q (z + (t : ℂ))) =ᶠ[nhds 0] 0 :=
      (hc.tendsto.eventually (show ∀ᶠ w in nhds (z + ((0 : ℝ) : ℂ)), Q w = 0 by
        rw [Complex.ofReal_zero, add_zero]
        exact Filter.eventually_of_mem ((isClosed_tsupport Q).isOpen_compl.mem_nhds fun hm => hz (htsQ hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)).mono fun _ h => h
    dsimp [Qx]; rw [hev.deriv_eq]; simp
  have h0_Qy : ∀ z, z ∉ Metric.ball z₀ r₁ → Qy z = 0 := fun z hz => by
    have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
    have hev : (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) =ᶠ[nhds 0] 0 :=
      (hc.tendsto.eventually (show ∀ᶠ w in nhds (z + Complex.I * ((0 : ℝ) : ℂ)), Q w = 0 by
        rw [Complex.ofReal_zero, mul_zero, add_zero]
        exact Filter.eventually_of_mem ((isClosed_tsupport Q).isOpen_compl.mem_nhds fun hm => hz (htsQ hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)).mono fun _ h => h
    dsimp [Qy]; rw [hev.deriv_eq]; simp
  obtain ⟨MQ0, hMQ0⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn hQ.continuous.continuousOn
  obtain ⟨MdQ0, hMdQ0⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn ((hQx_c.norm.pow 2).add (hQy_c.norm.pow 2)).continuousOn
  let MQ := max MQ0 0; let MdQ := max MdQ0 0
  have hMQ_nn : 0 ≤ MQ := le_max_right _ _
  have hMdQ_nn : 0 ≤ MdQ := le_max_right _ _
  have hMQ_Ω : ∀ z ∈ Ω, ‖Q z‖ ≤ MQ := fun z _ => by
    by_cases hb : z ∈ Metric.ball z₀ r₁
    · exact (hMQ0 z (Metric.ball_subset_closedBall hb)).trans (le_max_left _ _)
    · rw [h0_Q z hb, norm_zero]; exact hMQ_nn
  have hMdQ_Ω : ∀ z ∈ Ω, ‖Qx z‖ ^ 2 + ‖Qy z‖ ^ 2 ≤ MdQ := fun z _ => by
    by_cases hb : z ∈ Metric.ball z₀ r₁
    · exact (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMdQ0 z (Metric.ball_subset_closedBall hb) : |‖Qx z‖ ^ 2 + ‖Qy z‖ ^ 2| ≤ MdQ0).trans (le_max_left _ _))
    · rw [h0_Qx z hb, h0_Qy z hb]; simp [hMdQ_nn]
  let C_Q : ℝ := k_hi * (MdQ * (volume Ω).toReal + MQ ^ 2 * C_A) +
    s_hi / 4 * (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2 * (volume Ω).toReal
  have ht_kin : ∀ {cv : ℕ → ℂ → ℂ} {cv₀ : ℂ → ℂ} {dQ : ℂ → ℂ} {An : ℕ → ℂ → ℝ} {A₀ : ℂ → ℂ},
      Continuous dQ → (∀ n, ContDiff ℝ smTop (An n)) →
      (∀ n, MemLp (cv n) 2 (volume.restrict (Metric.ball z₀ r₁))) →
      MemLp cv₀ 2 (volume.restrict (Metric.ball z₀ r₁)) →
      MemLp A₀ 2 (volume.restrict (Metric.ball z₀ r₁)) →
      (∀ n, ∫ z in Metric.ball z₀ r₁, ‖cv n z‖ ^ 2 ≤ C_cov) →
      Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖(An n z : ℂ) - A₀ z‖ ^ 2) atTop (𝓝 0) →
      (∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, cv n z * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, cv₀ z * starRingEnd ℂ (g z)))) →
      Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, k z * (cv n z * starRingEnd ℂ (dQ z - Complex.I * (An n z : ℂ) * Q z)).re) atTop
        (𝓝 (∫ z in Metric.ball z₀ r₁, k z * (cv₀ z * starRingEnd ℂ (dQ z - Complex.I * A₀ z * Q z)).re)) := by
    intro cv cv₀ dQ An A₀ hdQ hAn hcv_lp hcv0_lp hA0_lp hcv_bd hAs hcv_w
    have hkQ_c : Continuous (fun z => (k z : ℂ) * (-Complex.I * Q z)) :=
      (Complex.continuous_ofReal.comp hc.1.continuous).mul (continuous_const.mul hQ.continuous)
    obtain ⟨MkQ0, hMkQ0⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn hkQ_c.continuousOn
    let MkQ := max MkQ0 0
    have hMkQ_nn : 0 ≤ MkQ := le_max_right _ _
    have hkQ_bd : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖(k z : ℂ) * (-Complex.I * Q z)‖ ≤ MkQ :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => (hMkQ0 z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
    let g_n : ℕ → ℂ → ℂ := fun n z => (k z : ℂ) * (dQ z - Complex.I * (An n z : ℂ) * Q z)
    let g₀ : ℂ → ℂ := fun z => (k z : ℂ) * (dQ z - Complex.I * A₀ z * Q z)
    have hgn_lp : ∀ n, MemLp (g_n n) 2 (volume.restrict (Metric.ball z₀ r₁)) := fun n =>
      hcomp_memLp_of_cont_ball ((Complex.continuous_ofReal.comp hc.1.continuous).mul (hdQ.sub ((continuous_const.mul (Complex.continuous_ofReal.comp (hAn n).continuous)).mul hQ.continuous)))
    have hg0_lp : MemLp g₀ 2 (volume.restrict (Metric.ball z₀ r₁)) := by
      have h1 : MemLp (fun z => (k z : ℂ) * dQ z) 2 (volume.restrict (Metric.ball z₀ r₁)) :=
        hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₁) ((Complex.continuous_ofReal.comp hc.1.continuous).mul hdQ)
      have h2 : MemLp (fun z => ((k z : ℂ) * (-Complex.I * Q z)) * A₀ z) 2 (volume.restrict (Metric.ball z₀ r₁)) :=
        memLp_mul_bdd_left hMkQ_nn hkQ_c.aestronglyMeasurable hkQ_bd hA0_lp
      have heq : g₀ = fun z => (k z : ℂ) * dQ z + ((k z : ℂ) * (-Complex.I * Q z)) * A₀ z := funext fun z => by dsimp [g₀]; ring
      rw [heq]; exact h1.add h2
    have hg_s : Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖g_n n z - g₀ z‖ ^ 2) atTop (𝓝 0) := by
      have h := tendsto_l2_mul_bdd hMkQ_nn hkQ_bd hAs
        (fun n => ((hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hAn n).continuous)).sub hA0_lp).norm.integrable_sq)
        (fun n => ((memLp_mul_bdd_left hMkQ_nn hkQ_c.aestronglyMeasurable hkQ_bd (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hAn n).continuous))).sub
          (memLp_mul_bdd_left hMkQ_nn hkQ_c.aestronglyMeasurable hkQ_bd hA0_lp)).norm.integrable_sq)
      exact h.congr fun n => setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
        dsimp [g_n, g₀]; congr 2; ring
    have ht := tendsto_integral_weak_mul_strong Metric.isOpen_ball.measurableSet hCcov_nn hcv_lp hcv0_lp hcv_bd hgn_lp hg0_lp hg_s hcv_w
    have hre := Complex.continuous_re.continuousAt.tendsto.comp ht
    have hrew : ∀ {w g : ℂ → ℂ}, MemLp w 2 (volume.restrict (Metric.ball z₀ r₁)) → MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
        (∫ z in Metric.ball z₀ r₁, w z * starRingEnd ℂ ((k z : ℂ) * g z)).re =
        ∫ z in Metric.ball z₀ r₁, k z * (w z * starRingEnd ℂ (g z)).re := fun {w g} hw hg => by
      have hk_g := memLp_mul_bdd_left (hk_nn) (Complex.continuous_ofReal.comp hc.1.continuous).aestronglyMeasurable hk_hi_b hg
      have hre_eq : (∫ z in Metric.ball z₀ r₁, w z * starRingEnd ℂ ((k z : ℂ) * g z)).re =
          ∫ z in Metric.ball z₀ r₁, (w z * starRingEnd ℂ ((k z : ℂ) * g z)).re :=
        (Complex.reCLM.integral_comp_comm (hw.integrable_mul (memLp_conj hk_g))).symm
      rw [hre_eq]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
        change (w z * starRingEnd ℂ ((k z : ℂ) * g z)).re = k z * (w z * starRingEnd ℂ (g z)).re
        rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hre0 : (∫ z in Metric.ball z₀ r₁, cv₀ z * starRingEnd ℂ (g₀ z)).re =
        ∫ z in Metric.ball z₀ r₁, k z * (cv₀ z * starRingEnd ℂ (dQ z - Complex.I * A₀ z * Q z)).re := by
      have h1 : MemLp dQ 2 (volume.restrict (Metric.ball z₀ r₁)) := hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₁) hdQ
      have h2 : MemLp (fun z => (-Complex.I * Q z) * A₀ z) 2 (volume.restrict (Metric.ball z₀ r₁)) :=
        memLp_mul_bdd_left hMQ_nn (continuous_const.mul hQ.continuous).aestronglyMeasurable
          ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
            rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hMQ_Ω z (hB1_Ω hz)) hA0_lp
      have heq_f : (fun z => dQ z - Complex.I * A₀ z * Q z) = fun z => dQ z + (-Complex.I * Q z) * A₀ z := funext fun _ => by ring
      have hlp_f : MemLp (fun z => dQ z - Complex.I * A₀ z * Q z) 2 (volume.restrict (Metric.ball z₀ r₁)) := by
        rw [heq_f]; exact h1.add h2
      exact hrew hcv0_lp hlp_f
    rw [hre0] at hre
    exact hre.congr fun n => hrew (hcv_lp n) (hcomp_memLp_of_cont_ball (hdQ.sub ((continuous_const.mul (Complex.continuous_ofReal.comp (hAn n).continuous)).mul hQ.continuous)))
  have ht_kx := ht_kin hQx_c (fun n => (hW_ok n).2.1) (fun n => hcomp_memLp_of_cont_ball (contDiff_covX (hW_ok n)).continuous)
    hcovX0_lp hA1_lp (fun n => (hcov_r1 n).1) hA1_s hcovX_w'
  have ht_ky := ht_kin hQy_c (fun n => (hW_ok n).2.2) (fun n => hcomp_memLp_of_cont_ball (contDiff_covY (hW_ok n)).continuous)
    hcovY0_lp hA2_lp (fun n => (hcov_r1 n).2) hA2_s hcovY_w'
  have ht_pot : Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, s z / 2 * (q z - ‖(W n).1 z‖ ^ 2) * ((W n).1 z * starRingEnd ℂ (Q z)).re) atTop
      (𝓝 (∫ z in Metric.ball z₀ r₁, s z / 2 * (q z - ‖P₀ z‖ ^ 2) * (P₀ z * starRingEnd ℂ (Q z)).re)) := by
    let C_pot : ℝ := s_hi / 2 * (q_hi + 3 * M_P ^ 2) * MQ
    have hCpot_nn : 0 ≤ C_pot := by positivity
    have hdiff_pt : ∀ (p₁ p₂ : ℂ) (z : ℂ), z ∈ Metric.ball z₀ r₁ → ‖p₁‖ ≤ M_P → ‖p₂‖ ≤ M_P →
        |s z / 2 * (q z - ‖p₁‖ ^ 2) * (p₁ * starRingEnd ℂ (Q z)).re -
         s z / 2 * (q z - ‖p₂‖ ^ 2) * (p₂ * starRingEnd ℂ (Q z)).re| ≤ C_pot * ‖p₁ - p₂‖ := fun p₁ p₂ z hz hp1 hp2 => by
      have hs_nn := (hc.2.2.2.2.2 z (subset_closure (hB1_Ω hz))).2.2.1.le
      have hs_le := hs_hi_bd z (subset_closure (hB1_Ω hz))
      have hq_le := hq_hi_bd z (subset_closure (hB1_Ω hz))
      have hQz := hMQ_Ω z (hB1_Ω hz)
      have h1 : |s z / 2 * (q z - ‖p₁‖ ^ 2) * ((p₁ - p₂) * starRingEnd ℂ (Q z)).re| ≤
          s_hi / 2 * (q_hi + M_P ^ 2) * MQ * ‖p₁ - p₂‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        have hq1 : |q z - ‖p₁‖ ^ 2| ≤ q_hi + M_P ^ 2 := by
          have := abs_sub (q z) (‖p₁‖ ^ 2); rw [abs_of_nonneg (sq_nonneg ‖p₁‖)] at this
          nlinarith [hq_le, pow_le_pow_left₀ (norm_nonneg _) hp1 2]
        have hr1 : |((p₁ - p₂) * starRingEnd ℂ (Q z)).re| ≤ ‖p₁ - p₂‖ * MQ := by
          calc |((p₁ - p₂) * starRingEnd ℂ (Q z)).re| ≤ ‖(p₁ - p₂) * starRingEnd ℂ (Q z)‖ := Complex.abs_re_le_norm _
            _ = ‖p₁ - p₂‖ * ‖Q z‖ := by rw [norm_mul, Complex.norm_conj]
            _ ≤ ‖p₁ - p₂‖ * MQ := mul_le_mul_of_nonneg_left hQz (norm_nonneg _)
        calc s z / 2 * |q z - ‖p₁‖ ^ 2| * |((p₁ - p₂) * starRingEnd ℂ (Q z)).re|
            ≤ s_hi / 2 * (q_hi + M_P ^ 2) * (‖p₁ - p₂‖ * MQ) :=
              mul_le_mul (mul_le_mul (by linarith) hq1 (abs_nonneg _) (by positivity)) hr1 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have h2 : |s z / 2 * (‖p₂‖ ^ 2 - ‖p₁‖ ^ 2) * (p₂ * starRingEnd ℂ (Q z)).re| ≤
          s_hi / 2 * (2 * M_P ^ 2) * MQ * ‖p₁ - p₂‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        have hsqd : |‖p₂‖ ^ 2 - ‖p₁‖ ^ 2| ≤ 2 * M_P * ‖p₁ - p₂‖ := by
          rw [show ‖p₂‖ ^ 2 - ‖p₁‖ ^ 2 = (‖p₂‖ + ‖p₁‖) * (‖p₂‖ - ‖p₁‖) by ring, abs_mul, abs_of_nonneg (by positivity)]
          have hd : |‖p₂‖ - ‖p₁‖| ≤ ‖p₁ - p₂‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le p₂ p₁
          exact mul_le_mul (by linarith) hd (abs_nonneg _) (by positivity)
        have hr2 : |(p₂ * starRingEnd ℂ (Q z)).re| ≤ M_P * MQ := by
          calc |(p₂ * starRingEnd ℂ (Q z)).re| ≤ ‖p₂ * starRingEnd ℂ (Q z)‖ := Complex.abs_re_le_norm _
            _ = ‖p₂‖ * ‖Q z‖ := by rw [norm_mul, Complex.norm_conj]
            _ ≤ M_P * MQ := mul_le_mul hp2 hQz (norm_nonneg _) hMP_nn
        calc s z / 2 * |‖p₂‖ ^ 2 - ‖p₁‖ ^ 2| * |(p₂ * starRingEnd ℂ (Q z)).re|
            ≤ s_hi / 2 * (2 * M_P * ‖p₁ - p₂‖) * (M_P * MQ) :=
              mul_le_mul (mul_le_mul (by linarith) hsqd (abs_nonneg _) (by positivity)) hr2 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have hsp : s z / 2 * (q z - ‖p₁‖ ^ 2) * (p₁ * starRingEnd ℂ (Q z)).re -
          s z / 2 * (q z - ‖p₂‖ ^ 2) * (p₂ * starRingEnd ℂ (Q z)).re =
          s z / 2 * (q z - ‖p₁‖ ^ 2) * ((p₁ - p₂) * starRingEnd ℂ (Q z)).re +
          s z / 2 * (‖p₂‖ ^ 2 - ‖p₁‖ ^ 2) * (p₂ * starRingEnd ℂ (Q z)).re := by
        simp only [sub_mul, Complex.sub_re]; ring
      rw [hsp]; dsimp [C_pot]; linarith [abs_add_le (s z / 2 * (q z - ‖p₁‖ ^ 2) * ((p₁ - p₂) * starRingEnd ℂ (Q z)).re)
        (s z / 2 * (‖p₂‖ ^ 2 - ‖p₁‖ ^ 2) * (p₂ * starRingEnd ℂ (Q z)).re)]
    have hcs_1 : Tendsto (fun n => C_pot * Real.sqrt ((volume (Metric.ball z₀ r₁)).toReal) *
        Real.sqrt (∫ z in Metric.ball z₀ r₁, ‖(W n).1 z - P₀ z‖ ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hP_s).const_mul (C_pot * Real.sqrt (volume (Metric.ball z₀ r₁)).toReal)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcs_1 ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hi1 : IntegrableOn (fun z => s z / 2 * (q z - ‖(W n).1 z‖ ^ 2) * ((W n).1 z * starRingEnd ℂ (Q z)).re) (Metric.ball z₀ r₁) :=
      (((hc.2.2.1.continuous.div_const 2).mul (hc.2.2.2.1.continuous.sub ((hW_ok n).1.continuous.norm.pow 2))).mul
        (Complex.continuous_re.comp ((hW_ok n).1.continuous.mul (Complex.continuous_conj.comp hQ.continuous)))).continuousOn.integrableOn_compact
        (isCompact_closedBall z₀ r₁) |>.mono_set Metric.ball_subset_closedBall
    have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r₁)) := isFiniteMeasure_ball z₀ r₁
    have hi2 : IntegrableOn (fun z => s z / 2 * (q z - ‖P₀ z‖ ^ 2) * (P₀ z * starRingEnd ℂ (Q z)).re) (Metric.ball z₀ r₁) := by
      have hm : AEStronglyMeasurable (fun z => s z / 2 * (q z - ‖P₀ z‖ ^ 2) * (P₀ z * starRingEnd ℂ (Q z)).re) (volume.restrict (Metric.ball z₀ r₁)) :=
        ((hc.2.2.1.continuous.div_const 2).aestronglyMeasurable.mul
          (hc.2.2.2.1.continuous.aestronglyMeasurable.sub (hP0_lp.norm.aestronglyMeasurable.pow 2))).mul
          (Complex.continuous_re.comp_aestronglyMeasurable (hP0_lp.aestronglyMeasurable.mul (Complex.continuous_conj.comp hQ.continuous).aestronglyMeasurable))
      refine Integrable.mono' (integrableOn_const (C := s_hi / 2 * (q_hi + M_P ^ 2) * (M_P * MQ)) (hs := measure_ball_lt_top.ne)) hm ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hP0_bdd] with z hz hp0
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (hc.2.2.2.2.2 z (subset_closure (hB1_Ω hz))).2.2.1.le two_pos.le)]
      have hq1 : |q z - ‖P₀ z‖ ^ 2| ≤ q_hi + M_P ^ 2 := by
        have := abs_sub (q z) (‖P₀ z‖ ^ 2); rw [abs_of_nonneg (sq_nonneg ‖P₀ z‖)] at this
        nlinarith [hq_hi_bd z (subset_closure (hB1_Ω hz)), pow_le_pow_left₀ (norm_nonneg _) hp0 2]
      have hr1 : |(P₀ z * starRingEnd ℂ (Q z)).re| ≤ M_P * MQ := by
        calc |(P₀ z * starRingEnd ℂ (Q z)).re| ≤ ‖P₀ z * starRingEnd ℂ (Q z)‖ := Complex.abs_re_le_norm _
          _ = ‖P₀ z‖ * ‖Q z‖ := by rw [norm_mul, Complex.norm_conj]
          _ ≤ M_P * MQ := mul_le_mul hp0 (hMQ_Ω z (hB1_Ω hz)) (norm_nonneg _) hMP_nn
      exact mul_le_mul (mul_le_mul (by linarith [hs_hi_bd z (subset_closure (hB1_Ω hz))]) hq1 (abs_nonneg _) (by positivity)) hr1 (abs_nonneg _) (by positivity)
    rw [Real.dist_eq, ← integral_sub hi1 hi2]
    have hbd1 : |∫ z in Metric.ball z₀ r₁, (s z / 2 * (q z - ‖(W n).1 z‖ ^ 2) * ((W n).1 z * starRingEnd ℂ (Q z)).re -
        s z / 2 * (q z - ‖P₀ z‖ ^ 2) * (P₀ z * starRingEnd ℂ (Q z)).re)| ≤
        C_pot * ∫ z in Metric.ball z₀ r₁, ‖(W n).1 z - P₀ z‖ := by
      rw [← integral_const_mul]
      refine ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
        (integral_mono_ae (hi1.sub hi2).norm (((hcomp_memLp_of_cont_ball (hW_ok n).1.continuous).sub hP0_lp).norm.integrable one_le_two |>.const_mul C_pot) ?_)
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hP_bdd_n n, hP0_bdd] with z hz hp1 hp2
      simpa [Real.norm_eq_abs] using hdiff_pt ((W n).1 z) (P₀ z) z hz hp1 hp2
    have hhold := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) (μ := volume.restrict (Metric.ball z₀ r₁))
      (by constructor <;> norm_num) (memLp_const (1 : ℝ) : MemLp (fun _ : ℂ => (1 : ℝ)) 2 (volume.restrict (Metric.ball z₀ r₁)))
      ((hcomp_memLp_of_cont_ball (hW_ok n).1.continuous).sub hP0_lp).norm
    have hcs : ∫ z in Metric.ball z₀ r₁, ‖(W n).1 z - P₀ z‖ ≤
        Real.sqrt (volume (Metric.ball z₀ r₁)).toReal * Real.sqrt (∫ z in Metric.ball z₀ r₁, ‖(W n).1 z - P₀ z‖ ^ 2) := by
      have h1 : (∫ _ : ℂ in Metric.ball z₀ r₁, ‖(1 : ℝ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (volume (Metric.ball z₀ r₁)).toReal := by
        simp [Measure.real, Real.sqrt_eq_rpow]
      have h2 : (∫ z in Metric.ball z₀ r₁, ‖‖((W n).1 - P₀) z‖‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
          Real.sqrt (∫ z in Metric.ball z₀ r₁, ‖(W n).1 z - P₀ z‖ ^ 2) := by
        simp only [Real.rpow_two, norm_norm, Pi.sub_apply, Real.sqrt_eq_rpow]
      rw [h1, h2] at hhold
      exact (by simp : ∫ z in Metric.ball z₀ r₁, ‖(W n).1 z - P₀ z‖ = ∫ z in Metric.ball z₀ r₁, ‖(1 : ℝ)‖ * ‖‖((W n).1 - P₀) z‖‖).le.trans hhold
    have hlt := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact (hbd1.trans (mul_le_mul_of_nonneg_left hcs hCpot_nn)).trans_lt (by rwa [← mul_assoc])
  have ht_all := (ht_kx.add ht_ky).sub ht_pot
  have hη_ev : ∀ᶠ n in atTop, η (σ n) ≤ 1 :=
    (hη_t.comp hσ_mono.tendsto_atTop).eventually (Iic_mem_nhds one_pos)
  have hbd_ev : ∀ᶠ n in atTop, |(∫ z in Metric.ball z₀ r₁, k z * (covX (W n) z * starRingEnd ℂ (Qx z - Complex.I * ((W n).2.1 z : ℂ) * Q z)).re) +
      (∫ z in Metric.ball z₀ r₁, k z * (covY (W n) z * starRingEnd ℂ (Qy z - Complex.I * ((W n).2.2 z : ℂ) * Q z)).re) -
      (∫ z in Metric.ball z₀ r₁, s z / 2 * (q z - ‖(W n).1 z‖ ^ 2) * ((W n).1 z * starRingEnd ℂ (Q z)).re)| ≤
      (1 + C_Q) * Real.sqrt (η (σ n)) := by
    filter_upwards [hη_ev] with n hη1
    have hA_Q : ∫ z in Ω, ((W n).2.1 z ^ 2 + (W n).2.2 z ^ 2) * ‖Q z‖ ^ 2 ≤ MQ ^ 2 * C_A := by
      rw [setIntegral_subset_of_zero hΩ.1.measurableSet Metric.isOpen_ball.measurableSet hB1_Ω fun z _ hb => by
        rw [h0_Q z hb, norm_zero]; ring]
      have hi_q : IntegrableOn (fun z => ((W n).2.1 z ^ 2 + (W n).2.2 z ^ 2) * ‖Q z‖ ^ 2) (Metric.ball z₀ r₁) :=
        (hcomp_memLp_real_of_cont_ball (z₀ := z₀) (r := r₁) (((hW_ok n).2.1.continuous.pow 2).add ((hW_ok n).2.2.continuous.pow 2))).integrable_mul
          (hcomp_memLp_real_of_cont_ball (z₀ := z₀) (r := r₁) (hQ.continuous.norm.pow 2))
      have hi_a : IntegrableOn (fun z => (W n).2.1 z ^ 2 + dx (W n).2.1 z ^ 2 + dy (W n).2.1 z ^ 2 +
          (W n).2.2 z ^ 2 + dx (W n).2.2 z ^ 2 + dy (W n).2.2 z ^ 2) (Metric.ball z₀ r₁) :=
        ((((((hcomp_memLp_real_of_cont_ball (hW_ok n).2.1.continuous).integrable_sq).add
          ((hcomp_memLp_real_of_cont_ball (contDiff_dx (hW_ok n).2.1).continuous).integrable_sq)).add
          ((hcomp_memLp_real_of_cont_ball (contDiff_dy (hW_ok n).2.1).continuous).integrable_sq)).add
          ((hcomp_memLp_real_of_cont_ball (hW_ok n).2.2.continuous).integrable_sq)).add
          ((hcomp_memLp_real_of_cont_ball (contDiff_dx (hW_ok n).2.2).continuous).integrable_sq)).add
          ((hcomp_memLp_real_of_cont_ball (contDiff_dy (hW_ok n).2.2).continuous).integrable_sq)
      calc ∫ z in Metric.ball z₀ r₁, ((W n).2.1 z ^ 2 + (W n).2.2 z ^ 2) * ‖Q z‖ ^ 2
          ≤ ∫ z in Metric.ball z₀ r₁, MQ ^ 2 * ((W n).2.1 z ^ 2 + dx (W n).2.1 z ^ 2 + dy (W n).2.1 z ^ 2 +
              (W n).2.2 z ^ 2 + dx (W n).2.2 z ^ 2 + dy (W n).2.2 z ^ 2) :=
            setIntegral_mono_on hi_q ((hi_a).const_mul (MQ ^ 2)) Metric.isOpen_ball.measurableSet fun z hz => by
              have hq2 := pow_le_pow_left₀ (norm_nonneg _) (hMQ_Ω z (hB1_Ω hz)) 2
              nlinarith [hq2, sq_nonneg ((W n).2.1 z), sq_nonneg ((W n).2.2 z),
                sq_nonneg (dx (W n).2.1 z), sq_nonneg (dy (W n).2.1 z), sq_nonneg (dx (W n).2.2 z), sq_nonneg (dy (W n).2.2 z), sq_nonneg MQ]
        _ = MQ ^ 2 * ∫ z in Metric.ball z₀ r₁, ((W n).2.1 z ^ 2 + dx (W n).2.1 z ^ 2 + dy (W n).2.1 z ^ 2 +
              (W n).2.2 z ^ 2 + dx (W n).2.2 z ^ 2 + dy (W n).2.2 z ^ 2) := integral_const_mul _ _
        _ ≤ MQ ^ 2 * C_A := mul_le_mul_of_nonneg_left
            (hA_H1_bd n) (sq_nonneg MQ)
    have hP_unif := approx_el_P_bound_unif hΩ hc (hW_ok n) hmin (hη_nn (σ n)) hη1
      (by rw [hW_E n]; exact hE_min (σ n)) (fun z hz => by rw [hW_norm n z]; exact hP_bd (σ n) z hz) hMP_nn
      hk_hi_bd hs_hi_bd hq_hi_bd hk_nn hs_nn hq_nn (by positivity)
      hQ hMQ_Ω hMQ_nn hMdQ_Ω hMdQ_nn hA_Q
    have hsp : ∫ z in Ω, (k z * ((covX (W n) z * starRingEnd ℂ (covX (Q, (W n).2.1, (W n).2.2) z)).re +
          (covY (W n) z * starRingEnd ℂ (covY (Q, (W n).2.1, (W n).2.2) z)).re) -
        s z / 2 * (q z - ‖(W n).1 z‖ ^ 2) * ((W n).1 z * starRingEnd ℂ (Q z)).re) =
        (∫ z in Metric.ball z₀ r₁, k z * (covX (W n) z * starRingEnd ℂ (Qx z - Complex.I * ((W n).2.1 z : ℂ) * Q z)).re) +
        (∫ z in Metric.ball z₀ r₁, k z * (covY (W n) z * starRingEnd ℂ (Qy z - Complex.I * ((W n).2.2 z : ℂ) * Q z)).re) -
        (∫ z in Metric.ball z₀ r₁, s z / 2 * (q z - ‖(W n).1 z‖ ^ 2) * ((W n).1 z * starRingEnd ℂ (Q z)).re) := by
      rw [setIntegral_subset_of_zero hΩ.1.measurableSet Metric.isOpen_ball.measurableSet hB1_Ω fun z _ hb => by
        change k z * ((covX (W n) z * starRingEnd ℂ (Qx z - Complex.I * ((W n).2.1 z : ℂ) * Q z)).re +
          (covY (W n) z * starRingEnd ℂ (Qy z - Complex.I * ((W n).2.2 z : ℂ) * Q z)).re) -
          s z / 2 * (q z - ‖(W n).1 z‖ ^ 2) * ((W n).1 z * starRingEnd ℂ (Q z)).re = 0
        rw [h0_Q z hb, h0_Qx z hb, h0_Qy z hb]; simp]
      have hi1 : IntegrableOn (fun z => k z * (covX (W n) z * starRingEnd ℂ (Qx z - Complex.I * ((W n).2.1 z : ℂ) * Q z)).re) (Metric.ball z₀ r₁) :=
        ((hc.1.continuous.mul (Complex.continuous_re.comp
          ((contDiff_covX (hW_ok n)).continuous.mul (Complex.continuous_conj.comp (hQx_c.sub ((continuous_const.mul (Complex.continuous_ofReal.comp (hW_ok n).2.1.continuous)).mul hQ.continuous)))))).continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ r₁)).mono_set Metric.ball_subset_closedBall
      have hi2 : IntegrableOn (fun z => k z * (covY (W n) z * starRingEnd ℂ (Qy z - Complex.I * ((W n).2.2 z : ℂ) * Q z)).re) (Metric.ball z₀ r₁) :=
        ((hc.1.continuous.mul (Complex.continuous_re.comp
          ((contDiff_covY (hW_ok n)).continuous.mul (Complex.continuous_conj.comp (hQy_c.sub ((continuous_const.mul (Complex.continuous_ofReal.comp (hW_ok n).2.2.continuous)).mul hQ.continuous)))))).continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ r₁)).mono_set Metric.ball_subset_closedBall
      have hi3 : IntegrableOn (fun z => s z / 2 * (q z - ‖(W n).1 z‖ ^ 2) * ((W n).1 z * starRingEnd ℂ (Q z)).re) (Metric.ball z₀ r₁) :=
        (((hc.2.2.1.continuous.div_const 2).mul (hc.2.2.2.1.continuous.sub ((hW_ok n).1.continuous.norm.pow 2))).mul
          (Complex.continuous_re.comp ((hW_ok n).1.continuous.mul (Complex.continuous_conj.comp hQ.continuous)))).continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ r₁) |>.mono_set Metric.ball_subset_closedBall
      have hi12 : IntegrableOn (fun z => k z * (covX (W n) z * starRingEnd ℂ (Qx z - Complex.I * ((W n).2.1 z : ℂ) * Q z)).re +
          k z * (covY (W n) z * starRingEnd ℂ (Qy z - Complex.I * ((W n).2.2 z : ℂ) * Q z)).re) (Metric.ball z₀ r₁) := hi1.add hi2
      rw [← MeasureTheory.integral_add hi1 hi2, ← MeasureTheory.integral_sub hi12 hi3]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by dsimp only [covX, covY, Qx, Qy]; ring
    rwa [hsp] at hP_unif
  have hRHS_t : Tendsto (fun n => (1 + C_Q) * Real.sqrt (η (σ n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp (hη_t.comp hσ_mono.tendsto_atTop)).const_mul (1 + C_Q)
  have h0 : (∫ z in Metric.ball z₀ r₁, k z * (covX₀ z * starRingEnd ℂ (Qx z - Complex.I * A₁ z * Q z)).re) +
      (∫ z in Metric.ball z₀ r₁, k z * (covY₀ z * starRingEnd ℂ (Qy z - Complex.I * A₂ z * Q z)).re) -
      (∫ z in Metric.ball z₀ r₁, s z / 2 * (q z - ‖P₀ z‖ ^ 2) * (P₀ z * starRingEnd ℂ (Q z)).re) = 0 :=
    abs_nonpos_iff.mp (le_of_tendsto_of_tendsto ht_all.abs hRHS_t hbd_ev)
  have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r₁)) := isFiniteMeasure_ball z₀ r₁
  have hi_k : ∀ {cv : ℂ → ℂ} {dQ : ℂ → ℂ} {A₀ : ℂ → ℂ},
      MemLp cv 2 (volume.restrict (Metric.ball z₀ r₁)) → Continuous dQ → MemLp A₀ 2 (volume.restrict (Metric.ball z₀ r₁)) →
      IntegrableOn (fun z => k z * (cv z * starRingEnd ℂ (dQ z - Complex.I * A₀ z * Q z)).re) (Metric.ball z₀ r₁) := fun {cv dQ A₀} hcv hdQ hA0 => by
    have hkQ_c : Continuous (fun z => (k z : ℂ) * (-Complex.I * Q z)) :=
      (Complex.continuous_ofReal.comp hc.1.continuous).mul (continuous_const.mul hQ.continuous)
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn hkQ_c.continuousOn
    have hkg : MemLp (fun z => (k z : ℂ) * (dQ z - Complex.I * A₀ z * Q z)) 2 (volume.restrict (Metric.ball z₀ r₁)) := by
      have h1 : MemLp (fun z => (k z : ℂ) * dQ z) 2 (volume.restrict (Metric.ball z₀ r₁)) :=
        hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₁) ((Complex.continuous_ofReal.comp hc.1.continuous).mul hdQ)
      have h2 : MemLp (fun z => ((k z : ℂ) * (-Complex.I * Q z)) * A₀ z) 2 (volume.restrict (Metric.ball z₀ r₁)) :=
        memLp_mul_bdd_left (le_max_right M 0) hkQ_c.aestronglyMeasurable
          ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)) hA0
      have heq : (fun z => (k z : ℂ) * (dQ z - Complex.I * A₀ z * Q z)) =
          fun z => (k z : ℂ) * dQ z + ((k z : ℂ) * (-Complex.I * Q z)) * A₀ z := funext fun _ => by ring
      rw [heq]; exact h1.add h2
    exact (Complex.reCLM.integrable_comp (hcv.integrable_mul (memLp_conj hkg))).congr
      (Filter.Eventually.of_forall fun z => by
        change (cv z * starRingEnd ℂ ((k z : ℂ) * (dQ z - Complex.I * A₀ z * Q z))).re = _
        rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring)
  have hi_p : IntegrableOn (fun z => s z / 2 * (q z - ‖P₀ z‖ ^ 2) * (P₀ z * starRingEnd ℂ (Q z)).re) (Metric.ball z₀ r₁) := by
    have hm : AEStronglyMeasurable (fun z => s z / 2 * (q z - ‖P₀ z‖ ^ 2) * (P₀ z * starRingEnd ℂ (Q z)).re) (volume.restrict (Metric.ball z₀ r₁)) :=
      ((hc.2.2.1.continuous.div_const 2).aestronglyMeasurable.mul (hc.2.2.2.1.continuous.aestronglyMeasurable.sub (hP0_lp.norm.aestronglyMeasurable.pow 2))).mul
        (Complex.continuous_re.comp_aestronglyMeasurable (hP0_lp.aestronglyMeasurable.mul (Complex.continuous_conj.comp hQ.continuous).aestronglyMeasurable))
    refine Integrable.mono' (integrableOn_const (C := s_hi / 2 * (q_hi + M_P ^ 2) * (M_P * MQ)) (hs := measure_ball_lt_top.ne)) hm ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hP0_bdd] with z hz hp0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (hc.2.2.2.2.2 z (subset_closure (hB1_Ω hz))).2.2.1.le two_pos.le)]
    have hq1 : |q z - ‖P₀ z‖ ^ 2| ≤ q_hi + M_P ^ 2 := by
      have := abs_sub (q z) (‖P₀ z‖ ^ 2); rw [abs_of_nonneg (sq_nonneg ‖P₀ z‖)] at this
      nlinarith [hq_hi_bd z (subset_closure (hB1_Ω hz)), pow_le_pow_left₀ (norm_nonneg _) hp0 2]
    have hr1 : |(P₀ z * starRingEnd ℂ (Q z)).re| ≤ M_P * MQ := by
      calc |(P₀ z * starRingEnd ℂ (Q z)).re| ≤ ‖P₀ z * starRingEnd ℂ (Q z)‖ := Complex.abs_re_le_norm _
        _ = ‖P₀ z‖ * ‖Q z‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ M_P * MQ := mul_le_mul hp0 (hMQ_Ω z (hB1_Ω hz)) (norm_nonneg _) hMP_nn
    exact mul_le_mul (mul_le_mul (by linarith [hs_hi_bd z (subset_closure (hB1_Ω hz))]) hq1 (abs_nonneg _) (by positivity)) hr1 (abs_nonneg _) (by positivity)
  have hcongr_k : ∫ z in Metric.ball z₀ r₁, (k z * (((Px₀ z - Complex.I * A₁ z * P₀ z) * starRingEnd ℂ (Qx z - Complex.I * A₁ z * Q z)).re +
        ((Py₀ z - Complex.I * A₂ z * P₀ z) * starRingEnd ℂ (Qy z - Complex.I * A₂ z * Q z)).re) -
      s z / 2 * (q z - ‖P₀ z‖ ^ 2) * (P₀ z * starRingEnd ℂ (Q z)).re) =
      ∫ z in Metric.ball z₀ r₁, (k z * (covX₀ z * starRingEnd ℂ (Qx z - Complex.I * A₁ z * Q z)).re +
        k z * (covY₀ z * starRingEnd ℂ (Qy z - Complex.I * A₂ z * Q z)).re -
        s z / 2 * (q z - ‖P₀ z‖ ^ 2) * (P₀ z * starRingEnd ℂ (Q z)).re) :=
    integral_congr_ae ((hcovX_eq.and hcovY_eq).mono fun z ⟨hx, hy⟩ => by
      dsimp only [covX₀, covY₀] at hx hy ⊢; rw [hx, hy]; ring)
  have hikx := hi_k hcovX0_lp hQx_c hA1_lp
  have hiky := hi_k hcovY0_lp hQy_c hA2_lp
  have hikxy : IntegrableOn (fun z => k z * (covX₀ z * starRingEnd ℂ (Qx z - Complex.I * A₁ z * Q z)).re +
      k z * (covY₀ z * starRingEnd ℂ (Qy z - Complex.I * A₂ z * Q z)).re) (Metric.ball z₀ r₁) := hikx.add hiky
  rw [hcongr_k, MeasureTheory.integral_sub hikxy hi_p, MeasureTheory.integral_add hikx hiky]
  exact h0

/-- Local interior compactness + elliptic bootstrap for any minimizing sequence on `Ω`. -/
lemma local_gl_limit_from_seq {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U_star : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    (hmin : ∀ W, okS W → energy Ω k a s q H U_star ≤ energy Ω k a s q H W)
    {U : ℕ → Field} {η : ℕ → ℝ} {M_P E_max : ℝ} {B_lim : ℂ → ℝ}
    (hU_ok : ∀ n, okS (U n)) (hP_bd : ∀ n, ∀ z ∈ Ω, ‖(U n).1 z‖ ≤ M_P) (hMP_nn : 0 ≤ M_P)
    (hE_bd : ∀ n, energy Ω k a s q H (U n) ≤ E_max)
    (hη_nn : ∀ n, 0 ≤ η n) (hη_t : Tendsto η atTop (𝓝 0))
    (hE_min : ∀ n, energy Ω k a s q H (U n) ≤ energy Ω k a s q H U_star + η n)
    (hB_l2 : MemLp B_lim 2 (volume.restrict Ω))
    (hB_weak : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
      Tendsto (fun n => ∫ z in Ω, B (U n) z * g z) atTop (𝓝 (∫ z in Ω, B_lim z * g z)))
    {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hcl_Ω : Metric.closedBall z₀ r₀ ⊆ Ω) :
    ∃ (U_sm : Field) (σ : ℕ → ℕ), okS U_sm ∧ StrictMono σ ∧
      B U_sm =ᵐ[volume.restrict (Metric.ball z₀ (3 * r₀ / 8))] B_lim ∧
      Tendsto (fun n => ∫ z in Metric.ball z₀ (3 * r₀ / 8), (‖(U (σ n)).1 z‖ - ‖U_sm.1 z‖) ^ 2) atTop (𝓝 0) ∧
      LocalEL (Metric.ball z₀ (3 * r₀ / 8)) k a s q H U_sm := by
  let r₁ : ℝ := 3 * r₀ / 4
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < r₀ := by dsimp [r₁]; linarith
  have hB0_Ω : Metric.ball z₀ r₀ ⊆ Ω := Metric.ball_subset_closedBall.trans hcl_Ω
  have hB1_B0 : Metric.ball z₀ r₁ ⊆ Metric.ball z₀ r₀ := Metric.ball_subset_ball hr₁_lt.le
  have hB1_Ω : Metric.ball z₀ r₁ ⊆ Ω := hB1_B0.trans hB0_Ω
  obtain ⟨Mk0, hMk0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.1.continuous.continuousOn
  obtain ⟨Ma0, hMa0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.2.1.continuous.continuousOn
  obtain ⟨Ms0, hMs0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.2.2.1.continuous.continuousOn
  obtain ⟨Mq0, hMq0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.2.2.2.1.continuous.continuousOn
  let k_hi := max Mk0 0; let a_hi := max Ma0 0; let s_hi := max Ms0 0; let q_hi := max Mq0 0
  have hk_hi_bd : ∀ z ∈ closure Ω, k z ≤ k_hi := fun z hz =>
    (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMk0 z hz : |k z| ≤ Mk0).trans (le_max_left _ _))
  have hs_hi_bd : ∀ z ∈ closure Ω, s z ≤ s_hi := fun z hz =>
    (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMs0 z hz : |s z| ≤ Ms0).trans (le_max_left _ _))
  have hq_hi_bd : ∀ z ∈ closure Ω, |q z| ≤ q_hi := fun z hz =>
    (by simpa [Real.norm_eq_abs] using hMq0 z hz : |q z| ≤ Mq0).trans (le_max_left _ _)
  have ha_hi_b : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖(a z : ℂ)‖ ≤ a_hi :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hc.2.2.2.2.2 z (subset_closure (hB1_Ω hz))).2.1.le]
      exact (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMa0 z (subset_closure (hB1_Ω hz)) : |a z| ≤ Ma0).trans (le_max_left _ _))
  have hk_hi_b : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖(k z : ℂ)‖ ≤ k_hi :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hc.2.2.2.2.2 z (subset_closure (hB1_Ω hz))).1.le]
      exact hk_hi_bd z (subset_closure (hB1_Ω hz))
  obtain ⟨D⟩ := local_gl_limit_subseq hΩ hc hU_ok hP_bd hMP_nn hE_bd hB_l2 hB_weak hr₀ hcl_Ω
  have hσ_mono := D.hσ_mono; let σ := D.σ; let W := D.W; have hW_ok := D.hW_ok
  have hW_norm := D.hW_norm; have hW_B := D.hW_B; have hW_E := D.hW_E
  let P₀ := D.P₀; let Px₀ := D.Px₀; let Py₀ := D.Py₀
  let A₁ := D.A₁; let A₂ := D.A₂; let A₁x := D.A₁x; let A₁y := D.A₁y; let A₂x := D.A₂x; let A₂y := D.A₂y
  let covX₀ := D.covX₀; let covY₀ := D.covY₀
  let Y := D.Y; let Yx := D.Yx; let Yy := D.Yy
  have hA_re := D.hA_re
  have hP0_lp := D.hP0_lp; have hPx0_lp := D.hPx0_lp; have hPy0_lp := D.hPy0_lp
  have hA1_lp := D.hA1_lp; have hA2_lp := D.hA2_lp
  have hA1x_lp := D.hA1x_lp; have hA1y_lp := D.hA1y_lp; have hA2x_lp := D.hA2x_lp; have hA2y_lp := D.hA2y_lp
  have hcovX0_lp := D.hcovX0_lp; have hcovY0_lp := D.hcovY0_lp
  have hP_s := D.hP_s; have hA1_s := D.hA1_s; have hA2_s := D.hA2_s
  have hP_w' := D.hP_w; have hPx_w' := D.hPx_w; have hPy_w' := D.hPy_w
  have hcovX_w' := D.hcovX_w; have hcovY_w' := D.hcovY_w
  have hP0_bdd := D.hP0_bdd; have hP_bdd_n := D.hP_bdd_n
  have hwgP := D.hwgP; have hwgA1 := D.hwgA1; have hwgA2 := D.hwgA2
  have hcovX_eq := D.hcovX_eq; have hcovY_eq := D.hcovY_eq
  have hdiv0 := D.hdiv0; have hB_eq_ae := D.hB_eq_ae
  have hY_l2 := D.hY_l2; have hYx_l2 := D.hYx_l2; have hYy_l2 := D.hYy_l2
  have hYx_def := D.hYx_def; have hYy_def := D.hYy_def
  let C_A := D.C_A; let C_cov := D.C_cov; let C_P_H1 := D.C_P_H1
  have hCA_nn := D.hCA_nn; have hCcov_nn := D.hCcov_nn; have hCPH1_nn := D.hCPH1_nn
  have hA_r1 := D.hA_r1; have hcov_r1 := D.hcov_r1; have hpx_bd := D.hpx_bd; have hpy_bd := D.hpy_bd
  have hA1P_lp : MemLp (fun z => A₁ z * P₀ z) 2 (volume.restrict (Metric.ball z₀ r₁)) :=
    memLp_mul_bdd_right hMP_nn hP0_lp.aestronglyMeasurable hP0_bdd hA1_lp
  have hA2P_lp : MemLp (fun z => A₂ z * P₀ z) 2 (volume.restrict (Metric.ball z₀ r₁)) :=
    memLp_mul_bdd_right hMP_nn hP0_lp.aestronglyMeasurable hP0_bdd hA2_lp
  -- `hwgY`: pass `approx_el_A_bound` to the limit along `σ`!
  have hwgY : HasWeakGrad (Metric.ball z₀ r₁) (fun z => (Y z : ℂ)) (fun z => (Yx z : ℂ)) (fun z => (Yy z : ℂ)) := by
    have hpass : ∀ (α₁ α₂ : ℂ → ℝ), ContDiff ℝ smTop α₁ → ContDiff ℝ smTop α₂ →
        HasCompactSupport α₁ → HasCompactSupport α₂ →
        tsupport α₁ ⊆ Metric.ball z₀ r₁ → tsupport α₂ ⊆ Metric.ball z₀ r₁ →
        ∫ z in Metric.ball z₀ r₁, (-(Yy z * α₁ z) + Yx z * α₂ z - Y z * (dy α₁ z - dx α₂ z)) = 0 := by
      intro α₁ α₂ hα1 hα2 _ _ hts1 hts2
      let QA : ℝ := ∫ z in Ω, (k z * M_P ^ 2 * (α₁ z ^ 2 + α₂ z ^ 2) + a z * (dx α₂ z - dy α₁ z) ^ 2)
      have h0_1 : ∀ z, z ∉ Metric.ball z₀ r₁ → α₁ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts1 hm)
      have h0_2 : ∀ z, z ∉ Metric.ball z₀ r₁ → α₂ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts2 hm)
      have h0_d1 : ∀ z, z ∉ Metric.ball z₀ r₁ → dy α₁ z = 0 := fun z hz =>
        dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport α₁).isOpen_compl.mem_nhds fun hm => hz (hts1 hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)
      have h0_d2 : ∀ z, z ∉ Metric.ball z₀ r₁ → dx α₂ z = 0 := fun z hz =>
        dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport α₂).isOpen_compl.mem_nhds fun hm => hz (hts2 hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)
      have ht_cur : ∀ {cv : ℕ → ℂ → ℂ} {cv₀ : ℂ → ℂ} {α : ℂ → ℝ},
          ContDiff ℝ smTop α →
          (∀ n, MemLp (cv n) 2 (volume.restrict (Metric.ball z₀ r₁))) →
          MemLp cv₀ 2 (volume.restrict (Metric.ball z₀ r₁)) →
          (∀ n, ∫ z in Metric.ball z₀ r₁, ‖cv n z‖ ^ 2 ≤ C_cov) →
          (∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
            Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, cv n z * starRingEnd ℂ (g z)) atTop
              (𝓝 (∫ z in Metric.ball z₀ r₁, cv₀ z * starRingEnd ℂ (g z)))) →
          Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, k z * (starRingEnd ℂ ((W n).1 z) * cv n z).im * α z) atTop
            (𝓝 (∫ z in Metric.ball z₀ r₁, k z * (starRingEnd ℂ (P₀ z) * cv₀ z).im * α z)) := by
        intro cv cv₀ α hα hcv_lp hcv0_lp hcv_bd hcv_w
        obtain ⟨Mka0, hMka0⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn (hc.1.continuous.mul hα.continuous).continuousOn
        let Mka := max Mka0 0
        have hMka_nn : 0 ≤ Mka := le_max_right _ _
        have hka_bd : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖((k z * α z : ℝ) : ℂ)‖ ≤ Mka :=
          (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
            rw [Complex.norm_real]; exact (hMka0 z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
        have hka_c : Continuous (fun z => ((k z * α z : ℝ) : ℂ)) := Complex.continuous_ofReal.comp (hc.1.continuous.mul hα.continuous)
        have hPka_s : Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖((k z * α z : ℝ) : ℂ) * (W n).1 z - ((k z * α z : ℝ) : ℂ) * P₀ z‖ ^ 2) atTop (𝓝 0) :=
          tendsto_l2_mul_bdd hMka_nn hka_bd hP_s
            (fun n => ((hcomp_memLp_of_cont_ball (hW_ok n).1.continuous).sub hP0_lp).norm.integrable_sq)
            (fun n => ((memLp_mul_bdd_left hMka_nn hka_c.aestronglyMeasurable hka_bd (hcomp_memLp_of_cont_ball (hW_ok n).1.continuous)).sub
              (memLp_mul_bdd_left hMka_nn hka_c.aestronglyMeasurable hka_bd hP0_lp)).norm.integrable_sq)
        have ht := tendsto_integral_weak_mul_strong Metric.isOpen_ball.measurableSet hCcov_nn
          hcv_lp hcv0_lp hcv_bd
          (fun n => memLp_mul_bdd_left hMka_nn hka_c.aestronglyMeasurable hka_bd (hcomp_memLp_of_cont_ball (hW_ok n).1.continuous))
          (memLp_mul_bdd_left hMka_nn hka_c.aestronglyMeasurable hka_bd hP0_lp)
          hPka_s hcv_w
        have him := Complex.continuous_im.continuousAt.tendsto.comp ht
        have hrew : ∀ {w : ℂ → ℂ} {p : ℂ → ℂ}, MemLp w 2 (volume.restrict (Metric.ball z₀ r₁)) →
            MemLp p 2 (volume.restrict (Metric.ball z₀ r₁)) →
            (∫ z in Metric.ball z₀ r₁, w z * starRingEnd ℂ (((k z * α z : ℝ) : ℂ) * p z)).im =
            ∫ z in Metric.ball z₀ r₁, k z * (starRingEnd ℂ (p z) * w z).im * α z := fun {w p} hw hp => by
          have hi := hw.integrable_mul (memLp_conj (memLp_mul_bdd_left hMka_nn hka_c.aestronglyMeasurable hka_bd hp))
          have him_eq : (∫ z in Metric.ball z₀ r₁, w z * starRingEnd ℂ (((k z * α z : ℝ) : ℂ) * p z)).im =
              ∫ z in Metric.ball z₀ r₁, (w z * starRingEnd ℂ (((k z * α z : ℝ) : ℂ) * p z)).im :=
            (Complex.imCLM.integral_comp_comm hi).symm
          rw [him_eq]
          exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
            simp only [map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
        rw [hrew hcv0_lp hP0_lp] at him
        exact him.congr fun n => hrew (hcv_lp n) (hcomp_memLp_of_cont_ball (hW_ok n).1.continuous)
      have ht_1 := ht_cur hα1 (fun n => hcomp_memLp_of_cont_ball (contDiff_covX (hW_ok n)).continuous) hcovX0_lp (fun n => (hcov_r1 n).1) hcovX_w'
      have ht_2 := ht_cur hα2 (fun n => hcomp_memLp_of_cont_ball (contDiff_covY (hW_ok n)).continuous) hcovY0_lp (fun n => (hcov_r1 n).2) hcovY_w'
      have ht_Y : Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, Yfield a H (W n) z * (dy α₁ z - dx α₂ z)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, Y z * (dy α₁ z - dx α₂ z))) := by
        let g : ℂ → ℝ := fun z => dy α₁ z - dx α₂ z
        have hg_c : Continuous g := (contDiff_dy hα1).continuous.sub (contDiff_dx hα2).continuous
        have hag_Ω : MemLp (Ω.indicator fun z => a z * g z) 2 (volume.restrict Ω) := by
          have : IsFiniteMeasure (volume.restrict Ω) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top⟩
          obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn (hc.2.1.continuous.mul hg_c).continuousOn
          have hm : AEStronglyMeasurable (Ω.indicator fun z => a z * g z) (volume.restrict Ω) :=
            ((aestronglyMeasurable_indicator_iff hΩ.1.measurableSet).mpr (hc.2.1.continuous.mul hg_c).aestronglyMeasurable).mono_measure Measure.restrict_le_self
          exact MemLp.of_bound hm (max M 0) ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
            rw [Set.indicator_of_mem hz]; by_cases hb : z ∈ Metric.ball z₀ r₁
            · exact (hM z (Metric.ball_subset_closedBall hb)).trans (le_max_left _ _)
            · dsimp [g]; rw [h0_d1 z hb, h0_d2 z hb, sub_self, mul_zero]; simp)
        have h1 := ((hB_weak _ hag_Ω).comp hσ_mono.tendsto_atTop).sub_const (∫ z in Metric.ball z₀ r₁, H z * g z)
        have hrew : ∀ (b : ℂ → ℝ), ∫ z in Ω, b z * Ω.indicator (fun w => a w * g w) z = ∫ z in Metric.ball z₀ r₁, b z * (a z * g z) := fun b => by
          rw [setIntegral_subset_of_zero hΩ.1.measurableSet Metric.isOpen_ball.measurableSet hB1_Ω fun z hz hb => by
            rw [Set.indicator_of_mem hz]; dsimp [g]; rw [h0_d1 z hb, h0_d2 z hb, sub_self, mul_zero, mul_zero]]
          exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => by rw [Set.indicator_of_mem (hB1_Ω hz)]
        have hlim_eq : (∫ z in Ω, B_lim z * Ω.indicator (fun w => a w * g w) z) - ∫ z in Metric.ball z₀ r₁, H z * g z =
            ∫ z in Metric.ball z₀ r₁, Y z * g z := by
          rw [hrew B_lim]
          have hi1r : IntegrableOn (fun z => B_lim z * (a z * g z)) (Metric.ball z₀ r₁) :=
            (hB_l2.mono_measure (Measure.restrict_mono hB1_Ω le_rfl)).integrable_mul (hcomp_memLp_real_of_cont_ball (hc.2.1.continuous.mul hg_c))
          have hi2r : IntegrableOn (fun z => H z * g z) (Metric.ball z₀ r₁) :=
            (hcomp_memLp_real_of_cont_ball hc.2.2.2.2.1.continuous).integrable_mul (hcomp_memLp_real_of_cont_ball hg_c)
          rw [← MeasureTheory.integral_sub hi1r hi2r]
          exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
            change B_lim z * (a z * g z) - H z * g z = D.Y z * g z
            rw [D.hY_def z]; ring
        rw [hlim_eq] at h1
        refine h1.congr fun n => ?_
        dsimp only [Function.comp_apply]
        rw [hrew (B (U (σ n)))]
        have hi1r : IntegrableOn (fun z => B (U (σ n)) z * (a z * g z)) (Metric.ball z₀ r₁) :=
          (hcomp_memLp_real_of_cont_ball (contDiff_B (hU_ok (σ n))).continuous).integrable_mul (hcomp_memLp_real_of_cont_ball (hc.2.1.continuous.mul hg_c))
        have hi2r : IntegrableOn (fun z => H z * g z) (Metric.ball z₀ r₁) :=
          (hcomp_memLp_real_of_cont_ball hc.2.2.2.2.1.continuous).integrable_mul (hcomp_memLp_real_of_cont_ball hg_c)
        rw [← MeasureTheory.integral_sub hi1r hi2r]
        exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
          dsimp [Yfield]; rw [hW_B n z]; ring
      have ht_all := (ht_1.neg.sub ht_2).sub ht_Y
      have habs_le : |-(∫ z in Metric.ball z₀ r₁, k z * (starRingEnd ℂ (P₀ z) * covX₀ z).im * α₁ z) -
          (∫ z in Metric.ball z₀ r₁, k z * (starRingEnd ℂ (P₀ z) * covY₀ z).im * α₂ z) -
          (∫ z in Metric.ball z₀ r₁, Y z * (dy α₁ z - dx α₂ z))| ≤ 0 := by
        have hEA_t : Tendsto (fun n => Real.sqrt (2 * η (σ n) * QA)) atTop (𝓝 0) := by
          have ht0 : Tendsto (fun n => 2 * η (σ n) * QA) atTop (𝓝 0) := by
            simpa using ((hη_t.comp hσ_mono.tendsto_atTop).const_mul 2).mul_const QA
          simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht0
        refine le_of_tendsto_of_tendsto ht_all.abs hEA_t (Filter.Eventually.of_forall fun n => ?_)
        have hbd := approx_el_A_bound hΩ hc (hW_ok n) hmin (hη_nn (σ n)) (by rw [hW_E n]; exact hE_min (σ n))
          (fun z hz => by rw [hW_norm n z]; exact hP_bd (σ n) z hz) hα1 hα2
        have hsp : ∫ z in Ω, (-k z * (starRingEnd ℂ ((W n).1 z) * covX (W n) z).im * α₁ z -
            k z * (starRingEnd ℂ ((W n).1 z) * covY (W n) z).im * α₂ z -
            Yfield a H (W n) z * (dy α₁ z - dx α₂ z)) =
            -(∫ z in Metric.ball z₀ r₁, k z * (starRingEnd ℂ ((W n).1 z) * covX (W n) z).im * α₁ z) -
            (∫ z in Metric.ball z₀ r₁, k z * (starRingEnd ℂ ((W n).1 z) * covY (W n) z).im * α₂ z) -
            (∫ z in Metric.ball z₀ r₁, Yfield a H (W n) z * (dy α₁ z - dx α₂ z)) := by
          rw [setIntegral_subset_of_zero hΩ.1.measurableSet Metric.isOpen_ball.measurableSet hB1_Ω fun z _ hb => by
            rw [h0_1 z hb, h0_2 z hb, h0_d1 z hb, h0_d2 z hb]; ring]
          have hi1 : IntegrableOn (fun z => k z * (starRingEnd ℂ ((W n).1 z) * covX (W n) z).im * α₁ z) (Metric.ball z₀ r₁) :=
            (hcomp_memLp_real_of_cont_ball (r := r₁) (hc.1.continuous.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp (hW_ok n).1.continuous).mul (contDiff_covX (hW_ok n)).continuous)))).integrable_mul (hcomp_memLp_real_of_cont_ball hα1.continuous)
          have hi2 : IntegrableOn (fun z => k z * (starRingEnd ℂ ((W n).1 z) * covY (W n) z).im * α₂ z) (Metric.ball z₀ r₁) :=
            (hcomp_memLp_real_of_cont_ball (r := r₁) (hc.1.continuous.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp (hW_ok n).1.continuous).mul (contDiff_covY (hW_ok n)).continuous)))).integrable_mul (hcomp_memLp_real_of_cont_ball hα2.continuous)
          have hi3 : IntegrableOn (fun z => Yfield a H (W n) z * (dy α₁ z - dx α₂ z)) (Metric.ball z₀ r₁) :=
            (hcomp_memLp_real_of_cont_ball (r := r₁) (contDiff_Yfield hc (hW_ok n)).continuous).integrable_mul (hcomp_memLp_real_of_cont_ball ((contDiff_dy hα1).continuous.sub (contDiff_dx hα2).continuous))
          have hi12 : IntegrableOn (fun z => -(k z * (starRingEnd ℂ ((W n).1 z) * covX (W n) z).im * α₁ z) - k z * (starRingEnd ℂ ((W n).1 z) * covY (W n) z).im * α₂ z) (Metric.ball z₀ r₁) :=
            hi1.neg.sub hi2
          rw [← MeasureTheory.integral_neg (f := fun z => k z * (starRingEnd ℂ ((W n).1 z) * covX (W n) z).im * α₁ z),
              ← MeasureTheory.integral_sub (f := fun z => -(k z * (starRingEnd ℂ ((W n).1 z) * covX (W n) z).im * α₁ z)) hi1.neg hi2,
              ← MeasureTheory.integral_sub hi12 hi3]
          exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by ring
        rwa [hsp] at hbd
      have h0 : -(∫ z in Metric.ball z₀ r₁, k z * (starRingEnd ℂ (P₀ z) * covX₀ z).im * α₁ z) -
          (∫ z in Metric.ball z₀ r₁, k z * (starRingEnd ℂ (P₀ z) * covY₀ z).im * α₂ z) -
          (∫ z in Metric.ball z₀ r₁, Y z * (dy α₁ z - dx α₂ z)) = 0 := abs_nonpos_iff.mp habs_le
      have hi1 : IntegrableOn (fun z => (starRingEnd ℂ (P₀ z) * covX₀ z).im * (k z * α₁ z)) (Metric.ball z₀ r₁) :=
        (Complex.imCLM.comp_memLp' (memLp_mul_bdd_left hMP_nn (memLp_conj hP0_lp).aestronglyMeasurable (hP0_bdd.mono fun _ h => by rwa [Complex.norm_conj]) hcovX0_lp))
          |>.integrable_mul (hcomp_memLp_real_of_cont_ball (hc.1.continuous.mul hα1.continuous))
      have hi2 : IntegrableOn (fun z => (starRingEnd ℂ (P₀ z) * covY₀ z).im * (k z * α₂ z)) (Metric.ball z₀ r₁) :=
        (Complex.imCLM.comp_memLp' (memLp_mul_bdd_left hMP_nn (memLp_conj hP0_lp).aestronglyMeasurable (hP0_bdd.mono fun _ h => by rwa [Complex.norm_conj]) hcovY0_lp))
          |>.integrable_mul (hcomp_memLp_real_of_cont_ball (hc.1.continuous.mul hα2.continuous))
      have hi3 : IntegrableOn (fun z => Y z * (dy α₁ z - dx α₂ z)) (Metric.ball z₀ r₁) :=
        (Complex.reCLM.comp_memLp' hY_l2).integrable_mul (hcomp_memLp_real_of_cont_ball ((contDiff_dy hα1).continuous.sub (contDiff_dx hα2).continuous))
      have h1' : IntegrableOn (fun z => -(Yy z * α₁ z)) (Metric.ball z₀ r₁) :=
        hi1.neg.congr ((D.hcovX_eq.and D.hYy_def).mono fun z ⟨hx, hy⟩ => by
          dsimp only at hx; change -((starRingEnd ℂ (D.P₀ z) * D.covX₀ z).im * (k z * α₁ z)) = -(D.Yy z * α₁ z)
          rw [hy, ← hx]; ring)
      have h2' : IntegrableOn (fun z => Yx z * α₂ z) (Metric.ball z₀ r₁) :=
        hi2.neg.congr ((D.hcovY_eq.and D.hYx_def).mono fun z ⟨hy, hx⟩ => by
          dsimp only at hy; change -((starRingEnd ℂ (D.P₀ z) * D.covY₀ z).im * (k z * α₂ z)) = D.Yx z * α₂ z
          rw [hx, ← hy]; ring)
      have h12' : IntegrableOn (fun z => -(Yy z * α₁ z) + Yx z * α₂ z) (Metric.ball z₀ r₁) := h1'.add h2'
      have heq1 : ∫ z in Metric.ball z₀ r₁, -(Yy z * α₁ z) = -(∫ z in Metric.ball z₀ r₁, k z * (starRingEnd ℂ (P₀ z) * covX₀ z).im * α₁ z) := by
        rw [← MeasureTheory.integral_neg]
        exact integral_congr_ae ((D.hcovX_eq.and D.hYy_def).mono fun z ⟨hx, hy⟩ => by
          dsimp only at hx; change -(D.Yy z * α₁ z) = -(k z * (starRingEnd ℂ (D.P₀ z) * D.covX₀ z).im * α₁ z)
          rw [hy, ← hx])
      have heq2 : ∫ z in Metric.ball z₀ r₁, Yx z * α₂ z = -(∫ z in Metric.ball z₀ r₁, k z * (starRingEnd ℂ (P₀ z) * covY₀ z).im * α₂ z) := by
        rw [← MeasureTheory.integral_neg]
        exact integral_congr_ae ((D.hcovY_eq.and D.hYx_def).mono fun z ⟨hy, hx⟩ => by
          dsimp only at hy; change D.Yx z * α₂ z = -(k z * (starRingEnd ℂ (D.P₀ z) * D.covY₀ z).im * α₂ z)
          rw [hx, ← hy]; ring)
      rw [MeasureTheory.integral_sub h12' hi3, MeasureTheory.integral_add h1' h2', heq1, heq2]
      linarith [h0]
    constructor
    · intro φ hφ hcs hts
      have h := hpass (fun _ => 0) φ contDiff_const hφ (HasCompactSupport.zero) hcs (by simp) hts
      have hi1 : IntegrableOn (fun z => Y z * dx φ z) (Metric.ball z₀ r₁) :=
        (Complex.reCLM.comp_memLp' hY_l2).integrable_mul (hcomp_memLp_real_of_cont_ball (contDiff_dx hφ).continuous)
      have hi2 : IntegrableOn (fun z => Yx z * φ z) (Metric.ball z₀ r₁) :=
        (Complex.reCLM.comp_memLp' hYx_l2).integrable_mul (hcomp_memLp_real_of_cont_ball hφ.continuous)
      have hdx_r : ∫ z in Metric.ball z₀ r₁, Y z * dx φ z = -∫ z in Metric.ball z₀ r₁, Yx z * φ z := by
        have heq := (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
          show -(Yy z * 0) + Yx z * φ z - Y z * (dy (fun _ : ℂ => (0 : ℝ)) z - dx φ z) = Yx z * φ z + Y z * dx φ z
          simp [dy]).symm.trans h
        rw [MeasureTheory.integral_add hi2 hi1] at heq; linarith
      calc ∫ z in Metric.ball z₀ r₁, (Y z : ℂ) * (dx φ z : ℂ)
          = ∫ z in Metric.ball z₀ r₁, Complex.ofRealCLM (Y z * dx φ z) :=
            setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by change _ = ((Y _ * dx φ _ : ℝ) : ℂ); push_cast; ring
        _ = Complex.ofRealCLM (∫ z in Metric.ball z₀ r₁, Y z * dx φ z) := Complex.ofRealCLM.integral_comp_comm hi1
        _ = -((∫ z in Metric.ball z₀ r₁, Yx z * φ z : ℝ) : ℂ) := by change ((∫ _ in _, _ : ℝ) : ℂ) = _; rw [hdx_r, Complex.ofReal_neg]
        _ = -(Complex.ofRealCLM (∫ z in Metric.ball z₀ r₁, Yx z * φ z)) := rfl
        _ = -(∫ z in Metric.ball z₀ r₁, Complex.ofRealCLM (Yx z * φ z)) := by rw [← Complex.ofRealCLM.integral_comp_comm hi2]
        _ = -∫ z in Metric.ball z₀ r₁, (Yx z : ℂ) * (φ z : ℂ) := by
            congr 1; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by change ((Yx _ * φ _ : ℝ) : ℂ) = _; push_cast; ring
    · intro φ hφ hcs hts
      have h := hpass φ (fun _ => 0) hφ contDiff_const hcs (HasCompactSupport.zero) hts (by simp)
      have hi1 : IntegrableOn (fun z => Y z * dy φ z) (Metric.ball z₀ r₁) :=
        (Complex.reCLM.comp_memLp' hY_l2).integrable_mul (hcomp_memLp_real_of_cont_ball (contDiff_dy hφ).continuous)
      have hi2 : IntegrableOn (fun z => Yy z * φ z) (Metric.ball z₀ r₁) :=
        (Complex.reCLM.comp_memLp' hYy_l2).integrable_mul (hcomp_memLp_real_of_cont_ball hφ.continuous)
      have hdy_r : ∫ z in Metric.ball z₀ r₁, Y z * dy φ z = -∫ z in Metric.ball z₀ r₁, Yy z * φ z := by
        have heq := (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
          show -(Yy z * φ z) + Yx z * 0 - Y z * (dy φ z - dx (fun _ : ℂ => (0 : ℝ)) z) = -(Yy z * φ z) - Y z * dy φ z
          simp [dx]).symm.trans h
        have hi2n : IntegrableOn (fun z => -(Yy z * φ z)) (Metric.ball z₀ r₁) := hi2.neg
        rw [MeasureTheory.integral_sub hi2n hi1, MeasureTheory.integral_neg] at heq
        linarith [heq]
      calc ∫ z in Metric.ball z₀ r₁, (Y z : ℂ) * (dy φ z : ℂ)
          = ∫ z in Metric.ball z₀ r₁, Complex.ofRealCLM (Y z * dy φ z) :=
            setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by change _ = ((Y _ * dy φ _ : ℝ) : ℂ); push_cast; ring
        _ = Complex.ofRealCLM (∫ z in Metric.ball z₀ r₁, Y z * dy φ z) := Complex.ofRealCLM.integral_comp_comm hi1
        _ = -((∫ z in Metric.ball z₀ r₁, Yy z * φ z : ℝ) : ℂ) := by change ((∫ _ in _, _ : ℝ) : ℂ) = _; rw [hdy_r, Complex.ofReal_neg]
        _ = -(Complex.ofRealCLM (∫ z in Metric.ball z₀ r₁, Yy z * φ z)) := rfl
        _ = -(∫ z in Metric.ball z₀ r₁, Complex.ofRealCLM (Yy z * φ z)) := by rw [← Complex.ofRealCLM.integral_comp_comm hi2]
        _ = -∫ z in Metric.ball z₀ r₁, (Yy z : ℂ) * (φ z : ℂ) := by
            congr 1; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by change ((Yy _ * φ _ : ℝ) : ℂ) = _; push_cast; ring
  -- `hA_ibp`: pass smooth product rule + `div A = 0` to the limit along `σ`!
  have hA_ibp : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r₁ →
      ∫ z in Metric.ball z₀ r₁, (A₁ z * P₀ z * (dx φ z : ℂ) + A₂ z * P₀ z * (dy φ z : ℂ)) =
      -∫ z in Metric.ball z₀ r₁, (A₁ z * Px₀ z + A₂ z * Py₀ z) * (φ z : ℂ) := by
    intro φ hφ hcs hts
    obtain ⟨Mφ0, hMφ0⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn hφ.continuous.continuousOn
    obtain ⟨Md0, hMd0⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn
      ((contDiff_dx hφ).continuous.norm.add (contDiff_dy hφ).continuous.norm).continuousOn
    let Mφ := max Mφ0 0; let Md := max Md0 0
    have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
    have hMd_nn : 0 ≤ Md := le_max_right _ _
    have hφ_bd : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖(φ z : ℂ)‖ ≤ Mφ :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
        rw [Complex.norm_real]; exact (hMφ0 z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
    have hdx_bd : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖(dx φ z : ℂ)‖ ≤ Md :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
        rw [Complex.norm_real]
        have hb := hMd0 z (Metric.ball_subset_closedBall hz)
        dsimp only [Pi.add_apply] at hb
        rw [Real.norm_of_nonneg (by positivity)] at hb
        exact (le_add_of_nonneg_right (norm_nonneg (dy φ z))).trans (hb.trans (le_max_left _ _))
    have hdy_bd : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖(dy φ z : ℂ)‖ ≤ Md :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
        rw [Complex.norm_real]
        have hb := hMd0 z (Metric.ball_subset_closedBall hz)
        dsimp only [Pi.add_apply] at hb
        rw [Real.norm_of_nonneg (by positivity)] at hb
        exact (le_add_of_nonneg_left (norm_nonneg (dx φ z))).trans (hb.trans (le_max_left _ _))
    have hterm_l : ∀ {An : ℕ → ℂ → ℝ} {A₀ : ℂ → ℂ} {dφ : ℂ → ℝ},
        (∀ n, ContDiff ℝ smTop (An n)) → ContDiff ℝ smTop dφ →
        (∀ z, (A₀ z).im = 0) →
        MemLp A₀ 2 (volume.restrict (Metric.ball z₀ r₁)) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖(An n z : ℂ) - A₀ z‖ ^ 2) atTop (𝓝 0) →
        (∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₁)), ‖(dφ z : ℂ)‖ ≤ Md) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, (An n z : ℂ) * (W n).1 z * (dφ z : ℂ)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, A₀ z * P₀ z * (dφ z : ℂ))) := fun {An A₀ dφ} hAn hdφ hA0_im hA0_lp hAs hd_bd => by
      have hd_lp := hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₁) (Complex.continuous_ofReal.comp hdφ.continuous)
      have hAd_s := tendsto_l2_mul_bdd hMd_nn hd_bd hAs
        (fun n => ((hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hAn n).continuous)).sub hA0_lp).norm.integrable_sq)
        (fun n => ((memLp_mul_bdd_left hMd_nn hd_lp.aestronglyMeasurable hd_bd (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hAn n).continuous))).sub
          (memLp_mul_bdd_left hMd_nn hd_lp.aestronglyMeasurable hd_bd hA0_lp)).norm.integrable_sq)
      have hbd_P : ∀ n, ∫ z in Metric.ball z₀ r₁, ‖(W n).1 z‖ ^ 2 ≤ M_P ^ 2 * (volume (Metric.ball z₀ r₁)).toReal := fun n => by
        have h := setIntegral_mono_on (hcomp_memLp_of_cont_ball (hW_ok n).1.continuous).norm.integrable_sq
          (integrableOn_const (C := M_P ^ 2) (hs := measure_ball_lt_top.ne)) Metric.isOpen_ball.measurableSet
          fun z hz => pow_le_pow_left₀ (norm_nonneg _) (by rw [hW_norm n z]; exact hP_bd (σ n) z (hB1_Ω hz)) 2
        rw [setIntegral_const, smul_eq_mul, Measure.real] at h; linarith
      have ht := tendsto_integral_weak_mul_strong Metric.isOpen_ball.measurableSet (by positivity)
        (fun n => hcomp_memLp_of_cont_ball (hW_ok n).1.continuous) hP0_lp hbd_P
        (fun n => memLp_conj (memLp_mul_bdd_left hMd_nn hd_lp.aestronglyMeasurable hd_bd (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hAn n).continuous))))
        (memLp_conj (memLp_mul_bdd_left hMd_nn hd_lp.aestronglyMeasurable hd_bd hA0_lp))
        (hAd_s.congr fun n => setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
          change ‖(dφ z : ℂ) * (An n z : ℂ) - (dφ z : ℂ) * A₀ z‖ ^ 2 =
            ‖starRingEnd ℂ ((dφ z : ℂ) * (An n z : ℂ)) - starRingEnd ℂ ((dφ z : ℂ) * A₀ z)‖ ^ 2
          rw [← map_sub, Complex.norm_conj])
        hP_w'
      have ht' : Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, (W n).1 z * starRingEnd ℂ (starRingEnd ℂ ((dφ z : ℂ) * (An n z : ℂ)))) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, P₀ z * starRingEnd ℂ (starRingEnd ℂ ((dφ z : ℂ) * A₀ z)))) := ht
      rw [show (∫ z in Metric.ball z₀ r₁, P₀ z * starRingEnd ℂ (starRingEnd ℂ ((dφ z : ℂ) * A₀ z))) =
          ∫ z in Metric.ball z₀ r₁, A₀ z * P₀ z * (dφ z : ℂ) from
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
          rw [RingHomCompTriple.comp_apply, RingHom.id_apply]; ring] at ht'
      exact ht'.congr fun n => setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
        rw [RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    have hterm_r : ∀ {An : ℕ → ℂ → ℝ} {A₀ : ℂ → ℂ} {dPn : ℕ → ℂ → ℂ} {dP₀ : ℂ → ℂ},
        (∀ n, ContDiff ℝ smTop (An n)) → (∀ z, (A₀ z).im = 0) →
        MemLp A₀ 2 (volume.restrict (Metric.ball z₀ r₁)) →
        (∀ n, MemLp (dPn n) 2 (volume.restrict (Metric.ball z₀ r₁))) →
        MemLp dP₀ 2 (volume.restrict (Metric.ball z₀ r₁)) →
        (∀ n, ∫ z in Metric.ball z₀ r₁, ‖dPn n z‖ ^ 2 ≤ C_P_H1) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, ‖(An n z : ℂ) - A₀ z‖ ^ 2) atTop (𝓝 0) →
        (∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict (Metric.ball z₀ r₁)) →
          Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, dPn n z * starRingEnd ℂ (g z)) atTop
            (𝓝 (∫ z in Metric.ball z₀ r₁, dP₀ z * starRingEnd ℂ (g z)))) →
        Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, (An n z : ℂ) * dPn n z * (φ z : ℂ)) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, A₀ z * dP₀ z * (φ z : ℂ))) := fun {An A₀ dPn dP₀} hAn _ hA0_lp hdPn hdP0 hbd hAs hw => by
      have hφ_lp := hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₁) (Complex.continuous_ofReal.comp hφ.continuous)
      have hAφ_s := tendsto_l2_mul_bdd hMφ_nn hφ_bd hAs
        (fun n => ((hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hAn n).continuous)).sub hA0_lp).norm.integrable_sq)
        (fun n => ((memLp_mul_bdd_left hMφ_nn hφ_lp.aestronglyMeasurable hφ_bd (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hAn n).continuous))).sub
          (memLp_mul_bdd_left hMφ_nn hφ_lp.aestronglyMeasurable hφ_bd hA0_lp)).norm.integrable_sq)
      have ht := tendsto_integral_weak_mul_strong Metric.isOpen_ball.measurableSet hCPH1_nn hdPn hdP0 hbd
        (fun n => memLp_conj (memLp_mul_bdd_left hMφ_nn hφ_lp.aestronglyMeasurable hφ_bd (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (hAn n).continuous))))
        (memLp_conj (memLp_mul_bdd_left hMφ_nn hφ_lp.aestronglyMeasurable hφ_bd hA0_lp))
        (hAφ_s.congr fun n => setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
          change ‖(φ z : ℂ) * (An n z : ℂ) - (φ z : ℂ) * A₀ z‖ ^ 2 =
            ‖starRingEnd ℂ ((φ z : ℂ) * (An n z : ℂ)) - starRingEnd ℂ ((φ z : ℂ) * A₀ z)‖ ^ 2
          rw [← map_sub, Complex.norm_conj])
        hw
      have ht' : Tendsto (fun n => ∫ z in Metric.ball z₀ r₁, dPn n z * starRingEnd ℂ (starRingEnd ℂ ((φ z : ℂ) * (An n z : ℂ)))) atTop
          (𝓝 (∫ z in Metric.ball z₀ r₁, dP₀ z * starRingEnd ℂ (starRingEnd ℂ ((φ z : ℂ) * A₀ z)))) := ht
      rw [show (∫ z in Metric.ball z₀ r₁, dP₀ z * starRingEnd ℂ (starRingEnd ℂ ((φ z : ℂ) * A₀ z))) =
          ∫ z in Metric.ball z₀ r₁, A₀ z * dP₀ z * (φ z : ℂ) from
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
          rw [RingHomCompTriple.comp_apply, RingHom.id_apply]; ring] at ht'
      exact ht'.congr fun n => setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
        rw [RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    have hL1 := hterm_l (fun n => (hW_ok n).2.1) (contDiff_dx hφ) (fun z => (hA_re z).1) hA1_lp hA1_s hdx_bd
    have hL2 := hterm_l (fun n => (hW_ok n).2.2) (contDiff_dy hφ) (fun z => (hA_re z).2.1) hA2_lp hA2_s hdy_bd
    have hR1 := hterm_r (fun n => (hW_ok n).2.1) (fun z => (hA_re z).1) hA1_lp
      (fun n => hcomp_memLp_of_cont_ball ((((hW_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_x_eq_fderiv ((hW_ok n).1.differentiable smTop_ne_zero z)).symm))
      hPx0_lp hpx_bd hA1_s hPx_w'
    have hR2 := hterm_r (fun n => (hW_ok n).2.2) (fun z => (hA_re z).2.1) hA2_lp
      (fun n => hcomp_memLp_of_cont_ball ((((hW_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_y_eq_fderiv ((hW_ok n).1.differentiable smTop_ne_zero z)).symm))
      hPy0_lp hpy_bd hA2_s hPy_w'
    have hmatch : ∀ n,
        (∫ z in Metric.ball z₀ r₁, ((W n).2.1 z : ℂ) * (W n).1 z * (dx φ z : ℂ)) +
        (∫ z in Metric.ball z₀ r₁, ((W n).2.2 z : ℂ) * (W n).1 z * (dy φ z : ℂ)) =
        -((∫ z in Metric.ball z₀ r₁, ((W n).2.1 z : ℂ) * deriv (fun t : ℝ => (W n).1 (z + (t : ℂ))) 0 * (φ z : ℂ)) +
          (∫ z in Metric.ball z₀ r₁, ((W n).2.2 z : ℂ) * deriv (fun t : ℝ => (W n).1 (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ))) := fun n => by
      have h0_φ : ∀ z, z ∉ Metric.ball z₀ r₁ → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)
      have h0_x : ∀ z, z ∉ Metric.ball z₀ r₁ → dx φ z = 0 := fun z hz =>
        dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)
      have h0_y : ∀ z, z ∉ Metric.ball z₀ r₁ → dy φ z = 0 := fun z hz =>
        dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)
      have hibp1 := integral_mul_dx_univ_c (f := fun z => ((W n).2.1 z : ℂ) * (W n).1 z)
        ((Complex.ofRealCLM.contDiff.comp (hW_ok n).2.1).mul (hW_ok n).1) hφ hcs
      have hibp2 := integral_mul_dy_univ_c (f := fun z => ((W n).2.2 z : ℂ) * (W n).1 z)
        ((Complex.ofRealCLM.contDiff.comp (hW_ok n).2.2).mul (hW_ok n).1) hφ hcs
      have hd1 : ∀ z, deriv (fun t : ℝ => ((W n).2.1 (z + (t : ℂ)) : ℂ) * (W n).1 (z + (t : ℂ))) 0 =
          (dx (W n).2.1 z : ℂ) * (W n).1 z + ((W n).2.1 z : ℂ) * deriv (fun t : ℝ => (W n).1 (z + (t : ℂ))) 0 := fun z => by
        have hlin : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
        have ha : HasDerivAt (fun t : ℝ => ((W n).2.1 (z + (t : ℂ)) : ℂ)) (dx (W n).2.1 z : ℂ) 0 := by
          have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using ((hW_ok n).2.1.differentiable smTop_ne_zero z).hasFDerivAt) hlin
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).congr_deriv (by
            change ((fderiv ℝ (W n).2.1 z 1 : ℝ) : ℂ) = (dx (W n).2.1 z : ℂ)
            rw [dx_eq_fderiv ((hW_ok n).2.1.differentiable smTop_ne_zero z)])
        have hp_hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using ((hW_ok n).1.differentiable smTop_ne_zero z).hasFDerivAt) hlin
        have hp : HasDerivAt (fun t : ℝ => (W n).1 (z + (t : ℂ))) (deriv (fun t : ℝ => (W n).1 (z + (t : ℂ))) 0) 0 := by
          have hd_eq : deriv (fun t : ℝ => (W n).1 (z + (t : ℂ))) 0 = fderiv ℝ (W n).1 z 1 := hp_hd.deriv
          rw [hd_eq]; exact hp_hd
        have hmul := (ha.mul hp).deriv; change deriv (fun t : ℝ => ((W n).2.1 (z + (t : ℂ)) : ℂ) * (W n).1 (z + (t : ℂ))) 0 = _ at hmul; simpa only [Complex.ofReal_zero, add_zero] using hmul
      have hd2 : ∀ z, deriv (fun t : ℝ => ((W n).2.2 (z + Complex.I * (t : ℂ)) : ℂ) * (W n).1 (z + Complex.I * (t : ℂ))) 0 =
          (dy (W n).2.2 z : ℂ) * (W n).1 z + ((W n).2.2 z : ℂ) * deriv (fun t : ℝ => (W n).1 (z + Complex.I * (t : ℂ))) 0 := fun z => by
        have hlin : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
        have ha : HasDerivAt (fun t : ℝ => ((W n).2.2 (z + Complex.I * (t : ℂ)) : ℂ)) (dy (W n).2.2 z : ℂ) 0 := by
          have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using ((hW_ok n).2.2.differentiable smTop_ne_zero z).hasFDerivAt) hlin
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).congr_deriv (by
            change ((fderiv ℝ (W n).2.2 z Complex.I : ℝ) : ℂ) = (dy (W n).2.2 z : ℂ)
            rw [dy_eq_fderiv ((hW_ok n).2.2.differentiable smTop_ne_zero z)])
        have hp_hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using ((hW_ok n).1.differentiable smTop_ne_zero z).hasFDerivAt) hlin
        have hp : HasDerivAt (fun t : ℝ => (W n).1 (z + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => (W n).1 (z + Complex.I * (t : ℂ))) 0) 0 := by
          have hd_eq : deriv (fun t : ℝ => (W n).1 (z + Complex.I * (t : ℂ))) 0 = fderiv ℝ (W n).1 z Complex.I := hp_hd.deriv
          rw [hd_eq]; exact hp_hd
        have hmul := (ha.mul hp).deriv; change deriv (fun t : ℝ => ((W n).2.2 (z + Complex.I * (t : ℂ)) : ℂ) * (W n).1 (z + Complex.I * (t : ℂ))) 0 = _ at hmul; simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hmul
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z₀ r₁) (f := fun z => ((W n).2.1 z : ℂ) * (W n).1 z * (dx φ z : ℂ))
            fun z hz => by simp [h0_x z hz],
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z₀ r₁) (f := fun z => deriv (fun t : ℝ => ((W n).2.1 (z + (t : ℂ)) : ℂ) * (W n).1 (z + (t : ℂ))) 0 * (φ z : ℂ))
            fun z hz => by simp [h0_φ z hz]] at hibp1
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z₀ r₁) (f := fun z => ((W n).2.2 z : ℂ) * (W n).1 z * (dy φ z : ℂ))
            fun z hz => by simp [h0_y z hz],
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z₀ r₁) (f := fun z => deriv (fun t : ℝ => ((W n).2.2 (z + Complex.I * (t : ℂ)) : ℂ) * (W n).1 (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ))
            fun z hz => by simp [h0_φ z hz]] at hibp2
      have hadd := congrArg₂ (· + ·) hibp1 hibp2
      rw [hadd, ← neg_add]
      congr 1
      have hi_1 : IntegrableOn (fun z => ((dx (W n).2.1 z : ℂ) * (W n).1 z + ((W n).2.1 z : ℂ) * deriv (fun t : ℝ => (W n).1 (z + (t : ℂ))) 0) * (φ z : ℂ)) (Metric.ball z₀ r₁) :=
        (((hcomp_memLp_of_cont_ball ((Complex.continuous_ofReal.comp (contDiff_dx (hW_ok n).2.1).continuous).mul (hW_ok n).1.continuous)).add
          (hcomp_memLp_of_cont_ball ((Complex.continuous_ofReal.comp (hW_ok n).2.1.continuous).mul ((((hW_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_x_eq_fderiv ((hW_ok n).1.differentiable smTop_ne_zero z)).symm)))).integrable_mul
          (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp hφ.continuous)))
      have hi_2 : IntegrableOn (fun z => ((dy (W n).2.2 z : ℂ) * (W n).1 z + ((W n).2.2 z : ℂ) * deriv (fun t : ℝ => (W n).1 (z + Complex.I * (t : ℂ))) 0) * (φ z : ℂ)) (Metric.ball z₀ r₁) :=
        (((hcomp_memLp_of_cont_ball ((Complex.continuous_ofReal.comp (contDiff_dy (hW_ok n).2.2).continuous).mul (hW_ok n).1.continuous)).add
          (hcomp_memLp_of_cont_ball ((Complex.continuous_ofReal.comp (hW_ok n).2.2.continuous).mul ((((hW_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_y_eq_fderiv ((hW_ok n).1.differentiable smTop_ne_zero z)).symm)))).integrable_mul
          (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp hφ.continuous)))
      have hi_r1 : IntegrableOn (fun z => ((W n).2.1 z : ℂ) * deriv (fun t : ℝ => (W n).1 (z + (t : ℂ))) 0 * (φ z : ℂ)) (Metric.ball z₀ r₁) :=
        (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₁) ((Complex.continuous_ofReal.comp (hW_ok n).2.1.continuous).mul
          ((((hW_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_x_eq_fderiv ((hW_ok n).1.differentiable smTop_ne_zero z)).symm))).integrable_mul
          (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp hφ.continuous))
      have hi_r2 : IntegrableOn (fun z => ((W n).2.2 z : ℂ) * deriv (fun t : ℝ => (W n).1 (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ)) (Metric.ball z₀ r₁) :=
        (hcomp_memLp_of_cont_ball (z₀ := z₀) (r := r₁) ((Complex.continuous_ofReal.comp (hW_ok n).2.2.continuous).mul
          ((((hW_ok n).1.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_y_eq_fderiv ((hW_ok n).1.differentiable smTop_ne_zero z)).symm))).integrable_mul
          (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp hφ.continuous))
      simp_rw [hd1, hd2]
      rw [← MeasureTheory.integral_add hi_1 hi_2, ← MeasureTheory.integral_add hi_r1 hi_r2]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
      have hd := D.hW_div n z (hB1_B0 hz)
      have hdc : (dx (W n).2.1 z : ℂ) + (dy (W n).2.2 z : ℂ) = 0 := by exact_mod_cast hd
      linear_combination hdc * (W n).1 z * (φ z : ℂ)
    have hlim := tendsto_nhds_unique ((hL1.add hL2).congr hmatch) (hR1.add hR2).neg
    have hli1 : IntegrableOn (fun z => A₁ z * P₀ z * (dx φ z : ℂ)) (Metric.ball z₀ r₁) :=
      hA1P_lp.integrable_mul (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (contDiff_dx hφ).continuous))
    have hli2 : IntegrableOn (fun z => A₂ z * P₀ z * (dy φ z : ℂ)) (Metric.ball z₀ r₁) :=
      hA2P_lp.integrable_mul (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp (contDiff_dy hφ).continuous))
    have hri1 := hPx0_lp.integrable_mul (memLp_mul_bdd_left hMφ_nn (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp hφ.continuous)).aestronglyMeasurable hφ_bd hA1_lp)
    have hri2 := hPy0_lp.integrable_mul (memLp_mul_bdd_left hMφ_nn (hcomp_memLp_of_cont_ball (Complex.continuous_ofReal.comp hφ.continuous)).aestronglyMeasurable hφ_bd hA2_lp)
    rw [MeasureTheory.integral_add hli1 hli2]
    have hri1' : IntegrableOn (fun z => A₁ z * Px₀ z * (φ z : ℂ)) (Metric.ball z₀ r₁) :=
      hri1.congr (Filter.Eventually.of_forall fun _ => by change Px₀ _ * ((φ _ : ℂ) * A₁ _) = _; ring)
    have hri2' : IntegrableOn (fun z => A₂ z * Py₀ z * (φ z : ℂ)) (Metric.ball z₀ r₁) :=
      hri2.congr (Filter.Eventually.of_forall fun _ => by change Py₀ _ * ((φ _ : ℂ) * A₂ _) = _; ring)
    rw [show (fun z => (A₁ z * Px₀ z + A₂ z * Py₀ z) * (φ z : ℂ)) = fun z => A₁ z * Px₀ z * (φ z : ℂ) + A₂ z * Py₀ z * (φ z : ℂ) from funext fun _ => by ring,
        integral_add hri1' hri2']
    exact hlim
  -- `helP`: pass `approx_el_P_bound_unif` to the limit along `σ`!
  have helP := pass_helP_local hΩ hc hmin hP_bd hMP_nn hη_nn hη_t hE_min hcl_Ω (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hk_hi_bd hs_hi_bd hq_hi_bd hk_hi_b hr₀ D
  -- Apply `CompactnessBoot.gl_weak_solution_smooth`!
  obtain ⟨U_sm, hUsm_ok, hUsm_P, _, _, hB_sm_ae, hfvP_sm, hdxY_sm, hdyY_sm⟩ :=
    gl_weak_solution_smooth hc hr₁_pos hB1_Ω hMP_nn
      (Filter.Eventually.of_forall D.hA_re)
      hP0_bdd hP0_lp hPx0_lp hPy0_lp hA1_lp hA2_lp hA1x_lp hA1y_lp hA2x_lp hA2y_lp
      hY_l2 hYx_l2 hYy_l2 (hB_eq_ae.mono fun _ h => h.symm) hdiv0 (Filter.Eventually.of_forall D.hY_def)
      hYx_def hYy_def hwgP hwgA1 hwgA2 hwgY hA_ibp helP
  have hr_eq : r₁ / 2 = 3 * r₀ / 8 := by dsimp [r₁]; ring
  have hr_sub : Metric.ball z₀ (3 * r₀ / 8) ⊆ Metric.ball z₀ r₁ :=
    Metric.ball_subset_ball (by dsimp [r₁]; linarith)
  refine ⟨U_sm, σ, hUsm_ok, hσ_mono, ?_, ?_, ?_⟩
  · rwa [hr_eq] at hB_sm_ae
  swap
  · exact ⟨by rwa [hr_eq] at hfvP_sm, by rwa [hr_eq] at hdxY_sm, by rwa [hr_eq] at hdyY_sm⟩
  rw [hr_eq] at hUsm_P
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hP_s
  have hi_l : IntegrableOn (fun z => (‖(U (σ n)).1 z‖ - ‖U_sm.1 z‖) ^ 2) (Metric.ball z₀ (3 * r₀ / 8)) :=
    ((hcomp_memLp_real_of_cont_ball (hU_ok (σ n)).1.continuous.norm).sub
      (hcomp_memLp_real_of_cont_ball hUsm_ok.1.continuous.norm)).integrable_sq
  have hi_r : IntegrableOn (fun z => ‖(W n).1 z - P₀ z‖ ^ 2) (Metric.ball z₀ r₁) :=
    ((hcomp_memLp_of_cont_ball (hW_ok n).1.continuous).sub hP0_lp).norm.integrable_sq
  have h1 : ∫ z in Metric.ball z₀ (3 * r₀ / 8), (‖(U (σ n)).1 z‖ - ‖U_sm.1 z‖) ^ 2 ≤
      ∫ z in Metric.ball z₀ (3 * r₀ / 8), ‖(W n).1 z - P₀ z‖ ^ 2 := by
    refine integral_mono_ae hi_l (hi_r.mono_set hr_sub) (hUsm_P.mono fun z hz => ?_)
    dsimp only; rw [hz, ← hW_norm n z]
    have htri := abs_norm_sub_norm_le ((W n).1 z) (P₀ z)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rwa [sq_abs] at hsq
  exact h1.trans (setIntegral_mono_set hi_r (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hr_sub))

/-- Global interior regularity of the weak limit `B_lim` of any minimizing sequence on `Ω`:
    there exists a single `C^∞` function `B_sm` on `Ω` with `B_sm =ᵐ[Ω] B_lim`, and on every
    compactly contained ball `closedBall z₀ r₀ ⊆ Ω`, a smooth field `U_sm` satisfying
    `B U_sm = B_sm` and `‖U_sm.1‖ = P_ref` pointwise, and `LocalEL` on `ball z₀ (3 * r₀ / 8)`. -/
theorem interior_gl_limit_from_seq {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U_star : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    (hmin : ∀ W, okS W → energy Ω k a s q H U_star ≤ energy Ω k a s q H W)
    {U : ℕ → Field} {η : ℕ → ℝ} {M_P E_max : ℝ} {B_lim P_ref : ℂ → ℝ}
    (hU_ok : ∀ n, okS (U n)) (hP_bd : ∀ n, ∀ z ∈ Ω, ‖(U n).1 z‖ ≤ M_P) (hMP_nn : 0 ≤ M_P)
    (hE_bd : ∀ n, energy Ω k a s q H (U n) ≤ E_max)
    (hη_nn : ∀ n, 0 ≤ η n) (hη_t : Tendsto η atTop (𝓝 0))
    (hE_min : ∀ n, energy Ω k a s q H (U n) ≤ energy Ω k a s q H U_star + η n)
    (hB_l2 : MemLp B_lim 2 (volume.restrict Ω))
    (hB_weak : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
      Tendsto (fun n => ∫ z in Ω, B (U n) z * g z) atTop (𝓝 (∫ z in Ω, B_lim z * g z)))
    (hPref_c : ContinuousOn P_ref (closure Ω))
    (hPref_t : Tendsto (fun n => ∫ z in Ω, (‖(U n).1 z‖ - P_ref z) ^ 2) atTop (𝓝 0)) :
    ∃ B_sm : ℂ → ℝ,
      ContDiffOn ℝ smTop B_sm Ω ∧
      B_sm =ᵐ[volume.restrict Ω] B_lim ∧
      ∀ z₀ ∈ Ω, ∀ r₀ > 0, Metric.closedBall z₀ r₀ ⊆ Ω →
        ∃ U_sm : Field, okS U_sm ∧
          (∀ z ∈ Metric.ball z₀ (3 * r₀ / 8), B U_sm z = B_sm z) ∧
          (∀ z ∈ Metric.ball z₀ (3 * r₀ / 8), ‖U_sm.1 z‖ = P_ref z) ∧
          LocalEL (Metric.ball z₀ (3 * r₀ / 8)) k a s q H U_sm := by
  have hloc : ∀ z ∈ Ω, ∃ r > 0, Metric.ball z r ⊆ Ω ∧
      ∃ g : ℂ → ℝ, ContDiffOn ℝ smTop g (Metric.ball z r) ∧
        g =ᵐ[volume.restrict (Metric.ball z r)] B_lim := fun z hz => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ.1 z hz
    have hcl : Metric.closedBall z (δ / 2) ⊆ Ω := (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
    obtain ⟨U_sm, _, hUsm_ok, _, hB_ae, _, _⟩ := local_gl_limit_from_seq hΩ hc hmin hU_ok hP_bd hMP_nn hE_bd hη_nn hη_t hE_min hB_l2 hB_weak (half_pos hδ) hcl
    exact ⟨3 * (δ / 2) / 8, by positivity, (Metric.ball_subset_ball (by linarith)).trans (Metric.ball_subset_closedBall.trans hcl),
      B U_sm, (contDiff_B hUsm_ok).contDiffOn, hB_ae⟩
  obtain ⟨B_sm, hBsm_cd, hBsm_ae⟩ := glue_smooth_of_local hΩ.1 hloc
  refine ⟨B_sm, hBsm_cd, hBsm_ae, fun z₀ _ r₀ hr₀ hcl_Ω => ?_⟩
  obtain ⟨U_sm, σ, hUsm_ok, hσ_mono, hB_ae, hPn_t, hel_sm⟩ := local_gl_limit_from_seq hΩ hc hmin hU_ok hP_bd hMP_nn hE_bd hη_nn hη_t hE_min hB_l2 hB_weak hr₀ hcl_Ω
  have hsub : Metric.ball z₀ (3 * r₀ / 8) ⊆ Ω := (Metric.ball_subset_ball (by linarith)).trans (Metric.ball_subset_closedBall.trans hcl_Ω)
  have hpt_eq : ∀ z ∈ Metric.ball z₀ (3 * r₀ / 8), B U_sm z = B_sm z := fun z hz =>
    Measure.eqOn_open_of_ae_eq
      (hB_ae.trans (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub hBsm_ae)))
      Metric.isOpen_ball (contDiff_B hUsm_ok).continuous.continuousOn (hBsm_cd.continuousOn.mono hsub) hz
  have hPref_eq : ∀ z ∈ Metric.ball z₀ (3 * r₀ / 8), ‖U_sm.1 z‖ = P_ref z := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ (3 * r₀ / 8))) := isFiniteMeasure_ball z₀ (3 * r₀ / 8)
    have hhi_ref : IntegrableOn (fun z => (‖U_sm.1 z‖ - P_ref z) ^ 2) (Metric.ball z₀ (3 * r₀ / 8)) :=
      (((hUsm_ok.1.continuous.norm.continuousOn.sub (hPref_c.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans (hcl_Ω.trans subset_closure)))).pow 2).integrableOn_compact
        (isCompact_closedBall z₀ (3 * r₀ / 8))).mono_set Metric.ball_subset_closedBall
    have hle_n : ∀ n, ∫ z in Metric.ball z₀ (3 * r₀ / 8), (‖U_sm.1 z‖ - P_ref z) ^ 2 ≤
        2 * (∫ z in Metric.ball z₀ (3 * r₀ / 8), (‖(U (σ n)).1 z‖ - ‖U_sm.1 z‖) ^ 2) +
        2 * (∫ z in Ω, (‖(U (σ n)).1 z‖ - P_ref z) ^ 2) := fun n => by
      have hi1 : IntegrableOn (fun z => (‖(U (σ n)).1 z‖ - ‖U_sm.1 z‖) ^ 2) (Metric.ball z₀ (3 * r₀ / 8)) :=
        ((hcomp_memLp_real_of_cont_ball (hU_ok (σ n)).1.continuous.norm).sub
          (hcomp_memLp_real_of_cont_ball hUsm_ok.1.continuous.norm)).integrable_sq
      have hi2_Ω : IntegrableOn (fun z => (‖(U (σ n)).1 z‖ - P_ref z) ^ 2) Ω := by
        have h1 := ((hU_ok (σ n)).1.continuous.norm.continuousOn.sub hPref_c).pow 2
        exact (h1.integrableOn_compact hΩ.2.2.1).mono_set subset_closure
      have hi2 := hi2_Ω.mono_set hsub
      have hi1c : IntegrableOn (fun z => 2 * (‖(U (σ n)).1 z‖ - ‖U_sm.1 z‖) ^ 2) (Metric.ball z₀ (3 * r₀ / 8)) := hi1.const_mul 2
      have hi2c : IntegrableOn (fun z => 2 * (‖(U (σ n)).1 z‖ - P_ref z) ^ 2) (Metric.ball z₀ (3 * r₀ / 8)) := hi2.const_mul 2
      have hmono := setIntegral_mono_on hhi_ref (hi1c.add hi2c) Metric.isOpen_ball.measurableSet fun z _ => by
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ((‖(U (σ n)).1 z‖ - ‖U_sm.1 z‖) + (‖(U (σ n)).1 z‖ - P_ref z))]
      change ∫ x in Metric.ball z₀ (3 * r₀ / 8), (‖U_sm.1 x‖ - P_ref x) ^ 2 ≤
          ∫ x in Metric.ball z₀ (3 * r₀ / 8), (2 * (‖(U (σ n)).1 x‖ - ‖U_sm.1 x‖) ^ 2 + 2 * (‖(U (σ n)).1 x‖ - P_ref x) ^ 2) at hmono
      rw [MeasureTheory.integral_add hi1c hi2c, integral_const_mul, integral_const_mul] at hmono
      have hΩ_ge := setIntegral_mono_set hi2_Ω (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
      linarith
    have h0 : ∫ z in Metric.ball z₀ (3 * r₀ / 8), (‖U_sm.1 z‖ - P_ref z) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa using (hPn_t.const_mul 2).add ((hPref_t.comp hσ_mono.tendsto_atTop).const_mul 2))
        (Filter.Eventually.of_forall hle_n)
    have heq0 : ∫ z in Metric.ball z₀ (3 * r₀ / 8), (‖U_sm.1 z‖ - P_ref z) ^ 2 = 0 :=
      le_antisymm h0 (integral_nonneg fun _ => sq_nonneg _)
    have hae : (fun z => ‖U_sm.1 z‖) =ᵐ[volume.restrict (Metric.ball z₀ (3 * r₀ / 8))] P_ref :=
      ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hhi_ref).mp heq0).mono fun z hz => by
        dsimp only [Pi.pow_apply, Pi.zero_apply] at hz; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    intro z hz
    exact Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball hUsm_ok.1.continuous.norm.continuousOn
      (hPref_c.mono (hsub.trans subset_closure)) hz
  exact ⟨U_sm, hUsm_ok, hpt_eq, hPref_eq, hel_sm⟩

end Compact
end GeoFreeBdy

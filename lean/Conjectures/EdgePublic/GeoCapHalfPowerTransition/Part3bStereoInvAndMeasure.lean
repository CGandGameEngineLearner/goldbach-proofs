import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2bLocalPotential
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal CompactlySupported
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2bLocalPotential

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure

/-! ### 1. Exact Finite-N Stereographic Fractional-Laplacian Inversion (§7, §11, §S10) -/

/-- Chordal distance from `stereo z U h u` to the antipode `-z` equals `2 / stereoWeight h u`. -/
lemma stereo_dist_antipode {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) (h : ℝ) (u : Ed d) :
    ‖stereo z U h u - (-(z : Amb d))‖ = 2 / stereoWeight h u := by
  have hz : ‖(z : Amb d)‖ = 1 := by simp
  have hst1 : ‖stereo z U h u‖ = 1 := stereo_norm z U hU h u
  have hden : 0 < 1 + h ^ 2 * ‖u‖ ^ 2 / 4 := by positivity
  have hinn : ⟪stereo z U h u, (z : Amb d)⟫ =
      (1 - h ^ 2 * ‖u‖ ^ 2 / 4) / (1 + h ^ 2 * ‖u‖ ^ 2 / 4) := by
    unfold stereo
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hz, one_pow, mul_one, hU u, mul_zero, add_zero]
  have hsq : ‖stereo z U h u - (-(z : Amb d))‖ ^ 2 = (2 / stereoWeight h u) ^ 2 := by
    rw [sub_neg_eq_add, norm_add_sq_real, hst1, hz, hinn, div_pow, stereoWeight_sq]
    field_simp [hden.ne']; ring
  have hlhs_nn : 0 ≤ ‖stereo z U h u - (-(z : Amb d))‖ := norm_nonneg _
  have hrhs_nn : 0 ≤ 2 / stereoWeight h u := div_nonneg (by norm_num) (stereoWeight_pos h u).le
  nlinarith

/-- `(stereoWeight h w)^(-p)` is integrable on `Ed d` for all `p > d` and `h > 0`. -/
lemma integrable_stereoWeight_rpow_neg {d : ℕ} {p h : ℝ} (hp : (d : ℝ) < p) (hh : 0 < h) :
    Integrable (fun w : Ed d => (stereoWeight h w) ^ (-p)) volume := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg d) hp
  have hcont : Continuous (fun w : Ed d => (stereoWeight h w) ^ (-p)) := by
    unfold stereoWeight
    have hc : Continuous (fun w : Ed d => Real.sqrt (1 + h ^ 2 * ‖w‖ ^ 2 / 4)) :=
      Real.continuous_sqrt.comp
        (continuous_const.add ((continuous_const.mul (continuous_norm.pow 2)).div_const 4))
    exact hc.rpow_const fun w => Or.inl (stereoWeight_pos h w).ne'
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : Ed d) 1)]
  refine IntegrableOn.union ?_ ?_
  · exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Ed d) 1)).mono_set
      Metric.ball_subset_closedBall
  · have hcompl := Part3aFracOp.integrableOn_norm_rpow_compl_ball (d := d) hp zero_lt_one
    refine (hcompl.const_mul ((h / 2) ^ (-p))).mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with w hw
    have hw1 : 1 ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hbw_ge : h / 2 * ‖w‖ ≤ stereoWeight h w := by
      have hsq : (h / 2 * ‖w‖) ^ 2 ≤ 1 + h ^ 2 * ‖w‖ ^ 2 / 4 := by nlinarith
      unfold stereoWeight
      calc h / 2 * ‖w‖ = Real.sqrt ((h / 2 * ‖w‖) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg w))).symm
        _ ≤ Real.sqrt (1 + h ^ 2 * ‖w‖ ^ 2 / 4) := Real.sqrt_le_sqrt hsq
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (stereoWeight_pos h w).le _)]
    calc (stereoWeight h w) ^ (-p)
        ≤ (h / 2 * ‖w‖) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (by linarith)) hbw_ge (by linarith)
      _ = (h / 2) ^ (-p) * ‖w‖ ^ (-p) :=
          Real.mul_rpow (by positivity) (norm_nonneg w)

/-- Integrability of `y ↦ ‖y - z‖ ^ (-s)` with respect to `surfMeasure d` for `0 < s < d`. -/
lemma integrable_riesz_surfMeasure {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ))
    (z : S d) :
    Integrable (fun y : S d => ‖(y : Amb d) - (z : Amb d)‖ ^ (-s)) (surfMeasure d) := by
  let _ := hs0
  exact integrable_sigma_iff.mp (integral_riesz_sigma hd hsd z).1

/-- Stereographic identity for the uniform spherical Riesz potential (§7):
`b(u)^(-s) * h^s * I = A⁻¹ * h^d * ∫ w, ‖u - w‖^(-s) * b(w)^(s - 2d)`. -/
lemma stereo_riesz_uniform_pot {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ))
    (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0)
    {h : ℝ} (hh : 0 < h) (u : Ed d) :
    Integrable (fun w : Ed d => ‖u - w‖ ^ (-s) * (stereoWeight h w) ^ (s - 2 * (d : ℝ))) volume ∧
    (stereoWeight h u) ^ (-s) * h ^ s * uniformPotential d s =
      (sphereArea d)⁻¹ * h ^ d *
        ∫ w : Ed d, ‖u - w‖ ^ (-s) * (stereoWeight h w) ^ (s - 2 * (d : ℝ)) := by
  let y0 : S d := stereoS z U hU h u
  have hpot : uniformPotential d s =
      (sphereArea d)⁻¹ * ∫ y : S d, ‖(y : Amb d) - (y0 : Amb d)‖ ^ (-s) ∂(surfMeasure d) := by
    rw [← (integral_riesz_sigma hd hsd y0).2, integral_sigma, smul_eq_mul]
  have hf_meas : Measurable (fun y : S d => ‖(y : Amb d) - (y0 : Amb d)‖ ^ (-s)) :=
    ((continuous_subtype_val.sub continuous_const).norm.measurable).pow_const (-s)
  have hf_int : Integrable (fun y : S d => ‖(y : Amb d) - (y0 : Amb d)‖ ^ (-s)) (surfMeasure d) :=
    integrable_riesz_surfMeasure hd hs0 hsd y0
  have hcov := stereo_change_of_var_integral hd z U hU hh hf_meas hf_int
  have hpt : ∀ w : Ed d,
      (stereoWeight h u) ^ (-s) * h ^ s *
        (‖stereo z U h w - stereo z U h u‖ ^ (-s) * (stereoWeight h w) ^ (-2 * (d : ℝ))) =
      ‖u - w‖ ^ (-s) * (stereoWeight h w) ^ (s - 2 * (d : ℝ)) := by
    intro w
    have hch := stereo_chord_dist z U hU hh w u
    rw [norm_sub_rev w u] at hch
    have hdist : ‖stereo z U h w - stereo z U h u‖ =
        h * ‖u - w‖ / (stereoWeight h w * stereoWeight h u) := by
      have := (div_eq_iff hh.ne').mp hch
      rw [this]; ring
    rw [hdist]
    have hbw : 0 < stereoWeight h w := stereoWeight_pos h w
    have hbu : 0 < stereoWeight h u := stereoWeight_pos h u
    have hnum_pow : (h * ‖u - w‖ / (stereoWeight h w * stereoWeight h u)) ^ (-s) =
        h ^ (-s) * ‖u - w‖ ^ (-s) * ((stereoWeight h w) ^ s * (stereoWeight h u) ^ s) := by
      rw [Real.div_rpow (mul_nonneg hh.le (norm_nonneg _)) (mul_pos hbw hbu).le,
        Real.mul_rpow hh.le (norm_nonneg _), Real.rpow_neg (mul_pos hbw hbu).le,
        Real.mul_rpow hbw.le hbu.le, div_inv_eq_mul]
    rw [hnum_pow]
    have hpow_w : (stereoWeight h w) ^ s * (stereoWeight h w) ^ (-2 * (d : ℝ)) =
        (stereoWeight h w) ^ (s - 2 * (d : ℝ)) := by
      rw [← Real.rpow_add hbw]; congr 1; ring
    have hcancel_h : h ^ s * h ^ (-s) = 1 := by
      rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
    have hcancel_u : (stereoWeight h u) ^ (-s) * (stereoWeight h u) ^ s = 1 := by
      rw [← Real.rpow_add hbu, neg_add_cancel, Real.rpow_zero]
    calc (stereoWeight h u) ^ (-s) * h ^ s *
          (h ^ (-s) * ‖u - w‖ ^ (-s) * ((stereoWeight h w) ^ s * (stereoWeight h u) ^ s) *
            (stereoWeight h w) ^ (-2 * (d : ℝ)))
        = ((stereoWeight h u) ^ (-s) * (stereoWeight h u) ^ s) * (h ^ s * h ^ (-s)) *
          ‖u - w‖ ^ (-s) * ((stereoWeight h w) ^ s * (stereoWeight h w) ^ (-2 * (d : ℝ))) := by ring
      _ = ‖u - w‖ ^ (-s) * (stereoWeight h w) ^ (s - 2 * (d : ℝ)) := by
            rw [hcancel_u, hcancel_h, hpow_w, one_mul, one_mul]
  have hint_out : Integrable (fun w : Ed d => ‖u - w‖ ^ (-s) * (stereoWeight h w) ^ (s - 2 * (d : ℝ)))
      volume := by
    have h1 := hcov.1.const_mul ((stereoWeight h u) ^ (-s) * h ^ s)
    exact h1.congr (ae_of_all _ fun w => hpt w)
  refine ⟨hint_out, ?_⟩
  have hhd_cancel : h ^ d * h ^ (-(d : ℝ)) = 1 := by
    rw [← Real.rpow_natCast h d, ← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
  have hpot2 : uniformPotential d s =
      (sphereArea d)⁻¹ * (h ^ d * (h ^ (-(d : ℝ)) *
        ∫ y : S d, ‖(y : Amb d) - (y0 : Amb d)‖ ^ (-s) ∂(surfMeasure d))) := by
    rw [hpot, ← mul_assoc (h ^ d), hhd_cancel, one_mul]
  calc (stereoWeight h u) ^ (-s) * h ^ s * uniformPotential d s
      = (stereoWeight h u) ^ (-s) * h ^ s *
          ((sphereArea d)⁻¹ * (h ^ d * (h ^ (-(d : ℝ)) *
            ∫ y : S d, ‖(y : Amb d) - (y0 : Amb d)‖ ^ (-s) ∂(surfMeasure d)))) := by rw [hpot2]
    _ = (sphereArea d)⁻¹ * h ^ d *
          ((stereoWeight h u) ^ (-s) * h ^ s *
            ∫ w : Ed d, ‖stereo z U h w - stereo z U h u‖ ^ (-s) *
              (stereoWeight h w) ^ (-2 * (d : ℝ))) := by
        rw [hcov.2]; dsimp only [y0, stereoS]; ring
    _ = (sphereArea d)⁻¹ * h ^ d *
          ∫ w : Ed d, ‖u - w‖ ^ (-s) * (stereoWeight h w) ^ (s - 2 * (d : ℝ)) := by
        rw [← integral_const_mul]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun w => hpt w)

/-- Exact finite-`N` stereographic fractional-Laplacian pairing (§7, §11, §S10).
Works for arbitrary `h > 0`, `K > 0`, `a : ℝ`, and arbitrary `x : Fin N → S d` (antipode atoms
contribute a constant to `b^(-s) F` which vanishes identically against `fracOp d α φ`). -/
theorem stereo_fracOp_pairing_exact {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    {N : ℕ} (x : Fin N → S d) (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) {h K : ℝ} (hh : 0 < h) (hK : 0 < K) (a : ℝ)
    {φ : Ed d → ℝ} (hφ_c1 : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    let α : ℝ := (d : ℝ) - s
    Integrable (fun u : Ed d =>
      (stereoWeight h u) ^ (-s) *
        (h ^ s * (totalPot s x (stereoS z U hU h u) - a) / K) *
        Part3aFracOp.fracOp d α φ u) volume ∧
    ∫ u : Ed d,
      (stereoWeight h u) ^ (-s) *
        (h ^ s * (totalPot s x (stereoS z U hU h u) - a) / K) *
        Part3aFracOp.fracOp d α φ u =
      Part3aRieszInv.invConst d α *
        (K⁻¹ * ∑ i : Fin N,
          (if (x i : Amb d) = -(z : Amb d) then 0
           else (stereoWeight h (stereoInv z U h (x i : Amb d))) ^ s *
             φ (stereoInv z U h (x i : Amb d))) -
        (a * h ^ d / (K * uniformPotential d s * sphereArea d)) *
          ∫ w : Ed d, (stereoWeight h w) ^ (s - 2 * (d : ℝ)) * φ w) := by
  intro α
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hs_eq : (d : ℝ) - α = s := by dsimp [α]; ring
  have hI_pos : 0 < uniformPotential d s := uniformPotential_pos hd hsd
  have hA_pos : 0 < sphereArea d := sphereArea_pos d
  have hLφ_int : Integrable (Part3aFracOp.fracOp d α φ) volume :=
    Part3aFracOp.fracOp_integrable_of_c1_compact hd hα0 hα1 hφ_c1 hφ_supp
  have hLφ_zero : ∫ u : Ed d, Part3aFracOp.fracOp d α φ u = 0 :=
    (Part3aFracOp.fracOp_integral_zero hd hα0 hα1 hφ_c1 hφ_supp).2
  -- Term-by-term inversion for each particle i : Fin N
  have hterm_i : ∀ i : Fin N,
      Integrable (fun u : Ed d =>
        (stereoWeight h u) ^ (-s) * h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) *
          Part3aFracOp.fracOp d α φ u) volume ∧
      ∫ u : Ed d,
        (stereoWeight h u) ^ (-s) * h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) *
          Part3aFracOp.fracOp d α φ u =
        Part3aRieszInv.invConst d α *
          (if (x i : Amb d) = -(z : Amb d) then 0
           else (stereoWeight h (stereoInv z U h (x i : Amb d))) ^ s *
             φ (stereoInv z U h (x i : Amb d))) := by
    intro i
    by_cases hanti : (x i : Amb d) = -(z : Amb d)
    · have hpt : ∀ u : Ed d,
          (stereoWeight h u) ^ (-s) * h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) *
            Part3aFracOp.fracOp d α φ u =
          (h / 2) ^ s * Part3aFracOp.fracOp d α φ u := by
        intro u
        rw [hanti, stereo_dist_antipode z U hU h u]
        have hbu : 0 < stereoWeight h u := stereoWeight_pos h u
        have h2pow : (2 / stereoWeight h u) ^ (-s) = ((2 : ℝ) ^ s)⁻¹ * (stereoWeight h u) ^ s := by
          rw [Real.div_rpow (by norm_num) hbu.le, Real.rpow_neg (by norm_num), Real.rpow_neg hbu.le,
            div_inv_eq_mul]
        rw [h2pow, Real.div_rpow hh.le (by norm_num : (0 : ℝ) ≤ 2)]
        have hcu : (stereoWeight h u) ^ (-s) * (stereoWeight h u) ^ s = 1 := by
          rw [← Real.rpow_add hbu, neg_add_cancel, Real.rpow_zero]
        calc (stereoWeight h u) ^ (-s) * h ^ s * (((2 : ℝ) ^ s)⁻¹ * (stereoWeight h u) ^ s) *
              Part3aFracOp.fracOp d α φ u
            = ((stereoWeight h u) ^ (-s) * (stereoWeight h u) ^ s) * (h ^ s * ((2 : ℝ) ^ s)⁻¹) *
              Part3aFracOp.fracOp d α φ u := by ring
          _ = h ^ s / (2 : ℝ) ^ s * Part3aFracOp.fracOp d α φ u := by
              rw [hcu, one_mul, div_eq_mul_inv]
      refine ⟨(hLφ_int.const_mul ((h / 2) ^ s)).congr (ae_of_all _ fun u => (hpt u).symm), ?_⟩
      rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul, hLφ_zero, mul_zero]
      simp only [hanti, ite_true, mul_zero]
    · set wi : Ed d := stereoInv z U h (x i : Amb d)
      have hbw : 0 < stereoWeight h wi := stereoWeight_pos h wi
      have hpt : ∀ u : Ed d,
          (stereoWeight h u) ^ (-s) * h ^ s * ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) *
            Part3aFracOp.fracOp d α φ u =
          (stereoWeight h wi) ^ s * (‖u - wi‖ ^ (-s) * Part3aFracOp.fracOp d α φ u) := by
        intro u
        have hch := stereo_chord_dist z U hU hh u wi
        have hst_wi : stereo z U h wi = (x i : Amb d) := stereo_stereoInv z U hU hh hanti
        rw [hst_wi] at hch
        have hdist : ‖stereo z U h u - (x i : Amb d)‖ =
            h * ‖u - wi‖ / (stereoWeight h u * stereoWeight h wi) := by
          have := (div_eq_iff hh.ne').mp hch; rw [this]; ring
        rw [hdist]
        have hbu : 0 < stereoWeight h u := stereoWeight_pos h u
        have hpow_d : (h * ‖u - wi‖ / (stereoWeight h u * stereoWeight h wi)) ^ (-s) =
            h ^ (-s) * ‖u - wi‖ ^ (-s) * ((stereoWeight h u) ^ s * (stereoWeight h wi) ^ s) := by
          rw [Real.div_rpow (mul_nonneg hh.le (norm_nonneg _)) (mul_pos hbu hbw).le,
            Real.mul_rpow hh.le (norm_nonneg _), Real.rpow_neg (mul_pos hbu hbw).le,
            Real.mul_rpow hbu.le hbw.le, div_inv_eq_mul]
        rw [hpow_d]
        have hcu : (stereoWeight h u) ^ (-s) * (stereoWeight h u) ^ s = 1 := by
          rw [← Real.rpow_add hbu, neg_add_cancel, Real.rpow_zero]
        have hch_cancel : h ^ s * h ^ (-s) = 1 := by
          rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
        calc (stereoWeight h u) ^ (-s) * h ^ s *
              (h ^ (-s) * ‖u - wi‖ ^ (-s) * ((stereoWeight h u) ^ s * (stereoWeight h wi) ^ s)) *
              Part3aFracOp.fracOp d α φ u
            = ((stereoWeight h u) ^ (-s) * (stereoWeight h u) ^ s) * (h ^ s * h ^ (-s)) *
              ((stereoWeight h wi) ^ s * (‖u - wi‖ ^ (-s) * Part3aFracOp.fracOp d α φ u)) := by ring
          _ = (stereoWeight h wi) ^ s * (‖u - wi‖ ^ (-s) * Part3aFracOp.fracOp d α φ u) := by
              rw [hcu, hch_cancel, one_mul, one_mul]
      have hinv := Part3aRieszInv.fracOp_riesz_inversion hd hα0 hα1 hφ_c1 hφ_supp wi
      rw [hs_eq] at hinv
      refine ⟨(hinv.1.const_mul ((stereoWeight h wi) ^ s)).congr (ae_of_all _ fun u => (hpt u).symm), ?_⟩
      simp only [hanti, ite_false]
      rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul, hinv.2]
      ring
  -- Background constant term via stereo_riesz_uniform_pot and Fubini
  have hbg :
      Integrable (fun u : Ed d =>
        (stereoWeight h u) ^ (-s) * h ^ s * Part3aFracOp.fracOp d α φ u) volume ∧
      ∫ u : Ed d, (stereoWeight h u) ^ (-s) * h ^ s * Part3aFracOp.fracOp d α φ u =
        Part3aRieszInv.invConst d α *
          (h ^ d / (uniformPotential d s * sphereArea d)) *
          ∫ w : Ed d, (stereoWeight h w) ^ (s - 2 * (d : ℝ)) * φ w := by
    have hbw_le1 : ∀ u : Ed d, (stereoWeight h u) ^ (-s) ≤ 1 := fun u => by
      have h1 : 1 ≤ stereoWeight h u := by
        unfold stereoWeight
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4) :=
              Real.sqrt_le_sqrt (by linarith [show 0 ≤ h ^ 2 * ‖u‖ ^ 2 / 4 by positivity])
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    have hcont_bw : Continuous (fun u : Ed d => (stereoWeight h u) ^ (-s)) := by
      unfold stereoWeight
      exact (Real.continuous_sqrt.comp
        (continuous_const.add ((continuous_const.mul (continuous_norm.pow 2)).div_const 4))).rpow_const
        fun u => Or.inl (stereoWeight_pos h u).ne'
    have hbg_int : Integrable (fun u : Ed d =>
        (stereoWeight h u) ^ (-s) * h ^ s * Part3aFracOp.fracOp d α φ u) volume := by
      refine (hLφ_int.norm.const_mul (h ^ s)).mono'
        ((hcont_bw.aestronglyMeasurable.mul aestronglyMeasurable_const).mul
          hLφ_int.aestronglyMeasurable) (ae_of_all _ fun u => ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (stereoWeight_pos h u).le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hh.le _)]
      have h1 : (stereoWeight h u) ^ (-s) * h ^ s ≤ 1 * h ^ s :=
        mul_le_mul_of_nonneg_right (hbw_le1 u) (Real.rpow_nonneg hh.le _)
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    refine ⟨hbg_int, ?_⟩
    -- Express (stereoWeight h u)^(-s) * h^s using stereo_riesz_uniform_pot and swap integrals
    let G : Ed d → Ed d → ℝ := fun u w =>
      ‖u - w‖ ^ (-s) * (stereoWeight h w) ^ (s - 2 * (d : ℝ)) * Part3aFracOp.fracOp d α φ u
    have hrew : ∀ u : Ed d,
        (stereoWeight h u) ^ (-s) * h ^ s * Part3aFracOp.fracOp d α φ u =
        (h ^ d / (uniformPotential d s * sphereArea d)) * ∫ w : Ed d, G u w := by
      intro u
      have hsp := (stereo_riesz_uniform_pot hd hs0 hsd z U hU hh u).2
      have h1 : (stereoWeight h u) ^ (-s) * h ^ s =
          (h ^ d / (uniformPotential d s * sphereArea d)) *
            ∫ w : Ed d, ‖u - w‖ ^ (-s) * (stereoWeight h w) ^ (s - 2 * (d : ℝ)) := by
        have h2 := congr_arg (· * (uniformPotential d s)⁻¹) hsp
        simp only [mul_assoc] at h2
        rw [mul_inv_cancel₀ hI_pos.ne', mul_one] at h2
        rw [h2]; field_simp [hI_pos.ne', hA_pos.ne']
      rw [h1, mul_assoc, ← integral_mul_const]
    -- Joint integrability of G for Fubini
    rcases Part3aFracOp.c1_compactSupport_bdd_lip hφ_c1 hφ_supp with ⟨⟨Mφ, _, hMφ⟩, ⟨Lφ, hLφ⟩⟩
    let Cφ : ℝ := (Lφ : ℝ) * (∫ v in Metric.ball (0 : Ed d) 1, ‖v‖ ^ (-((d : ℝ) + α - 1))) +
        2 * Mφ * (∫ v in (Metric.ball (0 : Ed d) 1)ᶜ, ‖v‖ ^ (-((d : ℝ) + α)))
    have hLφ_bd : ∀ u : Ed d, |Part3aFracOp.fracOp d α φ u| ≤ Cφ :=
      Part3aFracOp.fracOp_abs_le hd hα0 hα1 hMφ hLφ
    have hCφ0 : 0 ≤ Cφ := (abs_nonneg _).trans (hLφ_bd 0)
    let I1 : ℝ := ∫ v in Metric.ball (0 : Ed d) 1, ‖v‖ ^ (-s)
    have hI1_nn : 0 ≤ I1 :=
      setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    have hL1_unif : ∀ w : Ed d,
        ∫ u : Ed d, ‖‖u - w‖ ^ (-s) * Part3aFracOp.fracOp d α φ u‖ ≤
          Cφ * I1 + ∫ u : Ed d, ‖Part3aFracOp.fracOp d α φ u‖ := by
      intro w
      have hb_ind : Integrable ((Metric.ball w 1).indicator (fun u => Cφ * ‖u - w‖ ^ (-s))) volume := by
        have h0 := Part3aFracOp.integrableOn_norm_rpow_ball (d := d) (p := s) hsd zero_lt_one
        have hmp := measurePreserving_sub_right (volume : Measure (Ed d)) w
        have hind0 : Integrable (Set.indicator (Metric.ball 0 1) (fun v : Ed d => ‖v‖ ^ (-s))) volume :=
          IntegrableOn.integrable_indicator h0 measurableSet_ball
        have hind1 := (hmp.integrable_comp_emb (measurableEmbedding_subRight w)).mpr hind0
        have heq_ind : (Set.indicator (Metric.ball 0 1) (fun v : Ed d => ‖v‖ ^ (-s))) ∘ (fun u => u - w) =
            Set.indicator (Metric.ball w 1) (fun u : Ed d => ‖u - w‖ ^ (-s)) := by
          ext u
          by_cases hu : u ∈ Metric.ball w 1
          · have h' : u - w ∈ Metric.ball (0 : Ed d) 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
            simp [Set.indicator_of_mem hu, Set.indicator_of_mem h']
          · have h' : u - w ∉ Metric.ball (0 : Ed d) 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
            simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem h']
        rw [heq_ind] at hind1
        have hmul : (fun u => (Metric.ball w 1).indicator (fun u => Cφ * ‖u - w‖ ^ (-s)) u) =
            fun u => Cφ * (Metric.ball w 1).indicator (fun u => ‖u - w‖ ^ (-s)) u := by
          ext u; by_cases hu : u ∈ Metric.ball w 1 <;> simp [Set.indicator, hu]
        change Integrable (fun u => (Metric.ball w 1).indicator (fun u => Cφ * ‖u - w‖ ^ (-s)) u) volume
        rw [hmul]; exact hind1.const_mul Cφ
      have hdom : Integrable (fun u : Ed d =>
          (Metric.ball w 1).indicator (fun u => Cφ * ‖u - w‖ ^ (-s)) u +
            ‖Part3aFracOp.fracOp d α φ u‖) volume :=
        hb_ind.add hLφ_int.norm
      have hint_w := (Part3aRieszInv.fracOp_riesz_inversion hd hα0 hα1 hφ_c1 hφ_supp w).1
      rw [hs_eq] at hint_w
      have hpt_w : ∀ u : Ed d,
          ‖‖u - w‖ ^ (-s) * Part3aFracOp.fracOp d α φ u‖ ≤
            (Metric.ball w 1).indicator (fun u => Cφ * ‖u - w‖ ^ (-s)) u +
              ‖Part3aFracOp.fracOp d α φ u‖ := by
        intro u
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        by_cases hu : u ∈ Metric.ball w 1
        · rw [Set.indicator_of_mem hu]
          have h1 : ‖u - w‖ ^ (-s) * ‖Part3aFracOp.fracOp d α φ u‖ ≤ Cφ * ‖u - w‖ ^ (-s) := by
            rw [Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hLφ_bd u) (Real.rpow_nonneg (norm_nonneg _) _)
          linarith [norm_nonneg (Part3aFracOp.fracOp d α φ u)]
        · rw [Set.indicator_of_notMem hu, zero_add]
          have hge1 : 1 ≤ ‖u - w‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
          exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith))
      calc ∫ u : Ed d, ‖‖u - w‖ ^ (-s) * Part3aFracOp.fracOp d α φ u‖
          ≤ ∫ u : Ed d, ((Metric.ball w 1).indicator (fun u => Cφ * ‖u - w‖ ^ (-s)) u +
              ‖Part3aFracOp.fracOp d α φ u‖) :=
            integral_mono hint_w.norm hdom hpt_w
        _ = (∫ u in Metric.ball w 1, Cφ * ‖u - w‖ ^ (-s)) +
              ∫ u : Ed d, ‖Part3aFracOp.fracOp d α φ u‖ := by
            rw [integral_add hb_ind hLφ_int.norm, integral_indicator measurableSet_ball]
        _ = Cφ * I1 + ∫ u : Ed d, ‖Part3aFracOp.fracOp d α φ u‖ := by
            congr 1
            rw [integral_const_mul]
            congr 1
            have hpre : (fun u : Ed d => u - w) ⁻¹' Metric.ball 0 1 = Metric.ball w 1 := by
              ext u; simp [Metric.mem_ball, dist_eq_norm]
            rw [← hpre, (measurePreserving_sub_right volume w).setIntegral_preimage_emb
              (measurableEmbedding_subRight w) (fun v : Ed d => ‖v‖ ^ (-s))]
    have hbw_w_int : Integrable (fun w : Ed d => (stereoWeight h w) ^ (s - 2 * (d : ℝ))) volume := by
      have heq : (fun w : Ed d => (stereoWeight h w) ^ (s - 2 * (d : ℝ))) =
          fun w => (stereoWeight h w) ^ (-(2 * (d : ℝ) - s)) := by
        ext w; congr 1; ring
      rw [heq]
      exact integrable_stereoWeight_rpow_neg (by linarith) hh
    have hG_prod : Integrable (Function.uncurry fun w u : Ed d => G u w) (volume.prod volume) := by
      rw [integrable_prod_iff]
      · refine ⟨ae_of_all _ fun w => ?_, ?_⟩
        · have hinv_w := (Part3aRieszInv.fracOp_riesz_inversion hd hα0 hα1 hφ_c1 hφ_supp w).1
          rw [hs_eq] at hinv_w
          refine (hinv_w.const_mul ((stereoWeight h w) ^ (s - 2 * (d : ℝ)))).congr (ae_of_all _ fun u => ?_)
          dsimp [G]; ring
        · let Mφ_tot : ℝ := Cφ * I1 + ∫ u : Ed d, ‖Part3aFracOp.fracOp d α φ u‖
          have hMtot_nn : 0 ≤ Mφ_tot := add_nonneg (mul_nonneg hCφ0 hI1_nn)
            (integral_nonneg fun _ => norm_nonneg _)
          have hmeas_w : AEStronglyMeasurable (fun w : Ed d => ∫ u : Ed d, ‖G u w‖) volume := by
            have hjoint : AEStronglyMeasurable (Function.uncurry fun w u : Ed d => ‖G u w‖)
                (volume.prod volume) := by
              have h1 : Measurable (fun p : Ed d × Ed d => ‖p.2 - p.1‖ ^ (-s)) :=
                ((continuous_snd.sub continuous_fst).norm.measurable).pow_const (-s)
              have h2 : Measurable (fun p : Ed d × Ed d => (stereoWeight h p.1) ^ (s - 2 * (d : ℝ))) :=
                ((Real.continuous_sqrt.comp (continuous_const.add
                  ((continuous_const.mul (continuous_norm.pow 2)).div_const 4))).comp continuous_fst).measurable.pow_const _
              have h3 : AEStronglyMeasurable (fun p : Ed d × Ed d => Part3aFracOp.fracOp d α φ p.2)
                  (volume.prod volume) := hLφ_int.aestronglyMeasurable.comp_snd
              exact (((h1.aestronglyMeasurable.mul h2.aestronglyMeasurable).mul h3).norm)
            exact hjoint.integral_prod_right'
          refine (hbw_w_int.const_mul Mφ_tot).mono' hmeas_w (ae_of_all _ fun w => ?_)
          have hnn_int : 0 ≤ ∫ u : Ed d, ‖G u w‖ := integral_nonneg fun _ => norm_nonneg _
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg hnn_int]
          have hfac : ∀ u : Ed d, ‖G u w‖ =
              (stereoWeight h w) ^ (s - 2 * (d : ℝ)) * ‖‖u - w‖ ^ (-s) * Part3aFracOp.fracOp d α φ u‖ := by
            intro u
            dsimp [G]
            rw [show ‖u - w‖ ^ (-s) * (stereoWeight h w) ^ (s - 2 * (d : ℝ)) *
                Part3aFracOp.fracOp d α φ u =
              (stereoWeight h w) ^ (s - 2 * (d : ℝ)) * (‖u - w‖ ^ (-s) * Part3aFracOp.fracOp d α φ u) by ring,
              abs_mul, abs_of_nonneg (Real.rpow_nonneg (stereoWeight_pos h w).le _)]
          simp_rw [hfac]
          rw [integral_const_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hL1_unif w) (Real.rpow_nonneg (stereoWeight_pos h w).le _)
      · have h1 : Measurable (fun p : Ed d × Ed d => ‖p.2 - p.1‖ ^ (-s)) :=
          ((continuous_snd.sub continuous_fst).norm.measurable).pow_const (-s)
        have h2 : Measurable (fun p : Ed d × Ed d => (stereoWeight h p.1) ^ (s - 2 * (d : ℝ))) :=
          ((Real.continuous_sqrt.comp (continuous_const.add
            ((continuous_const.mul (continuous_norm.pow 2)).div_const 4))).comp continuous_fst).measurable.pow_const _
        have h3 : AEStronglyMeasurable (fun p : Ed d × Ed d => Part3aFracOp.fracOp d α φ p.2)
            (volume.prod volume) := hLφ_int.aestronglyMeasurable.comp_snd
        exact (h1.aestronglyMeasurable.mul h2.aestronglyMeasurable).mul h3
    have hswap := MeasureTheory.integral_integral_swap hG_prod
    rw [integral_congr_ae (ae_of_all _ hrew), integral_const_mul, ← hswap]
    have hinner : ∀ w : Ed d, ∫ u : Ed d, G u w =
        Part3aRieszInv.invConst d α * ((stereoWeight h w) ^ (s - 2 * (d : ℝ)) * φ w) := by
      intro w
      have hinv_w := (Part3aRieszInv.fracOp_riesz_inversion hd hα0 hα1 hφ_c1 hφ_supp w).2
      rw [hs_eq] at hinv_w
      have heq_u : (fun u : Ed d => G u w) = fun u =>
          (stereoWeight h w) ^ (s - 2 * (d : ℝ)) * (‖u - w‖ ^ (-s) * Part3aFracOp.fracOp d α φ u) := by
        ext u; dsimp [G]; ring
      rw [heq_u, integral_const_mul, hinv_w]; ring
    simp_rw [hinner]
    rw [integral_const_mul]; ring
  -- Combine all particle terms and background term
  have hsplit : ∀ u : Ed d,
      (stereoWeight h u) ^ (-s) * (h ^ s * (totalPot s x (stereoS z U hU h u) - a) / K) *
        Part3aFracOp.fracOp d α φ u =
      K⁻¹ * (∑ i : Fin N, (stereoWeight h u) ^ (-s) * h ^ s *
          ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) * Part3aFracOp.fracOp d α φ u) -
        (a / K) * ((stereoWeight h u) ^ (-s) * h ^ s * Part3aFracOp.fracOp d α φ u) := by
    intro u
    unfold totalPot
    change (stereoWeight h u) ^ (-s) *
      (h ^ s * ((∑ i : Fin N, ‖stereo z U h u - (x i : Amb d)‖ ^ (-s)) - a) / K) *
      Part3aFracOp.fracOp d α φ u = _
    have hmul : ∑ i : Fin N, (stereoWeight h u) ^ (-s) * h ^ s *
        ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) * Part3aFracOp.fracOp d α φ u =
        (stereoWeight h u) ^ (-s) * h ^ s * Part3aFracOp.fracOp d α φ u *
          ∑ i : Fin N, ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul]; field_simp [hK.ne']
  have hsum_int : Integrable (fun u : Ed d =>
      ∑ i : Fin N, (stereoWeight h u) ^ (-s) * h ^ s *
        ‖stereo z U h u - (x i : Amb d)‖ ^ (-s) * Part3aFracOp.fracOp d α φ u) volume :=
    integrable_finsetSum Finset.univ fun i _ => (hterm_i i).1
  have htot_int : Integrable (fun u : Ed d =>
      (stereoWeight h u) ^ (-s) * (h ^ s * (totalPot s x (stereoS z U hU h u) - a) / K) *
        Part3aFracOp.fracOp d α φ u) volume :=
    ((hsum_int.const_mul K⁻¹).sub (hbg.1.const_mul (a / K))).congr (ae_of_all _ fun u => (hsplit u).symm)
  refine ⟨htot_int, ?_⟩
  rw [integral_congr_ae (ae_of_all _ hsplit),
    integral_sub (hsum_int.const_mul K⁻¹) (hbg.1.const_mul (a / K)),
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ => (hterm_i i).1]
  simp_rw [(hterm_i _).2]
  rw [hbg.2, ← Finset.mul_sum]
  field_simp [hK.ne', hI_pos.ne', hA_pos.ne']

/-! ### 2. Continuous Compactly Supported Radial Bump Functions -/

/-- Piecewise-linear radial bump on `Ed d`: equals `1` on `closedBall x₀ r₁`, `0` outside
`closedBall x₀ r₂`, and takes values in `[0, 1]`. -/
noncomputable def radBump {d : ℕ} (x₀ : Ed d) (r₁ r₂ : ℝ) (w : Ed d) : ℝ :=
  max 0 (min 1 ((r₂ - ‖w - x₀‖) / (r₂ - r₁)))

lemma radBump_nonneg {d : ℕ} (x₀ : Ed d) (r₁ r₂ : ℝ) (w : Ed d) :
    0 ≤ radBump x₀ r₁ r₂ w := le_max_left _ _

lemma radBump_le_one {d : ℕ} (x₀ : Ed d) (r₁ r₂ : ℝ) (w : Ed d) :
    radBump x₀ r₁ r₂ w ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma radBump_eq_one {d : ℕ} (x₀ : Ed d) {r₁ r₂ : ℝ} (hr : r₁ < r₂) {w : Ed d}
    (hw : ‖w - x₀‖ ≤ r₁) : radBump x₀ r₁ r₂ w = 1 := by
  unfold radBump
  have h1 : 1 ≤ (r₂ - ‖w - x₀‖) / (r₂ - r₁) :=
    (one_le_div (sub_pos.mpr hr)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma radBump_eq_zero {d : ℕ} (x₀ : Ed d) {r₁ r₂ : ℝ} (hr : r₁ < r₂) {w : Ed d}
    (hw : r₂ ≤ ‖w - x₀‖) : radBump x₀ r₁ r₂ w = 0 := by
  unfold radBump
  have h0 : (r₂ - ‖w - x₀‖) / (r₂ - r₁) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hr).le
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

lemma continuous_radBump {d : ℕ} (x₀ : Ed d) (r₁ r₂ : ℝ) :
    Continuous (radBump x₀ r₁ r₂) := by
  unfold radBump
  exact continuous_const.max (continuous_const.min
    ((continuous_const.sub (continuous_id.sub continuous_const).norm).div_const _))

lemma hasCompactSupport_radBump {d : ℕ} (x₀ : Ed d) {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    HasCompactSupport (radBump x₀ r₁ r₂) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r₂) fun w hw => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hgt; push Not at hgt
  exact hw (radBump_eq_zero x₀ hr hgt.le)

/-- `radBump` packaged as an element of `C_c(Ed d, ℝ)`. -/
noncomputable def radBumpCc {d : ℕ} (x₀ : Ed d) {r₁ r₂ : ℝ} (hr : r₁ < r₂) : C_c(Ed d, ℝ) :=
  ⟨⟨radBump x₀ r₁ r₂, continuous_radBump x₀ r₁ r₂⟩, hasCompactSupport_radBump x₀ hr⟩

/-! ### 3. Blow-Up Sequence and Ultrafilter Radon Measure (§3) -/

/-- A contradiction sequence of global minimizers with unbounded `KAnom` and antipode-free
anomalous balls (§1, §3). -/
structure BlowupSeq (d : ℕ) (s : ℝ) where
  N : ℕ → ℕ
  hN : ∀ n, 2 ≤ N n
  x : ∀ n, Fin (N n) → S d
  hmin : ∀ n, IsMinimizer d s (N n) (x n)
  z : ℕ → S d
  r : ℕ → ℝ
  hanti : ∀ n (i : Fin (N n)), (x n i : Amb d) ≠ -(z n : Amb d)
  hr_lo : ∀ n, (7 / 8 : ℝ) * hAnom d (N n) (x n) < r n
  hr_hi : ∀ n, r n ≤ (17 / 16 : ℝ) * hAnom d (N n) (x n)
  hcap_anom : ∀ n, capRatio d (N n) (x n) (z n) (r n) < 2 / 3 ∨
    3 / 2 < capRatio d (N n) (x n) (z n) (r n)
  hK_top : Tendsto (fun n => KAnom d (N n) (x n)) atTop atTop
  hh_zero : Tendsto (fun n => hAnom d (N n) (x n)) atTop (nhds 0)

/-- If `KAnom` is unbounded across global minimizers, a `BlowupSeq d s` exists. -/
lemma exists_blowupSeq_of_unbdd {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ))
    (hunbdd : ¬ ∃ K_max : ℝ, ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d),
      IsMinimizer d s N x → KAnom d N x ≤ K_max) :
    Nonempty (BlowupSeq d s) := by
  obtain ⟨N₀, hN₀⟩ := hAnom_tendsto_zero hd hs0 hsd (ε := 1 / 2) (by norm_num)
  have hstep : ∀ n : ℕ, ∃ (Nn : ℕ) (hNn : 2 ≤ Nn) (xn : Fin Nn → S d),
      IsMinimizer d s Nn xn ∧
      max ((n : ℝ) + 2) ((max N₀ 2 : ℕ) * (2 : ℝ) ^ d + 1) ≤ KAnom d Nn xn := by
    intro n
    let M : ℝ := max ((n : ℝ) + 2) ((max N₀ 2 : ℕ) * (2 : ℝ) ^ d + 1)
    by_contra hnone
    apply hunbdd
    refine ⟨M, fun N hN x hmin => ?_⟩
    by_contra hgt; push Not at hgt
    exact hnone ⟨N, hN, x, hmin, hgt.le⟩
  choose N hN x hmin hKge using hstep
  have hN_ge : ∀ n : ℕ, max N₀ 2 ≤ N n := by
    intro n
    have hK_le : KAnom d (N n) (x n) ≤ (N n : ℝ) * (2 : ℝ) ^ d := by
      unfold KAnom
      have hh2 : hAnom d (N n) (x n) ≤ 2 := hAnom_le_two (by have := hN n; omega) (x n)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hAnom_pos (by have := hN n; omega) (x n)).le hh2 d)
        (Nat.cast_nonneg _)
    have hM : ((max N₀ 2 : ℕ) : ℝ) * (2 : ℝ) ^ d + 1 ≤ (N n : ℝ) * (2 : ℝ) ^ d :=
      (le_max_right _ _).trans ((hKge n).trans hK_le)
    have h2p : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hlt : ((max N₀ 2 : ℕ) : ℝ) < (N n : ℝ) := by nlinarith
    exact_mod_cast hlt.le
  have hsmall : ∀ n : ℕ, hAnom d (N n) (x n) ≤ 1 / 2 := fun n =>
    hN₀ (N n) (le_trans (le_max_left N₀ 2) (hN_ge n)) (x n) (hmin n)
  have hK1 : ∀ n : ℕ, 1 < KAnom d (N n) (x n) := fun n =>
    lt_of_lt_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
      ((le_max_left _ _).trans (hKge n))
  have hanom : ∀ n : ℕ, ∃ (zn : S d) (rn : ℝ),
      (∀ i : Fin (N n), (x n i : Amb d) ≠ -(zn : Amb d)) ∧
      (7 / 8 : ℝ) * hAnom d (N n) (x n) < rn ∧
      rn ≤ (17 / 16 : ℝ) * hAnom d (N n) (x n) ∧
      (capRatio d (N n) (x n) zn rn < 2 / 3 ∨ 3 / 2 < capRatio d (N n) (x n) zn rn) := by
    intro n
    have h := exists_anom_ball_avoiding_antipodes hd (by have := hN n; omega) (x n)
      (hK1 n) (hsmall n) (δ := 1 / 16) (by norm_num) (by norm_num)
    convert h using 4; norm_num
  choose z r hanti hr_lo hr_hi hcap using hanom
  have hK_top : Tendsto (fun n => KAnom d (N n) (x n)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt b
    refine ⟨n₀, fun n hn => ?_⟩
    have h1 : (n : ℝ) + 2 ≤ KAnom d (N n) (x n) := (le_max_left _ _).trans (hKge n)
    have h2 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hN_top : Tendsto N atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((b : ℝ) * (2 : ℝ) ^ d)
    refine ⟨n₀, fun n hn => ?_⟩
    have hK_le : KAnom d (N n) (x n) ≤ (N n : ℝ) * (2 : ℝ) ^ d := by
      unfold KAnom
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hAnom_pos (by have := hN n; omega) (x n)).le
          (hAnom_le_two (by have := hN n; omega) (x n)) d)
        (Nat.cast_nonneg _)
    have h1 : (n : ℝ) + 2 ≤ (N n : ℝ) * (2 : ℝ) ^ d :=
      ((le_max_left _ _).trans (hKge n)).trans hK_le
    have h2 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2p : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hlt : (b : ℝ) < (N n : ℝ) := by nlinarith
    exact_mod_cast hlt.le
  have hh_zero : Tendsto (fun n => hAnom d (N n) (x n)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hAnom_tendsto_zero hd hs0 hsd (ε := ε / 2) (by positivity)
    obtain ⟨n₁, hn₁⟩ := (Filter.tendsto_atTop_atTop.mp hN_top) (max N₁ 2)
    refine ⟨n₁, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hAnom_pos (by have := hN n; omega) (x n))]
    have hle := hN₁ (N n) (le_trans (le_max_left N₁ 2) (hn₁ n hn)) (x n) (hmin n)
    linarith
  exact ⟨⟨N, hN, x, hmin, z, r, hanti, hr_lo, hr_hi, hcap, hK_top, hh_zero⟩⟩

/-- Canonical ultrafilter refining `atTop` on `ℕ`. -/
noncomputable def blowupUF : Ultrafilter ℕ := Ultrafilter.of atTop

lemma blowupUF_le_atTop : (blowupUF : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop

/-- Every real sequence eventually bounded along `blowupUF` has a unique limit along `blowupUF`. -/
lemma exists_tendsto_of_bdd_uf {a : ℕ → ℝ} {M : ℝ} (hb : ∀ᶠ n in (blowupUF : Filter ℕ), |a n| ≤ M) :
    ∃ L : ℝ, Tendsto a (blowupUF : Filter ℕ) (nhds L) := by
  have hmem : Set.Icc (-M) M ∈ (blowupUF.map a : Filter ℝ) := by
    rw [Ultrafilter.coe_map, Filter.mem_map]
    exact hb.mono fun n hn => abs_le.mp hn
  obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' (blowupUF.map a) hmem
  exact ⟨L, hL⟩

/-- Stereographic image of particle `i` in step `n` of a blow-up sequence. -/
noncomputable def blowupPt {d : ℕ} {s : ℝ} (B : BlowupSeq d s) (n : ℕ) (i : Fin (B.N n)) : Ed d :=
  stereoInv (B.z n) (tangentFrame (B.z n)) (hAnom d (B.N n) (B.x n)) (B.x n i : Amb d)

/-- Rescaled empirical sum `K_n⁻¹ ∑_i f(w_{n, i})`. -/
noncomputable def blowupEmpSum {d : ℕ} {s : ℝ} (B : BlowupSeq d s) (n : ℕ) (f : Ed d → ℝ) : ℝ :=
  (KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n), f (blowupPt B n i)

/-- Coarse Euclidean ball count in stereographic coordinates for `n` large. -/
lemma blowupPt_card_ball_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (B : BlowupSeq d s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Ed d) {R : ℝ}, 1 ≤ R →
      ∀ᶠ n in atTop,
        ((Finset.univ.filter (fun i : Fin (B.N n) => ‖blowupPt B n i - x₀‖ ≤ R)).card : ℝ) ≤
          C * KAnom d (B.N n) (B.x n) * R ^ d := by
  obtain ⟨Cp, hCp, hpack⟩ := card_closedBall_le_of_hAnom hd
  refine ⟨Cp, hCp, fun x₀ R hR => ?_⟩
  have hsmall : ∀ᶠ n in atTop, hAnom d (B.N n) (B.x n) * (‖x₀‖ + R + 1) ≤ 1 := by
    have hpos : (0 : ℝ) < (‖x₀‖ + R + 1)⁻¹ := by positivity
    have hev := (Metric.tendsto_atTop.mp B.hh_zero) ((‖x₀‖ + R + 1)⁻¹) hpos
    obtain ⟨n₀, hn₀⟩ := hev
    rw [Filter.eventually_atTop]
    refine ⟨n₀, fun n hn => ?_⟩
    have h1 := hn₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hAnom_pos (by have := B.hN n; omega) (B.x n))] at h1
    have hmul := (lt_div_iff₀ (by positivity : 0 < ‖x₀‖ + R + 1)).mp
      (by rwa [one_div] : hAnom d (B.N n) (B.x n) < 1 / (‖x₀‖ + R + 1))
    nlinarith
  filter_upwards [hsmall] with n hn
  set h := hAnom d (B.N n) (B.x n)
  have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
  let U := tangentFrame (B.z n)
  have hU := tangentFrame_ortho (B.z n)
  let p0 : S d := stereoS (B.z n) U hU h x₀
  have hsub : (Finset.univ.filter (fun i : Fin (B.N n) => ‖blowupPt B n i - x₀‖ ≤ R)) ⊆
      Finset.univ.filter (fun i : Fin (B.N n) => ‖(B.x n i : Amb d) - (p0 : Amb d)‖ ≤ R * h) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hch := stereo_chord_dist (B.z n) U hU hh (blowupPt B n i) x₀
    have hst_i : stereo (B.z n) U h (blowupPt B n i) = (B.x n i : Amb d) :=
      stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
    rw [hst_i] at hch
    have hbw1 : 1 ≤ stereoWeight h (blowupPt B n i) * stereoWeight h x₀ := by
      have ha : 1 ≤ stereoWeight h (blowupPt B n i) := by
        unfold stereoWeight; rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ h ^ 2 * ‖blowupPt B n i‖ ^ 2 / 4 by positivity])
      have hb : 1 ≤ stereoWeight h x₀ := by
        unfold stereoWeight; rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ h ^ 2 * ‖x₀‖ ^ 2 / 4 by positivity])
      nlinarith
    have hdist_le : ‖(B.x n i : Amb d) - (p0 : Amb d)‖ / h ≤ ‖blowupPt B n i - x₀‖ := by
      change ‖(B.x n i : Amb d) - stereo (B.z n) U h x₀‖ / h ≤ ‖blowupPt B n i - x₀‖
      rw [hch]
      exact div_le_self (norm_nonneg _) hbw1
    exact (div_le_iff₀ hh).mp (hdist_le.trans hi)
  have hcard_le : ((Finset.univ.filter (fun i : Fin (B.N n) => ‖blowupPt B n i - x₀‖ ≤ R)).card : ℝ) ≤
      ((Finset.univ.filter (fun i : Fin (B.N n) => ‖(B.x n i : Amb d) - (p0 : Amb d)‖ ≤ R * h)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard_le.trans (hpack (B.N n) (by have := B.hN n; omega) (B.x n) p0 hR)

/-- Eventual boundedness of `blowupEmpSum B n f` for any `f : C_c(Ed d, ℝ)`. -/
lemma blowupEmpSum_bdd {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (B : BlowupSeq d s) (f : C_c(Ed d, ℝ)) :
    ∃ M : ℝ, ∀ᶠ n in atTop, |blowupEmpSum B n f| ≤ M := by
  obtain ⟨Cp, hCp, hball⟩ := blowupPt_card_ball_le hd B
  obtain ⟨R₀, hR₀⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : Ed d)
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hsupp_R : ∀ w : Ed d, R < ‖w‖ → f w = 0 := fun w hw => by
    by_contra hne
    have hmem : w ∈ tsupport f := subset_tsupport _ hne
    have hle := hR₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hle
    have : R₀ ≤ R := le_max_left _ _
    linarith
  obtain ⟨Mf, hMf⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  let Bf : ℝ := max Mf 0
  have hBf0 : 0 ≤ Bf := le_max_right _ _
  refine ⟨Cp * R ^ d * Bf, ?_⟩
  filter_upwards [hball 0 hR1] with n hn
  have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
    KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
  unfold blowupEmpSum
  rw [abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
  let S_in := Finset.univ.filter (fun i : Fin (B.N n) => ‖blowupPt B n i - 0‖ ≤ R)
  have hsum_eq : ∑ i : Fin (B.N n), f (blowupPt B n i) = ∑ i ∈ S_in, f (blowupPt B n i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [S_in, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero, not_le] at hi
    exact hsupp_R _ hi
  rw [hsum_eq]
  calc (KAnom d (B.N n) (B.x n))⁻¹ * |∑ i ∈ S_in, f (blowupPt B n i)|
      ≤ (KAnom d (B.N n) (B.x n))⁻¹ * ∑ i ∈ S_in, |f (blowupPt B n i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hKpos.le)
    _ ≤ (KAnom d (B.N n) (B.x n))⁻¹ * ∑ _i ∈ S_in, Bf := by
        gcongr with i _
        have h1 := hMf (blowupPt B n i)
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_max_left _ _)
    _ = (KAnom d (B.N n) (B.x n))⁻¹ * ((S_in.card : ℝ) * Bf) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (KAnom d (B.N n) (B.x n))⁻¹ * ((Cp * KAnom d (B.N n) (B.x n) * R ^ d) * Bf) := by
        gcongr
    _ = Cp * R ^ d * Bf := by field_simp [hKpos.ne']

/-- Positive linear functional on `C_c(Ed d, ℝ)` obtained as the `blowupUF`-limit of `blowupEmpSum`. -/
noncomputable def blowupLin {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (B : BlowupSeq d s) :
    C_c(Ed d, ℝ) →ₚ[ℝ] ℝ where
  toFun f := Classical.choose (exists_tendsto_of_bdd_uf
    (blowupUF_le_atTop (blowupEmpSum_bdd hd B f).choose_spec))
  map_add' f g := by
    have hf := Classical.choose_spec (exists_tendsto_of_bdd_uf
      (blowupUF_le_atTop (blowupEmpSum_bdd hd B f).choose_spec))
    have hg := Classical.choose_spec (exists_tendsto_of_bdd_uf
      (blowupUF_le_atTop (blowupEmpSum_bdd hd B g).choose_spec))
    have hfg := Classical.choose_spec (exists_tendsto_of_bdd_uf
      (blowupUF_le_atTop (blowupEmpSum_bdd hd B (f + g)).choose_spec))
    have hsum : (fun n => blowupEmpSum B n ⇑(f + g)) =
        fun n => blowupEmpSum B n f + blowupEmpSum B n g := by
      ext n; unfold blowupEmpSum
      simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply, Finset.sum_add_distrib, mul_add]
    exact tendsto_nhds_unique (hfg.congr fun n => congr_fun hsum n) (hf.add hg)
  map_smul' c f := by
    have hf := Classical.choose_spec (exists_tendsto_of_bdd_uf
      (blowupUF_le_atTop (blowupEmpSum_bdd hd B f).choose_spec))
    have hcf := Classical.choose_spec (exists_tendsto_of_bdd_uf
      (blowupUF_le_atTop (blowupEmpSum_bdd hd B (c • f)).choose_spec))
    have hmul : (fun n => blowupEmpSum B n ⇑(c • f)) = fun n => c * blowupEmpSum B n f := by
      ext n; unfold blowupEmpSum
      simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum]; ring
    simpa [RingHom.id_apply, smul_eq_mul] using
      tendsto_nhds_unique (hcf.congr fun n => congr_fun hmul n) (hf.const_mul c)
  monotone' f g hfg := by
    have hf := Classical.choose_spec (exists_tendsto_of_bdd_uf
      (blowupUF_le_atTop (blowupEmpSum_bdd hd B f).choose_spec))
    have hg := Classical.choose_spec (exists_tendsto_of_bdd_uf
      (blowupUF_le_atTop (blowupEmpSum_bdd hd B g).choose_spec))
    exact le_of_tendsto_of_tendsto hf hg (Filter.Eventually.of_forall fun n => by
      unfold blowupEmpSum
      have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
        KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => hfg (blowupPt B n i)) (inv_nonneg.mpr hKpos.le))

/-- Limit Radon measure on `Ed d` for a blow-up sequence (§3). -/
noncomputable def blowupMeasure {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (B : BlowupSeq d s) :
    Measure (Ed d) :=
  RealRMK.rieszMeasure (blowupLin hd B)

lemma blowupMeasure_regular {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (B : BlowupSeq d s) :
    (blowupMeasure hd B).Regular :=
  RealRMK.regular_rieszMeasure (blowupLin hd B)

lemma tendsto_blowupEmpSum {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (B : BlowupSeq d s) (f : C_c(Ed d, ℝ)) :
    Tendsto (fun n => blowupEmpSum B n f) (blowupUF : Filter ℕ)
      (nhds (∫ w : Ed d, f w ∂(blowupMeasure hd B))) := by
  unfold blowupMeasure
  rw [RealRMK.integral_rieszMeasure]
  exact Classical.choose_spec (exists_tendsto_of_bdd_uf
    (blowupUF_le_atTop (blowupEmpSum_bdd hd B f).choose_spec))

/-- Uniform Euclidean ball upper bound on `blowupMeasure hd B`. -/
lemma blowupMeasure_closedBall_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (B : BlowupSeq d s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Ed d) {R : ℝ}, 1 ≤ R →
      blowupMeasure hd B (Metric.closedBall x₀ R) ≤ ENNReal.ofReal (C * R ^ d) := by
  obtain ⟨Cp, hCp, hball⟩ := blowupPt_card_ball_le hd B
  refine ⟨Cp * (2 : ℝ) ^ d, by positivity, fun x₀ R hR => ?_⟩
  let f : C_c(Ed d, ℝ) := radBumpCc x₀ (r₁ := R) (r₂ := 2 * R) (by linarith)
  have h1 : blowupMeasure hd B (Metric.closedBall x₀ R) ≤ ENNReal.ofReal (blowupLin hd B f) :=
    RealRMK.rieszMeasure_le_of_eq_one (blowupLin hd B) (radBump_nonneg x₀ R (2 * R))
      (isCompact_closedBall x₀ R) (fun w hw => radBump_eq_one x₀ (r₁ := R) (r₂ := 2 * R) (by linarith)
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw))
  have h2 : blowupLin hd B f ≤ Cp * (2 * R) ^ d := by
    have ht := tendsto_blowupEmpSum hd B f
    unfold blowupMeasure at ht
    rw [RealRMK.integral_rieszMeasure] at ht
    refine le_of_tendsto ht (blowupUF_le_atTop ((hball x₀ (by linarith : 1 ≤ 2 * R)).mono fun n hn => ?_))
    have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
      KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
    unfold blowupEmpSum
    let S2 := Finset.univ.filter (fun i : Fin (B.N n) => ‖blowupPt B n i - x₀‖ ≤ 2 * R)
    have hsum_le : ∑ i : Fin (B.N n), f (blowupPt B n i) ≤ (S2.card : ℝ) := by
      have hsub : ∑ i : Fin (B.N n), f (blowupPt B n i) = ∑ i ∈ S2, f (blowupPt B n i) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        exact radBump_eq_zero x₀ (r₁ := R) (r₂ := 2 * R) (by linarith) hi.le
      rw [hsub]
      calc ∑ i ∈ S2, f (blowupPt B n i)
          ≤ ∑ _i ∈ S2, (1 : ℝ) := Finset.sum_le_sum fun i _ => radBump_le_one x₀ R (2 * R) _
        _ = (S2.card : ℝ) := by simp
    calc (KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n), f (blowupPt B n i)
        ≤ (KAnom d (B.N n) (B.x n))⁻¹ * (S2.card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hKpos.le)
      _ ≤ (KAnom d (B.N n) (B.x n))⁻¹ * (Cp * KAnom d (B.N n) (B.x n) * (2 * R) ^ d) :=
          mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hKpos.le)
      _ = Cp * (2 * R) ^ d := by field_simp [hKpos.ne']
  calc blowupMeasure hd B (Metric.closedBall x₀ R)
      ≤ ENNReal.ofReal (blowupLin hd B f) := h1
    _ ≤ ENNReal.ofReal (Cp * (2 * R) ^ d) := ENNReal.ofReal_le_ofReal h2
    _ = ENNReal.ofReal (Cp * (2 : ℝ) ^ d * R ^ d) := by rw [mul_pow]; ring_nf

/-- Uniform positive lower bound on `blowupMeasure hd B (closedBall x₀ 3)` for every `x₀` (§3). -/
lemma blowupMeasure_closedBall_pos {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (B : BlowupSeq d s) :
    ∃ c : ℝ, 0 < c ∧ ∀ x₀ : Ed d, ENNReal.ofReal c ≤ blowupMeasure hd B (Metric.closedBall x₀ 3) := by
  obtain ⟨c₁, _, hc₁, _, hcap⟩ := capArea_bounds hd
  refine ⟨c₁ * (2 : ℝ) ^ d / 2, by positivity, fun x₀ => ?_⟩
  let f : C_c(Ed d, ℝ) := radBumpCc x₀ (r₁ := 11 / 4) (r₂ := 3) (by norm_num)
  have h1 : ENNReal.ofReal (blowupLin hd B f) ≤ blowupMeasure hd B (Metric.closedBall x₀ 3) :=
    RealRMK.le_rieszMeasure_tsupport_subset (blowupLin hd B)
      (fun w => ⟨radBump_nonneg _ _ _ _, radBump_le_one _ _ _ _⟩)
      (closure_minimal (fun w hw => by
        rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hgt; push Not at hgt
        exact hw (radBump_eq_zero x₀ (r₁ := 11 / 4) (r₂ := 3) (by norm_num) hgt.le)) isClosed_closedBall)
  have h2 : c₁ * (2 : ℝ) ^ d / 2 ≤ blowupLin hd B f := by
    have ht := tendsto_blowupEmpSum hd B f
    unfold blowupMeasure at ht
    rw [RealRMK.integral_rieszMeasure] at ht
    -- For n large, stereoWeight h x₀ ≤ 9/8 and every sphere point within 2*h of p0 maps into closedBall x₀ (5/2)
    have hsmall : ∀ᶠ n in atTop,
        hAnom d (B.N n) (B.x n) * (‖x₀‖ + 4) ≤ 1 / 4 ∧ hAnom d (B.N n) (B.x n) ≤ 1 / 2 := by
      have hpos : (0 : ℝ) < min ((1 / 4 : ℝ) / (‖x₀‖ + 4)) (1 / 2) := by positivity
      obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp B.hh_zero) _ hpos
      rw [Filter.eventually_atTop]
      refine ⟨n₀, fun n hn => ?_⟩
      have hlt := hn₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (hAnom_pos (by have := B.hN n; omega) (B.x n))] at hlt
      have hlt1 : hAnom d (B.N n) (B.x n) < (1 / 4 : ℝ) / (‖x₀‖ + 4) := lt_of_lt_of_le hlt (min_le_left _ _)
      have hlt2 : hAnom d (B.N n) (B.x n) < 1 / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
      exact ⟨((lt_div_iff₀ (by positivity : 0 < ‖x₀‖ + 4)).mp hlt1).le, hlt2.le⟩
    refine ge_of_tendsto ht (blowupUF_le_atTop (hsmall.mono fun n ⟨hsm1, hsm2⟩ => ?_))
    set h := hAnom d (B.N n) (B.x n)
    have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
    have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
      KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
    let U := tangentFrame (B.z n)
    have hU := tangentFrame_ortho (B.z n)
    let p0 : S d := stereoS (B.z n) U hU h x₀
    let S_sph := Finset.univ.filter (fun i : Fin (B.N n) => ‖(B.x n i : Amb d) - (p0 : Amb d)‖ ≤ 2 * h)
    have hratio := (capRatio_mem_Icc_of_gt_hAnom (B.x n) (r := 2 * h) (by linarith) (by linarith)
      (by have := B.hN n; omega) p0).1
    have hσ_eq : (sigma d (Metric.closedBall p0 (2 * h))).toReal =
        capArea d (2 * h) / capArea d 2 := by
      rw [sigma_closedBall_eq_capArea' hd p0 (by positivity) (by linarith),
        ENNReal.toReal_ofReal (div_nonneg (capArea_nonneg hd (by positivity) (by linarith))
          (capArea_two_pos hd).le)]
    have hσ_lo : c₁ * (2 * h) ^ d ≤ (sigma d (Metric.closedBall p0 (2 * h))).toReal := by
      rw [hσ_eq]; exact (hcap (2 * h) (by positivity) (by linarith)).1
    have hden_pos : 0 < (B.N n : ℝ) * (sigma d (Metric.closedBall p0 (2 * h))).toReal :=
      mul_pos (Nat.cast_pos.mpr (by have := B.hN n; omega))
        (lt_of_lt_of_le (by positivity) hσ_lo)
    unfold capRatio at hratio
    rw [le_div_iff₀ hden_pos] at hratio
    have hcard_lo : c₁ * (2 : ℝ) ^ d / 2 * KAnom d (B.N n) (B.x n) ≤ (S_sph.card : ℝ) := by
      have h1 : (1 / 2 : ℝ) * ((B.N n : ℝ) * (c₁ * (2 * h) ^ d)) ≤ (S_sph.card : ℝ) := by
        calc (1 / 2 : ℝ) * ((B.N n : ℝ) * (c₁ * (2 * h) ^ d))
            ≤ (1 / 2 : ℝ) * ((B.N n : ℝ) * (sigma d (Metric.closedBall p0 (2 * h))).toReal) := by gcongr
          _ ≤ (S_sph.card : ℝ) := hratio
      have h2 : (1 / 2 : ℝ) * ((B.N n : ℝ) * (c₁ * (2 * h) ^ d)) =
          c₁ * (2 : ℝ) ^ d / 2 * KAnom d (B.N n) (B.x n) := by
        unfold KAnom; rw [mul_pow]; ring
      linarith
    -- Every i ∈ S_sph has ‖blowupPt B n i - x₀‖ ≤ 11/4
    have hS_in : ∀ i ∈ S_sph, ‖blowupPt B n i - x₀‖ ≤ 11 / 4 := by
      intro i hi
      simp only [S_sph, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      -- First bound ‖x_i - z_n‖ ≤ (‖x₀‖ + 2) * h
      have hp0_z : ‖(p0 : Amb d) - (B.z n : Amb d)‖ ≤ ‖x₀‖ * h := by
        have h1 := stereo_dist_center (B.z n) U hU hh x₀
        have hbw1 : 1 ≤ stereoWeight h x₀ := by
          unfold stereoWeight; rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ h ^ 2 * ‖x₀‖ ^ 2 / 4 by positivity])
        have hdiv : ‖(p0 : Amb d) - (B.z n : Amb d)‖ / h ≤ ‖x₀‖ := by
          change ‖stereo (B.z n) U h x₀ - (B.z n : Amb d)‖ / h ≤ ‖x₀‖
          rw [h1]; exact div_le_self (norm_nonneg _) hbw1
        exact (div_le_iff₀ hh).mp hdiv
      have hxi_z : ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ≤ (‖x₀‖ + 2) * h := by
        have htri : ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ≤
            ‖(B.x n i : Amb d) - (p0 : Amb d)‖ + ‖(p0 : Amb d) - (B.z n : Amb d)‖ := by
          have := norm_add_le ((B.x n i : Amb d) - (p0 : Amb d)) ((p0 : Amb d) - (B.z n : Amb d))
          simpa using this
        linarith
      have hxi_z_small : ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ≤ 1 / 4 := by
        have : (‖x₀‖ + 2) * h ≤ h * (‖x₀‖ + 4) := by nlinarith
        linarith
      have hbw_i : stereoWeight h (blowupPt B n i) ≤ 9 / 8 := by
        have hws := stereoWeight_stereoInv (B.z n) U hU hh (B.hanti n i)
        have hsq := norm_sub_sq_on_sphere (B.x n i) (B.z n)
        have h1c : 1 + ⟪(B.x n i : Amb d), (B.z n : Amb d)⟫ =
            2 - ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ^ 2 / 2 := by linarith
        have hden_ge : 2 - (1 / 4 : ℝ) ^ 2 / 2 ≤ 1 + ⟪(B.x n i : Amb d), (B.z n : Amb d)⟫ := by
          rw [h1c]
          have : ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hxi_z_small 2
          linarith
        have hfrac_le : 2 / (1 + ⟪(B.x n i : Amb d), (B.z n : Amb d)⟫) ≤ (9 / 8 : ℝ) ^ 2 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        change stereoWeight h (stereoInv (B.z n) U h (B.x n i : Amb d)) ≤ 9 / 8
        rw [hws]
        calc Real.sqrt (2 / (1 + ⟪(B.x n i : Amb d), (B.z n : Amb d)⟫))
            ≤ Real.sqrt ((9 / 8 : ℝ) ^ 2) := Real.sqrt_le_sqrt hfrac_le
          _ = 9 / 8 := Real.sqrt_sq (by norm_num)
      have hbw_x0 : stereoWeight h x₀ ≤ 9 / 8 := by
        unfold stereoWeight
        have h1 : h * ‖x₀‖ ≤ 1 / 4 := by nlinarith [norm_nonneg x₀]
        have hsq : 1 + h ^ 2 * ‖x₀‖ ^ 2 / 4 ≤ (9 / 8 : ℝ) ^ 2 := by
          have : (h * ‖x₀‖) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          nlinarith
        calc Real.sqrt (1 + h ^ 2 * ‖x₀‖ ^ 2 / 4) ≤ Real.sqrt ((9 / 8 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 9 / 8 := Real.sqrt_sq (by norm_num)
      have hch := stereo_chord_dist (B.z n) U hU hh (blowupPt B n i) x₀
      have hst_i : stereo (B.z n) U h (blowupPt B n i) = (B.x n i : Amb d) :=
        stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
      rw [hst_i] at hch
      have hdiv_le : ‖blowupPt B n i - x₀‖ / (stereoWeight h (blowupPt B n i) * stereoWeight h x₀) ≤ 2 := by
        rw [← hch, div_le_iff₀ hh]; exact hi
      have hmul_le := (div_le_iff₀ (mul_pos (stereoWeight_pos _ _) (stereoWeight_pos _ _))).mp hdiv_le
      nlinarith [stereoWeight_pos h (blowupPt B n i), stereoWeight_pos h x₀]
    unfold blowupEmpSum
    have hsum_ge : (S_sph.card : ℝ) ≤ ∑ i : Fin (B.N n), f (blowupPt B n i) := by
      calc (S_sph.card : ℝ)
          = ∑ _i ∈ S_sph, (1 : ℝ) := by simp
        _ = ∑ i ∈ S_sph, f (blowupPt B n i) :=
            Finset.sum_congr rfl fun i hi =>
              (radBump_eq_one x₀ (r₁ := 11 / 4) (r₂ := 3) (by norm_num) (hS_in i hi)).symm
        _ ≤ ∑ i : Fin (B.N n), f (blowupPt B n i) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => radBump_nonneg x₀ (11 / 4) 3 _
    calc c₁ * (2 : ℝ) ^ d / 2
        = (KAnom d (B.N n) (B.x n))⁻¹ * (c₁ * (2 : ℝ) ^ d / 2 * KAnom d (B.N n) (B.x n)) := by
          field_simp [hKpos.ne']
      _ ≤ (KAnom d (B.N n) (B.x n))⁻¹ * (S_sph.card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_lo (inv_nonneg.mpr hKpos.le)
      _ ≤ (KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n), f (blowupPt B n i) :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hKpos.le)
  exact (ENNReal.ofReal_le_ofReal h2).trans h1


end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure

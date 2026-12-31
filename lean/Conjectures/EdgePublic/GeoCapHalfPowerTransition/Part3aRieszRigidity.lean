import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszRigidity

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv

/-! ## Section 4: Real-Space Contact Rigidity Theorem -/

private noncomputable def stdBump1 (d : ℕ) : ContDiffBump (0 : Ed d) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def stdMoll (d : ℕ) (ε : ℝ) (z : Ed d) : ℝ :=
  ε ^ (-(d : ℝ)) * (stdBump1 d).normed volume (ε⁻¹ • z)

private lemma stdMoll_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε) (z : Ed d) : 0 ≤ stdMoll d ε z :=
  mul_nonneg (Real.rpow_nonneg hε.le _) ((stdBump1 d).nonneg_normed _)

private lemma stdMoll_zero {d : ℕ} {ε : ℝ} (hε : 0 < ε) {z : Ed d} (hz : ε ≤ ‖z‖) :
    stdMoll d ε z = 0 := by
  unfold stdMoll
  have hsupp : Function.support ((stdBump1 d).normed volume) = ball (0 : Ed d) 1 :=
    (stdBump1 d).support_normed_eq (μ := volume)
  have hnot : ε⁻¹ • z ∉ Function.support ((stdBump1 d).normed volume) := by
    rw [hsupp, mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), not_lt]
    exact (one_le_inv_mul₀ hε).mpr hz
  rw [Function.notMem_support.mp hnot, mul_zero]

private lemma stdMoll_contDiff {d : ℕ} {ε : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (stdMoll d ε) :=
  contDiff_const.mul (((stdBump1 d).contDiff_normed (n := ⊤)).comp (contDiff_id.const_smul _))

private lemma stdMoll_hasCompactSupport {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (stdMoll d ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Ed d) ε) fun z hz => by
    rw [mem_closedBall, dist_zero_right]; by_contra hgt
    exact hz (stdMoll_zero hε (not_le.mp hgt).le)

private lemma stdMoll_integral_one {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ z : Ed d, stdMoll d ε z = 1 := by
  unfold stdMoll
  rw [integral_const_mul, Measure.integral_comp_smul volume ((stdBump1 d).normed volume) ε⁻¹,
    finrank_euclideanSpace_fin, (stdBump1 d).integral_normed, smul_eq_mul, mul_one,
    abs_of_pos (inv_pos.mpr (pow_pos (inv_pos.mpr hε) d)), inv_pow, inv_inv,
    Real.rpow_neg hε.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hε d).ne']

private lemma stdMoll_integrable {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (stdMoll d ε) volume :=
  stdMoll_contDiff.continuous.integrable_of_hasCompactSupport (stdMoll_hasCompactSupport hε)

private lemma exists_stdMoll_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ z : Ed d, stdMoll d ε z ≤ C * ε ^ (-(d : ℝ)) := by
  rcases ((stdBump1 d).contDiff_normed (n := ⊤)).continuous.bounded_above_of_compact_support
      ((stdBump1 d).hasCompactSupport_normed (μ := volume)) with ⟨C₀, hC₀⟩
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {ε} hε z => ?_⟩
  unfold stdMoll
  have hle : (stdBump1 d).normed volume (ε⁻¹ • z) ≤ max C₀ 1 := by
    have := hC₀ (ε⁻¹ • z); rw [Real.norm_of_nonneg ((stdBump1 d).nonneg_normed _)] at this
    exact this.trans (le_max_left _ _)
  rw [mul_comm (max C₀ 1)]
  exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hε.le _)

private noncomputable def mollify {d : ℕ} (F : Ed d → ℝ) (ε : ℝ) (x : Ed d) : ℝ :=
  ∫ z : Ed d, F (x - z) * stdMoll d ε z

private lemma mollify_eq_sub {d : ℕ} (F : Ed d → ℝ) (ε : ℝ) (x : Ed d) :
    mollify F ε x = ∫ y : Ed d, F y * stdMoll d ε (x - y) := by
  unfold mollify
  rw [← integral_sub_left_eq_self (fun z => F (x - z) * stdMoll d ε z) volume x]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [sub_sub_cancel])

private lemma mollify_eq_conv {d : ℕ} (F : Ed d → ℝ) (ε : ℝ) :
    mollify F ε = convolution (stdMoll d ε) F (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  ext x; unfold mollify; rw [convolution_def]
  exact integral_congr_ae (ae_of_all _ fun z => by simp [mul_comm])

private lemma mollify_contDiff {d : ℕ} {M ε : ℝ} (hε : 0 < ε)
    {F : Ed d → ℝ} (hF_meas : AEStronglyMeasurable F volume)
    (hF_nonneg : ∀ x, 0 ≤ F x) (hF_le : ∀ x, F x ≤ M) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify F ε) := by
  have hF_loc : LocallyIntegrable F volume := fun x =>
    ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one,
      (integrableOn_const (hs := measure_closedBall_lt_top.ne) (C := M)).mono' hF_meas.restrict
        (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hF_nonneg y)]; exact hF_le y)⟩
  rw [mollify_eq_conv]
  exact (stdMoll_hasCompactSupport hε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) stdMoll_contDiff hF_loc

private lemma mollify_bounds {d : ℕ} {M ε : ℝ} (hε : 0 < ε)
    {F : Ed d → ℝ} (hF_meas : AEStronglyMeasurable F volume)
    (hF_nonneg : ∀ x, 0 ≤ F x) (hF_le : ∀ x, F x ≤ M) (x : Ed d) :
    0 ≤ mollify F ε x ∧ mollify F ε x ≤ M := by
  rw [mollify_eq_sub]
  have hint_m : Integrable (fun y : Ed d => M * stdMoll d ε (x - y)) volume :=
    ((stdMoll_integrable hε).comp_sub_left x).const_mul M
  have hint : Integrable (fun y : Ed d => F y * stdMoll d ε (x - y)) volume :=
    hint_m.mono'
      (hF_meas.mul (stdMoll_contDiff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (hF_nonneg y) (stdMoll_nonneg hε _))]
        exact mul_le_mul_of_nonneg_right (hF_le y) (stdMoll_nonneg hε _))
  refine ⟨integral_nonneg fun y => mul_nonneg (hF_nonneg y) (stdMoll_nonneg hε _), ?_⟩
  calc ∫ y : Ed d, F y * stdMoll d ε (x - y) ≤ ∫ y : Ed d, M * stdMoll d ε (x - y) :=
        integral_mono hint hint_m fun y => mul_le_mul_of_nonneg_right (hF_le y) (stdMoll_nonneg hε _)
    _ = M := by
        rw [integral_const_mul, integral_sub_left_eq_self (stdMoll d ε) volume x,
          stdMoll_integral_one hε, mul_one]

private lemma mollify_lipschitz {d : ℕ} {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    {F : Ed d → ℝ} (hF_meas : AEStronglyMeasurable F volume)
    (hF_nonneg : ∀ x, 0 ≤ F x) (hF_le : ∀ x, F x ≤ M) :
    ∃ L : ℝ≥0, LipschitzWith L (mollify F ε) := by
  rcases c1_compactSupport_bdd_lip (stdMoll_contDiff.of_le (by exact_mod_cast le_top))
      (stdMoll_hasCompactSupport hε) with ⟨_, ⟨Lη, hLη⟩⟩
  let Lf : ℝ := max (2 * M) (M * (Lη : ℝ) * (volume (ball (0 : Ed d) (ε + 1))).toReal)
  refine ⟨Real.toNNReal Lf, LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_⟩
  rw [Real.coe_toNNReal Lf (le_trans (by positivity) (le_max_left _ _)), Real.dist_eq, dist_eq_norm]
  by_cases hge : 1 ≤ ‖x₁ - x₂‖
  · have hb1 := mollify_bounds hε hF_meas hF_nonneg hF_le x₁
    have hb2 := mollify_bounds hε hF_meas hF_nonneg hF_le x₂
    have hdiff : |mollify F ε x₁ - mollify F ε x₂| ≤ 2 * M := by rw [abs_le]; constructor <;> linarith
    calc |mollify F ε x₁ - mollify F ε x₂| ≤ 2 * M := hdiff
      _ ≤ Lf := le_max_left _ _
      _ ≤ Lf * ‖x₁ - x₂‖ := le_mul_of_one_le_right (le_trans (by positivity) (le_max_left _ _)) hge
  · have hlt : ‖x₁ - x₂‖ < 1 := not_le.mp hge
    have hint_x : ∀ x : Ed d, Integrable (fun y : Ed d => F y * stdMoll d ε (x - y)) volume := fun x =>
      (((stdMoll_integrable hε).comp_sub_left x).const_mul M).mono'
        (hF_meas.mul (stdMoll_contDiff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (hF_nonneg y) (stdMoll_nonneg hε _))]
          exact mul_le_mul_of_nonneg_right (hF_le y) (stdMoll_nonneg hε _))
    rw [mollify_eq_sub, mollify_eq_sub, ← integral_sub (hint_x x₁) (hint_x x₂), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : Integrable (indicator (ball x₁ (ε + 1)) (fun _ : Ed d => M * (Lη : ℝ) * ‖x₁ - x₂‖)) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    have hpt : ∀ y : Ed d, ‖F y * stdMoll d ε (x₁ - y) - F y * stdMoll d ε (x₂ - y)‖ ≤
        indicator (ball x₁ (ε + 1)) (fun _ : Ed d => M * (Lη : ℝ) * ‖x₁ - x₂‖) y := fun y => by
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hF_nonneg y), Real.norm_eq_abs]
      by_cases hy : y ∈ ball x₁ (ε + 1)
      · rw [indicator_of_mem hy]
        have hlip := hLη.dist_le_mul (x₁ - y) (x₂ - y)
        rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] at hlip
        calc F y * |stdMoll d ε (x₁ - y) - stdMoll d ε (x₂ - y)|
            ≤ M * ((Lη : ℝ) * ‖x₁ - x₂‖) := mul_le_mul (hF_le y) hlip (abs_nonneg _) hM.le
          _ = M * (Lη : ℝ) * ‖x₁ - x₂‖ := by ring
      · rw [indicator_of_notMem hy]
        have hy_ge : ε + 1 ≤ ‖x₁ - y‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
        have h1 : stdMoll d ε (x₁ - y) = 0 := stdMoll_zero hε (by linarith)
        have h2 : stdMoll d ε (x₂ - y) = 0 := stdMoll_zero hε (by
          have htri : ‖x₁ - y‖ ≤ ‖x₁ - x₂‖ + ‖x₂ - y‖ := by
            calc ‖x₁ - y‖ = ‖(x₁ - x₂) + (x₂ - y)‖ := by congr 1; abel
              _ ≤ ‖x₁ - x₂‖ + ‖x₂ - y‖ := norm_add_le _ _
          linarith)
        simp [h1, h2]
    calc ∫ y : Ed d, ‖F y * stdMoll d ε (x₁ - y) - F y * stdMoll d ε (x₂ - y)‖
        ≤ ∫ y : Ed d, indicator (ball x₁ (ε + 1)) (fun _ : Ed d => M * (Lη : ℝ) * ‖x₁ - x₂‖) y :=
          integral_mono ((hint_x x₁).sub (hint_x x₂)).norm hdom hpt
      _ = (volume (ball (0 : Ed d) (ε + 1))).toReal * (M * (Lη : ℝ) * ‖x₁ - x₂‖) := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, Measure.real,
            Measure.addHaar_ball_center volume x₁ (ε + 1)]
      _ = (M * (Lη : ℝ) * (volume (ball (0 : Ed d) (ε + 1))).toReal) * ‖x₁ - x₂‖ := by ring
      _ ≤ Lf * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private lemma mollify_weak_eq {d : ℕ} (hd : 2 ≤ d) {α ρ M ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    {F : Ed d → ℝ} (hF_meas : AEStronglyMeasurable F volume)
    (hF_nonneg : ∀ x, 0 ≤ F x) (hF_le : ∀ x, F x ≤ M)
    {μ : Measure (Ed d)} [IsLocallyFiniteMeasure μ]
    (h_weak : ∀ φ : Ed d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, F x * fracOp d α φ x = invConst d α * ((∫ y, φ y ∂μ) - ρ * ∫ x, φ x))
    {φ : Ed d → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x : Ed d, mollify F ε x * fracOp d α φ x =
      invConst d α * ((∫ y : Ed d, (∫ z : Ed d, φ (y + z) * stdMoll d ε z) ∂μ) - ρ * ∫ x : Ed d, φ x) := by
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_cd.of_le (by exact_mod_cast le_top)
  have hLφ_int := fracOp_integrable_of_c1_compact hd hα0 hα1 hφ_c1 hφ_supp
  rcases c1_compactSupport_bdd_lip hφ_c1 hφ_supp with ⟨⟨Mφ, _, hMφ⟩, _⟩
  rcases hφ_supp.isBounded.subset_ball (0 : Ed d) with ⟨Rφ₀, hRφ₀⟩
  let Rφ : ℝ := max Rφ₀ 1
  have hφ_tsupp : tsupport φ ⊆ ball (0 : Ed d) Rφ := hRφ₀.trans (ball_subset_ball (le_max_left _ _))
  have hpt_z : ∀ z : Ed d, stdMoll d ε z * ∫ x : Ed d, F x * fracOp d α φ (x + z) =
      invConst d α * (stdMoll d ε z * (∫ y : Ed d, φ (y + z) ∂μ) - ρ * (stdMoll d ε z * ∫ x : Ed d, φ x)) := by
    intro z
    have hφz_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w => φ (w + z)) := hφ_cd.comp (contDiff_id.add contDiff_const)
    have hφz_supp : HasCompactSupport (fun w => φ (w + z)) := hφ_supp.comp_homeomorph (Homeomorph.addRight z)
    have hw := h_weak (fun w => φ (w + z)) hφz_cd hφz_supp
    have htr : ∀ x : Ed d, fracOp d α (fun w => φ (w + z)) x = fracOp d α φ (x + z) := fun x => by
      simpa [sub_neg_eq_add] using fracOp_translate φ (-z) x
    have hvol_eq : ∫ x : Ed d, φ (x + z) = ∫ x : Ed d, φ x := integral_add_right_eq_self φ z
    simp_rw [htr] at hw
    rw [hvol_eq] at hw
    rw [hw]; ring
  have h1_int : Integrable (fun p : Ed d × Ed d => stdMoll d ε p.1 * (F (p.2 - p.1) * fracOp d α φ p.2))
      (volume.prod volume) := by
    have hdom : Integrable (fun p : Ed d × Ed d => (M * stdMoll d ε p.1) * ‖fracOp d α φ p.2‖) (volume.prod volume) :=
      ((stdMoll_integrable hε).const_mul M).mul_prod hLφ_int.norm
    have hqmp : QuasiMeasurePreserving (fun p : Ed d × Ed d => p.2 - p.1) (volume.prod volume) volume :=
      Measure.quasiMeasurePreserving_fst.comp
        ((measurePreserving_sub_prod (volume : Measure (Ed d)) (volume : Measure (Ed d))).quasiMeasurePreserving.comp
          Measure.measurePreserving_swap.quasiMeasurePreserving)
    refine hdom.mono' (((stdMoll_integrable hε).aestronglyMeasurable.comp_fst).mul
      ((hF_meas.comp_quasiMeasurePreserving hqmp).mul hLφ_int.aestronglyMeasurable.comp_snd))
      (ae_of_all _ fun p => ?_)
    rw [norm_mul (stdMoll d ε p.1), norm_mul (F _), Real.norm_of_nonneg (stdMoll_nonneg hε p.1),
      Real.norm_of_nonneg (hF_nonneg _)]
    calc stdMoll d ε p.1 * (F (p.2 - p.1) * ‖fracOp d α φ p.2‖)
        ≤ stdMoll d ε p.1 * (M * ‖fracOp d α φ p.2‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hF_le _) (norm_nonneg _)) (stdMoll_nonneg hε p.1)
      _ = M * stdMoll d ε p.1 * ‖fracOp d α φ p.2‖ := by ring
  have hlhs_eq : ∫ z : Ed d, stdMoll d ε z * ∫ x : Ed d, F x * fracOp d α φ (x + z) =
      ∫ u : Ed d, mollify F ε u * fracOp d α φ u := by
    have hsh : ∀ z : Ed d, stdMoll d ε z * ∫ x : Ed d, F x * fracOp d α φ (x + z) =
        ∫ u : Ed d, stdMoll d ε z * (F (u - z) * fracOp d α φ u) := fun z => by
      rw [← integral_const_mul,
        ← integral_add_right_eq_self (fun u : Ed d => stdMoll d ε z * (F (u - z) * fracOp d α φ u)) z]
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [add_sub_cancel_right])
    simp_rw [hsh]
    rw [integral_integral_swap h1_int]
    refine integral_congr_ae (ae_of_all _ fun u => ?_); dsimp only [mollify]
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)
  have hμ_ball_lt : μ (ball (0 : Ed d) (Rφ + ε)) < ⊤ :=
    lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall (0 : Ed d) (Rφ + ε)).measure_lt_top
  have h2_int : Integrable (fun p : Ed d × Ed d => stdMoll d ε p.1 * φ (p.2 + p.1)) (volume.prod μ) := by
    have hdom : Integrable (fun p : Ed d × Ed d => (Mφ * stdMoll d ε p.1) *
        indicator (ball (0 : Ed d) (Rφ + ε)) (fun _ : Ed d => (1 : ℝ)) p.2) (volume.prod μ) :=
      ((stdMoll_integrable hε).const_mul Mφ).mul_prod
        ((integrableOn_const (hs := hμ_ball_lt.ne) (C := (1 : ℝ))).integrable_indicator measurableSet_ball)
    refine hdom.mono'
      ((stdMoll_contDiff.continuous.comp continuous_fst).mul
        (hφ_c1.continuous.comp (continuous_snd.add continuous_fst))).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul (stdMoll d ε p.1), Real.norm_of_nonneg (stdMoll_nonneg hε p.1), Real.norm_eq_abs]
    by_cases hmem : p.2 ∈ ball (0 : Ed d) (Rφ + ε)
    · rw [indicator_of_mem hmem, mul_one, mul_comm Mφ]
      exact mul_le_mul_of_nonneg_left (hMφ _) (stdMoll_nonneg hε p.1)
    · rw [indicator_of_notMem hmem, mul_zero]
      by_cases hz : ‖p.1‖ < ε
      · have hyz : p.2 + p.1 ∉ ball (0 : Ed d) Rφ := by
          intro hlt
          have h1 : ‖p.2 + p.1‖ < Rφ := by simpa [mem_ball, dist_zero_right] using hlt
          have h2 : Rφ + ε ≤ ‖p.2‖ := by simpa [mem_ball, dist_zero_right] using hmem
          have h3 : ‖p.2‖ ≤ ‖p.2 + p.1‖ + ‖p.1‖ := by
            calc ‖p.2‖ = ‖(p.2 + p.1) - p.1‖ := by congr 1; abel
              _ ≤ ‖p.2 + p.1‖ + ‖p.1‖ := norm_sub_le _ _
          linarith
        have hφ0 : φ (p.2 + p.1) = 0 := by by_contra hne; exact hyz (hφ_tsupp (subset_tsupport φ hne))
        simp [hφ0]
      · simp [stdMoll_zero hε (not_lt.mp hz)]
  have hμ_swap : ∫ z : Ed d, stdMoll d ε z * ∫ y : Ed d, φ (y + z) ∂μ =
      ∫ y : Ed d, (∫ z : Ed d, φ (y + z) * stdMoll d ε z) ∂μ := by
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap h2_int]
    refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)
  have hrhs_eq : ∫ z : Ed d, invConst d α *
      (stdMoll d ε z * (∫ y : Ed d, φ (y + z) ∂μ) - ρ * (stdMoll d ε z * ∫ x : Ed d, φ x)) =
      invConst d α * ((∫ y : Ed d, (∫ z : Ed d, φ (y + z) * stdMoll d ε z) ∂μ) - ρ * ∫ x : Ed d, φ x) := by
    rw [integral_const_mul]; congr 1
    have hi_a : Integrable (fun z : Ed d => stdMoll d ε z * ∫ y : Ed d, φ (y + z) ∂μ) volume := by
      simpa [integral_const_mul] using h2_int.integral_prod_left
    have hi_b : Integrable (fun z : Ed d => ρ * (stdMoll d ε z * ∫ x : Ed d, φ x)) volume :=
      (((stdMoll_integrable hε).mul_const _).const_mul ρ)
    rw [integral_sub hi_a hi_b, hμ_swap, integral_const_mul, integral_mul_const, stdMoll_integral_one hε, one_mul]
  rw [← hlhs_eq, ← hrhs_eq]
  exact integral_congr_ae (ae_of_all _ fun z => hpt_z z)

private noncomputable def stdBumpChi (d : ℕ) : ContDiffBump (0 : Ed d) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def stdCutoff (d : ℕ) (R : ℝ) (x : Ed d) : ℝ :=
  stdBumpChi d (R⁻¹ • x)

private lemma stdCutoff_contDiff {d : ℕ} {R : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (stdCutoff d R) :=
  ((stdBumpChi d).contDiff (n := ⊤)).comp (contDiff_id.const_smul _)

private lemma stdCutoff_nonneg {d : ℕ} (R : ℝ) (x : Ed d) : 0 ≤ stdCutoff d R x :=
  (stdBumpChi d).nonneg

private lemma stdCutoff_le_one {d : ℕ} (R : ℝ) (x : Ed d) : stdCutoff d R x ≤ 1 :=
  (stdBumpChi d).le_one

private lemma stdCutoff_one {d : ℕ} {R : ℝ} (hR : 0 < R) {x : Ed d} (hx : ‖x‖ ≤ R) :
    stdCutoff d R x = 1 :=
  (stdBumpChi d).one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (inv_mul_le_one₀ hR).mpr hx)

private lemma stdCutoff_zero {d : ℕ} {R : ℝ} (hR : 0 < R) {x : Ed d} (hx : 2 * R ≤ ‖x‖) :
    stdCutoff d R x = 0 :=
  (stdBumpChi d).zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    dsimp [stdBumpChi]
    exact (le_inv_mul_iff₀ hR).mpr (by linarith))

private lemma stdCutoff_hasCompactSupport {d : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (stdCutoff d R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Ed d) (2 * R)) fun x hx => by
    rw [mem_closedBall, dist_zero_right]; by_contra hgt
    exact hx (stdCutoff_zero hR (not_le.mp hgt).le)

private lemma stdCutoff_sq_hasCompactSupport {d : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (fun x : Ed d => (stdCutoff d R x) ^ 2) :=
  (stdCutoff_hasCompactSupport hR).comp_left (zero_pow two_ne_zero)

private lemma ed_nontrivial {d : ℕ} (hd : 2 ≤ d) : Nontrivial (Ed d) :=
  ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), 0, fun h => by
    have := congr_fun (congr_arg WithLp.ofLp h) ⟨0, by omega⟩
    simp at this⟩⟩

private lemma stdCutoff_ener_bound {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (Lχ : ℝ≥0) (Cχ : ℝ), 0 ≤ Cχ ∧ LipschitzWith Lχ (stdCutoff d 1) ∧
      ∀ (R : ℝ), 0 < R → ∀ x : Ed d,
        ∫ y : Ed d, (stdCutoff d R x - stdCutoff d R y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + α) ≤ Cχ * R ^ (-α) := by
  have h1_eq : stdCutoff d 1 = fun x => stdBumpChi d x := funext fun x => by simp [stdCutoff]
  rcases c1_compactSupport_bdd_lip (stdCutoff_contDiff (R := 1) |>.of_le (by exact_mod_cast le_top))
      (stdCutoff_hasCompactSupport zero_lt_one) with ⟨_, ⟨Lχ, hLχ⟩⟩
  let Cχ : ℝ := (Lχ : ℝ) ^ 2 * (∫ u in ball (0 : Ed d) 1, ‖u‖ ^ (-((d : ℝ) + α - 2))) +
      4 * (∫ u in (ball (0 : Ed d) 1)ᶜ, ‖u‖ ^ (-((d : ℝ) + α)))
  have hCχ_nn : 0 ≤ Cχ := add_nonneg
    (mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
    (mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_ball.compl fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
  refine ⟨Lχ, Cχ, hCχ_nn, hLχ, fun R hR x => ?_⟩
  have hunit : ∀ w : Ed d,
      ∫ v : Ed d, (stdCutoff d 1 w - stdCutoff d 1 v) ^ 2 / ‖w - v‖ ^ ((d : ℝ) + α) ≤ Cχ := by
    intro w
    let g : Ed d → ℝ := fun u => (stdCutoff d 1 w - stdCutoff d 1 (w - u)) ^ 2 / ‖u‖ ^ ((d : ℝ) + α)
    have hbd_ball : ∀ u ∈ ball (0 : Ed d) 1, g u ≤ (Lχ : ℝ) ^ 2 * ‖u‖ ^ (-((d : ℝ) + α - 2)) := fun u _ => by
      dsimp only [g]
      rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hup
      · rw [← hu0, norm_eq_zero.mp hu0.symm, sub_zero, sub_self, zero_pow two_ne_zero, zero_div]
        exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_refl (0 : ℝ)) _)
      · have hlip : |stdCutoff d 1 w - stdCutoff d 1 (w - u)| ≤ (Lχ : ℝ) * ‖u‖ := by
          simpa [Real.dist_eq, dist_eq_norm, sub_sub_cancel] using hLχ.dist_le_mul w (w - u)
        have hsq : (stdCutoff d 1 w - stdCutoff d 1 (w - u)) ^ 2 ≤ (Lχ : ℝ) ^ 2 * ‖u‖ ^ 2 := by
          rw [← sq_abs (stdCutoff d 1 w - stdCutoff d 1 (w - u)), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
        calc (stdCutoff d 1 w - stdCutoff d 1 (w - u)) ^ 2 / ‖u‖ ^ ((d : ℝ) + α)
            ≤ ((Lχ : ℝ) ^ 2 * ‖u‖ ^ 2) / ‖u‖ ^ ((d : ℝ) + α) :=
              div_le_div_of_nonneg_right hsq (Real.rpow_pos_of_pos hup _).le
          _ = (Lχ : ℝ) ^ 2 * (‖u‖ ^ (2 : ℝ) / ‖u‖ ^ ((d : ℝ) + α)) := by rw [Real.rpow_two]; ring
          _ = (Lχ : ℝ) ^ 2 * ‖u‖ ^ (-((d : ℝ) + α - 2)) := by rw [← Real.rpow_sub hup]; congr 2; ring
    have hbd_compl : ∀ u ∈ (ball (0 : Ed d) 1)ᶜ, g u ≤ 4 * ‖u‖ ^ (-((d : ℝ) + α)) := fun u hu => by
      have hup : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one (by simpa [mem_ball, dist_zero_right] using hu)
      dsimp only [g]
      have h1 : |stdCutoff d 1 w - stdCutoff d 1 (w - u)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [stdCutoff_nonneg 1 w, stdCutoff_le_one 1 w,
          stdCutoff_nonneg 1 (w - u), stdCutoff_le_one 1 (w - u)]
      have hsq : (stdCutoff d 1 w - stdCutoff d 1 (w - u)) ^ 2 ≤ 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (stdCutoff d 1 w - stdCutoff d 1 (w - u))]
      calc (stdCutoff d 1 w - stdCutoff d 1 (w - u)) ^ 2 / ‖u‖ ^ ((d : ℝ) + α)
          ≤ 4 / ‖u‖ ^ ((d : ℝ) + α) := div_le_div_of_nonneg_right hsq (Real.rpow_pos_of_pos hup _).le
        _ = 4 * ‖u‖ ^ (-((d : ℝ) + α)) := by rw [div_eq_mul_inv, Real.rpow_neg hup.le]
    have hg_meas : AEStronglyMeasurable g volume :=
      (((continuous_const.sub (stdCutoff_contDiff.continuous.comp (continuous_const.sub continuous_id))).pow 2).measurable.div
        (continuous_norm.measurable.pow_const ((d : ℝ) + α))).aestronglyMeasurable
    have hg_int : Integrable g volume := by
      rw [← integrableOn_univ, ← union_compl_self (ball (0 : Ed d) 1)]
      refine IntegrableOn.union
        (((integrableOn_norm_rpow_ball (d := d) (p := (d : ℝ) + α - 2) (by linarith) zero_lt_one).const_mul ((Lχ : ℝ) ^ 2)).mono'
          hg_meas.restrict (by
            filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
            rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
            exact hbd_ball u hu))
        (((integrableOn_norm_rpow_compl_ball (d := d) (q := (d : ℝ) + α) (by linarith) zero_lt_one).const_mul 4).mono'
          hg_meas.restrict (by
            filter_upwards [ae_restrict_mem measurableSet_ball.compl] with u hu
            rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
            exact hbd_compl u hu))
    have heq : ∫ v : Ed d, (stdCutoff d 1 w - stdCutoff d 1 v) ^ 2 / ‖w - v‖ ^ ((d : ℝ) + α) = ∫ u : Ed d, g u := by
      rw [← integral_sub_left_eq_self (fun v => (stdCutoff d 1 w - stdCutoff d 1 v) ^ 2 / ‖w - v‖ ^ ((d : ℝ) + α)) volume w]
      exact integral_congr_ae (ae_of_all _ fun u => by dsimp only [g]; rw [sub_sub_cancel])
    rw [heq, ← setIntegral_univ, ← union_compl_self (ball (0 : Ed d) 1),
      setIntegral_union disjoint_compl_right measurableSet_ball.compl hg_int.integrableOn hg_int.integrableOn]
    refine add_le_add ?_ ?_
    · rw [← integral_const_mul]
      exact setIntegral_mono_on hg_int.integrableOn
        ((integrableOn_norm_rpow_ball (d := d) (p := (d : ℝ) + α - 2) (by linarith) zero_lt_one).const_mul _)
        measurableSet_ball hbd_ball
    · rw [← integral_const_mul]
      exact setIntegral_mono_on hg_int.integrableOn
        ((integrableOn_norm_rpow_compl_ball (d := d) (q := (d : ℝ) + α) (by linarith) zero_lt_one).const_mul 4)
        measurableSet_ball.compl hbd_compl
  have hsc : ∫ y : Ed d, (stdCutoff d R x - stdCutoff d R y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + α) =
      R ^ (-α) * ∫ v : Ed d, (stdCutoff d 1 (R⁻¹ • x) - stdCutoff d 1 v) ^ 2 / ‖R⁻¹ • x - v‖ ^ ((d : ℝ) + α) := by
    have hc := Measure.integral_comp_smul (volume : Measure (Ed d))
      (fun v : Ed d => (stdCutoff d 1 (R⁻¹ • x) - stdCutoff d 1 v) ^ 2 / ‖R⁻¹ • x - v‖ ^ ((d : ℝ) + α)) R⁻¹
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos (inv_pos.mpr hR) d)),
      inv_pow, inv_inv, smul_eq_mul] at hc
    have heq : ∫ y : Ed d, (stdCutoff d R x - stdCutoff d R y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + α) =
        R ^ (-((d : ℝ) + α)) * ∫ y : Ed d, (stdCutoff d 1 (R⁻¹ • x) - stdCutoff d 1 (R⁻¹ • y)) ^ 2 /
          ‖R⁻¹ • x - R⁻¹ • y‖ ^ ((d : ℝ) + α) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only [stdCutoff]
      rw [inv_one, one_smul, one_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg _), Real.inv_rpow hR.le,
        div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv, Real.rpow_neg hR.le]
      field_simp [(Real.rpow_pos_of_pos hR ((d : ℝ) + α)).ne']
    rw [heq, hc, ← mul_assoc]; congr 1
    rw [← Real.rpow_natCast R d, ← Real.rpow_add hR]; congr 1; ring
  rw [hsc, mul_comm Cχ]
  exact mul_le_mul_of_nonneg_left (hunit (R⁻¹ • x)) (Real.rpow_nonneg hR.le _)

private lemma stdCutoff_moll_tendsto {d : ℕ} {M R : ℝ} (hR : 0 < R)
    {F : Ed d → ℝ} (hF_meas : AEStronglyMeasurable F volume)
    (hF_nonneg : ∀ x, 0 ≤ F x) (hF_le : ∀ x, F x ≤ M) :
    Tendsto (fun n : ℕ => ∫ x : Ed d, (stdCutoff d R x) ^ 2 * mollify F (1 / ((n : ℝ) + 1)) x)
      atTop (nhds (∫ x : Ed d, (stdCutoff d R x) ^ 2 * F x)) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεp : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hεle1 : ∀ n, ε n ≤ 1 := fun n => by
    dsimp [ε]; exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrew : ∀ n : ℕ, ∫ x : Ed d, (stdCutoff d R x) ^ 2 * mollify F (ε n) x =
      ∫ u : Ed d, F u * ∫ z : Ed d, (stdCutoff d R (u + z)) ^ 2 * stdMoll d (ε n) z := by
    intro n; unfold mollify
    have hint_p : Integrable (fun p : Ed d × Ed d => (stdCutoff d R p.1) ^ 2 * (F (p.1 - p.2) * stdMoll d (ε n) p.2))
        (volume.prod volume) := by
      have hdom : Integrable (fun p : Ed d × Ed d => (M * (stdCutoff d R p.1) ^ 2) * stdMoll d (ε n) p.2)
          (volume.prod volume) :=
        (((stdCutoff_contDiff.continuous.pow 2).integrable_of_hasCompactSupport
          (stdCutoff_sq_hasCompactSupport hR)).const_mul M).mul_prod (stdMoll_integrable (hεp n))
      have hqmp : QuasiMeasurePreserving (fun p : Ed d × Ed d => p.1 - p.2) (volume.prod volume) volume :=
        Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
      refine hdom.mono' ((((stdCutoff_contDiff.continuous.pow 2).comp continuous_fst).aestronglyMeasurable).mul
        ((hF_meas.comp_quasiMeasurePreserving hqmp).mul
          ((stdMoll_integrable (hεp n)).aestronglyMeasurable.comp_snd))) (ae_of_all _ fun p => ?_)
      rw [norm_mul ((stdCutoff d R p.1) ^ 2), norm_mul (F _), Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (hF_nonneg _), Real.norm_of_nonneg (stdMoll_nonneg (hεp n) p.2)]
      have h1 : F (p.1 - p.2) * stdMoll d (ε n) p.2 ≤ M * stdMoll d (ε n) p.2 :=
        mul_le_mul_of_nonneg_right (hF_le _) (stdMoll_nonneg (hεp n) p.2)
      nlinarith [sq_nonneg (stdCutoff d R p.1)]
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap hint_p]
    have hsh : ∀ z : Ed d, ∫ x : Ed d, (stdCutoff d R x) ^ 2 * (F (x - z) * stdMoll d (ε n) z) =
        ∫ u : Ed d, F u * ((stdCutoff d R (u + z)) ^ 2 * stdMoll d (ε n) z) := fun z => by
      rw [← integral_add_right_eq_self (fun u => (stdCutoff d R u) ^ 2 * (F (u - z) * stdMoll d (ε n) z)) z]
      refine integral_congr_ae (ae_of_all _ fun u => ?_); dsimp only; rw [add_sub_cancel_right]; ring
    simp_rw [hsh]
    have hint_q : Integrable (fun p : Ed d × Ed d => F p.2 * ((stdCutoff d R (p.2 + p.1)) ^ 2 * stdMoll d (ε n) p.1))
        (volume.prod volume) := by
      have hdom : Integrable (fun p : Ed d × Ed d => (M * stdMoll d (ε n) p.1) *
          indicator (ball (0 : Ed d) (2 * R + 1)) (fun _ : Ed d => (1 : ℝ)) p.2) (volume.prod volume) :=
        ((stdMoll_integrable (hεp n)).const_mul M).mul_prod
          ((integrableOn_const (hs := measure_ball_lt_top.ne) (C := (1 : ℝ))).integrable_indicator measurableSet_ball)
      refine hdom.mono' (hF_meas.comp_snd.mul
        (((stdCutoff_contDiff.continuous.comp (continuous_snd.add continuous_fst)).pow 2).aestronglyMeasurable.mul
          ((stdMoll_integrable (hεp n)).aestronglyMeasurable.comp_fst))) (ae_of_all _ fun p => ?_)
      rw [norm_mul (F _), norm_mul ((stdCutoff d R _) ^ 2), Real.norm_of_nonneg (hF_nonneg _),
        Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (stdMoll_nonneg (hεp n) p.1)]
      by_cases hu : p.2 ∈ ball (0 : Ed d) (2 * R + 1)
      · rw [indicator_of_mem hu, mul_one]
        have hχ1 : (stdCutoff d R (p.2 + p.1)) ^ 2 ≤ 1 := by
          nlinarith [stdCutoff_nonneg R (p.2 + p.1), stdCutoff_le_one R (p.2 + p.1)]
        have h1 : F p.2 * ((stdCutoff d R (p.2 + p.1)) ^ 2 * stdMoll d (ε n) p.1) ≤
            F p.2 * (1 * stdMoll d (ε n) p.1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hχ1 (stdMoll_nonneg (hεp n) p.1)) (hF_nonneg _)
        nlinarith [hF_le p.2, stdMoll_nonneg (hεp n) p.1]
      · rw [indicator_of_notMem hu, mul_zero]
        by_cases hz : ‖p.1‖ < ε n
        · have hge : 2 * R ≤ ‖p.2 + p.1‖ := by
            have h1 : 2 * R + 1 ≤ ‖p.2‖ := by simpa [mem_ball, dist_zero_right] using hu
            have h2 : ‖p.2‖ ≤ ‖p.2 + p.1‖ + ‖p.1‖ := by
              calc ‖p.2‖ = ‖(p.2 + p.1) - p.1‖ := by congr 1; abel
                _ ≤ ‖p.2 + p.1‖ + ‖p.1‖ := norm_sub_le _ _
            linarith [hεle1 n]
          simp [stdCutoff_zero hR hge]
        · simp [stdMoll_zero (hεp n) (not_lt.mp hz)]
    rw [integral_integral_swap hint_q]
  change Tendsto (fun n : ℕ => ∫ x : Ed d, (stdCutoff d R x) ^ 2 * mollify F (ε n) x) atTop _
  simp_rw [hrew]
  rw [show ∫ x : Ed d, (stdCutoff d R x) ^ 2 * F x = ∫ u : Ed d, F u * (stdCutoff d R u) ^ 2 from
    integral_congr_ae (ae_of_all _ fun _ => by dsimp only; ring)]
  refine tendsto_integral_of_dominated_convergence
    (indicator (ball (0 : Ed d) (2 * R + 1)) (fun _ : Ed d => M))
    (fun n => hF_meas.mul ((((stdCutoff_contDiff.continuous.comp (continuous_fst.add continuous_snd)).pow 2).mul
      (stdMoll_contDiff.continuous.comp continuous_snd)).measurable.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable))
    ((integrableOn_const (hs := measure_ball_lt_top.ne) (C := M)).integrable_indicator measurableSet_ball)
    (fun n => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ?_)
  · have hint_z : Integrable (fun z : Ed d => (stdCutoff d R (u + z)) ^ 2 * stdMoll d (ε n) z) volume :=
      (stdMoll_integrable (hεp n)).mono'
        ((((stdCutoff_contDiff.continuous.comp (continuous_const.add continuous_id)).pow 2).mul
          stdMoll_contDiff.continuous).aestronglyMeasurable)
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (stdMoll_nonneg (hεp n) z))]
          exact mul_le_of_le_one_left (stdMoll_nonneg (hεp n) z)
            (by nlinarith [stdCutoff_nonneg R (u + z), stdCutoff_le_one R (u + z)]))
    rw [Real.norm_of_nonneg (mul_nonneg (hF_nonneg u)
      (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (stdMoll_nonneg (hεp n) z)))]
    by_cases hu : u ∈ ball (0 : Ed d) (2 * R + 1)
    · rw [indicator_of_mem hu]
      have hle1 : ∫ z : Ed d, (stdCutoff d R (u + z)) ^ 2 * stdMoll d (ε n) z ≤ 1 := by
        calc ∫ z : Ed d, (stdCutoff d R (u + z)) ^ 2 * stdMoll d (ε n) z ≤ ∫ z : Ed d, stdMoll d (ε n) z :=
              integral_mono hint_z (stdMoll_integrable (hεp n)) fun z =>
                mul_le_of_le_one_left (stdMoll_nonneg (hεp n) z)
                  (by nlinarith [stdCutoff_nonneg R (u + z), stdCutoff_le_one R (u + z)])
          _ = 1 := stdMoll_integral_one (hεp n)
      exact (mul_le_of_le_one_right (hF_nonneg u) hle1).trans (hF_le u)
    · rw [indicator_of_notMem hu]
      have hzero : ∀ z : Ed d, (stdCutoff d R (u + z)) ^ 2 * stdMoll d (ε n) z = 0 := fun z => by
        by_cases hz : ‖z‖ < ε n
        · have hge : 2 * R ≤ ‖u + z‖ := by
            have h1 : 2 * R + 1 ≤ ‖u‖ := by simpa [mem_ball, dist_zero_right] using hu
            have h2 : ‖u‖ ≤ ‖u + z‖ + ‖z‖ := by
              calc ‖u‖ = ‖(u + z) - z‖ := by congr 1; abel
                _ ≤ ‖u + z‖ + ‖z‖ := norm_sub_le _ _
            linarith [hεle1 n]
          simp [stdCutoff_zero hR hge]
        · simp [stdMoll_zero (hεp n) (not_lt.mp hz)]
      simp [hzero]
  · refine tendsto_const_nhds.mul ?_
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rcases Metric.continuous_iff.mp (stdCutoff_contDiff (d := d) (R := R) |>.continuous.pow 2) u (δ / 2) (half_pos hδ)
      with ⟨r, hr, hrc⟩
    rcases Filter.eventually_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hr))
      with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hint_z : Integrable (fun z : Ed d => (stdCutoff d R (u + z)) ^ 2 * stdMoll d (ε n) z) volume :=
      (stdMoll_integrable (hεp n)).mono'
        ((((stdCutoff_contDiff.continuous.comp (continuous_const.add continuous_id)).pow 2).mul
          stdMoll_contDiff.continuous).aestronglyMeasurable)
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (stdMoll_nonneg (hεp n) z))]
          exact mul_le_of_le_one_left (stdMoll_nonneg (hεp n) z)
            (by nlinarith [stdCutoff_nonneg R (u + z), stdCutoff_le_one R (u + z)]))
    have hc_int : Integrable (fun z : Ed d => (stdCutoff d R u) ^ 2 * stdMoll d (ε n) z) volume :=
      (stdMoll_integrable (hεp n)).const_mul ((stdCutoff d R u) ^ 2)
    have hsub_eq : (∫ z : Ed d, (stdCutoff d R (u + z)) ^ 2 * stdMoll d (ε n) z) - (stdCutoff d R u) ^ 2 =
        ∫ z : Ed d, ((stdCutoff d R (u + z)) ^ 2 - (stdCutoff d R u) ^ 2) * stdMoll d (ε n) z := by
      calc (∫ z : Ed d, (stdCutoff d R (u + z)) ^ 2 * stdMoll d (ε n) z) - (stdCutoff d R u) ^ 2
          = (∫ z : Ed d, (stdCutoff d R (u + z)) ^ 2 * stdMoll d (ε n) z) -
              ∫ z : Ed d, (stdCutoff d R u) ^ 2 * stdMoll d (ε n) z := by
              rw [integral_const_mul, stdMoll_integral_one (hεp n), mul_one]
        _ = ∫ z : Ed d, ((stdCutoff d R (u + z)) ^ 2 * stdMoll d (ε n) z -
              (stdCutoff d R u) ^ 2 * stdMoll d (ε n) z) := (integral_sub hint_z hc_int).symm
        _ = ∫ z : Ed d, ((stdCutoff d R (u + z)) ^ 2 - (stdCutoff d R u) ^ 2) * stdMoll d (ε n) z :=
              integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)
    have hint_sub : Integrable (fun z : Ed d => ((stdCutoff d R (u + z)) ^ 2 - (stdCutoff d R u) ^ 2) * stdMoll d (ε n) z) volume :=
      (hint_z.sub hc_int).congr (ae_of_all _ fun z => by dsimp only [Pi.sub_apply]; ring)
    rw [hsub_eq, ← Real.norm_eq_abs]
    calc ‖∫ z : Ed d, ((stdCutoff d R (u + z)) ^ 2 - (stdCutoff d R u) ^ 2) * stdMoll d (ε n) z‖
        ≤ ∫ z : Ed d, ‖((stdCutoff d R (u + z)) ^ 2 - (stdCutoff d R u) ^ 2) * stdMoll d (ε n) z‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : Ed d, (δ / 2) * stdMoll d (ε n) z :=
          integral_mono hint_sub.norm ((stdMoll_integrable (hεp n)).const_mul (δ / 2)) fun z => by
            by_cases hz : ‖z‖ < ε n
            · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdMoll_nonneg (hεp n) z)]
              have hdist : dist (u + z) u < r := by simpa [dist_eq_norm] using lt_trans hz (hN n hn)
              have h1 := hrc (u + z) hdist; rw [Real.dist_eq] at h1
              exact mul_le_mul_of_nonneg_right h1.le (stdMoll_nonneg (hεp n) z)
            · simp [stdMoll_zero (hεp n) (not_lt.mp hz)]
      _ = δ / 2 := by rw [integral_const_mul, stdMoll_integral_one (hεp n), mul_one]
      _ < δ := half_lt_self hδ

private lemma contact_moll_energy_ineq {d : ℕ} (hd : 2 ≤ d) {α ρ M R ε Cχ : ℝ} {Lχ : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (hM : 0 < M) (hR : 0 < R) (hε : 0 < ε)
    (hLχ : LipschitzWith Lχ (stdCutoff d 1))
    (hCχ : ∀ x : Ed d, ∫ y : Ed d, (stdCutoff d R x - stdCutoff d R y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + α) ≤ Cχ * R ^ (-α))
    {F : Ed d → ℝ} (hF_meas : AEStronglyMeasurable F volume)
    (hF_nonneg : ∀ x, 0 ≤ F x) (hF_le : ∀ x, F x ≤ M)
    {μ : Measure (Ed d)} [IsLocallyFiniteMeasure μ]
    (h_weak : ∀ φ : Ed d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, F x * fracOp d α φ x = invConst d α * ((∫ y, φ y ∂μ) - ρ * ∫ x, φ x)) :
    ∫ x : Ed d, (stdCutoff d R x) ^ 2 * mollify F ε x ≤
      ρ⁻¹ * (∫ y : Ed d, (∫ z : Ed d, ((stdCutoff d R (y + z)) ^ 2 * mollify F ε (y + z)) * stdMoll d ε z) ∂μ) +
        (M * Cχ / (invConst d α * ρ)) * R ^ (-α) * ∫ x : Ed d, (stdCutoff d (2 * R) x) ^ 2 * mollify F ε x := by
  have hinv_pos : 0 < invConst d α := invConst_pos hd hα0 hα1
  have h2R : 0 < 2 * R := by linarith
  let φ : Ed d → ℝ := fun x => (stdCutoff d R x) ^ 2 * mollify F ε x
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (mollify F ε) := mollify_contDiff hε hF_meas hF_nonneg hF_le
  have hf_bd := mollify_bounds hε hF_meas hF_nonneg hF_le
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := (stdCutoff_contDiff.pow 2).mul hf_cd
  have hφ_supp : HasCompactSupport φ := (stdCutoff_sq_hasCompactSupport hR).mul_right
  have hweak_φ := mollify_weak_eq hd hα0 hα1 hε hF_meas hF_nonneg hF_le h_weak hφ_cd hφ_supp
  have hdir := fracOp_dirichlet_form hd hα0 hα1 (g := mollify F ε) (φ := φ)
    ⟨M, fun y => by rw [abs_of_nonneg (hf_bd y).1]; exact (hf_bd y).2⟩
    (mollify_lipschitz hM hε hF_meas hF_nonneg hF_le) (hφ_cd.of_le (by exact_mod_cast le_top)) hφ_supp
  let U : Ed d × Ed d → ℝ := fun p =>
    (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) *
      ((stdCutoff d (2 * R) p.1) ^ 2 * mollify F ε p.1)
  have hU_int : Integrable U (volume.prod volume) := by
    let wR : Ed d → ℝ := fun u =>
      if ‖u‖ < 1 then (Lχ : ℝ) ^ 2 * R ^ (-2 : ℝ) * ‖u‖ ^ (-((d : ℝ) + α - 2))
      else 4 * ‖u‖ ^ (-((d : ℝ) + α))
    have hwR_int : Integrable wR volume := by
      rw [← integrableOn_univ, ← union_compl_self (ball (0 : Ed d) 1)]
      refine IntegrableOn.union
        (((integrableOn_norm_rpow_ball (d := d) (p := (d : ℝ) + α - 2) (by linarith) zero_lt_one).const_mul
          ((Lχ : ℝ) ^ 2 * R ^ (-2 : ℝ))).congr ?_)
        (((integrableOn_norm_rpow_compl_ball (d := d) (q := (d : ℝ) + α) (by linarith) zero_lt_one).const_mul 4).congr ?_)
      · filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
        simp [wR, (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < 1)]
      · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with u hu
        simp [wR, (by simpa [mem_ball, dist_zero_right] using hu : ¬ ‖u‖ < 1)]
    have hdom_x : Integrable (fun x : Ed d => M * (stdCutoff d (2 * R) x) ^ 2) volume :=
      ((stdCutoff_contDiff.continuous.pow 2).integrable_of_hasCompactSupport
        (stdCutoff_sq_hasCompactSupport h2R)).const_mul M
    have hdom := integrable_prod_mul_sub hdom_x hwR_int
    have hU_meas : AEStronglyMeasurable U (volume.prod volume) :=
      ((((stdCutoff_contDiff.continuous.comp continuous_fst).sub
        (stdCutoff_contDiff.continuous.comp continuous_snd)).pow 2).measurable.div
        ((continuous_fst.sub continuous_snd).norm.measurable.pow_const ((d : ℝ) + α))).aestronglyMeasurable.mul
        (((stdCutoff_contDiff.continuous.pow 2).mul hf_cd.continuous).comp continuous_fst).aestronglyMeasurable
    refine hdom.mono' hU_meas (ae_of_all _ fun p => ?_)
    dsimp only [U]
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      (mul_nonneg (sq_nonneg _) (hf_bd p.1).1))]
    have hkern_le : (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) ≤ wR (p.1 - p.2) := by
      dsimp only [wR]; split_ifs with hlt
      · rcases eq_or_lt_of_le (norm_nonneg (p.1 - p.2)) with h0 | hpos
        · rw [sub_eq_zero.mp (norm_eq_zero.mp h0.symm), sub_self, zero_pow two_ne_zero, zero_div]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg (norm_nonneg _) _)
        · have hlip : |stdCutoff d R p.1 - stdCutoff d R p.2| ≤ (Lχ : ℝ) * R⁻¹ * ‖p.1 - p.2‖ := by
            have h := hLχ.dist_le_mul (R⁻¹ • p.1) (R⁻¹ • p.2)
            rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)] at h
            have h1 : stdCutoff d 1 (R⁻¹ • p.1) = stdCutoff d R p.1 := by simp [stdCutoff]
            have h2 : stdCutoff d 1 (R⁻¹ • p.2) = stdCutoff d R p.2 := by simp [stdCutoff]
            rw [h1, h2] at h; linarith
          have hsq : (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 ≤ (Lχ : ℝ) ^ 2 * R ^ (-2 : ℝ) * ‖p.1 - p.2‖ ^ 2 := by
            have h1 : (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 ≤ ((Lχ : ℝ) * R⁻¹ * ‖p.1 - p.2‖) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
            rw [mul_pow, mul_pow, show (R⁻¹) ^ 2 = R ^ (-2 : ℝ) by rw [Real.rpow_neg hR.le, Real.rpow_two, inv_pow]] at h1
            exact h1
          calc (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α)
              ≤ ((Lχ : ℝ) ^ 2 * R ^ (-2 : ℝ) * ‖p.1 - p.2‖ ^ 2) / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) :=
                div_le_div_of_nonneg_right hsq (Real.rpow_pos_of_pos hpos _).le
            _ = (Lχ : ℝ) ^ 2 * R ^ (-2 : ℝ) * (‖p.1 - p.2‖ ^ (2 : ℝ) / ‖p.1 - p.2‖ ^ ((d : ℝ) + α)) := by
                rw [Real.rpow_two]; ring
            _ = (Lχ : ℝ) ^ 2 * R ^ (-2 : ℝ) * ‖p.1 - p.2‖ ^ (-((d : ℝ) + α - 2)) := by
                rw [← Real.rpow_sub hpos]; congr 2; ring
      · have hpos : 0 < ‖p.1 - p.2‖ := lt_of_lt_of_le zero_lt_one (not_lt.mp hlt)
        have h1 : |stdCutoff d R p.1 - stdCutoff d R p.2| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [stdCutoff_nonneg R p.1, stdCutoff_le_one R p.1,
            stdCutoff_nonneg R p.2, stdCutoff_le_one R p.2]
        have hsq : (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 ≤ 4 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (stdCutoff d R p.1 - stdCutoff d R p.2)]
        calc (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α)
            ≤ 4 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) := div_le_div_of_nonneg_right hsq (Real.rpow_pos_of_pos hpos _).le
          _ = 4 * ‖p.1 - p.2‖ ^ (-((d : ℝ) + α)) := by rw [div_eq_mul_inv, Real.rpow_neg hpos.le]
    have hf_le : (stdCutoff d (2 * R) p.1) ^ 2 * mollify F ε p.1 ≤ M * (stdCutoff d (2 * R) p.1) ^ 2 := by
      rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hf_bd p.1).2 (sq_nonneg _)
    calc (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) *
          ((stdCutoff d (2 * R) p.1) ^ 2 * mollify F ε p.1)
        ≤ wR (p.1 - p.2) * (M * (stdCutoff d (2 * R) p.1) ^ 2) :=
          mul_le_mul hkern_le hf_le (mul_nonneg (sq_nonneg _) (hf_bd p.1).1)
            (le_trans (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) hkern_le)
      _ = M * (stdCutoff d (2 * R) p.1) ^ 2 * wR (p.1 - p.2) := by ring
  have hU_swap_int : Integrable (fun p : Ed d × Ed d =>
      (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) *
        ((stdCutoff d (2 * R) p.2) ^ 2 * mollify F ε p.2)) (volume.prod volume) :=
    hU_int.swap.congr (ae_of_all _ fun p => by
      dsimp only [Function.comp_apply, Prod.swap, U]
      rw [norm_sub_rev, show (stdCutoff d R p.2 - stdCutoff d R p.1) ^ 2 = (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 by ring])
  have hU_swap_eq : ∫ p : Ed d × Ed d,
      (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) *
        ((stdCutoff d (2 * R) p.2) ^ 2 * mollify F ε p.2) ∂(volume.prod volume) =
      ∫ p : Ed d × Ed d, U p ∂(volume.prod volume) := by
    rw [← Measure.measurePreserving_swap.integral_comp (MeasurableEquiv.prodComm).measurableEmbedding U]
    exact integral_congr_ae (ae_of_all _ fun p => by
      dsimp only [U, Prod.swap]
      rw [norm_sub_rev, show (stdCutoff d R p.2 - stdCutoff d R p.1) ^ 2 = (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 by ring])
  have hU_bd : ∫ p : Ed d × Ed d, U p ∂(volume.prod volume) ≤
      Cχ * R ^ (-α) * ∫ x : Ed d, (stdCutoff d (2 * R) x) ^ 2 * mollify F ε x := by
    rw [integral_prod _ hU_int]
    have hrow : ∀ x : Ed d, ∫ y : Ed d, U (x, y) ≤
        Cχ * R ^ (-α) * ((stdCutoff d (2 * R) x) ^ 2 * mollify F ε x) := fun x => by
      dsimp only [U]; rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hCχ x) (mul_nonneg (sq_nonneg _) (hf_bd x).1)
    have hI2R_int : Integrable (fun x : Ed d => (stdCutoff d (2 * R) x) ^ 2 * mollify F ε x) volume :=
      (((stdCutoff_contDiff.continuous.pow 2).mul hf_cd.continuous).integrable_of_hasCompactSupport
        (stdCutoff_sq_hasCompactSupport h2R).mul_right)
    calc ∫ x : Ed d, ∫ y : Ed d, U (x, y)
        ≤ ∫ x : Ed d, Cχ * R ^ (-α) * ((stdCutoff d (2 * R) x) ^ 2 * mollify F ε x) :=
          integral_mono hU_int.integral_prod_left (hI2R_int.const_mul _) hrow
      _ = Cχ * R ^ (-α) * ∫ x : Ed d, (stdCutoff d (2 * R) x) ^ 2 * mollify F ε x := by rw [integral_const_mul]
  have hdir_lb : -(M * Cχ * R ^ (-α) * ∫ x : Ed d, (stdCutoff d (2 * R) x) ^ 2 * mollify F ε x) ≤
      (1 / 2 : ℝ) * ∫ p : Ed d × Ed d,
        (mollify F ε p.1 - mollify F ε p.2) * (φ p.1 - φ p.2) / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) := by
    have hpt : ∀ p : Ed d × Ed d,
        -(M * (U p + (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) *
          ((stdCutoff d (2 * R) p.2) ^ 2 * mollify F ε p.2))) ≤
          (mollify F ε p.1 - mollify F ε p.2) * (φ p.1 - φ p.2) / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) := by
      intro p; dsimp only [U, φ]
      have hnum : -((stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 * (mollify F ε p.1 * mollify F ε p.2)) ≤
          (mollify F ε p.1 - mollify F ε p.2) *
            ((stdCutoff d R p.1) ^ 2 * mollify F ε p.1 - (stdCutoff d R p.2) ^ 2 * mollify F ε p.2) := by
        nlinarith [sq_nonneg (stdCutoff d R p.1 * mollify F ε p.1 - stdCutoff d R p.2 * mollify F ε p.2)]
      have hdiv := div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (norm_nonneg (p.1 - p.2)) ((d : ℝ) + α))
      have hprod_le : (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 * (mollify F ε p.1 * mollify F ε p.2) ≤
          M * ((stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 *
            ((stdCutoff d (2 * R) p.1) ^ 2 * mollify F ε p.1 + (stdCutoff d (2 * R) p.2) ^ 2 * mollify F ε p.2)) := by
        by_cases h1 : ‖p.1‖ ≤ 2 * R
        · have hc1 : stdCutoff d (2 * R) p.1 = 1 := stdCutoff_one h2R h1
          have hle : mollify F ε p.1 * mollify F ε p.2 ≤
              M * ((stdCutoff d (2 * R) p.1) ^ 2 * mollify F ε p.1 + (stdCutoff d (2 * R) p.2) ^ 2 * mollify F ε p.2) := by
            rw [hc1, one_pow, one_mul]
            have hnn2 : 0 ≤ (stdCutoff d (2 * R) p.2) ^ 2 * mollify F ε p.2 := mul_nonneg (sq_nonneg _) (hf_bd p.2).1
            nlinarith [(hf_bd p.1).1, (hf_bd p.2).2, hnn2, hM]
          calc (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 * (mollify F ε p.1 * mollify F ε p.2)
              ≤ (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 *
                  (M * ((stdCutoff d (2 * R) p.1) ^ 2 * mollify F ε p.1 + (stdCutoff d (2 * R) p.2) ^ 2 * mollify F ε p.2)) :=
                mul_le_mul_of_nonneg_left hle (sq_nonneg _)
            _ = _ := by ring
        · by_cases h2 : ‖p.2‖ ≤ 2 * R
          · have hc2 : stdCutoff d (2 * R) p.2 = 1 := stdCutoff_one h2R h2
            have hle : mollify F ε p.1 * mollify F ε p.2 ≤
                M * ((stdCutoff d (2 * R) p.1) ^ 2 * mollify F ε p.1 + (stdCutoff d (2 * R) p.2) ^ 2 * mollify F ε p.2) := by
              rw [hc2, one_pow, one_mul]
              have hnn1 : 0 ≤ (stdCutoff d (2 * R) p.1) ^ 2 * mollify F ε p.1 := mul_nonneg (sq_nonneg _) (hf_bd p.1).1
              nlinarith [(hf_bd p.2).1, (hf_bd p.1).2, hnn1, hM]
            calc (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 * (mollify F ε p.1 * mollify F ε p.2)
                ≤ (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 *
                    (M * ((stdCutoff d (2 * R) p.1) ^ 2 * mollify F ε p.1 + (stdCutoff d (2 * R) p.2) ^ 2 * mollify F ε p.2)) :=
                  mul_le_mul_of_nonneg_left hle (sq_nonneg _)
              _ = _ := by ring
          · simp [stdCutoff_zero hR (not_le.mp h1).le, stdCutoff_zero hR (not_le.mp h2).le]
      have hdiv2 := div_le_div_of_nonneg_right hprod_le (Real.rpow_nonneg (norm_nonneg (p.1 - p.2)) ((d : ℝ) + α))
      calc -(M * ((stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) *
              ((stdCutoff d (2 * R) p.1) ^ 2 * mollify F ε p.1) +
            (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) *
              ((stdCutoff d (2 * R) p.2) ^ 2 * mollify F ε p.2)))
          = -(M * ((stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 *
              ((stdCutoff d (2 * R) p.1) ^ 2 * mollify F ε p.1 + (stdCutoff d (2 * R) p.2) ^ 2 * mollify F ε p.2)) /
              ‖p.1 - p.2‖ ^ ((d : ℝ) + α)) := by ring
        _ ≤ -((stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 * (mollify F ε p.1 * mollify F ε p.2) /
              ‖p.1 - p.2‖ ^ ((d : ℝ) + α)) := neg_le_neg hdiv2
        _ = -((stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 * (mollify F ε p.1 * mollify F ε p.2)) /
              ‖p.1 - p.2‖ ^ ((d : ℝ) + α) := by ring
        _ ≤ (mollify F ε p.1 - mollify F ε p.2) *
              ((stdCutoff d R p.1) ^ 2 * mollify F ε p.1 - (stdCutoff d R p.2) ^ 2 * mollify F ε p.2) /
              ‖p.1 - p.2‖ ^ ((d : ℝ) + α) := hdiv
    have hint_lb : Integrable (fun p : Ed d × Ed d =>
        -(M * (U p + (stdCutoff d R p.1 - stdCutoff d R p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) *
          ((stdCutoff d (2 * R) p.2) ^ 2 * mollify F ε p.2)))) (volume.prod volume) :=
      ((hU_int.add hU_swap_int).const_mul M).neg
    have hmono := integral_mono hint_lb hdir.1 hpt
    rw [integral_neg, integral_const_mul, integral_add hU_int hU_swap_int, hU_swap_eq] at hmono
    have hM_U : M * ∫ p : Ed d × Ed d, U p ∂(volume.prod volume) ≤
        M * Cχ * R ^ (-α) * ∫ x : Ed d, (stdCutoff d (2 * R) x) ^ 2 * mollify F ε x := by
      calc M * ∫ p : Ed d × Ed d, U p ∂(volume.prod volume)
          ≤ M * (Cχ * R ^ (-α) * ∫ x : Ed d, (stdCutoff d (2 * R) x) ^ 2 * mollify F ε x) :=
            mul_le_mul_of_nonneg_left hU_bd hM.le
        _ = M * Cχ * R ^ (-α) * ∫ x : Ed d, (stdCutoff d (2 * R) x) ^ 2 * mollify F ε x := by ring
    have hmono2 : -(2 * (M * ∫ p : Ed d × Ed d, U p ∂(volume.prod volume))) ≤
        ∫ p : Ed d × Ed d, (mollify F ε p.1 - mollify F ε p.2) * (φ p.1 - φ p.2) / ‖p.1 - p.2‖ ^ ((d : ℝ) + α) := by
      calc -(2 * (M * ∫ p : Ed d × Ed d, U p ∂(volume.prod volume)))
          = -(M * ((∫ p : Ed d × Ed d, U p ∂(volume.prod volume)) + ∫ p : Ed d × Ed d, U p ∂(volume.prod volume))) := by ring
        _ ≤ _ := hmono
    linarith
  have hcomb : -(M * Cχ * R ^ (-α) * ∫ x : Ed d, (stdCutoff d (2 * R) x) ^ 2 * mollify F ε x) ≤
      invConst d α * ((∫ y : Ed d, (∫ z : Ed d, φ (y + z) * stdMoll d ε z) ∂μ) -
        ρ * ∫ x : Ed d, (stdCutoff d R x) ^ 2 * mollify F ε x) := by
    rw [← hweak_φ, hdir.2]; exact hdir_lb
  have hpos_ir : 0 < invConst d α * ρ := mul_pos hinv_pos hρ
  have hdiv := (le_div_iff₀' hpos_ir).mpr (by linarith : invConst d α * ρ *
      ∫ x : Ed d, (stdCutoff d R x) ^ 2 * mollify F ε x ≤
    invConst d α * (∫ y : Ed d, (∫ z : Ed d, φ (y + z) * stdMoll d ε z) ∂μ) +
      M * Cχ * R ^ (-α) * ∫ x : Ed d, (stdCutoff d (2 * R) x) ^ 2 * mollify F ε x)
  calc ∫ x : Ed d, (stdCutoff d R x) ^ 2 * mollify F ε x
      ≤ (invConst d α * (∫ y : Ed d, (∫ z : Ed d, φ (y + z) * stdMoll d ε z) ∂μ) +
          M * Cχ * R ^ (-α) * ∫ x : Ed d, (stdCutoff d (2 * R) x) ^ 2 * mollify F ε x) /
        (invConst d α * ρ) := hdiv
    _ = ρ⁻¹ * (∫ y : Ed d, (∫ z : Ed d, ((stdCutoff d R (y + z)) ^ 2 * mollify F ε (y + z)) * stdMoll d ε z) ∂μ) +
          (M * Cχ / (invConst d α * ρ)) * R ^ (-α) *
            ∫ x : Ed d, (stdCutoff d (2 * R) x) ^ 2 * mollify F ε x := by
        dsimp only [φ]; field_simp [hinv_pos.ne', hρ.ne']

private lemma contact_mu_term_tendsto_zero {d : ℕ} (hd : 2 ≤ d) {M R : ℝ} (hR : 0 < R)
    {F : Ed d → ℝ} (hF_meas : AEStronglyMeasurable F volume)
    (hF_nonneg : ∀ x, 0 ≤ F x) (hF_le : ∀ x, F x ≤ M)
    {μ : Measure (Ed d)} [IsLocallyFiniteMeasure μ]
    (h_contact : ∀ᵐ y ∂μ, Tendsto (fun ε : ℝ =>
      (volume (ball y ε)).toReal⁻¹ * ∫ x in ball y ε, F x) (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto (fun n : ℕ => ∫ y : Ed d, (∫ z : Ed d,
      ((stdCutoff d R (y + z)) ^ 2 * mollify F (1 / ((n : ℝ) + 1)) (y + z)) *
        stdMoll d (1 / ((n : ℝ) + 1)) z) ∂μ) atTop (nhds 0) := by
  have _ : Nontrivial (Ed d) := ed_nontrivial hd
  let ω : ℝ := (volume (ball (0 : Ed d) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  rcases exists_stdMoll_bound d with ⟨Cη, _, hCη⟩
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεp : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hεle1 : ∀ n, ε n ≤ 1 := fun n => by
    dsimp [ε]; exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hμ_ball_lt : μ (ball (0 : Ed d) (2 * R + 1)) < ⊤ :=
    lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall (0 : Ed d) (2 * R + 1)).measure_lt_top
  rw [show (0 : ℝ) = ∫ _ : Ed d, (0 : ℝ) ∂μ by simp]
  refine tendsto_integral_of_dominated_convergence
    (indicator (ball (0 : Ed d) (2 * R + 1)) (fun _ : Ed d => M)) (fun n => ?_)
    ((integrableOn_const (hs := hμ_ball_lt.ne) (C := M)).integrable_indicator measurableSet_ball)
    (fun n => ae_of_all _ fun y => ?_) ?_
  · have hf_cont := (mollify_contDiff (hεp n) hF_meas hF_nonneg hF_le).continuous
    exact ((((stdCutoff_contDiff.continuous.comp (continuous_fst.add continuous_snd)).pow 2).mul
      (hf_cont.comp (continuous_fst.add continuous_snd))).mul
      (stdMoll_contDiff.continuous.comp continuous_snd)).measurable.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
  · have hf_bd := mollify_bounds (hεp n) hF_meas hF_nonneg hF_le
    have hf_cont := (mollify_contDiff (hεp n) hF_meas hF_nonneg hF_le).continuous
    have hint_z : Integrable (fun z : Ed d =>
        ((stdCutoff d R (y + z)) ^ 2 * mollify F (ε n) (y + z)) * stdMoll d (ε n) z) volume :=
      ((stdMoll_integrable (hεp n)).const_mul M).mono'
        ((((stdCutoff_contDiff.continuous.comp (continuous_const.add continuous_id)).pow 2).mul
          (hf_cont.comp (continuous_const.add continuous_id))).mul stdMoll_contDiff.continuous).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hf_bd _).1) (stdMoll_nonneg (hεp n) z))]
          have h1 : (stdCutoff d R (y + z)) ^ 2 * mollify F (ε n) (y + z) ≤ M :=
            (mul_le_of_le_one_left (hf_bd _).1
              (by nlinarith [stdCutoff_nonneg R (y + z), stdCutoff_le_one R (y + z)])).trans (hf_bd _).2
          exact mul_le_mul_of_nonneg_right h1 (stdMoll_nonneg (hεp n) z))
    rw [Real.norm_of_nonneg (integral_nonneg fun z =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (hf_bd _).1) (stdMoll_nonneg (hεp n) z))]
    by_cases hy : y ∈ ball (0 : Ed d) (2 * R + 1)
    · rw [indicator_of_mem hy]
      calc ∫ z : Ed d, ((stdCutoff d R (y + z)) ^ 2 * mollify F (ε n) (y + z)) * stdMoll d (ε n) z
          ≤ ∫ z : Ed d, M * stdMoll d (ε n) z := integral_mono hint_z ((stdMoll_integrable (hεp n)).const_mul M) fun z => by
            have h1 : (stdCutoff d R (y + z)) ^ 2 * mollify F (ε n) (y + z) ≤ M :=
              (mul_le_of_le_one_left (hf_bd _).1
                (by nlinarith [stdCutoff_nonneg R (y + z), stdCutoff_le_one R (y + z)])).trans (hf_bd _).2
            exact mul_le_mul_of_nonneg_right h1 (stdMoll_nonneg (hεp n) z)
        _ = M := by rw [integral_const_mul, stdMoll_integral_one (hεp n), mul_one]
    · rw [indicator_of_notMem hy]
      have hzero : ∀ z : Ed d, ((stdCutoff d R (y + z)) ^ 2 * mollify F (ε n) (y + z)) * stdMoll d (ε n) z = 0 := fun z => by
        by_cases hz : ‖z‖ < ε n
        · have hge : 2 * R ≤ ‖y + z‖ := by
            have h1 : 2 * R + 1 ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy
            have h2 : ‖y‖ ≤ ‖y + z‖ + ‖z‖ := by
              calc ‖y‖ = ‖(y + z) - z‖ := by congr 1; abel
                _ ≤ ‖y + z‖ + ‖z‖ := norm_sub_le _ _
            linarith [hεle1 n]
          simp [stdCutoff_zero hR hge]
        · simp [stdMoll_zero (hεp n) (not_lt.mp hz)]
      simp [hzero]
  · filter_upwards [h_contact] with y hy
    have h2ε_tend : Tendsto (fun n : ℕ => 2 * ε n) atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
        (Eventually.of_forall fun n => show 0 < 2 * ε n by dsimp [ε]; positivity)
    have havg_tend : Tendsto (fun n : ℕ =>
        (Cη * (2 : ℝ) ^ d * ω) * ((volume (ball y (2 * ε n))).toReal⁻¹ * ∫ x in ball y (2 * ε n), F x))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (hy.comp h2ε_tend)
    refine squeeze_zero (fun n => integral_nonneg fun z =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (mollify_bounds (hεp n) hF_meas hF_nonneg hF_le _).1)
        (stdMoll_nonneg (hεp n) z)) (fun n => ?_) havg_tend
    have hf_bd := mollify_bounds (hεp n) hF_meas hF_nonneg hF_le
    have hf_cont := (mollify_contDiff (hεp n) hF_meas hF_nonneg hF_le).continuous
    have hvol_eq : (volume (ball y (2 * ε n))).toReal = (2 : ℝ) ^ d * (ε n) ^ d * ω := by
      rw [Measure.addHaar_ball volume y (by dsimp [ε]; positivity : (0 : ℝ) ≤ 2 * ε n), finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by positivity) _), mul_pow]
    let Aavg : ℝ := (Cη * (2 : ℝ) ^ d * ω) * ((volume (ball y (2 * ε n))).toReal⁻¹ * ∫ x in ball y (2 * ε n), F x)
    have hf_ball : ∀ z : Ed d, ‖z‖ < ε n → mollify F (ε n) (y + z) ≤ Aavg := by
      intro z hz
      have hint_x : Integrable (fun x : Ed d => F x * stdMoll d (ε n) (y + z - x)) volume :=
        (((stdMoll_integrable (hεp n)).comp_sub_left (y + z)).const_mul M).mono'
          (hF_meas.mul (stdMoll_contDiff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (hF_nonneg x) (stdMoll_nonneg (hεp n) _))]
            exact mul_le_mul_of_nonneg_right (hF_le x) (stdMoll_nonneg (hεp n) _))
      have hF_ball_int : IntegrableOn F (ball y (2 * ε n)) volume :=
        (integrableOn_const (hs := measure_ball_lt_top.ne) (C := M)).mono' hF_meas.restrict
          (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hF_nonneg x)]; exact hF_le x)
      have hdom_ball : Integrable (indicator (ball y (2 * ε n)) (fun x => F x * (Cη * (ε n) ^ (-(d : ℝ))))) volume :=
        IntegrableOn.integrable_indicator (hF_ball_int.mul_const (Cη * (ε n) ^ (-(d : ℝ)))) measurableSet_ball
      rw [mollify_eq_sub]
      calc ∫ x : Ed d, F x * stdMoll d (ε n) (y + z - x)
          ≤ ∫ x : Ed d, indicator (ball y (2 * ε n)) (fun x => F x * (Cη * (ε n) ^ (-(d : ℝ)))) x :=
            integral_mono hint_x hdom_ball fun x => by
              by_cases hx : x ∈ ball y (2 * ε n)
              · rw [indicator_of_mem hx]
                exact mul_le_mul_of_nonneg_left (hCη (hεp n) _) (hF_nonneg x)
              · rw [indicator_of_notMem hx]
                have hx_ge : 2 * ε n ≤ ‖x - y‖ := by simpa [mem_ball, dist_eq_norm] using hx
                have hge : ε n ≤ ‖y + z - x‖ := by
                  have htri : ‖x - y‖ ≤ ‖y + z - x‖ + ‖z‖ := by
                    calc ‖x - y‖ = ‖z - (y + z - x)‖ := by congr 1; abel
                      _ ≤ ‖z‖ + ‖y + z - x‖ := norm_sub_le _ _
                      _ = ‖y + z - x‖ + ‖z‖ := add_comm _ _
                  linarith
                rw [stdMoll_zero (hεp n) hge, mul_zero]
        _ = (Cη * (ε n) ^ (-(d : ℝ))) * ∫ x in ball y (2 * ε n), F x := by
            rw [integral_indicator measurableSet_ball, integral_mul_const, mul_comm]
        _ = Aavg := by
            dsimp only [Aavg]; rw [hvol_eq, Real.rpow_neg (hεp n).le, Real.rpow_natCast]
            have hne2 : (2 : ℝ) ^ d ≠ 0 := (pow_pos (zero_lt_two : (0 : ℝ) < 2) d).ne'
            have hneε : (ε n) ^ d ≠ 0 := (pow_pos (hεp n) d).ne'
            field_simp [hne2, hneε, hω_pos.ne']
    have hint_z : Integrable (fun z : Ed d =>
        ((stdCutoff d R (y + z)) ^ 2 * mollify F (ε n) (y + z)) * stdMoll d (ε n) z) volume :=
      ((stdMoll_integrable (hεp n)).const_mul M).mono'
        ((((stdCutoff_contDiff.continuous.comp (continuous_const.add continuous_id)).pow 2).mul
          (hf_cont.comp (continuous_const.add continuous_id))).mul stdMoll_contDiff.continuous).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hf_bd _).1) (stdMoll_nonneg (hεp n) z))]
          have h1 : (stdCutoff d R (y + z)) ^ 2 * mollify F (ε n) (y + z) ≤ M :=
            (mul_le_of_le_one_left (hf_bd _).1
              (by nlinarith [stdCutoff_nonneg R (y + z), stdCutoff_le_one R (y + z)])).trans (hf_bd _).2
          exact mul_le_mul_of_nonneg_right h1 (stdMoll_nonneg (hεp n) z))
    calc ∫ z : Ed d, ((stdCutoff d R (y + z)) ^ 2 * mollify F (ε n) (y + z)) * stdMoll d (ε n) z
        ≤ ∫ z : Ed d, Aavg * stdMoll d (ε n) z := integral_mono hint_z ((stdMoll_integrable (hεp n)).const_mul Aavg) fun z => by
          by_cases hz : ‖z‖ < ε n
          · refine mul_le_mul_of_nonneg_right ?_ (stdMoll_nonneg (hεp n) z)
            exact (mul_le_of_le_one_left (hf_bd _).1
              (by nlinarith [stdCutoff_nonneg R (y + z), stdCutoff_le_one R (y + z)])).trans (hf_ball z hz)
          · simp [stdMoll_zero (hεp n) (not_lt.mp hz)]
      _ = Aavg := by rw [integral_const_mul, stdMoll_integral_one (hεp n), mul_one]

private lemma smooth_eq_implies_measure_eq {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {μ : Measure (Ed d)} [IsLocallyFiniteMeasure μ]
    (hμ_smooth : ∀ φ : Ed d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ y : Ed d, φ y ∂μ = ρ * ∫ x : Ed d, φ x) :
    μ = ENNReal.ofReal ρ • volume := by
  have : IsFiniteMeasureOnCompacts (ENNReal.ofReal ρ • (volume : Measure (Ed d))) :=
    ⟨fun K hK => by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top]⟩
  refine Measure.ext_of_integral_eq_on_compactlySupported fun ψ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal hρ.le, smul_eq_mul]
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεp : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hεle1 : ∀ n, ε n ≤ 1 := fun n => by
    dsimp [ε]; exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rcases ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport with ⟨Mψ₀, hMψ₀⟩
  let Mψ : ℝ := max Mψ₀ 1
  have hMψ : ∀ x : Ed d, |ψ x| ≤ Mψ := fun x => (Real.norm_eq_abs _ ▸ hMψ₀ x).trans (le_max_left _ _)
  rcases ψ.hasCompactSupport.isBounded.subset_ball (0 : Ed d) with ⟨Rψ₀, hRψ₀⟩
  let Rψ : ℝ := max Rψ₀ 1
  have hψ_tsupp : tsupport ψ ⊆ ball (0 : Ed d) Rψ := hRψ₀.trans (ball_subset_ball (le_max_left _ _))
  let ψn : ℕ → Ed d → ℝ := fun n => convolution (stdMoll d (ε n)) ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hψn_eq : ∀ n x, ψn n x = ∫ z : Ed d, ψ (x - z) * stdMoll d (ε n) z := fun n x => by
    dsimp [ψn]; rw [convolution_def]; exact integral_congr_ae (ae_of_all _ fun z => by simp [mul_comm])
  have hψn_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψn n) ∧ HasCompactSupport (ψn n) := fun n =>
    ⟨(stdMoll_hasCompactSupport (hεp n)).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) stdMoll_contDiff
      ψ.continuous.locallyIntegrable,
      (stdMoll_hasCompactSupport (hεp n)).convolution (ContinuousLinearMap.lsmul ℝ ℝ) ψ.hasCompactSupport⟩
  have hψn_bd : ∀ n x, ‖ψn n x‖ ≤ indicator (ball (0 : Ed d) (Rψ + 1)) (fun _ : Ed d => Mψ) x := by
    intro n x; rw [hψn_eq n x]
    have hint_z : Integrable (fun z : Ed d => ψ (x - z) * stdMoll d (ε n) z) volume :=
      ((stdMoll_integrable (hεp n)).const_mul Mψ).mono'
        ((ψ.continuous.comp (continuous_const.sub continuous_id)).mul stdMoll_contDiff.continuous).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdMoll_nonneg (hεp n) z)]
          exact mul_le_mul_of_nonneg_right (hMψ _) (stdMoll_nonneg (hεp n) z))
    by_cases hx : x ∈ ball (0 : Ed d) (Rψ + 1)
    · rw [indicator_of_mem hx]
      calc ‖∫ z : Ed d, ψ (x - z) * stdMoll d (ε n) z‖
          ≤ ∫ z : Ed d, ‖ψ (x - z) * stdMoll d (ε n) z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z : Ed d, Mψ * stdMoll d (ε n) z := integral_mono hint_z.norm ((stdMoll_integrable (hεp n)).const_mul Mψ) fun z => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdMoll_nonneg (hεp n) z)]
            exact mul_le_mul_of_nonneg_right (hMψ _) (stdMoll_nonneg (hεp n) z)
        _ = Mψ := by rw [integral_const_mul, stdMoll_integral_one (hεp n), mul_one]
    · rw [indicator_of_notMem hx]
      have hzero : ∀ z : Ed d, ψ (x - z) * stdMoll d (ε n) z = 0 := fun z => by
        by_cases hz : ‖z‖ < ε n
        · have hnot : x - z ∉ ball (0 : Ed d) Rψ := by
            intro hmem
            have h1 : ‖x - z‖ < Rψ := by simpa [mem_ball, dist_zero_right] using hmem
            have h2 : Rψ + 1 ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right] using hx
            have h3 : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
              calc ‖x‖ = ‖(x - z) + z‖ := by congr 1; abel
                _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
            linarith [hεle1 n]
          have hψ0 : ψ (x - z) = 0 := by by_contra hne; exact hnot (hψ_tsupp (subset_tsupport ψ hne))
          simp [hψ0]
        · simp [stdMoll_zero (hεp n) (not_lt.mp hz)]
      simp [hzero]
  have hψn_tend : ∀ x : Ed d, Tendsto (fun n : ℕ => ψn n x) atTop (nhds (ψ x)) := by
    intro x; rw [Metric.tendsto_atTop]; intro δ hδ
    rcases Metric.continuous_iff.mp ψ.continuous x (δ / 2) (half_pos hδ) with ⟨r, hr, hrc⟩
    rcases Filter.eventually_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hr))
      with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, hψn_eq n x]
    have hint_z : Integrable (fun z : Ed d => ψ (x - z) * stdMoll d (ε n) z) volume :=
      ((stdMoll_integrable (hεp n)).const_mul Mψ).mono'
        ((ψ.continuous.comp (continuous_const.sub continuous_id)).mul stdMoll_contDiff.continuous).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdMoll_nonneg (hεp n) z)]
          exact mul_le_mul_of_nonneg_right (hMψ _) (stdMoll_nonneg (hεp n) z))
    have hc_int : Integrable (fun z : Ed d => ψ x * stdMoll d (ε n) z) volume :=
      (stdMoll_integrable (hεp n)).const_mul (ψ x)
    have hsub_eq : (∫ z : Ed d, ψ (x - z) * stdMoll d (ε n) z) - ψ x =
        ∫ z : Ed d, (ψ (x - z) - ψ x) * stdMoll d (ε n) z := by
      calc (∫ z : Ed d, ψ (x - z) * stdMoll d (ε n) z) - ψ x
          = (∫ z : Ed d, ψ (x - z) * stdMoll d (ε n) z) - ∫ z : Ed d, ψ x * stdMoll d (ε n) z := by
              rw [integral_const_mul, stdMoll_integral_one (hεp n), mul_one]
        _ = ∫ z : Ed d, (ψ (x - z) * stdMoll d (ε n) z - ψ x * stdMoll d (ε n) z) := (integral_sub hint_z hc_int).symm
        _ = ∫ z : Ed d, (ψ (x - z) - ψ x) * stdMoll d (ε n) z :=
              integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)
    have hint_sub : Integrable (fun z : Ed d => (ψ (x - z) - ψ x) * stdMoll d (ε n) z) volume :=
      (hint_z.sub hc_int).congr (ae_of_all _ fun z => by dsimp only [Pi.sub_apply]; ring)
    rw [hsub_eq, ← Real.norm_eq_abs]
    calc ‖∫ z : Ed d, (ψ (x - z) - ψ x) * stdMoll d (ε n) z‖
        ≤ ∫ z : Ed d, ‖(ψ (x - z) - ψ x) * stdMoll d (ε n) z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : Ed d, (δ / 2) * stdMoll d (ε n) z :=
          integral_mono hint_sub.norm ((stdMoll_integrable (hεp n)).const_mul (δ / 2)) fun z => by
            by_cases hz : ‖z‖ < ε n
            · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdMoll_nonneg (hεp n) z)]
              have hdist : dist (x - z) x < r := by simpa [dist_eq_norm, norm_neg] using lt_trans hz (hN n hn)
              have h1 := hrc (x - z) hdist; rw [Real.dist_eq] at h1
              exact mul_le_mul_of_nonneg_right h1.le (stdMoll_nonneg (hεp n) z)
            · simp [stdMoll_zero (hεp n) (not_lt.mp hz)]
      _ = δ / 2 := by rw [integral_const_mul, stdMoll_integral_one (hεp n), mul_one]
      _ < δ := half_lt_self hδ
  have hμ_ball_lt : μ (ball (0 : Ed d) (Rψ + 1)) < ⊤ :=
    lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall (0 : Ed d) (Rψ + 1)).measure_lt_top
  have ht_μ : Tendsto (fun n : ℕ => ∫ y : Ed d, ψn n y ∂μ) atTop (nhds (∫ y : Ed d, ψ y ∂μ)) :=
    tendsto_integral_of_dominated_convergence (indicator (ball (0 : Ed d) (Rψ + 1)) (fun _ => Mψ))
      (fun n => (hψn_smooth n).1.continuous.aestronglyMeasurable)
      ((integrableOn_const (hs := hμ_ball_lt.ne) (C := Mψ)).integrable_indicator measurableSet_ball)
      (fun n => ae_of_all _ fun y => hψn_bd n y) (ae_of_all _ fun y => hψn_tend y)
  have ht_vol : Tendsto (fun n : ℕ => ρ * ∫ x : Ed d, ψn n x) atTop (nhds (ρ * ∫ x : Ed d, ψ x)) :=
    tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
      (indicator (ball (0 : Ed d) (Rψ + 1)) (fun _ => Mψ))
      (fun n => (hψn_smooth n).1.continuous.aestronglyMeasurable)
      ((integrableOn_const (hs := measure_ball_lt_top.ne) (C := Mψ)).integrable_indicator measurableSet_ball)
      (fun n => ae_of_all _ fun x => hψn_bd n x) (ae_of_all _ fun x => hψn_tend x))
  have heq_n : (fun n : ℕ => ∫ y : Ed d, ψn n y ∂μ) = fun n : ℕ => ρ * ∫ x : Ed d, ψn n x :=
    funext fun n => hμ_smooth (ψn n) (hψn_smooth n).1 (hψn_smooth n).2
  rw [heq_n] at ht_μ
  exact tendsto_nhds_unique ht_μ ht_vol

/-- Real-space contact rigidity theorem for the fractional operator `L_α` (`α ∈ (0, 1)`). -/
theorem fracOp_contact_rigidity {d : ℕ} (hd : 2 ≤ d) {α ρ M : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (hM : 0 < M)
    {F : Ed d → ℝ} (hF_meas : AEStronglyMeasurable F volume)
    (hF_nonneg : ∀ x, 0 ≤ F x) (hF_le : ∀ x, F x ≤ M)
    {μ : Measure (Ed d)} [IsLocallyFiniteMeasure μ]
    (h_weak : ∀ φ : Ed d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, F x * fracOp d α φ x = invConst d α * ((∫ y, φ y ∂μ) - ρ * ∫ x, φ x))
    (h_contact : ∀ᵐ y ∂μ, Tendsto (fun ε : ℝ =>
      (volume (ball y ε)).toReal⁻¹ * ∫ x in ball y ε, F x) (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    F =ᵐ[volume] 0 ∧ μ = ENNReal.ofReal ρ • volume := by
  have _ : Nontrivial (Ed d) := ed_nontrivial hd
  have hinv_pos : 0 < invConst d α := invConst_pos hd hα0 hα1
  let ω : ℝ := (volume (ball (0 : Ed d) 1)).toReal
  rcases stdCutoff_ener_bound (d := d) hα0 hα1 with ⟨Lχ, Cχ, hCχ_nn, hLχ, hCχ⟩
  let K : ℝ := M * Cχ / (invConst d α * ρ)
  have hK_nn : 0 ≤ K := div_nonneg (mul_nonneg hM.le hCχ_nn) (mul_pos hinv_pos hρ).le
  let I : ℝ → ℝ := fun R => ∫ x : Ed d, (stdCutoff d R x) ^ 2 * F x
  have hI_ineq : ∀ R : ℝ, 0 < R → I R ≤ K * R ^ (-α) * I (2 * R) := by
    intro R hR
    have h2R : 0 < 2 * R := by linarith
    have hlhs_t := stdCutoff_moll_tendsto hR hF_meas hF_nonneg hF_le
    have hh_t := contact_mu_term_tendsto_zero hd hR hF_meas hF_nonneg hF_le h_contact
    have hrhs_t : Tendsto (fun n : ℕ =>
        ρ⁻¹ * (∫ y : Ed d, (∫ z : Ed d,
          ((stdCutoff d R (y + z)) ^ 2 * mollify F (1 / ((n : ℝ) + 1)) (y + z)) *
            stdMoll d (1 / ((n : ℝ) + 1)) z) ∂μ) +
        K * R ^ (-α) * ∫ x : Ed d, (stdCutoff d (2 * R) x) ^ 2 * mollify F (1 / ((n : ℝ) + 1)) x)
        atTop (nhds (K * R ^ (-α) * I (2 * R))) := by
      simpa using (tendsto_const_nhds.mul hh_t).add
        (tendsto_const_nhds.mul (stdCutoff_moll_tendsto h2R hF_meas hF_nonneg hF_le))
    exact le_of_tendsto_of_tendsto hlhs_t hrhs_t (Eventually.of_forall fun n =>
      contact_moll_energy_ineq hd hα0 hα1 hρ hM hR (by positivity) hLχ (hCχ R hR)
        hF_meas hF_nonneg hF_le h_weak)
  let R₀ : ℝ := max 1 (((2 : ℝ) ^ (d + 1) * (K + 1)) ^ (α⁻¹))
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKR_le : ∀ R : ℝ, R₀ ≤ R → K * R ^ (-α) ≤ 2⁻¹ * ((2 : ℝ) ^ d)⁻¹ := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le hR₀_pos hR
    have hbase_pos : 0 < (2 : ℝ) ^ (d + 1) * (K + 1) := by positivity
    have hRα : (2 : ℝ) ^ (d + 1) * (K + 1) ≤ R ^ α := by
      calc (2 : ℝ) ^ (d + 1) * (K + 1) = (((2 : ℝ) ^ (d + 1) * (K + 1)) ^ (α⁻¹)) ^ α := by
            rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
        _ ≤ R ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) ((le_max_right _ _).trans hR) hα0.le
    rw [Real.rpow_neg hRpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hRpos _)]
    have h2pow : (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d := by rw [pow_succ]; ring
    have hprod : 2⁻¹ * ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ (d + 1) * (K + 1)) = K + 1 := by
      rw [h2pow]; field_simp [(pow_pos (zero_lt_two : (0 : ℝ) < 2) d).ne']
    have hle := mul_le_mul_of_nonneg_left hRα (by positivity : (0 : ℝ) ≤ 2⁻¹ * ((2 : ℝ) ^ d)⁻¹)
    linarith
  have hI_iter : ∀ k : ℕ, ∀ R : ℝ, R₀ ≤ R →
      I R ≤ (2⁻¹ * ((2 : ℝ) ^ d)⁻¹) ^ k * I ((2 : ℝ) ^ k * R) := by
    intro k; induction k with
    | zero => intro R _; simp
    | succ k ih =>
      intro R hR
      have hRpos : 0 < R := lt_of_lt_of_le hR₀_pos hR
      have hI2R_nn : 0 ≤ I (2 * R) := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hF_nonneg x)
      calc I R ≤ K * R ^ (-α) * I (2 * R) := hI_ineq R hRpos
        _ ≤ (2⁻¹ * ((2 : ℝ) ^ d)⁻¹) * I (2 * R) := mul_le_mul_of_nonneg_right (hKR_le R hR) hI2R_nn
        _ ≤ (2⁻¹ * ((2 : ℝ) ^ d)⁻¹) * ((2⁻¹ * ((2 : ℝ) ^ d)⁻¹) ^ k * I ((2 : ℝ) ^ k * (2 * R))) :=
            mul_le_mul_of_nonneg_left (ih (2 * R) (by linarith)) (by positivity)
        _ = (2⁻¹ * ((2 : ℝ) ^ d)⁻¹) ^ (k + 1) * I ((2 : ℝ) ^ (k + 1) * R) := by
            rw [pow_succ', pow_succ']; ring_nf
  have hI_ub : ∀ T : ℝ, 0 < T → I T ≤ M * (2 * T) ^ d * ω := by
    intro T hT
    have hint_I : Integrable (fun x : Ed d => (stdCutoff d T x) ^ 2 * F x) volume :=
      (((stdCutoff_contDiff.continuous.pow 2).integrable_of_hasCompactSupport
        (stdCutoff_sq_hasCompactSupport hT)).const_mul M).mono'
        ((stdCutoff_contDiff.continuous.pow 2).aestronglyMeasurable.mul hF_meas)
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hF_nonneg x)), mul_comm M]
          exact mul_le_mul_of_nonneg_left (hF_le x) (sq_nonneg _))
    have hdom : Integrable (indicator (ball (0 : Ed d) (2 * T)) (fun _ : Ed d => M)) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne) (C := M)).integrable_indicator measurableSet_ball
    calc I T ≤ ∫ x : Ed d, indicator (ball (0 : Ed d) (2 * T)) (fun _ : Ed d => M) x :=
          integral_mono hint_I hdom fun x => by
            by_cases hx : x ∈ ball (0 : Ed d) (2 * T)
            · rw [indicator_of_mem hx]
              exact (mul_le_of_le_one_left (hF_nonneg x)
                (by nlinarith [stdCutoff_nonneg T x, stdCutoff_le_one T x])).trans (hF_le x)
            · rw [indicator_of_notMem hx]
              have hge : 2 * T ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right] using hx
              simp [stdCutoff_zero hT hge]
      _ = M * (2 * T) ^ d * ω := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, Measure.real,
            Measure.addHaar_ball volume 0 (by linarith : (0 : ℝ) ≤ 2 * T), finrank_euclideanSpace_fin,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]; ring
  have hI_zero : ∀ R : ℝ, R₀ ≤ R → I R = 0 := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le hR₀_pos hR
    refine le_antisymm ?_ (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hF_nonneg x))
    have htend : Tendsto (fun k : ℕ => (2⁻¹ : ℝ) ^ k * (M * (2 * R) ^ d * ω)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).mul_const _
    refine ge_of_tendsto htend (Eventually.of_forall fun k => ?_)
    have hTpos : 0 < (2 : ℝ) ^ k * R := by positivity
    calc I R ≤ (2⁻¹ * ((2 : ℝ) ^ d)⁻¹) ^ k * I ((2 : ℝ) ^ k * R) := hI_iter k R hR
      _ ≤ (2⁻¹ * ((2 : ℝ) ^ d)⁻¹) ^ k * (M * (2 * ((2 : ℝ) ^ k * R)) ^ d * ω) :=
          mul_le_mul_of_nonneg_left (hI_ub _ hTpos) (by positivity)
      _ = (2⁻¹ : ℝ) ^ k * (M * (2 * R) ^ d * ω) := by
          rw [mul_pow, show 2 * ((2 : ℝ) ^ k * R) = (2 : ℝ) ^ k * (2 * R) by ring,
            mul_pow, ← pow_mul, mul_comm k d, pow_mul, inv_pow ((2 : ℝ) ^ d) k]
          have hne : ((2 : ℝ) ^ d) ^ k ≠ 0 := (pow_pos (pow_pos (zero_lt_two : (0 : ℝ) < 2) d) k).ne'
          calc (2⁻¹ : ℝ) ^ k * (((2 : ℝ) ^ d) ^ k)⁻¹ * (M * (((2 : ℝ) ^ d) ^ k * (2 * R) ^ d) * ω)
              = (2⁻¹ : ℝ) ^ k * ((((2 : ℝ) ^ d) ^ k)⁻¹ * ((2 : ℝ) ^ d) ^ k) * (M * (2 * R) ^ d * ω) := by ring
            _ = (2⁻¹ : ℝ) ^ k * (M * (2 * R) ^ d * ω) := by rw [inv_mul_cancel₀ hne, mul_one]
  have hF_zero : F =ᵐ[volume] 0 := by
    have hnull_n : ∀ n : ℕ, volume {x : Ed d | x ∈ ball (0 : Ed d) (R₀ + (n : ℝ)) ∧ F x ≠ 0} = 0 := by
      intro n
      let Rn : ℝ := R₀ + (n : ℝ)
      have hRn : R₀ ≤ Rn := by dsimp [Rn]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hRn_pos : 0 < Rn := lt_of_lt_of_le hR₀_pos hRn
      have hF_int_n : IntegrableOn F (ball (0 : Ed d) Rn) volume :=
        (integrableOn_const (hs := measure_ball_lt_top.ne) (C := M)).mono' hF_meas.restrict
          (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hF_nonneg x)]; exact hF_le x)
      have hI_int_n : Integrable (fun x : Ed d => (stdCutoff d Rn x) ^ 2 * F x) volume :=
        (((stdCutoff_contDiff.continuous.pow 2).integrable_of_hasCompactSupport
          (stdCutoff_sq_hasCompactSupport hRn_pos)).const_mul M).mono'
          ((stdCutoff_contDiff.continuous.pow 2).aestronglyMeasurable.mul hF_meas)
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hF_nonneg x)), mul_comm M]
            exact mul_le_mul_of_nonneg_left (hF_le x) (sq_nonneg _))
      have hint_zero : ∫ x in ball (0 : Ed d) Rn, F x = 0 := by
        refine le_antisymm ?_ (setIntegral_nonneg measurableSet_ball fun x _ => hF_nonneg x)
        calc ∫ x in ball (0 : Ed d) Rn, F x
            = ∫ x : Ed d, indicator (ball (0 : Ed d) Rn) F x := (integral_indicator measurableSet_ball).symm
          _ ≤ ∫ x : Ed d, (stdCutoff d Rn x) ^ 2 * F x :=
              integral_mono (hF_int_n.integrable_indicator measurableSet_ball) hI_int_n fun x => by
                by_cases hx : x ∈ ball (0 : Ed d) Rn
                · rw [indicator_of_mem hx, stdCutoff_one hRn_pos
                    (by simpa [mem_ball, dist_zero_right] using hx : ‖x‖ < Rn).le, one_pow, one_mul]
                · rw [indicator_of_notMem hx]; exact mul_nonneg (sq_nonneg _) (hF_nonneg x)
          _ = 0 := hI_zero Rn hRn
      have hae_n : F =ᵐ[volume.restrict (ball (0 : Ed d) Rn)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => hF_nonneg x) hF_int_n).mp hint_zero
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball] at hae_n
      simpa [ae_iff, not_imp] using hae_n
    rw [Filter.EventuallyEq, ae_iff]
    have hunion : {x : Ed d | ¬ F x = 0} = ⋃ n : ℕ, {x : Ed d | x ∈ ball (0 : Ed d) (R₀ + (n : ℝ)) ∧ F x ≠ 0} := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_ball, dist_zero_right]
      refine ⟨fun hne => ?_, fun ⟨_, _, hne⟩ => hne⟩
      rcases exists_nat_gt ‖x‖ with ⟨n, hn⟩
      exact ⟨n, by linarith, hne⟩
    simp only [Pi.zero_apply]
    rw [hunion]; exact measure_iUnion_null hnull_n
  refine ⟨hF_zero, smooth_eq_implies_measure_eq hρ fun φ hφ_cd hφ_supp => ?_⟩
  have h0 : ∫ x : Ed d, F x * fracOp d α φ x = 0 := by
    have hae : (fun x : Ed d => F x * fracOp d α φ x) =ᵐ[volume] 0 := by
      filter_upwards [hF_zero] with x hx; simp [hx]
    rw [integral_congr_ae hae]; simp
  have hw := h_weak φ hφ_cd hφ_supp
  rw [h0] at hw
  linarith [(mul_eq_zero.mp hw.symm).resolve_left hinv_pos.ne']

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszRigidity

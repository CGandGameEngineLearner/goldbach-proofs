import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Mollify

open MeasureTheory Filter Topology

namespace GeoFreeBdy
namespace Mollify

/-- Smooth compactly supported cutoff `η = 1` on compact `K` and `0` outside open `U ⊇ K`. -/
lemma exists_smooth_cutoff {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : ℂ → ℝ, ContDiff ℝ smTop η ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
      (∀ z ∈ K, η z = 1) ∧ HasCompactSupport η ∧ (∀ z ∉ U, η z = 0) := by
  have hcover : ∀ z ∈ K, ∃ (φ : ContDiffBump z), Metric.closedBall z φ.rOut ⊆ U := by
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z (hKU hz)
    refine ⟨⟨r / 4, r / 2, by linarith, by linarith⟩, ?_⟩
    exact Metric.closedBall_subset_ball (by linarith) |>.trans hball
  choose φ hφ using fun z : K => hcover z.1 z.2
  have hopen_cov : K ⊆ ⋃ z : K, Metric.ball z.1 (φ z).rIn := fun w hw =>
    Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (φ ⟨w, hw⟩).rIn_pos⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun z : K => Metric.ball z.1 (φ z).rIn)
    (fun _ => Metric.isOpen_ball) hopen_cov
  let η : ℂ → ℝ := fun w => 1 - ∏ z ∈ F, (1 - (φ z) w)
  refine ⟨η, ?_, ?_, ?_, ?_, ?_⟩
  · have hprod : ∀ t : Finset K, ContDiff ℝ smTop (fun w => ∏ z ∈ t, (1 - (φ z) w)) := by
      intro t; classical
      induction t using Finset.induction_on with
      | empty => simpa using contDiff_const
      | @insert a s ha ih =>
          have h1 : ContDiff ℝ smTop (fun w => 1 - (φ a) w) :=
            contDiff_const.sub ((φ a).contDiff (n := (⊤ : ℕ∞)))
          simpa only [Finset.prod_insert ha] using h1.mul ih
    exact contDiff_const.sub (hprod F)
  · intro w
    have h1 : ∀ z ∈ F, 0 ≤ 1 - (φ z) w ∧ 1 - (φ z) w ≤ 1 := fun z _ =>
      ⟨by linarith [(φ z).le_one (x := w)], by linarith [(φ z).nonneg (x := w)]⟩
    have hpn : 0 ≤ ∏ z ∈ F, (1 - (φ z) w) := Finset.prod_nonneg fun z hz => (h1 z hz).1
    have hpl : ∀ t : Finset K, (∀ z ∈ t, 0 ≤ 1 - (φ z) w ∧ 1 - (φ z) w ≤ 1) →
        ∏ z ∈ t, (1 - (φ z) w) ≤ 1 := by
      intro t; classical
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
          intro hs; rw [Finset.prod_insert ha]
          have h_a := hs a (Finset.mem_insert_self a s)
          have h_s := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
          nlinarith [Finset.prod_nonneg fun z hz => (hs z (Finset.mem_insert_of_mem hz)).1]
    exact ⟨by dsimp [η]; linarith [hpl F h1], by dsimp [η]; linarith⟩
  · intro w hw
    obtain ⟨z, hzF, hwz⟩ := Set.mem_iUnion₂.mp (hF hw)
    have hφ1 : (φ z) w = 1 := (φ z).one_of_mem_closedBall (Metric.ball_subset_closedBall hwz)
    have hp0 : ∏ z' ∈ F, (1 - (φ z') w) = 0 :=
      Finset.prod_eq_zero hzF (by linarith)
    dsimp [η]; linarith
  · let B : Set ℂ := ⋃ z ∈ F, Metric.closedBall z.1 (φ z).rOut
    have hBc : IsCompact B := F.isCompact_biUnion fun z _ => isCompact_closedBall _ _
    refine HasCompactSupport.of_support_subset_isCompact hBc fun w hw => ?_
    by_contra hnB
    have hall : ∀ z ∈ F, (φ z) w = 0 := fun z hz => by
      have hw_not : w ∉ Metric.closedBall z.1 (φ z).rOut := fun hm => hnB (Set.mem_biUnion hz hm)
      exact (φ z).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hw_not))
    have hp1 : ∏ z ∈ F, (1 - (φ z) w) = 1 := Finset.prod_eq_one fun z hz => by rw [hall z hz]; ring
    exact hw (by dsimp [η]; linarith)
  · intro w hw
    have hall : ∀ z ∈ F, (φ z) w = 0 := fun z _ => by
      have hw_not : w ∉ Metric.closedBall z.1 (φ z).rOut := fun hm => hw (hφ z hm)
      exact (φ z).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hw_not))
    have hp1 : ∏ z ∈ F, (1 - (φ z) w) = 1 := Finset.prod_eq_one fun z hz => by rw [hall z hz]; ring
    dsimp [η]; linarith

/-- Tail bound for the 2D Gaussian: `∫_{r ≤ ‖w‖} gauss δ w ≤ 2 * exp(-r² / (2 δ²))`. -/
lemma integral_gauss_tail {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    ∫ w in {w : ℂ | r ≤ ‖w‖}, gauss δ w ≤ 2 * Real.exp (-(r ^ 2) / (2 * δ ^ 2)) := by
  have hsub : ∀ w : ℂ, r ≤ ‖w‖ →
      gauss δ w ≤ 2 * Real.exp (-(r ^ 2) / (2 * δ ^ 2)) * gauss (Real.sqrt 2 * δ) w := fun w hw => by
    unfold gauss
    have hsq2 : (Real.sqrt 2 * δ) ^ 2 = 2 * δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsq2]
    have hcoef : (Real.pi * δ ^ 2)⁻¹ = 2 * (Real.pi * (2 * δ ^ 2))⁻¹ := by
      field_simp [Real.pi_pos.ne', hδ.ne']
    rw [hcoef, mul_assoc (2 : ℝ), mul_assoc (2 : ℝ),
      mul_comm (Real.exp (-(r ^ 2) / (2 * δ ^ 2))), mul_assoc (Real.pi * (2 * δ ^ 2))⁻¹]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hns : r ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hr hw 2
    have hpos : 0 < 2 * δ ^ 2 := by positivity
    calc -(‖w‖ ^ 2) / δ ^ 2 = (-(‖w‖ ^ 2) + -(‖w‖ ^ 2)) / (2 * δ ^ 2) := by
          field_simp [hδ.ne']; ring
      _ ≤ (-(r ^ 2) + -(‖w‖ ^ 2)) / (2 * δ ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) hpos.le
      _ = -(‖w‖ ^ 2) / (2 * δ ^ 2) + -(r ^ 2) / (2 * δ ^ 2) := by rw [add_div, add_comm]
  have hmeas : MeasurableSet {w : ℂ | r ≤ ‖w‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hgi1 : IntegrableOn (gauss δ) {w : ℂ | r ≤ ‖w‖} := (integrable_gauss hδ).integrableOn
  have hδ2 : 0 < Real.sqrt 2 * δ := by positivity
  have hgi2 : IntegrableOn (gauss (Real.sqrt 2 * δ)) {w : ℂ | r ≤ ‖w‖} :=
    (integrable_gauss hδ2).integrableOn
  calc ∫ w in {w : ℂ | r ≤ ‖w‖}, gauss δ w
      ≤ ∫ w in {w : ℂ | r ≤ ‖w‖}, (2 * Real.exp (-(r ^ 2) / (2 * δ ^ 2))) * gauss (Real.sqrt 2 * δ) w :=
        setIntegral_mono_on hgi1 (hgi2.const_mul _) hmeas hsub
    _ = (2 * Real.exp (-(r ^ 2) / (2 * δ ^ 2))) * ∫ w in {w : ℂ | r ≤ ‖w‖}, gauss (Real.sqrt 2 * δ) w :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (2 * Real.exp (-(r ^ 2) / (2 * δ ^ 2))) * ∫ w : ℂ, gauss (Real.sqrt 2 * δ) w :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (integrable_gauss hδ2) (Filter.Eventually.of_forall fun w => (gauss_pos hδ2 w).le))
          (by positivity)
    _ = 2 * Real.exp (-(r ^ 2) / (2 * δ ^ 2)) := by rw [integral_gauss hδ2, mul_one]

/-- Change of variables `w ↦ z - w` in `moll`. -/
lemma moll_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (f : ℂ → E) (z : ℂ) :
    moll δ f z = ∫ w : ℂ, gauss δ w • f (z - w) := by
  unfold moll
  have h1 : ∫ w : ℂ, gauss δ (z - w) • f w = ∫ w : ℂ, gauss δ (z - (z + -w)) • f (z + -w) := by
    have hneg := integral_neg_eq_self (fun w : ℂ => gauss δ (z - (z + w)) • f (z + w)) volume
    have hadd := integral_add_left_eq_self (μ := (volume : Measure ℂ)) (fun w : ℂ => gauss δ (z - w) • f w) z
    rw [← hadd, ← hneg]
  rw [h1]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [show z - (z + -w) = w by ring, show z + -w = z - w by ring]

/-- Uniform convergence of Gaussian mollification for continuous compactly supported functions. -/
lemma moll_tendsto_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℂ → E} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ z : ℂ, ‖moll δ f z - f z‖ ≤ ε := by
  intro ε hε
  obtain ⟨M0, hM0⟩ := hf_supp.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  set M := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hf_bd : ∀ w : ℂ, ‖f w‖ ≤ M := fun w => by
    by_cases hw : w ∈ tsupport f
    · exact (hM0 w hw).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]; exact hM_pos.le
  have huc : UniformContinuous f := hf_supp.uniformContinuous_of_continuous hf_cont
  obtain ⟨r, hr, hmod⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by linarith)
  -- Pick δ₀ directly via `r² / (2 δ²) ≥ log (8 M / ε)`
  let A : ℝ := max (Real.log (8 * M / ε)) 1
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  let δ₀ : ℝ := r / Real.sqrt (2 * A)
  have hδ₀ : 0 < δ₀ := by positivity
  refine ⟨δ₀, hδ₀, fun δ hδ hδlt z => ?_⟩
  have htail_bd : 4 * M * Real.exp (-(r ^ 2) / (2 * δ ^ 2)) ≤ ε / 2 := by
    have hsq : δ ^ 2 < r ^ 2 / (2 * A) := by
      have h1 := pow_lt_pow_left₀ hδlt hδ.le (by norm_num : 2 ≠ 0)
      have h2 : δ₀ ^ 2 = r ^ 2 / (2 * A) := by
        dsimp [δ₀]; rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * A)]
      rwa [h2] at h1
    have hdiv : A ≤ r ^ 2 / (2 * δ ^ 2) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * δ ^ 2)]
      have h1 : 2 * A * δ ^ 2 < r ^ 2 := by
        have := (lt_div_iff₀ (by linarith : 0 < 2 * A)).mp hsq; linarith
      linarith
    have hlog : Real.log (8 * M / ε) ≤ r ^ 2 / (2 * δ ^ 2) := (le_max_left _ _).trans hdiv
    have hexp : Real.exp (-(r ^ 2) / (2 * δ ^ 2)) ≤ ε / (8 * M) := by
      rw [show -(r ^ 2) / (2 * δ ^ 2) = -(r ^ 2 / (2 * δ ^ 2)) by ring, Real.exp_neg]
      have h1 : 8 * M / ε ≤ Real.exp (r ^ 2 / (2 * δ ^ 2)) := by
        have := Real.exp_le_exp.mpr hlog
        rwa [Real.exp_log (by positivity)] at this
      calc (Real.exp (r ^ 2 / (2 * δ ^ 2)))⁻¹ ≤ (8 * M / ε)⁻¹ :=
            inv_anti₀ (by positivity) h1
        _ = ε / (8 * M) := inv_div _ _
    calc 4 * M * Real.exp (-(r ^ 2) / (2 * δ ^ 2)) ≤ 4 * M * (ε / (8 * M)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ε / 2 := by field_simp [hM_pos.ne']; ring
  have hgi : Integrable (fun w : ℂ => gauss δ w • f (z - w)) :=
    ((integrable_gauss hδ).const_mul M).mono'
      (((gauss_contDiff_top.continuous).aestronglyMeasurable).smul
        ((hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun w => by
        rw [norm_smul, Real.norm_of_nonneg (gauss_pos hδ w).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_bd _) (gauss_pos hδ w).le)
  have hf_eq : f z = ∫ w : ℂ, gauss δ w • f z := by
    rw [integral_smul_const, integral_gauss hδ, one_smul]
  rw [moll_eq_sub, hf_eq, ← MeasureTheory.integral_sub hgi ((integrable_gauss hδ).smul_const (f z))]
  have hsub_int : Integrable (fun w : ℂ => gauss δ w * ‖f (z - w) - f z‖) :=
    ((integrable_gauss hδ).const_mul (2 * M)).mono'
      (gauss_contDiff_top.continuous.aestronglyMeasurable.mul
        ((hf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).norm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (mul_nonneg (gauss_pos hδ w).le (norm_nonneg _)), mul_comm (2 * M)]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hf_bd (z - w), hf_bd z])) (gauss_pos hδ w).le)
  have hle1 : ‖∫ w : ℂ, (gauss δ w • f (z - w) - gauss δ w • f z)‖ ≤
      ∫ w : ℂ, gauss δ w * ‖f (z - w) - f z‖ := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (gauss_pos hδ w).le]
  let S₁ : Set ℂ := {w : ℂ | ‖w‖ < r}
  let S₂ : Set ℂ := {w : ℂ | r ≤ ‖w‖}
  have hm₁ : MeasurableSet S₁ := measurableSet_lt continuous_norm.measurable measurable_const
  have hm₂ : MeasurableSet S₂ := measurableSet_le measurable_const continuous_norm.measurable
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun w h1 h2 => not_le_of_gt (show ‖w‖ < r from h1) h2
  have hun : S₁ ∪ S₂ = Set.univ := by ext w; simp [S₁, S₂, lt_or_ge]
  have hsplit : ∫ w : ℂ, gauss δ w * ‖f (z - w) - f z‖ =
      (∫ w in S₁, gauss δ w * ‖f (z - w) - f z‖) + ∫ w in S₂, gauss δ w * ‖f (z - w) - f z‖ := by
    rw [← MeasureTheory.setIntegral_univ, ← hun,
      MeasureTheory.setIntegral_union hdisj hm₂ hsub_int.integrableOn hsub_int.integrableOn]
  have hpart1 : ∫ w in S₁, gauss δ w * ‖f (z - w) - f z‖ ≤ ε / 2 := by
    calc ∫ w in S₁, gauss δ w * ‖f (z - w) - f z‖
        ≤ ∫ w in S₁, gauss δ w * (ε / 2) :=
          setIntegral_mono_on hsub_int.integrableOn ((integrable_gauss hδ).mul_const _).integrableOn hm₁ fun w hw => by
            refine mul_le_mul_of_nonneg_left ?_ (gauss_pos hδ w).le
            have hd : dist (z - w) z < r := by simpa [dist_eq_norm, S₁] using hw
            rw [← dist_eq_norm]; exact (hmod hd).le
      _ = (ε / 2) * ∫ w in S₁, gauss δ w := by rw [MeasureTheory.integral_mul_const, mul_comm]
      _ ≤ (ε / 2) * ∫ w : ℂ, gauss δ w :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral (integrable_gauss hδ) (Filter.Eventually.of_forall fun w => (gauss_pos hδ w).le))
            (by linarith)
      _ = ε / 2 := by rw [integral_gauss hδ, mul_one]
  have hpart2 : ∫ w in S₂, gauss δ w * ‖f (z - w) - f z‖ ≤ ε / 2 := by
    calc ∫ w in S₂, gauss δ w * ‖f (z - w) - f z‖
        ≤ ∫ w in S₂, (2 * M) * gauss δ w :=
          setIntegral_mono_on hsub_int.integrableOn ((integrable_gauss hδ).const_mul _).integrableOn hm₂ fun w _ => by
            rw [mul_comm (2 * M)]
            exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hf_bd (z - w), hf_bd z])) (gauss_pos hδ w).le
      _ = (2 * M) * ∫ w in S₂, gauss δ w := MeasureTheory.integral_const_mul _ _
      _ ≤ (2 * M) * (2 * Real.exp (-(r ^ 2) / (2 * δ ^ 2))) :=
          mul_le_mul_of_nonneg_left (integral_gauss_tail hδ hr.le) (by positivity)
      _ = 4 * M * Real.exp (-(r ^ 2) / (2 * δ ^ 2)) := by ring
      _ ≤ ε / 2 := htail_bd
  linarith [hle1, hsplit, hpart1, hpart2]

/-- Directional derivative commutes with Gaussian mollification for `C¹` compactly supported functions. -/
lemma moll_fderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {δ : ℝ} (hδ : 0 < δ) {f : ℂ → E} (hf : ContDiff ℝ 1 f) (hf_supp : HasCompactSupport f) (z : ℂ) :
    HasFDerivAt (moll δ f) (∫ w : ℂ, gauss δ w • fderiv ℝ f (z - w)) z := by
  obtain ⟨M0, hM0⟩ := hf_supp.isCompact.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  set M := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hDf_bd : ∀ w : ℂ, ‖fderiv ℝ f w‖ ≤ M := fun w => by
    by_cases hw : w ∈ tsupport f
    · exact (hM0 w hw).trans (le_max_left _ _)
    · have hev : f =ᶠ[nhds w] 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hw] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have h0 : fderiv ℝ f w = 0 := by simpa using hev.fderiv_eq
      rw [h0, norm_zero]; exact hM_pos.le
  obtain ⟨N0, hN0⟩ := hf_supp.isCompact.exists_bound_of_continuousOn hf.continuous.continuousOn
  set N := max N0 1
  have hN_pos : 0 < N := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hf_bd : ∀ w : ℂ, ‖f w‖ ≤ N := fun w => by
    by_cases hw : w ∈ tsupport f
    · exact (hN0 w hw).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]; exact hN_pos.le
  have heq : moll δ f = fun x => ∫ w : ℂ, gauss δ w • f (x - w) := funext (moll_eq_sub δ f)
  rw [heq]
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x w => gauss δ w • f (x - w))
    (F' := fun x w => gauss δ w • fderiv ℝ f (x - w))
    (bound := fun w => gauss δ w * M)
    (s := Metric.ball z 1) (Metric.ball_mem_nhds z one_pos)
    (Filter.Eventually.of_forall fun x =>
      gauss_contDiff_top.continuous.aestronglyMeasurable.smul
        (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (((integrable_gauss hδ).const_mul N).mono'
      (gauss_contDiff_top.continuous.aestronglyMeasurable.smul
        (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => by
        rw [norm_smul, Real.norm_of_nonneg (gauss_pos hδ w).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_bd _) (gauss_pos hδ w).le))
    (gauss_contDiff_top.continuous.aestronglyMeasurable.smul
      ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w x _ => by
      rw [norm_smul, Real.norm_of_nonneg (gauss_pos hδ w).le]
      exact mul_le_mul_of_nonneg_left (hDf_bd _) (gauss_pos hδ w).le)
    ((integrable_gauss hδ).mul_const M)
    (Filter.Eventually.of_forall fun w x _ => by
      have hsub : HasFDerivAt (fun y : ℂ => y - w) (ContinuousLinearMap.id ℝ ℂ) x :=
        (hasFDerivAt_id x).sub_const w
      have hd : HasFDerivAt (fun y : ℂ => f (y - w)) ((fderiv ℝ f (x - w)).comp (ContinuousLinearMap.id ℝ ℂ)) x :=
        (hf.differentiable one_ne_zero (x - w)).hasFDerivAt.comp x hsub
      exact (by simpa only [ContinuousLinearMap.comp_id] using hd :
        HasFDerivAt (fun y : ℂ => f (y - w)) (fderiv ℝ f (x - w)) x).const_smul (gauss δ w))
  exact h

/-- Upgrade any minimizer among real-analytic (`okA`) fields to a minimizer among smooth (`okS`) fields
    via compact cutoff + Gaussian mollification. -/
lemma analytic_min_implies_smooth_min {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {k a s q H : ℂ → ℝ} (hc : CoeffsOk Ω k a s q H)
    {U : Field} (hmin : ∀ W : Field, okA W → energy Ω k a s q H U ≤ energy Ω k a s q H W)
    {W : Field} (hW : okS W) :
    energy Ω k a s q H U ≤ energy Ω k a s q H W := by
  have hK : IsCompact (closure Ω) := hΩ.2.2.1
  have hO_open : IsOpen (Metric.thickening 2 (closure Ω)) := Metric.isOpen_thickening
  have hKO : Metric.cthickening 1 (closure Ω) ⊆ Metric.thickening 2 (closure Ω) :=
    Metric.cthickening_subset_thickening' (by norm_num) (by norm_num) _
  obtain ⟨η, hη_cd, _, hη_one, hη_supp, _⟩ := exists_smooth_cutoff hK.cthickening hO_open hKO
  let W1 : ℂ → ℂ := fun z => (η z : ℂ) * W.1 z
  let W2 : ℂ → ℝ := fun z => η z * W.2.1 z
  let W3 : ℂ → ℝ := fun z => η z * W.2.2 z
  have hW1_cd : ContDiff ℝ smTop W1 := (Complex.ofRealCLM.contDiff.comp hη_cd).mul hW.1
  have hW2_cd : ContDiff ℝ smTop W2 := hη_cd.mul hW.2.1
  have hW3_cd : ContDiff ℝ smTop W3 := hη_cd.mul hW.2.2
  have hW1_supp : HasCompactSupport W1 :=
    HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact fun z hz => by
      by_contra hn; exact hz (by simp [W1, image_eq_zero_of_notMem_tsupport hn])
  have hW2_supp : HasCompactSupport W2 :=
    HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact fun z hz => by
      by_contra hn; exact hz (by simp [W2, image_eq_zero_of_notMem_tsupport hn])
  have hW3_supp : HasCompactSupport W3 :=
    HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact fun z hz => by
      by_contra hn; exact hz (by simp [W3, image_eq_zero_of_notMem_tsupport hn])
  let Wδ (δ : ℝ) : Field := (moll δ W1, moll δ W2, moll δ W3)
  have hWδ_ok : ∀ δ : ℝ, 0 < δ → okA (Wδ δ) := fun δ hδ =>
    ⟨moll_contDiff_top_complex hδ hW1_supp.isCompact (hW1_cd.continuous.integrable_of_hasCompactSupport hW1_supp)
        (fun w hw => image_eq_zero_of_notMem_tsupport hw),
     moll_contDiff_top_real hδ hW2_supp.isCompact (hW2_cd.continuous.integrable_of_hasCompactSupport hW2_supp)
        (fun w hw => image_eq_zero_of_notMem_tsupport hw),
     moll_contDiff_top_real hδ hW3_supp.isCompact (hW3_cd.continuous.integrable_of_hasCompactSupport hW3_supp)
        (fun w hw => image_eq_zero_of_notMem_tsupport hw)⟩
  have hW_eq_on : ∀ z ∈ closure Ω, W1 z = W.1 z ∧ W2 z = W.2.1 z ∧ W3 z = W.2.2 z ∧
      fderiv ℝ W1 z = fderiv ℝ W.1 z ∧ fderiv ℝ W2 z = fderiv ℝ W.2.1 z ∧ fderiv ℝ W3 z = fderiv ℝ W.2.2 z := by
    intro z hz
    have hmem : Metric.ball z 1 ⊆ Metric.cthickening 1 (closure Ω) := fun w hw =>
      Metric.closedBall_subset_cthickening hz 1 (Metric.ball_subset_closedBall hw)
    have hη_ev : ∀ᶠ w in nhds z, η w = 1 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z one_pos) fun w hw => hη_one w (hmem hw)
    refine ⟨by simp [W1, hη_ev.self_of_nhds], by simp [W2, hη_ev.self_of_nhds], by simp [W3, hη_ev.self_of_nhds], ?_, ?_, ?_⟩
    · exact Filter.EventuallyEq.fderiv_eq (hη_ev.mono fun w hw => by dsimp [W1]; rw [hw]; simp)
    · exact Filter.EventuallyEq.fderiv_eq (hη_ev.mono fun w hw => by dsimp [W2]; rw [hw]; simp)
    · exact Filter.EventuallyEq.fderiv_eq (hη_ev.mono fun w hw => by dsimp [W3]; rw [hw]; simp)
  have hW1_1 : ContDiff ℝ 1 W1 := hW1_cd.of_le one_le_smTop
  have hW2_1 : ContDiff ℝ 1 W2 := hW2_cd.of_le one_le_smTop
  have hW3_1 : ContDiff ℝ 1 W3 := hW3_cd.of_le one_le_smTop
  have hunif_D : ∀ ε' : ℝ, 0 < ε' → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → ∀ z ∈ closure Ω,
      ‖moll δ W1 z - W.1 z‖ ≤ ε' ∧ ‖moll δ W2 z - W.2.1 z‖ ≤ ε' ∧ ‖moll δ W3 z - W.2.2 z‖ ≤ ε' ∧
      ‖fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z‖ ≤ ε' ∧
      ‖fderiv ℝ (moll δ W2) z - fderiv ℝ W.2.1 z‖ ≤ ε' ∧
      ‖fderiv ℝ (moll δ W3) z - fderiv ℝ W.2.2 z‖ ≤ ε' := by
    intro ε' hε'
    obtain ⟨δ1, hδ1, h1⟩ := moll_tendsto_uniform hW1_cd.continuous hW1_supp ε' hε'
    obtain ⟨δ2, hδ2, h2⟩ := moll_tendsto_uniform hW2_cd.continuous hW2_supp ε' hε'
    obtain ⟨δ3, hδ3, h3⟩ := moll_tendsto_uniform hW3_cd.continuous hW3_supp ε' hε'
    obtain ⟨δ4, hδ4, h4⟩ := moll_tendsto_uniform (hW1_1.continuous_fderiv one_ne_zero) (hW1_supp.fderiv ℝ) ε' hε'
    obtain ⟨δ5, hδ5, h5⟩ := moll_tendsto_uniform (hW2_1.continuous_fderiv one_ne_zero) (hW2_supp.fderiv ℝ) ε' hε'
    obtain ⟨δ6, hδ6, h6⟩ := moll_tendsto_uniform (hW3_1.continuous_fderiv one_ne_zero) (hW3_supp.fderiv ℝ) ε' hε'
    let δ₀ := min (min (min δ1 δ2) (min δ3 δ4)) (min δ5 δ6)
    have hδ₀ : 0 < δ₀ := by positivity
    refine ⟨δ₀, hδ₀, fun δ hδ hδlt z hz => ?_⟩
    have ⟨e1, e2, e3, e4, e5, e6⟩ := hW_eq_on z hz
    have hd1 : fderiv ℝ (moll δ W1) z = moll δ (fderiv ℝ W1) z := by
      rw [(moll_fderiv_eq hδ hW1_1 hW1_supp z).fderiv]; exact (moll_eq_sub δ (fderiv ℝ W1) z).symm
    have hd2 : fderiv ℝ (moll δ W2) z = moll δ (fderiv ℝ W2) z := by
      rw [(moll_fderiv_eq hδ hW2_1 hW2_supp z).fderiv]; exact (moll_eq_sub δ (fderiv ℝ W2) z).symm
    have hd3 : fderiv ℝ (moll δ W3) z = moll δ (fderiv ℝ W3) z := by
      rw [(moll_fderiv_eq hδ hW3_1 hW3_supp z).fderiv]; exact (moll_eq_sub δ (fderiv ℝ W3) z).symm
    refine ⟨e1 ▸ h1 δ hδ (hδlt.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))) z,
            e2 ▸ h2 δ hδ (hδlt.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))) z,
            e3 ▸ h3 δ hδ (hδlt.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))) z,
            by rw [hd1, ← e4]; exact h4 δ hδ (hδlt.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))) z,
            by rw [hd2, ← e5]; exact h5 δ hδ (hδlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) z,
            by rw [hd3, ← e6]; exact h6 δ hδ (hδlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) z⟩
  -- Uniform bound on all coefficients & `W`, `DW` on compact `closure Ω`
  by_cases hΩe : Ω = ∅
  · subst hΩe; simp [energy]
  have hcl_ne : (closure Ω).Nonempty := (Set.nonempty_iff_ne_empty.mpr hΩe).mono subset_closure
  obtain ⟨Mk, hMk⟩ := hK.exists_bound_of_continuousOn hc.1.continuous.continuousOn
  obtain ⟨Ma, hMa⟩ := hK.exists_bound_of_continuousOn hc.2.1.continuous.continuousOn
  obtain ⟨ma, hma_mem, hma_min⟩ := hK.exists_isMinOn hcl_ne hc.2.1.continuous.continuousOn
  have ha_lo_pos : 0 < a ma := (hc.2.2.2.2.2 ma hma_mem).2.1
  obtain ⟨Ms, hMs⟩ := hK.exists_bound_of_continuousOn hc.2.2.1.continuous.continuousOn
  obtain ⟨Mq, hMq⟩ := hK.exists_bound_of_continuousOn hc.2.2.2.1.continuous.continuousOn
  obtain ⟨MH, hMH⟩ := hK.exists_bound_of_continuousOn hc.2.2.2.2.1.continuous.continuousOn
  obtain ⟨MW1, hMW1⟩ := hK.exists_bound_of_continuousOn hW.1.continuous.continuousOn
  obtain ⟨MW2, hMW2⟩ := hK.exists_bound_of_continuousOn hW.2.1.continuous.continuousOn
  obtain ⟨MW3, hMW3⟩ := hK.exists_bound_of_continuousOn hW.2.2.continuous.continuousOn
  obtain ⟨MD1, hMD1⟩ := hK.exists_bound_of_continuousOn (hW.1.continuous_fderiv smTop_ne_zero).continuousOn
  obtain ⟨MD2, hMD2⟩ := hK.exists_bound_of_continuousOn (hW.2.1.continuous_fderiv smTop_ne_zero).continuousOn
  obtain ⟨MD3, hMD3⟩ := hK.exists_bound_of_continuousOn (hW.2.2.continuous_fderiv smTop_ne_zero).continuousOn
  let M1 := max (max Mk Ma) (max Ms Mq)
  let M2 := max (max MH (max MW1 MW2)) (max MW3 (max MD1 (max MD2 MD3)))
  let M : ℝ := max 1 (max M1 M2)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM1_le : M1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM2_le : M2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM_k : ∀ z ∈ closure Ω, |k z| ≤ M := fun z hz => (hMk z hz).trans (((le_max_left _ _).trans (le_max_left _ _)).trans hM1_le)
  have hM_a : ∀ z ∈ closure Ω, a z ≤ M ∧ a ma ≤ a z := fun z hz =>
    ⟨(le_abs_self _).trans ((hMa z hz).trans (((le_max_right _ _).trans (le_max_left _ _)).trans hM1_le)), hma_min hz⟩
  have hM_s : ∀ z ∈ closure Ω, |s z| ≤ M := fun z hz => (hMs z hz).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hM1_le)
  have hM_q : ∀ z ∈ closure Ω, |q z| ≤ M := fun z hz => (hMq z hz).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hM1_le)
  have hM_H : ∀ z ∈ closure Ω, |H z| ≤ M := fun z hz => (hMH z hz).trans (((le_max_left _ _).trans (le_max_left _ _)).trans hM2_le)
  have hM_W1 : ∀ z ∈ closure Ω, ‖W.1 z‖ ≤ M := fun z hz => (hMW1 z hz).trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hM2_le)
  have hM_W2 : ∀ z ∈ closure Ω, |W.2.1 z| ≤ M := fun z hz => (hMW2 z hz).trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hM2_le)
  have hM_W3 : ∀ z ∈ closure Ω, |W.2.2 z| ≤ M := fun z hz => (hMW3 z hz).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hM2_le)
  have hM_D1 : ∀ z ∈ closure Ω, ‖fderiv ℝ W.1 z‖ ≤ M := fun z hz => (hMD1 z hz).trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM2_le)
  have hM_D2 : ∀ z ∈ closure Ω, ‖fderiv ℝ W.2.1 z‖ ≤ M := fun z hz => (hMD2 z hz).trans (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM2_le)
  have hM_D3 : ∀ z ∈ closure Ω, ‖fderiv ℝ W.2.2 z‖ ≤ M := fun z hz => (hMD3 z hz).trans (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM2_le)
  let C_lip : ℝ := 100 * M ^ 4 * (1 + (a ma)⁻¹)
  have hC_pos : 0 < C_lip := by positivity
  have hvol_lt : volume Ω < ⊤ := (measure_mono subset_closure).trans_lt hK.measure_lt_top
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let ε' : ℝ := min 1 (ε / (C_lip * (volume Ω).toReal + 1))
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨δ₀, hδ₀, hδ_unif⟩ := hunif_D ε' hε'_pos
  let δ := δ₀ / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < δ₀ := by dsimp [δ]; linarith
  have hδ_ok := hWδ_ok δ hδ_pos
  have hδ_okS : okS (Wδ δ) := ⟨hδ_ok.1.of_le smTop_le_top, hδ_ok.2.1.of_le smTop_le_top, hδ_ok.2.2.of_le smTop_le_top⟩
  have hpt : ∀ z ∈ Ω, dens k a s q H (Wδ δ) z ≤ dens k a s q H W z + C_lip * ε' := fun z hz => by
    have hzc : z ∈ closure Ω := subset_closure hz
    have ⟨u1, u2, u3, d1, d2, d3⟩ := hδ_unif δ hδ_pos hδ_lt z hzc
    have hε1 : ε' ≤ 1 := min_le_left _ _
    have hX_diff : ‖covX (Wδ δ) z - covX W z‖ ≤ (2 * M + 2) * ε' := by
      unfold covX
      rw [deriv_x_eq_fderiv (hδ_okS.1.differentiable smTop_ne_zero z),
          deriv_x_eq_fderiv (hW.1.differentiable smTop_ne_zero z)]
      change ‖(fderiv ℝ (moll δ W1) z 1 - Complex.I * ((moll δ W2 z : ℝ) : ℂ) * moll δ W1 z) -
          (fderiv ℝ W.1 z 1 - Complex.I * (W.2.1 z : ℂ) * W.1 z)‖ ≤ _
      have heq : (fderiv ℝ (moll δ W1) z 1 - Complex.I * ((moll δ W2 z : ℝ) : ℂ) * moll δ W1 z) -
          (fderiv ℝ W.1 z 1 - Complex.I * (W.2.1 z : ℂ) * W.1 z) =
          (fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z) 1 -
          Complex.I * ((moll δ W2 z - W.2.1 z : ℝ) : ℂ) * moll δ W1 z -
          Complex.I * (W.2.1 z : ℂ) * (moll δ W1 z - W.1 z) := by
        rw [sub_apply]; push_cast; ring
      rw [heq]
      have t1 : ‖(fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z) 1‖ ≤ ε' :=
        (ContinuousLinearMap.le_opNorm _ 1).trans (by simpa using d1)
      have hw1n : ‖moll δ W1 z‖ ≤ M + 1 := by
        linarith only [norm_sub_norm_le (moll δ W1 z) (W.1 z), u1, hM_W1 z hzc, hε1]
      have t2 : ‖Complex.I * ((moll δ W2 z - W.2.1 z : ℝ) : ℂ) * moll δ W1 z‖ ≤ (M + 1) * ε' := by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |moll δ W2 z - W.2.1 z| * ‖moll δ W1 z‖ ≤ ε' * (M + 1) :=
              mul_le_mul (by simpa [Real.norm_eq_abs] using u2) hw1n (norm_nonneg _) hε'_pos.le
          _ = (M + 1) * ε' := by ring
      have t3 : ‖Complex.I * (W.2.1 z : ℂ) * (moll δ W1 z - W.1 z)‖ ≤ M * ε' := by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hM_W2 z hzc) u1 (norm_nonneg _) (by linarith only [hM1])
      calc ‖(fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z) 1 -
              Complex.I * ((moll δ W2 z - W.2.1 z : ℝ) : ℂ) * moll δ W1 z -
              Complex.I * (W.2.1 z : ℂ) * (moll δ W1 z - W.1 z)‖
          ≤ ‖(fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z) 1 -
              Complex.I * ((moll δ W2 z - W.2.1 z : ℝ) : ℂ) * moll δ W1 z‖ +
              ‖Complex.I * (W.2.1 z : ℂ) * (moll δ W1 z - W.1 z)‖ := norm_sub_le _ _
        _ ≤ (‖(fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z) 1‖ +
              ‖Complex.I * ((moll δ W2 z - W.2.1 z : ℝ) : ℂ) * moll δ W1 z‖) +
              ‖Complex.I * (W.2.1 z : ℂ) * (moll δ W1 z - W.1 z)‖ := by
            have := norm_sub_le ((fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z) 1)
              (Complex.I * ((moll δ W2 z - W.2.1 z : ℝ) : ℂ) * moll δ W1 z)
            linarith only [this]
        _ ≤ (2 * M + 2) * ε' := by linarith only [t1, t2, t3]
    have hY_diff : ‖covY (Wδ δ) z - covY W z‖ ≤ (2 * M + 2) * ε' := by
      unfold covY
      rw [deriv_y_eq_fderiv (hδ_okS.1.differentiable smTop_ne_zero z),
          deriv_y_eq_fderiv (hW.1.differentiable smTop_ne_zero z)]
      change ‖(fderiv ℝ (moll δ W1) z Complex.I - Complex.I * ((moll δ W3 z : ℝ) : ℂ) * moll δ W1 z) -
          (fderiv ℝ W.1 z Complex.I - Complex.I * (W.2.2 z : ℂ) * W.1 z)‖ ≤ _
      have heq : (fderiv ℝ (moll δ W1) z Complex.I - Complex.I * ((moll δ W3 z : ℝ) : ℂ) * moll δ W1 z) -
          (fderiv ℝ W.1 z Complex.I - Complex.I * (W.2.2 z : ℂ) * W.1 z) =
          (fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z) Complex.I -
          Complex.I * ((moll δ W3 z - W.2.2 z : ℝ) : ℂ) * moll δ W1 z -
          Complex.I * (W.2.2 z : ℂ) * (moll δ W1 z - W.1 z) := by
        rw [sub_apply]; push_cast; ring
      rw [heq]
      have t1 : ‖(fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z) Complex.I‖ ≤ ε' :=
        (ContinuousLinearMap.le_opNorm _ Complex.I).trans (by simpa using d1)
      have hw1n : ‖moll δ W1 z‖ ≤ M + 1 := by
        linarith only [norm_sub_norm_le (moll δ W1 z) (W.1 z), u1, hM_W1 z hzc, hε1]
      have t2 : ‖Complex.I * ((moll δ W3 z - W.2.2 z : ℝ) : ℂ) * moll δ W1 z‖ ≤ (M + 1) * ε' := by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |moll δ W3 z - W.2.2 z| * ‖moll δ W1 z‖ ≤ ε' * (M + 1) :=
              mul_le_mul (by simpa [Real.norm_eq_abs] using u3) hw1n (norm_nonneg _) hε'_pos.le
          _ = (M + 1) * ε' := by ring
      have t3 : ‖Complex.I * (W.2.2 z : ℂ) * (moll δ W1 z - W.1 z)‖ ≤ M * ε' := by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hM_W3 z hzc) u1 (norm_nonneg _) (by linarith only [hM1])
      calc ‖(fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z) Complex.I -
              Complex.I * ((moll δ W3 z - W.2.2 z : ℝ) : ℂ) * moll δ W1 z -
              Complex.I * (W.2.2 z : ℂ) * (moll δ W1 z - W.1 z)‖
          ≤ ‖(fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z) Complex.I -
              Complex.I * ((moll δ W3 z - W.2.2 z : ℝ) : ℂ) * moll δ W1 z‖ +
              ‖Complex.I * (W.2.2 z : ℂ) * (moll δ W1 z - W.1 z)‖ := norm_sub_le _ _
        _ ≤ (‖(fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z) Complex.I‖ +
              ‖Complex.I * ((moll δ W3 z - W.2.2 z : ℝ) : ℂ) * moll δ W1 z‖) +
              ‖Complex.I * (W.2.2 z : ℂ) * (moll δ W1 z - W.1 z)‖ := by
            have := norm_sub_le ((fderiv ℝ (moll δ W1) z - fderiv ℝ W.1 z) Complex.I)
              (Complex.I * ((moll δ W3 z - W.2.2 z : ℝ) : ℂ) * moll δ W1 z)
            linarith only [this]
        _ ≤ (2 * M + 2) * ε' := by linarith only [t1, t2, t3]
    have hB_diff : |B (Wδ δ) z - B W z| ≤ 2 * ε' := by
      unfold B
      rw [dx_eq_fderiv (hδ_okS.2.2.differentiable smTop_ne_zero z),
          dy_eq_fderiv (hδ_okS.2.1.differentiable smTop_ne_zero z),
          dx_eq_fderiv (hW.2.2.differentiable smTop_ne_zero z),
          dy_eq_fderiv (hW.2.1.differentiable smTop_ne_zero z)]
      change |(fderiv ℝ (moll δ W3) z 1 - fderiv ℝ (moll δ W2) z Complex.I) -
          (fderiv ℝ W.2.2 z 1 - fderiv ℝ W.2.1 z Complex.I)| ≤ _
      have heq : (fderiv ℝ (moll δ W3) z 1 - fderiv ℝ (moll δ W2) z Complex.I) -
          (fderiv ℝ W.2.2 z 1 - fderiv ℝ W.2.1 z Complex.I) =
          (fderiv ℝ (moll δ W3) z - fderiv ℝ W.2.2 z) 1 -
          (fderiv ℝ (moll δ W2) z - fderiv ℝ W.2.1 z) Complex.I := by
        rw [sub_apply, sub_apply]; ring
      rw [heq]
      have t1 : |(fderiv ℝ (moll δ W3) z - fderiv ℝ W.2.2 z) 1| ≤ ε' :=
        (show |(fderiv ℝ (moll δ W3) z - fderiv ℝ W.2.2 z) 1| ≤
          ‖fderiv ℝ (moll δ W3) z - fderiv ℝ W.2.2 z‖ by
            simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ (moll δ W3) z - fderiv ℝ W.2.2 z) 1).trans d3
      have t2 : |(fderiv ℝ (moll δ W2) z - fderiv ℝ W.2.1 z) Complex.I| ≤ ε' :=
        (show |(fderiv ℝ (moll δ W2) z - fderiv ℝ W.2.1 z) Complex.I| ≤
          ‖fderiv ℝ (moll δ W2) z - fderiv ℝ W.2.1 z‖ by
            simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ (moll δ W2) z - fderiv ℝ W.2.1 z) Complex.I).trans d2
      exact (abs_sub _ _).trans (by linarith only [t1, t2])
    have hX_bd : ‖covX W z‖ ≤ 2 * M ^ 2 := by
      unfold covX; rw [deriv_x_eq_fderiv (hW.1.differentiable smTop_ne_zero z)]
      have t1 : ‖fderiv ℝ W.1 z 1‖ ≤ M := (ContinuousLinearMap.le_opNorm _ 1).trans (by simpa using hM_D1 z hzc)
      have t2 : ‖Complex.I * (W.2.1 z : ℂ) * W.1 z‖ ≤ M ^ 2 := by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith only [hM_W2 z hzc, hM_W1 z hzc, abs_nonneg (W.2.1 z), norm_nonneg (W.1 z)]
      exact (norm_sub_le _ _).trans (by nlinarith only [t1, t2, hM1])
    have hY_bd : ‖covY W z‖ ≤ 2 * M ^ 2 := by
      unfold covY; rw [deriv_y_eq_fderiv (hW.1.differentiable smTop_ne_zero z)]
      have t1 : ‖fderiv ℝ W.1 z Complex.I‖ ≤ M := (ContinuousLinearMap.le_opNorm _ Complex.I).trans (by simpa using hM_D1 z hzc)
      have t2 : ‖Complex.I * (W.2.2 z : ℂ) * W.1 z‖ ≤ M ^ 2 := by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith only [hM_W3 z hzc, hM_W1 z hzc, abs_nonneg (W.2.2 z), norm_nonneg (W.1 z)]
      exact (norm_sub_le _ _).trans (by nlinarith only [t1, t2, hM1])
    have hB_bd : |B W z| ≤ 2 * M := by
      unfold B; rw [dx_eq_fderiv (hW.2.2.differentiable smTop_ne_zero z), dy_eq_fderiv (hW.2.1.differentiable smTop_ne_zero z)]
      have t1 : |fderiv ℝ W.2.2 z 1| ≤ M :=
        (show |fderiv ℝ W.2.2 z 1| ≤ ‖fderiv ℝ W.2.2 z‖ by
          simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ W.2.2 z) 1).trans (hM_D3 z hzc)
      have t2 : |fderiv ℝ W.2.1 z Complex.I| ≤ M :=
        (show |fderiv ℝ W.2.1 z Complex.I| ≤ ‖fderiv ℝ W.2.1 z‖ by
          simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ W.2.1 z) Complex.I).trans (hM_D2 z hzc)
      exact (abs_sub _ _).trans (by linarith only [t1, t2])
    have hX2 : ‖covX (Wδ δ) z‖ ^ 2 - ‖covX W z‖ ^ 2 ≤ 32 * M ^ 3 * ε' := by
      have hd : ‖covX (Wδ δ) z‖ - ‖covX W z‖ ≤ 4 * M * ε' := by
        have h1 : ‖covX (Wδ δ) z‖ - ‖covX W z‖ ≤ ‖covX (Wδ δ) z - covX W z‖ := norm_sub_norm_le _ _
        nlinarith only [h1, hX_diff, hM1, hε'_pos]
      have hsum : ‖covX (Wδ δ) z‖ + ‖covX W z‖ ≤ 8 * M ^ 2 := by
        nlinarith only [hM1, hε1, hX_bd, hd, hε'_pos]
      calc ‖covX (Wδ δ) z‖ ^ 2 - ‖covX W z‖ ^ 2
          = (‖covX (Wδ δ) z‖ - ‖covX W z‖) * (‖covX (Wδ δ) z‖ + ‖covX W z‖) := by ring
        _ ≤ (4 * M * ε') * (‖covX (Wδ δ) z‖ + ‖covX W z‖) :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ ≤ (4 * M * ε') * (8 * M ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 32 * M ^ 3 * ε' := by ring
    have hY2 : ‖covY (Wδ δ) z‖ ^ 2 - ‖covY W z‖ ^ 2 ≤ 32 * M ^ 3 * ε' := by
      have hd : ‖covY (Wδ δ) z‖ - ‖covY W z‖ ≤ 4 * M * ε' := by
        have h1 : ‖covY (Wδ δ) z‖ - ‖covY W z‖ ≤ ‖covY (Wδ δ) z - covY W z‖ := norm_sub_norm_le _ _
        nlinarith only [h1, hY_diff, hM1, hε'_pos]
      have hsum : ‖covY (Wδ δ) z‖ + ‖covY W z‖ ≤ 8 * M ^ 2 := by
        nlinarith only [hM1, hε1, hY_bd, hd, hε'_pos]
      calc ‖covY (Wδ δ) z‖ ^ 2 - ‖covY W z‖ ^ 2
          = (‖covY (Wδ δ) z‖ - ‖covY W z‖) * (‖covY (Wδ δ) z‖ + ‖covY W z‖) := by ring
        _ ≤ (4 * M * ε') * (‖covY (Wδ δ) z‖ + ‖covY W z‖) :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ ≤ (4 * M * ε') * (8 * M ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 32 * M ^ 3 * ε' := by ring
    have ha_pos := (hc.2.2.2.2.2 z hzc).2.1
    have hB2 : (a z * B (Wδ δ) z - H z) ^ 2 / a z - (a z * B W z - H z) ^ 2 / a z ≤ 24 * M ^ 3 * ε' := by
      have hnum : (a z * B (Wδ δ) z - H z) ^ 2 - (a z * B W z - H z) ^ 2 ≤ 24 * M ^ 2 * a z * ε' := by
        have h1 : |a z * B (Wδ δ) z - a z * B W z| ≤ 2 * a z * ε' := by
          rw [← mul_sub, abs_mul, abs_of_pos ha_pos]
          nlinarith only [hB_diff, ha_pos]
        have h2 : |a z * B W z - H z| ≤ 3 * M ^ 2 := by
          have htri := abs_sub (a z * B W z) (H z)
          rw [abs_mul, abs_of_pos ha_pos] at htri
          have hab : a z * |B W z| ≤ 2 * M ^ 2 :=
            mul_le_mul (hM_a z hzc).1 hB_bd (abs_nonneg _) (by linarith only [hM1]) |>.trans_eq (by ring)
          nlinarith only [htri, hab, hM_H z hzc, hM1]
        have h3 : |a z * B (Wδ δ) z - H z| ≤ 5 * M ^ 2 := by
          have htri := abs_add_le (a z * B (Wδ δ) z - a z * B W z) (a z * B W z - H z)
          have hsum_eq : (a z * B (Wδ δ) z - a z * B W z) + (a z * B W z - H z) = a z * B (Wδ δ) z - H z := by ring
          rw [hsum_eq] at htri
          have hae : 2 * a z * ε' ≤ 2 * M ^ 2 := by nlinarith only [(hM_a z hzc).1, hε1, hM1, ha_pos, hε'_pos]
          nlinarith only [htri, h1, h2, hae]
        have hfac : (a z * B (Wδ δ) z - H z) ^ 2 - (a z * B W z - H z) ^ 2 =
            (a z * B (Wδ δ) z - a z * B W z) * ((a z * B (Wδ δ) z - H z) + (a z * B W z - H z)) := by ring
        rw [hfac]
        calc (a z * B (Wδ δ) z - a z * B W z) * ((a z * B (Wδ δ) z - H z) + (a z * B W z - H z))
            ≤ |a z * B (Wδ δ) z - a z * B W z| * |(a z * B (Wδ δ) z - H z) + (a z * B W z - H z)| :=
              (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ (2 * a z * ε') * (8 * M ^ 2) :=
              mul_le_mul h1 ((abs_add_le _ _).trans (by linarith only [h2, h3])) (abs_nonneg _) (by positivity)
          _ ≤ 24 * M ^ 2 * a z * ε' := by
              have hnn : 0 ≤ M ^ 2 * a z * ε' := by positivity
              linarith only [hnn]
      rw [← sub_div]
      refine (div_le_div_of_nonneg_right hnum ha_pos.le).trans ?_
      rw [show 24 * M ^ 2 * a z * ε' / a z = 24 * M ^ 2 * ε' by field_simp [ha_pos.ne']]
      have hnn : 0 ≤ M ^ 2 * ε' := by positivity
      calc 24 * M ^ 2 * ε' = 1 * (24 * (M ^ 2 * ε')) := by ring
        _ ≤ M * (24 * (M ^ 2 * ε')) := mul_le_mul_of_nonneg_right hM1 (by positivity)
        _ = 24 * M ^ 3 * ε' := by ring
    have hP2 : (q z - ‖(Wδ δ).1 z‖ ^ 2) ^ 2 - (q z - ‖W.1 z‖ ^ 2) ^ 2 ≤ 40 * M ^ 3 * ε' := by
      have hsqd : |‖(Wδ δ).1 z‖ ^ 2 - ‖W.1 z‖ ^ 2| ≤ 4 * M * ε' := by
        rw [show ‖(Wδ δ).1 z‖ ^ 2 - ‖W.1 z‖ ^ 2 = (‖(Wδ δ).1 z‖ - ‖W.1 z‖) * (‖(Wδ δ).1 z‖ + ‖W.1 z‖) by ring, abs_mul]
        have hd : |‖(Wδ δ).1 z‖ - ‖W.1 z‖| ≤ ε' := (abs_norm_sub_norm_le _ _).trans u1
        have hn1 : ‖(Wδ δ).1 z‖ ≤ M + 1 := by
          linarith only [norm_sub_norm_le (moll δ W1 z) (W.1 z), u1, hM_W1 z hzc, hε1]
        have hs : |‖(Wδ δ).1 z‖ + ‖W.1 z‖| ≤ 4 * M := by
          rw [abs_of_nonneg (by positivity)]; linarith only [hn1, hM_W1 z hzc, hM1]
        exact (mul_le_mul hd hs (abs_nonneg _) hε'_pos.le).trans_eq (by ring)
      have hq1 : |q z - ‖W.1 z‖ ^ 2| ≤ 2 * M ^ 2 := by
        have htri := abs_sub (q z) (‖W.1 z‖ ^ 2)
        have hns : |‖W.1 z‖ ^ 2| = ‖W.1 z‖ ^ 2 := abs_of_nonneg (sq_nonneg ‖W.1 z‖)
        rw [hns] at htri
        have hw2 : ‖W.1 z‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM_W1 z hzc) 2
        nlinarith only [htri, hM_q z hzc, hw2, hM1]
      have hq2 : |q z - ‖(Wδ δ).1 z‖ ^ 2| ≤ 6 * M ^ 2 := by
        have htri := abs_add_le (q z - ‖W.1 z‖ ^ 2) (‖W.1 z‖ ^ 2 - ‖(Wδ δ).1 z‖ ^ 2)
        have hsum_eq : (q z - ‖W.1 z‖ ^ 2) + (‖W.1 z‖ ^ 2 - ‖(Wδ δ).1 z‖ ^ 2) = q z - ‖(Wδ δ).1 z‖ ^ 2 := by ring
        rw [hsum_eq, abs_sub_comm (‖W.1 z‖ ^ 2)] at htri
        have h4 : 4 * M * ε' ≤ 4 * M ^ 2 := by nlinarith only [hM1, hε1, hε'_pos]
        linarith only [htri, hq1, hsqd, h4]
      have hfac : (q z - ‖(Wδ δ).1 z‖ ^ 2) ^ 2 - (q z - ‖W.1 z‖ ^ 2) ^ 2 =
          (‖W.1 z‖ ^ 2 - ‖(Wδ δ).1 z‖ ^ 2) * ((q z - ‖(Wδ δ).1 z‖ ^ 2) + (q z - ‖W.1 z‖ ^ 2)) := by ring
      rw [hfac]
      calc (‖W.1 z‖ ^ 2 - ‖(Wδ δ).1 z‖ ^ 2) * ((q z - ‖(Wδ δ).1 z‖ ^ 2) + (q z - ‖W.1 z‖ ^ 2))
          ≤ |‖(Wδ δ).1 z‖ ^ 2 - ‖W.1 z‖ ^ 2| * |(q z - ‖(Wδ δ).1 z‖ ^ 2) + (q z - ‖W.1 z‖ ^ 2)| := by
            have := le_abs_self ((‖W.1 z‖ ^ 2 - ‖(Wδ δ).1 z‖ ^ 2) * ((q z - ‖(Wδ δ).1 z‖ ^ 2) + (q z - ‖W.1 z‖ ^ 2)))
            rwa [abs_mul, abs_sub_comm (‖W.1 z‖ ^ 2)] at this
        _ ≤ (4 * M * ε') * (8 * M ^ 2) :=
            mul_le_mul hsqd ((abs_add_le _ _).trans (by linarith only [hq1, hq2])) (abs_nonneg _) (by positivity)
        _ ≤ 40 * M ^ 3 * ε' := by nlinarith only [hM1, hε'_pos, pow_nonneg (by linarith only [hM1] : 0 ≤ M) 3]
    unfold dens
    have hk_pos := (hc.2.2.2.2.2 z hzc).1
    have hs_pos := (hc.2.2.2.2.2 z hzc).2.2.1
    have hkM : k z ≤ M := (le_abs_self _).trans (hM_k z hzc)
    have hsM : s z ≤ M := (le_abs_self _).trans (hM_s z hzc)
    have ht1 : k z * (‖covX (Wδ δ) z‖ ^ 2 + ‖covY (Wδ δ) z‖ ^ 2) -
        k z * (‖covX W z‖ ^ 2 + ‖covY W z‖ ^ 2) ≤ 64 * M ^ 4 * ε' := by
      have h1 := mul_le_mul_of_nonneg_left (show (‖covX (Wδ δ) z‖ ^ 2 + ‖covY (Wδ δ) z‖ ^ 2) -
        (‖covX W z‖ ^ 2 + ‖covY W z‖ ^ 2) ≤ 64 * M ^ 3 * ε' by linarith only [hX2, hY2]) hk_pos.le
      have h2 : k z * (64 * M ^ 3 * ε') ≤ M * (64 * M ^ 3 * ε') :=
        mul_le_mul_of_nonneg_right hkM (by positivity)
      linarith only [h1, h2]
    have ht3 : s z / 4 * (q z - ‖(Wδ δ).1 z‖ ^ 2) ^ 2 - s z / 4 * (q z - ‖W.1 z‖ ^ 2) ^ 2 ≤ 10 * M ^ 4 * ε' := by
      have h1 := mul_le_mul_of_nonneg_left hP2 (by positivity : 0 ≤ s z / 4)
      have h2 : s z / 4 * (40 * M ^ 3 * ε') ≤ M / 4 * (40 * M ^ 3 * ε') :=
        mul_le_mul_of_nonneg_right (by linarith only [hsM]) (by positivity)
      linarith only [h1, h2]
    have hB3 : 24 * M ^ 3 * ε' ≤ 24 * M ^ 4 * ε' := by
      have hM3 : 0 ≤ M ^ 3 * ε' := by positivity
      calc 24 * M ^ 3 * ε' = 1 * (24 * (M ^ 3 * ε')) := by ring
        _ ≤ M * (24 * (M ^ 3 * ε')) := mul_le_mul_of_nonneg_right hM1 (by positivity)
        _ = 24 * M ^ 4 * ε' := by ring
    have hC_ge : 100 * M ^ 4 ≤ C_lip := by
      dsimp [C_lip]
      have hinv : 0 ≤ (a ma)⁻¹ := inv_nonneg.mpr ha_lo_pos.le
      have hM4 : 0 ≤ M ^ 4 := by positivity
      nlinarith only [hM4, hinv]
    have hC_mul : 100 * M ^ 4 * ε' ≤ C_lip * ε' := mul_le_mul_of_nonneg_right hC_ge hε'_pos.le
    linarith only [ht1, hB2, hB3, ht3, hC_mul, mul_nonneg hC_pos.le hε'_pos.le]
  have hint_d := intOn_of_contOn_compact hK (contOn_dens hc hδ_okS)
  have hint_w := intOn_of_contOn_compact hK (contOn_dens hc hW)
  have hvol_fin : Measure.real volume Ω = (volume Ω).toReal := rfl
  have hint_c : IntegrableOn (fun _ : ℂ => C_lip * ε') Ω := integrableOn_const hvol_lt.ne
  calc energy Ω k a s q H U
      ≤ energy Ω k a s q H (Wδ δ) := hmin (Wδ δ) hδ_ok
    _ ≤ ∫ z in Ω, (dens k a s q H W z + C_lip * ε') :=
        setIntegral_mono_on hint_d (hint_w.add hint_c) hΩ.1.measurableSet hpt
    _ = energy Ω k a s q H W + (volume Ω).toReal * (C_lip * ε') := by
        rw [MeasureTheory.integral_add hint_w hint_c, setIntegral_const, smul_eq_mul, hvol_fin]; rfl
    _ ≤ energy Ω k a s q H W + ε := by
        have h1 : ε' ≤ ε / (C_lip * (volume Ω).toReal + 1) := min_le_right _ _
        have hden : 0 < C_lip * (volume Ω).toReal + 1 := by positivity
        have h3 : (C_lip * (volume Ω).toReal + 1) * ε' ≤ ε := by
          have := (le_div_iff₀ hden).mp h1; linarith only [this]
        linarith only [h3, hε'_pos]

end Mollify
end GeoFreeBdy

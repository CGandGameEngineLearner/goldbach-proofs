import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedX
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXBasis
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosAvg

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

open EL WeightedX

/-- A `C¹` real function with vanishing gradient on an open connected set is constant on it. -/
lemma const_on_open_connected_of_grad_zero {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {g : ℂ → ℝ} (hg : ContDiff ℝ smTop g)
    (hdx : ∀ z ∈ Ω, dx g z = 0) (hdy : ∀ z ∈ Ω, dy g z = 0)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) : g z₁ = g z₂ := by
  have hloc : ∀ z ∈ Ω, ∃ r > 0, Metric.ball z r ⊆ Ω ∧ ∀ w ∈ Metric.ball z r, g w = g z := fun z hz => by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩo z hz
    refine ⟨r, hr, hsub, fun w hw => ?_⟩
    have hf0 : ∀ u ∈ Metric.ball z r, fderiv ℝ g u = 0 := fun u hu => by
      ext v
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
      rw [hv, map_add, map_smul, map_smul, ← dx_eq_fderiv (hg.differentiable smTop_ne_zero u),
          ← dy_eq_fderiv (hg.differentiable smTop_ne_zero u), hdx u (hsub hu), hdy u (hsub hu)]
      simp
    exact (convex_ball z r).is_const_of_fderivWithin_eq_zero
      (hg.differentiable smTop_ne_zero).differentiableOn
      (fun u hu => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hu, hf0 u hu])
      hw (Metric.mem_ball_self hr)
  let S : Set ℂ := {z ∈ Ω | g z = g z₁}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun z ⟨hzΩ, hzg⟩ => by
    obtain ⟨r, hr, hsub, heq⟩ := hloc z hzΩ
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) fun w hw => ⟨hsub hw, (heq w hw).trans hzg⟩
  have hT_open : IsOpen (Ω \ S) := isOpen_iff_mem_nhds.mpr fun z ⟨hzΩ, hzn⟩ => by
    obtain ⟨r, hr, hsub, heq⟩ := hloc z hzΩ
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) fun w hw =>
      ⟨hsub hw, fun ⟨_, hwg⟩ => hzn ⟨hzΩ, (heq w hw).symm.trans hwg⟩⟩
  have hcov : Ω ⊆ S ∪ (Ω \ S) := fun z hz => by
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  by_contra hne
  have h1 : (Ω ∩ S).Nonempty := ⟨z₁, hz₁, hz₁, rfl⟩
  have h2 : (Ω ∩ (Ω \ S)).Nonempty := ⟨z₂, hz₂, hz₂, fun h => hne h.2.symm⟩
  obtain ⟨_, _, h1', h2'⟩ := hΩc.isPreconnected S (Ω \ S) hS_open hT_open hcov h1 h2
  exact h2'.2 h1'

/-- If `Z ⊆ Ω` is relatively closed in an open connected set `Ω`, nonempty, and proper,
    then `Z` has a frontier point inside `Ω`. -/
lemma exists_frontier_in_open_connected {Ω Z : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hZ_sub : Z ⊆ Ω) (hZ_ne : Z.Nonempty) (hZ_lt : (Ω \ Z).Nonempty)
    (hZ_rel_closed : IsOpen (Ω \ Z)) :
    (Ω ∩ frontier Z).Nonempty := by
  by_contra hno
  have hdisj_fr : ∀ z ∈ Ω, z ∉ frontier Z := fun z hz hf => hno ⟨z, hz, hf⟩
  have h1_open : IsOpen (Ω ∩ interior Z) := hΩo.inter isOpen_interior
  have hcov : Ω ⊆ (Ω ∩ interior Z) ∪ (Ω \ Z) := fun z hz => by
    by_cases hzZ : z ∈ Z
    · left; refine ⟨hz, ?_⟩
      by_contra hni; exact hdisj_fr z hz ⟨subset_closure hzZ, hni⟩
    · exact Or.inr ⟨hz, hzZ⟩
  obtain ⟨za, hza⟩ := hZ_ne
  obtain ⟨zb, hzb⟩ := hZ_lt
  have ha : (Ω ∩ (Ω ∩ interior Z)).Nonempty := ⟨za, hZ_sub hza, hZ_sub hza, by
    by_contra hni; exact hdisj_fr za (hZ_sub hza) ⟨subset_closure hza, hni⟩⟩
  have hb : (Ω ∩ (Ω \ Z)).Nonempty := ⟨zb, hzb.1, hzb⟩
  obtain ⟨_, _, ⟨_, hwi⟩, ⟨_, hwn⟩⟩ :=
    hΩc.isPreconnected (Ω ∩ interior Z) (Ω \ Z) h1_open hZ_rel_closed hcov ha hb
  exact hwn (interior_subset hwi)

private lemma vol_ac_muχ {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) :
    (volume.restrict Ω) ≪ μχ D := by
  obtain ⟨χ_lo, hχ_lo, hχ_bd⟩ := exists_chi_min hΩ D
  exact Measure.AbsolutelyContinuous.mk fun s hs h0 => by
    unfold μχ at h0
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs] at h0
    have hle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * volume (s ∩ Ω) ≤
        ∫⁻ z in s ∩ Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (hs.inter hΩ.1.measurableSet) fun z hz =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hχ_bd z (subset_closure hz.2)) (by positivity))
    have hv0 := (mul_eq_zero.mp (le_antisymm (hle.trans_eq h0) bot_le)).resolve_left
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rwa [Measure.restrict_apply hs]

private lemma wFun_pos_of_not_zero {Ω : Set ℂ} (D : WeightData Ω) {z : ℂ}
    (hz : z ∈ Ω) (hnz : ∀ i : Fin D.N, z ≠ D.zs i) : 0 < wFun D z := by
  unfold wFun; apply inv_pos.mpr; apply mul_pos (D.hk_pos z (subset_closure hz))
  by_contra h0'; have hP0 : ‖D.P z‖ = 0 := by nlinarith [sq_nonneg ‖D.P z‖]
  by_cases hfar : ∀ i, D.r ≤ dist z (D.zs i)
  · linarith [D.hP_far z (subset_closure hz) hfar, D.hc_f_pos, hP0]
  · push Not at hfar; obtain ⟨i, hi⟩ := hfar
    have hlb := (D.hP_near i z (Metric.mem_closedBall.mpr hi.le)).1
    rw [hP0] at hlb
    have hd0 : ‖z - D.zs i‖ = 0 := le_antisymm (by nlinarith [hlb, D.hc_lo_pos]) (norm_nonneg _)
    exact hnz i (sub_eq_zero.mp (norm_eq_zero.mp hd0))

private lemma vol_ac_muw_away {Ω : Set ℂ} (_hΩ : SmoothDom Ω) (D : WeightData Ω)
    {K : Set ℂ} (hKm : MeasurableSet K) (hK_Ω : K ⊆ Ω)
    {M_inv : ℝ} (hMinv_nn : 0 ≤ M_inv)
    (hMinv : ∀ z ∈ K, (wFun D z)⁻¹ ≤ M_inv)
    (hK_nz : ∀ z ∈ K, ∀ i : Fin D.N, z ≠ D.zs i) :
    (volume.restrict K) ≪ μw D :=
  Measure.AbsolutelyContinuous.mk fun s hs h0 => by
    unfold μw at h0
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs] at h0
    have hsub : s ∩ K ⊆ s ∩ Ω := Set.inter_subset_inter_right s hK_Ω
    have h0' : ∫⁻ z in s ∩ K, ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z) = 0 :=
      le_antisymm ((lintegral_mono_set hsub).trans_eq h0) bot_le
    have hw_lo : 0 < (2 * Real.pi)⁻¹ * (M_inv + 1)⁻¹ := by positivity
    have hle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * (M_inv + 1)⁻¹) * volume (s ∩ K) ≤
        ∫⁻ z in s ∩ K, ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (hs.inter hKm) fun z hz => by
        have hw_p := wFun_pos_of_not_zero D (hK_Ω hz.2) (hK_nz z hz.2)
        have hw_ge : (M_inv + 1)⁻¹ ≤ wFun D z := by
          have := inv_anti₀ (inv_pos.mpr hw_p) (show (wFun D z)⁻¹ ≤ M_inv + 1 by linarith [hMinv z hz.2])
          rwa [inv_inv] at this
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw_ge (by positivity))
    have hv0 := (mul_eq_zero.mp (le_antisymm (hle.trans_eq h0') bot_le)).resolve_left
      (ENNReal.ofReal_pos.mpr hw_lo).ne'
    rwa [Measure.restrict_apply hs]

/-- Cauchy–Schwarz bound for `∫_Ω |g z * u(j, z)|` (`j = 1` or `2`) when `g` vanishes near `range D.zs`. -/
private lemma weak_grad_pair_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {g : ℂ → ℝ} (hg_m : AEStronglyMeasurable g (volume.restrict Ω))
    {K : Set ℂ} (hKm : MeasurableSet K) (hK_Ω : K ⊆ Ω)
    (hg_zero : ∀ z ∈ Ω, z ∉ K → g z = 0)
    (hg_l2 : IntegrableOn (fun z => g z ^ 2) Ω)
    {M_inv : ℝ} (hMinv_nn : 0 ≤ M_inv)
    (hMinv : ∀ z ∈ K, (wFun D z)⁻¹ ≤ M_inv)
    (hK_nz : ∀ z ∈ K, ∀ i : Fin D.N, z ≠ D.zs i)
    {j : Fin 3} (hj : j = 1 ∨ j = 2) (u : XSub hΩ D) :
    IntegrableOn (fun z => g z * u.1 (j, z)) Ω ∧
    ∫ z in Ω, |g z * u.1 (j, z)| ≤ Real.sqrt (2 * Real.pi * M_inv * ∫ z in Ω, g z ^ 2) * ‖u‖ := by
  have hle_j : Measure.map (Prod.mk j) (μw D) ≤ μtot D := by
    rcases hj with rfl | rfl
    · exact Measure.le_add_right (Measure.le_add_left le_rfl)
    · exact Measure.le_add_left le_rfl
  have hu_w_l2 : MemLp (fun z => u.1 (j, z)) 2 (μw D) := by
    have h0 : MemLp u.1 2 (Measure.map (Prod.mk j) (μw D)) := (Lp.memLp u.1).mono_measure hle_j
    have hm : Measurable (Prod.mk j : ℂ → Fin 3 × ℂ) := measurable_const.prodMk measurable_id
    exact h0.comp_of_map hm.aemeasurable
  have hq_nn : ∀ z ∈ Ω, 0 ≤ wFun D z := fun z hz => by
    unfold wFun; exact inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
  have hq_int : Integrable (fun z => (u.1 (j, z)) ^ 2) (μw D) := hu_w_l2.integrable_sq
  have hdm : Measurable (fun z : ℂ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_wFun D))
  have hwu_int : IntegrableOn (fun z => (2 * Real.pi)⁻¹ * wFun D z * u.1 (j, z) ^ 2) Ω := by
    unfold μw at hq_int
    have h2 := (integrable_withDensity_iff_integrable_smul₀' hdm.aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hq_int
    exact h2.congr ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
      dsimp only [Function.comp_apply, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hq_nn z hz))])
  have hwu_le : ∫ z in Ω, (2 * Real.pi)⁻¹ * wFun D z * u.1 (j, z) ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 : ∫ z, u.1 (j, z) ^ 2 ∂μw D = ∫ z in Ω, (2 * Real.pi)⁻¹ * wFun D z * u.1 (j, z) ^ 2 := by
      unfold μw; rw [integral_withDensity_eq_integral_toReal_smul hdm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by
        rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hq_nn z hz)), smul_eq_mul]
    rw [← h1]
    calc ∫ z, u.1 (j, z) ^ 2 ∂μw D
        = ∫ p, u.1 p ^ 2 ∂(Measure.map (Prod.mk j) (μw D)) :=
            (integral_map (measurable_const.prodMk measurable_id).aemeasurable
              ((Lp.memLp u.1).mono_measure hle_j).integrable_sq.aestronglyMeasurable).symm
      _ ≤ ∫ p, u.1 p ^ 2 ∂(μtot D) :=
            integral_mono_measure hle_j (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Lp.memLp u.1).integrable_sq
      _ = ‖u‖ ^ 2 := by
            change _ = ‖u.1‖ ^ 2; rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by simp [pow_two])
  have hg_w_int : IntegrableOn (fun z => 2 * Real.pi * M_inv * g z ^ 2) Ω := hg_l2.const_mul _
  have hpos_ac : (volume.restrict K) ≪ μw D := vol_ac_muw_away hΩ D hKm hK_Ω hMinv_nn hMinv hK_nz
  have hgu_meas : AEStronglyMeasurable (fun z => g z * u.1 (j, z)) (volume.restrict Ω) := by
    have hm_k : AEStronglyMeasurable (fun z => g z * u.1 (j, z)) (volume.restrict K) :=
      (hg_m.mono_measure (Measure.restrict_mono hK_Ω le_rfl)).mul (hu_w_l2.aestronglyMeasurable.mono_ac hpos_ac)
    have h_ind := (aestronglyMeasurable_indicator_iff hKm).mpr hm_k
    exact (h_ind.mono_measure (Measure.restrict_le_self)).congr (by
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
      by_cases hk : z ∈ K
      · simp [hk]
      · simp [hk, hg_zero z hz hk])
  have ham_pt : ∀ (t : ℝ), 0 < t → ∀ z ∈ Ω, |g z * u.1 (j, z)| ≤
      (1 / (2 * t)) * (2 * Real.pi * M_inv * g z ^ 2) + (t / 2) * ((2 * Real.pi)⁻¹ * wFun D z * u.1 (j, z) ^ 2) :=
    fun t ht z hz => by
      by_cases hk : z ∈ K
      · rw [abs_mul]
        have hw_p := wFun_pos_of_not_zero D hz (hK_nz z hk)
        have ham := sq_nonneg (Real.sqrt (t⁻¹ * (2 * Real.pi / wFun D z)) * |g z| -
          Real.sqrt (t * ((2 * Real.pi)⁻¹ * wFun D z)) * |u.1 (j, z)|)
        have hp : Real.sqrt (t⁻¹ * (2 * Real.pi / wFun D z)) * Real.sqrt (t * ((2 * Real.pi)⁻¹ * wFun D z)) = 1 := by
          rw [← Real.sqrt_mul (by positivity),
              show t⁻¹ * (2 * Real.pi / wFun D z) * (t * ((2 * Real.pi)⁻¹ * wFun D z)) = 1 by
                field_simp [ht.ne', Real.pi_ne_zero, hw_p.ne'], Real.sqrt_one]
        have hs1 := Real.sq_sqrt (show 0 ≤ t⁻¹ * (2 * Real.pi / wFun D z) by positivity)
        have hs2 := Real.sq_sqrt (show 0 ≤ t * ((2 * Real.pi)⁻¹ * wFun D z) by positivity)
        have h1 : 2 * |g z| * |u.1 (j, z)| ≤ t⁻¹ * (2 * Real.pi / wFun D z) * g z ^ 2 +
            t * ((2 * Real.pi)⁻¹ * wFun D z) * u.1 (j, z) ^ 2 := by
          have hg2 : |g z| ^ 2 = g z ^ 2 := sq_abs _
          have hu2 : |u.1 (j, z)| ^ 2 = u.1 (j, z) ^ 2 := sq_abs _
          have hexp : 0 ≤ t⁻¹ * (2 * Real.pi / wFun D z) * g z ^ 2 +
              t * ((2 * Real.pi)⁻¹ * wFun D z) * u.1 (j, z) ^ 2 - 2 * |g z| * |u.1 (j, z)| := by
            calc _ = (Real.sqrt (t⁻¹ * (2 * Real.pi / wFun D z)) * |g z| -
                    Real.sqrt (t * ((2 * Real.pi)⁻¹ * wFun D z)) * |u.1 (j, z)|) ^ 2 := by
                  rw [sub_sq, mul_pow, mul_pow, hs1, hs2, hg2, hu2]
                  have hmid : 2 * (Real.sqrt (t⁻¹ * (2 * Real.pi / wFun D z)) * |g z|) *
                      (Real.sqrt (t * ((2 * Real.pi)⁻¹ * wFun D z)) * |u.1 (j, z)|) =
                      2 * |g z| * |u.1 (j, z)| := by
                    have hr : Real.sqrt (t⁻¹ * (2 * Real.pi / wFun D z)) *
                        Real.sqrt (t * ((2 * Real.pi)⁻¹ * wFun D z)) = 1 := hp
                    calc _ = 2 * |g z| * |u.1 (j, z)| * (Real.sqrt (t⁻¹ * (2 * Real.pi / wFun D z)) *
                            Real.sqrt (t * ((2 * Real.pi)⁻¹ * wFun D z))) := by ring
                      _ = 2 * |g z| * |u.1 (j, z)| := by rw [hr, mul_one]
                  linarith
              _ ≥ 0 := sq_nonneg _
          linarith
        have h2 : t⁻¹ * (2 * Real.pi / wFun D z) * g z ^ 2 ≤ t⁻¹ * (2 * Real.pi * M_inv * g z ^ 2) := by
          have h2' : 2 * Real.pi / wFun D z * g z ^ 2 ≤ 2 * Real.pi * M_inv * g z ^ 2 := by
            rw [div_eq_mul_inv, mul_assoc, mul_assoc (2 * Real.pi)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hMinv z hk) (sq_nonneg _)) (by positivity : 0 ≤ 2 * Real.pi)
          have h3' := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ t⁻¹)
          linarith
        have h3 : t⁻¹ / 2 = 1 / (2 * t) := by ring
        have h4 : (1 / (2 * t)) * (2 * Real.pi * M_inv * g z ^ 2) = (t⁻¹ / 2) * (2 * Real.pi * M_inv * g z ^ 2) := by rw [h3]
        linarith
      · simp [hg_zero z hz hk]
        have := hq_nn z hz; positivity
  have hgu_int : IntegrableOn (fun z => g z * u.1 (j, z)) Ω :=
    ((hg_w_int.const_mul (1 / (2 * (1 : ℝ)))).add (hwu_int.const_mul ((1 : ℝ) / 2))).mono' hgu_meas
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
        rw [Real.norm_eq_abs]; exact ham_pt 1 one_pos z hz)
  refine ⟨hgu_int, ?_⟩
  set A := 2 * Real.pi * M_inv * ∫ z in Ω, g z ^ 2
  have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  by_cases hu0 : ‖u‖ = 0
  · have heq0 : u = 0 := norm_eq_zero.mp hu0
    have hae0 : ∀ᵐ z ∂(volume.restrict K), u.1 (j, z) = 0 := by
      have : u.1 = 0 := by rw [heq0]; rfl
      rw [this]
      exact hpos_ac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
        (ae_mono hle_j (Lp.coeFn_zero ℝ 2 (μtot D))))
    rw [hu0, mul_zero]
    have hz : ∫ z in Ω, |g z * u.1 (j, z)| = 0 := by
      have h1 : ∫ z in Ω, |g z * u.1 (j, z)| = ∫ z in K, |g z * u.1 (j, z)| := by
        rw [← integral_indicator hΩ.1.measurableSet, ← integral_indicator hKm]
        congr 1; ext z
        by_cases hk : z ∈ K
        · simp [hk, hK_Ω hk]
        · by_cases hΩz : z ∈ Ω
          · simp [hk, hΩz, hg_zero z hΩz hk]
          · simp [hk, hΩz]
      rw [h1]; exact integral_eq_zero_of_ae (hae0.mono fun z hz => by simp [hz])
    exact hz.le
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ := ε / ‖u‖
    have hδ : 0 < δ := div_pos hε hu_pos
    let t := (Real.sqrt A + δ) / ‖u‖
    have ht_pos : 0 < t := by positivity
    have hi := integral_mono_ae hgu_int.abs ((hg_w_int.const_mul (1 / (2 * t))).add (hwu_int.const_mul (t / 2)))
      ((ae_restrict_mem hΩ.1.measurableSet).mono (ham_pt t ht_pos))
    have hadd := MeasureTheory.integral_add (hg_w_int.const_mul (1 / (2 * t))) (hwu_int.const_mul (t / 2))
    rw [integral_const_mul, integral_const_mul] at hadd
    have hle1 : ∫ z in Ω, |g z * u.1 (j, z)| ≤ (1 / (2 * t)) * A + (t / 2) * ∫ z in Ω, (2 * Real.pi)⁻¹ * wFun D z * u.1 (j, z) ^ 2 := by
      have hhi : ∫ z in Ω, |g z * u.1 (j, z)| ≤ ∫ z in Ω, (1 / (2 * t) * (2 * Real.pi * M_inv * g z ^ 2) + t / 2 * ((2 * Real.pi)⁻¹ * wFun D z * u.1 (j, z) ^ 2)) := hi
      have hadd' : ∫ z in Ω, (1 / (2 * t) * (2 * Real.pi * M_inv * g z ^ 2) + t / 2 * ((2 * Real.pi)⁻¹ * wFun D z * u.1 (j, z) ^ 2)) =
          1 / (2 * t) * A + t / 2 * ∫ z in Ω, (2 * Real.pi)⁻¹ * wFun D z * u.1 (j, z) ^ 2 := by
        rw [hadd, show 2 * Real.pi * M_inv * ∫ a in Ω, g a ^ 2 = A from rfl, integral_const_mul]
      exact hhi.trans_eq hadd'
    have hbd2 : (1 / (2 * t)) * A + (t / 2) * ‖u‖ ^ 2 ≤ Real.sqrt A * ‖u‖ + ε := by
      have hA_le : A ≤ (Real.sqrt A + δ) ^ 2 := by nlinarith [Real.sq_sqrt hA_nn, Real.sqrt_nonneg A, hδ]
      have hstep : (1 / (2 * t)) * A + (t / 2) * ‖u‖ ^ 2 ≤ Real.sqrt A * ‖u‖ + δ * ‖u‖ := by
        dsimp [t]; field_simp [hu_pos.ne', (by positivity : Real.sqrt A + δ ≠ 0)]
        have h1 : ‖(u : HSpace D)‖ * A ≤ ‖(u : HSpace D)‖ * (Real.sqrt A + δ) ^ 2 :=
          mul_le_mul_of_nonneg_left hA_le hu_pos.le
        linarith only [h1]
      have hδu : δ * ‖u‖ = ε := div_mul_cancel₀ ε hu_pos.ne'
      linarith
    exact hle1.trans (by linarith [mul_le_mul_of_nonneg_left hwu_le (by positivity : 0 ≤ t / 2), hbd2])

/-- Integration by parts for `comp1 f, comp2 f` of any `f ∈ XSub hΩ D` against a smooth
    compactly supported function `g` vanishing on `range D.zs`. -/
lemma weak_grad_XSub_ibp {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {g : ℂ → ℝ} (hg_cd : ContDiff ℝ smTop g) (hg_cs : HasCompactSupport g) (hg_ts : tsupport g ⊆ Ω)
    (hg_nz : ∀ i : Fin D.N, D.zs i ∉ tsupport g)
    (f : XSub hΩ D) :
    ∫ z in Ω, g z * comp1 f.1 z = -∫ z in Ω, dx g z * comp0 f.1 z ∧
    ∫ z in Ω, g z * comp2 f.1 z = -∫ z in Ω, dy g z * comp0 f.1 z := by
  obtain ⟨χ_lo, hχ_lo, hχ_bd⟩ := exists_chi_min hΩ D
  have hK_c : IsCompact (tsupport g) := hg_cs.isCompact
  have hKm : MeasurableSet (tsupport g) := (isClosed_tsupport g).measurableSet
  obtain ⟨M0, hM0⟩ := hK_c.exists_bound_of_continuousOn
    (D.hk_cd.continuous.mul (D.hP_cd.continuous.norm.pow 2)).continuousOn
  let M_inv : ℝ := max M0 0
  have hMinv_nn : 0 ≤ M_inv := le_max_right _ _
  have hMinv : ∀ z ∈ tsupport g, (wFun D z)⁻¹ ≤ M_inv := fun z hz => by
    unfold wFun; rw [inv_inv]
    exact (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hM0 z hz : |D.k z * ‖D.P z‖ ^ 2| ≤ M0).trans (le_max_left _ _))
  have hK_nz : ∀ z ∈ tsupport g, ∀ i : Fin D.N, z ≠ D.zs i := fun z hz i heq => hg_nz i (heq ▸ hz)
  have hg_zero : ∀ z ∈ Ω, z ∉ tsupport g → g z = 0 := fun z _ h => image_eq_zero_of_notMem_tsupport h
  have hg_l2 : IntegrableOn (fun z => g z ^ 2) Ω :=
    ((hg_cd.continuous.pow 2).continuousOn.integrableOn_compact hΩ.2.2.1).mono_set subset_closure
  have hac : (volume.restrict Ω) ≪ μχ D := vol_ac_muχ hΩ D
  have hfr_g : ∀ z ∈ frontier Ω, g z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => hz.2 (by rw [hΩ.1.interior_eq]; exact hg_ts hm)
  have hibp_dir : ∀ (j : Fin 3) (dj : (ℂ → ℝ) → ℂ → ℝ), (j = 1 ∨ j = 2) →
      Continuous (dj g) →
      (∀ (V : ℂ → ℝ), ContDiff ℝ smTop V → ∀ z, packGrad V (j, z) = dj V z) →
      (∀ (V : ℂ → ℝ), ContDiff ℝ smTop V → ∫ z in Ω, g z * dj V z = -∫ z in Ω, dj g z * V z) →
      ∫ z in Ω, g z * f.1 (j, z) = -∫ z in Ω, dj g z * comp0 f.1 z := fun j dj hj hdj_c hpg hibp_c => by
    let C_L : ℝ := Real.sqrt (2 * Real.pi * M_inv * ∫ z in Ω, g z ^ 2)
    have hbd_L : ∀ u : XSub hΩ D, IntegrableOn (fun z => g z * u.1 (j, z)) Ω ∧
        |∫ z in Ω, g z * u.1 (j, z)| ≤ C_L * ‖u‖ := fun u => by
      obtain ⟨hi, h⟩ := weak_grad_pair_bound hΩ D hg_cd.continuous.aestronglyMeasurable hKm hg_ts hg_zero hg_l2 hMinv_nn hMinv hK_nz hj u
      exact ⟨hi, abs_integral_le_integral_abs.trans h⟩
    have hL_add : ∀ u v : XSub hΩ D, ∫ z in Ω, g z * (u + v).1 (j, z) =
        (∫ z in Ω, g z * u.1 (j, z)) + ∫ z in Ω, g z * v.1 (j, z) := fun u v => by
      have hpos_ac := vol_ac_muw_away hΩ D hKm hg_ts hMinv_nn hMinv hK_nz
      have hle_j : Measure.map (Prod.mk j) (μw D) ≤ μtot D := by
        rcases hj with rfl | rfl
        · exact Measure.le_add_right (Measure.le_add_left le_rfl)
        · exact Measure.le_add_left le_rfl
      have hae : ∀ᵐ z ∂(volume.restrict (tsupport g)), (u + v).1 (j, z) = u.1 (j, z) + v.1 (j, z) :=
        hpos_ac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
          (ae_mono hle_j (Lp.coeFn_add u.1 v.1)))
      have hcongr : ∫ z in Ω, g z * (u + v).1 (j, z) =
          ∫ z in Ω, (g z * u.1 (j, z) + g z * v.1 (j, z)) :=
        integral_congr_ae ((ae_restrict_of_ae ((ae_restrict_iff' hKm).mp hae)).mono fun z hz => by
          dsimp only
          by_cases hk : z ∈ tsupport g
          · have h' := hz hk; change (u + v).1 (j, z) = u.1 (j, z) + v.1 (j, z) at h'; rw [h', mul_add]
          · simp [image_eq_zero_of_notMem_tsupport hk])
      rw [hcongr, integral_add (hbd_L u).1 (hbd_L v).1]
    have hL_smul : ∀ (c : ℝ) (u : XSub hΩ D), ∫ z in Ω, g z * (c • u).1 (j, z) =
        c * ∫ z in Ω, g z * u.1 (j, z) := fun c u => by
      have hpos_ac := vol_ac_muw_away hΩ D hKm hg_ts hMinv_nn hMinv hK_nz
      have hle_j : Measure.map (Prod.mk j) (μw D) ≤ μtot D := by
        rcases hj with rfl | rfl
        · exact Measure.le_add_right (Measure.le_add_left le_rfl)
        · exact Measure.le_add_left le_rfl
      have hae : ∀ᵐ z ∂(volume.restrict (tsupport g)), (c • u).1 (j, z) = c * u.1 (j, z) :=
        hpos_ac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
          (ae_mono hle_j (Lp.coeFn_smul c u.1)))
      have hcongr : ∫ z in Ω, g z * (c • u).1 (j, z) =
          ∫ z in Ω, c * (g z * u.1 (j, z)) :=
        integral_congr_ae ((ae_restrict_of_ae ((ae_restrict_iff' hKm).mp hae)).mono fun z hz => by
          dsimp only
          by_cases hk : z ∈ tsupport g
          · have h' := hz hk; change (c • u).1 (j, z) = c * u.1 (j, z) at h'; rw [h']; ring
          · simp [image_eq_zero_of_notMem_tsupport hk])
      rw [hcongr, integral_const_mul]
    let L_clm : XSub hΩ D →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun u => ∫ z in Ω, g z * u.1 (j, z)
        map_add' := hL_add
        map_smul' := fun c u => by simpa [smul_eq_mul] using hL_smul c u }
      C_L (fun u => by simpa [Real.norm_eq_abs] using (hbd_L u).2)
    -- Right-hand side CLM: `u ↦ -∫_Ω dj g * comp0 u`
    obtain ⟨Md, hMd⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hdj_c.continuousOn
    let M_d : ℝ := max Md 0
    have hMd_bd : ∀ z ∈ Ω, |dj g z| ≤ M_d := fun z hz =>
      (by simpa [Real.norm_eq_abs] using hMd z (subset_closure hz) : |dj g z| ≤ Md).trans (le_max_left _ _)
    have hR_int : ∀ u : XSub hΩ D, IntegrableOn (fun z => dj g z * comp0 u.1 z) Ω ∧
        |∫ z in Ω, dj g z * comp0 u.1 z| ≤ M_d * (Real.sqrt (2 * Real.pi * (volume Ω).toReal / χ_lo) * ‖u‖) := fun u => by
      obtain ⟨hi0, hbd0⟩ := setIntegral_abs_comp0_le hΩ D hχ_lo hχ_bd hΩ.1.measurableSet (Set.Subset.refl Ω) u.1
      rw [show 2 * Real.pi / χ_lo * (volume Ω).toReal = 2 * Real.pi * (volume Ω).toReal / χ_lo by ring] at hbd0
      have hi : IntegrableOn (fun z => dj g z * comp0 u.1 z) Ω :=
        (hi0.norm.const_mul M_d).mono' (hdj_c.aestronglyMeasurable.mul hi0.aestronglyMeasurable)
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hMd_bd z hz) (abs_nonneg _))
      have hb : |∫ z in Ω, dj g z * comp0 u.1 z| ≤ M_d * ∫ z in Ω, |comp0 u.1 z| :=
        abs_integral_le_integral_abs.trans ((integral_mono_ae hi.abs (hi0.abs.const_mul M_d)
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
            change |dj g z * comp0 u.1 z| ≤ M_d * |comp0 u.1 z|; rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hMd_bd z hz) (abs_nonneg _))).trans_eq (integral_const_mul _ _))
      exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_left hbd0 (le_max_right _ _))⟩
    have hR_add : ∀ u v : XSub hΩ D, (-∫ z in Ω, dj g z * comp0 (u + v).1 z) =
        (-∫ z in Ω, dj g z * comp0 u.1 z) + (-∫ z in Ω, dj g z * comp0 v.1 z) := fun u v => by
      have hae : ∀ᵐ z ∂(volume.restrict Ω), comp0 (u + v).1 z = comp0 u.1 z + comp0 v.1 z :=
        hac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
          (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (Lp.coeFn_add u.1 v.1)))
      have hcongr : ∫ z in Ω, dj g z * comp0 (u + v).1 z =
          ∫ z in Ω, (dj g z * comp0 u.1 z + dj g z * comp0 v.1 z) :=
        integral_congr_ae (hae.mono fun z hz => by
          dsimp only; change comp0 (u + v).1 z = comp0 u.1 z + comp0 v.1 z at hz; rw [hz, mul_add])
      rw [hcongr, integral_add (hR_int u).1 (hR_int v).1]; ring
    have hR_smul : ∀ (c : ℝ) (u : XSub hΩ D), (-∫ z in Ω, dj g z * comp0 (c • u).1 z) =
        c * (-∫ z in Ω, dj g z * comp0 u.1 z) := fun c u => by
      have hae : ∀ᵐ z ∂(volume.restrict Ω), comp0 (c • u).1 z = c * comp0 u.1 z :=
        hac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
          (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (Lp.coeFn_smul c u.1)))
      have hcongr : ∫ z in Ω, dj g z * comp0 (c • u).1 z =
          ∫ z in Ω, c * (dj g z * comp0 u.1 z) :=
        integral_congr_ae (hae.mono fun z hz => by
          dsimp only; change comp0 (c • u).1 z = c * comp0 u.1 z at hz; rw [hz]; ring)
      rw [hcongr, integral_const_mul]; ring
    let R_clm : XSub hΩ D →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun u => -∫ z in Ω, dj g z * comp0 u.1 z
        map_add' := hR_add
        map_smul' := fun c u => by simpa [smul_eq_mul] using hR_smul c u }
      (M_d * Real.sqrt (2 * Real.pi * (volume Ω).toReal / χ_lo))
      (fun u => by simpa [Real.norm_eq_abs, mul_assoc] using (hR_int u).2)
    have hclosed : IsClosed {u : XSub hΩ D | L_clm u = R_clm u} :=
      isClosed_eq L_clm.continuous R_clm.continuous
    have hdense : f ∈ closure {u : XSub hΩ D | u.1 ∈ testSub hΩ D} := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.mp f.2 ε hε
      exact ⟨⟨w, Submodule.le_topologicalClosure _ hw⟩, hw, hwd⟩
    have hsub : {u : XSub hΩ D | u.1 ∈ testSub hΩ D} ⊆ {u : XSub hΩ D | L_clm u = R_clm u} := by
      rintro u ⟨V, hV, huV⟩
      have heq_u : u.1 = embedTest hΩ D V hV := huV
      change ∫ z in Ω, g z * u.1 (j, z) = -∫ z in Ω, dj g z * comp0 u.1 z
      rw [heq_u]
      have hpos_ac := vol_ac_muw_away hΩ D hKm hg_ts hMinv_nn hMinv hK_nz
      have hle_j : Measure.map (Prod.mk j) (μw D) ≤ μtot D := by
        rcases hj with rfl | rfl
        · exact Measure.le_add_right (Measure.le_add_left le_rfl)
        · exact Measure.le_add_left le_rfl
      have h1 : ∀ᵐ z ∂(volume.restrict Ω), g z * embedTest hΩ D V hV (j, z) = g z * dj V z := by
        have hae := hpos_ac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
          (ae_mono hle_j (memLp_packGrad hΩ D hV).coeFn_toLp))
        have h1' : ∀ᵐ z ∂volume, z ∈ tsupport g → embedTest hΩ D V hV (j, z) = packGrad V (j, z) :=
          (ae_restrict_iff' hKm).mp hae
        exact (ae_restrict_of_ae h1').mono fun z hz => by
          by_cases hk : z ∈ tsupport g
          · rw [hz hk, hpg V hV.1 z]
          · simp [image_eq_zero_of_notMem_tsupport hk]
      have h2 : ∀ᵐ z ∂(volume.restrict Ω), dj g z * comp0 (embedTest hΩ D V hV) z = dj g z * V z :=
        Filter.Eventually.mono (hac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
          (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (memLp_packGrad hΩ D hV).coeFn_toLp)))
          fun z hz => by
            dsimp only [id_eq] at hz
            change dj g z * (memLp_packGrad hΩ D hV).toLp (packGrad V) (0, z) = _; rw [hz]; rfl
      rw [integral_congr_ae h1, integral_congr_ae h2]
      exact hibp_c V hV.1
    exact closure_minimal hsub hclosed hdense
  exact ⟨hibp_dir 1 dx (Or.inl rfl) (contDiff_dx hg_cd).continuous (fun _ _ _ => rfl)
      (fun V hV => integral_mul_dx_eq_neg hΩ hg_cd hV fun z hz => by rw [hfr_g z hz, zero_mul]),
    hibp_dir 2 dy (Or.inr rfl) (contDiff_dy hg_cd).continuous (fun _ _ _ => rfl)
      (fun V hV => integral_mul_dy_eq_neg hΩ hg_cd hV fun z hz => by rw [hfr_g z hz, zero_mul])⟩

private lemma dx_zero_of_ev_zero {f : ℂ → ℝ} {z : ℂ} (h : ∀ᶠ w in 𝓝 z, f w = 0) : dx f z = 0 := by
  have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => z + (t : ℂ)) := continuous_const.add Complex.continuous_ofReal
    simpa using hc.tendsto 0
  have h1 : (fun t : ℝ => f (z + (t : ℂ))) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := ht.eventually h
  change deriv (fun t : ℝ => f (z + (t : ℂ))) 0 = 0
  rw [h1.deriv_eq, deriv_const]

private lemma dy_zero_of_ev_zero {f : ℂ → ℝ} {z : ℂ} (h : ∀ᶠ w in 𝓝 z, f w = 0) : dy f z = 0 := by
  have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => z + Complex.I * (t : ℂ)) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    simpa using hc.tendsto 0
  have h1 : (fun t : ℝ => f (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := ht.eventually h
  change deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 = 0
  rw [h1.deriv_eq, deriv_const]

private lemma tsupport_dx_subset (f : ℂ → ℝ) : tsupport (dx f) ⊆ tsupport f :=
  closure_minimal (fun w hw => by
    by_contra h; exact hw (dx_zero_of_ev_zero
      (Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds h)
        fun _ hu => image_eq_zero_of_notMem_tsupport hu))) (isClosed_tsupport f)

private lemma tsupport_dy_subset (f : ℂ → ℝ) : tsupport (dy f) ⊆ tsupport f :=
  closure_minimal (fun w hw => by
    by_contra h; exact hw (dy_zero_of_ev_zero
      (Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds h)
        fun _ hu => image_eq_zero_of_notMem_tsupport hu))) (isClosed_tsupport f)

/-- Convergence of the cluster degree sum `2π ∑_{i ∈ S n} d n i` along a sequence of
    weighted spaces whose weight functions `χ_n, w_n` converge uniformly on `tsupport ζ` / annulus `K`
    and whose scalar fields `comp0 Y_n + Hε_n` converge weakly in `L²(Ω)` against `C^∞_c(Ω)`. -/
theorem cluster_flux_tendsto {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {z₀ : ℂ} {r_in r_out : ℝ} (hr_in : 0 < r_in) (hr_lt : r_in < r_out)
    (hball_sub : Metric.closedBall z₀ r_out ⊆ Ω)
    {ζ : ℂ → ℝ} (hζ_cd : ContDiff ℝ smTop ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_ts : tsupport ζ ⊆ Metric.ball z₀ r_out)
    (hζ_one : ∀ z ∈ Metric.ball z₀ r_in, ζ z = 1)
    {χ_lim w_lim Y_lim : ℂ → ℝ} {h_val : ℝ}
    (hχ_lim : ContDiff ℝ smTop χ_lim)
    (hw_lim_cd : ∀ z ∈ Metric.closedBall z₀ r_out \ Metric.ball z₀ r_in, ContDiffAt ℝ smTop w_lim z)
    (hY_lim_i : IntegrableOn Y_lim Ω)
    (D : ℕ → WeightData Ω)
    (hζ_tf : ∀ n, IsTestFun (D n) ζ)
    (Hε : ℕ → ℂ → ℝ) (hHε : ∀ n, ContinuousOn (Hε n) (closure Ω))
    (uH : ∀ n, XSub hΩ (D n))
    (huH : ∀ n (V : XSub hΩ (D n)), @inner ℝ (XSub hΩ (D n)) _ (uH n) V = ∫ z, Hε n z * comp0 V.1 z ∂μχ (D n))
    (d : ∀ n, Fin (D n).N → ℤ)
    (S : ∀ n, Finset (Fin (D n).N))
    (hζ_S : ∀ n, (∀ i ∈ S n, ζ ((D n).zs i) = 1) ∧ (∀ j ∈ (S n)ᶜ, ζ ((D n).zs j) = 0))
    (hD_nz : ∀ n (i : Fin (D n).N), (D n).zs i ∉ Metric.closedBall z₀ r_out \ Metric.ball z₀ r_in)
    (C_Y : ℝ) (hCY_nn : 0 ≤ C_Y)
    (hY_norm : ∀ n, ‖(∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n‖ ≤ C_Y)
    (χ_lo : ℝ) (hχ_lo : 0 < χ_lo) (hχ_bd : ∀ n, ∀ z ∈ closure Ω, χ_lo ≤ (D n).χ z)
    (M_w : ℝ) (hMw_nn : 0 ≤ M_w)
    (hinv_w_bd : ∀ n, ∀ z ∈ Metric.closedBall z₀ r_out \ Metric.ball z₀ r_in, (wFun (D n) z)⁻¹ ≤ M_w)
    (eχ ew eH : ℕ → ℝ) (heχ_nn : ∀ n, 0 ≤ eχ n) (hew_nn : ∀ n, 0 ≤ ew n)
    (heχ_t : Tendsto eχ atTop (𝓝 0)) (hew_t : Tendsto ew atTop (𝓝 0)) (heH_t : Tendsto eH atTop (𝓝 0))
    (hχ_conv : ∀ n, ∀ z ∈ tsupport ζ, |(D n).χ z - χ_lim z| ≤ eχ n)
    (hw_conv : ∀ n, ∀ z ∈ Metric.closedBall z₀ r_out \ Metric.ball z₀ r_in, |wFun (D n) z - w_lim z| ≤ ew n)
    (hH_conv : ∀ n, ∀ z ∈ closure Ω, |Hε n z - h_val| ≤ eH n)
    (hY0_w : ∀ g : ℂ → ℝ, ContDiff ℝ smTop g → HasCompactSupport g → tsupport g ⊆ Ω →
      Tendsto (fun n => ∫ z in Ω, g z * (comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z + Hε n z)) atTop
        (𝓝 (∫ z in Ω, g z * Y_lim z))) :
    Tendsto (fun n => 2 * Real.pi * ∑ i ∈ S n, (d n i : ℝ)) atTop
      (𝓝 (∫ z in Ω, (χ_lim z * ζ z * Y_lim z -
        (dx (fun z => w_lim z * dx ζ z) z + dy (fun z => w_lim z * dy ζ z) z) * Y_lim z))) := by
  let Y : ∀ n, XSub hΩ (D n) := fun n => (∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n
  let K : Set ℂ := Metric.closedBall z₀ r_out \ Metric.ball z₀ r_in
  have hKm : MeasurableSet K := measurableSet_closedBall.diff Metric.isOpen_ball.measurableSet
  have hK_c : IsCompact K := (isCompact_closedBall z₀ r_out).diff Metric.isOpen_ball
  have hK_Ω : K ⊆ Ω := Set.sdiff_subset.trans hball_sub
  have hζ_Ω : tsupport ζ ⊆ Ω := hζ_ts.trans (Metric.ball_subset_closedBall.trans hball_sub)
  have hdx_subζ : tsupport (dx ζ) ⊆ tsupport ζ := tsupport_dx_subset ζ
  have hdy_subζ : tsupport (dy ζ) ⊆ tsupport ζ := tsupport_dy_subset ζ
  have hd_ts_K : tsupport (dx ζ) ⊆ K ∧ tsupport (dy ζ) ⊆ K := by
    have hnot_in : ∀ z ∈ Metric.ball z₀ r_in, z ∉ tsupport (dx ζ) ∧ z ∉ tsupport (dy ζ) := fun z hz => by
      have hsub_c : ∀ {f : ℂ → ℝ}, (∀ w ∈ Metric.ball z₀ r_in, f w = 0) → z ∉ tsupport f := fun {f} hf hm => by
        have hdisj : Disjoint (Metric.ball z₀ r_in) (Function.support f) :=
          Set.disjoint_left.mpr fun w hw hws => hws (hf w hw)
        exact Set.disjoint_left.mp (hdisj.closure_right Metric.isOpen_ball) hz hm
      exact ⟨hsub_c fun w hw => by
          have h1 : ∀ᶠ u in 𝓝 w, ζ u = 1 :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds w (sub_pos.mpr (Metric.mem_ball.mp hw)))
              fun u hu => hζ_one u (by rw [Metric.mem_ball] at hu ⊢; linarith [dist_triangle u w z₀])
          have h2 : (fun t : ℝ => ζ (w + (t : ℂ))) =ᶠ[𝓝 0] (fun _ => (1 : ℝ)) := by
            have ht : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
              have hc : Continuous (fun t : ℝ => w + (t : ℂ)) := continuous_const.add Complex.continuous_ofReal
              simpa using hc.tendsto 0
            exact ht.eventually h1
          change deriv (fun t : ℝ => ζ (w + (t : ℂ))) 0 = 0; rw [h2.deriv_eq, deriv_const],
        hsub_c fun w hw => by
          have h1 : ∀ᶠ u in 𝓝 w, ζ u = 1 :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds w (sub_pos.mpr (Metric.mem_ball.mp hw)))
              fun u hu => hζ_one u (by rw [Metric.mem_ball] at hu ⊢; linarith [dist_triangle u w z₀])
          have h2 : (fun t : ℝ => ζ (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] (fun _ => (1 : ℝ)) := by
            have ht : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
              have hc : Continuous (fun t : ℝ => w + Complex.I * (t : ℂ)) :=
                continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
              simpa using hc.tendsto 0
            exact ht.eventually h1
          change deriv (fun t : ℝ => ζ (w + Complex.I * (t : ℂ))) 0 = 0; rw [h2.deriv_eq, deriv_const]⟩
    refine ⟨fun z hz => ⟨Metric.ball_subset_closedBall (hζ_ts (hdx_subζ hz)), fun hin => (hnot_in z hin).1 hz⟩,
      fun z hz => ⟨Metric.ball_subset_closedBall (hζ_ts (hdy_subζ hz)), fun hin => (hnot_in z hin).2 hz⟩⟩
  -- Build smooth compactly supported `g₁ = w_lim * dx ζ`, `g₂ = w_lim * dy ζ`
  let g₁ : ℂ → ℝ := fun z => w_lim z * dx ζ z
  let g₂ : ℂ → ℝ := fun z => w_lim z * dy ζ z
  have hg_cd_aux : ∀ {dζ : ℂ → ℝ}, ContDiff ℝ smTop dζ → tsupport dζ ⊆ K →
      ContDiff ℝ smTop (fun z => w_lim z * dζ z) ∧ HasCompactSupport (fun z => w_lim z * dζ z) ∧
      tsupport (fun z => w_lim z * dζ z) ⊆ K := fun {dζ} hdζ hsubK => by
    have hts : tsupport (fun z => w_lim z * dζ z) ⊆ tsupport dζ :=
      tsupport_mul_subset_right (f := w_lim) (g := dζ)
    have hcd : ContDiff ℝ smTop (fun z => w_lim z * dζ z) := by
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hz : z ∈ tsupport dζ
      · exact (hw_lim_cd z (hsubK hz)).mul hdζ.contDiffAt
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport dζ).isOpen_compl.mem_nhds hz) fun w hw => by
            simp [image_eq_zero_of_notMem_tsupport hw])
    exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact hK_c ((subset_tsupport _).trans (hts.trans hsubK)),
      hts.trans hsubK⟩
  obtain ⟨hg1_cd, hg1_cs, hg1_ts⟩ := hg_cd_aux (contDiff_dx hζ_cd) hd_ts_K.1
  obtain ⟨hg2_cd, hg2_cs, hg2_ts⟩ := hg_cd_aux (contDiff_dy hζ_cd) hd_ts_K.2
  have hK_nz : ∀ n z, z ∈ K → ∀ i : Fin (D n).N, z ≠ (D n).zs i := fun n z hz i heq => hD_nz n i (heq ▸ hz)
  have hg1_nz : ∀ n i, (D n).zs i ∉ tsupport g₁ := fun n i h => hD_nz n i (hg1_ts h)
  have hg2_nz : ∀ n i, (D n).zs i ∉ tsupport g₂ := fun n i h => hD_nz n i (hg2_ts h)
  have hfr_g1 : ∀ z ∈ frontier Ω, g₁ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => hz.2 (by rw [hΩ.1.interior_eq]; exact hK_Ω (hg1_ts hm))
  have hfr_g2 : ∀ z ∈ frontier Ω, g₂ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => hz.2 (by rw [hΩ.1.interior_eq]; exact hK_Ω (hg2_ts hm))
  -- Main limits from `hY0_w`
  have hlim_0 : Tendsto (fun n => ∫ z in Ω, χ_lim z * ζ z * (comp0 (Y n).1 z + Hε n z)) atTop
      (𝓝 (∫ z in Ω, χ_lim z * ζ z * Y_lim z)) :=
    hY0_w (fun z => χ_lim z * ζ z) (hχ_lim.mul hζ_cd)
      (hζ_cs.mul_left) ((tsupport_mul_subset_right (f := χ_lim) (g := ζ)).trans hζ_Ω)
  have hlim_g1_y : Tendsto (fun n => ∫ z in Ω, dx g₁ z * (comp0 (Y n).1 z + Hε n z)) atTop
      (𝓝 (∫ z in Ω, dx g₁ z * Y_lim z)) :=
    hY0_w (dx g₁) (contDiff_dx hg1_cd)
      (HasCompactSupport.of_support_subset_isCompact hK_c ((subset_tsupport _).trans ((tsupport_dx_subset g₁).trans hg1_ts)))
      ((tsupport_dx_subset g₁).trans (hg1_ts.trans hK_Ω))
  have hlim_g2_y : Tendsto (fun n => ∫ z in Ω, dy g₂ z * (comp0 (Y n).1 z + Hε n z)) atTop
      (𝓝 (∫ z in Ω, dy g₂ z * Y_lim z)) :=
    hY0_w (dy g₂) (contDiff_dy hg2_cd)
      (HasCompactSupport.of_support_subset_isCompact hK_c ((subset_tsupport _).trans ((tsupport_dy_subset g₂).trans hg2_ts)))
      ((tsupport_dy_subset g₂).trans (hg2_ts.trans hK_Ω))
  -- Vanishing `Hε n → h_val` integral against `dx g₁`, `dy g₂`
  have hlim_H1 : Tendsto (fun n => ∫ z in Ω, dx g₁ z * Hε n z) atTop (𝓝 0) := by
    have hz0 : ∫ z in Ω, dx g₁ z * h_val = 0 := by
      have := integral_mul_dx_eq_neg hΩ (f := fun _ => h_val) contDiff_const hg1_cd
        (fun z hz => by rw [show h_val * g₁ z = h_val * 0 by rw [hfr_g1 z hz], mul_zero])
      have hd0 : ∫ z in Ω, h_val * dx g₁ z = 0 := by
        have hdx0 : ∀ z, dx (fun _ : ℂ => h_val) z = 0 := fun z => by
          change deriv (fun _ : ℝ => h_val) 0 = 0; exact deriv_const 0 h_val
        simpa only [hdx0, zero_mul, integral_zero, neg_zero] using this
      rw [show (fun z => dx g₁ z * h_val) = fun z => h_val * dx g₁ z from funext fun _ => mul_comm _ _]; exact hd0
    have hvol_lt : volume Ω < ⊤ := (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top
    obtain ⟨Md1, hMd1⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (contDiff_dx hg1_cd).continuous.continuousOn
    refine squeeze_zero_norm (a := fun n => eH n * (max Md1 0 * (volume Ω).toReal)) (fun n => ?_)
      (by simpa using heH_t.mul_const (max Md1 0 * (volume Ω).toReal))
    have hiH : IntegrableOn (fun z => dx g₁ z * Hε n z) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dx hg1_cd).continuous.continuousOn.mul (hHε n))
    have hic : IntegrableOn (fun z => dx g₁ z * h_val) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dx hg1_cd).continuous.mul (continuous_const (y := h_val))).continuousOn
    have hsub : ∫ z in Ω, dx g₁ z * Hε n z = ∫ z in Ω, dx g₁ z * (Hε n z - h_val) := by
      have h1 : ∫ z in Ω, dx g₁ z * (Hε n z - h_val) =
          (∫ z in Ω, dx g₁ z * Hε n z) - ∫ z in Ω, dx g₁ z * h_val := by
        rw [show (fun z => dx g₁ z * (Hε n z - h_val)) = fun z => dx g₁ z * Hε n z - dx g₁ z * h_val from
          funext fun z => mul_sub _ _ _]
        exact MeasureTheory.integral_sub hiH hic
      rw [h1, hz0, sub_zero]
    rw [hsub]; refine (norm_integral_le_integral_norm _).trans ?_
    have hi_c : IntegrableOn (fun _ : ℂ => eH n * max Md1 0) Ω := integrableOn_const (hs := hvol_lt.ne)
    refine (integral_mono_ae ((hiH.sub hic).congr_fun (fun z _ => by dsimp only [Pi.sub_apply]; ring) hΩ.1.measurableSet).norm hi_c
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => ?_)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Measure.real]; ring)
    change ‖dx g₁ z * (Hε n z - h_val)‖ ≤ eH n * max Md1 0
    rw [Real.norm_eq_abs, abs_mul, mul_comm (eH n)]
    exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hMd1 z (subset_closure hz) : |dx g₁ z| ≤ Md1).trans (le_max_left _ _))
      (hH_conv n z (subset_closure hz)) (abs_nonneg _) (le_max_right _ _)
  have hlim_H2 : Tendsto (fun n => ∫ z in Ω, dy g₂ z * Hε n z) atTop (𝓝 0) := by
    have hz0 : ∫ z in Ω, dy g₂ z * h_val = 0 := by
      have := integral_mul_dy_eq_neg hΩ (f := fun _ => h_val) contDiff_const hg2_cd
        (fun z hz => by rw [show h_val * g₂ z = h_val * 0 by rw [hfr_g2 z hz], mul_zero])
      have hd0 : ∫ z in Ω, h_val * dy g₂ z = 0 := by
        have hdy0 : ∀ z, dy (fun _ : ℂ => h_val) z = 0 := fun z => by
          change deriv (fun _ : ℝ => h_val) 0 = 0; exact deriv_const 0 h_val
        simpa only [hdy0, zero_mul, integral_zero, neg_zero] using this
      rw [show (fun z => dy g₂ z * h_val) = fun z => h_val * dy g₂ z from funext fun _ => mul_comm _ _]; exact hd0
    have hvol_lt : volume Ω < ⊤ := (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top
    obtain ⟨Md2, hMd2⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (contDiff_dy hg2_cd).continuous.continuousOn
    refine squeeze_zero_norm (a := fun n => eH n * (max Md2 0 * (volume Ω).toReal)) (fun n => ?_)
      (by simpa using heH_t.mul_const (max Md2 0 * (volume Ω).toReal))
    have hiH : IntegrableOn (fun z => dy g₂ z * Hε n z) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dy hg2_cd).continuous.continuousOn.mul (hHε n))
    have hic : IntegrableOn (fun z => dy g₂ z * h_val) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dy hg2_cd).continuous.mul (continuous_const (y := h_val))).continuousOn
    have hsub : ∫ z in Ω, dy g₂ z * Hε n z = ∫ z in Ω, dy g₂ z * (Hε n z - h_val) := by
      have h1 : ∫ z in Ω, dy g₂ z * (Hε n z - h_val) =
          (∫ z in Ω, dy g₂ z * Hε n z) - ∫ z in Ω, dy g₂ z * h_val := by
        rw [show (fun z => dy g₂ z * (Hε n z - h_val)) = fun z => dy g₂ z * Hε n z - dy g₂ z * h_val from
          funext fun z => mul_sub _ _ _]
        exact MeasureTheory.integral_sub hiH hic
      rw [h1, hz0, sub_zero]
    rw [hsub]; refine (norm_integral_le_integral_norm _).trans ?_
    have hi_c : IntegrableOn (fun _ : ℂ => eH n * max Md2 0) Ω := integrableOn_const (hs := hvol_lt.ne)
    refine (integral_mono_ae ((hiH.sub hic).congr_fun (fun z _ => by dsimp only [Pi.sub_apply]; ring) hΩ.1.measurableSet).norm hi_c
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => ?_)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Measure.real]; ring)
    change ‖dy g₂ z * (Hε n z - h_val)‖ ≤ eH n * max Md2 0
    rw [Real.norm_eq_abs, abs_mul, mul_comm (eH n)]
    exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hMd2 z (subset_closure hz) : |dy g₂ z| ≤ Md2).trans (le_max_left _ _))
      (hH_conv n z (subset_closure hz)) (abs_nonneg _) (le_max_right _ _)
  -- Error bounds for `(χ_n - χ_lim) * ζ * (comp0 Y_n + Hε_n)` and `(w_n - w_lim) * dζ * comp_{1,2} Y_n`
  have hvol_lt : volume Ω < ⊤ := (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top
  obtain ⟨Mζ, hMζ⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hζ_cd.continuous.continuousOn
  obtain ⟨Mdx, hMdx⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (contDiff_dx hζ_cd).continuous.continuousOn
  obtain ⟨Mdy, hMdy⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (contDiff_dy hζ_cd).continuous.continuousOn
  have hH_ev : ∀ᶠ n in atTop, ∀ z ∈ closure Ω, |Hε n z| ≤ |h_val| + 1 :=
    (heH_t.eventually (Metric.ball_mem_nhds 0 one_pos)).mono fun n hn z hz => by
      have h1 : |eH n| < 1 := by simpa [Real.dist_eq] using hn
      have h2 := hH_conv n z hz
      linarith [abs_sub_abs_le_abs_sub (Hε n z) h_val, le_abs_self (eH n)]
  have herr_χ : Tendsto (fun n => ∫ z in Ω, ((D n).χ z - χ_lim z) * ζ z * (comp0 (Y n).1 z + Hε n z)) atTop (𝓝 0) := by
    let C0 := max Mζ 0 * (Real.sqrt (2 * Real.pi * (volume Ω).toReal / χ_lo) * C_Y + (|h_val| + 1) * (volume Ω).toReal)
    refine squeeze_zero_norm' (a := fun n => eχ n * C0) (hH_ev.mono fun n hHn => ?_)
      (by simpa using heχ_t.mul_const C0)
    have hpt_bd : ∀ z ∈ Ω, |((D n).χ z - χ_lim z) * ζ z| ≤ eχ n * max Mζ 0 := fun z hz => by
      by_cases hts : z ∈ tsupport ζ
      · rw [abs_mul]
        exact mul_le_mul (hχ_conv n z hts)
          ((by simpa [Real.norm_eq_abs] using hMζ z (subset_closure hz) : |ζ z| ≤ Mζ).trans (le_max_left _ _))
          (abs_nonneg _) (heχ_nn n)
      · simp [image_eq_zero_of_notMem_tsupport hts]
        exact mul_nonneg (heχ_nn n) (le_max_right _ _)
    obtain ⟨hi0, hb0⟩ := setIntegral_abs_comp0_le hΩ (D n) hχ_lo (hχ_bd n) hΩ.1.measurableSet (Set.Subset.refl Ω) (Y n).1
    have hiH : IntegrableOn (fun z => |Hε n z|) Ω :=
      (intOn_of_contOn_compact hΩ.2.2.1 (hHε n)).abs
    have hdom_i : IntegrableOn (fun z => (eχ n * max Mζ 0) * (|comp0 (Y n).1 z| + |Hε n z|)) Ω :=
      (hi0.abs.add hiH).const_mul _
    have hmeas : AEStronglyMeasurable (fun z => ((D n).χ z - χ_lim z) * ζ z * (comp0 (Y n).1 z + Hε n z)) (volume.restrict Ω) :=
      (((D n).hχ_cd.continuous.sub hχ_lim.continuous).mul hζ_cd.continuous).aestronglyMeasurable.mul
        (hi0.aestronglyMeasurable.add (intOn_of_contOn_compact hΩ.2.2.1 (hHε n)).aestronglyMeasurable)
    have hi_lhs : IntegrableOn (fun z => ((D n).χ z - χ_lim z) * ζ z * (comp0 (Y n).1 z + Hε n z)) Ω :=
      hdom_i.mono' hmeas ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hpt_bd z hz) (abs_add_le _ _) (abs_nonneg _) (mul_nonneg (heχ_nn n) (le_max_right _ _)))
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi_lhs.norm hdom_i
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
        change ‖((D n).χ z - χ_lim z) * ζ z * (comp0 (Y n).1 z + Hε n z)‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hpt_bd z hz) (abs_add_le _ _) (abs_nonneg _) (mul_nonneg (heχ_nn n) (le_max_right _ _)))).trans ?_)
    rw [integral_const_mul, integral_add hi0.abs hiH]
    have hH_le : ∫ z in Ω, |Hε n z| ≤ (|h_val| + 1) * (volume Ω).toReal :=
      (integral_mono_ae hiH (integrableOn_const (hs := hvol_lt.ne))
        ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => hHn z (subset_closure hz))).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm])
    rw [show 2 * Real.pi / χ_lo * (volume Ω).toReal = 2 * Real.pi * (volume Ω).toReal / χ_lo by ring] at hb0
    have h0_le : ∫ z in Ω, |comp0 (Y n).1 z| ≤ Real.sqrt (2 * Real.pi * (volume Ω).toReal / χ_lo) * C_Y :=
      hb0.trans (mul_le_mul_of_nonneg_left (hY_norm n) (Real.sqrt_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left (add_le_add h0_le hH_le) (mul_nonneg (heχ_nn n) (le_max_right Mζ 0))
    dsimp [C0]; linarith [hmul]
  have herr_w : ∀ (j : Fin 3) (hj : j = 1 ∨ j = 2) (dζ : ℂ → ℝ) (hdζ_cd : ContDiff ℝ smTop dζ)
      (hdζ_K : tsupport dζ ⊆ K) (Md : ℝ) (hMd : ∀ z ∈ closure Ω, ‖dζ z‖ ≤ Md),
      Tendsto (fun n => ∫ z in Ω, ((wFun (D n) z - w_lim z) * dζ z) * (Y n).1 (j, z)) atTop (𝓝 0) :=
    fun j hj dζ hdζ_cd hdζ_K Md hMd => by
      let Cw := max Md 0 * Real.sqrt (2 * Real.pi * M_w * (volume Ω).toReal) * C_Y
      refine squeeze_zero_norm (a := fun n => ew n * Cw) (fun n => ?_)
        (by simpa using hew_t.mul_const Cw)
      have hm_f : AEStronglyMeasurable (fun z => (wFun (D n) z - w_lim z) * dζ z) (volume.restrict Ω) := by
        have hw_n_m : AEStronglyMeasurable (fun z => wFun (D n) z) (volume.restrict K) :=
          (measurable_wFun (D n)).aestronglyMeasurable
        have hw_l_c : ContinuousOn w_lim K := fun z hz => (hw_lim_cd z hz).continuousAt.continuousWithinAt
        have hmk := (hw_n_m.sub (hw_l_c.aestronglyMeasurable hKm)).mul
          (hdζ_cd.continuous.aestronglyMeasurable.mono_measure (Measure.restrict_mono hK_Ω le_rfl))
        exact ((aestronglyMeasurable_indicator_iff hKm).mpr hmk).mono_measure Measure.restrict_le_self |>.congr
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
            by_cases hk : z ∈ K
            · simp [hk]
            · simp [hk, image_eq_zero_of_notMem_tsupport fun hm => hk (hdζ_K hm)])
      have hg_zero : ∀ z ∈ Ω, z ∉ K → (wFun (D n) z - w_lim z) * dζ z = 0 := fun z _ hk => by
        simp [image_eq_zero_of_notMem_tsupport fun hm => hk (hdζ_K hm)]
      have hg_l2 : IntegrableOn (fun z => ((wFun (D n) z - w_lim z) * dζ z) ^ 2) Ω :=
        (integrableOn_const (C := (ew n * max Md 0) ^ 2) (hs := hvol_lt.ne)).mono'
          ((continuous_pow 2).comp_aestronglyMeasurable hm_f)
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            by_cases hk : z ∈ K
            · have habs : |(wFun (D n) z - w_lim z) * dζ z| ≤ ew n * max Md 0 := by
                rw [abs_mul]
                exact mul_le_mul (hw_conv n z hk)
                  ((by simpa [Real.norm_eq_abs] using hMd z (subset_closure hz) : |dζ z| ≤ Md).trans (le_max_left _ _))
                  (abs_nonneg _) (hew_nn n)
              have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at this
            · simp [hg_zero z hz hk]; positivity)
      obtain ⟨_, hb⟩ := weak_grad_pair_bound hΩ (D n) hm_f hKm hK_Ω hg_zero hg_l2 hMw_nn (hinv_w_bd n) (hK_nz n) hj (Y n)
      refine (norm_integral_le_integral_norm _).trans (hb.trans ?_)
      have hsq : ∫ z in Ω, ((wFun (D n) z - w_lim z) * dζ z) ^ 2 ≤ (ew n * max Md 0) ^ 2 * (volume Ω).toReal :=
        (integral_mono_ae hg_l2 (integrableOn_const (C := (ew n * max Md 0) ^ 2) (hs := hvol_lt.ne))
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
            by_cases hk : z ∈ K
            · have habs : |(wFun (D n) z - w_lim z) * dζ z| ≤ ew n * max Md 0 := by
                rw [abs_mul]
                exact mul_le_mul (hw_conv n z hk)
                  ((by simpa [Real.norm_eq_abs] using hMd z (subset_closure hz) : |dζ z| ≤ Md).trans (le_max_left _ _))
                  (abs_nonneg _) (hew_nn n)
              have h2 := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at h2
            · change ((wFun (D n) z - w_lim z) * dζ z) ^ 2 ≤ _; rw [hg_zero z hz hk]; norm_num; positivity)).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm])
      calc Real.sqrt (2 * Real.pi * M_w * ∫ z in Ω, ((wFun (D n) z - w_lim z) * dζ z) ^ 2) * ‖Y n‖
          ≤ Real.sqrt ((ew n * max Md 0) ^ 2 * (2 * Real.pi * M_w * (volume Ω).toReal)) * C_Y :=
            mul_le_mul (Real.sqrt_le_sqrt (by
              have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * Real.pi * M_w)
              linarith)) (hY_norm n)
              (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = ew n * Cw := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (hew_nn n) (le_max_right _ _))]; dsimp [Cw]; ring
  -- Combine via `cluster_degree_from_cutoff` and `weak_grad_XSub_ibp`!
  have hcomb : Tendsto (fun n =>
      (∫ z in Ω, ((D n).χ z - χ_lim z) * ζ z * (comp0 (Y n).1 z + Hε n z)) +
      (∫ z in Ω, χ_lim z * ζ z * (comp0 (Y n).1 z + Hε n z)) +
      ((∫ z in Ω, ((wFun (D n) z - w_lim z) * dx ζ z) * (Y n).1 (1, z)) -
        (∫ z in Ω, dx g₁ z * (comp0 (Y n).1 z + Hε n z)) + ∫ z in Ω, dx g₁ z * Hε n z) +
      ((∫ z in Ω, ((wFun (D n) z - w_lim z) * dy ζ z) * (Y n).1 (2, z)) -
        (∫ z in Ω, dy g₂ z * (comp0 (Y n).1 z + Hε n z)) + ∫ z in Ω, dy g₂ z * Hε n z)) atTop
      (𝓝 (0 + (∫ z in Ω, χ_lim z * ζ z * Y_lim z) +
        (0 - (∫ z in Ω, dx g₁ z * Y_lim z) + 0) +
        (0 - (∫ z in Ω, dy g₂ z * Y_lim z) + 0))) :=
    ((herr_χ.add hlim_0).add
      (((herr_w 1 (Or.inl rfl) (dx ζ) (contDiff_dx hζ_cd) hd_ts_K.1 Mdx hMdx).sub hlim_g1_y).add hlim_H1)).add
      (((herr_w 2 (Or.inr rfl) (dy ζ) (contDiff_dy hζ_cd) hd_ts_K.2 Mdy hMdy).sub hlim_g2_y).add hlim_H2)
  have hint_bdd_mul : ∀ {f : ℂ → ℝ}, Continuous f → IntegrableOn (fun z => f z * Y_lim z) Ω := fun {f} hf => by
    obtain ⟨Mf, hMf⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hf.continuousOn
    exact (hY_lim_i.norm.const_mul (max Mf 0)).mono' (hf.aestronglyMeasurable.mul hY_lim_i.aestronglyMeasurable)
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((by simpa [Real.norm_eq_abs] using hMf z (subset_closure hz) : |f z| ≤ Mf).trans (le_max_left _ _)) (abs_nonneg _))
  have htarget_eq : (0 + (∫ z in Ω, χ_lim z * ζ z * Y_lim z) +
        (0 - (∫ z in Ω, dx g₁ z * Y_lim z) + 0) +
        (0 - (∫ z in Ω, dy g₂ z * Y_lim z) + 0)) =
      ∫ z in Ω, (χ_lim z * ζ z * Y_lim z - (dx g₁ z + dy g₂ z) * Y_lim z) := by
    have hi0 : IntegrableOn (fun z => χ_lim z * ζ z * Y_lim z) Ω :=
      hint_bdd_mul (hχ_lim.continuous.mul hζ_cd.continuous)
    have hi1 : IntegrableOn (fun z => dx g₁ z * Y_lim z) Ω :=
      hint_bdd_mul (contDiff_dx hg1_cd).continuous
    have hi2 : IntegrableOn (fun z => dy g₂ z * Y_lim z) Ω :=
      hint_bdd_mul (contDiff_dy hg2_cd).continuous
    have h12 : ∫ z in Ω, (dx g₁ z * Y_lim z + dy g₂ z * Y_lim z) =
        (∫ z in Ω, dx g₁ z * Y_lim z) + ∫ z in Ω, dy g₂ z * Y_lim z :=
      MeasureTheory.integral_add hi1 hi2
    have h0_12 : ∫ z in Ω, (χ_lim z * ζ z * Y_lim z - (dx g₁ z * Y_lim z + dy g₂ z * Y_lim z)) =
        (∫ z in Ω, χ_lim z * ζ z * Y_lim z) - ∫ z in Ω, (dx g₁ z * Y_lim z + dy g₂ z * Y_lim z) :=
      MeasureTheory.integral_sub hi0 (hi1.add hi2)
    have hc : ∫ z in Ω, (χ_lim z * ζ z * Y_lim z - (dx g₁ z + dy g₂ z) * Y_lim z) =
        ∫ z in Ω, (χ_lim z * ζ z * Y_lim z - (dx g₁ z * Y_lim z + dy g₂ z * Y_lim z)) :=
      setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring
    linarith [hc, h0_12, h12]
  rw [htarget_eq] at hcomb
  refine hcomb.congr fun n => ?_
  have hdeg := cluster_degree_from_cutoff hΩ (D n) (hHε n) (uH n) (huH n) (d n) (S n) (hζ_tf n) (hζ_S n).1 (hζ_S n).2
  change 2 * Real.pi * ∑ i ∈ S n, (d n i : ℝ) = _ at hdeg
  rw [hdeg]
  have hibp1 := (weak_grad_XSub_ibp hΩ (D n) hg1_cd hg1_cs (hg1_ts.trans hK_Ω) (hg1_nz n) (Y n)).1
  have hibp2 := (weak_grad_XSub_ibp hΩ (D n) hg2_cd hg2_cs (hg2_ts.trans hK_Ω) (hg2_nz n) (Y n)).2
  obtain ⟨hi0_n, _⟩ := setIntegral_abs_comp0_le hΩ (D n) hχ_lo (hχ_bd n) hΩ.1.measurableSet (Set.Subset.refl Ω) (Y n).1
  have hiH_n : IntegrableOn (Hε n) Ω := intOn_of_contOn_compact hΩ.2.2.1 (hHε n)
  have hi_mul_0H : ∀ {f : ℂ → ℝ}, Continuous f →
      IntegrableOn (fun z => f z * comp0 (Y n).1 z) Ω ∧ IntegrableOn (fun z => f z * Hε n z) Ω := fun {f} hf => by
    obtain ⟨Mf, hMf⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨(hi0_n.norm.const_mul (max Mf 0)).mono' (hf.aestronglyMeasurable.mul hi0_n.aestronglyMeasurable)
        ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right ((by simpa [Real.norm_eq_abs] using hMf z (subset_closure hz) : |f z| ≤ Mf).trans (le_max_left _ _)) (abs_nonneg _)),
      intOn_of_contOn_compact hΩ.2.2.1 (hf.continuousOn.mul (hHε n))⟩
  have h1_eq : -(∫ z in Ω, dx g₁ z * (comp0 (Y n).1 z + Hε n z)) + ∫ z in Ω, dx g₁ z * Hε n z =
      ∫ z in Ω, g₁ z * comp1 (Y n).1 z := by
    have ⟨ha, hb⟩ := hi_mul_0H (contDiff_dx hg1_cd).continuous
    rw [show (fun z => dx g₁ z * (comp0 (Y n).1 z + Hε n z)) = fun z => dx g₁ z * comp0 (Y n).1 z + dx g₁ z * Hε n z from funext fun _ => by ring,
        integral_add ha hb]; linarith [hibp1]
  have h2_eq : -(∫ z in Ω, dy g₂ z * (comp0 (Y n).1 z + Hε n z)) + ∫ z in Ω, dy g₂ z * Hε n z =
      ∫ z in Ω, g₂ z * comp2 (Y n).1 z := by
    have ⟨ha, hb⟩ := hi_mul_0H (contDiff_dy hg2_cd).continuous
    rw [show (fun z => dy g₂ z * (comp0 (Y n).1 z + Hε n z)) = fun z => dy g₂ z * comp0 (Y n).1 z + dy g₂ z * Hε n z from funext fun _ => by ring,
        integral_add ha hb]; linarith [hibp2]
  have hi_χ1 : IntegrableOn (fun z => ((D n).χ z - χ_lim z) * ζ z * (comp0 (Y n).1 z + Hε n z)) Ω := by
    have ⟨ha, hb⟩ := hi_mul_0H (((D n).hχ_cd.continuous.sub hχ_lim.continuous).mul hζ_cd.continuous)
    exact (ha.add hb).congr_fun (fun z _ => by dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; ring) hΩ.1.measurableSet
  have hi_χ2 : IntegrableOn (fun z => χ_lim z * ζ z * (comp0 (Y n).1 z + Hε n z)) Ω := by
    have ⟨ha, hb⟩ := hi_mul_0H (hχ_lim.continuous.mul hζ_cd.continuous)
    exact (ha.add hb).congr_fun (fun z _ => by dsimp only [Pi.add_apply, Pi.mul_apply]; ring) hΩ.1.measurableSet
  have hw_pair_i : ∀ (j : Fin 3) (hj : j = 1 ∨ j = 2) (f : ℂ → ℝ),
      AEStronglyMeasurable f (volume.restrict Ω) → (∀ z ∈ Ω, z ∉ K → f z = 0) →
      (∀ z ∈ K, |f z| ≤ max (ew n * max Mdx 0) (ew n * max Mdy 0)) →
      IntegrableOn (fun z => f z * (Y n).1 (j, z)) Ω := fun j hj f hfm hfz hfb => by
    let B0 := max (ew n * max Mdx 0) (ew n * max Mdy 0)
    have hfl2 : IntegrableOn (fun z => f z ^ 2) Ω :=
      (integrableOn_const (C := B0 ^ 2) (hs := hvol_lt.ne)).mono'
        ((continuous_pow 2).comp_aestronglyMeasurable hfm)
        ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          by_cases hk : z ∈ K
          · have h2 := pow_le_pow_left₀ (abs_nonneg _) (hfb z hk) 2; rwa [sq_abs] at h2
          · change f z ^ 2 ≤ B0 ^ 2; rw [hfz z hz hk]; norm_num; exact sq_nonneg B0)
    exact (weak_grad_pair_bound hΩ (D n) hfm hKm hK_Ω hfz hfl2 hMw_nn (hinv_w_bd n) (hK_nz n) hj (Y n)).1
  have hm_dw : ∀ (dζ : ℂ → ℝ), ContDiff ℝ smTop dζ → tsupport dζ ⊆ K →
      AEStronglyMeasurable (fun z => (wFun (D n) z - w_lim z) * dζ z) (volume.restrict Ω) := fun dζ hdζ hK => by
    have hw_l_c : ContinuousOn w_lim K := fun z hz => (hw_lim_cd z hz).continuousAt.continuousWithinAt
    have hmk : AEStronglyMeasurable (fun z => (wFun (D n) z - w_lim z) * dζ z) (volume.restrict K) :=
      ((measurable_wFun (D n)).aestronglyMeasurable.sub (hw_l_c.aestronglyMeasurable hKm)).mul
        (hdζ.continuous.aestronglyMeasurable.mono_measure (Measure.restrict_mono hK_Ω le_rfl))
    have hind : AEStronglyMeasurable (K.indicator fun z => (wFun (D n) z - w_lim z) * dζ z) (volume.restrict Ω) :=
      ((aestronglyMeasurable_indicator_iff hKm).mpr hmk).mono_measure Measure.restrict_le_self
    exact hind.congr ((ae_restrict_mem hΩ.1.measurableSet).mono fun z _ => by
      by_cases hk : z ∈ K
      · simp [hk]
      · simp [hk, image_eq_zero_of_notMem_tsupport fun hm => hk (hK hm)])
  have hi_dw1 := hw_pair_i 1 (Or.inl rfl) _ (hm_dw (dx ζ) (contDiff_dx hζ_cd) hd_ts_K.1)
    (fun z _ hk => by simp [image_eq_zero_of_notMem_tsupport fun hm => hk (hd_ts_K.1 hm)])
    (fun z hk => by
      have h1 : |(wFun (D n) z - w_lim z) * dx ζ z| ≤ ew n * max Mdx 0 := by
        rw [abs_mul]; exact mul_le_mul (hw_conv n z hk)
          ((by simpa [Real.norm_eq_abs] using hMdx z (subset_closure (hK_Ω hk)) : |dx ζ z| ≤ Mdx).trans (le_max_left _ _))
          (abs_nonneg _) (hew_nn n)
      exact h1.trans (le_max_left _ _))
  have hi_dw2 := hw_pair_i 2 (Or.inr rfl) _ (hm_dw (dy ζ) (contDiff_dy hζ_cd) hd_ts_K.2)
    (fun z _ hk => by simp [image_eq_zero_of_notMem_tsupport fun hm => hk (hd_ts_K.2 hm)])
    (fun z hk => by
      have h1 : |(wFun (D n) z - w_lim z) * dy ζ z| ≤ ew n * max Mdy 0 := by
        rw [abs_mul]; exact mul_le_mul (hw_conv n z hk)
          ((by simpa [Real.norm_eq_abs] using hMdy z (subset_closure (hK_Ω hk)) : |dy ζ z| ≤ Mdy).trans (le_max_left _ _))
          (abs_nonneg _) (hew_nn n)
      exact h1.trans (le_max_right _ _))
  have hgl_l2 : ∀ {g : ℂ → ℝ}, ContDiff ℝ smTop g → HasCompactSupport g → tsupport g ⊆ K →
      ∀ (j : Fin 3), (j = 1 ∨ j = 2) → IntegrableOn (fun z => g z * (Y n).1 (j, z)) Ω :=
    fun {g} hgc _ hgt j hj => by
      have hgl2 : IntegrableOn (fun z => g z ^ 2) Ω :=
        ((hgc.continuous.pow 2).continuousOn.integrableOn_compact hΩ.2.2.1).mono_set subset_closure
      exact (weak_grad_pair_bound hΩ (D n) hgc.continuous.aestronglyMeasurable hKm hK_Ω
        (fun z _ hk => image_eq_zero_of_notMem_tsupport fun hm => hk (hgt hm)) hgl2 hMw_nn (hinv_w_bd n) (hK_nz n) hj (Y n)).1
  have hi_g1 := hgl_l2 hg1_cd hg1_cs hg1_ts 1 (Or.inl rfl)
  have hi_g2 := hgl_l2 hg2_cd hg2_cs hg2_ts 2 (Or.inr rfl)
  have heq_l1 : (∫ z in Ω, ((wFun (D n) z - w_lim z) * dx ζ z) * (Y n).1 (1, z)) -
      (∫ z in Ω, dx g₁ z * (comp0 (Y n).1 z + Hε n z)) + ∫ z in Ω, dx g₁ z * Hε n z =
      ∫ z in Ω, wFun (D n) z * comp1 (Y n).1 z * dx ζ z := by
    have hadd1 := MeasureTheory.integral_add hi_dw1 hi_g1
    have hcg1 : ∫ z in Ω, ((wFun (D n) z - w_lim z) * dx ζ z * (Y n).1 (1, z) + g₁ z * (Y n).1 (1, z)) =
        ∫ z in Ω, wFun (D n) z * comp1 (Y n).1 z * dx ζ z :=
      setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by dsimp only [g₁, comp1]; ring
    change _ = ∫ z in Ω, g₁ z * (Y n).1 (1, z) at h1_eq
    linarith [h1_eq, hadd1, hcg1]
  have heq_l2 : (∫ z in Ω, ((wFun (D n) z - w_lim z) * dy ζ z) * (Y n).1 (2, z)) -
      (∫ z in Ω, dy g₂ z * (comp0 (Y n).1 z + Hε n z)) + ∫ z in Ω, dy g₂ z * Hε n z =
      ∫ z in Ω, wFun (D n) z * comp2 (Y n).1 z * dy ζ z := by
    have hadd2 := MeasureTheory.integral_add hi_dw2 hi_g2
    have hcg2 : ∫ z in Ω, ((wFun (D n) z - w_lim z) * dy ζ z * (Y n).1 (2, z) + g₂ z * (Y n).1 (2, z)) =
        ∫ z in Ω, wFun (D n) z * comp2 (Y n).1 z * dy ζ z :=
      setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by dsimp only [g₂, comp2]; ring
    change _ = ∫ z in Ω, g₂ z * (Y n).1 (2, z) at h2_eq
    linarith [h2_eq, hadd2, hcg2]
  have heq_χ : (∫ z in Ω, ((D n).χ z - χ_lim z) * ζ z * (comp0 (Y n).1 z + Hε n z)) +
      (∫ z in Ω, χ_lim z * ζ z * (comp0 (Y n).1 z + Hε n z)) =
      ∫ z in Ω, (D n).χ z * (comp0 (Y n).1 z + Hε n z) * ζ z := by
    have hadd0 := MeasureTheory.integral_add hi_χ1 hi_χ2
    have hcg0 : ∫ z in Ω, (((D n).χ z - χ_lim z) * ζ z * (comp0 (Y n).1 z + Hε n z) +
          χ_lim z * ζ z * (comp0 (Y n).1 z + Hε n z)) =
        ∫ z in Ω, (D n).χ z * (comp0 (Y n).1 z + Hε n z) * ζ z :=
      setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring
    linarith [hadd0, hcg0]
  have hi_χ_tot : IntegrableOn (fun z => (D n).χ z * (comp0 (Y n).1 z + Hε n z) * ζ z) Ω :=
    (hi_χ1.add hi_χ2).congr_fun (fun z _ => by dsimp only [Pi.add_apply]; ring) hΩ.1.measurableSet
  have hi_w1_tot : IntegrableOn (fun z => wFun (D n) z * comp1 (Y n).1 z * dx ζ z) Ω :=
    (hi_dw1.add hi_g1).congr_fun (fun z _ => by dsimp only [Pi.add_apply, g₁, comp1]; ring) hΩ.1.measurableSet
  have hi_w2_tot : IntegrableOn (fun z => wFun (D n) z * comp2 (Y n).1 z * dy ζ z) Ω :=
    (hi_dw2.add hi_g2).congr_fun (fun z _ => by dsimp only [Pi.add_apply, g₂, comp2]; ring) hΩ.1.measurableSet
  have hsum1 := MeasureTheory.integral_add hi_χ_tot hi_w1_tot
  have hsum2 := MeasureTheory.integral_add (hi_χ_tot.add hi_w1_tot) hi_w2_tot
  change ∫ z in Ω, ((D n).χ z * (comp0 (Y n).1 z + Hε n z) * ζ z + wFun (D n) z * comp1 (Y n).1 z * dx ζ z +
      wFun (D n) z * comp2 (Y n).1 z * dy ζ z) =
    (∫ z in Ω, ((D n).χ z * (comp0 (Y n).1 z + Hε n z) * ζ z + wFun (D n) z * comp1 (Y n).1 z * dx ζ z)) +
    ∫ z in Ω, wFun (D n) z * comp2 (Y n).1 z * dy ζ z at hsum2
  have hc_tot : ∫ z in Ω, ((D n).χ z * (comp0 (Y n).1 z + Hε n z) * ζ z +
        wFun (D n) z * comp1 (Y n).1 z * dx ζ z + wFun (D n) z * comp2 (Y n).1 z * dy ζ z) =
      ∫ z in Ω, ((D n).χ z * (comp0 (∑ i, (d n i : ℝ) • Gvec hΩ (D n) i - uH n).1 z + Hε n z) * ζ z +
        wFun (D n) z * (comp1 (∑ i, (d n i : ℝ) • Gvec hΩ (D n) i - uH n).1 z * dx ζ z +
          comp2 (∑ i, (d n i : ℝ) • Gvec hΩ (D n) i - uH n).1 z * dy ζ z)) :=
    setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by dsimp only [Y]; ring
  linarith [heq_χ, heq_l1, heq_l2, hsum1, hsum2, hc_tot]

end StrictPos
end GeoFreeBdy

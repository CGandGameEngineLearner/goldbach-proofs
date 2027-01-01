import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedX
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXBasis
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXTrunc
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRowSum

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

open EL WeightedX

private lemma volume_restrict_ac_much' {Ω : Set ℂ} (D : WeightData Ω)
    {S : Set ℂ} (hS_meas : MeasurableSet S) (hS_Ω : S ⊆ Ω)
    {χ_lo : ℝ} (hχ_lo : 0 < χ_lo) (hχ_bd : ∀ z ∈ closure Ω, χ_lo ≤ D.χ z) :
    (volume.restrict S) ≪ μχ D :=
  Measure.AbsolutelyContinuous.mk fun A hAm hA0 => by
    have hsub0 : μχ D (A ∩ S) = 0 := measure_mono_null Set.inter_subset_left hA0
    unfold μχ at hsub0
    rw [withDensity_apply _ (hAm.inter hS_meas), Measure.restrict_restrict (hAm.inter hS_meas),
      Set.inter_eq_self_of_subset_left (Set.inter_subset_right.trans hS_Ω)] at hsub0
    have hle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * volume (A ∩ S) ≤
        ∫⁻ z in A ∩ S, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (hAm.inter hS_meas) fun z hz =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hχ_bd z (subset_closure (hS_Ω hz.2))) (by positivity))
    have hv0 := (mul_eq_zero.mp (le_antisymm (hle.trans_eq hsub0) bot_le)).resolve_left
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rwa [Measure.restrict_apply hAm]

private lemma setIntegral_abs_comp0_le' {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {χ_lo : ℝ} (hχ_lo : 0 < χ_lo) (hχ_bd : ∀ z ∈ closure Ω, χ_lo ≤ D.χ z)
    {S : Set ℂ} (hS_meas : MeasurableSet S) (hS_Ω : S ⊆ Ω) (f : HSpace D) :
    IntegrableOn (comp0 f) S volume ∧
    ∫ z in S, |comp0 f z| ≤ Real.sqrt (2 * Real.pi / χ_lo * (volume S).toReal) * ‖f‖ := by
  exact WeightedX.setIntegral_abs_comp0_le hΩ D hχ_lo hχ_bd hS_meas hS_Ω f

private lemma polar_trace_avg_bound_punc {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {z₀ : ℂ} {R c_w : ℝ} (hR : 0 < R) (hc_w : 0 < c_w)
    (hw_lb : ∀ z ∈ Ω, ‖z - z₀‖ ≤ R → z ∉ Set.range D.zs → c_w * (‖z - z₀‖ ^ 2)⁻¹ ≤ wFun D z)
    {V : ℂ → ℝ} (hV : IsTestFun D V)
    (hV_loc : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Metric.ball z₀ ρ, V z = V z₀)
    {S : Set ℂ} (_hS_meas : MeasurableSet S) (hS_sub : S ⊆ Metric.closedBall z₀ R)
    (hS_pos : 0 < (volume S).toReal) :
    |V z₀ - (volume S).toReal⁻¹ * ∫ z in S, V z| ≤
      (2 * Real.pi * R ^ 3 / ((volume S).toReal * Real.sqrt c_w)) * ‖embedTest hΩ D V hV‖ := by
  classical
  have hS_lt : volume S < ⊤ := (measure_mono hS_sub).trans_lt measure_closedBall_lt_top
  have hV_int_S : IntegrableOn V S :=
    (hV.1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall z₀ R)).mono_set hS_sub
  have hdiff_eq : V z₀ - (volume S).toReal⁻¹ * ∫ z in S, V z =
      (volume S).toReal⁻¹ * ∫ z in S, (V z₀ - V z) := by
    rw [integral_sub (integrableOn_const hS_lt.ne) hV_int_S, setIntegral_const, smul_eq_mul,
      Measure.real, mul_sub, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
  have hρ₀_ex : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ i : Fin D.N, ∀ z ∈ Metric.ball (D.zs i) ρ₀, dx V z = 0 ∧ dy V z = 0 := by
    by_cases hN : D.N = 0
    · exact ⟨1, one_pos, fun i => absurd i.isLt (by omega)⟩
    · have : Nonempty (Fin D.N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
      choose ρi hρi_pos hρi_eq using hV.2.2.2
      refine ⟨Finset.univ.inf' Finset.univ_nonempty ρi, (Finset.lt_inf'_iff _).mpr fun i _ => hρi_pos i, fun i z hz => ?_⟩
      have hz' : z ∈ Metric.ball (D.zs i) (ρi i) := Metric.ball_subset_ball (Finset.inf'_le ρi (Finset.mem_univ i)) hz
      have hev : V =ᶠ[nhds z] fun _ => V (D.zs i) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz') fun w hw => hρi_eq i w hw
      rw [dx_eq_fderiv (hV.1.differentiable smTop_ne_zero z),
          dy_eq_fderiv (hV.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_grad⟩ := hρ₀_ex
  obtain ⟨Mw, hMw_nn, hMw⟩ := wFun_bounded_away hΩ D hρ₀_pos
  have hgrad_bd : ∃ Mgrad : ℝ, 0 ≤ Mgrad ∧ ∀ z ∈ closure Ω, dx V z ^ 2 + dy V z ^ 2 ≤ Mgrad := by
    obtain ⟨M0, hM0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn
      (((contDiff_dx hV.1).continuous.pow 2).add ((contDiff_dy hV.1).continuous.pow 2)).continuousOn
    exact ⟨max M0 0, le_max_right _ _, fun z hz => (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM0 z hz).trans (le_max_left _ _))⟩
  obtain ⟨Mgrad, hMgrad_nn, hMgrad⟩ := hgrad_bd
  let F : ℂ → ℝ := fun z => if z ∈ Ω then wFun D z * (dx V z ^ 2 + dy V z ^ 2) else 0
  have hF_nn : ∀ z, 0 ≤ F z := fun z => by
    dsimp [F]; split_ifs with hz
    · have : 0 ≤ wFun D z := by unfold wFun; exact inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
      exact mul_nonneg this (by positivity)
    · exact le_rfl
  have hF_bd : ∀ z, F z ≤ Mw * Mgrad := fun z => by
    dsimp [F]; split_ifs with hz
    · by_cases hnear : ∃ i : Fin D.N, z ∈ Metric.ball (D.zs i) ρ₀
      · obtain ⟨i, hi⟩ := hnear; rw [(hρ₀_grad i z hi).1, (hρ₀_grad i z hi).2]; simp; positivity
      · push Not at hnear
        have hw := (hMw z (subset_closure hz) fun i => le_of_not_gt (by simpa [Metric.mem_ball] using hnear i)).2
        exact mul_le_mul hw (hMgrad z (subset_closure hz)) (by positivity) hMw_nn
    · positivity
  have hF_meas : Measurable F :=
    Measurable.ite hΩ.1.measurableSet
      ((measurable_wFun D).mul (((contDiff_dx hV.1).continuous.measurable.pow_const 2).add
        ((contDiff_dy hV.1).continuous.measurable.pow_const 2))) measurable_const
  let Φ : ℝ × ℝ → ℂ := fun p => z₀ + (Complex.polarCoord.symm p : ℂ)
  have hΦ_line : ∀ t θ : ℝ, Φ (t, θ) = z₀ + (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := fun t θ => by
    dsimp [Φ]; congr 1
    simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  have hΦ_meas : Measurable Φ := by
    rw [show Φ = fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) from funext fun p => hΦ_line p.1 p.2]
    fun_prop
  have hrad_cs : ∀ θ : ℝ, ∀ s : ℝ, 0 < s → s ≤ R →
      |V z₀ - V (Φ (s, θ))| ^ 2 ≤ (s ^ 2 / (2 * c_w)) * ∫ t in Set.Ioc (0 : ℝ) R, F (Φ (t, θ)) * t := by
    intro θ s hs hsR
    let g : ℝ → ℝ := fun t => V (Φ (t, θ))
    let g' : ℝ → ℝ := fun t => Real.cos θ * dx V (Φ (t, θ)) + Real.sin θ * dy V (Φ (t, θ))
    have hΦ_c : Continuous (fun t : ℝ => Φ (t, θ)) := by
      rw [funext (fun t => hΦ_line t θ)]; exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
      have hg_in : HasDerivAt (fun x : ℝ => Φ (x, θ)) (Complex.exp ((θ : ℂ) * Complex.I)) t := by
        rw [funext (fun x => hΦ_line x θ)]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const _).const_add z₀
      have hc := (hV.1.differentiable smTop_ne_zero (Φ (t, θ))).hasFDerivAt.comp_hasDerivAt t hg_in
      have hv : Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℝ) • (1 : ℂ) + (Real.sin θ : ℝ) • Complex.I := by
        rw [Complex.exp_mul_I]; apply Complex.ext <;> simp
      have hd_eq : fderiv ℝ V (Φ (t, θ)) (Complex.exp ((θ : ℂ) * Complex.I)) = g' t := by
        rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          ← dx_eq_fderiv (hV.1.differentiable smTop_ne_zero _),
          ← dy_eq_fderiv (hV.1.differentiable smTop_ne_zero _)]
      exact hd_eq ▸ hc
    have hg'_c : Continuous g' :=
      (continuous_const.mul ((contDiff_dx hV.1).continuous.comp hΦ_c)).add
        (continuous_const.mul ((contDiff_dy hV.1).continuous.comp hΦ_c))
    have hftc : V (Φ (s, θ)) - V z₀ = ∫ t in (0 : ℝ)..s, g' t := by
      have h0 : g 0 = V z₀ := by dsimp [g]; rw [hΦ_line]; simp
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg_deriv t) (hg'_c.intervalIntegrable 0 s)
      rw [h, h0]
    obtain ⟨ρ, hρ_pos, hρ_eq⟩ := hV_loc
    have hg'_z : ∀ t : ℝ, 0 ≤ t → t < ρ → g' t = 0 := fun t ht0 htρ => by
      have hball : Metric.ball z₀ ρ ∈ nhds (Φ (t, θ)) := Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_eq_norm, hΦ_line, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht0, Complex.norm_exp_ofReal_mul_I, mul_one]; exact htρ)
      have hev : g =ᶠ[nhds t] fun _ => V z₀ :=
        Filter.eventually_of_mem (hΦ_c.continuousAt.preimage_mem_nhds hball) fun x hx => hρ_eq _ hx
      exact (hg_deriv t).unique (by simpa using (hasDerivAt_const t (V z₀)).congr_of_eventuallyEq hev)
    have hpt_rad : ∀ t ∈ Set.Ioc (0 : ℝ) s, c_w * (g' t ^ 2 / t) ≤ F (Φ (t, θ)) * t := fun t ht => by
      by_cases hΩt : Φ (t, θ) ∈ Ω
      · dsimp [F]; simp only [hΩt, ↓reduceIte]
        by_cases hnear : ∃ j : Fin D.N, Φ (t, θ) ∈ Metric.ball (D.zs j) ρ₀
        · obtain ⟨j, hj⟩ := hnear
          have ⟨hdx0, hdy0⟩ := hρ₀_grad j _ hj
          simp [g', hdx0, hdy0]
        · push Not at hnear
          have hnrange : Φ (t, θ) ∉ Set.range D.zs := fun ⟨j, hj⟩ => by
            have := hnear j; rw [← hj] at this; exact absurd (Metric.mem_ball_self hρ₀_pos) this
          have hnorm : ‖Φ (t, θ) - z₀‖ = t := by
            rw [hΦ_line, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have hwl := hw_lb (Φ (t, θ)) hΩt (by rw [hnorm]; exact ht.2.trans hsR) hnrange
          rw [hnorm] at hwl
          have hcs : g' t ^ 2 ≤ dx V (Φ (t, θ)) ^ 2 + dy V (Φ (t, θ)) ^ 2 := by
            dsimp [g']; have hsc := Real.sin_sq_add_cos_sq θ
            nlinarith [sq_nonneg (Real.cos θ * dy V (Φ (t, θ)) - Real.sin θ * dx V (Φ (t, θ))), hsc]
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hwl hcs (sq_nonneg _) (le_trans (by positivity) hwl)) ht.1.le
          have heq : c_w * (g' t ^ 2 / t) = c_w * (t ^ 2)⁻¹ * g' t ^ 2 * t := by field_simp [ht.1.ne']
          rwa [heq]
      · dsimp [F]; simp only [hΩt, ↓reduceIte, zero_mul]
        have hev : g =ᶠ[nhds t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hΦ_c.continuousAt.preimage_mem_nhds
            ((isClosed_tsupport V).isOpen_compl.mem_nhds fun hm => hΩt (hV.2.2.1 hm))) fun x hx =>
            image_eq_zero_of_notMem_tsupport (f := V) hx
        simp [(hg_deriv t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)]
    have hg't_int : IntegrableOn (fun t : ℝ => g' t ^ 2 / t) (Set.Ioc (0 : ℝ) s) := by
      obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s)).exists_bound_of_continuousOn hg'_c.continuousOn
      refine (integrableOn_const (C := max M0 0 ^ 2 / ρ) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
        ((hg'_c.measurable.pow_const 2 |>.div measurable_id).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) ht.1.le)]
      by_cases htr : t < ρ
      · rw [hg'_z t ht.1.le htr]; simp; positivity
      · push Not at htr
        have hgb : g' t ^ 2 ≤ max M0 0 ^ 2 := by
          have h1 : |g' t| ≤ max M0 0 := (Real.norm_eq_abs _ ▸ hM0 t ⟨ht.1.le, ht.2⟩).trans (le_max_left _ _)
          have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs] at this
        exact div_le_div₀ (by positivity) hgb hρ_pos htr
    have hRHS_int : IntegrableOn (fun t : ℝ => F (Φ (t, θ)) * t) (Set.Ioc (0 : ℝ) R) := by
      refine (integrableOn_const (C := Mw * Mgrad * R) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
        (((hF_meas.comp (hΦ_meas.comp (measurable_id.prodMk measurable_const))).mul measurable_id).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (hF_nn _) ht.1.le)]
      exact mul_le_mul (hF_bd _) ht.2 ht.1.le (by positivity)
    have hcs_1d : (∫ t in (0 : ℝ)..s, g' t) ^ 2 ≤ (s ^ 2 / 2) * ∫ t in Set.Ioc (0 : ℝ) s, (g' t ^ 2 / t) := by
      set I1 := ∫ t in (0 : ℝ)..s, g' t
      set J := ∫ t in Set.Ioc (0 : ℝ) s, (g' t ^ 2 / t)
      have hquad2 : ∀ α : ℝ, 0 ≤ α ^ 2 * (s ^ 2 / 2) + 2 * α * I1 + J := fun α => by
        have hint_t : IntegrableOn (fun t : ℝ => α ^ 2 * t) (Set.Ioc (0 : ℝ) s) :=
          ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        have hint_g : IntegrableOn (fun t : ℝ => 2 * α * g' t) (Set.Ioc (0 : ℝ) s) :=
          ((continuous_const.mul hg'_c).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        have heq_t : ∫ t in Set.Ioc (0 : ℝ) s, α ^ 2 * t = α ^ 2 * (s ^ 2 / 2) := by
          rw [← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_const_mul, integral_id]; ring
        have heq_g : ∫ t in Set.Ioc (0 : ℝ) s, 2 * α * g' t = 2 * α * I1 := by
          rw [← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_const_mul]
        have hadd1 := MeasureTheory.integral_add hint_t hint_g
        have hadd2 := MeasureTheory.integral_add (hint_t.add hint_g) hg't_int
        rw [show α ^ 2 * (s ^ 2 / 2) + 2 * α * I1 + J =
            ∫ t in Set.Ioc (0 : ℝ) s, ((α ^ 2 * t + 2 * α * g' t) + g' t ^ 2 / t) by
          dsimp only [J]; rw [← heq_t, ← heq_g, ← hadd1]; exact hadd2.symm]
        refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
        have hsq := Real.sq_sqrt ht.1.le
        have ht' : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
        have heq : (α * Real.sqrt t + g' t / Real.sqrt t) ^ 2 = α ^ 2 * t + 2 * α * g' t + g' t ^ 2 / t := by
          field_simp [ht', ht.1.ne']
          rw [show (α * Real.sqrt t ^ 2 + g' t) ^ 2 = α ^ 2 * (Real.sqrt t ^ 2) ^ 2 + 2 * α * Real.sqrt t ^ 2 * g' t + g' t ^ 2 by ring, hsq]; ring
        rw [← heq]; exact sq_nonneg _
      have hd := hquad2 (-2 * I1 / s ^ 2)
      have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
      have hsimp : (-2 * I1 / s ^ 2) ^ 2 * (s ^ 2 / 2) + 2 * (-2 * I1 / s ^ 2) * I1 + J =
          J - 2 * I1 ^ 2 / s ^ 2 := by field_simp [hs2.ne']; ring
      rw [hsimp] at hd
      have := (div_le_iff₀ hs2).mp (show 2 * I1 ^ 2 / s ^ 2 ≤ J by linarith)
      linarith
    have hmono : c_w * ∫ t in Set.Ioc (0 : ℝ) s, (g' t ^ 2 / t) ≤ ∫ t in Set.Ioc (0 : ℝ) R, F (Φ (t, θ)) * t := by
      rw [← integral_const_mul]
      exact (setIntegral_mono_on (hg't_int.const_mul c_w) (hRHS_int.mono_set (Set.Ioc_subset_Ioc_right hsR))
        measurableSet_Ioc hpt_rad).trans
        (setIntegral_mono_set hRHS_int ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
          mul_nonneg (hF_nn _) ht.1.le) (Filter.Eventually.of_forall fun _ h => Set.Ioc_subset_Ioc_right hsR h))
    have hdiv := (le_div_iff₀' hc_w).mpr hmono
    rw [sq_abs, show (V z₀ - V (Φ (s, θ))) ^ 2 = (∫ t in (0 : ℝ)..s, g' t) ^ 2 by rw [← hftc]; ring]
    calc (∫ t in (0 : ℝ)..s, g' t) ^ 2
        ≤ (s ^ 2 / 2) * ∫ t in Set.Ioc (0 : ℝ) s, (g' t ^ 2 / t) := hcs_1d
      _ ≤ (s ^ 2 / 2) * ((∫ t in Set.Ioc (0 : ℝ) R, F (Φ (t, θ)) * t) / c_w) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (s ^ 2 / (2 * c_w)) * ∫ t in Set.Ioc (0 : ℝ) R, F (Φ (t, θ)) * t := by ring
  let Iθ : ℝ → ℝ := fun θ => ∫ t in Set.Ioc (0 : ℝ) R, F (Φ (t, θ)) * t
  have hIθ_nn : ∀ θ, 0 ≤ Iθ θ := fun θ => setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (hF_nn _) ht.1.le
  have hF_pol_int : IntegrableOn (fun p : ℝ × ℝ => F (Φ p) * p.1) (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    refine (integrableOn_const (C := Mw * Mgrad * R) (hs := by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mono'
      (((hF_meas.comp hΦ_meas).mul measurable_fst).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (hF_nn _) hp.1.1.le)]
    exact mul_le_mul (hF_bd _) hp.1.2 hp.1.1.le (by positivity)
  have hIθ_int : IntegrableOn Iθ (Set.Ioo (-Real.pi) Real.pi) := by
    have hp := hF_pol_int; rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hp
    exact hp.integral_prod_right
  have hIθ_eq_norm : ∫ θ in Set.Ioo (-Real.pi) Real.pi, Iθ θ ≤ 2 * Real.pi * ‖embedTest hΩ D V hV‖ ^ 2 := by
    have hswap : ∫ θ in Set.Ioo (-Real.pi) Real.pi, Iθ θ =
        ∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • F (Φ p) := by
      have hp : Integrable (fun p : ℝ × ℝ => p.1 • F (Φ p))
          ((volume.restrict (Set.Ioc (0 : ℝ) R)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
        have h := hF_pol_int; rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at h
        exact h.congr (Filter.Eventually.of_forall fun p => by simp [smul_eq_mul, mul_comm])
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod_symm _ hp]
      exact setIntegral_congr_fun measurableSet_Ioo fun θ _ =>
        setIntegral_congr_fun measurableSet_Ioc fun t _ => by simp [smul_eq_mul, mul_comm]
    rw [hswap]
    have hsub_t : Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := fun p hp => ⟨hp.1.1, hp.2⟩
    have hF_int : Integrable F := by
      have hi : IntegrableOn F Ω :=
        (integrableOn_const (C := Mw * Mgrad) (hs := ((measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top).ne)).mono'
          hF_meas.aestronglyMeasurable
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z _ => by rw [Real.norm_of_nonneg (hF_nn z)]; exact hF_bd z)
      exact ((integrable_indicator_iff hΩ.1.measurableSet).mpr hi).congr
        (Filter.Eventually.of_forall fun z => by dsimp [F, Set.indicator]; split_ifs <;> rfl)
    have hpol_cb : ∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • F (Φ p) =
        ∫ z in Metric.closedBall z₀ R, F z := by
      let gF : ℂ → ℝ := (Metric.closedBall z₀ R).indicator F
      rw [← integral_indicator measurableSet_closedBall, (integral_add_left_eq_self gF z₀).symm,
          ← Complex.integral_comp_polarCoord_symm (fun z : ℂ => gF (z₀ + z)),
          ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
          ← integral_indicator polarCoord.open_target.measurableSet]
      congr 1; ext p
      by_cases hp : p ∈ polarCoord.target
      · have hnorm : ‖Φ p - z₀‖ = p.1 := by
          rw [hΦ_line, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        by_cases hpR : p.1 ≤ R
        · have hmem : p ∈ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hpR⟩, hp.2⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hp]
          change p.1 * F (Φ p) = p.1 * (Metric.closedBall z₀ R).indicator F (Φ p)
          rw [Set.indicator_of_mem (by rw [Metric.mem_closedBall, dist_eq_norm, hnorm]; exact hpR)]
        · have hnmem : p ∉ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hpR h.1.2
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_mem hp]
          change 0 = p.1 * (Metric.closedBall z₀ R).indicator F (Φ p)
          rw [Set.indicator_of_notMem (by rw [Metric.mem_closedBall, dist_eq_norm, hnorm]; exact hpR), mul_zero]
      · rw [Set.indicator_of_notMem (fun h => hp (hsub_t h)), Set.indicator_of_notMem hp]
    have hF_norm : ∫ z : ℂ, F z ≤ 2 * Real.pi * ‖embedTest hΩ D V hV‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_embedTest hΩ D hV hV]
      have hχ_nn : 0 ≤ ∫ z in Ω, D.χ z * V z * V z :=
        setIntegral_nonneg hΩ.1.measurableSet fun z hz => by
          nlinarith [mul_nonneg (D.hχ_pos z (subset_closure hz)).le (sq_nonneg (V z))]
      rw [show ∫ z : ℂ, F z = ∫ z in Ω, wFun D z * (dx V z * dx V z + dy V z * dy V z) by
        rw [← integral_indicator hΩ.1.measurableSet]; congr 1; ext z; dsimp [F, Set.indicator]; split_ifs <;> ring]
      have hpi : 0 < 2 * Real.pi := by positivity
      have := mul_le_mul_of_nonneg_left (show (2 * Real.pi)⁻¹ * ∫ z in Ω, wFun D z * (dx V z * dx V z + dy V z * dy V z) ≤
          (2 * Real.pi)⁻¹ * (∫ z in Ω, D.χ z * V z * V z) +
          (2 * Real.pi)⁻¹ * (∫ z in Ω, wFun D z * (dx V z * dx V z + dy V z * dy V z)) by
          linarith [mul_nonneg (inv_nonneg.mpr hpi.le) hχ_nn]) hpi.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul] at this
    exact (hpol_cb.le.trans (setIntegral_le_integral hF_int (Filter.Eventually.of_forall hF_nn))).trans hF_norm
  have hS_bd : |∫ z in S, (V z₀ - V z)| ≤ (2 * Real.pi * R ^ 3 / Real.sqrt c_w) * ‖embedTest hΩ D V hV‖ := by
    have h1 : |∫ z in S, (V z₀ - V z)| ≤ ∫ z in Metric.closedBall z₀ R, |V z₀ - V z| :=
      abs_integral_le_integral_abs.trans
        (setIntegral_mono_set
          ((continuous_const.sub hV.1.continuous).abs.continuousOn.integrableOn_compact (isCompact_closedBall z₀ R))
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (Filter.Eventually.of_forall fun _ h => hS_sub h))
    have h2 : ∫ z in Metric.closedBall z₀ R, |V z₀ - V z| =
        ∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * |V z₀ - V (Φ p)| := by
      let g_cb : ℂ → ℝ := (Metric.closedBall z₀ R).indicator (fun z => |V z₀ - V z|)
      rw [← integral_indicator measurableSet_closedBall, (integral_add_left_eq_self g_cb z₀).symm,
          ← Complex.integral_comp_polarCoord_symm (fun z : ℂ => g_cb (z₀ + z)),
          ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
          ← integral_indicator polarCoord.open_target.measurableSet]
      have hsub_t : Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := fun p hp => ⟨hp.1.1, hp.2⟩
      congr 1; ext p
      by_cases hp : p ∈ polarCoord.target
      · have hnorm : ‖Φ p - z₀‖ = p.1 := by
          rw [hΦ_line, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        by_cases hpR : p.1 ≤ R
        · have hmem : p ∈ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hpR⟩, hp.2⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hp]
          dsimp only [g_cb, Φ]
          rw [Set.indicator_of_mem (by rw [Metric.mem_closedBall, dist_eq_norm, hnorm]; exact hpR), smul_eq_mul]
        · have hnmem : p ∉ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hpR h.1.2
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_mem hp]
          dsimp only [g_cb, Φ]
          rw [Set.indicator_of_notMem (by rw [Metric.mem_closedBall, dist_eq_norm, hnorm]; exact hpR), smul_zero]
      · rw [Set.indicator_of_notMem (fun h => hp (hsub_t h)), Set.indicator_of_notMem hp]
    have hpt_cs : ∀ p ∈ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * |V z₀ - V (Φ p)| ≤ (p.1 ^ 2 / Real.sqrt (2 * c_w)) * Real.sqrt (Iθ p.2) := fun p hp => by
      have hrt : |V z₀ - V (Φ p)| ≤ (p.1 / Real.sqrt (2 * c_w)) * Real.sqrt (Iθ p.2) := by
        have h := Real.sqrt_le_sqrt (hrad_cs p.2 p.1 hp.1.1 hp.1.2)
        rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (by positivity),
          Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp.1.1.le] at h
      exact (mul_le_mul_of_nonneg_left hrt hp.1.1.le).trans_eq (by ring)
    have hsqrt_int : IntegrableOn (fun θ : ℝ => Real.sqrt (Iθ θ)) (Set.Ioo (-Real.pi) Real.pi) := by
      refine (hIθ_int.add (integrableOn_const (C := (1 : ℝ)) (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).mono'
        (Real.continuous_sqrt.comp_aestronglyMeasurable hIθ_int.aestronglyMeasurable) ?_
      filter_upwards with θ
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      change Real.sqrt (Iθ θ) ≤ Iθ θ + 1
      nlinarith [Real.sq_sqrt (hIθ_nn θ), sq_nonneg (Real.sqrt (Iθ θ) - 1), Real.sqrt_nonneg (Iθ θ)]
    have hθ_cs : ∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.sqrt (Iθ θ) ≤
        Real.sqrt (2 * Real.pi) * Real.sqrt (∫ θ in Set.Ioo (-Real.pi) Real.pi, Iθ θ) := by
      set J := ∫ θ in Set.Ioo (-Real.pi) Real.pi, Iθ θ
      set L := ∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.sqrt (Iθ θ)
      have hL_nn : 0 ≤ L := setIntegral_nonneg measurableSet_Ioo fun _ _ => Real.sqrt_nonneg _
      have hvol_eq : (volume (Set.Ioo (-Real.pi) Real.pi)).toReal = 2 * Real.pi := by
        rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
      have hquad : ∀ α : ℝ, 0 ≤ α ^ 2 * (2 * Real.pi) + 2 * α * L + J := fun α => by
        have h1 : IntegrableOn (fun _ : ℝ => α ^ 2) (Set.Ioo (-Real.pi) Real.pi) :=
          integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        have h2 := hsqrt_int.const_mul (2 * α)
        rw [show α ^ 2 * (2 * Real.pi) + 2 * α * L + J =
            ∫ θ in Set.Ioo (-Real.pi) Real.pi, ((α ^ 2 + 2 * α * Real.sqrt (Iθ θ)) + Iθ θ) by
          dsimp only [J]
          rw [← (by rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_eq, mul_comm] :
                ∫ _ in Set.Ioo (-Real.pi) Real.pi, α ^ 2 = α ^ 2 * (2 * Real.pi)),
              ← (by rw [integral_const_mul] : ∫ θ in Set.Ioo (-Real.pi) Real.pi, 2 * α * Real.sqrt (Iθ θ) = 2 * α * L),
              ← MeasureTheory.integral_add h1 h2]
          exact (MeasureTheory.integral_add (h1.add h2) hIθ_int).symm]
        refine setIntegral_nonneg measurableSet_Ioo fun θ _ => by
          nlinarith [sq_nonneg (α + Real.sqrt (Iθ θ)), Real.sq_sqrt (hIθ_nn θ)]
      have hd := hquad (-L / (2 * Real.pi))
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hsimp : (-L / (2 * Real.pi)) ^ 2 * (2 * Real.pi) + 2 * (-L / (2 * Real.pi)) * L + J =
          J - L ^ 2 / (2 * Real.pi) := by field_simp [h2pi.ne']; ring
      rw [hsimp] at hd
      have h := Real.sqrt_le_sqrt ((div_le_iff₀' h2pi).mp (show L ^ 2 / (2 * Real.pi) ≤ J by linarith))
      rwa [Real.sqrt_sq hL_nn, Real.sqrt_mul h2pi.le] at h
    have hcb_pol_int : IntegrableOn (fun p : ℝ × ℝ => p.1 * |V z₀ - V (Φ p)|) (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      have hΦ_c : Continuous Φ := by
        rw [show Φ = fun p => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) from funext fun p => hΦ_line p.1 p.2]
        fun_prop
      exact ((continuous_fst.mul (continuous_const.sub (hV.1.continuous.comp hΦ_c)).abs).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hrhs_int : IntegrableOn (fun p : ℝ × ℝ => (p.1 ^ 2 / Real.sqrt (2 * c_w)) * Real.sqrt (Iθ p.2))
        (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      have hf1 : IntegrableOn (fun s : ℝ => s ^ 2 / Real.sqrt (2 * c_w)) (Set.Ioc (0 : ℝ) R) :=
        (((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).div_const _).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]; exact hf1.mul_prod hsqrt_int
    have h3 : ∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * |V z₀ - V (Φ p)| ≤
        (R ^ 3 / (3 * Real.sqrt (2 * c_w))) * ∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.sqrt (Iθ θ) := by
      refine (setIntegral_mono_on hcb_pol_int hrhs_int (measurableSet_Ioc.prod measurableSet_Ioo) hpt_cs).trans_eq ?_
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
        integral_prod_mul (f := fun s : ℝ => s ^ 2 / Real.sqrt (2 * c_w)) (g := fun θ : ℝ => Real.sqrt (Iθ θ)),
        show ∫ s in Set.Ioc (0 : ℝ) R, s ^ 2 / Real.sqrt (2 * c_w) = R ^ 3 / (3 * Real.sqrt (2 * c_w)) by
          rw [← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_div, integral_pow]; norm_num; ring]
    have hrt_I : Real.sqrt (∫ θ in Set.Ioo (-Real.pi) Real.pi, Iθ θ) ≤ Real.sqrt (2 * Real.pi) * ‖embedTest hΩ D V hV‖ := by
      have h := Real.sqrt_le_sqrt hIθ_eq_norm
      rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h
    calc |∫ z in S, (V z₀ - V z)|
        ≤ (R ^ 3 / (3 * Real.sqrt (2 * c_w))) * (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * ‖embedTest hΩ D V hV‖)) :=
          (h1.trans_eq h2).trans (h3.trans (mul_le_mul_of_nonneg_left (hθ_cs.trans (mul_le_mul_of_nonneg_left hrt_I (Real.sqrt_nonneg _))) (by positivity)))
      _ = (2 * Real.pi * R ^ 3 / (3 * Real.sqrt (2 * c_w))) * ‖embedTest hΩ D V hV‖ := by
          have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
          calc _ = (Real.sqrt (2 * Real.pi) ^ 2 * R ^ 3 / (3 * Real.sqrt (2 * c_w))) * ‖embedTest hΩ D V hV‖ := by ring
            _ = _ := by rw [hsq]
      _ ≤ (2 * Real.pi * R ^ 3 / Real.sqrt c_w) * ‖embedTest hΩ D V hV‖ := by
          refine mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) le_rfl (Real.sqrt_pos.mpr hc_w) ?_) (norm_nonneg _)
          have := Real.sqrt_le_sqrt (by linarith : c_w ≤ 2 * c_w)
          linarith [Real.sqrt_nonneg (2 * c_w)]
  exact (mul_le_mul_of_nonneg_left hS_bd (inv_nonneg.mpr hS_pos.le)).trans_eq (by ring)

/-- Global-Lipschitz trace-average bound for ANY `f ∈ XSub hΩ D` and ANY ball `closedBall (D.zs i) R`
    (even if `closedBall (D.zs i) R` crosses `frontier Ω`!).
    The constant `2 * R * L_P * √k_hi` is completely independent of `D.r` and `ε`! -/
theorem trace_avg_lipschitz_X {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N)
    {R L_P k_hi : ℝ} (hR : 0 < R) (hLP_pos : 0 < L_P) (hk_hi : 0 < k_hi)
    (hk_bd : ∀ z ∈ closure Ω, D.k z ≤ k_hi)
    (hLP : ∀ z ∈ Ω, ‖D.P z‖ ≤ L_P * ‖z - D.zs i‖)
    (f : XSub hΩ D) :
    |evalCLM hΩ D i f - (Real.pi * R ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall (D.zs i) R, comp0 f.1 z| ≤
      (2 * R * L_P * Real.sqrt k_hi) * ‖f‖ := by
  obtain ⟨χ_lo, hχ_lo, hχ_bd⟩ := exists_chi_min hΩ D
  let B : Set ℂ := Metric.closedBall (D.zs i) R
  let S : Set ℂ := Ω ∩ B
  have hS_meas : MeasurableSet S := hΩ.1.measurableSet.inter Metric.isClosed_closedBall.measurableSet
  have hS_Ω : S ⊆ Ω := Set.inter_subset_left
  have hvol_B : (volume B).toReal = Real.pi * R ^ 2 := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hR.le]; simp; ring
  have hvol_B_pos : 0 < (volume B).toReal := by rw [hvol_B]; positivity
  have hq_ac := volume_restrict_ac_much' D hS_meas hS_Ω hχ_lo hχ_bd
  let avgCLM : XSub hΩ D →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun g => (Real.pi * R ^ 2)⁻¹ * ∫ z in S, comp0 g.1 z
        map_add' := fun g h => by
          have hae : ∀ᵐ z ∂(volume.restrict S), comp0 (g + h).1 z = comp0 g.1 z + comp0 h.1 z :=
            hq_ac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
              (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (Lp.coeFn_add g.1 h.1)))
          rw [integral_congr_ae hae,
            MeasureTheory.integral_add (setIntegral_abs_comp0_le' hΩ D hχ_lo hχ_bd hS_meas hS_Ω g.1).1.integrable
              (setIntegral_abs_comp0_le' hΩ D hχ_lo hχ_bd hS_meas hS_Ω h.1).1.integrable, mul_add]
        map_smul' := fun c g => by
          have hae : ∀ᵐ z ∂(volume.restrict S), comp0 (c • g).1 z = c * comp0 g.1 z :=
            hq_ac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
              (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (Lp.coeFn_smul c g.1)))
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [integral_congr_ae hae, integral_const_mul]; ring }
      ((Real.pi * R ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / χ_lo * (volume S).toReal))
      fun g => by
        change |(Real.pi * R ^ 2)⁻¹ * ∫ z in S, comp0 g.1 z| ≤ _
        rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < Real.pi * R ^ 2))]
        exact (mul_le_mul_of_nonneg_left
          (abs_integral_le_integral_abs.trans (setIntegral_abs_comp0_le' hΩ D hχ_lo hχ_bd hS_meas hS_Ω g.1).2)
          (by positivity)).trans_eq (by change _ = _ * ‖g.1‖; ring)
  let diffCLM : XSub hΩ D →L[ℝ] ℝ := evalCLM hΩ D i - avgCLM
  let C_pol : ℝ := 2 * R * L_P * Real.sqrt k_hi
  have hclosed : IsClosed {g : XSub hΩ D | |diffCLM g| ≤ C_pol * ‖g‖} :=
    isClosed_le diffCLM.continuous.abs (continuous_const.mul continuous_norm)
  have hdense : f ∈ closure {g : XSub hΩ D | g.1 ∈ testSub hΩ D} := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.mp f.2 ε hε
    exact ⟨⟨w, Submodule.le_topologicalClosure _ hw⟩, hw, hwd⟩
  have hsub : {g : XSub hΩ D | g.1 ∈ testSub hΩ D} ⊆ {g : XSub hΩ D | |diffCLM g| ≤ C_pol * ‖g‖} := by
    intro g hg
    obtain ⟨V, hV, hVg⟩ := hg
    let gV : XSub hΩ D := ⟨embedTest hΩ D V hV, Submodule.le_topologicalClosure _ ⟨V, hV, rfl⟩⟩
    have hg_eq : g = gV := Subtype.ext hVg
    have hev : evalCLM hΩ D i gV = V (D.zs i) := evalCLM_embedTest hΩ D i hV
    have havg : avgCLM gV = (Real.pi * R ^ 2)⁻¹ * ∫ z in S, comp0 (embedTest hΩ D V hV) z := rfl
    have hdiff_eq : diffCLM g = V (D.zs i) - (Real.pi * R ^ 2)⁻¹ * ∫ z in S, comp0 (embedTest hΩ D V hV) z := by
      rw [hg_eq]; exact (show diffCLM gV = evalCLM hΩ D i gV - avgCLM gV from rfl).trans (by rw [hev, havg])
    change |diffCLM g| ≤ C_pol * ‖g‖
    rw [hdiff_eq, hg_eq]
    change |V (D.zs i) - (Real.pi * R ^ 2)⁻¹ * ∫ z in S, comp0 (embedTest hΩ D V hV) z| ≤
      C_pol * ‖embedTest hΩ D V hV‖
    have hae_V : comp0 (embedTest hΩ D V hV) =ᵐ[volume.restrict S] V :=
      hq_ac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
        (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (memLp_packGrad hΩ D hV).coeFn_toLp))
    rw [integral_congr_ae hae_V]
    have hS_eq_B : ∫ z in S, V z = ∫ z in B, V z := by
      rw [← integral_indicator hS_meas, ← integral_indicator measurableSet_closedBall]
      congr 1; ext z
      by_cases hzB : z ∈ B
      · by_cases hzΩ : z ∈ Ω
        · rw [Set.indicator_of_mem (s := S) ⟨hzΩ, hzB⟩, Set.indicator_of_mem (s := B) hzB]
        · rw [Set.indicator_of_notMem (s := S) (fun h => hzΩ h.1), Set.indicator_of_mem (s := B) hzB]
          exact (image_eq_zero_of_notMem_tsupport fun hm => hzΩ (hV.2.2.1 hm)).symm
      · rw [Set.indicator_of_notMem (s := S) (fun h => hzB h.2), Set.indicator_of_notMem (s := B) hzB]
    rw [hS_eq_B, ← hvol_B]
    have hc_w : 0 < (k_hi * L_P ^ 2)⁻¹ := by positivity
    have hw_lb : ∀ z ∈ Ω, ‖z - D.zs i‖ ≤ R → z ∉ Set.range D.zs → (k_hi * L_P ^ 2)⁻¹ * (‖z - D.zs i‖ ^ 2)⁻¹ ≤ wFun D z :=
      fun z hz _ hnr => by
        unfold wFun
        have hP2 : ‖D.P z‖ ^ 2 ≤ L_P ^ 2 * ‖z - D.zs i‖ ^ 2 := by
          have := hLP z hz; nlinarith only [this, norm_nonneg (D.P z), hLP_pos, norm_nonneg (z - D.zs i)]
        have hk_p : 0 < D.k z := D.hk_pos z (subset_closure hz)
        have hP_p : 0 < ‖D.P z‖ := norm_pos_iff.mpr fun h0 => by
          by_cases hfar : ∀ j, D.r ≤ dist z (D.zs j)
          · linarith only [D.hP_far z (subset_closure hz) hfar, D.hc_f_pos, h0 ▸ norm_zero]
          · push Not at hfar; obtain ⟨j, hj⟩ := hfar
            have hlb := (D.hP_near j z (Metric.mem_closedBall.mpr hj.le)).1
            rw [h0, norm_zero] at hlb
            have hz0 : ‖z - D.zs j‖ = 0 := le_antisymm (by nlinarith only [hlb, D.hc_lo_pos]) (norm_nonneg _)
            exact hnr ⟨j, (sub_eq_zero.mp (norm_eq_zero.mp hz0)).symm⟩
        rw [← mul_inv, mul_assoc]
        exact inv_anti₀ (mul_pos hk_p (pow_pos hP_p 2))
          (mul_le_mul (hk_bd z (subset_closure hz)) hP2 (sq_nonneg _) hk_hi.le)
    have hgen := polar_trace_avg_bound_punc hΩ D hR hc_w hw_lb hV (hV.2.2.2 i)
      Metric.isClosed_closedBall.measurableSet (Set.Subset.refl B) hvol_B_pos
    have hcoef_eq : 2 * Real.pi * R ^ 3 / ((volume B).toReal * Real.sqrt ((k_hi * L_P ^ 2)⁻¹)) = C_pol := by
      rw [hvol_B, Real.sqrt_inv, Real.sqrt_mul hk_hi.le, Real.sqrt_sq hLP_pos.le]
      dsimp [C_pol]; field_simp [Real.pi_ne_zero, hR.ne', (Real.sqrt_pos.mpr hk_hi).ne', hLP_pos.ne']
    rwa [hcoef_eq] at hgen
  have hres : |diffCLM f| ≤ C_pol * ‖f‖ :=
    closure_minimal (s := {g : XSub hΩ D | g.1 ∈ testSub hΩ D}) hsub hclosed hdense
  have hres_eq : diffCLM f = evalCLM hΩ D i f - avgCLM f := rfl
  rw [hres_eq] at hres
  exact hres

/-- Difference of ball averages under a small center shift `‖z₁ - z₂‖ ≤ δ_z < ρ`. -/
theorem avg_ball_symmDiff_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {χ_lo ρ δ_z : ℝ} (hχ_lo : 0 < χ_lo) (hχ_bd : ∀ z ∈ closure Ω, χ_lo ≤ D.χ z)
    (hδ_pos : 0 < δ_z) (hδ_lt : δ_z < ρ) {z₁ z₂ : ℂ} (hd : ‖z₁ - z₂‖ ≤ δ_z) (f : XSub hΩ D) :
    |(Real.pi * ρ ^ 2)⁻¹ * (∫ z in Ω ∩ Metric.closedBall z₁ ρ, comp0 f.1 z) -
      (Real.pi * ρ ^ 2)⁻¹ * (∫ z in Ω ∩ Metric.closedBall z₂ ρ, comp0 f.1 z)| ≤
    (Real.pi * ρ ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / χ_lo * (8 * Real.pi * ρ * δ_z)) * ‖f‖ := by
  let S₁ := Ω ∩ Metric.closedBall z₁ ρ
  let S₂ := Ω ∩ Metric.closedBall z₂ ρ
  let A := Ω ∩ (Metric.closedBall z₂ (ρ + δ_z) \ Metric.ball z₂ (ρ - δ_z))
  have hS1m : MeasurableSet S₁ := hΩ.1.measurableSet.inter measurableSet_closedBall
  have hS2m : MeasurableSet S₂ := hΩ.1.measurableSet.inter measurableSet_closedBall
  have hAm : MeasurableSet A := hΩ.1.measurableSet.inter (measurableSet_closedBall.diff measurableSet_ball)
  have hρ_pos : 0 < ρ := hδ_pos.trans hδ_lt
  have h12 : S₁ \ S₂ ⊆ A := fun z ⟨⟨hzΩ, h1⟩, hn2⟩ => by
    refine ⟨hzΩ, ?_, ?_⟩
    · rw [Metric.mem_closedBall] at h1 ⊢
      exact (dist_triangle z z₁ z₂).trans (by rw [dist_eq_norm z₁ z₂]; linarith only [h1, hd])
    · intro hlt; exact hn2 ⟨hzΩ, Metric.mem_closedBall.mpr (by rw [Metric.mem_ball] at hlt; linarith only [hlt, hδ_pos])⟩
  have h21 : S₂ \ S₁ ⊆ A := fun z ⟨⟨hzΩ, h2⟩, hn1⟩ => by
    refine ⟨hzΩ, Metric.closedBall_subset_closedBall (by linarith only [hδ_pos]) h2, ?_⟩
    intro hlt; refine hn1 ⟨hzΩ, Metric.mem_closedBall.mpr ?_⟩
    rw [Metric.mem_ball] at hlt
    exact (dist_triangle z z₂ z₁).trans (by rw [dist_comm z₂ z₁, dist_eq_norm z₁ z₂]; linarith only [hlt, hd])
  have hvol_A : (volume A).toReal ≤ 8 * Real.pi * ρ * δ_z := by
    have hsub : A ⊆ Metric.closedBall z₂ (ρ + δ_z) \ Metric.ball z₂ (ρ - δ_z) := Set.inter_subset_right
    have hnn_pi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
      rw [← ENNReal.ofReal_coe_nnreal]; congr 1
    have hv1 : volume (Metric.closedBall z₂ (ρ + δ_z)) = ENNReal.ofReal (Real.pi * (ρ + δ_z) ^ 2) := by
      rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by linarith only [hρ_pos, hδ_pos]),
          hnn_pi, ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
    have hv2 : volume (Metric.ball z₂ (ρ - δ_z)) = ENNReal.ofReal (Real.pi * (ρ - δ_z) ^ 2) := by
      rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by linarith only [hδ_lt]),
          hnn_pi, ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
    have hvdiff : volume (Metric.closedBall z₂ (ρ + δ_z) \ Metric.ball z₂ (ρ - δ_z)) =
        ENNReal.ofReal (4 * Real.pi * ρ * δ_z) := by
      rw [measure_sdiff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hδ_pos])))
          measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne, hv1, hv2,
          ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; ring
    calc (volume A).toReal
        ≤ (volume (Metric.closedBall z₂ (ρ + δ_z) \ Metric.ball z₂ (ρ - δ_z))).toReal :=
          ENNReal.toReal_mono (by rw [hvdiff]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
      _ = 4 * Real.pi * ρ * δ_z := by rw [hvdiff, ENNReal.toReal_ofReal (by positivity)]
      _ ≤ 8 * Real.pi * ρ * δ_z := by nlinarith only [mul_pos (mul_pos Real.pi_pos hρ_pos) hδ_pos]
  have hi1 : IntegrableOn (comp0 f.1) S₁ volume := (setIntegral_abs_comp0_le' hΩ D hχ_lo hχ_bd hS1m Set.inter_subset_left f.1).1
  have hi2 : IntegrableOn (comp0 f.1) S₂ volume := (setIntegral_abs_comp0_le' hΩ D hχ_lo hχ_bd hS2m Set.inter_subset_left f.1).1
  have hdiff_eq : (∫ z in S₁, comp0 f.1 z) - ∫ z in S₂, comp0 f.1 z =
      (∫ z in S₁ \ S₂, comp0 f.1 z) - ∫ z in S₂ \ S₁, comp0 f.1 z := by
    have hsp1 : ∫ z in S₁, comp0 f.1 z = (∫ z in S₁ ∩ S₂, comp0 f.1 z) + ∫ z in S₁ \ S₂, comp0 f.1 z := by
      rw [← setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ S₁ ∩ S₂) (h2 : _ ∈ S₁ \ S₂) => h2.2 h1.2)
          (hS1m.diff hS2m) (hi1.mono_set Set.inter_subset_left) (hi1.mono_set Set.sdiff_subset), Set.inter_union_sdiff]
    have hsp2 : ∫ z in S₂, comp0 f.1 z = (∫ z in S₁ ∩ S₂, comp0 f.1 z) + ∫ z in S₂ \ S₁, comp0 f.1 z := by
      rw [← setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ S₁ ∩ S₂) (h2 : _ ∈ S₂ \ S₁) => h2.2 h1.1)
          (hS2m.diff hS1m) (hi2.mono_set Set.inter_subset_right) (hi2.mono_set Set.sdiff_subset), Set.inter_comm, Set.inter_union_sdiff]
    linarith only [hsp1, hsp2]
  have hiA : IntegrableOn (comp0 f.1) A volume := (setIntegral_abs_comp0_le' hΩ D hχ_lo hχ_bd hAm Set.inter_subset_left f.1).1
  have hbd_int : |(∫ z in S₁, comp0 f.1 z) - ∫ z in S₂, comp0 f.1 z| ≤
      Real.sqrt (2 * Real.pi / χ_lo * (8 * Real.pi * ρ * δ_z)) * ‖f‖ := by
    rw [hdiff_eq]
    have h1a : IntegrableOn (fun z => |comp0 f.1 z|) (S₁ \ S₂) volume :=
      (hi1.mono_set Set.sdiff_subset).abs
    have h2a : IntegrableOn (fun z => |comp0 f.1 z|) (S₂ \ S₁) volume :=
      (hi2.mono_set Set.sdiff_subset).abs
    calc _ ≤ |∫ z in S₁ \ S₂, comp0 f.1 z| + |∫ z in S₂ \ S₁, comp0 f.1 z| := abs_sub _ _
      _ ≤ (∫ z in S₁ \ S₂, |comp0 f.1 z|) + ∫ z in S₂ \ S₁, |comp0 f.1 z| := add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
      _ = ∫ z in (S₁ \ S₂) ∪ (S₂ \ S₁), |comp0 f.1 z| :=
          (setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ S₁ \ S₂) (h2 : _ ∈ S₂ \ S₁) => h2.2 h1.1)
            (hS2m.diff hS1m) h1a h2a).symm
      _ ≤ ∫ z in A, |comp0 f.1 z| :=
          setIntegral_mono_set hiA.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (Filter.Eventually.of_forall fun _ hz => hz.elim (fun h => h12 h) (fun h => h21 h))
      _ ≤ Real.sqrt (2 * Real.pi / χ_lo * (volume A).toReal) * ‖f‖ :=
          (setIntegral_abs_comp0_le' hΩ D hχ_lo hχ_bd hAm Set.inter_subset_left f.1).2
      _ ≤ Real.sqrt (2 * Real.pi / χ_lo * (8 * Real.pi * ρ * δ_z)) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvol_A (by positivity))) (norm_nonneg _)
  have hgoal_rw : (Real.pi * ρ ^ 2)⁻¹ * (∫ z in Ω ∩ Metric.closedBall z₁ ρ, comp0 f.1 z) -
      (Real.pi * ρ ^ 2)⁻¹ * (∫ z in Ω ∩ Metric.closedBall z₂ ρ, comp0 f.1 z) =
      (Real.pi * ρ ^ 2)⁻¹ * ((∫ z in S₁, comp0 f.1 z) - ∫ z in S₂, comp0 f.1 z) := by
    dsimp only [S₁, S₂]; exact (mul_sub (Real.pi * ρ ^ 2)⁻¹ _ _).symm
  rw [hgoal_rw, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < Real.pi * ρ ^ 2))]
  exact (mul_le_mul_of_nonneg_left hbd_int (by positivity)).trans_eq (by ring)

private lemma inner_embedTest_gen {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    (g : HSpace D) {ζ : ℂ → ℝ} (hζ : IsTestFun D ζ) :
    IntegrableOn (fun z => D.χ z * comp0 g z * ζ z +
        wFun D z * (comp1 g z * dx ζ z + comp2 g z * dy ζ z)) Ω volume ∧
    @inner ℝ (HSpace D) _ g (embedTest hΩ D ζ hζ) =
      (2 * Real.pi)⁻¹ * ∫ z in Ω, (D.χ z * comp0 g z * ζ z +
        wFun D z * (comp1 g z * dx ζ z + comp2 g z * dy ζ z)) := by
  have hint_prod : Integrable (fun p => g p * packGrad ζ p) (μtot D) := by
    have h1 : ∀ᵐ p ∂(μtot D), @inner ℝ ℝ _ (g p) (embedTest hΩ D ζ hζ p) = g p * packGrad ζ p :=
      (memLp_packGrad hΩ D hζ).coeFn_toLp.mono fun p hp => by
        change @inner ℝ ℝ _ (g p) ((memLp_packGrad hΩ D hζ).toLp (packGrad ζ) p) = _
        rw [hp]; simp [mul_comm]
    exact (L2.integrable_inner g (embedTest hΩ D ζ hζ)).congr h1
  have h1 : ∀ᵐ p ∂(μtot D), @inner ℝ ℝ _ (g p) (embedTest hΩ D ζ hζ p) = g p * packGrad ζ p :=
    (memLp_packGrad hΩ D hζ).coeFn_toLp.mono fun p hp => by
      change @inner ℝ ℝ _ (g p) ((memLp_packGrad hΩ D hζ).toLp (packGrad ζ) p) = _
      rw [hp]; simp [mul_comm]
  have hmap : ∀ (j : Fin 3) (ν : Measure ℂ), Measure.map (Prod.mk j) ν ≤ μtot D →
      ∫ p, g p * packGrad ζ p ∂(Measure.map (Prod.mk j) ν) = ∫ z, g (j, z) * packGrad ζ (j, z) ∂ν :=
    fun j ν hle => integral_map (measurable_const.prodMk measurable_id).aemeasurable
      ((hint_prod.mono_measure hle).aestronglyMeasurable)
  have hsplit : ∫ p, g p * packGrad ζ p ∂(μtot D) =
      (∫ z, comp0 g z * ζ z ∂μχ D) + (∫ z, comp1 g z * dx ζ z ∂μw D) + (∫ z, comp2 g z * dy ζ z ∂μw D) := by
    let F : Fin 3 × ℂ → ℝ := fun p => g p * packGrad ζ p
    have hiF : Integrable F (μtot D) := hint_prod
    have h12 : ∫ p, F p ∂((μχ D).map (Prod.mk 0) + (μw D).map (Prod.mk 1) + (μw D).map (Prod.mk 2)) =
        (∫ p, F p ∂((μχ D).map (Prod.mk 0) + (μw D).map (Prod.mk 1))) +
        ∫ p, F p ∂((μw D).map (Prod.mk 2)) :=
      integral_add_measure (hiF.mono_measure (Measure.le_add_right le_rfl)) (hiF.mono_measure (Measure.le_add_left le_rfl))
    have h01 : ∫ p, F p ∂((μχ D).map (Prod.mk 0) + (μw D).map (Prod.mk 1)) =
        (∫ p, F p ∂((μχ D).map (Prod.mk 0))) + ∫ p, F p ∂((μw D).map (Prod.mk 1)) :=
      integral_add_measure (hiF.mono_measure (Measure.le_add_right (Measure.le_add_right le_rfl)))
        (hiF.mono_measure (Measure.le_add_right (Measure.le_add_left le_rfl)))
    change ∫ p, F p ∂((μχ D).map (Prod.mk 0) + (μw D).map (Prod.mk 1) + (μw D).map (Prod.mk 2)) = _
    rw [h12, h01, hmap 0 (μχ D) (Measure.le_add_right (Measure.le_add_right le_rfl)),
        hmap 1 (μw D) (Measure.le_add_right (Measure.le_add_left le_rfl)),
        hmap 2 (μw D) (Measure.le_add_left le_rfl)]
    rfl
  have hχ_eq : IntegrableOn (fun z => (2 * Real.pi)⁻¹ * D.χ z * (comp0 g z * ζ z)) Ω volume ∧
      ∫ z, comp0 g z * ζ z ∂μχ D = ∫ z in Ω, (2 * Real.pi)⁻¹ * D.χ z * (comp0 g z * ζ z) := by
    have hi : Integrable (fun z => comp0 g z * ζ z) (μχ D) :=
      (hint_prod.mono_measure (Measure.le_add_right (Measure.le_add_right le_rfl))).comp_measurable
        (measurable_const.prodMk measurable_id)
    have hdm : Measurable (fun z : ℂ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_χ D))
    refine ⟨?_, ?_⟩
    · unfold μχ at hi
      have h2 := (integrable_withDensity_iff_integrable_smul₀' hdm.aemeasurable
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
      exact h2.congr ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
        dsimp only [Function.comp_apply, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (D.hχ_pos z (subset_closure hz)).le)])
    · unfold μχ; rw [integral_withDensity_eq_integral_toReal_smul hdm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by
        rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (D.hχ_pos z (subset_closure hz)).le), smul_eq_mul]
  have hw_eq : ∀ (j : Fin 3) (fn : ℂ → ℝ), Measure.map (Prod.mk j) (μw D) ≤ μtot D →
      (∀ z, packGrad ζ (j, z) = fn z) →
      IntegrableOn (fun z => (2 * Real.pi)⁻¹ * wFun D z * (g (j, z) * fn z)) Ω volume ∧
      ∫ z, g (j, z) * fn z ∂μw D = ∫ z in Ω, (2 * Real.pi)⁻¹ * wFun D z * (g (j, z) * fn z) :=
    fun j fn hle hfn => by
      have hi : Integrable (fun z => g (j, z) * fn z) (μw D) :=
        ((hint_prod.mono_measure hle).comp_measurable (measurable_const.prodMk measurable_id)).congr
          (Filter.Eventually.of_forall fun z => by dsimp only [Function.comp_apply]; rw [hfn z])
      have hdm : Measurable (fun z : ℂ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_wFun D))
      have hnn : ∀ z ∈ Ω, 0 ≤ wFun D z := fun z hz => by
        unfold wFun; exact inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
      refine ⟨?_, ?_⟩
      · unfold μw at hi
        have h2 := (integrable_withDensity_iff_integrable_smul₀' hdm.aemeasurable
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
        exact h2.congr ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
          dsimp only [Function.comp_apply, smul_eq_mul]
          rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hnn z hz))])
      · unfold μw; rw [integral_withDensity_eq_integral_toReal_smul hdm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        exact setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by
          rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hnn z hz)), smul_eq_mul]
  have h1e := hw_eq 1 (dx ζ) (Measure.le_add_right (Measure.le_add_left le_rfl)) (packGrad_one ζ)
  have h2e := hw_eq 2 (dy ζ) (Measure.le_add_left le_rfl) (packGrad_two ζ)
  refine ⟨(((hχ_eq.1.add h1e.1).add h2e.1).const_mul (2 * Real.pi)).congr
    (Filter.Eventually.of_forall fun z => by dsimp [comp0, comp1, comp2]; field_simp [Real.pi_ne_zero]; ring), ?_⟩
  rw [L2.inner_def, integral_congr_ae h1, hsplit]
  dsimp only [comp1, comp2]
  have hsum12 := MeasureTheory.integral_add hχ_eq.1 h1e.1
  have hsum123 := MeasureTheory.integral_add (hχ_eq.1.add h1e.1) h2e.1
  dsimp only [Pi.add_apply] at hsum12 hsum123
  rw [hχ_eq.2, h1e.2, h2e.2, ← hsum12, ← hsum123, ← integral_const_mul]
  exact setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by dsimp [comp0]; ring

/-- Exact degree-sum identity for `MK5`/`MB3`: testing `Y = ∑ d_i G_i - uH` against a cutoff `ζ`. -/
theorem cluster_degree_from_cutoff {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {Hε : ℂ → ℝ} (hHε : ContinuousOn Hε (closure Ω))
    (uH : XSub hΩ D) (huH : ∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε z * comp0 V.1 z ∂μχ D)
    (d : Fin D.N → ℤ) (S : Finset (Fin D.N))
    {ζ : ℂ → ℝ} (hζ_tf : IsTestFun D ζ)
    (hζ_one : ∀ i ∈ S, ζ (D.zs i) = 1) (hζ_zero : ∀ j ∈ Sᶜ, ζ (D.zs j) = 0) :
    let Y : XSub hΩ D := (∑ i, (d i : ℝ) • Gvec hΩ D i) - uH
    2 * Real.pi * ∑ i ∈ S, (d i : ℝ) =
      ∫ z in Ω, (D.χ z * (comp0 Y.1 z + Hε z) * ζ z +
        wFun D z * (comp1 Y.1 z * dx ζ z + comp2 Y.1 z * dy ζ z)) := by
  intro Y
  let Z : XSub hΩ D := ⟨embedTest hΩ D ζ hζ_tf, Submodule.le_topologicalClosure _ ⟨ζ, hζ_tf, rfl⟩⟩
  have h1 : @inner ℝ (XSub hΩ D) _ Y Z = ∑ i ∈ S, (d i : ℝ) - ∫ z, Hε z * comp0 Z.1 z ∂μχ D := by
    change @inner ℝ (HSpace D) _ ((∑ i, (d i : ℝ) • Gvec hΩ D i) - uH).1 Z.1 = _
    rw [Submodule.coe_sub, inner_sub_left, show (∑ i, (d i : ℝ) • Gvec hΩ D i).1 = ∑ i, (d i : ℝ) • (Gvec hΩ D i).1 from
      map_sum (XSub hΩ D).subtype _ _, sum_inner]
    have hsum : ∑ i : Fin D.N, @inner ℝ (HSpace D) _ ((d i : ℝ) • (Gvec hΩ D i).1) Z.1 = ∑ i ∈ S, (d i : ℝ) := by
      have : ∀ i : Fin D.N, @inner ℝ (HSpace D) _ ((d i : ℝ) • (Gvec hΩ D i).1) Z.1 = (d i : ℝ) * ζ (D.zs i) := fun i => by
        rw [real_inner_smul_left]; change (d i : ℝ) * @inner ℝ (XSub hΩ D) _ (Gvec hΩ D i) Z = _
        rw [inner_Gvec, evalCLM_embedTest hΩ D i hζ_tf]
      simp_rw [this]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by rw [hζ_zero j (Finset.mem_compl.mpr hj), mul_zero]]
      exact Finset.sum_congr rfl fun i hi => by rw [hζ_one i hi, mul_one]
    rw [hsum]; congr 1; exact huH Z
  obtain ⟨hL_i, hinner_eq⟩ := inner_embedTest_gen hΩ D Y.1 hζ_tf
  have h2 : @inner ℝ (XSub hΩ D) _ Y Z + ∫ z, Hε z * comp0 Z.1 z ∂μχ D =
      (2 * Real.pi)⁻¹ * ∫ z in Ω, (D.χ z * (comp0 Y.1 z + Hε z) * ζ z +
        wFun D z * (comp1 Y.1 z * dx ζ z + comp2 Y.1 z * dy ζ z)) := by
    change @inner ℝ (HSpace D) _ Y.1 (embedTest hΩ D ζ hζ_tf) + _ = _
    rw [hinner_eq]
    have hH_eq : ∫ z, Hε z * comp0 Z.1 z ∂μχ D = (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * Hε z * ζ z := by
      obtain ⟨χ_lo, hχ_lo, hχ_bd⟩ := exists_chi_min hΩ D
      have hq := volume_restrict_ac_much' D hΩ.1.measurableSet (Set.Subset.refl Ω) hχ_lo hχ_bd
      have hζ_ae : ∀ᵐ z ∂(volume.restrict Ω), comp0 (embedTest hΩ D ζ hζ_tf) z = ζ z :=
        hq (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
          (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (memLp_packGrad hΩ D hζ_tf).coeFn_toLp))
      have hdm : Measurable (fun z : ℂ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_χ D))
      unfold μχ; rw [integral_withDensity_eq_integral_toReal_smul hdm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hζ_ae] with z hz hζz
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (D.hχ_pos z (subset_closure hz)).le), smul_eq_mul]
      change _ * (Hε z * comp0 (embedTest hΩ D ζ hζ_tf) z) = _
      rw [hζz]; ring
    have hH_i : IntegrableOn (fun z => D.χ z * Hε z * ζ z) Ω volume :=
      (((D.hχ_cd.continuous.continuousOn.mul hHε).mul hζ_tf.1.continuous.continuousOn).integrableOn_compact
        hΩ.2.2.1).mono_set subset_closure
    have hadd_LH := MeasureTheory.integral_add hL_i hH_i
    rw [hH_eq, ← mul_add, ← hadd_LH]
    congr 1; exact setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have htot := h1.symm ▸ h2
  have := congrArg ((2 * Real.pi) * ·) htot
  simp only [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at this
  linarith only [this]

/-- Cluster bounds for `MK5`/`MB3`:
    cross-boundary weight sum `≤ ‖ζ‖_X²` and row-sum total `≥ c_g > 0`! -/
theorem cluster_rowSum_and_cross_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    (S : Finset (Fin D.N)) {i₀ : Fin D.N} (hi₀ : i₀ ∈ S)
    {ζ : ℂ → ℝ} (hζ_tf : IsTestFun D ζ)
    (hζ_one : ∀ i ∈ S, ζ (D.zs i) = 1)
    (hζ_zero : ∀ j ∈ Sᶜ, ζ (D.zs j) = 0)
    {R L_P k_hi χ_lo : ℝ} (hR : 0 < R) (hLP_pos : 0 < L_P) (hk_hi : 0 < k_hi) (hχ_lo : 0 < χ_lo)
    (hk_bd : ∀ z ∈ closure Ω, D.k z ≤ k_hi)
    (hχ_bd : ∀ z ∈ closure Ω, χ_lo ≤ D.χ z)
    (hLP : ∀ z ∈ Ω, ‖D.P z‖ ≤ L_P * ‖z - D.zs i₀‖)
    (_hball_sub : Metric.closedBall (D.zs i₀) R ⊆ Ω)
    (hsmall : 2 * R * L_P * Real.sqrt k_hi * ‖embedTest hΩ D ζ hζ_tf‖ ≤ 1 / 2) :
    (∑ i ∈ S, ∑ j ∈ Sᶜ, (-Lmat hΩ D i j)) ≤ ‖embedTest hΩ D ζ hζ_tf‖ ^ 2 ∧
    (2 * Real.pi)⁻¹ * (χ_lo * (Real.pi * R ^ 2 / 2)) ≤ ∑ i ∈ S, ∑ j : Fin D.N, Lmat hΩ D i j := by
  let W : XSub hΩ D := ∑ i ∈ S, Vvec hΩ D i
  let Z : XSub hΩ D := ⟨embedTest hΩ D ζ hζ_tf, Submodule.le_topologicalClosure _ ⟨ζ, hζ_tf, rfl⟩⟩
  have hW_ev : ∀ k : Fin D.N, evalCLM hΩ D k W = if k ∈ S then 1 else 0 := fun k => by
    simp [W, map_sum, evalCLM_Vvec]
  have hZ_ev : ∀ k : Fin D.N, evalCLM hΩ D k Z = if k ∈ S then 1 else 0 := fun k => by
    rw [evalCLM_embedTest hΩ D k hζ_tf]
    split_ifs with hk
    · exact hζ_one k hk
    · exact hζ_zero k (Finset.mem_compl.mpr hk)
  have horth : @inner ℝ (XSub hΩ D) _ W (Z - W) = 0 := by
    change @inner ℝ (HSpace D) _ W.1 (Z - W).1 = 0
    rw [show W.1 = ∑ i ∈ S, (Vvec hΩ D i).1 from map_sum (XSub hΩ D).subtype _ _, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := inner_Vvec hΩ D i (Z - W)
    change @inner ℝ (HSpace D) _ (Vvec hΩ D i).1 (Z - W).1 = _ at hi
    rw [hi]; simp [map_sub, hZ_ev, hW_ev]
  have hW_norm_le : ‖W‖ ^ 2 ≤ ‖Z‖ ^ 2 := by
    have hpyth : ‖Z‖ ^ 2 = ‖W‖ ^ 2 + ‖Z - W‖ ^ 2 := by
      have : Z = W + (Z - W) := by abel
      conv_lhs => rw [this]
      rw [norm_add_sq_real, horth]; ring
    nlinarith only [hpyth, sq_nonneg ‖Z - W‖]
  have hW_sq_eq : ‖W‖ ^ 2 = ∑ i ∈ S, ∑ j ∈ S, Lmat hΩ D i j := by
    rw [← real_inner_self_eq_norm_sq]
    change @inner ℝ (HSpace D) _ W.1 W.1 = _
    rw [show W.1 = ∑ i ∈ S, (Vvec hΩ D i).1 from map_sum (XSub hΩ D).subtype _ _, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => inner_Vvec_Vvec hΩ D i j
  have hsplit : ∑ i ∈ S, ∑ j ∈ S, Lmat hΩ D i j =
      (∑ i ∈ S, ∑ j : Fin D.N, Lmat hΩ D i j) + ∑ i ∈ S, ∑ j ∈ Sᶜ, (-Lmat hΩ D i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpart := (Finset.sum_add_sum_compl S (fun j : Fin D.N => Lmat hΩ D i j)).symm
    rw [hpart, Finset.sum_neg_distrib]; ring
  have hrows_nn : 0 ≤ ∑ i ∈ S, ∑ j : Fin D.N, Lmat hΩ D i j :=
    Finset.sum_nonneg fun i _ => (rowSum_Lmat_pos hΩ D i).le
  refine ⟨by
    have hZn : ‖Z‖ = ‖embedTest hΩ D ζ hζ_tf‖ := rfl
    rw [hZn] at hW_norm_le
    linarith only [hW_norm_le, hW_sq_eq, hsplit, hrows_nn], ?_⟩
  -- Row-sum lower bound via `rowSum_Lmat_ge_integral` + `trace_avg_lipschitz_X` on `W` at `i₀`
  have hrow_ge : (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 W.1 z ≤ ∑ i ∈ S, ∑ j : Fin D.N, Lmat hΩ D i j := by
    have hsum_int : ∫ z in Ω, D.χ z * comp0 W.1 z = ∑ i ∈ S, ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D i).1 z := by
      have hq := volume_restrict_ac_much' D hΩ.1.measurableSet (Set.Subset.refl Ω) hχ_lo hχ_bd
      have hadd_int : ∀ T : Finset (Fin D.N),
          IntegrableOn (fun z => D.χ z * comp0 (∑ i ∈ T, (Vvec hΩ D i).1) z) Ω volume ∧
          ∫ z in Ω, D.χ z * comp0 (∑ i ∈ T, (Vvec hΩ D i).1) z =
            ∑ i ∈ T, ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D i).1 z := fun T => by
        induction T using Finset.induction_on with
        | empty =>
          have hz : ∀ᵐ z ∂(volume.restrict Ω), D.χ z * comp0 (0 : HSpace D) z = 0 :=
            Filter.Eventually.mono (hq (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
              (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (Lp.coeFn_zero ℝ 2 (μtot D)))))
              fun z h => by dsimp only [id_eq, Pi.zero_apply] at h; rw [comp0, h, mul_zero]
          exact ⟨(integrableOn_zero (μ := volume) (s := Ω)).congr (hz.mono fun _ h => h.symm), by simp [integral_congr_ae hz]⟩
        | @insert a T ha ih =>
          have hae_add : ∀ᵐ z ∂(volume.restrict Ω),
              D.χ z * comp0 ((Vvec hΩ D a).1 + ∑ i ∈ T, (Vvec hΩ D i).1) z =
                D.χ z * comp0 (Vvec hΩ D a).1 z + D.χ z * comp0 (∑ i ∈ T, (Vvec hΩ D i).1) z :=
            Filter.Eventually.mono (hq (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
              (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl))
                (Lp.coeFn_add (Vvec hΩ D a).1 (∑ i ∈ T, (Vvec hΩ D i).1))))) fun z h => by
              dsimp only [id_eq, Pi.add_apply] at h
              change D.χ z * (((Vvec hΩ D a).1 + ∑ i ∈ T, (Vvec hΩ D i).1) (0, z)) = _
              rw [h]; dsimp [comp0]; ring
          have ha_i : IntegrableOn (fun z => D.χ z * comp0 (Vvec hΩ D a).1 z) Ω volume := by
            have hi := (setIntegral_abs_comp0_le' hΩ D hχ_lo hχ_bd hΩ.1.measurableSet (Set.Subset.refl Ω) (Vvec hΩ D a).1).1
            obtain ⟨Mχ, hMχ⟩ := hΩ.2.2.1.exists_bound_of_continuousOn D.hχ_cd.continuous.continuousOn
            exact (hi.norm.const_mul (max Mχ 0)).mono' (D.hχ_cd.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
              ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_right ((show |D.χ z| ≤ Mχ by simpa [Real.norm_eq_abs] using hMχ z (subset_closure hz)).trans (le_max_left _ _)) (abs_nonneg _))
          refine ⟨by rw [Finset.sum_insert ha]; exact Integrable.congr (ha_i.add ih.1) (hae_add.mono fun _ h => h.symm), ?_⟩
          rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_congr_ae hae_add, MeasureTheory.integral_add ha_i ih.1, ih.2]
      rw [show W.1 = ∑ i ∈ S, (Vvec hΩ D i).1 from map_sum (XSub hΩ D).subtype _ _]
      exact (hadd_int S).2
    rw [hsum_int, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => rowSum_Lmat_ge_integral hΩ D i
  have hW_nn : ∀ᵐ z ∂(volume.restrict Ω), 0 ≤ comp0 W.1 z := by
    have hq := volume_restrict_ac_much' D hΩ.1.measurableSet (Set.Subset.refl Ω) hχ_lo hχ_bd
    have heach : ∀ i : Fin D.N, ∀ᵐ z ∂(volume.restrict Ω), 0 ≤ comp0 (Vvec hΩ D i).1 z :=
      fun i => hq (Vvec_comp0_nonneg hΩ D i)
    have hadd : ∀ T : Finset (Fin D.N), ∀ᵐ z ∂(volume.restrict Ω), 0 ≤ comp0 (∑ i ∈ T, (Vvec hΩ D i).1) z := fun T => by
      induction T using Finset.induction_on with
      | empty =>
        exact Filter.Eventually.mono (hq (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
          (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (Lp.coeFn_zero ℝ 2 (μtot D)))))
          fun z hz => by dsimp only [id_eq, Pi.zero_apply] at hz; rw [Finset.sum_empty]; change 0 ≤ (0 : HSpace D) (0, z); rw [hz]
      | @insert a T ha ih =>
        filter_upwards [ih, heach a, hq (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
          (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl))
            (Lp.coeFn_add (Vvec hΩ D a).1 (∑ i ∈ T, (Vvec hΩ D i).1))))] with z h1 h2 h3
        rw [Finset.sum_insert ha]; exact (add_nonneg h2 h1).trans_eq h3.symm
    rw [show W.1 = ∑ i ∈ S, (Vvec hΩ D i).1 from map_sum (XSub hΩ D).subtype _ _]
    exact hadd S
  have htr := trace_avg_lipschitz_X hΩ D i₀ hR hLP_pos hk_hi hk_bd hLP W
  rw [hW_ev i₀, ite_eq_left hi₀] at htr
  have hW_n_le : ‖W‖ ≤ ‖Z‖ := by nlinarith only [hW_norm_le, norm_nonneg W, norm_nonneg Z]
  have herr_le : 2 * R * L_P * Real.sqrt k_hi * ‖W‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hW_n_le (by positivity)).trans hsmall
  have havg_ge : 1 / 2 ≤ (Real.pi * R ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall (D.zs i₀) R, comp0 W.1 z := by
    linarith only [(abs_le.mp htr).2, herr_le]
  have hint_ge : Real.pi * R ^ 2 / 2 ≤ ∫ z in Ω ∩ Metric.closedBall (D.zs i₀) R, comp0 W.1 z := by
    have hp : 0 < Real.pi * R ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left havg_ge hp.le
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at this
    linarith only [this]
  have hχW_ge : χ_lo * (Real.pi * R ^ 2 / 2) ≤ ∫ z in Ω, D.χ z * comp0 W.1 z := by
    obtain ⟨Mχ, hMχ⟩ := hΩ.2.2.1.exists_bound_of_continuousOn D.hχ_cd.continuous.continuousOn
    have hχW_i : IntegrableOn (fun z => D.χ z * comp0 W.1 z) Ω volume := by
      have hi := (setIntegral_abs_comp0_le' hΩ D hχ_lo hχ_bd hΩ.1.measurableSet (Set.Subset.refl Ω) W.1).1
      exact (hi.norm.const_mul (max Mχ 0)).mono' (D.hχ_cd.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
        ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right ((show |D.χ z| ≤ Mχ by simpa [Real.norm_eq_abs] using hMχ z (subset_closure hz)).trans (le_max_left _ _)) (abs_nonneg _))
    have hS0 : Ω ∩ Metric.closedBall (D.zs i₀) R ⊆ Ω := Set.inter_subset_left
    have hW_S0_nn : ∀ᵐ z ∂(volume.restrict (Ω ∩ Metric.closedBall (D.zs i₀) R)), 0 ≤ comp0 W.1 z :=
      ae_mono (Measure.restrict_mono hS0 le_rfl) hW_nn
    have h1 : χ_lo * ∫ z in Ω ∩ Metric.closedBall (D.zs i₀) R, comp0 W.1 z ≤
        ∫ z in Ω ∩ Metric.closedBall (D.zs i₀) R, D.χ z * comp0 W.1 z := by
      rw [← integral_const_mul]
      refine integral_mono_ae
        ((setIntegral_abs_comp0_le' hΩ D hχ_lo hχ_bd (hΩ.1.measurableSet.inter Metric.isClosed_closedBall.measurableSet) hS0 W.1).1.const_mul χ_lo)
        (hχW_i.mono_set hS0) ?_
      filter_upwards [hW_S0_nn, ae_restrict_mem (hΩ.1.measurableSet.inter Metric.isClosed_closedBall.measurableSet)] with z hnn hz
      exact mul_le_mul_of_nonneg_right (hχ_bd z (subset_closure hz.1)) hnn
    have h2 : ∫ z in Ω ∩ Metric.closedBall (D.zs i₀) R, D.χ z * comp0 W.1 z ≤
        ∫ z in Ω, D.χ z * comp0 W.1 z :=
      setIntegral_mono_set hχW_i
        (by filter_upwards [hW_nn, ae_restrict_mem hΩ.1.measurableSet] with z hnn hz
            exact mul_nonneg (hχ_lo.le.trans (hχ_bd z (subset_closure hz))) hnn)
        (Filter.Eventually.of_forall fun _ hz => hz.1)
    exact (mul_le_mul_of_nonneg_left hint_ge hχ_lo.le).trans (h1.trans h2)
  exact (mul_le_mul_of_nonneg_left hχW_ge (by positivity)).trans hrow_ge

end StrictPos
end GeoFreeBdy

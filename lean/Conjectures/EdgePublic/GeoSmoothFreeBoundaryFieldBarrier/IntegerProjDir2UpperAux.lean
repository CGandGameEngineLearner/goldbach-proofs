import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Mollify
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRow
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridCohomology
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjCollar
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2Ext
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2Pot
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2Final

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace IntProj

open WeightedX GridCohom Mollify

/-! ### Step 7: Smooth cutoffs, collar push-in, mollification, and `fixed_mod_upper_bound` -/

lemma smooth_radial_cutoff_1d :
    ∃ (β : ℝ → ℝ) (M_β : ℝ),
      ContDiff ℝ smTop β ∧ 0 ≤ M_β ∧
      (∀ t : ℝ, 0 ≤ β t ∧ β t ≤ 1) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → β t = 1) ∧
      (∀ t : ℝ, 1 ≤ t → β t = 0) ∧
      (∀ t : ℝ, |deriv β t| ≤ M_β) := by
  let β : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t - 1 / 4) / (3 / 4))
  have hβ_sm : ContDiff ℝ smTop β :=
    contDiff_const.sub (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le
      (by change WithTop.some (⊤ : WithTop ℕ) ≤ WithTop.some (⊤ : ℕ∞); rfl)).comp
      ((contDiff_id.sub contDiff_const).div_const (3 / 4)))
  have hβ_rg : ∀ t : ℝ, 0 ≤ β t ∧ β t ≤ 1 := fun t =>
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self 1 (Real.smoothTransition.nonneg _)⟩
  have hβ_one : ∀ t : ℝ, t ≤ 1 / 4 → β t = 1 := fun t ht => by
    dsimp [β]; rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [ht]) (by norm_num)), sub_zero]
  have hβ_zero : ∀ t : ℝ, 1 ≤ t → β t = 0 := fun t ht => by
    dsimp [β]; rw [Real.smoothTransition.one_of_one_le (by linarith only [ht]), sub_self]
  have hdc : Continuous (deriv β) := hβ_sm.continuous_deriv one_le_smTop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn hdc.continuousOn
  refine ⟨β, max M 0, hβ_sm, le_max_right _ _, hβ_rg,
    fun t _ ht1 => hβ_one t ht1, hβ_zero, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 2
  · exact (show |deriv β t| ≤ M from by simpa [Real.norm_eq_abs] using hM t ht).trans (le_max_left _ _)
  · simp only [Set.mem_Icc, not_and_or, not_le] at ht
    rcases ht with hlt | hgt
    · have hev : β =ᶠ[nhds t] fun _ => 1 :=
        Filter.eventually_of_mem (Iio_mem_nhds (by linarith only [hlt] : t < 1 / 4)) fun s hs => hβ_one s (le_of_lt hs)
      rw [hev.deriv_eq]; simp
    · have hev : β =ᶠ[nhds t] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds (by linarith only [hgt] : 1 < t)) fun s hs => hβ_zero s (le_of_lt hs)
      rw [hev.deriv_eq]; simp

lemma energy_mag_identity {a H Hε B_star χ B y : ℝ} {ε : ℝ}
    (hε : 0 < ε) (ha : 0 < a)
    (hχ : χ = ((1 + ε) * a)⁻¹) (hHε : Hε = H + ε * a * B_star) (hB : B = χ * (y + Hε)) :
    (a * B - H) ^ 2 / a + ε * a * (B - B_star) ^ 2 =
      χ * y ^ 2 + ε / (1 + ε) * a * (B_star - H / a) ^ 2 := by
  have h1e : 1 + ε ≠ 0 := by linarith only [hε]
  have ha0 : a ≠ 0 := ha.ne'
  rw [hB, hχ, hHε]; field_simp [h1e, ha0]; ring

lemma setIntegral_sq_add_le_tol {Ω : Set ℂ} {g h : ℂ → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω)) (hh : MemLp h 2 (volume.restrict Ω))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ γ > 0, (∫ z in Ω, (g z - h z) ^ 2) ≤ γ →
      (∫ z in Ω, g z ^ 2) ≤ (∫ z in Ω, h z ^ 2) + τ := by
  let Ih := max (∫ z in Ω, h z ^ 2) 0
  let α : ℝ := τ / (2 * (Ih + 1))
  have hα : 0 < α := div_pos hτ (by positivity)
  let γ : ℝ := τ / (2 * (1 + α⁻¹))
  have hγ : 0 < γ := div_pos hτ (by positivity)
  refine ⟨γ, hγ, fun hdiff => ?_⟩
  have hpt : ∀ z : ℂ, g z ^ 2 ≤ (1 + α) * h z ^ 2 + (1 + α⁻¹) * (g z - h z) ^ 2 := fun z => by
    have hsq : 0 ≤ α * h z ^ 2 - 2 * h z * (g z - h z) + α⁻¹ * (g z - h z) ^ 2 := by
      have : α * (h z - α⁻¹ * (g z - h z)) ^ 2 = α * h z ^ 2 - 2 * h z * (g z - h z) + α⁻¹ * (g z - h z) ^ 2 := by
        field_simp [hα.ne']; ring
      rw [← this]; positivity
    have heq : g z ^ 2 = h z ^ 2 + 2 * h z * (g z - h z) + (g z - h z) ^ 2 := by ring
    linarith only [hsq, heq]
  have hi_g := hg.integrable_sq
  have hi_h := hh.integrable_sq
  have hi_d : Integrable (fun z => (g z - h z) ^ 2) (volume.restrict Ω) := (hg.sub hh).integrable_sq
  have hmono : (∫ z in Ω, g z ^ 2) ≤
      (1 + α) * (∫ z in Ω, h z ^ 2) + (1 + α⁻¹) * ∫ z in Ω, (g z - h z) ^ 2 := by
    calc ∫ z in Ω, g z ^ 2
        ≤ ∫ z in Ω, ((1 + α) * h z ^ 2 + (1 + α⁻¹) * (g z - h z) ^ 2) :=
          integral_mono hi_g ((hi_h.const_mul _).add (hi_d.const_mul _)) hpt
      _ = (1 + α) * (∫ z in Ω, h z ^ 2) + (1 + α⁻¹) * ∫ z in Ω, (g z - h z) ^ 2 := by
          rw [integral_add (hi_h.const_mul _) (hi_d.const_mul _), integral_const_mul, integral_const_mul]
  have hIh_nn : 0 ≤ ∫ z in Ω, h z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h1 : α * ∫ z in Ω, h z ^ 2 ≤ τ / 2 := by
    calc α * ∫ z in Ω, h z ^ 2 ≤ α * (Ih + 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [le_max_left (∫ z in Ω, h z ^ 2) 0]) hα.le
      _ = τ / 2 := by dsimp [α]; field_simp [(show Ih + 1 ≠ 0 by positivity)]
  have h2 : (1 + α⁻¹) * ∫ z in Ω, (g z - h z) ^ 2 ≤ τ / 2 := by
    calc (1 + α⁻¹) * ∫ z in Ω, (g z - h z) ^ 2 ≤ (1 + α⁻¹) * γ :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = τ / 2 := by dsimp [γ]; field_simp [(show 1 + α⁻¹ ≠ 0 by positivity)]
  linarith only [hmono, h1, h2]

lemma exists_small_setIntegral_vanish {Ω : Set ℂ} (hΩm : MeasurableSet Ω) {f : ℂ → ℝ}
    (hf : IntegrableOn f Ω volume) (hf_nn : ∀ z ∈ Ω, 0 ≤ f z)
    (S : ℝ → Set ℂ)
    (hSm : ∀ t > 0, MeasurableSet (S t))
    (hSsub : ∀ t > 0, S t ⊆ Ω)
    (hSev : ∀ᵐ z ∂(volume.restrict Ω), ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → z ∉ S t)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → (∫ z in S t, f z) ≤ τ := by
  have hlim : Tendsto (fun t : ℝ => ∫ z in Ω, (S t).indicator f z) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : (∫ _z in Ω, (0 : ℝ)) = 0 := by simp
    conv_rhs => rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ hf ?_
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
        hf.aestronglyMeasurable.indicator (hSm t ht)
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
        (ae_restrict_mem hΩm).mono fun z hzΩ => by
          by_cases hzs : z ∈ S t
          · rw [Set.indicator_of_mem hzs, Real.norm_of_nonneg (hf_nn z hzΩ)]
          · rw [Set.indicator_of_notMem hzs, norm_zero]; exact hf_nn z hzΩ
    · exact hSev.mono fun z ⟨t₀, ht₀, hnot⟩ =>
        tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₀) fun t ht =>
          (Set.indicator_of_notMem (hnot t ht.1 ht.2) f).symm)
  have hmem := (Metric.tendsto_nhds.mp hlim τ hτ)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  refine ⟨r, hr, fun t ht0 htr => ?_⟩
  have hball : t ∈ Metric.ball (0 : ℝ) r ∩ Set.Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htr, ht0⟩
  have hlt : dist (∫ z in Ω, (S t).indicator f z) 0 < τ := hsub hball
  rw [Real.dist_eq, sub_zero] at hlt
  have heq : (∫ z in Ω, (S t).indicator f z) = ∫ z in S t, f z := by
    rw [integral_indicator (hSm t ht0), Measure.restrict_restrict (hSm t ht0),
        Set.inter_eq_left.mpr (hSsub t ht0)]
  rw [heq] at hlt
  exact (le_abs_self _).trans hlt.le

lemma exists_cutoff_with_tsupport {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) (hWc_ne : Wᶜ.Nonempty) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ smTop χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ K, χ z = 1) ∧ tsupport χ ⊆ W := by
  obtain ⟨d, hd_pos, hd⟩ : ∃ d > 0, ∀ z ∈ K, d ≤ Metric.infDist z Wᶜ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne (Metric.continuous_infDist_pt Wᶜ).continuousOn
      have hpos : 0 < Metric.infDist z₀ Wᶜ :=
        (hW.isClosed_compl.notMem_iff_infDist_pos hWc_ne).mp (fun h => h (hKW hz₀))
      exact ⟨Metric.infDist z₀ Wᶜ, hpos, fun z hz => hmin hz⟩
    · exact ⟨1, one_pos, fun z hz => False.elim (hKne ⟨z, hz⟩)⟩
  let W' : Set ℂ := {z : ℂ | d / 2 < Metric.infDist z Wᶜ}
  have hW'_open : IsOpen W' := isOpen_lt continuous_const (Metric.continuous_infDist_pt Wᶜ)
  have hKW' : K ⊆ W' := fun z hz => lt_of_lt_of_le (half_lt_self hd_pos) (hd z hz)
  obtain ⟨χ, hχ_cd, hχ_rg, hχ_one, _, hχ_zero⟩ := exists_smooth_cutoff hK hW'_open hKW'
  refine ⟨χ, hχ_cd, hχ_rg, hχ_one, ?_⟩
  have hcl_sub : tsupport χ ⊆ {z : ℂ | d / 2 ≤ Metric.infDist z Wᶜ} :=
    closure_minimal (fun z hz => by
      by_contra hlt
      exact hz (hχ_zero z fun hm => by
        have hlt' : ¬(d / 2 ≤ Metric.infDist z Wᶜ) := hlt
        have hm' : d / 2 < Metric.infDist z Wᶜ := hm
        exact hlt' hm'.le))
      (isClosed_le continuous_const (Metric.continuous_infDist_pt Wᶜ))
  intro z hz; by_contra hzW
  have h1 : d / 2 ≤ Metric.infDist z Wᶜ := hcl_sub hz
  have h2 : Metric.infDist z Wᶜ = 0 := Metric.infDist_zero_of_mem hzW
  linarith only [h1, h2, hd_pos]

lemma ball_subset_open_of_infDist {Ω : Set ℂ} (hΩo : IsOpen Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ : ρ ≤ Metric.infDist z₀ (frontier Ω)) :
    Metric.ball z₀ ρ ⊆ Ω := by
  have hconn : IsConnected (Metric.ball z₀ ρ) := (convex_ball z₀ ρ).isConnected (Metric.nonempty_ball.mpr hρ_pos)
  have hno_fr : Disjoint (Metric.ball z₀ ρ) (frontier Ω) := by
    rw [Set.disjoint_left]; intro w hw hwf
    have h1 := Metric.infDist_le_dist_of_mem (x := z₀) hwf
    rw [Metric.mem_ball, dist_comm] at hw; linarith only [hρ, h1, hw]
  intro z hz; by_contra hnot
  have h1 : (Metric.ball z₀ ρ ∩ Ω).Nonempty := ⟨z₀, Metric.mem_ball_self hρ_pos, hz₀⟩
  have h2 : (Metric.ball z₀ ρ ∩ (closure Ω)ᶜ).Nonempty :=
    ⟨z, hz, fun hcl => Set.disjoint_left.mp hno_fr hz ⟨hcl, fun hi => hnot (interior_subset hi)⟩⟩
  have hcov : Metric.ball z₀ ρ ⊆ Ω ∪ (closure Ω)ᶜ := fun w hw => by
    by_cases hwΩ : w ∈ Ω; exact Or.inl hwΩ
    exact Or.inr fun hcl => Set.disjoint_left.mp hno_fr hw ⟨hcl, fun hi => hwΩ (interior_subset hi)⟩
  have hdisj : Metric.ball z₀ ρ ∩ (Ω ∩ (closure Ω)ᶜ) = ∅ := by
    ext w; simp; intro _ hw; exact subset_closure hw
  have := hconn.2 Ω (closure Ω)ᶜ hΩo isClosed_closure.isOpen_compl hcov h1 h2
  rw [hdisj] at this; exact Set.not_nonempty_empty this

lemma eta_curl_zero {p z : ℂ} (hne : z ≠ p) :
    dx (etaY p) z - dy (etaX p) z = 0 := by
  have hns : (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 ≠ 0 := by
    have : 0 < Complex.normSq (z - p) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
    rw [Complex.normSq_apply] at this; simp only [Complex.sub_re, Complex.sub_im] at this; linarith only [this]
  let D : ℝ := (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2
  have hdxY : dx (etaY p) z = (1 * D - (z.re - p.re) * (2 * (z.re - p.re))) / D ^ 2 := by
    have hline : (fun t : ℝ => etaY p (z + (t : ℂ))) = fun t => ((z.re - p.re) + t) / (((z.re - p.re) + t) ^ 2 + (z.im - p.im) ^ 2) :=
      funext fun t => by dsimp [etaY]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
    have hd_num : HasDerivAt (fun t : ℝ => (z.re - p.re) + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    have hd_den : HasDerivAt (fun t : ℝ => ((z.re - p.re) + t) ^ 2 + (z.im - p.im) ^ 2) (2 * (z.re - p.re)) 0 :=
      (((hd_num.mul hd_num).add_const ((z.im - p.im) ^ 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by dsimp only [Pi.mul_apply]; ring))
        |>.congr_deriv (by ring)
    change deriv (fun t : ℝ => etaY p (z + (t : ℂ))) 0 = _
    rw [hline]
    exact (hd_num.div hd_den (by simpa only [add_zero] using hns)).deriv.trans (by simp only [add_zero, D])
  have hdyX : dy (etaX p) z = (-(1 * D - (z.im - p.im) * (2 * (z.im - p.im)))) / D ^ 2 := by
    have hline : (fun t : ℝ => etaX p (z + Complex.I * (t : ℂ))) = fun t => -(((z.im - p.im) + t) / ((z.re - p.re) ^ 2 + ((z.im - p.im) + t) ^ 2)) :=
      funext fun t => by dsimp [etaX]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
    have hd_num : HasDerivAt (fun t : ℝ => (z.im - p.im) + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    have hd_den : HasDerivAt (fun t : ℝ => (z.re - p.re) ^ 2 + ((z.im - p.im) + t) ^ 2) (2 * (z.im - p.im)) 0 :=
      (((hd_num.mul hd_num).const_add ((z.re - p.re) ^ 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by dsimp only [Pi.mul_apply]; ring))
        |>.congr_deriv (by ring)
    change deriv (fun t : ℝ => etaX p (z + Complex.I * (t : ℂ))) 0 = _
    rw [hline]
    exact (hd_num.div hd_den (by simpa only [add_zero] using hns)).neg.deriv.trans (by simp only [add_zero, neg_div, D])
  rw [hdxY, hdyX]
  have hDn : D ≠ 0 := hns
  field_simp [hDn]; ring

lemma grad_norm_sq_le_complex {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) {z : ℂ} (hPz : P z ≠ 0) :
    dx (fun w => ‖P w‖) z ^ 2 + dy (fun w => ‖P w‖) z ^ 2 ≤
      dx (fun w => (P w).re) z ^ 2 + dy (fun w => (P w).re) z ^ 2 +
      dx (fun w => (P w).im) z ^ 2 + dy (fun w => (P w).im) z ^ 2 := by
  have hns : (P z).re ^ 2 + (P z).im ^ 2 = ‖P z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hns_pos : 0 < ‖P z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hPz) 2
  have hre_d := (contDiff_re hP).differentiable smTop_ne_zero z
  have him_d := (contDiff_im hP).differentiable smTop_ne_zero z
  have hf_eq : ∀ (d_u d_v : ℝ),
      (((P z).re * d_u + (P z).im * d_v) / ‖P z‖) ^ 2 ≤ d_u ^ 2 + d_v ^ 2 := fun d_u d_v => by
    have hcs : ((P z).re * d_u + (P z).im * d_v) ^ 2 ≤ ((P z).re ^ 2 + (P z).im ^ 2) * (d_u ^ 2 + d_v ^ 2) := by
      nlinarith only [sq_nonneg ((P z).re * d_v - (P z).im * d_u)]
    rw [div_pow, div_le_iff₀ hns_pos]; nlinarith only [hcs, hns]
  have hfd_norm : HasFDerivAt (fun w => ‖P w‖)
      (((P z).re / ‖P z‖) • fderiv ℝ (fun w => (P w).re) z +
        ((P z).im / ‖P z‖) • fderiv ℝ (fun w => (P w).im) z) z := by
    have hsq : HasFDerivAt (fun w => (P w).re ^ 2 + (P w).im ^ 2)
        ((2 * (P z).re) • fderiv ℝ (fun w => (P w).re) z +
          (2 * (P z).im) • fderiv ℝ (fun w => (P w).im) z) z := by
      have h1 : HasFDerivAt (fun w => (P w).re ^ 2) ((2 * (P z).re) • fderiv ℝ (fun w => (P w).re) z) z := by
        simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using hre_d.hasFDerivAt.pow 2
      have h2 : HasFDerivAt (fun w => (P w).im ^ 2) ((2 * (P z).im) • fderiv ℝ (fun w => (P w).im) z) z := by
        simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using him_d.hasFDerivAt.pow 2
      exact h1.add h2
    have hrt := (Real.hasDerivAt_sqrt (by rw [hns]; exact hns_pos.ne')).comp_hasFDerivAt z hsq
    have hfun : (Real.sqrt ∘ fun w => (P w).re ^ 2 + (P w).im ^ 2) = fun w => ‖P w‖ :=
      funext fun w => by change Real.sqrt _ = _; rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
    rw [hfun] at hrt
    have hL : (1 / (2 * Real.sqrt ((P z).re ^ 2 + (P z).im ^ 2))) •
        ((2 * (P z).re) • fderiv ℝ (fun w => (P w).re) z +
          (2 * (P z).im) • fderiv ℝ (fun w => (P w).im) z) =
        ((P z).re / ‖P z‖) • fderiv ℝ (fun w => (P w).re) z +
          ((P z).im / ‖P z‖) • fderiv ℝ (fun w => (P w).im) z := by
      rw [hns, Real.sqrt_sq (norm_nonneg _)]; ext v
      simp only [smul_apply, add_apply, smul_eq_mul]
      field_simp [norm_ne_zero_iff.mpr hPz]
    exact hrt.congr_fderiv hL
  have hdx : dx (fun w => ‖P w‖) z = ((P z).re * dx (fun w => (P w).re) z + (P z).im * dx (fun w => (P w).im) z) / ‖P z‖ := by
    rw [dx_eq_fderiv hfd_norm.differentiableAt, hfd_norm.fderiv, add_apply, smul_apply, smul_apply,
        ← dx_eq_fderiv hre_d, ← dx_eq_fderiv him_d, smul_eq_mul, smul_eq_mul]; ring
  have hdy : dy (fun w => ‖P w‖) z = ((P z).re * dy (fun w => (P w).re) z + (P z).im * dy (fun w => (P w).im) z) / ‖P z‖ := by
    rw [dy_eq_fderiv hfd_norm.differentiableAt, hfd_norm.fderiv, add_apply, smul_apply, smul_apply,
        ← dy_eq_fderiv hre_d, ← dy_eq_fderiv him_d, smul_eq_mul, smul_eq_mul]; ring
  rw [hdx, hdy]
  linarith only [hf_eq (dx (fun w => (P w).re) z) (dx (fun w => (P w).im) z),
    hf_eq (dy (fun w => (P w).re) z) (dy (fun w => (P w).im) z)]

lemma collar_avoids_open {S_dom T_im U : Set ℂ} {Ψ : ℂ → ℂ} {C_col : ℝ}
    (hS_open : IsOpen S_dom) (hTm : MeasurableSet T_im) (hU_open : IsOpen U) (hΨ_c : Continuous Ψ)
    (hdisj : Disjoint T_im U)
    (hbd : ∀ F : ℂ → ENNReal, ∫⁻ z in S_dom, F (Ψ z) ≤ ENNReal.ofReal C_col * ∫⁻ z in T_im, F z) :
    ∀ z ∈ S_dom, Ψ z ∉ U := by
  let F : ℂ → ENNReal := U.indicator (fun _ => (1 : ENNReal))
  have h0 : ∫⁻ z in S_dom, F (Ψ z) = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ z in S_dom, F (Ψ z)
        ≤ ENNReal.ofReal C_col * ∫⁻ z in T_im, F z := hbd F
      _ = ENNReal.ofReal C_col * 0 := by
          congr 1
          rw [setLIntegral_congr_fun hTm fun z hz => Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hz) _]
          simp
      _ = 0 := mul_zero _
  have hvol0 : volume (S_dom ∩ Ψ ⁻¹' U) = 0 := by
    have hsub : ∀ z ∈ S_dom ∩ Ψ ⁻¹' U, F (Ψ z) = 1 := fun z hz => by
      dsimp [F]; exact Set.indicator_of_mem (show Ψ z ∈ U from hz.2) _
    have hle : volume (S_dom ∩ Ψ ⁻¹' U) ≤ ∫⁻ z in S_dom, F (Ψ z) := by
      have hm : MeasurableSet (S_dom ∩ Ψ ⁻¹' U) := hS_open.measurableSet.inter (hU_open.preimage hΨ_c).measurableSet
      rw [show volume (S_dom ∩ Ψ ⁻¹' U) = ∫⁻ _z in S_dom ∩ Ψ ⁻¹' U, (1 : ENNReal) by simp]
      calc ∫⁻ _z in S_dom ∩ Ψ ⁻¹' U, (1 : ENNReal)
          = ∫⁻ z in S_dom ∩ Ψ ⁻¹' U, F (Ψ z) := setLIntegral_congr_fun hm fun z hz => (hsub z hz).symm
        _ ≤ ∫⁻ z in S_dom, F (Ψ z) := lintegral_mono_set Set.inter_subset_left
    exact le_antisymm (hle.trans h0.le) bot_le
  intro z hz hzu
  have hopen : IsOpen (S_dom ∩ Ψ ⁻¹' U) := hS_open.inter (hU_open.preimage hΨ_c)
  exact (hopen.measure_pos volume ⟨z, hz, hzu⟩).ne' hvol0

lemma radial_grad_bound {β : ℝ → ℝ} {M_β δ : ℝ} (hβ_cd : ContDiff ℝ smTop β)
    (hδ : 0 < δ) (hM_β : ∀ t, |deriv β t| ≤ M_β) (_hM_nn : 0 ≤ M_β) (p z : ℂ)
    (hsupp : ‖z - p‖ ≤ δ) :
    dx (fun w : ℂ => β (((w.re - p.re) ^ 2 + (w.im - p.im) ^ 2) / δ ^ 2)) z ^ 2 +
    dy (fun w : ℂ => β (((w.re - p.re) ^ 2 + (w.im - p.im) ^ 2) / δ ^ 2)) z ^ 2 ≤
      4 * M_β ^ 2 / δ ^ 2 := by
  let g : ℂ → ℝ := fun w => ((w.re - p.re) ^ 2 + (w.im - p.im) ^ 2) / δ ^ 2
  have hg_fd : HasFDerivAt g
      ((δ ^ 2)⁻¹ • ((2 * (z.re - p.re)) • Complex.reCLM + (2 * (z.im - p.im)) • Complex.imCLM)) z := by
    have hre : HasFDerivAt (fun w : ℂ => w.re - p.re) Complex.reCLM z :=
      (Complex.reCLM.hasFDerivAt (x := z)).sub_const p.re
    have him : HasFDerivAt (fun w : ℂ => w.im - p.im) Complex.imCLM z :=
      (Complex.imCLM.hasFDerivAt (x := z)).sub_const p.im
    have h1 : HasFDerivAt (fun w : ℂ => (w.re - p.re) * (w.re - p.re)) ((2 * (z.re - p.re)) • Complex.reCLM) z :=
      (hre.mul hre).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
    have h2 : HasFDerivAt (fun w : ℂ => (w.im - p.im) * (w.im - p.im)) ((2 * (z.im - p.im)) • Complex.imCLM) z :=
      (him.mul him).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
    exact ((h1.add h2).const_mul (δ ^ 2)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by dsimp [g]; rw [div_eq_inv_mul]; simp [sq])
  have hfd := ((hβ_cd.of_le one_le_smTop).differentiable one_ne_zero (g z)).hasDerivAt.comp_hasFDerivAt z hg_fd
  have hdx : dx (β ∘ g) z = deriv β (g z) * (2 * (z.re - p.re) / δ ^ 2) := by
    rw [dx_eq_fderiv hfd.differentiableAt, hfd.fderiv]
    simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im, smul_eq_mul]
    ring
  have hdy : dy (β ∘ g) z = deriv β (g z) * (2 * (z.im - p.im) / δ ^ 2) := by
    rw [dy_eq_fderiv hfd.differentiableAt, hfd.fderiv]
    simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_re, Complex.I_im, smul_eq_mul]
    ring
  change dx (β ∘ g) z ^ 2 + dy (β ∘ g) z ^ 2 ≤ _
  rw [hdx, hdy]
  have hns : (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 = ‖z - p‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hd_sq : deriv β (g z) ^ 2 ≤ M_β ^ 2 := by
    have h := hM_β (g z); calc deriv β (g z) ^ 2 = |deriv β (g z)| ^ 2 := (sq_abs _).symm
      _ ≤ M_β ^ 2 := by nlinarith only [h, abs_nonneg (deriv β (g z)), _hM_nn]
  have hnorm_sq : ‖z - p‖ ^ 2 ≤ δ ^ 2 := by nlinarith only [hsupp, norm_nonneg (z - p), hδ]
  have hsum : (deriv β (g z) * (2 * (z.re - p.re) / δ ^ 2)) ^ 2 +
      (deriv β (g z) * (2 * (z.im - p.im) / δ ^ 2)) ^ 2 =
      deriv β (g z) ^ 2 * (4 * ‖z - p‖ ^ 2 / δ ^ 4) := by rw [← hns]; field_simp [hδ.ne']; ring
  rw [hsum]
  calc deriv β (g z) ^ 2 * (4 * ‖z - p‖ ^ 2 / δ ^ 4)
      ≤ M_β ^ 2 * (4 * δ ^ 2 / δ ^ 4) :=
        mul_le_mul hd_sq (div_le_div_of_nonneg_right (by linarith only [hnorm_sq]) (by positivity))
          (by positivity) (sq_nonneg M_β)
    _ = 4 * M_β ^ 2 / δ ^ 2 := by field_simp [hδ.ne']

/-- Upper bound for a single fixed `δ`, `η`, `σ`: assemble the global smooth field
    `(P_glob, A_glob₁, A_glob₂)` and bound its regularized energy and magnetic `L²` distance. -/
lemma dir2_assemble_step {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {k a s q H Hε B_star : ℂ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hC : CoeffsOk Ω k a s q H) (hHε : ContDiff ℝ smTop Hε)
    (hHε_eq : ∀ z, Hε z = H z + ε * a z * B_star z)
    (D : WeightData Ω) (hDk : D.k = k) (hDχ : D.χ = fun z => ((1 + ε) * a z)⁻¹)
    {Y_sm A₀₁ A₀₂ B_ε : ℂ → ℝ} {R_big : ℝ}
    (hBε_eq : ∀ z ∈ Ω \ Set.range D.zs, B_ε z = D.χ z * (Y_sm z + Hε z))
    (hR_big : 0 < R_big) (hcl_sub : closure Ω ⊆ Metric.ball (0 : ℂ) (R_big - 2))
    (hA01_l2 : MemLp A₀₁ 2 (volume.restrict Ω)) (hA02_l2 : MemLp A₀₂ 2 (volume.restrict Ω))
    {K : ℕ} {p_h : Fin K → ℂ} {c_h : Fin K → ℝ} {r_p : Fin K → ℝ}
    (hp_h : ∀ h, p_h h ∉ closure Ω ∧ 0 < r_p h ∧ Disjoint (Metric.closedBall (p_h h) (2 * r_p h)) (closure Ω))
    {P_glob : ℂ → ℂ} (hP_glob : ContDiff ℝ smTop P_glob)
    {A₁s A₂s : ℂ → ℝ} (hA1s_cd : ContDiffOn ℝ smTop A₁s (Metric.ball (0 : ℂ) R_big))
    (hA2s_cd : ContDiffOn ℝ smTop A₂s (Metric.ball (0 : ℂ) R_big))
    (hAs_curl : True)
    {σ : ℝ} (hσ_curl : ∀ z ∈ Metric.ball (0 : ℂ) R_big, dx A₂s z - dy A₁s z = moll σ B_ε z)
    {τ_σ : ℝ} (hτ_σ : 0 < τ_σ)
    (hA_diff : (∫ z in Ω, ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2)) ≤ τ_σ)
    (hB_diff : (∫ z in Ω, (moll σ B_ε z - B_ε z) ^ 2) ≤ τ_σ)
    {τ_E : ℝ} (hτ_E : 0 < τ_E)
    (hM_P : ℝ) (hMP_nn : 0 ≤ hM_P) (hP_bd : ∀ z ∈ Ω, ‖P_glob z‖ ≤ hM_P)
    {A_new₁ A_new₂ : ℂ → ℝ}
    (hA_new1 : ∀ z, A_new₁ z = A₀₁ z - ∑ h : Fin K, c_h h * etaX (p_h h) z)
    (hA_new2 : ∀ z, A_new₂ z = A₀₂ z - ∑ h : Fin K, c_h h * etaY (p_h h) z)
    (hcov_l2_x : MemLp (fun z => ‖covX (P_glob, A_new₁, A_new₂) z‖) 2 (volume.restrict Ω))
    (hcov_l2_y : MemLp (fun z => ‖covY (P_glob, A_new₁, A_new₂) z‖) 2 (volume.restrict Ω))
    (hχY_int : IntegrableOn (fun z => D.χ z * Y_sm z ^ 2) Ω volume)
    (hBε_l2 : MemLp B_ε 2 (volume.restrict Ω))
    (hAs_l2_x : MemLp (fun z => A₁s z - A₀₁ z) 2 (volume.restrict Ω))
    (hAs_l2_y : MemLp (fun z => A₂s z - A₀₂ z) 2 (volume.restrict Ω))
    (hBm_l2 : MemLp (moll σ B_ε) 2 (volume.restrict Ω))
    (hM_k M_a : ℝ) (hMk_nn : 0 ≤ hM_k) (hMa_nn : 0 ≤ M_a)
    (hk_bd : ∀ z ∈ closure Ω, k z ≤ hM_k) (ha_bd : ∀ z ∈ closure Ω, a z ≤ M_a)
    (hα_k : ℝ) (hαk_pos : 0 < hα_k)
    (hα_b : ℝ) (hαb_pos : 0 < hα_b)
    (hsmall_k : (1 / 2) * (hM_k * (hα_k * ((∫ z in Ω, ‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
      (∫ z in Ω, ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2)) + (1 + hα_k⁻¹) * hM_P ^ 2 * τ_σ)) ≤ τ_E / 2)
    (hsmall_b : (1 / 2) * (hα_b * (∫ z in Ω, D.χ z * Y_sm z ^ 2) +
      (1 + ε) * M_a * (1 + hα_b⁻¹) * τ_σ) ≤ τ_E / 2) :
    ∃ (A₁ A₂ : ℂ → ℝ),
      okS (P_glob, A₁, A₂) ∧
      (∀ z ∈ Ω, B (P_glob, A₁, A₂) z = moll σ B_ε z) ∧
      energy Ω k a s q H (P_glob, A₁, A₂) + (ε / 2) * ∫ z in Ω, a z * (B (P_glob, A₁, A₂) z - B_star z) ^ 2 ≤
        (1 / 2) * (∫ z in Ω, (k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 +
          ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) + s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 +
          D.χ z * Y_sm z ^ 2 + ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2)) + τ_E := by
  have _ := hAs_curl
  have hcl_big : Metric.closedBall (0 : ℂ) (R_big - 3 / 2) ⊆ Metric.ball (0 : ℂ) (R_big - 1) :=
    Metric.closedBall_subset_ball (by linarith only [])
  obtain ⟨χ_big, hχb_cd, _, hχb_one, hχb_ts⟩ := exists_cutoff_with_tsupport
    (isCompact_closedBall (0 : ℂ) (R_big - 3 / 2))
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R_big - 1)) hcl_big
    ⟨((R_big : ℝ) : ℂ), by rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hR_big.le]; linarith only []⟩
  have hχh_ex : ∀ h : Fin K, ∃ χ : ℂ → ℝ, ContDiff ℝ smTop χ ∧
      (∀ z ∈ Metric.closedBall (p_h h) (r_p h), χ z = 0) ∧
      (∀ z, z ∉ Metric.ball (p_h h) (2 * r_p h) → χ z = 1) := fun h => by
    obtain ⟨ψ, hψ_cd, _, hψ_one, _, hψ_zero⟩ := exists_smooth_cutoff
      (isCompact_closedBall (p_h h) (r_p h))
      (Metric.isOpen_ball (x := p_h h) (ε := 2 * r_p h))
      (Metric.closedBall_subset_ball (by linarith only [(hp_h h).2.1]))
    exact ⟨fun z => 1 - ψ z, contDiff_const.sub hψ_cd,
      fun z hz => by simp [hψ_one z hz], fun z hz => by simp [hψ_zero z hz]⟩
  choose χ_h hχh_cd hχh_zero hχh_one using hχh_ex
  let A₁ : ℂ → ℝ := fun z => χ_big z * A₁s z - ∑ h : Fin K, c_h h * (χ_h h z * etaX (p_h h) z)
  let A₂ : ℂ → ℝ := fun z => χ_big z * A₂s z - ∑ h : Fin K, c_h h * (χ_h h z * etaY (p_h h) z)
  have hcd_prod : ∀ {f : ℂ → ℝ}, ContDiffOn ℝ smTop f (Metric.ball (0 : ℂ) R_big) →
      ContDiff ℝ smTop (fun z => χ_big z * f z) := fun {f} hf =>
    contDiff_iff_contDiffAt.mpr fun z => by
      by_cases hz : z ∈ tsupport χ_big
      · have hzb : z ∈ Metric.ball (0 : ℂ) R_big := Metric.ball_subset_ball (by linarith only []) (hχb_ts hz)
        exact hχb_cd.contDiffAt.mul (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hzb))
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isClosed_tsupport χ_big |>.isOpen_compl.mem_nhds hz)
            fun w hw => by simp [image_eq_zero_of_notMem_tsupport hw])
  have hcd_eta : ∀ (h : Fin K) {e : ℂ → ℝ},
      (∀ w, w ≠ p_h h → ContDiffAt ℝ smTop e w) →
      ContDiff ℝ smTop (fun z => χ_h h z * e z) := fun h {e} he =>
    contDiff_iff_contDiffAt.mpr fun z => by
      by_cases hz : z ∈ Metric.ball (p_h h) (r_p h)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz)
            fun w hw => by simp [hχh_zero h w (Metric.ball_subset_closedBall hw)])
      · have hne : z ≠ p_h h := fun heq => hz (heq ▸ Metric.mem_ball_self (hp_h h).2.1)
        exact (hχh_cd h).contDiffAt.mul (he z hne)
  have hetaX_cd : ∀ (p z : ℂ), z ≠ p → ContDiffAt ℝ smTop (etaX p) z := fun p z hne => by
    have hns : (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 ≠ 0 := by
      have : 0 < Complex.normSq (z - p) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
      rw [Complex.normSq_apply] at this; simp only [Complex.sub_re, Complex.sub_im] at this; linarith only [this]
    have hnum : ContDiff ℝ smTop (fun w : ℂ => -(w.im - p.im)) := (Complex.imCLM.contDiff.sub contDiff_const).neg
    have hden : ContDiff ℝ smTop (fun w : ℂ => (w.re - p.re) ^ 2 + (w.im - p.im) ^ 2) :=
      ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
    refine (hnum.contDiffAt.div hden.contDiffAt hns).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    dsimp [etaX]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hetaY_cd : ∀ (p z : ℂ), z ≠ p → ContDiffAt ℝ smTop (etaY p) z := fun p z hne => by
    have hns : (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 ≠ 0 := by
      have : 0 < Complex.normSq (z - p) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
      rw [Complex.normSq_apply] at this; simp only [Complex.sub_re, Complex.sub_im] at this; linarith only [this]
    have hnum : ContDiff ℝ smTop (fun w : ℂ => w.re - p.re) := Complex.reCLM.contDiff.sub contDiff_const
    have hden : ContDiff ℝ smTop (fun w : ℂ => (w.re - p.re) ^ 2 + (w.im - p.im) ^ 2) :=
      ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
    refine (hnum.contDiffAt.div hden.contDiffAt hns).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    dsimp [etaY]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hA1_cd : ContDiff ℝ smTop A₁ :=
    (hcd_prod hA1s_cd).sub (ContDiff.sum fun h _ => contDiff_const.mul (hcd_eta h (hetaX_cd (p_h h))))
  have hA2_cd : ContDiff ℝ smTop A₂ :=
    (hcd_prod hA2s_cd).sub (ContDiff.sum fun h _ => contDiff_const.mul (hcd_eta h (hetaY_cd (p_h h))))
  have hA1_ev : ∀ z ∈ Ω, A₁ =ᶠ[nhds z] fun w => A₁s w - ∑ h : Fin K, c_h h * etaX (p_h h) w := fun z hz => by
    have h1 : ∀ᶠ w in nhds z, w ∈ Metric.ball (0 : ℂ) (R_big - 2) :=
      Metric.isOpen_ball.mem_nhds (hcl_sub (subset_closure hz))
    have h2 : ∀ᶠ w in nhds z, ∀ h : Fin K, w ∉ Metric.closedBall (p_h h) (2 * r_p h) :=
      Filter.eventually_all.mpr fun h =>
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds (Set.disjoint_left.mp (hp_h h).2.2.symm (subset_closure hz))
    filter_upwards [h1, h2] with w hw1 hw2
    dsimp [A₁]
    have hcb : χ_big w = 1 := hχb_one w (Metric.mem_closedBall.mpr (by
      have := Metric.mem_ball.mp hw1; linarith only [this]))
    rw [hcb, one_mul]; congr 1
    exact Finset.sum_congr rfl fun h _ => by
      rw [hχh_one h w (fun hm => hw2 h (Metric.ball_subset_closedBall hm)), one_mul]
  have hA2_ev : ∀ z ∈ Ω, A₂ =ᶠ[nhds z] fun w => A₂s w - ∑ h : Fin K, c_h h * etaY (p_h h) w := fun z hz => by
    have h1 : ∀ᶠ w in nhds z, w ∈ Metric.ball (0 : ℂ) (R_big - 2) :=
      Metric.isOpen_ball.mem_nhds (hcl_sub (subset_closure hz))
    have h2 : ∀ᶠ w in nhds z, ∀ h : Fin K, w ∉ Metric.closedBall (p_h h) (2 * r_p h) :=
      Filter.eventually_all.mpr fun h =>
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds (Set.disjoint_left.mp (hp_h h).2.2.symm (subset_closure hz))
    filter_upwards [h1, h2] with w hw1 hw2
    dsimp [A₂]
    have hcb : χ_big w = 1 := hχb_one w (Metric.mem_closedBall.mpr (by
      have := Metric.mem_ball.mp hw1; linarith only [this]))
    rw [hcb, one_mul]; congr 1
    exact Finset.sum_congr rfl fun h _ => by
      rw [hχh_one h w (fun hm => hw2 h (Metric.ball_subset_closedBall hm)), one_mul]
  have hB_eq : ∀ z ∈ Ω, B (P_glob, A₁, A₂) z = moll σ B_ε z := fun z hz => by
    have hzb : z ∈ Metric.ball (0 : ℂ) R_big := Metric.ball_subset_ball (by linarith only []) (hcl_sub (subset_closure hz))
    have hne : ∀ h : Fin K, z ≠ p_h h := fun h heq => (hp_h h).1 (heq ▸ subset_closure hz)
    have hdx2 : dx A₂ z = dx A₂s z - ∑ h : Fin K, c_h h * dx (etaY (p_h h)) z := by
      have hd_s := (hA2s_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hzb)).differentiableAt smTop_ne_zero
      have hd_e : ∀ h ∈ (Finset.univ : Finset (Fin K)), DifferentiableAt ℝ (fun w => c_h h * etaY (p_h h) w) z :=
        fun h _ => ((hetaY_cd (p_h h) z (hne h)).differentiableAt smTop_ne_zero).const_mul (c_h h)
      rw [dx_eq_fderiv (hA2_cd.differentiable smTop_ne_zero z), (hA2_ev z hz).fderiv_eq]
      change fderiv ℝ (A₂s - fun w => ∑ h : Fin K, c_h h * etaY (p_h h) w) z 1 = _
      rw [fderiv_sub hd_s (DifferentiableAt.fun_sum hd_e), sub_apply,
          ← dx_eq_fderiv hd_s, fderiv_fun_sum hd_e, sum_apply]
      congr 1; refine Finset.sum_congr rfl fun h _ => ?_
      rw [fderiv_const_mul ((hetaY_cd (p_h h) z (hne h)).differentiableAt smTop_ne_zero), smul_apply, smul_eq_mul,
          ← dx_eq_fderiv ((hetaY_cd (p_h h) z (hne h)).differentiableAt smTop_ne_zero)]
    have hdy1 : dy A₁ z = dy A₁s z - ∑ h : Fin K, c_h h * dy (etaX (p_h h)) z := by
      have hd_s := (hA1s_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hzb)).differentiableAt smTop_ne_zero
      have hd_e : ∀ h ∈ (Finset.univ : Finset (Fin K)), DifferentiableAt ℝ (fun w => c_h h * etaX (p_h h) w) z :=
        fun h _ => ((hetaX_cd (p_h h) z (hne h)).differentiableAt smTop_ne_zero).const_mul (c_h h)
      rw [dy_eq_fderiv (hA1_cd.differentiable smTop_ne_zero z), (hA1_ev z hz).fderiv_eq]
      change fderiv ℝ (A₁s - fun w => ∑ h : Fin K, c_h h * etaX (p_h h) w) z Complex.I = _
      rw [fderiv_sub hd_s (DifferentiableAt.fun_sum hd_e), sub_apply,
          ← dy_eq_fderiv hd_s, fderiv_fun_sum hd_e, sum_apply]
      congr 1; refine Finset.sum_congr rfl fun h _ => ?_
      rw [fderiv_const_mul ((hetaX_cd (p_h h) z (hne h)).differentiableAt smTop_ne_zero), smul_apply, smul_eq_mul,
          ← dy_eq_fderiv ((hetaX_cd (p_h h) z (hne h)).differentiableAt smTop_ne_zero)]
    change dx A₂ z - dy A₁ z = moll σ B_ε z
    rw [hdx2, hdy1]
    have h0 : ∑ h : Fin K, c_h h * dx (etaY (p_h h)) z - ∑ h : Fin K, c_h h * dy (etaX (p_h h)) z = 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun h _ => by
        rw [← mul_sub, eta_curl_zero (hne h), mul_zero]
    linarith only [h0, hσ_curl z hzb]
  refine ⟨A₁, A₂, ⟨hP_glob, hA1_cd, hA2_cd⟩, hB_eq, ?_⟩
  -- Pointwise comparison of covariant derivatives and magnetic terms
  have ha_pos : ∀ z ∈ closure Ω, 0 < a z := fun z hz => (hC.2.2.2.2.2 z hz).2.1
  have hcov_pt : ∀ z ∈ Ω,
      ‖covX (P_glob, A₁, A₂) z‖ ^ 2 + ‖covY (P_glob, A₁, A₂) z‖ ^ 2 ≤
        (1 + hα_k) * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
        (1 + hα_k⁻¹) * hM_P ^ 2 * ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2) := fun z hz => by
    have hA1z : A₁ z = A₁s z - ∑ h : Fin K, c_h h * etaX (p_h h) z := (hA1_ev z hz).self_of_nhds
    have hA2z : A₂ z = A₂s z - ∑ h : Fin K, c_h h * etaY (p_h h) z := (hA2_ev z hz).self_of_nhds
    have hsub1 : covX (P_glob, A₁, A₂) z = covX (P_glob, A_new₁, A_new₂) z -
        Complex.I * ((A₁s z - A₀₁ z : ℝ) : ℂ) * P_glob z := by
      dsimp [covX]; rw [hA1z, hA_new1]; push_cast; ring
    have hsub2 : covY (P_glob, A₁, A₂) z = covY (P_glob, A_new₁, A_new₂) z -
        Complex.I * ((A₂s z - A₀₂ z : ℝ) : ℂ) * P_glob z := by
      dsimp [covY]; rw [hA2z, hA_new2]; push_cast; ring
    have hstep : ∀ (u : ℂ) (δa : ℝ),
        ‖u - Complex.I * (δa : ℂ) * P_glob z‖ ^ 2 ≤
          (1 + hα_k) * ‖u‖ ^ 2 + (1 + hα_k⁻¹) * hM_P ^ 2 * δa ^ 2 := fun u δa => by
      have htri : ‖u - Complex.I * (δa : ℂ) * P_glob z‖ ≤ ‖u‖ + hM_P * |δa| := by
        calc ‖u - Complex.I * (δa : ℂ) * P_glob z‖
            ≤ ‖u‖ + ‖Complex.I * (δa : ℂ) * P_glob z‖ := norm_sub_le _ _
          _ = ‖u‖ + |δa| * ‖P_glob z‖ := by simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖u‖ + hM_P * |δa| := by nlinarith only [hP_bd z hz, abs_nonneg δa]
      have hamgm : 0 ≤ hα_k * (‖u‖ - hα_k⁻¹ * (hM_P * |δa|)) ^ 2 := by positivity
      have hexp : hα_k * (‖u‖ - hα_k⁻¹ * (hM_P * |δa|)) ^ 2 =
          hα_k * ‖u‖ ^ 2 - 2 * ‖u‖ * (hM_P * |δa|) + hα_k⁻¹ * (hM_P * |δa|) ^ 2 := by
        field_simp [hαk_pos.ne']; ring
      have hsq : ‖u - Complex.I * (δa : ℂ) * P_glob z‖ ^ 2 ≤ (‖u‖ + hM_P * |δa|) ^ 2 :=
        by nlinarith only [htri, norm_nonneg (u - Complex.I * (δa : ℂ) * P_glob z), norm_nonneg u, hMP_nn, abs_nonneg δa]
      have hda : (hM_P * |δa|) ^ 2 = hM_P ^ 2 * δa ^ 2 := by rw [mul_pow, sq_abs]
      have hsq2 : (‖u‖ + hM_P * |δa|) ^ 2 = ‖u‖ ^ 2 + 2 * ‖u‖ * (hM_P * |δa|) + (hM_P * |δa|) ^ 2 := by ring
      rw [hda] at hsq2 hexp
      linarith only [hsq, hsq2, hamgm, hexp]
    rw [hsub1, hsub2]
    linarith only [hstep (covX (P_glob, A_new₁, A_new₂) z) (A₁s z - A₀₁ z),
      hstep (covY (P_glob, A_new₁, A_new₂) z) (A₂s z - A₀₂ z)]
  have hB_star_c : ContinuousOn B_star (closure Ω) := by
    have ha_ne : ∀ z ∈ closure Ω, a z ≠ 0 := fun z hz => (ha_pos z hz).ne'
    have heq : Set.EqOn B_star (fun z => (Hε z - H z) / (ε * a z)) (closure Ω) := fun z hz => by
      have := hHε_eq z; field_simp [hε.ne', ha_ne z hz]; linarith only [this]
    exact (((hHε.continuous.sub hC.2.2.2.2.1.continuous).continuousOn).div
      (continuous_const.mul hC.2.1.continuous).continuousOn
      fun z hz => mul_ne_zero hε.ne' (ha_ne z hz)).congr heq
  have hmag_pt : ∀ z ∈ Ω \ Set.range D.zs,
      (a z * moll σ B_ε z - H z) ^ 2 / a z + ε * a z * (moll σ B_ε z - B_star z) ^ 2 ≤
        D.χ z * Y_sm z ^ 2 + ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2 +
        hα_b * (D.χ z * Y_sm z ^ 2) +
        (1 + ε) * M_a * (1 + hα_b⁻¹) * (moll σ B_ε z - B_ε z) ^ 2 := fun z hz => by
    have haz : 0 < a z := ha_pos z (subset_closure hz.1)
    have h1e : 0 < 1 + ε := by linarith only [hε]
    have hχz : D.χ z = ((1 + ε) * a z)⁻¹ := congrFun hDχ z
    have hid := energy_mag_identity hε haz hχz (hHε_eq z) (hBε_eq z hz)
    let δb := moll σ B_ε z - B_ε z
    have hex : ((a z * moll σ B_ε z - H z) ^ 2 / a z + ε * a z * (moll σ B_ε z - B_star z) ^ 2) -
        ((a z * B_ε z - H z) ^ 2 / a z + ε * a z * (B_ε z - B_star z) ^ 2) =
        (1 + ε) * a z * δb ^ 2 + 2 * Y_sm z * δb := by
      have hB := hBε_eq z hz
      have hH := hHε_eq z
      dsimp [δb]; rw [hB, hχz, hH]; field_simp [h1e.ne', haz.ne']; ring
    have hamgm : 2 * Y_sm z * δb ≤ hα_b * (D.χ z * Y_sm z ^ 2) + hα_b⁻¹ * ((1 + ε) * a z) * δb ^ 2 := by
      have hsq : 0 ≤ hα_b * (D.χ z) * (Y_sm z - hα_b⁻¹ * ((1 + ε) * a z) * δb) ^ 2 := by
        rw [hχz]; positivity
      have hmul : hα_b * D.χ z * (Y_sm z - hα_b⁻¹ * ((1 + ε) * a z) * δb) ^ 2 =
          hα_b * (D.χ z * Y_sm z ^ 2) - 2 * Y_sm z * δb + hα_b⁻¹ * ((1 + ε) * a z) * δb ^ 2 := by
        rw [hχz]; field_simp [hαb_pos.ne', h1e.ne', haz.ne']; ring
      linarith only [hsq, hmul]
    have haz_le : (1 + ε) * a z ≤ (1 + ε) * M_a :=
      mul_le_mul_of_nonneg_left (ha_bd z (subset_closure hz.1)) h1e.le
    have hcoeff : (1 + ε) * a z * (1 + hα_b⁻¹) * δb ^ 2 ≤ (1 + ε) * M_a * (1 + hα_b⁻¹) * δb ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haz_le (by positivity)) (sq_nonneg δb)
    linarith only [hid, hex, hamgm, hcoeff]
  have hi_pot : IntegrableOn (fun z => s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2) Ω volume :=
    (((hC.2.2.1.continuous.div_const 4).mul ((hC.2.2.2.1.continuous.sub (hP_glob.continuous.norm.pow 2)).pow 2)).continuousOn.integrableOn_compact hΩ.2.2.1).mono_set subset_closure
  have hi_const : IntegrableOn (fun z => ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) Ω volume :=
    (((continuousOn_const.mul hC.2.1.continuous.continuousOn).mul
      ((hB_star_c.sub (hC.2.2.2.2.1.continuous.continuousOn.div hC.2.1.continuous.continuousOn
        fun z hz => (ha_pos z hz).ne')).pow 2)).integrableOn_compact hΩ.2.2.1).mono_set subset_closure
  have hi_lhs1 : IntegrableOn (fun z => dens k a s q H (P_glob, A₁, A₂) z) Ω volume := by
    have hok : okS (P_glob, A₁, A₂) := ⟨hP_glob, hA1_cd, hA2_cd⟩
    exact ((contOn_dens hC hok).integrableOn_compact hΩ.2.2.1).mono_set subset_closure
  have hi_lhs2 : IntegrableOn (fun z => a z * (B (P_glob, A₁, A₂) z - B_star z) ^ 2) Ω volume :=
    ((hC.2.1.continuous.continuousOn.mul (((contDiff_B ⟨hP_glob, hA1_cd, hA2_cd⟩).continuous.continuousOn.sub hB_star_c).pow 2)).integrableOn_compact hΩ.2.2.1).mono_set subset_closure
  have hi_cov_sum : IntegrableOn (fun z => ‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) Ω volume :=
    hcov_l2_x.integrable_sq.add hcov_l2_y.integrable_sq
  have hi_kcov : IntegrableOn (fun z => k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2)) Ω volume := by
    refine (hi_cov_sum.const_mul hM_k).mono' ?_ ?_
    · exact hC.1.continuous.aestronglyMeasurable.mul hi_cov_sum.aestronglyMeasurable
    · exact (ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
        rw [Real.norm_of_nonneg (mul_nonneg (hC.2.2.2.2.2 z (subset_closure hz)).1.le (by positivity))]
        exact mul_le_mul_of_nonneg_right (hk_bd z (subset_closure hz)) (by positivity)
  have hi_Ad : IntegrableOn (fun z => (A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2) Ω volume :=
    hAs_l2_x.integrable_sq.add hAs_l2_y.integrable_sq
  have hi_Bd : IntegrableOn (fun z => (moll σ B_ε z - B_ε z) ^ 2) Ω volume :=
    (hBm_l2.sub hBε_l2).integrable_sq
  have hzero_range : volume (Set.range D.zs) = 0 := (Set.finite_range D.zs).measure_zero volume
  have hae_O : ∀ᵐ z ∂(volume.restrict Ω), z ∈ Ω \ Set.range D.zs :=
    (ae_restrict_mem hΩ.1.measurableSet).and (ae_iff.mpr (le_antisymm
      ((Measure.restrict_apply_le _ _).trans (by
        rw [show {x | ¬x ∉ Set.range D.zs} = Set.range D.zs from by ext; simp, hzero_range])) bot_le))
  have hlhs_eq : energy Ω k a s q H (P_glob, A₁, A₂) +
      (ε / 2) * ∫ z in Ω, a z * (B (P_glob, A₁, A₂) z - B_star z) ^ 2 =
      (1 / 2) * ∫ z in Ω, (k z * (‖covX (P_glob, A₁, A₂) z‖ ^ 2 + ‖covY (P_glob, A₁, A₂) z‖ ^ 2) +
        s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 +
        ((a z * moll σ B_ε z - H z) ^ 2 / a z + ε * a z * (moll σ B_ε z - B_star z) ^ 2)) := by
    unfold energy
    rw [show (ε / 2) * ∫ z in Ω, a z * (B (P_glob, A₁, A₂) z - B_star z) ^ 2 =
        ∫ z in Ω, (ε / 2) * (a z * (B (P_glob, A₁, A₂) z - B_star z) ^ 2) from (integral_const_mul _ _).symm,
      ← integral_add hi_lhs1 (hi_lhs2.const_mul _), ← integral_const_mul]
    refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
    rw [hB_eq z hz]; dsimp [dens]; rw [hB_eq z hz]; ring
  rw [hlhs_eq]
  have hi_err_k : IntegrableOn (fun z => hM_k * (hα_k * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 +
      ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) + (1 + hα_k⁻¹) * hM_P ^ 2 * ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2))) Ω volume :=
    ((hi_cov_sum.const_mul hα_k).add (hi_Ad.const_mul _)).const_mul hM_k
  have hi_err_b : IntegrableOn (fun z => hα_b * (D.χ z * Y_sm z ^ 2) +
      (1 + ε) * M_a * (1 + hα_b⁻¹) * (moll σ B_ε z - B_ε z) ^ 2) Ω volume :=
    (hχY_int.const_mul hα_b).add (hi_Bd.const_mul _)
  have hi_main : IntegrableOn (fun z => k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 +
      ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) + s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 +
      D.χ z * Y_sm z ^ 2 + ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) Ω volume :=
    ((hi_kcov.add hi_pot).add hχY_int).add hi_const
  have hi_lhs_comb : IntegrableOn (fun z => k z * (‖covX (P_glob, A₁, A₂) z‖ ^ 2 + ‖covY (P_glob, A₁, A₂) z‖ ^ 2) +
      s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 +
      ((a z * moll σ B_ε z - H z) ^ 2 / a z + ε * a z * (moll σ B_ε z - B_star z) ^ 2)) Ω volume := by
    have h2i : IntegrableOn (fun z => 2 * (dens k a s q H (P_glob, A₁, A₂) z +
        (ε / 2) * (a z * (B (P_glob, A₁, A₂) z - B_star z) ^ 2))) Ω volume :=
      (hi_lhs1.add (hi_lhs2.const_mul (ε / 2))).const_mul 2
    exact h2i.congr_fun (fun z hz => by dsimp only [Pi.add_apply]; rw [hB_eq z hz]; dsimp [dens]; rw [hB_eq z hz]; ring) hΩ.1.measurableSet
  have hmono : ∫ z in Ω, (k z * (‖covX (P_glob, A₁, A₂) z‖ ^ 2 + ‖covY (P_glob, A₁, A₂) z‖ ^ 2) +
      s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 +
      ((a z * moll σ B_ε z - H z) ^ 2 / a z + ε * a z * (moll σ B_ε z - B_star z) ^ 2)) ≤
      (∫ z in Ω, (k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
        s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 + D.χ z * Y_sm z ^ 2 +
        ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2)) +
      (∫ z in Ω, hM_k * (hα_k * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 +
        ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) + (1 + hα_k⁻¹) * hM_P ^ 2 * ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2))) +
      (∫ z in Ω, (hα_b * (D.χ z * Y_sm z ^ 2) +
        (1 + ε) * M_a * (1 + hα_b⁻¹) * (moll σ B_ε z - B_ε z) ^ 2)) := by
    rw [← integral_add hi_main hi_err_k]
    rw [show (∫ z in Ω, (fun w => k w * (‖covX (P_glob, A_new₁, A_new₂) w‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) w‖ ^ 2) +
        s w / 4 * (q w - ‖P_glob w‖ ^ 2) ^ 2 + D.χ w * Y_sm w ^ 2 +
        ε / (1 + ε) * a w * (B_star w - H w / a w) ^ 2) z +
        (fun w => hM_k * (hα_k * (‖covX (P_glob, A_new₁, A_new₂) w‖ ^ 2 +
          ‖covY (P_glob, A_new₁, A_new₂) w‖ ^ 2) + (1 + hα_k⁻¹) * hM_P ^ 2 * ((A₁s w - A₀₁ w) ^ 2 + (A₂s w - A₀₂ w) ^ 2))) z) +
        (∫ z in Ω, (hα_b * (D.χ z * Y_sm z ^ 2) +
          (1 + ε) * M_a * (1 + hα_b⁻¹) * (moll σ B_ε z - B_ε z) ^ 2)) =
        ∫ z in Ω, ((k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
          s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 + D.χ z * Y_sm z ^ 2 +
          ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) +
          hM_k * (hα_k * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 +
            ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) + (1 + hα_k⁻¹) * hM_P ^ 2 * ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2)) +
          (hα_b * (D.χ z * Y_sm z ^ 2) +
            (1 + ε) * M_a * (1 + hα_b⁻¹) * (moll σ B_ε z - B_ε z) ^ 2)) from
      (integral_add (hi_main.add hi_err_k) hi_err_b).symm]
    refine integral_mono_ae hi_lhs_comb ((hi_main.add hi_err_k).add hi_err_b) (hae_O.mono fun z hz => ?_)
    have hck := mul_le_mul_of_nonneg_left (hcov_pt z hz.1) (hC.2.2.2.2.2 z (subset_closure hz.1)).1.le
    have hk_err : k z * ((1 + hα_k⁻¹) * hM_P ^ 2 * ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2)) ≤
        hM_k * ((1 + hα_k⁻¹) * hM_P ^ 2 * ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2)) :=
      mul_le_mul_of_nonneg_right (hk_bd z (subset_closure hz.1)) (by positivity)
    have hk_err2 : k z * (hα_k * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2)) ≤
        hM_k * (hα_k * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right (hk_bd z (subset_closure hz.1)) (by positivity)
    have hm := hmag_pt z hz
    linarith only [hck, hk_err, hk_err2, hm]
  have hek : (1 / 2) * ∫ z in Ω, hM_k * (hα_k * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 +
      ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) + (1 + hα_k⁻¹) * hM_P ^ 2 * ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2)) ≤
      τ_E / 2 := by
    rw [integral_const_mul, integral_add (hi_cov_sum.const_mul _) (hi_Ad.const_mul _),
        integral_const_mul, integral_const_mul, integral_add hcov_l2_x.integrable_sq hcov_l2_y.integrable_sq]
    have h1 : (1 + hα_k⁻¹) * hM_P ^ 2 * ∫ z in Ω, ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2) ≤
        (1 + hα_k⁻¹) * hM_P ^ 2 * τ_σ :=
      mul_le_mul_of_nonneg_left hA_diff (by positivity)
    have h2 : hM_k * (hα_k * ((∫ z in Ω, ‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
        ∫ z in Ω, ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
        (1 + hα_k⁻¹) * hM_P ^ 2 * ∫ z in Ω, ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2)) ≤
        hM_k * (hα_k * ((∫ z in Ω, ‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
        ∫ z in Ω, ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
        (1 + hα_k⁻¹) * hM_P ^ 2 * τ_σ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hMk_nn
    linarith only [h2, hsmall_k]
  have heb : (1 / 2) * ∫ z in Ω, (hα_b * (D.χ z * Y_sm z ^ 2) +
      (1 + ε) * M_a * (1 + hα_b⁻¹) * (moll σ B_ε z - B_ε z) ^ 2) ≤ τ_E / 2 := by
    rw [integral_add (hχY_int.const_mul _) (hi_Bd.const_mul _), integral_const_mul, integral_const_mul]
    have h1 : (1 + ε) * M_a * (1 + hα_b⁻¹) * ∫ z in Ω, (moll σ B_ε z - B_ε z) ^ 2 ≤
        (1 + ε) * M_a * (1 + hα_b⁻¹) * τ_σ :=
      mul_le_mul_of_nonneg_left hB_diff (by positivity)
    linarith only [h1, hsmall_b]
  linarith only [hmono, hek, heb]

/-! ### Main Upper Bound Theorem (Direction 2 of `MK2`) -/

end IntProj
end GeoFreeBdy

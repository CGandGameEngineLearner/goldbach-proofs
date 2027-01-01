import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs

open MeasureTheory Filter Topology

namespace GeoFreeBdy
namespace WeightedX

/-- Abstract data for the weighted Hilbert space `X` associated to a smooth bounded domain `Ω`,
    positive smooth weights `χ, k`, and a smooth complex field `P` with finitely many isolated
    transverse interior zeros `zs : Fin N → ℂ`. -/
structure WeightData (Ω : Set ℂ) where
  χ : ℂ → ℝ
  k : ℂ → ℝ
  P : ℂ → ℂ
  N : ℕ
  zs : Fin N → ℂ
  r : ℝ
  c_lo : ℝ
  c_hi : ℝ
  c_f : ℝ
  hχ_cd : ContDiff ℝ smTop χ
  hk_cd : ContDiff ℝ smTop k
  hP_cd : ContDiff ℝ smTop P
  hχ_pos : ∀ z ∈ closure Ω, 0 < χ z
  hk_pos : ∀ z ∈ closure Ω, 0 < k z
  hzs_inj : Function.Injective zs
  hzs_mem : ∀ i, zs i ∈ Ω
  hr_pos : 0 < r
  hc_lo_pos : 0 < c_lo
  hc_le : c_lo ≤ c_hi
  hc_f_pos : 0 < c_f
  hsep : ∀ i j, i ≠ j → 4 * r ≤ dist (zs i) (zs j)
  hball_sub : ∀ i, Metric.closedBall (zs i) r ⊆ Ω
  hP_near : ∀ i, ∀ z ∈ Metric.closedBall (zs i) r,
    c_lo * ‖z - zs i‖ ≤ ‖P z‖ ∧ ‖P z‖ ≤ c_hi * ‖z - zs i‖
  hP_far : ∀ z ∈ closure Ω, (∀ i, r ≤ dist z (zs i)) → c_f ≤ ‖P z‖

/-- Weight function `w(z) = (k(z) ‖P(z)‖²)⁻¹`. -/
noncomputable def wFun {Ω : Set ℂ} (D : WeightData Ω) (z : ℂ) : ℝ :=
  (D.k z * ‖D.P z‖ ^ 2)⁻¹

/-- Scaled measure `μ_χ = (2π)⁻¹ χ dA` on `Ω`. -/
noncomputable def μχ {Ω : Set ℂ} (D : WeightData Ω) : Measure ℂ :=
  (volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z))

/-- Scaled measure `μ_w = (2π)⁻¹ w dA` on `Ω`. -/
noncomputable def μw {Ω : Set ℂ} (D : WeightData Ω) : Measure ℂ :=
  (volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z))

/-- Product measure on `Fin 3 × ℂ` carrying `(μ_χ, μ_w, μ_w)` on the three slices. -/
noncomputable def μtot {Ω : Set ℂ} (D : WeightData Ω) : Measure (Fin 3 × ℂ) :=
  (μχ D).map (Prod.mk 0) + (μw D).map (Prod.mk 1) + (μw D).map (Prod.mk 2)

/-- Ambient Hilbert space `H = L²(μtot D)`. -/
noncomputable abbrev HSpace {Ω : Set ℂ} (D : WeightData Ω) := Lp ℝ 2 (μtot D)

/-- Smooth compactly supported test functions in `Ω` that are locally constant near each zero `zs i`. -/
def IsTestFun {Ω : Set ℂ} (D : WeightData Ω) (V : ℂ → ℝ) : Prop :=
  ContDiff ℝ smTop V ∧
  HasCompactSupport V ∧
  tsupport V ⊆ Ω ∧
  (∀ i : Fin D.N, ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Metric.ball (D.zs i) ρ, V z = V (D.zs i))

/-- Pack `(V, dx V, dy V)` into a function `Fin 3 × ℂ → ℝ`. -/
noncomputable def packGrad (V : ℂ → ℝ) : Fin 3 × ℂ → ℝ
  | (0, z) => V z
  | (1, z) => dx V z
  | (2, z) => dy V z

lemma packGrad_zero (V : ℂ → ℝ) (z : ℂ) : packGrad V (0, z) = V z := rfl
lemma packGrad_one (V : ℂ → ℝ) (z : ℂ) : packGrad V (1, z) = dx V z := rfl
lemma packGrad_two (V : ℂ → ℝ) (z : ℂ) : packGrad V (2, z) = dy V z := rfl

lemma measurable_wFun {Ω : Set ℂ} (D : WeightData Ω) : Measurable (wFun D) := by
  unfold wFun
  exact (D.hk_cd.continuous.measurable.mul (D.hP_cd.continuous.norm.measurable.pow_const 2)).inv

lemma measurable_χ {Ω : Set ℂ} (D : WeightData Ω) : Measurable D.χ :=
  D.hχ_cd.continuous.measurable

/-- `wFun D` is bounded on the complement of any union of open balls around `zs i`. -/
lemma wFun_bounded_away {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closure Ω, (∀ i, ρ ≤ dist z (D.zs i)) → 0 ≤ wFun D z ∧ wFun D z ≤ M := by
  let S : Set ℂ := closure Ω \ ⋃ i : Fin D.N, Metric.ball (D.zs i) ρ
  have hS_comp : IsCompact S :=
    hΩ.2.2.1.of_isClosed_subset (isClosed_closure.sdiff (isOpen_iUnion fun _ => Metric.isOpen_ball)) Set.sdiff_subset
  have hP_pos : ∀ z ∈ S, 0 < ‖D.P z‖ := fun z hz => by
    by_cases hfar : ∀ i, D.r ≤ dist z (D.zs i)
    · exact lt_of_lt_of_le D.hc_f_pos (D.hP_far z hz.1 hfar)
    · push Not at hfar; obtain ⟨i, hi⟩ := hfar
      have hge : ρ ≤ dist z (D.zs i) := by
        by_contra hlt; exact hz.2 (Set.mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr (lt_of_not_ge hlt)⟩)
      have hlo := (D.hP_near i z (Metric.mem_closedBall.mpr hi.le)).1
      rw [dist_eq_norm] at hge
      exact lt_of_lt_of_le (mul_pos D.hc_lo_pos hρ) (hlo.trans' (mul_le_mul_of_nonneg_left hge D.hc_lo_pos.le))
  have hcont : ContinuousOn (wFun D) S := by
    unfold wFun
    exact (D.hk_cd.continuous.continuousOn.mul (D.hP_cd.continuous.norm.continuousOn.pow 2)).inv₀ fun z hz =>
      mul_ne_zero (D.hk_pos z hz.1).ne' (pow_ne_zero 2 (hP_pos z hz).ne')
  by_cases hSe : S.Nonempty
  · obtain ⟨M0, hM0⟩ := hS_comp.exists_bound_of_continuousOn hcont
    refine ⟨max M0 0, le_max_right _ _, fun z hz hdist => ?_⟩
    have hzS : z ∈ S := ⟨hz, fun hm => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm; linarith [hdist i, Metric.mem_ball.mp hi]⟩
    have hnn : 0 ≤ wFun D z := by unfold wFun; exact inv_nonneg.mpr (mul_nonneg (D.hk_pos z hz).le (sq_nonneg _))
    exact ⟨hnn, (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM0 z hzS).trans (le_max_left _ _))⟩
  · refine ⟨0, le_rfl, fun z hz hdist => False.elim (hSe ⟨z, hz, fun hm => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm; linarith [hdist i, Metric.mem_ball.mp hi]⟩)⟩

/-- Helper: `packGrad V` is in `L²(μtot D)` for every `V` satisfying `IsTestFun D V`. -/
lemma memLp_packGrad {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) {V : ℂ → ℝ}
    (hV : IsTestFun D V) : MemLp (packGrad V) 2 (μtot D) := by
  have hK : IsCompact (closure Ω) := hΩ.2.2.1
  have hvol : volume Ω < ⊤ := (measure_mono subset_closure).trans_lt hK.measure_lt_top
  -- Common radius `ρ > 0` where `dx V = dy V = 0` on `B(zs i, ρ)`
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i : Fin D.N, ∀ z ∈ Metric.ball (D.zs i) ρ, dx V z = 0 ∧ dy V z = 0 := by
    by_cases hN : D.N = 0
    · refine ⟨1, one_pos, fun i => absurd i.isLt (by omega)⟩
    · have : Nonempty (Fin D.N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
      choose ρi hρi_pos hρi_eq using hV.2.2.2
      let ρ := Finset.univ.inf' Finset.univ_nonempty ρi
      refine ⟨ρ, (Finset.lt_inf'_iff _).mpr fun i _ => hρi_pos i, fun i z hz => ?_⟩
      have hρ_le : ρ ≤ ρi i := Finset.inf'_le ρi (Finset.mem_univ i)
      have hz' : z ∈ Metric.ball (D.zs i) (ρi i) := Metric.ball_subset_ball hρ_le hz
      have hev : V =ᶠ[nhds z] fun _ => V (D.zs i) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz') fun w hw => hρi_eq i w hw
      rw [dx_eq_fderiv (hV.1.differentiable smTop_ne_zero z),
          dy_eq_fderiv (hV.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
  obtain ⟨ρ, hρ_pos, hρ_grad⟩ := hρ_ex
  obtain ⟨Mw, hMw_nn, hMw⟩ := wFun_bounded_away hΩ D hρ_pos
  have hV_c : Continuous V := hV.1.continuous
  have hdx_c : Continuous (dx V) := (contDiff_dx hV.1).continuous
  have hdy_c : Continuous (dy V) := (contDiff_dy hV.1).continuous
  -- Bound on `closure Ω`
  have hbd_of : ∀ {f : ℂ → ℝ}, Continuous f → ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closure Ω, |f z| ≤ M := fun hf => by
    by_cases hne : (closure Ω).Nonempty
    · obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
      exact ⟨max M0 0, le_max_right _ _, fun z hz => (Real.norm_eq_abs _ ▸ hM0 z hz).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
  obtain ⟨MV, hMV_nn, hMV⟩ := hbd_of hV_c
  obtain ⟨Mdx, hMdx_nn, hMdx⟩ := hbd_of hdx_c
  obtain ⟨Mdy, hMdy_nn, hMdy⟩ := hbd_of hdy_c
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ := hbd_of D.hχ_cd.continuous
  -- Finite measure of `μχ D` and `∫ w * dx V ^ 2 < ∞`
  have hfin_χ : μχ D Set.univ < ⊤ := by
    unfold μχ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_restrict MeasurableSet.univ, Set.univ_inter]
    calc ∫⁻ z in Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z)
        ≤ ∫⁻ _ in Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * Mχ) :=
          setLIntegral_mono' hΩ.1.measurableSet fun z hz =>
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hMχ z (subset_closure hz))) (by positivity))
      _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * Mχ) * volume Ω := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
  have hmeas_g : Measurable (packGrad V) := by
    intro s hs
    have heq : packGrad V ⁻¹' s = ({0} ×ˢ (V ⁻¹' s)) ∪ ({1} ×ˢ (dx V ⁻¹' s)) ∪ ({2} ×ˢ (dy V ⁻¹' s)) := by
      ext ⟨i, z⟩; fin_cases i <;> simp [packGrad]
    rw [heq]
    exact (((measurableSet_singleton _).prod (hV_c.measurable hs)).union
      ((measurableSet_singleton _).prod (hdx_c.measurable hs))).union
      ((measurableSet_singleton _).prod (hdy_c.measurable hs))
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas_g.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  -- Expand integral over `μtot D = μ0 + μ1 + μ2`
  have hmap_int : ∀ (i : Fin 3) (μ : Measure ℂ) (F : Fin 3 × ℂ → ENNReal), Measurable F →
      ∫⁻ p, F p ∂(μ.map (Prod.mk i)) = ∫⁻ z, F (i, z) ∂μ := fun i μ F hF =>
    lintegral_map hF (measurable_const.prodMk measurable_id)
  have hF_m : Measurable (fun p : Fin 3 × ℂ => ‖packGrad V p‖ₑ ^ (2 : ℝ)) :=
    (hmeas_g.eNorm).pow_const 2
  have h0 : ∫⁻ z, ‖packGrad V (0, z)‖ₑ ^ (2 : ℝ) ∂(μχ D) < ⊤ := by
    calc ∫⁻ z, ‖V z‖ₑ ^ (2 : ℝ) ∂(μχ D)
        ≤ ∫⁻ _, ENNReal.ofReal (MV ^ 2) ∂(μχ D) := by
          refine lintegral_mono_ae ?_
          have hae : ∀ᵐ z ∂(μχ D), z ∈ Ω := by
            unfold μχ
            exact (ae_withDensity_iff (ENNReal.measurable_ofReal.comp
              (measurable_const.mul (measurable_χ D)))).mpr
              ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz _ => hz)
          filter_upwards [hae] with z hz
          rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by
            rw [sq_abs]
            have := pow_le_pow_left₀ (abs_nonneg _) (hMV z (subset_closure hz)) 2
            rwa [sq_abs] at this)
      _ = ENNReal.ofReal (MV ^ 2) * μχ D Set.univ := by rw [lintegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_χ
  have hw_bd : ∀ {f : ℂ → ℝ} {Mf : ℝ}, 0 ≤ Mf → Continuous f →
      (∀ z ∈ closure Ω, |f z| ≤ Mf) →
      (∀ i : Fin D.N, ∀ z ∈ Metric.ball (D.zs i) ρ, f z = 0) →
      ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂(μw D) < ⊤ := by
    intro f Mf hMf_nn hf_c hf_bd hf_z
    unfold μw
    rw [lintegral_withDensity_eq_lintegral_mul _
      (f := fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_wFun D)))
      (hf_c.measurable.eNorm.pow_const 2)]
    calc ∫⁻ z in Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z) * ‖f z‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ _ in Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * Mw * Mf ^ 2) := by
          refine setLIntegral_mono' hΩ.1.measurableSet fun z hz => ?_
          by_cases hnear : ∃ i : Fin D.N, z ∈ Metric.ball (D.zs i) ρ
          · obtain ⟨i, hi⟩ := hnear; simp [hf_z i z hi]
          · push Not at hnear
            have hdist : ∀ i, ρ ≤ dist z (D.zs i) := fun i => le_of_not_gt (by simpa [Metric.mem_ball] using hnear i)
            have hwz := hMw z (subset_closure hz) hdist
            rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _),
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hwz.1)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [sq_abs]
            have hfsq : f z ^ 2 ≤ Mf ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg _) (hf_bd z (subset_closure hz)) 2
              rwa [sq_abs] at this
            have := mul_le_mul hwz.2 hfsq (sq_nonneg _) hMw_nn
            have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
            linarith
      _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * Mw * Mf ^ 2) * volume Ω := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
  unfold μtot
  rw [lintegral_add_measure, lintegral_add_measure,
    hmap_int 0 (μχ D) _ hF_m, hmap_int 1 (μw D) _ hF_m, hmap_int 2 (μw D) _ hF_m]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h0,
    hw_bd hMdx_nn hdx_c hMdx (fun i z hz => (hρ_grad i z hz).1)⟩,
    hw_bd hMdy_nn hdy_c hMdy (fun i z hz => (hρ_grad i z hz).2)⟩

/-- Embed a test function `V` into `HSpace D`. -/
noncomputable def embedTest {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    (V : ℂ → ℝ) (hV : IsTestFun D V) : HSpace D :=
  (memLp_packGrad hΩ D hV).toLp (packGrad V)

/-- Exact formula for the inner product of two embedded test functions. -/
lemma inner_embedTest {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {V W : ℂ → ℝ} (hV : IsTestFun D V) (hW : IsTestFun D W) :
    @inner ℝ (HSpace D) _ (embedTest hΩ D V hV) (embedTest hΩ D W hW) =
      (2 * Real.pi)⁻¹ * (∫ z in Ω, D.χ z * V z * W z) +
      (2 * Real.pi)⁻¹ * (∫ z in Ω, wFun D z * (dx V z * dx W z + dy V z * dy W z)) := by
  rw [L2.inner_def]
  have h1 : ∀ᵐ p ∂(μtot D), @inner ℝ ℝ _ (embedTest hΩ D V hV p) (embedTest hΩ D W hW p) =
      packGrad V p * packGrad W p := by
    filter_upwards [(memLp_packGrad hΩ D hV).coeFn_toLp, (memLp_packGrad hΩ D hW).coeFn_toLp] with p hp1 hp2
    change @inner ℝ ℝ _ ((memLp_packGrad hΩ D hV).toLp (packGrad V) p) ((memLp_packGrad hΩ D hW).toLp (packGrad W) p) = _
    rw [hp1, hp2]; simp [mul_comm]
  rw [integral_congr_ae h1]
  have hint_prod : Integrable (fun p => packGrad V p * packGrad W p) (μtot D) :=
    (L2.integrable_inner (embedTest hΩ D V hV) (embedTest hΩ D W hW)).congr h1
  -- Split `μtot D` into the three slices
  have hi_split : ∀ {ν₁ ν₂ : Measure (Fin 3 × ℂ)} {f : Fin 3 × ℂ → ℝ},
      Integrable f (ν₁ + ν₂) → ∫ p, f p ∂(ν₁ + ν₂) = (∫ p, f p ∂ν₁) + ∫ p, f p ∂ν₂ := fun hi =>
    integral_add_measure (hi.mono_measure (Measure.le_add_right le_rfl))
      (hi.mono_measure (Measure.le_add_left le_rfl))
  have hm_prod : Measurable (fun p : Fin 3 × ℂ => packGrad V p * packGrad W p) := by
    have hm : ∀ {U : ℂ → ℝ}, IsTestFun D U → Measurable (packGrad U) := fun {U} hU s hs => by
      have heq : packGrad U ⁻¹' s = ({0} ×ˢ (U ⁻¹' s)) ∪ ({1} ×ˢ (dx U ⁻¹' s)) ∪ ({2} ×ˢ (dy U ⁻¹' s)) := by
        ext ⟨i, z⟩; fin_cases i <;> simp [packGrad]
      rw [heq]
      exact (((measurableSet_singleton _).prod (hU.1.continuous.measurable hs)).union
        ((measurableSet_singleton _).prod ((contDiff_dx hU.1).continuous.measurable hs))).union
        ((measurableSet_singleton _).prod ((contDiff_dy hU.1).continuous.measurable hs))
    exact (hm hV).mul (hm hW)
  have hi01 : Integrable (fun p => packGrad V p * packGrad W p) ((μχ D).map (Prod.mk 0) + (μw D).map (Prod.mk 1)) :=
    hint_prod.mono_measure (Measure.le_add_right le_rfl)
  have hi2 : Integrable (fun p => packGrad V p * packGrad W p) ((μw D).map (Prod.mk 2)) :=
    hint_prod.mono_measure (Measure.le_add_left le_rfl)
  have hi0 : Integrable (fun p => packGrad V p * packGrad W p) ((μχ D).map (Prod.mk 0)) :=
    hi01.mono_measure (Measure.le_add_right le_rfl)
  have hi1 : Integrable (fun p => packGrad V p * packGrad W p) ((μw D).map (Prod.mk 1)) :=
    hi01.mono_measure (Measure.le_add_left le_rfl)
  unfold μtot at hint_prod ⊢
  have hmk_m : ∀ i : Fin 3, AEMeasurable (Prod.mk i : ℂ → Fin 3 × ℂ) (μχ D) := fun _ =>
    measurable_prodMk_left.aemeasurable
  have hmk_m' : ∀ i : Fin 3, AEMeasurable (Prod.mk i : ℂ → Fin 3 × ℂ) (μw D) := fun _ =>
    measurable_prodMk_left.aemeasurable
  rw [hi_split hint_prod, hi_split hi01,
    integral_map (hmk_m 0) hm_prod.aestronglyMeasurable,
    integral_map (hmk_m' 1) hm_prod.aestronglyMeasurable,
    integral_map (hmk_m' 2) hm_prod.aestronglyMeasurable]
  have hwd_χ : ∫ z, V z * W z ∂(μχ D) = (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * V z * W z := by
    unfold μχ
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_χ D)))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (D.hχ_pos z (subset_closure hz)).le), smul_eq_mul]
    ring
  have hwd_w : ∀ {f : ℂ → ℝ}, ∫ z, f z ∂(μw D) = (2 * Real.pi)⁻¹ * ∫ z in Ω, wFun D z * f z := fun {f} => by
    unfold μw
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_wFun D)))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
    have hw_nn : 0 ≤ wFun D z := by unfold wFun; exact inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hw_nn), smul_eq_mul]
    ring
  have hi1' : Integrable (fun z => wFun D z * (dx V z * dx W z)) (volume.restrict Ω) := by
    have h := (integrable_map_measure hm_prod.aestronglyMeasurable (measurable_const.prodMk measurable_id).aemeasurable).mp hi1
    unfold μw at h
    have h2 := (integrable_withDensity_iff_integrable_smul₀'
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_wFun D))).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h
    refine (h2.const_mul (2 * Real.pi)).congr ?_
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
    have hw_nn : 0 ≤ wFun D z := by unfold wFun; exact inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
    simp only [Function.comp_apply, Pi.mul_apply, packGrad, smul_eq_mul, id_eq]
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hw_nn)]
    field_simp [Real.pi_pos.ne']
  have hi2' : Integrable (fun z => wFun D z * (dy V z * dy W z)) (volume.restrict Ω) := by
    have h := (integrable_map_measure hm_prod.aestronglyMeasurable (measurable_const.prodMk measurable_id).aemeasurable).mp hi2
    unfold μw at h
    have h2 := (integrable_withDensity_iff_integrable_smul₀'
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_wFun D))).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h
    refine (h2.const_mul (2 * Real.pi)).congr ?_
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hz
    have hw_nn : 0 ≤ wFun D z := by unfold wFun; exact inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
    simp only [Function.comp_apply, Pi.mul_apply, packGrad, smul_eq_mul, id_eq]
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hw_nn)]
    field_simp [Real.pi_pos.ne']
  simp only [packGrad]
  rw [hwd_χ, hwd_w, hwd_w, add_assoc, ← mul_add, ← MeasureTheory.integral_add hi1' hi2']
  congr 2; congr 1; ext z; ring

/-- The linear subspace of embedded test functions `D₀ ⊆ HSpace D`. -/
noncomputable def testSub {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) : Submodule ℝ (HSpace D) :=
  Submodule.mk (AddSubmonoid.mk (AddSubsemigroup.mk
    {f | ∃ (V : ℂ → ℝ) (hV : IsTestFun D V), f = embedTest hΩ D V hV} (by
    rintro _ _ ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
    have hadd : IsTestFun D (fun z => V z + W z) :=
      ⟨hV.1.add hW.1, hV.2.1.add hW.2.1,
        (tsupport_add V W).trans (Set.union_subset hV.2.2.1 hW.2.2.1),
        fun i => by
          obtain ⟨r1, hr1, h1⟩ := hV.2.2.2 i
          obtain ⟨r2, hr2, h2⟩ := hW.2.2.2 i
          exact ⟨min r1 r2, lt_min hr1 hr2, fun z hz => by
            dsimp only
            rw [h1 z (Metric.ball_subset_ball (min_le_left _ _) hz),
                h2 z (Metric.ball_subset_ball (min_le_right _ _) hz)]⟩⟩
    refine ⟨fun z => V z + W z, hadd, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (embedTest hΩ D V hV) (embedTest hΩ D W hW),
      (memLp_packGrad hΩ D hV).coeFn_toLp, (memLp_packGrad hΩ D hW).coeFn_toLp,
      (memLp_packGrad hΩ D hadd).coeFn_toLp] with p hp0 hp1 hp2 hp3
    rw [hp0, Pi.add_apply]
    change (memLp_packGrad hΩ D hV).toLp (packGrad V) p + (memLp_packGrad hΩ D hW).toLp (packGrad W) p =
      (memLp_packGrad hΩ D hadd).toLp (packGrad (fun z => V z + W z)) p
    rw [hp1, hp2, hp3]
    rcases p with ⟨i, z⟩; fin_cases i
    · rfl
    · simp only [packGrad]
      have hd := (hV.1.differentiable smTop_ne_zero z).hasFDerivAt.add (hW.1.differentiable smTop_ne_zero z).hasFDerivAt
      rw [dx_eq_fderiv ((hV.1.add hW.1).differentiable smTop_ne_zero z),
          dx_eq_fderiv (hV.1.differentiable smTop_ne_zero z),
          dx_eq_fderiv (hW.1.differentiable smTop_ne_zero z),
          show (fun z => V z + W z) = V + W from rfl, hd.fderiv]; simp
    · simp only [packGrad]
      have hd := (hV.1.differentiable smTop_ne_zero z).hasFDerivAt.add (hW.1.differentiable smTop_ne_zero z).hasFDerivAt
      rw [dy_eq_fderiv ((hV.1.add hW.1).differentiable smTop_ne_zero z),
          dy_eq_fderiv (hV.1.differentiable smTop_ne_zero z),
          dy_eq_fderiv (hW.1.differentiable smTop_ne_zero z),
          show (fun z => V z + W z) = V + W from rfl, hd.fderiv]; simp))
    (by
    have h0 : IsTestFun D 0 := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport], fun i => ⟨1, one_pos, fun _ _ => rfl⟩⟩
    refine ⟨0, h0, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero ℝ 2 (μtot D), (memLp_packGrad hΩ D h0).coeFn_toLp] with p hp1 hp2
    change (0 : HSpace D) p = (memLp_packGrad hΩ D h0).toLp (packGrad 0) p
    rw [hp1, hp2]; rcases p with ⟨i, z⟩; fin_cases i <;> simp [packGrad, dx, dy, deriv_const]))
    (by
    rintro c _ ⟨V, hV, rfl⟩
    have hsm : IsTestFun D (fun z => c * V z) :=
      ⟨contDiff_const.mul hV.1, hV.2.1.comp_left (by simp),
        (tsupport_smul_subset_right (fun _ => c) V).trans hV.2.2.1,
        fun i => by obtain ⟨r1, hr1, h1⟩ := hV.2.2.2 i; exact ⟨r1, hr1, fun z hz => by dsimp only; rw [h1 z hz]⟩⟩
    refine ⟨fun z => c * V z, hsm, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (embedTest hΩ D V hV),
      (memLp_packGrad hΩ D hV).coeFn_toLp, (memLp_packGrad hΩ D hsm).coeFn_toLp] with p hp0 hp1 hp2
    rw [hp0, Pi.smul_apply]
    change c • (memLp_packGrad hΩ D hV).toLp (packGrad V) p =
      (memLp_packGrad hΩ D hsm).toLp (packGrad (fun z => c * V z)) p
    rw [hp1, hp2, smul_eq_mul]
    rcases p with ⟨i, z⟩; fin_cases i
    · rfl
    · simp only [packGrad]
      rw [dx_eq_fderiv ((contDiff_const.mul hV.1).differentiable smTop_ne_zero z),
          dx_eq_fderiv (hV.1.differentiable smTop_ne_zero z),
          ((hV.1.differentiable smTop_ne_zero z).hasFDerivAt.const_mul c).fderiv]; simp
    · simp only [packGrad]
      rw [dy_eq_fderiv ((contDiff_const.mul hV.1).differentiable smTop_ne_zero z),
          dy_eq_fderiv (hV.1.differentiable smTop_ne_zero z),
          ((hV.1.differentiable smTop_ne_zero z).hasFDerivAt.const_mul c).fderiv]; simp)

/-- The closed weighted Hilbert subspace `X = closure(testSub) ⊆ HSpace D`. -/
noncomputable def XSub {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) : Submodule ℝ (HSpace D) :=
  (testSub hΩ D).topologicalClosure

instance {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) : CompleteSpace (XSub hΩ D) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Extract components `(u, gx, gy)` of an element of `HSpace D`. -/
noncomputable def comp0 {Ω : Set ℂ} {D : WeightData Ω} (f : HSpace D) (z : ℂ) : ℝ := f (0, z)
noncomputable def comp1 {Ω : Set ℂ} {D : WeightData Ω} (f : HSpace D) (z : ℂ) : ℝ := f (1, z)
noncomputable def comp2 {Ω : Set ℂ} {D : WeightData Ω} (f : HSpace D) (z : ℂ) : ℝ := f (2, z)

/-- Polar-coordinate Cauchy–Schwarz ray estimate around any center `z₀ = D.zs i` (or any point
    where `V ∈ IsTestFun D` is locally constant near `z₀`):
    if `wFun D z ≥ c_w * ‖z - z₀‖⁻²` on `B(z₀, R) ∩ Ω` (extending `V` by `0` outside `Ω`), then
    for any `0 < R₁ < R₂ ≤ R`,
    `|V z₀ - (1 / |A|) ∫_A V| ≤ (R₂ / √c_w) * (R₂² / (R₂² - R₁²)) * 2 * ‖embedTest V‖`. -/
lemma polar_trace_avg_bound_general {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {z₀ : ℂ} {R c_w : ℝ} (hR : 0 < R) (hc_w : 0 < c_w)
    (hw_lb : ∀ z ∈ Ω, ‖z - z₀‖ ≤ R → z ≠ z₀ → c_w * (‖z - z₀‖ ^ 2)⁻¹ ≤ wFun D z)
    {V : ℂ → ℝ} (hV : IsTestFun D V)
    (hV_loc : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Metric.ball z₀ ρ, V z = V z₀)
    {S : Set ℂ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Metric.closedBall z₀ R)
    (hS_pos : 0 < (volume S).toReal) :
    |V z₀ - (volume S).toReal⁻¹ * ∫ z in S, V z| ≤
      (2 * Real.pi * R ^ 3 / ((volume S).toReal * Real.sqrt c_w)) * ‖embedTest hΩ D V hV‖ := by
  classical
  -- Express `∫_S (V z₀ - V z)` in polar coordinates centered at `z₀`
  have hS_lt : volume S < ⊤ := (measure_mono hS_sub).trans_lt measure_closedBall_lt_top
  have hV_int_S : IntegrableOn V S :=
    (hV.1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall z₀ R)).mono_set hS_sub
  have hdiff_eq : V z₀ - (volume S).toReal⁻¹ * ∫ z in S, V z =
      (volume S).toReal⁻¹ * ∫ z in S, (V z₀ - V z) := by
    rw [integral_sub (integrableOn_const hS_lt.ne) hV_int_S, setIntegral_const, smul_eq_mul,
      Measure.real, mul_sub, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
  -- Common radius `ρ₀ > 0` where `dx V = dy V = 0` on `B(zs i, ρ₀)` and uniform bound on `w * |∇V|²`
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
  -- 1D radial bound: for each `θ` and `0 < s ≤ R`, `|V z₀ - V (Φ (s, θ))|² ≤ (s² / (2 c_w)) ∫_0^R F(Φ(t, θ)) t dt`
  let Φ : ℝ × ℝ → ℂ := fun p => z₀ + (Complex.polarCoord.symm p : ℂ)
  have hΦ_line : ∀ t θ : ℝ, Φ (t, θ) = z₀ + (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := fun t θ => by
    dsimp [Φ]; congr 1
    change (Complex.polarCoord.symm (t, θ) : ℂ) = _
    simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  have hΦ_meas : Measurable Φ := by
    have heq : Φ = fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) :=
      funext fun p => hΦ_line p.1 p.2
    rw [heq]; fun_prop
  have hrad_cs : ∀ θ : ℝ, ∀ s : ℝ, 0 < s → s ≤ R →
      |V z₀ - V (Φ (s, θ))| ^ 2 ≤
        (s ^ 2 / (2 * c_w)) * ∫ t in Set.Ioc (0 : ℝ) R, F (Φ (t, θ)) * t := by
    intro θ s hs hsR
    let g : ℝ → ℝ := fun t => V (Φ (t, θ))
    let g' : ℝ → ℝ := fun t => Real.cos θ * dx V (Φ (t, θ)) + Real.sin θ * dy V (Φ (t, θ))
    have hΦ_c : Continuous (fun t : ℝ => Φ (t, θ)) := by
      rw [funext (fun t => hΦ_line t θ)]; exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
      have hg_in : HasDerivAt (fun x : ℝ => Φ (x, θ)) (Complex.exp ((θ : ℂ) * Complex.I)) t := by
        have heq : (fun x : ℝ => Φ (x, θ)) = fun x : ℝ => z₀ + (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
          funext fun x => hΦ_line x θ
        rw [heq]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const _).const_add z₀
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
    have hpt_rad : ∀ t ∈ Set.Ioc (0 : ℝ) s, c_w * (g' t ^ 2 / t) ≤ F (Φ (t, θ)) * t := by
      intro t ht
      by_cases hΩt : Φ (t, θ) ∈ Ω
      · dsimp [F]; simp only [hΩt, ↓reduceIte]
        have hnorm : ‖Φ (t, θ) - z₀‖ = t := by
          rw [hΦ_line, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hne : Φ (t, θ) ≠ z₀ := fun h => by rw [h, sub_self, norm_zero] at hnorm; linarith [ht.1]
        have hwl := hw_lb (Φ (t, θ)) hΩt (by rw [hnorm]; exact ht.2.trans hsR) hne
        rw [hnorm] at hwl
        have hcs : g' t ^ 2 ≤ dx V (Φ (t, θ)) ^ 2 + dy V (Φ (t, θ)) ^ 2 := by
          dsimp [g']; have hsc := Real.sin_sq_add_cos_sq θ
          nlinarith [sq_nonneg (Real.cos θ * dy V (Φ (t, θ)) - Real.sin θ * dx V (Φ (t, θ))), hsc]
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hwl hcs (sq_nonneg _) (le_trans (by positivity) hwl)) ht.1.le
        have heq : c_w * (g' t ^ 2 / t) = c_w * (t ^ 2)⁻¹ * g' t ^ 2 * t := by field_simp [ht.1.ne']
        rwa [heq]
      · dsimp [F]; simp only [hΩt, ↓reduceIte, zero_mul]
        have hnot : Φ (t, θ) ∉ tsupport V := fun hm => hΩt (hV.2.2.1 hm)
        have hopen_n : (tsupport V)ᶜ ∈ nhds (Φ (t, θ)) := (isClosed_tsupport V).isOpen_compl.mem_nhds hnot
        have hev : g =ᶠ[nhds t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hΦ_c.continuousAt.preimage_mem_nhds hopen_n) fun x hx => by
            dsimp only [g]; exact image_eq_zero_of_notMem_tsupport hx
        have hgt0 : g' t = 0 := (hg_deriv t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
        simp [hgt0]
    have hg't_int : IntegrableOn (fun t : ℝ => g' t ^ 2 / t) (Set.Ioc (0 : ℝ) s) := by
      obtain ⟨M0, hM0⟩ := isCompact_Icc (a := (0 : ℝ)) (b := s) |>.exists_bound_of_continuousOn hg'_c.continuousOn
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
    -- Elementary 1D Cauchy–Schwarz via quadratic discriminant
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
        have hlhs_eq : α ^ 2 * (s ^ 2 / 2) + 2 * α * I1 + J =
            ∫ t in Set.Ioc (0 : ℝ) s, ((α ^ 2 * t + 2 * α * g' t) + g' t ^ 2 / t) := by
          dsimp only [J]
          rw [← heq_t, ← heq_g, ← hadd1]
          exact hadd2.symm
        rw [hlhs_eq]
        refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
        have hsq := Real.sq_sqrt ht.1.le
        have ht' : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
        have heq : (α * Real.sqrt t + g' t / Real.sqrt t) ^ 2 = α ^ 2 * t + 2 * α * g' t + g' t ^ 2 / t := by
          have ht_ne : t ≠ 0 := ht.1.ne'
          field_simp [ht', ht_ne]
          rw [show (α * Real.sqrt t ^ 2 + g' t) ^ 2 = α ^ 2 * (Real.sqrt t ^ 2) ^ 2 + 2 * α * Real.sqrt t ^ 2 * g' t + g' t ^ 2 by ring, hsq]
          ring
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
      refine (setIntegral_mono_on (hg't_int.const_mul c_w) (hRHS_int.mono_set (Set.Ioc_subset_Ioc_right hsR))
        measurableSet_Ioc hpt_rad).trans
        (setIntegral_mono_set hRHS_int ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
          mul_nonneg (hF_nn _) ht.1.le) (Filter.Eventually.of_forall fun _ h => Set.Ioc_subset_Ioc_right hsR h))
    have hdiv := (le_div_iff₀' hc_w).mpr hmono
    rw [sq_abs, show (V z₀ - V (Φ (s, θ))) ^ 2 = (∫ t in (0 : ℝ)..s, g' t) ^ 2 by rw [← hftc]; ring]
    calc (∫ t in (0 : ℝ)..s, g' t) ^ 2
        ≤ (s ^ 2 / 2) * ∫ t in Set.Ioc (0 : ℝ) s, (g' t ^ 2 / t) := hcs_1d
      _ ≤ (s ^ 2 / 2) * ((∫ t in Set.Ioc (0 : ℝ) R, F (Φ (t, θ)) * t) / c_w) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (s ^ 2 / (2 * c_w)) * ∫ t in Set.Ioc (0 : ℝ) R, F (Φ (t, θ)) * t := by ring
  -- Convert `∫_S |V z₀ - V z|` to polar coordinates and apply Cauchy–Schwarz in `θ`
  let Iθ : ℝ → ℝ := fun θ => ∫ t in Set.Ioc (0 : ℝ) R, F (Φ (t, θ)) * t
  have hIθ_nn : ∀ θ, 0 ≤ Iθ θ := fun θ =>
    setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (hF_nn _) ht.1.le
  have hF_pol_int : IntegrableOn (fun p : ℝ × ℝ => F (Φ p) * p.1) (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    refine (integrableOn_const (C := Mw * Mgrad * R) (hs := by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mono'
      (((hF_meas.comp hΦ_meas).mul measurable_fst).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (hF_nn _) hp.1.1.le)]
    exact mul_le_mul (hF_bd _) hp.1.2 hp.1.1.le (by positivity)
  have hIθ_int : IntegrableOn Iθ (Set.Ioo (-Real.pi) Real.pi) := by
    have hp := hF_pol_int
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hp
    exact hp.integral_prod_right
  have hIθ_eq_norm : ∫ θ in Set.Ioo (-Real.pi) Real.pi, Iθ θ ≤ 2 * Real.pi * ‖embedTest hΩ D V hV‖ ^ 2 := by
    have hswap : ∫ θ in Set.Ioo (-Real.pi) Real.pi, Iθ θ =
        ∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • F (Φ p) := by
      have hp : Integrable (fun p : ℝ × ℝ => p.1 • F (Φ p))
          ((volume.restrict (Set.Ioc (0 : ℝ) R)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
        have h := hF_pol_int
        rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at h
        exact h.congr (Filter.Eventually.of_forall fun p => by simp [smul_eq_mul, mul_comm])
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod_symm _ hp]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      simp [smul_eq_mul, mul_comm]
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
      rw [← integral_indicator measurableSet_closedBall]
      have htr : ∫ z : ℂ, gF z = ∫ z : ℂ, gF (z₀ + z) := (integral_add_left_eq_self gF z₀).symm
      rw [htr, ← Complex.integral_comp_polarCoord_symm (fun z : ℂ => gF (z₀ + z))]
      rw [← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
        ← integral_indicator polarCoord.open_target.measurableSet]
      congr 1; ext p
      by_cases hp : p ∈ polarCoord.target
      · have hnorm : ‖Φ p - z₀‖ = p.1 := by
          rw [hΦ_line, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        by_cases hpR : p.1 ≤ R
        · have hmem1 : p ∈ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hpR⟩, hp.2⟩
          have hmem2 : Φ p ∈ Metric.closedBall z₀ R := by rw [Metric.mem_closedBall, dist_eq_norm, hnorm]; exact hpR
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hp]
          change p.1 * F (Φ p) = p.1 * (Metric.closedBall z₀ R).indicator F (Φ p)
          rw [Set.indicator_of_mem hmem2]
        · have hnot1 : p ∉ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hpR h.1.2
          have hnot2 : Φ p ∉ Metric.closedBall z₀ R := fun h => by
            rw [Metric.mem_closedBall, dist_eq_norm, hnorm] at h; exact hpR h
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hp]
          change 0 = p.1 * (Metric.closedBall z₀ R).indicator F (Φ p)
          rw [Set.indicator_of_notMem hnot2, mul_zero]
      · have hnot1 : p ∉ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hp (hsub_t h)
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hp]
    have hle_F : ∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • F (Φ p) ≤ ∫ z : ℂ, F z := by
      rw [hpol_cb]
      exact setIntegral_le_integral hF_int (Filter.Eventually.of_forall hF_nn)
    have hF_norm : ∫ z : ℂ, F z ≤ 2 * Real.pi * ‖embedTest hΩ D V hV‖ ^ 2 := by
      have hnorm_sq : ‖embedTest hΩ D V hV‖ ^ 2 = @inner ℝ (HSpace D) _ (embedTest hΩ D V hV) (embedTest hΩ D V hV) :=
        (real_inner_self_eq_norm_sq _).symm
      rw [hnorm_sq, inner_embedTest hΩ D hV hV]
      have hχ_nn : 0 ≤ ∫ z in Ω, D.χ z * V z * V z :=
        setIntegral_nonneg hΩ.1.measurableSet fun z hz => by
          have := mul_nonneg (D.hχ_pos z (subset_closure hz)).le (sq_nonneg (V z))
          linarith [show D.χ z * V z * V z = D.χ z * V z ^ 2 by ring]
      have hF_eq : ∫ z : ℂ, F z = ∫ z in Ω, wFun D z * (dx V z * dx V z + dy V z * dy V z) := by
        rw [← integral_indicator hΩ.1.measurableSet]
        congr 1; ext z; dsimp [F, Set.indicator]; split_ifs <;> ring
      rw [hF_eq]
      have hpi : 0 < 2 * Real.pi := by positivity
      have := mul_le_mul_of_nonneg_left (show (2 * Real.pi)⁻¹ * ∫ z in Ω, wFun D z * (dx V z * dx V z + dy V z * dy V z) ≤
          (2 * Real.pi)⁻¹ * (∫ z in Ω, D.χ z * V z * V z) +
          (2 * Real.pi)⁻¹ * (∫ z in Ω, wFun D z * (dx V z * dx V z + dy V z * dy V z)) by
          linarith [mul_nonneg (inv_nonneg.mpr hpi.le) hχ_nn]) hpi.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul] at this
    exact hle_F.trans hF_norm
  -- Bound `|∫_S (V z₀ - V z)|` in polar coordinates
  have hS_bd : |∫ z in S, (V z₀ - V z)| ≤ (2 * Real.pi * R ^ 3 / Real.sqrt c_w) * ‖embedTest hΩ D V hV‖ := by
    have h1 : |∫ z in S, (V z₀ - V z)| ≤ ∫ z in Metric.closedBall z₀ R, |V z₀ - V z| :=
      (abs_integral_le_integral_abs).trans
        (setIntegral_mono_set
          ((continuous_const.sub hV.1.continuous).abs.continuousOn.integrableOn_compact (isCompact_closedBall z₀ R))
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (Filter.Eventually.of_forall fun _ h => hS_sub h))
    have h2 : ∫ z in Metric.closedBall z₀ R, |V z₀ - V z| =
        ∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * |V z₀ - V (Φ p)| := by
      let g_cb : ℂ → ℝ := (Metric.closedBall z₀ R).indicator (fun z => |V z₀ - V z|)
      rw [← integral_indicator measurableSet_closedBall]
      have htr : ∫ z : ℂ, g_cb z = ∫ z : ℂ, g_cb (z₀ + z) := (integral_add_left_eq_self g_cb z₀).symm
      rw [htr, ← Complex.integral_comp_polarCoord_symm (fun z : ℂ => g_cb (z₀ + z))]
      have hsub_t : Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := fun p hp => ⟨hp.1.1, hp.2⟩
      rw [← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
        ← integral_indicator polarCoord.open_target.measurableSet]
      congr 1; ext p
      by_cases hp : p ∈ polarCoord.target
      · have hnorm : ‖Φ p - z₀‖ = p.1 := by
          rw [hΦ_line, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        by_cases hpR : p.1 ≤ R
        · have hmem1 : p ∈ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hpR⟩, hp.2⟩
          have hmem2 : Φ p ∈ Metric.closedBall z₀ R := by rw [Metric.mem_closedBall, dist_eq_norm, hnorm]; exact hpR
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hp]
          dsimp only [g_cb, Φ] at hmem2 ⊢
          rw [Set.indicator_of_mem hmem2, smul_eq_mul]
        · have hnot1 : p ∉ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hpR h.1.2
          have hnot2 : Φ p ∉ Metric.closedBall z₀ R := fun h => by
            rw [Metric.mem_closedBall, dist_eq_norm, hnorm] at h; exact hpR h
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hp]
          dsimp only [g_cb, Φ] at hnot2 ⊢
          rw [Set.indicator_of_notMem hnot2, smul_zero]
      · have hnot1 : p ∉ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hp (hsub_t h)
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hp]
    have hpt_cs : ∀ p ∈ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * |V z₀ - V (Φ p)| ≤ (p.1 ^ 2 / Real.sqrt (2 * c_w)) * Real.sqrt (Iθ p.2) := by
      intro p hp
      have hsq := hrad_cs p.2 p.1 hp.1.1 hp.1.2
      have hrt : |V z₀ - V (Φ p)| ≤ (p.1 / Real.sqrt (2 * c_w)) * Real.sqrt (Iθ p.2) := by
        have h := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (by positivity),
          Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp.1.1.le] at h
        exact h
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
      have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Ioo fun θ _ => hIθ_nn θ
      have hL_nn : 0 ≤ L := setIntegral_nonneg measurableSet_Ioo fun θ _ => Real.sqrt_nonneg _
      have hvol_eq : (volume (Set.Ioo (-Real.pi) Real.pi)).toReal = 2 * Real.pi := by
        rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
      have hquad : ∀ α : ℝ, 0 ≤ α ^ 2 * (2 * Real.pi) + 2 * α * L + J := fun α => by
        have h1 : IntegrableOn (fun _ : ℝ => α ^ 2) (Set.Ioo (-Real.pi) Real.pi) :=
          integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        have h2 := hsqrt_int.const_mul (2 * α)
        have ha1 := MeasureTheory.integral_add h1 h2
        have ha2 := MeasureTheory.integral_add (h1.add h2) hIθ_int
        have heq_a : ∫ _ in Set.Ioo (-Real.pi) Real.pi, α ^ 2 = α ^ 2 * (2 * Real.pi) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_eq, mul_comm]
        have heq_b : ∫ θ in Set.Ioo (-Real.pi) Real.pi, (2 * α * Real.sqrt (Iθ θ)) = 2 * α * L := by
          rw [integral_const_mul]
        rw [show α ^ 2 * (2 * Real.pi) + 2 * α * L + J =
            ∫ θ in Set.Ioo (-Real.pi) Real.pi, ((α ^ 2 + 2 * α * Real.sqrt (Iθ θ)) + Iθ θ) by
          dsimp only [J]; rw [← heq_a, ← heq_b, ← ha1]; exact ha2.symm]
        refine setIntegral_nonneg measurableSet_Ioo fun θ _ => ?_
        have hsq := Real.sq_sqrt (hIθ_nn θ)
        nlinarith [sq_nonneg (α + Real.sqrt (Iθ θ)), hsq]
      have hd := hquad (-L / (2 * Real.pi))
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hsimp : (-L / (2 * Real.pi)) ^ 2 * (2 * Real.pi) + 2 * (-L / (2 * Real.pi)) * L + J =
          J - L ^ 2 / (2 * Real.pi) := by field_simp [h2pi.ne']; ring
      rw [hsimp] at hd
      have hLsq : L ^ 2 ≤ (2 * Real.pi) * J := (div_le_iff₀' h2pi).mp (by linarith)
      have h := Real.sqrt_le_sqrt hLsq
      rwa [Real.sqrt_sq hL_nn, Real.sqrt_mul h2pi.le] at h
    have hcb_pol_int : IntegrableOn (fun p : ℝ × ℝ => p.1 * |V z₀ - V (Φ p)|) (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      have hΦ_c : Continuous Φ := by
        have heq : Φ = fun p => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) :=
          funext fun p => hΦ_line p.1 p.2
        rw [heq]; fun_prop
      exact ((continuous_fst.mul (continuous_const.sub (hV.1.continuous.comp hΦ_c)).abs).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hrhs_int : IntegrableOn (fun p : ℝ × ℝ => (p.1 ^ 2 / Real.sqrt (2 * c_w)) * Real.sqrt (Iθ p.2))
        (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      have hf1 : IntegrableOn (fun s : ℝ => s ^ 2 / Real.sqrt (2 * c_w)) (Set.Ioc (0 : ℝ) R) :=
        (((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).div_const _).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      exact hf1.mul_prod hsqrt_int
    have h3 : ∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * |V z₀ - V (Φ p)| ≤
        (R ^ 3 / (3 * Real.sqrt (2 * c_w))) * ∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.sqrt (Iθ θ) := by
      refine (setIntegral_mono_on hcb_pol_int hrhs_int (measurableSet_Ioc.prod measurableSet_Ioo) hpt_cs).trans_eq ?_
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
        integral_prod_mul (f := fun s : ℝ => s ^ 2 / Real.sqrt (2 * c_w)) (g := fun θ : ℝ => Real.sqrt (Iθ θ))]
      have hs_int : ∫ s in Set.Ioc (0 : ℝ) R, s ^ 2 / Real.sqrt (2 * c_w) = R ^ 3 / (3 * Real.sqrt (2 * c_w)) := by
        rw [← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_div, integral_pow]; norm_num; ring
      rw [hs_int]
    have hrt_I : Real.sqrt (∫ θ in Set.Ioo (-Real.pi) Real.pi, Iθ θ) ≤ Real.sqrt (2 * Real.pi) * ‖embedTest hΩ D V hV‖ := by
      have h := Real.sqrt_le_sqrt hIθ_eq_norm
      rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h
    calc |∫ z in S, (V z₀ - V z)|
        ≤ (R ^ 3 / (3 * Real.sqrt (2 * c_w))) * (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * ‖embedTest hΩ D V hV‖)) :=
          (h1.trans_eq h2).trans (h3.trans (mul_le_mul_of_nonneg_left (hθ_cs.trans (mul_le_mul_of_nonneg_left hrt_I (Real.sqrt_nonneg _))) (by positivity)))
      _ = (2 * Real.pi * R ^ 3 / (3 * Real.sqrt (2 * c_w))) * ‖embedTest hΩ D V hV‖ := by
          have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
          calc (R ^ 3 / (3 * Real.sqrt (2 * c_w))) * (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * ‖embedTest hΩ D V hV‖))
              = (Real.sqrt (2 * Real.pi) ^ 2 * R ^ 3 / (3 * Real.sqrt (2 * c_w))) * ‖embedTest hΩ D V hV‖ := by ring
            _ = (2 * Real.pi * R ^ 3 / (3 * Real.sqrt (2 * c_w))) * ‖embedTest hΩ D V hV‖ := by rw [hsq]
      _ ≤ (2 * Real.pi * R ^ 3 / Real.sqrt c_w) * ‖embedTest hΩ D V hV‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine div_le_div₀ (by positivity) le_rfl (Real.sqrt_pos.mpr hc_w) ?_
          have h1 : Real.sqrt c_w ≤ Real.sqrt (2 * c_w) := Real.sqrt_le_sqrt (by linarith)
          linarith [Real.sqrt_nonneg (2 * c_w)]
  exact (mul_le_mul_of_nonneg_left hS_bd (inv_nonneg.mpr hS_pos.le)).trans_eq (by ring)

end WeightedX
end GeoFreeBdy

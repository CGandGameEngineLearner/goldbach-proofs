import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint

/-! ### Real-valued zonal integration and non-atomicity of `σ d` -/

lemma capA_zero (d : ℕ) : capA d 0 = 0 := by
  simp [capA]

lemma sigma_singleton_eq_zero {d : ℕ} (hd : 2 ≤ d) (z : Sphere d) :
    (σ d) {z} = 0 := by
  have hset : ({z} : Set (Sphere d)) = {y : Sphere d | ‖y.1 - z.1‖ ≤ 0} := by
    ext y
    simp only [mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro rfl; simp
    · intro h
      have h0 : ‖y.1 - z.1‖ = 0 := le_antisymm h (norm_nonneg _)
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h0))
  have hreal : (σ d).real {z} = 0 := by
    rw [hset, σ_closedCap hd z le_rfl (by norm_num), capA_zero, zero_div]
  have hne : (σ d) {z} ≠ ⊤ := measure_ne_top _ _
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right hne

lemma sigma_nullSingletonClass {d : ℕ} (hd : 2 ≤ d) : NullSingletonClass (σ d) where
  measure_singleton z := sigma_singleton_eq_zero hd z

lemma sigma_openCap_pos {d : ℕ} (hd : 2 ≤ d) (z : Sphere d) {r : ℝ} (hr : 0 < r) :
    0 < (σ d) {y : Sphere d | ‖y.1 - z.1‖ < r} := by
  let r' : ℝ := min r (Real.sqrt 2)
  have hr'pos : 0 < r' := lt_min hr (Real.sqrt_pos.mpr (by norm_num))
  have hr'sq : r' ≤ Real.sqrt 2 := min_le_right _ _
  have hr'2 : r' ≤ 2 := hr'sq.trans (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
  have hsub : {y : Sphere d | ‖y.1 - z.1‖ < r'} ⊆ {y : Sphere d | ‖y.1 - z.1‖ < r} :=
    fun y hy => show ‖y.1 - z.1‖ < r from lt_of_lt_of_le hy (min_le_left _ _)
  have hcap : 0 < capA d r' :=
    lt_of_lt_of_le (by positivity) (capA_ge_on_sqrt2 hd hr'pos.le hr'sq)
  have hreal : 0 < (σ d).real {y : Sphere d | ‖y.1 - z.1‖ < r'} := by
    rw [σ_openCap hd z hr'pos.le hr'2]
    exact div_pos hcap (capA_two_pos hd)
  have hpos' : 0 < (σ d) {y : Sphere d | ‖y.1 - z.1‖ < r'} :=
    ENNReal.toReal_pos_iff.mp hreal |>.1
  exact lt_of_lt_of_le hpos' (measure_mono hsub)

lemma eq_zero_of_continuous_nonneg_integral_zero {d : ℕ} (hd : 2 ≤ d)
    {f : Sphere d → ℝ} (hf : Continuous f) (hnn : ∀ y, 0 ≤ f y)
    (hint : ∫ y : Sphere d, f y ∂(σ d) = 0) :
    ∀ y : Sphere d, f y = 0 := by
  intro y0
  by_contra hne
  have hpos : 0 < f y0 := lt_of_le_of_ne (hnn y0) (Ne.symm hne)
  have hnhds : ∀ᶠ y in 𝓝 y0, f y0 / 2 < f y :=
    hf.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hpos))
  rw [Metric.eventually_nhds_iff] at hnhds
  rcases hnhds with ⟨ε, hεpos, hε⟩
  let s : Set (Sphere d) := {y : Sphere d | ‖y.1 - y0.1‖ < ε}
  have hs_meas : MeasurableSet s :=
    (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  have hcont_int : Integrable f (σ d) := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hle1 : ∫ y in s, (f y0 / 2) ∂(σ d) ≤ ∫ y in s, f y ∂(σ d) := by
    refine setIntegral_mono_on (integrableOn_const (by exact measure_ne_top _ _))
      hcont_int.integrableOn hs_meas fun y hy => (hε (by simpa [s, Subtype.dist_eq, dist_eq_norm] using hy)).le
  have hle2 : ∫ y in s, f y ∂(σ d) ≤ ∫ y : Sphere d, f y ∂(σ d) :=
    setIntegral_le_integral hcont_int (Eventually.of_forall hnn)
  rw [setIntegral_const, smul_eq_mul] at hle1
  have hspos : 0 < (σ d).real s :=
    ENNReal.toReal_pos (sigma_openCap_pos hd y0 hεpos).ne' (measure_ne_top _ _)
  have hprod : 0 < (σ d).real s * (f y0 / 2) := mul_pos hspos (half_pos hpos)
  linarith

lemma ae_inner_mem_Ioo {d : ℕ} (hd : 2 ≤ d) (z : Sphere d) :
    ∀ᵐ y ∂(σ d), inner ℝ y.1 z.1 ∈ Ioo (-1 : ℝ) 1 := by
  have hne : ∀ᵐ y ∂(σ d), y ≠ z ∧ y ≠ ⟨-z.1, by simp [Sphere]⟩ := by
    have h1 : ∀ᵐ y ∂(σ d), y ≠ z := by
      rw [ae_iff]
      simpa using sigma_singleton_eq_zero hd z
    have h2 : ∀ᵐ y ∂(σ d), y ≠ ⟨-z.1, by simp [Sphere]⟩ := by
      rw [ae_iff]
      simpa using sigma_singleton_eq_zero hd ⟨-z.1, by simp [Sphere]⟩
    exact h1.and h2
  filter_upwards [hne] with y ⟨h1, h2⟩
  have hle : |inner ℝ y.1 z.1| ≤ 1 := by
    have hcs := abs_real_inner_le_norm y.1 z.1
    rwa [norm_sphere_val y, norm_sphere_val z, mul_one] at hcs
  have hlt1 : inner ℝ y.1 z.1 < 1 := by
    rcases lt_or_eq_of_le (abs_le.mp hle).2 with h | h
    · exact h
    · exfalso
      have hsq : ‖y.1 - z.1‖ ^ 2 = 0 := by rw [norm_sub_sq_sphere y z, h]; ring
      exact h1 (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))))
  have hgt1 : -1 < inner ℝ y.1 z.1 := by
    rcases lt_or_eq_of_le (abs_le.mp hle).1 with h | h
    · exact h
    · exfalso
      have hsq : ‖y.1 - (-z.1)‖ ^ 2 = 0 := by
        rw [sub_neg_eq_add, norm_add_sq_real, norm_sphere_val y, norm_sphere_val z, ← h]
        ring
      exact h2 (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))))
  exact ⟨hgt1, hlt1⟩

lemma ae_dist_mem_Ioo {d : ℕ} (hd : 2 ≤ d) (z : Sphere d) :
    ∀ᵐ y ∂(σ d), ‖y.1 - z.1‖ ∈ Ioo (0 : ℝ) 2 := by
  filter_upwards [ae_inner_mem_Ioo hd z] with y hy
  have hsq : ‖y.1 - z.1‖ ^ 2 = 2 - 2 * inner ℝ y.1 z.1 := norm_sub_sq_sphere y z
  have hpos : 0 < ‖y.1 - z.1‖ := by
    have h0 : 0 < ‖y.1 - z.1‖ ^ 2 := by linarith [hy.2]
    exact lt_of_le_of_ne (norm_nonneg _) (fun heq => by rw [← heq] at h0; norm_num at h0)
  have hlt : ‖y.1 - z.1‖ < 2 := by
    nlinarith [hy.1, norm_nonneg (y.1 - z.1)]
  exact ⟨hpos, hlt⟩

lemma integral_zonal_inner_nonneg {d : ℕ} (hd : 2 ≤ d) (z : Sphere d)
    {g : ℝ → ℝ} (hg : Measurable g) (hnn : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ g u)
    (hint : IntegrableOn (fun u : ℝ => g u * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) (Ioo (-1) 1) volume) :
    Integrable (fun y : Sphere d => g (inner ℝ y.1 z.1)) (σ d) ∧
    ∫ y : Sphere d, g (inner ℝ y.1 z.1) ∂(σ d) =
      (capA d 2)⁻¹ * ∫ u in Ioo (-1 : ℝ) 1, g u * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) := by
  have hw_nn : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) := fun u hu =>
    Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
  have hprod_nn : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ g u * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) :=
    fun u hu => mul_nonneg (hnn u hu) (hw_nn u hu)
  have hlin := lintegral_zonal_inner hd z (fun u => ENNReal.ofReal (g u)) (ENNReal.measurable_ofReal.comp hg)
  have hrhs_eq : ∫⁻ u in Ioo (-1 : ℝ) 1, ENNReal.ofReal (g u) *
      ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) =
      ENNReal.ofReal (∫ u in Ioo (-1 : ℝ) 1, g u * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact hprod_nn u hu)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    rw [← ENNReal.ofReal_mul (hnn u hu)]
  rw [hrhs_eq, zonalNorm_eq_capA hd] at hlin
  have hae_nn : ∀ᵐ y ∂(σ d), 0 ≤ g (inner ℝ y.1 z.1) := by
    filter_upwards [ae_inner_mem_Ioo hd z] with y hy
    exact hnn _ hy
  have hmeas_y : Measurable (fun y : Sphere d => g (inner ℝ y.1 z.1)) :=
    hg.comp ((continuous_subtype_val.inner continuous_const).measurable)
  have hfin : ∫⁻ y : Sphere d, ENNReal.ofReal (g (inner ℝ y.1 z.1)) ∂(σ d) < ⊤ := by
    rw [hlin]
    refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (capA_two_pos hd))
  have hint_y : Integrable (fun y : Sphere d => g (inner ℝ y.1 z.1)) (σ d) := by
    refine ⟨hmeas_y.aestronglyMeasurable, ?_⟩
    have heq : ∫⁻ y : Sphere d, ‖g (inner ℝ y.1 z.1)‖ₑ ∂(σ d) =
        ∫⁻ y : Sphere d, ENNReal.ofReal (g (inner ℝ y.1 z.1)) ∂(σ d) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_nn] with y hy
      rw [Real.eNorm_eq_ofReal hy]
    rw [HasFiniteIntegral, heq]
    exact hfin
  refine ⟨hint_y, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hae_nn hmeas_y.aestronglyMeasurable, hlin,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (capA_two_pos hd).le,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo hprod_nn)]

lemma integral_zonal_inner {d : ℕ} (hd : 2 ≤ d) (z : Sphere d)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hint : IntegrableOn (fun u : ℝ => g u * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) (Ioo (-1) 1) volume) :
    Integrable (fun y : Sphere d => g (inner ℝ y.1 z.1)) (σ d) ∧
    ∫ y : Sphere d, g (inner ℝ y.1 z.1) ∂(σ d) =
      (capA d 2)⁻¹ * ∫ u in Ioo (-1 : ℝ) 1, g u * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) := by
  let gp : ℝ → ℝ := fun u => max (g u) 0
  let gn : ℝ → ℝ := fun u => max (-g u) 0
  have hgp_m : Measurable gp := hg.max measurable_const
  have hgn_m : Measurable gn := hg.neg.max measurable_const
  have hw_nn : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) := fun u hu =>
    Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
  have hgp_int : IntegrableOn (fun u : ℝ => gp u * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) (Ioo (-1) 1) volume := by
    refine hint.norm.mono' (hgp_m.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), abs_of_nonneg (hw_nn u hu),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn u hu)]
    refine mul_le_mul_of_nonneg_right ?_ (hw_nn u hu)
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hgn_int : IntegrableOn (fun u : ℝ => gn u * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) (Ioo (-1) 1) volume := by
    refine hint.norm.mono' (hgn_m.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), abs_of_nonneg (hw_nn u hu),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn u hu)]
    refine mul_le_mul_of_nonneg_right ?_ (hw_nn u hu)
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hp := integral_zonal_inner_nonneg hd z hgp_m (fun _ _ => le_max_right _ _) hgp_int
  have hn := integral_zonal_inner_nonneg hd z hgn_m (fun _ _ => le_max_right _ _) hgn_int
  have hsub : ∀ u : ℝ, g u = gp u - gn u := fun u => by
    dsimp [gp, gn]
    rcases le_total 0 (g u) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hsub_y : (fun y : Sphere d => g (inner ℝ y.1 z.1)) =
      (fun y : Sphere d => gp (inner ℝ y.1 z.1) - gn (inner ℝ y.1 z.1)) := by
    funext y; exact hsub _
  refine ⟨by rw [hsub_y]; exact hp.1.sub hn.1, ?_⟩
  rw [hsub_y, integral_sub hp.1 hn.1, hp.2, hn.2, ← mul_sub, ← integral_sub hgp_int hgn_int]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  rw [← sub_mul, ← hsub u]

/-! ### Exact Newton's Shell Theorem and Poisson Kernel Normalization -/

def poissonK (d : ℕ) (x y : E d) : ℝ :=
  (1 - ‖x‖ ^ 2) / ‖x - y‖ ^ (d + 1)

def shellJ (d : ℕ) (ρ : ℝ) : ℝ :=
  (capA d 2)⁻¹ * ∫ u in Ioo (-1 : ℝ) 1,
    (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) - 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)

def shellK (d : ℕ) (ρ : ℝ) : ℝ :=
  (capA d 2)⁻¹ * ∫ u in Ioo (-1 : ℝ) 1,
    (1 - ρ ^ 2) * (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) + 1) / 2) *
      (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)

private lemma denom_pos_of_lt_one {ρ u : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    0 < ρ ^ 2 - 2 * ρ * u + 1 := by
  have h1 : (1 - ρ) ^ 2 > 0 := sq_pos_of_pos (by linarith)
  have h2 : 0 ≤ 2 * ρ * (1 - u) := by nlinarith [hu.2]
  linarith [show ρ ^ 2 - 2 * ρ * u + 1 = (1 - ρ) ^ 2 + 2 * ρ * (1 - u) by ring]

lemma denom_ge_sq {ρ u : ℝ} (hρ0 : 0 ≤ ρ) (hu : u ≤ 1) :
    (1 - ρ) ^ 2 ≤ ρ ^ 2 - 2 * ρ * u + 1 := by
  have : 0 ≤ 2 * ρ * (1 - u) := by nlinarith
  linarith [show ρ ^ 2 - 2 * ρ * u + 1 = (1 - ρ) ^ 2 + 2 * ρ * (1 - u) by ring]

private lemma shellJ_integrable {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    IntegrableOn (fun u : ℝ => (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) - 1) / 2) *
      (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) (Ioo (-1) 1) volume := by
  have hcont : ContinuousOn (fun u : ℝ => (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) - 1) / 2) *
      (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) (Icc (-1) 1) := by
    refine ContinuousOn.mul ?_ ?_
    · intro u hu
      have hdpos : 0 < ρ ^ 2 - 2 * ρ * u + 1 := by
        have := denom_ge_sq hρ0 hu.2
        have : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
        linarith
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.comp (g := fun x : ℝ => x ^ (-((d : ℝ) - 1) / 2))
          (f := fun u : ℝ => ρ ^ 2 - 2 * ρ * u + 1)
          (Real.continuousAt_rpow_const _ _ (Or.inl hdpos.ne')) (by fun_prop))
    · intro u _
      have hge : 0 ≤ ((d : ℝ) - 2) / 2 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.comp (g := fun x : ℝ => x ^ (((d : ℝ) - 2) / 2))
          (f := fun u : ℝ => 1 - u ^ 2)
          (Real.continuousAt_rpow_const _ _ (Or.inr hge)) (by fun_prop))
  exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma shellK_integrable {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    IntegrableOn (fun u : ℝ => (1 - ρ ^ 2) * (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) + 1) / 2) *
      (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) (Ioo (-1) 1) volume := by
  have hcont : ContinuousOn (fun u : ℝ => (1 - ρ ^ 2) *
      (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) + 1) / 2) *
      (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) (Icc (-1) 1) := by
    refine ContinuousOn.mul (continuousOn_const.mul ?_) ?_
    · intro u hu
      have hdpos : 0 < ρ ^ 2 - 2 * ρ * u + 1 := by
        have := denom_ge_sq hρ0 hu.2
        have : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
        linarith
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.comp (g := fun x : ℝ => x ^ (-((d : ℝ) + 1) / 2))
          (f := fun u : ℝ => ρ ^ 2 - 2 * ρ * u + 1)
          (Real.continuousAt_rpow_const _ _ (Or.inl hdpos.ne')) (by fun_prop))
    · intro u _
      have hge : 0 ≤ ((d : ℝ) - 2) / 2 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.comp (g := fun x : ℝ => x ^ (((d : ℝ) - 2) / 2))
          (f := fun u : ℝ => 1 - u ^ 2)
          (Real.continuousAt_rpow_const _ _ (Or.inr hge)) (by fun_prop))
  exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Key 1D substitution identity: `shellK d ρ + shellJ d ρ = 2` for `0 ≤ ρ < 1`. -/
lemma shellK_add_shellJ {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shellK d ρ + shellJ d ρ = 2 := by
  let D : ℝ → ℝ := fun u => ρ ^ 2 - 2 * ρ * u + 1
  let v : ℝ → ℝ := fun u => (u - ρ) / Real.sqrt (D u)
  have hDpos_Icc : ∀ u ∈ Icc (-1 : ℝ) 1, 0 < D u := fun u hu => by
    have := denom_ge_sq hρ0 hu.2
    have : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
    dsimp [D]; linarith
  have hderiv : ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivWithinAt v ((1 - ρ * u) * (D u) ^ (-(3 : ℝ) / 2)) (Ioo (-1) 1) u := by
    intro u hu
    have hdpos : 0 < D u := hDpos_Icc u (Ioo_subset_Icc_self hu)
    have hsqpos : 0 < Real.sqrt (D u) := Real.sqrt_pos.mpr hdpos
    have hDder : HasDerivAt D (-2 * ρ) u := by
      have h1 : HasDerivAt (fun x : ℝ => ρ ^ 2 - 2 * ρ * x + 1) (0 - 2 * ρ * 1 + 0) u :=
        ((hasDerivAt_const u (ρ ^ 2)).sub ((hasDerivAt_id u).const_mul (2 * ρ))).add
          (hasDerivAt_const u 1)
      convert h1 using 1
      ring
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (D x)) (-2 * ρ / (2 * Real.sqrt (D u))) u :=
      hDder.sqrt hdpos.ne'
    have hnum : HasDerivAt (fun x : ℝ => x - ρ) 1 u := by
      simpa using (hasDerivAt_id u).sub_const ρ
    have hdiv : HasDerivAt v
        ((1 * Real.sqrt (D u) - (u - ρ) * (-2 * ρ / (2 * Real.sqrt (D u)))) / Real.sqrt (D u) ^ 2) u :=
      hnum.div hsqrt hsqpos.ne'
    refine (HasDerivAt.hasDerivWithinAt ?_)
    convert hdiv using 1
    have hsq : Real.sqrt (D u) ^ 2 = D u := Real.sq_sqrt hdpos.le
    have hrpow : (D u) ^ (-(3 : ℝ) / 2) = (D u)⁻¹ * (Real.sqrt (D u))⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -(1 : ℝ) + -(1 / 2 : ℝ) by norm_num,
        Real.rpow_add hdpos, Real.rpow_neg_one, Real.rpow_neg hdpos.le, ← Real.sqrt_eq_rpow]
    rw [hrpow, hsq]
    field_simp [hdpos.ne', hsqpos.ne']
    dsimp [D]
    nlinarith [hsq]
  have hcont_v : ContinuousOn v (Icc (-1) 1) := by
    refine (continuous_id.sub continuous_const).continuousOn.div ?_ (fun u hu =>
      (Real.sqrt_pos.mpr (hDpos_Icc u hu)).ne')
    exact Real.continuous_sqrt.comp_continuousOn (by fun_prop)
  have hmono : StrictMonoOn v (Icc (-1) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) hcont_v ?_
    intro u hu
    rw [interior_Icc] at hu
    have hdpos : 0 < D u := hDpos_Icc u (Ioo_subset_Icc_self hu)
    have hder := (hderiv u hu).hasDerivAt (Ioo_mem_nhds hu.1 hu.2)
    rw [hder.deriv]
    refine mul_pos ?_ (Real.rpow_pos_of_pos hdpos _)
    nlinarith [hu.1, hu.2]
  have hv_neg1 : v (-1) = -1 := by
    dsimp [v, D]
    have hsq : ρ ^ 2 - 2 * ρ * (-1) + 1 = (1 + ρ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith)]
    field_simp [show (1 + ρ : ℝ) ≠ 0 by linarith]
    ring
  have hv_pos1 : v 1 = 1 := by
    dsimp [v, D]
    have hsq : ρ ^ 2 - 2 * ρ * 1 + 1 = (1 - ρ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith)]
    field_simp [show (1 - ρ : ℝ) ≠ 0 by linarith]
  have himg : v '' Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext w
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      have h1 : v (-1) < v u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu1.le, hu2.le⟩ hu1
      have h2 : v u < v 1 := hmono ⟨hu1.le, hu2.le⟩ ⟨by norm_num, le_rfl⟩ hu2
      rw [hv_neg1] at h1; rw [hv_pos1] at h2
      exact ⟨h1, h2⟩
    · intro ⟨hw1, hw2⟩
      have hmem : w ∈ Ioo (v (-1)) (v 1) := by rw [hv_neg1, hv_pos1]; exact ⟨hw1, hw2⟩
      have hsub := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hcont_v hmem
      rcases hsub with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
    (hmono.injOn.mono Ioo_subset_Icc_self)
    (fun w => ENNReal.ofReal ((1 - w ^ 2) ^ (((d : ℝ) - 2) / 2)))
  rw [himg] at hsub
  have hlhs : ∫⁻ w in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - w ^ 2) ^ (((d : ℝ) - 2) / 2)) =
      ENNReal.ofReal (capA d 2) := by
    change zonalNorm d = ENNReal.ofReal (capA d 2)
    exact zonalNorm_eq_capA hd
  rw [hlhs] at hsub
  have hrhs_eq : ∫⁻ u in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal |(1 - ρ * u) * (D u) ^ (-(3 : ℝ) / 2)| *
        ENNReal.ofReal ((1 - (v u) ^ 2) ^ (((d : ℝ) - 2) / 2)) =
      ENNReal.ofReal (∫ u in Ioo (-1 : ℝ) 1,
        (1 - ρ * u) * (D u) ^ (-((d : ℝ) + 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) := by
    have hint_comb : IntegrableOn (fun u : ℝ =>
        (1 - ρ * u) * (D u) ^ (-((d : ℝ) + 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2))
        (Ioo (-1) 1) volume := by
      have hsum : IntegrableOn (fun u : ℝ => (1 / 2 : ℝ) *
          ((1 - ρ ^ 2) * (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) + 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) +
           (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) - 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)))
          (Ioo (-1) 1) volume :=
        ((shellK_integrable hd hρ0 hρ1).add (shellJ_integrable hd hρ0 hρ1)).const_mul (1 / 2 : ℝ)
      refine hsum.congr_fun (fun u hu => ?_) measurableSet_Ioo
      have hdpos : 0 < D u := hDpos_Icc u (Ioo_subset_Icc_self hu)
      have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hpow : (D u) ^ (-((d : ℝ) - 1) / 2) = (D u) * (D u) ^ (-((d : ℝ) + 1) / 2) := by
        rw [← Real.rpow_one_add' hdpos.le (by linarith)]
        congr 1; ring
      dsimp only
      change (1 / 2 : ℝ) * ((1 - ρ ^ 2) * (D u) ^ (-((d : ℝ) + 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) +
        (D u) ^ (-((d : ℝ) - 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) = _
      rw [hpow]
      dsimp [D]
      ring
    rw [ofReal_integral_eq_lintegral_ofReal hint_comb (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hdpos : 0 < D u := hDpos_Icc u (Ioo_subset_Icc_self hu)
      have h1ru : 0 < 1 - ρ * u := by nlinarith [hu.1, hu.2]
      exact mul_nonneg (mul_nonneg h1ru.le (Real.rpow_pos_of_pos hdpos _).le)
        (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hdpos : 0 < D u := hDpos_Icc u (Ioo_subset_Icc_self hu)
    have h1ru : 0 < 1 - ρ * u := by nlinarith [hu.1, hu.2]
    have hder_pos : 0 < (1 - ρ * u) * (D u) ^ (-(3 : ℝ) / 2) :=
      mul_pos h1ru (Real.rpow_pos_of_pos hdpos _)
    rw [abs_of_pos hder_pos, ← ENNReal.ofReal_mul hder_pos.le]
    congr 1
    have h1v : 1 - (v u) ^ 2 = (1 - u ^ 2) / D u := by
      dsimp [v]
      rw [div_pow, Real.sq_sqrt hdpos.le]
      field_simp [hdpos.ne']
      dsimp [D]
      ring
    rw [h1v, Real.div_rpow (by nlinarith [hu.1, hu.2]) hdpos.le,
      div_eq_mul_inv ((1 - u ^ 2) ^ _), ← Real.rpow_neg hdpos.le]
    have hmul : (D u) ^ (-(3 : ℝ) / 2) * (D u) ^ (-(((d : ℝ) - 2) / 2)) =
        (D u) ^ (-((d : ℝ) + 1) / 2) := by
      rw [← Real.rpow_add hdpos]
      congr 1; ring
    calc (1 - ρ * u) * (D u) ^ (-(3 : ℝ) / 2) *
          ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) * (D u) ^ (-(((d : ℝ) - 2) / 2)))
        = (1 - ρ * u) * ((D u) ^ (-(3 : ℝ) / 2) * (D u) ^ (-(((d : ℝ) - 2) / 2))) *
          (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) := by ring
      _ = (1 - ρ * u) * (D u) ^ (-((d : ℝ) + 1) / 2) *
          (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) := by rw [hmul]
  rw [hrhs_eq] at hsub
  have hreal_eq : capA d 2 = ∫ u in Ioo (-1 : ℝ) 1,
      (1 - ρ * u) * (D u) ^ (-((d : ℝ) + 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) := by
    have hnn_int : 0 ≤ ∫ u in Ioo (-1 : ℝ) 1,
        (1 - ρ * u) * (D u) ^ (-((d : ℝ) + 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) := by
      refine setIntegral_nonneg measurableSet_Ioo fun u hu => ?_
      have hdpos : 0 < D u := hDpos_Icc u (Ioo_subset_Icc_self hu)
      exact mul_nonneg (mul_nonneg (by nlinarith [hu.1, hu.2]) (Real.rpow_pos_of_pos hdpos _).le)
        (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)
    have hto := congrArg ENNReal.toReal hsub
    rwa [ENNReal.toReal_ofReal (capA_two_pos hd).le, ENNReal.toReal_ofReal hnn_int] at hto
  unfold shellK shellJ
  rw [← mul_add, ← integral_add (shellK_integrable hd hρ0 hρ1) (shellJ_integrable hd hρ0 hρ1)]
  have h2 : ∫ u in Ioo (-1 : ℝ) 1,
      ((1 - ρ ^ 2) * (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) + 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) +
       (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) - 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) =
      2 * capA d 2 := by
    rw [hreal_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hdpos : 0 < D u := hDpos_Icc u (Ioo_subset_Icc_self hu)
    have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hpow : (D u) ^ (-((d : ℝ) - 1) / 2) = (D u) * (D u) ^ (-((d : ℝ) + 1) / 2) := by
      rw [← Real.rpow_one_add' hdpos.le (by linarith)]
      congr 1; ring
    change (1 - ρ ^ 2) * (D u) ^ (-((d : ℝ) + 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) +
      (D u) ^ (-((d : ℝ) - 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) =
      2 * ((1 - ρ * u) * (D u) ^ (-((d : ℝ) + 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2))
    rw [hpow]
    dsimp [D]
    ring
  rw [h2, ← mul_assoc, mul_comm (capA d 2)⁻¹ 2, mul_assoc, inv_mul_cancel₀ (capA_two_pos hd).ne', mul_one]

/-- ODE for `shellJ`: `2 * ρ * J'(ρ) + (d - 1) * J(ρ) = (d - 1) * K(ρ)`. -/
lemma hasDerivAt_shellJ {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (shellJ d) (((d : ℝ) - 1) * (shellK d ρ - shellJ d ρ) / (2 * ρ)) ρ := by
  let ε : ℝ := min (ρ / 2) ((1 - ρ) / 2)
  have hεpos : 0 < ε := lt_min (half_pos hρ0) (half_pos (by linarith))
  let F : ℝ → ℝ → ℝ := fun r u =>
    (r ^ 2 - 2 * r * u + 1) ^ (-((d : ℝ) - 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)
  let F' : ℝ → ℝ → ℝ := fun r u =>
    -((d : ℝ) - 1) * (r - u) * (r ^ 2 - 2 * r * u + 1) ^ (-((d : ℝ) + 1) / 2) *
      (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)
  have hball_bounds : ∀ r ∈ Metric.ball ρ ε, 0 < r ∧ r ≤ (1 + ρ) / 2 := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    have h1 : ε ≤ ρ / 2 := min_le_left _ _
    have h2 : ε ≤ (1 - ρ) / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  let δ : ℝ := (1 - ρ) / 2
  have hδpos : 0 < δ := half_pos (by linarith)
  let B : ℝ := ((d : ℝ) - 1) * 2 * (δ ^ 2) ^ (-((d : ℝ) + 1) / 2)
  have hF_meas : ∀ᶠ r in 𝓝 ρ, AEStronglyMeasurable (F r) (volume.restrict (Ioo (-1) 1)) := by
    refine Eventually.of_forall fun r => ?_
    exact (Measurable.aestronglyMeasurable (by fun_prop))
  have hF_int : Integrable (F ρ) (volume.restrict (Ioo (-1) 1)) :=
    shellJ_integrable hd hρ0.le hρ1
  have hF'_meas : AEStronglyMeasurable (F' ρ) (volume.restrict (Ioo (-1) 1)) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hbound : ∀ᵐ u ∂(volume.restrict (Ioo (-1) 1)), ∀ r ∈ Metric.ball ρ ε, ‖F' r u‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu r hr
    obtain ⟨hr0, hr1⟩ := hball_bounds r hr
    have hDge : δ ^ 2 ≤ r ^ 2 - 2 * r * u + 1 := by
      have h1 := denom_ge_sq hr0.le hu.2.le
      have h2 : δ ≤ 1 - r := by dsimp [δ]; linarith
      exact le_trans (sq_le_sq' (by linarith) h2) h1
    have hDpos : 0 < r ^ 2 - 2 * r * u + 1 := lt_of_lt_of_le (sq_pos_of_pos hδpos) hDge
    have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hpow_le : (r ^ 2 - 2 * r * u + 1) ^ (-((d : ℝ) + 1) / 2) ≤
        (δ ^ 2) ^ (-((d : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδpos) hDge (by linarith)
    have hw_le : (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
      Real.rpow_le_one (by nlinarith [hu.1, hu.2]) (by nlinarith [sq_nonneg u]) (by linarith)
    have hru_le : |r - u| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
    rw [Real.norm_eq_abs]
    dsimp [F', B]
    rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by linarith),
      abs_of_pos (Real.rpow_pos_of_pos hDpos _),
      abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)]
    calc ((d : ℝ) - 1) * |r - u| * (r ^ 2 - 2 * r * u + 1) ^ (-((d : ℝ) + 1) / 2) *
          (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)
        ≤ ((d : ℝ) - 1) * 2 * (δ ^ 2) ^ (-((d : ℝ) + 1) / 2) * 1 := by
          refine mul_le_mul ?_ hw_le (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _) (by
            have : 0 ≤ (d : ℝ) - 1 := by linarith
            positivity)
          refine mul_le_mul (mul_le_mul_of_nonneg_left hru_le (by linarith))
            hpow_le (Real.rpow_pos_of_pos hDpos _).le (by
              have : 0 ≤ (d : ℝ) - 1 := by linarith
              positivity)
      _ = ((d : ℝ) - 1) * 2 * (δ ^ 2) ^ (-((d : ℝ) + 1) / 2) := mul_one _
  have hbound_int : Integrable (fun _ : ℝ => B) (volume.restrict (Ioo (-1) 1)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hdiff : ∀ᵐ u ∂(volume.restrict (Ioo (-1) 1)), ∀ r ∈ Metric.ball ρ ε,
      HasDerivAt (F · u) (F' r u) r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu r hr
    obtain ⟨hr0, hr1⟩ := hball_bounds r hr
    have hDpos : 0 < r ^ 2 - 2 * r * u + 1 := denom_pos_of_lt_one hr0.le (by linarith) hu
    have hbase : HasDerivAt (fun x : ℝ => x ^ 2 - 2 * x * u + 1) (2 * (r - u)) r := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - 2 * x * u + 1) (2 * r ^ (2 - 1) - 2 * 1 * u + 0) r :=
        (((hasDerivAt_pow 2 r).sub (((hasDerivAt_id r).const_mul 2).mul_const u)).add
          (hasDerivAt_const r 1))
      convert h1 using 1
      ring
    have hrpow := (hbase.rpow_const (Or.inl hDpos.ne') (p := -((d : ℝ) - 1) / 2)).mul_const
      ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2))
    convert hrpow using 1
    dsimp [F']
    have hexp : -((d : ℝ) - 1) / 2 - 1 = -((d : ℝ) + 1) / 2 := by ring
    rw [hexp]
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ρ hεpos)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  have hscaled : HasDerivAt (shellJ d) ((capA d 2)⁻¹ * ∫ u in Ioo (-1 : ℝ) 1, F' ρ u) ρ :=
    hmain.const_mul (capA d 2)⁻¹
  convert hscaled using 1
  have hident : ∫ u in Ioo (-1 : ℝ) 1, F' ρ u =
      (((d : ℝ) - 1) / (2 * ρ)) *
        ((∫ u in Ioo (-1 : ℝ) 1, (1 - ρ ^ 2) * (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) + 1) / 2) *
          (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) -
         (∫ u in Ioo (-1 : ℝ) 1, (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) - 1) / 2) *
          (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2))) := by
    rw [← integral_sub (shellK_integrable hd hρ0.le hρ1) (shellJ_integrable hd hρ0.le hρ1),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hDpos : 0 < ρ ^ 2 - 2 * ρ * u + 1 := denom_pos_of_lt_one hρ0.le hρ1 hu
    have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hpow : (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) - 1) / 2) =
        (ρ ^ 2 - 2 * ρ * u + 1) * (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) + 1) / 2) := by
      rw [← Real.rpow_one_add' hDpos.le (by linarith)]
      congr 1; ring
    dsimp [F']
    rw [hpow]
    field_simp [hρ0.ne']
    ring
  rw [hident]
  unfold shellK shellJ
  ring

theorem shellJ_eq_one {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shellJ d ρ = 1 := by
  by_cases h0 : ρ = 0
  · subst h0
    unfold shellJ
    have heq : ∫ u in Ioo (-1 : ℝ) 1,
        ((0 : ℝ) ^ 2 - 2 * 0 * u + 1) ^ (-((d : ℝ) - 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) =
        capA d 2 := by
      have hz := zonalNorm_eq_capA hd
      have hlin : ∫⁻ u in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) =
          ENNReal.ofReal (capA d 2) := hz
      have hint : IntegrableOn (fun u : ℝ => (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) (Ioo (-1) 1) volume := by
        simpa using shellJ_integrable hd le_rfl zero_lt_one
      rw [← ofReal_integral_eq_lintegral_ofReal hint (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)] at hlin
      have hnn : 0 ≤ ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) :=
        setIntegral_nonneg measurableSet_Ioo fun u hu => Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
      have hto := congrArg ENNReal.toReal hlin
      rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal (capA_two_pos hd).le] at hto
      simpa using hto
    rw [heq, inv_mul_cancel₀ (capA_two_pos hd).ne']
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm h0)
    let g : ℝ → ℝ := fun r => r ^ (d - 1) * (shellJ d r - 1)
    have hg_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 r := by
      intro r hr
      have hJ := hasDerivAt_shellJ hd hr.1 hr.2
      have hK := shellK_add_shellJ hd hr.1.le hr.2
      have hprod := (hasDerivAt_pow (d - 1) r).mul (hJ.sub_const 1)
      convert hprod using 1
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; norm_num
      have hpow : r ^ (d - 1) = r * r ^ (d - 1 - 1) := by
        rw [← pow_succ', show d - 1 - 1 + 1 = d - 1 by omega]
      rw [hd1, hpow]
      have hKJ : shellK d r - shellJ d r = 2 - 2 * shellJ d r := by linarith
      rw [hKJ]
      field_simp [hr.1.ne']
      ring
    have hg_const : ∀ r ∈ Ioo (0 : ℝ) 1, g r = g ρ := by
      intro r hr
      exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
        (fun x hx => (hg_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hg_deriv x hx).deriv) hr ⟨hρpos, hρ1⟩
    have hJ_bdd : ∀ r ∈ Ioo (0 : ℝ) (1 / 2), |shellJ d r| ≤ (capA d 2)⁻¹ * (2 * (1 / 4 : ℝ) ^ (-((d : ℝ) - 1) / 2)) := by
      intro r hr
      have hDge : ∀ u ∈ Ioo (-1 : ℝ) 1, (1 / 4 : ℝ) ≤ r ^ 2 - 2 * r * u + 1 := fun u hu => by
        have := denom_ge_sq hr.1.le hu.2.le
        nlinarith [hr.2]
      unfold shellJ
      rw [abs_mul, abs_of_pos (inv_pos.mpr (capA_two_pos hd))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (capA_two_pos hd).le)
      have hnorm := norm_integral_le_integral_norm
        (f := fun u : ℝ => (r ^ 2 - 2 * r * u + 1) ^ (-((d : ℝ) - 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2))
        (μ := volume.restrict (Ioo (-1) 1))
      refine le_trans hnorm ?_
      have hle : ∫ u in Ioo (-1 : ℝ) 1,
          ‖(r ^ 2 - 2 * r * u + 1) ^ (-((d : ℝ) - 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)‖ ≤
          ∫ _ in Ioo (-1 : ℝ) 1, (1 / 4 : ℝ) ^ (-((d : ℝ) - 1) / 2) := by
        refine setIntegral_mono_on (shellJ_integrable hd hr.1.le (by linarith [hr.2])).norm
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo fun u hu => ?_
        have hdpos : 0 < r ^ 2 - 2 * r * u + 1 := lt_of_lt_of_le (by norm_num) (hDge u hu)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hdpos _),
          abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)]
        have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
        calc (r ^ 2 - 2 * r * u + 1) ^ (-((d : ℝ) - 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)
            ≤ (1 / 4 : ℝ) ^ (-((d : ℝ) - 1) / 2) * 1 := by
              refine mul_le_mul
                (Real.rpow_le_rpow_of_nonpos (by norm_num) (hDge u hu) (by linarith))
                (Real.rpow_le_one (by nlinarith [hu.1, hu.2]) (by nlinarith [sq_nonneg u]) (by linarith))
                (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)
                (Real.rpow_pos_of_pos (by norm_num) _).le
          _ = (1 / 4 : ℝ) ^ (-((d : ℝ) - 1) / 2) := mul_one _
      refine le_trans hle ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hg_zero : g ρ = 0 := by
      by_contra hne
      let M : ℝ := (capA d 2)⁻¹ * (2 * (1 / 4 : ℝ) ^ (-((d : ℝ) - 1) / 2)) + 1
      have hMpos : 0 < M := by
        have := capA_two_pos hd
        positivity
      let r : ℝ := min (1 / 4) (|g ρ| / (2 * M))
      have hrpos : 0 < r := lt_min (by norm_num) (div_pos (abs_pos.mpr hne) (by positivity))
      have hr12 : r < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have heq := hg_const r ⟨hrpos, by linarith⟩
      have hJr : |shellJ d r - 1| ≤ M := by
        calc |shellJ d r - 1| ≤ |shellJ d r| + 1 := abs_sub _ _
          _ ≤ M := by linarith [hJ_bdd r ⟨hrpos, hr12⟩]
      have hpow_le : r ^ (d - 1) ≤ r := by
        have h1 : r ^ (d - 1) = r * r ^ (d - 2) := by
          rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
        rw [h1]
        exact mul_le_of_le_one_right hrpos.le (pow_le_one₀ hrpos.le (by linarith))
      have hcontra : |g ρ| ≤ r * M := by
        rw [← heq]
        dsimp [g]
        rw [abs_mul, abs_of_pos (pow_pos hrpos _)]
        exact mul_le_mul hpow_le hJr (abs_nonneg _) hrpos.le
      have hrle : r * M ≤ |g ρ| / 2 := by
        have := min_le_right (1 / 4 : ℝ) (|g ρ| / (2 * M))
        have := mul_le_mul_of_nonneg_right this hMpos.le
        have hsimp : |g ρ| / (2 * M) * M = |g ρ| / 2 := by field_simp [hMpos.ne']
        linarith
      linarith [abs_pos.mpr hne]
    dsimp [g] at hg_zero
    have hpow_ne : ρ ^ (d - 1) ≠ 0 := pow_ne_zero _ hρpos.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hg_zero).resolve_left hpow_ne)

theorem shellK_eq_one {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shellK d ρ = 1 := by
  linarith [shellK_add_shellJ hd hρ0 hρ1, shellJ_eq_one hd hρ0 hρ1]

/-- Poisson kernel integrates to `1` on `S^d` for every `x` in the open unit ball. -/
theorem poisson_integral_eq_one {d : ℕ} (hd : 2 ≤ d) {x : E d} (hx : ‖x‖ < 1) :
    ∫ y : Sphere d, poissonK d x y.1 ∂(σ d) = 1 := by
  by_cases hx0 : x = 0
  · subst hx0
    have h1 : ∀ y : Sphere d, poissonK d 0 y.1 = 1 := fun y => by
      simp [poissonK, norm_sphere_val y]
    simp [h1]
  · let ρ : ℝ := ‖x‖
    have hρpos : 0 < ρ := norm_pos_iff.mpr hx0
    let z : Sphere d := ⟨ρ⁻¹ • x, by
      simp only [Sphere, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hρpos]
      exact inv_mul_cancel₀ hρpos.ne'⟩
    have hxz : x = ρ • z.1 := by
      dsimp [z]
      rw [smul_smul, mul_inv_cancel₀ hρpos.ne', one_smul]
    have hrew : ∀ y : Sphere d, poissonK d x y.1 =
        (1 - ρ ^ 2) * (ρ ^ 2 - 2 * ρ * inner ℝ y.1 z.1 + 1) ^ (-((d : ℝ) + 1) / 2) := by
      intro y
      unfold poissonK
      have hsq : ‖x - y.1‖ ^ 2 = ρ ^ 2 - 2 * ρ * inner ℝ y.1 z.1 + 1 := by
        rw [norm_sub_sq_real, norm_sphere_val y, hxz, norm_smul, Real.norm_eq_abs,
          abs_of_pos hρpos, norm_sphere_val z, mul_one, inner_smul_left, real_inner_comm z.1 y.1]
        simp only [conj_trivial]
        ring
      have hpos : 0 < ‖x - y.1‖ := by
        have : 1 - ‖x‖ ≤ ‖x - y.1‖ := by
          have := norm_sub_norm_le y.1 x
          rw [norm_sphere_val y, norm_sub_rev] at this
          linarith
        linarith
      rw [← Real.rpow_natCast ‖x - y.1‖ (d + 1), ← Real.sqrt_sq hpos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (sq_nonneg _), hsq, div_eq_mul_inv,
        ← Real.rpow_neg (by rw [← hsq]; positivity)]
      congr 2
      push_cast
      ring
    simp_rw [hrew]
    have hzon := integral_zonal_inner hd z
      (g := fun u : ℝ => (1 - ρ ^ 2) * (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) + 1) / 2))
      (by fun_prop) (shellK_integrable hd hρpos.le hx)
    rw [hzon.2]
    exact shellK_eq_one hd hρpos.le hx

/-- Newton's inner shell theorem: for all `‖x‖ ≤ 1`, `∫_{S^d} ‖x - y‖^{-(d-1)} dσ(y) = 1`. -/
theorem newton_shell_inner {d : ℕ} (hd : 2 ≤ d) {x : E d} (hx : ‖x‖ ≤ 1) :
    Integrable (fun y : Sphere d => ‖x - y.1‖ ^ (-((d : ℝ) - 1))) (σ d) ∧
    ∫ y : Sphere d, ‖x - y.1‖ ^ (-((d : ℝ) - 1)) ∂(σ d) = 1 := by
  by_cases hx0 : x = 0
  · subst hx0
    have h1 : ∀ y : Sphere d, ‖(0 : E d) - y.1‖ ^ (-((d : ℝ) - 1)) = 1 := fun y => by
      simp [norm_sphere_val y]
    simp_rw [h1]
    exact ⟨integrable_const 1, by simp⟩
  · let ρ : ℝ := ‖x‖
    have hρpos : 0 < ρ := norm_pos_iff.mpr hx0
    let z : Sphere d := ⟨ρ⁻¹ • x, by
      simp only [Sphere, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hρpos]
      exact inv_mul_cancel₀ hρpos.ne'⟩
    have hxz : x = ρ • z.1 := by
      dsimp [z]
      rw [smul_smul, mul_inv_cancel₀ hρpos.ne', one_smul]
    have hrew : ∀ᵐ y ∂(σ d), ‖x - y.1‖ ^ (-((d : ℝ) - 1)) =
        (ρ ^ 2 - 2 * ρ * inner ℝ y.1 z.1 + 1) ^ (-((d : ℝ) - 1) / 2) := by
      filter_upwards [ae_inner_mem_Ioo hd z] with y hy
      have hsq : ‖x - y.1‖ ^ 2 = ρ ^ 2 - 2 * ρ * inner ℝ y.1 z.1 + 1 := by
        rw [norm_sub_sq_real, norm_sphere_val y, hxz, norm_smul, Real.norm_eq_abs,
          abs_of_pos hρpos, norm_sphere_val z, mul_one, inner_smul_left, real_inner_comm z.1 y.1]
        simp only [conj_trivial]
        ring
      have hpos : 0 < ‖x - y.1‖ := by
        have hsqpos : 0 < ρ ^ 2 - 2 * ρ * inner ℝ y.1 z.1 + 1 := by
          have : ρ ^ 2 - 2 * ρ * inner ℝ y.1 z.1 + 1 = (1 - ρ) ^ 2 + 2 * ρ * (1 - inner ℝ y.1 z.1) := by ring
          nlinarith [sq_nonneg (1 - ρ), hy.2]
        have : 0 < ‖x - y.1‖ ^ 2 := by linarith
        exact lt_of_le_of_ne (norm_nonneg _) (fun heq => by rw [← heq] at this; norm_num at this)
      rw [← Real.sqrt_sq hpos.le, hsq, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by rw [← hsq]; positivity)]
      congr 1
      ring
    rcases lt_or_eq_of_le hx with hlt | heq
    · have hzon := integral_zonal_inner hd z
        (g := fun u : ℝ => (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) - 1) / 2))
        (by fun_prop) (shellJ_integrable hd hρpos.le hlt)
      refine ⟨hzon.1.congr (hrew.mono fun _ h => h.symm), ?_⟩
      rw [integral_congr_ae hrew, hzon.2]
      exact shellJ_eq_one hd hρpos.le hlt
    · -- Case `‖x‖ = 1`: dominate `ρ → 1⁻` on `Ioo (-1) 1` by `(1 - u)^(-1/2) * 2^((d-2)/2)`!
      have hbound_int : IntegrableOn (fun u : ℝ => (1 - u) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (((d : ℝ) - 2) / 2))
          (Ioo (-1) 1) volume := by
        have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 2 :=
          intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
        have h2 : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-(1 / 2 : ℝ))) volume (-1) 1 := by
          have h := (h1.comp_sub_left 1).symm
          convert h using 1 <;> norm_num
        have hsub : IntegrableOn (fun u : ℝ => (1 - u) ^ (-(1 / 2 : ℝ))) (Ioo (-1) 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp h2
        exact hsub.mul_const _
      have hdom : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ u ∈ Ioo (-1 : ℝ) 1,
          0 ≤ (r ^ 2 - 2 * r * u + 1) ^ (-((d : ℝ) - 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) ∧
          (r ^ 2 - 2 * r * u + 1) ^ (-((d : ℝ) - 1) / 2) * (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2) ≤
            (1 - u) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (((d : ℝ) - 2) / 2) := by
        intro r hr u hu
        have h1u : 0 < 1 - u := by linarith [hu.2]
        have h1pu : 0 < 1 + u := by linarith [hu.1]
        have hDge : 1 - u ≤ r ^ 2 - 2 * r * u + 1 := by
          have : r ^ 2 - 2 * r * u + 1 = (1 - r) ^ 2 + 2 * r * (1 - u) := by ring
          nlinarith [sq_nonneg (1 - r), hr.1]
        have hDpos : 0 < r ^ 2 - 2 * r * u + 1 := lt_of_lt_of_le h1u hDge
        refine ⟨mul_nonneg (Real.rpow_pos_of_pos hDpos _).le
          (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _), ?_⟩
        have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
        have hpow1 : (r ^ 2 - 2 * r * u + 1) ^ (-((d : ℝ) - 1) / 2) ≤
            (1 - u) ^ (-((d : ℝ) - 1) / 2) :=
          Real.rpow_le_rpow_of_nonpos h1u hDge (by linarith)
        have hfac : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
        rw [hfac, Real.mul_rpow h1u.le h1pu.le]
        have hpow2 : (1 + u) ^ (((d : ℝ) - 2) / 2) ≤ (2 : ℝ) ^ (((d : ℝ) - 2) / 2) :=
          Real.rpow_le_rpow h1pu.le (by linarith [hu.2]) (by linarith)
        calc (r ^ 2 - 2 * r * u + 1) ^ (-((d : ℝ) - 1) / 2) *
              ((1 - u) ^ (((d : ℝ) - 2) / 2) * (1 + u) ^ (((d : ℝ) - 2) / 2))
            ≤ (1 - u) ^ (-((d : ℝ) - 1) / 2) *
              ((1 - u) ^ (((d : ℝ) - 2) / 2) * (2 : ℝ) ^ (((d : ℝ) - 2) / 2)) := by
              refine mul_le_mul hpow1
                (mul_le_mul_of_nonneg_left hpow2 (Real.rpow_nonneg h1u.le _))
                (by positivity) (Real.rpow_pos_of_pos h1u _).le
          _ = ((1 - u) ^ (-((d : ℝ) - 1) / 2) * (1 - u) ^ (((d : ℝ) - 2) / 2)) *
              (2 : ℝ) ^ (((d : ℝ) - 2) / 2) := by ring
          _ = (1 - u) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (((d : ℝ) - 2) / 2) := by
              rw [← Real.rpow_add h1u]
              congr 2; ring
      have h1int : IntegrableOn (fun u : ℝ => (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) - 1) / 2) *
          (1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)) (Ioo (-1) 1) volume := by
        refine hbound_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have h := hdom ρ ⟨by linarith [heq], heq.le⟩ u hu
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]
        exact h.2
      have hzon := integral_zonal_inner hd z
        (g := fun u : ℝ => (ρ ^ 2 - 2 * ρ * u + 1) ^ (-((d : ℝ) - 1) / 2))
        (by fun_prop) h1int
      refine ⟨hzon.1.congr (hrew.mono fun _ h => h.symm), ?_⟩
      rw [integral_congr_ae hrew, hzon.2]
      have htend : Tendsto (fun n : ℕ => shellJ d (1 - (1 / 2 : ℝ) / ((n : ℝ) + 1))) atTop
          (nhds (shellJ d 1)) := by
        unfold shellJ
        refine Tendsto.const_mul _ ?_
        refine tendsto_integral_of_dominated_convergence
          (fun u => (1 - u) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (((d : ℝ) - 2) / 2))
          (fun _ => Measurable.aestronglyMeasurable (by fun_prop)) hbound_int ?_ ?_
        · intro n
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hr12 : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
            have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
            have : (1 / 2 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 := div_le_self (by norm_num) hn
            linarith
          have hr1 : 1 - (1 / 2 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
            have : 0 < (1 / 2 : ℝ) / ((n : ℝ) + 1) := by positivity
            linarith
          have h := hdom _ ⟨hr12, hr1⟩ u hu
          rw [Real.norm_eq_abs, abs_of_nonneg h.1]
          exact h.2
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hSeq : Tendsto (fun n : ℕ => (1 : ℝ) - (1 / 2 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
            have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.sub h0
          have hDlim : Tendsto (fun n : ℕ =>
              (1 - (1 / 2 : ℝ) / ((n : ℝ) + 1)) ^ 2 - 2 * (1 - (1 / 2 : ℝ) / ((n : ℝ) + 1)) * u + 1)
              atTop (nhds ((1 : ℝ) ^ 2 - 2 * 1 * u + 1)) :=
            ((hSeq.pow 2).sub ((hSeq.const_mul 2).mul_const u)).add tendsto_const_nhds
          have hDpos1 : (1 : ℝ) ^ 2 - 2 * 1 * u + 1 ≠ 0 := by linarith [hu.2]
          exact ((hDlim.rpow_const (Or.inl hDpos1)).mul_const _)
      have hconst1 : ∀ n : ℕ, shellJ d (1 - (1 / 2 : ℝ) / ((n : ℝ) + 1)) = 1 := fun n => by
        refine shellJ_eq_one hd ?_ ?_
        · have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          have : (1 / 2 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 := div_le_self (by norm_num) hn
          linarith
        · have : 0 < (1 / 2 : ℝ) / ((n : ℝ) + 1) := by positivity
          linarith
      simp_rw [hconst1] at htend
      have h1 : shellJ d 1 = 1 := tendsto_nhds_unique htend tendsto_const_nhds
      have : ρ = 1 := heq
      rw [this]
      exact h1

/-- Newton's outer shell theorem: for `1 ≤ ‖x‖`, `∫_{S^d} ‖x - y‖^{-(d-1)} dσ(y) = ‖x‖^{-(d-1)}`. -/
theorem newton_shell_outer {d : ℕ} (hd : 2 ≤ d) {x : E d} (hx : 1 ≤ ‖x‖) :
    Integrable (fun y : Sphere d => ‖x - y.1‖ ^ (-((d : ℝ) - 1))) (σ d) ∧
    ∫ y : Sphere d, ‖x - y.1‖ ^ (-((d : ℝ) - 1)) ∂(σ d) = ‖x‖ ^ (-((d : ℝ) - 1)) := by
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  let x' : E d := (‖x‖ ^ 2)⁻¹ • x
  have hx'_norm : ‖x'‖ ≤ 1 := by
    dsimp [x']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hxpos))]
    have h1 : (‖x‖ ^ 2)⁻¹ * ‖x‖ = ‖x‖⁻¹ := by field_simp [hxpos.ne']
    rw [h1]
    exact inv_le_one_of_one_le₀ hx
  have hdist : ∀ y : Sphere d, ‖x - y.1‖ = ‖x‖ * ‖x' - y.1‖ := by
    intro y
    have hsq : ‖x - y.1‖ ^ 2 = (‖x‖ * ‖x' - y.1‖) ^ 2 := by
      rw [mul_pow, norm_sub_sq_real, norm_sub_sq_real, norm_sphere_val y]
      dsimp [x']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hxpos)),
        inner_smul_left]
      simp only [conj_trivial]
      field_simp [hxpos.ne']
      ring
    have h1 : 0 ≤ ‖x - y.1‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ * ‖x' - y.1‖ := mul_nonneg hxpos.le (norm_nonneg _)
    nlinarith
  have hrew : ∀ y : Sphere d, ‖x - y.1‖ ^ (-((d : ℝ) - 1)) =
      ‖x‖ ^ (-((d : ℝ) - 1)) * ‖x' - y.1‖ ^ (-((d : ℝ) - 1)) := fun y => by
    rw [hdist y, Real.mul_rpow hxpos.le (norm_nonneg _)]
  simp_rw [hrew]
  have hin := newton_shell_inner hd hx'_norm
  refine ⟨hin.1.const_mul _, ?_⟩
  rw [integral_const_mul, hin.2, mul_one]

/-- Exact Newton shell average on any sphere `S(c, R)` in `E d`. -/
theorem newton_shell_sphere {d : ℕ} (hd : 2 ≤ d) (c z : E d) {R : ℝ} (hR : 0 < R) :
    Integrable (fun y : Sphere d => ‖(c + R • y.1) - z‖ ^ (-((d : ℝ) - 1))) (σ d) ∧
    ∫ y : Sphere d, ‖(c + R • y.1) - z‖ ^ (-((d : ℝ) - 1)) ∂(σ d) =
      (max R ‖c - z‖) ^ (-((d : ℝ) - 1)) := by
  let w : E d := R⁻¹ • (z - c)
  have hrew : ∀ y : Sphere d, ‖(c + R • y.1) - z‖ ^ (-((d : ℝ) - 1)) =
      R ^ (-((d : ℝ) - 1)) * ‖w - y.1‖ ^ (-((d : ℝ) - 1)) := fun y => by
    have hvec : (c + R • y.1) - z = -(R • (w - y.1)) := by
      dsimp [w]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      abel
    rw [hvec, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      Real.mul_rpow hR.le (norm_nonneg _)]
  simp_rw [hrew]
  have hwnorm : ‖w‖ = ‖c - z‖ / R := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), norm_sub_rev, div_eq_inv_mul]
  by_cases hle : ‖c - z‖ ≤ R
  · have hw1 : ‖w‖ ≤ 1 := by rw [hwnorm]; exact (div_le_one hR).mpr hle
    have hin := newton_shell_inner hd hw1
    refine ⟨hin.1.const_mul _, ?_⟩
    rw [integral_const_mul, hin.2, mul_one, max_eq_left hle]
  · have hlt : R < ‖c - z‖ := lt_of_not_ge hle
    have hw1 : 1 ≤ ‖w‖ := by rw [hwnorm]; exact (one_le_div hR).mpr hlt.le
    have hout := newton_shell_outer hd hw1
    refine ⟨hout.1.const_mul _, ?_⟩
    rw [integral_const_mul, hout.2, hwnorm, max_eq_right hlt.le,
      Real.div_rpow (norm_nonneg _) hR.le, div_eq_mul_inv, ← Real.rpow_neg hR.le,
      ← mul_assoc, mul_comm (R ^ (-((d : ℝ) - 1))) _, mul_assoc,
      ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, mul_one]


end Conjectures.EdgePublic.GeoNewtonianCapEndpoint

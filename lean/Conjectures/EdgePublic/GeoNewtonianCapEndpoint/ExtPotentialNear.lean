import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv (exists_smooth_step)
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotential

/-! ### Section 1: Public Definitions, Box Geometry, and Grid-Layer Decomposition -/

def extBox (d : ℕ) (z0 : Ed d) (W : ℝ) : Set (Ed d) :=
  {u : Ed d | ∀ i : Fin d, z0.ofLp i ≤ u.ofLp i ∧ u.ofLp i < z0.ofLp i + W}

def eaMicroSph (d N : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (S : Set (Ed d)) :
    Set (Sphere d) :=
  (Subtype.val : Sphere d → E d) ⁻¹'
    (eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' S))

def extPotSph (d N : ℕ) (x : Fin N → Sphere d) (D_sph : Set (Sphere d)) (y : E d) : ℝ :=
  letI := Classical.decPred (fun j : Fin N => x j ∈ D_sph)
  (∑ j ∈ Finset.univ.filter (fun j => x j ∉ D_sph),
      (R_scale d N * ‖y - (x j).1‖) ^ (-((d : ℝ) - 1))) -
    (N : ℝ) * ∫ ζ in D_sphᶜ, (R_scale d N * ‖y - ζ.1‖) ^ (-((d : ℝ) - 1)) ∂(σ d)

def extPot (d N : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (x : Fin N → Sphere d)
    (S : Set (Ed d)) (u : Ed d) : ℝ :=
  extPotSph d N x (eaMicroSph d N hd U S) (eaUnit d hd U ((R_scale d N)⁻¹ • u))

lemma scaled_set_props {d : ℕ} {R : ℝ} (hR : 0 < R) {S : Set (Ed d)}
    (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (R / 2)) :
    let S' := (fun u : Ed d => R⁻¹ • u) '' S
    S' = (fun v : Ed d => R • v) ⁻¹' S ∧ MeasurableSet S' ∧ S' ⊆ Metric.ball 0 (1 / 2) := by
  intro S'
  have hEq : S' = (fun v : Ed d => R • v) ⁻¹' S := by
    ext v; simp only [S', mem_image, mem_preimage]
    exact ⟨fun ⟨u, hu, h⟩ => h ▸ by rwa [smul_inv_smul₀ hR.ne'], fun hv => ⟨R • v, hv, inv_smul_smul₀ hR.ne' v⟩⟩
  refine ⟨hEq, hEq ▸ hSm.preimage (continuous_const_smul R).measurable, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu' : ‖u‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hS hu
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  calc R⁻¹ * ‖u‖ < R⁻¹ * (R / 2) := mul_lt_mul_of_pos_left hu' (inv_pos.mpr hR)
    _ = 1 / 2 := by field_simp [hR.ne']

theorem measurableSet_eaMicroSph (d N : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d) {S : Set (Ed d)} (hSm : MeasurableSet S)
    (hS : S ⊆ Metric.ball 0 (R_scale d N / 2)) :
    MeasurableSet (eaMicroSph d N hd U S) := by
  obtain ⟨_, hS'm, hS'sub⟩ := scaled_set_props (R_scale_pos hN) hSm hS
  let A0 : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹'
    (eaChart0 d hd '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' S))
  have hpre : eaMicroSph d N hd U S = (restrictSphere U).symm ⁻¹' A0 := by
    ext y; simp only [eaMicroSph, A0, mem_preimage, mem_image, eaUnit]
    change (∃ v, (∃ u ∈ S, (R_scale d N)⁻¹ • u = v) ∧ U (eaChart0 d hd v) = y.1) ↔
      ∃ v, (∃ u ∈ S, (R_scale d N)⁻¹ • u = v) ∧ eaChart0 d hd v = U.symm y.1
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, by rw [← h, U.symm_apply_apply]⟩,
           fun ⟨v, hv, h⟩ => ⟨v, hv, by rw [h, U.apply_symm_apply]⟩⟩
  rw [hpre]
  exact (eaChart0_sphere_preimage_measurableSet d hd hS'm hS'sub).preimage
    (restrictSphere U).symm.continuous.measurable

lemma integrableOn_eaMicro_iff (d N : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d) {S : Set (Ed d)} (hSm : MeasurableSet S)
    (hS : S ⊆ Metric.ball 0 (R_scale d N / 2)) {f : E d → ℝ}
    (hf : AEStronglyMeasurable (fun y : Sphere d => f y.1)
      ((σ d).restrict (eaMicroSph d N hd U S))) :
    IntegrableOn (fun u => f (eaUnit d hd U ((R_scale d N)⁻¹ • u))) S volume ↔
      IntegrableOn (fun y : Sphere d => f y.1) (eaMicroSph d N hd U S) (σ d) := by
  let R := R_scale d N; have hR : 0 < R := R_scale_pos hN
  set S' : Set (Ed d) := (fun u : Ed d => R⁻¹ • u) '' S
  obtain ⟨hS'_eq, hS'_m, hS'_sub⟩ := scaled_set_props hR hSm hS
  let A0 : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹' (eaChart0 d hd '' S')
  let A : Set (Sphere d) := eaMicroSph d N hd U S
  have hpre : restrictSphere U ⁻¹' A = A0 := by
    ext y; simp only [A, A0, eaMicroSph, mem_preimage, mem_image, eaUnit, S']
    change (∃ v, (∃ u ∈ S, R⁻¹ • u = v) ∧ U (eaChart0 d hd v) = U y.1) ↔
      ∃ v, (∃ u ∈ S, R⁻¹ • u = v) ∧ eaChart0 d hd v = y.1
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, U.injective h⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, congrArg U h⟩⟩
  have hmp_rest : MeasurePreserving (restrictSphere U) ((σ d).restrict A0) ((σ d).restrict A) := by
    have h := (measurePreserving_restrictSphere U).restrict_preimage
      (measurableSet_eaMicroSph d N hd hN U hSm hS)
    rwa [hpre] at h
  have hscale_iff : IntegrableOn (fun u => f (eaUnit d hd U (R⁻¹ • u))) S volume ↔
      IntegrableOn (fun v => f (eaUnit d hd U v)) S' volume := by
    rw [← integrable_indicator_iff hSm, ← integrable_indicator_iff hS'_m]
    have hmap : ∀ c : ℝ, 0 < c → Measure.map (fun v : Ed d => c • v) (volume : Measure (Ed d)) =
        ENNReal.ofReal (|(c ^ d)⁻¹|) • (volume : Measure (Ed d)) := fun c hc => by
      simpa [finrank_euclideanSpace_fin] using Measure.map_addHaar_smul (volume : Measure (Ed d)) hc.ne'
    have hpos : ∀ c : ℝ, 0 < c → ENNReal.ofReal (|(c ^ d)⁻¹|) ≠ 0 := fun c hc => by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_of_pos (inv_pos.mpr (pow_pos hc d))]
      exact inv_pos.mpr (pow_pos hc d)
    have hfn1 : (fun v : Ed d => S.indicator (fun u => f (eaUnit d hd U (R⁻¹ • u))) (R • v)) =
        S'.indicator (fun v => f (eaUnit d hd U v)) := funext fun v => by
      by_cases hv : v ∈ S'
      · have hvS : R • v ∈ S := by dsimp only [S'] at hv; rw [hS'_eq] at hv; exact hv
        simp [Set.indicator_of_mem hv, Set.indicator_of_mem hvS, inv_smul_smul₀ hR.ne']
      · have hvS : R • v ∉ S := by dsimp only [S'] at hv; rw [hS'_eq] at hv; exact hv
        simp [Set.indicator_of_notMem hv, Set.indicator_of_notMem hvS]
    have hfn2 : (fun u : Ed d => S'.indicator (fun v => f (eaUnit d hd U v)) (R⁻¹ • u)) =
        S.indicator (fun u => f (eaUnit d hd U (R⁻¹ • u))) := funext fun u => by
      rw [← hfn1]; dsimp only; rw [smul_inv_smul₀ hR.ne']
    constructor
    · intro h
      have h' : Integrable (S.indicator (fun u => f (eaUnit d hd U (R⁻¹ • u))))
          (Measure.map (fun v : Ed d => R • v) volume) := by
        rw [hmap R hR]; exact (integrable_smul_measure (hpos R hR) ENNReal.ofReal_ne_top).mpr h
      rw [← hfn1]; exact (integrable_map_measure h'.1 (continuous_const_smul R).measurable.aemeasurable).mp h'
    · intro h
      have h' : Integrable (S'.indicator (fun v => f (eaUnit d hd U v)))
          (Measure.map (fun u : Ed d => R⁻¹ • u) volume) := by
        rw [hmap R⁻¹ (inv_pos.mpr hR)]
        exact (integrable_smul_measure (hpos R⁻¹ (inv_pos.mpr hR)) ENNReal.ofReal_ne_top).mpr h
      rw [← hfn2]; exact (integrable_map_measure h'.1 (continuous_const_smul R⁻¹).measurable.aemeasurable).mp h'
  have hsm_meas : ((volume : Measure (E d)).toSphere Set.univ) • ((σ d).restrict A0) =
      ((volume : Measure (E d)).toSphere).restrict A0 := by
    unfold σ; rw [Measure.restrict_smul, smul_smul,
      ENNReal.mul_inv_cancel (toSphere_univ_ne_zero d) (toSphere_univ_ne_top d), one_smul]
  have hf_toSph : AEStronglyMeasurable (fun y : Sphere d => f (U y.1))
      (((volume : Measure (E d)).toSphere).restrict A0) := by
    rw [← hsm_meas]; exact (hf.comp_measurePreserving hmp_rest).smul_measure _
  have htoSph_iff : IntegrableOn (fun y : Sphere d => f (U y.1)) A0 ((volume : Measure (E d)).toSphere) ↔
      IntegrableOn (fun y : Sphere d => f (U y.1)) A0 (σ d) := by
    unfold IntegrableOn; rw [← hsm_meas, integrable_smul_measure (toSphere_univ_ne_zero d) (toSphere_univ_ne_top d)]
  have hrot_iff : IntegrableOn (fun y : Sphere d => f (U y.1)) A0 (σ d) ↔
      IntegrableOn (fun y : Sphere d => f y.1) A (σ d) :=
    hmp_rest.integrable_comp_emb (restrictSphere U).measurableEmbedding (g := fun y : Sphere d => f y.1)
  exact hscale_iff.trans ((integrableOn_eaChart0_iff d hd hS'_m hS'_sub (f := fun x => f (U x)) hf_toSph).trans
    (htoSph_iff.trans hrot_iff))

lemma dist_outside_chart_ge (d N : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d) {u : Ed d} (hu : ‖u‖ < R_scale d N / 16)
    {ζ : Sphere d} (hζ : ζ ∉ eaMicroSph d N hd U (Metric.ball 0 (R_scale d N / 4))) :
    (1 / 16 : ℝ) ≤ ‖eaUnit d hd U ((R_scale d N)⁻¹ • u) - ζ.1‖ := by
  by_contra hlt; push Not at hlt
  let R := R_scale d N; have hR : 0 < R := R_scale_pos hN
  let u' : Ed d := R⁻¹ • u
  have hu' : ‖u'‖ < 1 / 16 := by
    dsimp [u']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc R⁻¹ * ‖u‖ < R⁻¹ * (R / 16) := mul_lt_mul_of_pos_left hu (inv_pos.mpr hR)
      _ = 1 / 16 := by field_simp [hR.ne']
  have hu'_cb : u' ∈ Metric.closedBall (0 : Ed d) (1 / 2) := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hbi0 := (eaChart0_bilipschitz d hd u' hu'_cb 0 (by simp)).2; rw [sub_zero, eaChart0_zero] at hbi0
  have hdist_e0 : ‖U.symm ζ.1 - (e0 d).1‖ ≤ 1 / 4 := by
    have htri := norm_add_le (U.symm ζ.1 - eaChart0 d hd u') (eaChart0 d hd u' - (e0 d).1)
    rw [sub_add_sub_cancel] at htri
    have h1 : ‖U.symm ζ.1 - eaChart0 d hd u'‖ = ‖eaUnit d hd U u' - ζ.1‖ := by
      rw [norm_sub_rev, ← U.norm_map, map_sub, U.apply_symm_apply]; rfl
    have he0 : (e0 d).1 = EuclideanSpace.single 0 (1 : ℝ) := rfl
    rw [he0] at htri ⊢; linarith
  have hinv := eaChart0_eaChart0Inv d hd (by rw [U.symm.norm_map, norm_sphere_val]) hdist_e0
  let w : Ed d := eaChart0Inv d hd (U.symm ζ.1)
  have hbi_wu := (eaChart0_bilipschitz d hd w (by simpa [Metric.mem_closedBall, dist_zero_right] using hinv.2) u' hu'_cb).1
  have hdiff : ‖eaChart0 d hd w - eaChart0 d hd u'‖ = ‖eaUnit d hd U u' - ζ.1‖ := by
    rw [hinv.1, norm_sub_rev, ← U.norm_map, map_sub, U.apply_symm_apply]; rfl
  have hwu : ‖w - u'‖ < 1 / 8 := by linarith
  have hw_lt : ‖w‖ < 1 / 4 := by
    have htri := norm_add_le (w - u') u'; rw [sub_add_cancel] at htri; linarith
  refine hζ ⟨w, ⟨R • w, ?_, inv_smul_smul₀ hR.ne' w⟩, by change U (eaChart0 d hd w) = ζ.1; rw [hinv.1, U.apply_symm_apply]⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]; nlinarith

lemma extBox_measurableSet (d : ℕ) (z0 : Ed d) (W : ℝ) : MeasurableSet (extBox d z0 W) := by
  have heq : extBox d z0 W = ⋂ i : Fin d, ({u : Ed d | z0.ofLp i ≤ u.ofLp i} ∩ {u : Ed d | u.ofLp i < z0.ofLp i + W}) := by
    ext u; simp [extBox]
  rw [heq]; exact MeasurableSet.iInter fun i =>
    (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).measurableSet.inter
      (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const).measurableSet

lemma extBox_subset_closedBall (d : ℕ) (hd : 1 ≤ d) (z0 : Ed d) {W : ℝ} (hW : 0 ≤ W) :
    extBox d z0 W ⊆ Metric.closedBall z0 ((d : ℝ) * W) := fun u hu => by
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]; have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  calc ∑ i : Fin d, ‖(u - z0).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin d, W ^ 2 := Finset.sum_le_sum fun i _ => by
        have hi := hu i; rw [Real.norm_eq_abs, PiLp.sub_apply, abs_of_nonneg (by linarith)]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = (d : ℝ) * W ^ 2 := by simp
    _ ≤ ((d : ℝ) * W) ^ 2 := by nlinarith [sq_nonneg W]

lemma extBox_volume (d : ℕ) (z0 : Ed d) {W : ℝ} (hW : 0 ≤ W) :
    volume (extBox d z0 W) = ENNReal.ofReal (W ^ d) := by
  have hpre : WithLp.toLp 2 ⁻¹' extBox d z0 W = Set.univ.pi (fun i : Fin d => Set.Ico (z0.ofLp i) (z0.ofLp i + W)) := by
    ext x; simp [extBox, Set.mem_pi, Set.mem_Ico]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage (extBox_measurableSet d z0 W).nullMeasurableSet,
    hpre, volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hW]

lemma extBox_volume_real (d : ℕ) (z0 : Ed d) {W : ℝ} (hW : 0 ≤ W) :
    volume.real (extBox d z0 W) = W ^ d := by
  rw [Measure.real, extBox_volume d z0 hW, ENNReal.toReal_ofReal (pow_nonneg hW d)]

lemma extBox_eq_polyRegion (d : ℕ) (z0 : Ed d) (W : ℝ) :
    ∃ (u : Fin (2 * d) → Ed d) (c : Fin (2 * d) → ℝ) (closed : Fin (2 * d) → Bool),
      (∀ l, ‖u l‖ = 1) ∧ extBox d z0 W = PolyRegion d (2 * d) u c closed := by
  let u : Fin (2 * d) → Ed d := fun l =>
    if h : l.1 < d then -EuclideanSpace.single ⟨l.1, h⟩ (1 : ℝ) else EuclideanSpace.single ⟨l.1 - d, by omega⟩ (1 : ℝ)
  let c : Fin (2 * d) → ℝ := fun l =>
    if h : l.1 < d then -z0.ofLp ⟨l.1, h⟩ else z0.ofLp ⟨l.1 - d, by omega⟩ + W
  let closed : Fin (2 * d) → Bool := fun l => decide (l.1 < d)
  refine ⟨u, c, closed, fun l => ?_, ?_⟩
  · have hns : ∀ i : Fin d, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i => by
      have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
      nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]
    dsimp only [u]; split_ifs <;> simp [hns]
  · ext y; simp only [extBox, PolyRegion, mem_ofPred_eq]; constructor
    · intro hy l; dsimp only [u, c, closed]; by_cases h : l.1 < d
      · simp only [h, ↓reduceDIte, decide_eq_true_eq, ↓reduceIte, inner_neg_left,
          EuclideanSpace.inner_single_left, one_mul, conj_trivial]; linarith [(hy ⟨l.1, h⟩).1]
      · simp only [h, ↓reduceDIte, decide_eq_true_eq, ↓reduceIte,
          EuclideanSpace.inner_single_left, one_mul, conj_trivial]; exact (hy ⟨l.1 - d, by omega⟩).2
    · intro hy i
      have h1 := hy ⟨i.1, by omega⟩; have h2 := hy ⟨i.1 + d, by omega⟩
      dsimp only [u, c, closed] at h1 h2
      have hlt : i.1 < d := i.2; have hge : ¬ (i.1 + d < d) := by omega
      simp only [hlt, ↓reduceDIte, decide_eq_true_eq, ↓reduceIte, inner_neg_left,
        EuclideanSpace.inner_single_left, one_mul, conj_trivial] at h1
      simp only [hge, ↓reduceDIte, decide_eq_true_eq, ↓reduceIte, Nat.add_sub_cancel,
        EuclideanSpace.inner_single_left, one_mul, conj_trivial] at h2
      exact ⟨by linarith, h2⟩

def boxDistIn (d : ℕ) (hd : 1 ≤ d) (z0 : Ed d) (W : ℝ) (u : Ed d) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i : Fin d =>
    min (u.ofLp i - z0.ofLp i) (z0.ofLp i + W - u.ofLp i)

lemma boxDistIn_nonneg {d : ℕ} (hd : 1 ≤ d) {z0 u : Ed d} {W : ℝ} (hu : u ∈ extBox d z0 W) :
    0 ≤ boxDistIn d hd z0 W u := by
  unfold boxDistIn; rw [Finset.le_inf'_iff]; intro i _; exact le_min (by linarith [(hu i).1]) (by linarith [(hu i).2])

lemma boxDistIn_le_half {d : ℕ} (hd : 1 ≤ d) {z0 u : Ed d} {W : ℝ} :
    boxDistIn d hd z0 W u ≤ W / 2 := by
  refine (Finset.inf'_le _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))).trans ?_
  by_cases h : u.ofLp ⟨0, hd⟩ - z0.ofLp ⟨0, hd⟩ ≤ W / 2
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

lemma boxDistIn_le_norm_sub {d : ℕ} (hd : 1 ≤ d) {z0 u v : Ed d} {W : ℝ}
    (hu : u ∈ extBox d z0 W) (hv : v ∉ extBox d z0 W) : boxDistIn d hd z0 W u ≤ ‖u - v‖ := by
  simp only [extBox, mem_ofPred_eq, not_forall, not_and_or, not_le, not_lt] at hv
  obtain ⟨i, hi⟩ := hv
  have hcoord : |u.ofLp i - v.ofLp i| ≤ ‖u - v‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i
  refine (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
  rcases hi with hlt | hge
  · refine (min_le_left _ _).trans ?_; rw [abs_of_nonneg (by linarith [(hu i).1])] at hcoord; linarith
  · refine (min_le_right _ _).trans ?_; rw [abs_of_nonpos (by linarith [(hu i).2])] at hcoord; linarith

lemma boxDistIn_lipschitz {d : ℕ} (hd : 1 ≤ d) (z0 : Ed d) (W : ℝ) (u v : Ed d) :
    boxDistIn d hd z0 W u - ‖u - v‖ ≤ boxDistIn d hd z0 W v := by
  unfold boxDistIn; rw [Finset.le_inf'_iff]; intro i _
  have hle := Finset.inf'_le (f := fun j : Fin d => min (u.ofLp j - z0.ofLp j) (z0.ofLp j + W - u.ofLp j)) (Finset.mem_univ i)
  have hcoord : |u.ofLp i - v.ofLp i| ≤ ‖u - v‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i
  rw [abs_le] at hcoord
  exact le_min (by linarith [hle.trans (min_le_left _ _)]) (by linarith [hle.trans (min_le_right _ _)])

lemma mem_extBox_of_norm_lt_boxDistIn {d : ℕ} (hd : 1 ≤ d) {z0 u v : Ed d} {W : ℝ}
    (hu : u ∈ extBox d z0 W) (hv : ‖v - u‖ < boxDistIn d hd z0 W u) : v ∈ extBox d z0 W := by
  by_contra hnot; have hle := boxDistIn_le_norm_sub hd hu hnot; rw [norm_sub_rev] at hle; linarith

def gridCell (d : ℕ) (z0 : Ed d) (a : ℝ) (q : Fin d → ℕ) : Set (Ed d) :=
  extBox d (WithLp.toLp 2 fun i => z0.ofLp i + (q i : ℝ) * a) a

def gridLayer (d : ℕ) (hd : 1 ≤ d) (K : ℕ) (q : Fin d → ℕ) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i : Fin d => min (q i) (K - 1 - q i)

lemma extBox_grid_layer_props {d : ℕ} (hd : 1 ≤ d) (z0 : Ed d) {W a : ℝ}
    (ha : 0 < a) (haW : a ≤ W) :
    let K := ⌈W / a⌉₊
    let Grid : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range K
    (∀ u ∈ extBox d z0 W, ∃ q ∈ Grid, u ∈ gridCell d z0 a q) ∧
    (∀ q ∈ Grid, ∀ u ∈ gridCell d z0 a q ∩ extBox d z0 W,
      ((gridLayer d hd K q - 1 : ℕ) : ℝ) * a ≤ boxDistIn d hd z0 W u) ∧
    (∀ k : ℕ, ((Grid.filter (fun q => gridLayer d hd K q = k)).card : ℝ) ≤
      2 * (d : ℝ) * (2 * W / a) ^ (d - 1)) := by
  intro K Grid
  have hWa : 1 ≤ W / a := (one_le_div ha).mpr haW
  have hK_pos : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hK_le : (K : ℝ) ≤ 2 * W / a := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ W / a)
    have h2 : 2 * W / a = 2 * (W / a) := by ring
    linarith
  have hK_gt : (K : ℝ) - 1 < W / a := by linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ W / a)]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    let q : Fin d → ℕ := fun i => ⌊(u.ofLp i - z0.ofLp i) / a⌋₊
    refine ⟨q, Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, fun i => ?_⟩
    · exact (Nat.floor_lt (div_nonneg (by linarith [(hu i).1]) ha.le)).mpr
        ((div_lt_div_of_pos_right (by linarith [(hu i).2]) ha).trans_le (Nat.le_ceil (W / a)))
    · have hnn : 0 ≤ (u.ofLp i - z0.ofLp i) / a := div_nonneg (by linarith [(hu i).1]) ha.le
      have h1 : (q i : ℝ) ≤ (u.ofLp i - z0.ofLp i) / a := Nat.floor_le hnn
      have h2 : (u.ofLp i - z0.ofLp i) / a < (q i : ℝ) + 1 := Nat.lt_floor_add_one _
      change z0.ofLp i + (q i : ℝ) * a ≤ u.ofLp i ∧ u.ofLp i < z0.ofLp i + (q i : ℝ) * a + a
      exact ⟨by linarith [(le_div_iff₀ ha).mp h1], by linarith [(div_lt_iff₀ ha).mp h2]⟩
  · intro q hq u ⟨hu_c, hu_D⟩
    unfold boxDistIn; rw [Finset.le_inf'_iff]; intro i _
    have hk_le := Finset.inf'_le (f := fun j : Fin d => min (q j) (K - 1 - q j)) (Finset.mem_univ i)
    set k := gridLayer d hd K q
    have hk_q : k ≤ q i := hk_le.trans (min_le_left _ _)
    have hk_K : k ≤ K - 1 - q i := hk_le.trans (min_le_right _ _)
    have hci := hu_c i
    change z0.ofLp i + (q i : ℝ) * a ≤ u.ofLp i ∧ u.ofLp i < z0.ofLp i + (q i : ℝ) * a + a at hci
    have hleft : ((k - 1 : ℕ) : ℝ) * a ≤ u.ofLp i - z0.ofLp i := by
      have hle : ((k - 1 : ℕ) : ℝ) ≤ (q i : ℝ) := by exact_mod_cast (Nat.sub_le k 1).trans hk_q
      nlinarith
    have hright : ((k - 1 : ℕ) : ℝ) * a ≤ z0.ofLp i + W - u.ofLp i := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk1
      · simp only [hk0, Nat.zero_sub, Nat.cast_zero, zero_mul]; linarith [(hu_D i).2]
      · have hqi_lt : q i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hq i)
        have hnat : (k - 1) + (q i + 1) ≤ K - 1 := by omega
        have hcast : ((k - 1 : ℕ) : ℝ) + ((q i : ℝ) + 1) ≤ (K : ℝ) - 1 := by
          have h1 : (((k - 1) + (q i + 1) : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub hK_pos] at h1; push_cast at h1; linarith
        have hWa_mul : ((K : ℝ) - 1) * a < W := (lt_div_iff₀ ha).mp hK_gt
        nlinarith
    exact le_min hleft hright
  · intro k
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    let slice : Fin (m + 1) → ℕ → Finset (Fin (m + 1) → ℕ) := fun i v => Grid.filter fun q => q i = v
    have hsub : Grid.filter (fun q => gridLayer (m + 1) hd K q = k) ⊆
        Finset.univ.biUnion fun i : Fin (m + 1) => slice i k ∪ slice i (K - 1 - k) := by
      intro q hq
      have hqG : q ∈ Grid := (Finset.mem_filter.mp hq).1
      have hqk : gridLayer (m + 1) hd K q = k := (Finset.mem_filter.mp hq).2
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        fun j : Fin (m + 1) => min (q j) (K - 1 - q j)
      have hmin : min (q i) (K - 1 - q i) = k := hi.symm.trans hqk
      rw [Finset.mem_biUnion]; refine ⟨i, Finset.mem_univ i, Finset.mem_union.mpr ?_⟩
      rcases min_cases (q i) (K - 1 - q i) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hqG, h1.symm.trans hmin⟩)
      · have hqi_lt : q i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hqG i)
        exact Or.inr (Finset.mem_filter.mpr ⟨hqG, by omega⟩)
    have hslice_card : ∀ (i : Fin (m + 1)) (v : ℕ), (slice i v).card ≤ K ^ m := fun i v => by
      let B : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m => Finset.range K
      refine (Finset.card_le_card_of_injOn (fun q j => q (i.succAbove j))
        (fun q hq => Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hq).1 _)
        (fun q1 hq1 q2 hq2 heq => ?_)).trans (by simp [Fintype.card_piFinset])
      funext j; by_cases hj : j = i
      · subst hj; exact (Finset.mem_filter.mp hq1).2.trans (Finset.mem_filter.mp hq2).2.symm
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj; exact congrFun heq l
    have hnat : (Grid.filter (fun q => gridLayer (m + 1) hd K q = k)).card ≤ (m + 1) * (2 * K ^ m) := by
      refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
      calc ∑ i : Fin (m + 1), (slice i k ∪ slice i (K - 1 - k)).card
          ≤ ∑ _i : Fin (m + 1), (2 * K ^ m) := Finset.sum_le_sum fun i _ =>
            (Finset.card_union_le _ _).trans (by linarith [hslice_card i k, hslice_card i (K - 1 - k)])
        _ = (m + 1) * (2 * K ^ m) := by simp
    have hreal : ((Grid.filter (fun q => gridLayer (m + 1) hd K q = k)).card : ℝ) ≤
        2 * ((m + 1 : ℕ) : ℝ) * (K : ℝ) ^ m := by
      have h1 : ((Grid.filter (fun q => gridLayer (m + 1) hd K q = k)).card : ℝ) ≤
          (((m + 1) * (2 * K ^ m) : ℕ) : ℝ) := by exact_mod_cast hnat
      refine h1.trans_eq ?_; push_cast; ring
    rw [Nat.add_sub_cancel]
    exact hreal.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le m) (by positivity))

/-! ### Section 2: Decay Helpers, Grid Sums, and Spherical Potentials -/

lemma pow_mul_exp_neg_sq_le (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x → x ^ p * Real.exp (-c * x ^ 2) ≤ C := by
  let a : ℝ := Real.sqrt c; have ha : 0 < a := Real.sqrt_pos.mpr hc
  have h1 : ∀ y : ℝ, 0 ≤ y → y ^ p * Real.exp (-(y ^ 2)) ≤ (p.factorial : ℝ) := fun y hy => by
    by_cases hy1 : y ≤ 1
    · have : (1 : ℝ) ≤ (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
      nlinarith [pow_le_one₀ (n := p) hy hy1, Real.exp_le_one_iff.mpr (show -(y ^ 2) ≤ 0 by nlinarith),
        pow_nonneg hy p, Real.exp_pos (-(y ^ 2))]
    · push Not at hy1
      have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
      have hle_exp : y ^ p ≤ (p.factorial : ℝ) * Real.exp (y ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (y ^ 2) (sq_nonneg y) p) hfac_pos.le
        rw [mul_div_cancel₀ _ hfac_pos.ne'] at hm
        exact (pow_le_pow_left₀ hy (by nlinarith : y ≤ y ^ 2) p).trans hm
      rw [Real.exp_neg]
      calc y ^ p * (Real.exp (y ^ 2))⁻¹ ≤ ((p.factorial : ℝ) * Real.exp (y ^ 2)) * (Real.exp (y ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_right hle_exp (inv_nonneg.mpr (Real.exp_pos _).le)
        _ = (p.factorial : ℝ) := by field_simp [(Real.exp_pos _).ne']
  refine ⟨(p.factorial : ℝ) / a ^ p, by positivity, fun x hx => ?_⟩
  have hax : a ^ p * x ^ p * Real.exp (-c * x ^ 2) = (a * x) ^ p * Real.exp (-((a * x) ^ 2)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hc.le]; ring_nf
  have h2 := h1 (a * x) (mul_nonneg ha.le hx); rw [← hax] at h2
  rw [le_div_iff₀ (pow_pos ha p)]; linarith

lemma sum_exp_neg_mul_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.exp (-c * (k : ℝ)) ≤ 1 / (1 - Real.exp (-c)) := by
  have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simp_rw [show ∀ k : ℕ, Real.exp (-c * (k : ℝ)) = (Real.exp (-c)) ^ k from fun k => by rw [← Real.exp_nat_mul, mul_comm]]
  rw [geom_sum_eq hq1.ne, show ((Real.exp (-c)) ^ n - 1) / (Real.exp (-c) - 1) =
    (1 - (Real.exp (-c)) ^ n) / (1 - Real.exp (-c)) from by
    have h1 : Real.exp (-c) - 1 ≠ 0 := by linarith
    have h2 : 1 - Real.exp (-c) ≠ 0 := by linarith
    field_simp [h1, h2]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-c)).le n]) (by linarith)

lemma sum_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.exp (-c * ((k : ℝ) ^ 2)) ≤ 1 / (1 - Real.exp (-c)) :=
  (Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr (by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith)).trans (sum_exp_neg_mul_le hc n)

lemma sum_exp_neg_pred_sq_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.exp (-c * (((k - 1 : ℕ) : ℝ) ^ 2)) ≤ 1 + 1 / (1 - Real.exp (-c)) := by
  cases n with
  | zero =>
    have : 0 < 1 - Real.exp (-c) := by linarith [Real.exp_lt_one_iff.mpr (show -c < 0 by linarith)]
    simp; positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.zero_sub, Nat.cast_zero, sq, mul_zero, Real.exp_zero]
    have := sum_exp_neg_sq_le hc m; simp only [sq] at this; linarith

lemma sum_exp_neg_pow4_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.exp (-c * ((4 : ℝ) ^ k)) ≤ 1 / (1 - Real.exp (-c)) := by
  have hle : ∀ k : ℕ, k ≤ 4 ^ k := fun k => by
    induction k with
    | zero => omega
    | succ m ih => have := Nat.one_le_pow m 4 (by omega); rw [pow_succ]; omega
  refine (Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr ?_).trans (sum_exp_neg_mul_le hc n)
  have hk : (k : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast hle k
  nlinarith

lemma setIntegral_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {t : ι → Set α} {f : α → ℝ}
    (ht : ∀ i ∈ s, MeasurableSet (t i)) (hf : ∀ i ∈ s, IntegrableOn f (t i) μ)
    (hnn : ∀ x, 0 ≤ f x) :
    ∫ x in (⋃ i ∈ s, t i), f x ∂μ ≤ ∑ i ∈ s, ∫ x in t i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have htm : MeasurableSet (⋃ i ∈ s, t i) := MeasurableSet.biUnion s.countable_toSet fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have hfi : IntegrableOn f (⋃ i ∈ s, t i) μ :=
      (integrableOn_finset_iUnion.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 : ∫ x in t a ∪ (⋃ i ∈ s, t i), f x ∂μ ≤ (∫ x in t a, f x ∂μ) + ∫ x in (⋃ i ∈ s, t i), f x ∂μ := by
      have hdiff : t a ∪ (⋃ i ∈ s, t i) = t a ∪ ((⋃ i ∈ s, t i) \ t a) := (Set.union_sdiff_self).symm
      rw [hdiff, setIntegral_union disjoint_sdiff_self_right (htm.diff (ht a (Finset.mem_insert_self a s)))
        (hf a (Finset.mem_insert_self a s)) (hfi.mono_set Set.sdiff_subset)]
      exact add_le_add le_rfl (setIntegral_mono_set hfi (Eventually.of_forall hnn) (Eventually.of_forall fun _ hx => Set.sdiff_subset hx))
    exact h1.trans (add_le_add le_rfl (ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

lemma finset_sum_biUnion_le {α ι : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hnn : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun x _ => hnn x]

lemma sum_grid_exp_le {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) (z0 : Ed d)
    {W a : ℝ} (ha : 0 < a) (haW : a ≤ W) :
    let K := ⌈W / a⌉₊
    let Grid : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range K
    ∑ q ∈ Grid, Real.exp (-c * (((gridLayer d hd K q - 1 : ℕ) : ℝ) ^ 2)) ≤
      (2 * (d : ℝ) * (2 : ℝ) ^ (d - 1) * (1 + 1 / (1 - Real.exp (-c)))) * (W / a) ^ (d - 1) := by
  intro K Grid
  have hW : 0 ≤ W := le_trans ha.le haW
  obtain ⟨_, _, hcard⟩ := extBox_grid_layer_props hd z0 ha haW
  have hpart : Grid = (Finset.range K).biUnion fun k => Grid.filter (fun q => gridLayer d hd K q = k) := by
    ext q; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]; constructor
    · intro hq
      exact ⟨_, lt_of_le_of_lt ((Finset.inf'_le _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))).trans (min_le_left _ _))
        (Finset.mem_range.mp (Fintype.mem_piFinset.mp hq ⟨0, hd⟩)), hq, rfl⟩
    · rintro ⟨_, _, hq, _⟩; exact hq
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) (fun k => Grid.filter (fun q => gridLayer d hd K q = k)) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  calc ∑ k ∈ Finset.range K, ∑ q ∈ Grid.filter (fun q => gridLayer d hd K q = k),
          Real.exp (-c * (((gridLayer d hd K q - 1 : ℕ) : ℝ) ^ 2))
      ≤ ∑ k ∈ Finset.range K, (2 * (d : ℝ) * (2 * W / a) ^ (d - 1)) * Real.exp (-c * (((k - 1 : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun k _ => by
          rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2], Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hcard k) (Real.exp_pos _).le
    _ = (2 * (d : ℝ) * (2 * W / a) ^ (d - 1)) * ∑ k ∈ Finset.range K, Real.exp (-c * (((k - 1 : ℕ) : ℝ) ^ 2)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (d : ℝ) * (2 * W / a) ^ (d - 1)) * (1 + 1 / (1 - Real.exp (-c))) :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_pred_sq_le hc K) (by positivity)
    _ = _ := by rw [show 2 * W / a = 2 * (W / a) by ring, mul_pow]; ring

lemma integral_extBox_exp_neg_sq_le {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c)
    (z0 : Ed d) {W T : ℝ} (hT : 0 < T) (hTW : T ≤ W) :
    ∫ u in extBox d z0 W, Real.exp (-c * (boxDistIn d hd z0 W u) ^ 2 / T ^ 2) ∂volume ≤
      (2 * (d : ℝ) * (2 : ℝ) ^ (d - 1) * (1 + 1 / (1 - Real.exp (-c)))) * W ^ (d - 1) * T := by
  let D := extBox d z0 W; have hW : 0 ≤ W := le_trans hT.le hTW
  have hD_meas : MeasurableSet D := extBox_measurableSet d z0 W
  have hcont_dist : Continuous (boxDistIn d hd z0 W) := continuous_iff_continuousAt.mpr fun u => by
    rw [Metric.continuousAt_iff]; intro ε hε; refine ⟨ε, hε, fun v hv => ?_⟩
    rw [Real.dist_eq, abs_lt]; rw [dist_eq_norm] at hv
    have h1 := boxDistIn_lipschitz hd z0 W u v; have h2 := boxDistIn_lipschitz hd z0 W v u
    rw [norm_sub_rev] at h1; exact ⟨by linarith, by linarith⟩
  let f : Ed d → ℝ := fun u => Real.exp (-c * (boxDistIn d hd z0 W u) ^ 2 / T ^ 2)
  have hf_int : IntegrableOn f D volume := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (by rw [extBox_volume d z0 hW]; exact ENNReal.ofReal_ne_top))
      ((by fun_prop : Continuous f).aestronglyMeasurable) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (boxDistIn d hd z0 W u)]) (sq_nonneg T))
  let K := ⌈W / T⌉₊
  let Grid : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range K
  obtain ⟨hcov, hlay, _⟩ := extBox_grid_layer_props hd z0 hT hTW
  have hsub : D ⊆ ⋃ q ∈ Grid, (gridCell d z0 T q ∩ D) := fun u hu => by
    obtain ⟨q, hq, huc⟩ := hcov u hu; exact Set.mem_biUnion hq ⟨huc, hu⟩
  have hsum_cells : ∫ u in D, f u ∂volume ≤ ∑ q ∈ Grid, ∫ u in (gridCell d z0 T q ∩ D), f u ∂volume :=
    (setIntegral_mono_set (hf_int.mono_set (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right))
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Eventually.of_forall fun _ hx => hsub hx)).trans
      (setIntegral_biUnion_finset_le (fun _ _ => (extBox_measurableSet d _ T).inter hD_meas)
        (fun _ _ => hf_int.mono_set Set.inter_subset_right) (fun _ => (Real.exp_pos _).le))
  have hcell_bd : ∀ q ∈ Grid, ∫ u in (gridCell d z0 T q ∩ D), f u ∂volume ≤
      Real.exp (-c * (((gridLayer d hd K q - 1 : ℕ) : ℝ) ^ 2)) * T ^ d := fun q hq => by
    have hvol : volume (gridCell d z0 T q ∩ D) ≤ ENNReal.ofReal (T ^ d) :=
      (measure_mono Set.inter_subset_left).trans_eq (extBox_volume d _ hT.le)
    have hni : ‖∫ u in (gridCell d z0 T q ∩ D), f u ∂volume‖ ≤
        Real.exp (-c * (((gridLayer d hd K q - 1 : ℕ) : ℝ) ^ 2)) * volume.real (gridCell d z0 T q ∩ D) :=
      norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt hvol ENNReal.ofReal_lt_top) fun u hu => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; refine Real.exp_le_exp.mpr ?_
        have hsq := pow_le_pow_left₀ (by positivity) (hlay q hq u hu) 2
        have hdiv : ((gridLayer d hd K q - 1 : ℕ) : ℝ) ^ 2 ≤ (boxDistIn d hd z0 W u) ^ 2 / T ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hT)]; nlinarith
        rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hdiv (by linarith)
    have hnn_int : 0 ≤ ∫ u in (gridCell d z0 T q ∩ D), f u ∂volume :=
      setIntegral_nonneg ((extBox_measurableSet d _ T).inter hD_meas) fun _ _ => (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn_int] at hni
    have hvr : volume.real (gridCell d z0 T q ∩ D) ≤ T ^ d := by
      rw [Measure.real]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq (ENNReal.toReal_ofReal (pow_nonneg hT.le d))
    exact hni.trans (mul_le_mul_of_nonneg_left hvr (Real.exp_pos _).le)
  have hT_pow : (W / T) ^ (d - 1) * T ^ d = W ^ (d - 1) * T := by
    rw [div_pow, show T ^ d = T ^ (d - 1) * T from by rw [← pow_succ, Nat.sub_add_cancel hd]]
    field_simp [(pow_pos hT (d - 1)).ne']
  calc ∫ u in D, f u ∂volume
      ≤ (∑ q ∈ Grid, Real.exp (-c * (((gridLayer d hd K q - 1 : ℕ) : ℝ) ^ 2))) * T ^ d :=
        (hsum_cells.trans (Finset.sum_le_sum hcell_bd)).trans_eq (Finset.sum_mul _ _ _).symm
    _ ≤ ((2 * (d : ℝ) * (2 : ℝ) ^ (d - 1) * (1 + 1 / (1 - Real.exp (-c)))) * (W / T) ^ (d - 1)) * T ^ d :=
        mul_le_mul_of_nonneg_right (sum_grid_exp_le hd hc z0 hT hTW) (pow_nonneg hT.le d)
    _ = _ := by rw [mul_assoc, hT_pow]; ring

def potOnSph (d N : ℕ) (x : Fin N → Sphere d) (A : Set (Sphere d)) (K : ℝ → ℝ) (y : E d) : ℝ :=
  letI := Classical.decPred (fun j : Fin N => x j ∈ A)
  (∑ j ∈ Finset.univ.filter (fun j => x j ∈ A), K (R_scale d N * ‖y - (x j).1‖)) -
    (N : ℝ) * ∫ ζ in A, K (R_scale d N * ‖y - ζ.1‖) ∂(σ d)

def potOnSphVec (d N : ℕ) (x : Fin N → Sphere d) (A : Set (Sphere d)) (K : E d → ℝ) (y : E d) : ℝ :=
  letI := Classical.decPred (fun j : Fin N => x j ∈ A)
  (∑ j ∈ Finset.univ.filter (fun j => x j ∈ A), K (R_scale d N • (y - (x j).1))) -
    (N : ℝ) * ∫ ζ in A, K (R_scale d N • (y - ζ.1)) ∂(σ d)

lemma potOnSphVec_eq_potOnSph (d N : ℕ) (hN : 1 ≤ N) (x : Fin N → Sphere d)
    (A : Set (Sphere d)) (K : ℝ → ℝ) (y : E d) :
    potOnSphVec d N x A (fun v => K ‖v‖) y = potOnSph d N x A K y := by
  have hR : 0 < R_scale d N := R_scale_pos hN
  unfold potOnSphVec potOnSph; simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]

/-! ### Section 3: Near Potential `P_near` (`shortK s 1`) Bounds -/

lemma shortK_measurable {s L : ℝ} (hs : 0 < s) (hL : 0 < L) : Measurable (ShortKernel.shortK s L) := by
  have hpos : ContinuousOn (ShortKernel.shortK s L) (Set.Ioi 0) := (ShortKernel.shortK_contDiffOn_two hs hL).continuousOn
  have hneg : ContinuousOn (ShortKernel.shortK s L) (Set.Iio 0) :=
    (hpos.comp continuous_neg.continuousOn fun r hr => by simpa [Set.mem_Ioi, Set.mem_Iio] using hr).congr
      fun r _ => by simp [ShortKernel.shortK]
  have hne : ContinuousOn (ShortKernel.shortK s L) ({0}ᶜ : Set ℝ) := fun r hr =>
    (lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hr)).elim
      (fun h => (hneg.continuousAt (isOpen_Iio.mem_nhds h)).continuousWithinAt)
      (fun h => (hpos.continuousAt (isOpen_Ioi.mem_nhds h)).continuousWithinAt)
  refine measurable_of_isOpen fun U hU => ?_
  have hpre : ShortKernel.shortK s L ⁻¹' U = ({0}ᶜ ∩ ShortKernel.shortK s L ⁻¹' U) ∪ ({0} ∩ ShortKernel.shortK s L ⁻¹' U) := by
    ext r; by_cases hr : r = 0 <;> simp [hr]
  rw [hpre]
  refine (hne.isOpen_inter_preimage isOpen_compl_singleton hU).measurableSet.union ?_
  by_cases h0 : ShortKernel.shortK s L 0 ∈ U
  · rw [show ({0} : Set ℝ) ∩ ShortKernel.shortK s L ⁻¹' U = {0} from by ext r; simp [h0]]; exact measurableSet_singleton 0
  · rw [show ({0} : Set ℝ) ∩ ShortKernel.shortK s L ⁻¹' U = ∅ from by ext r; simp [h0]]; exact MeasurableSet.empty

lemma shortK_sphere_integrable {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) (y : Sphere d) :
    Integrable (fun ζ : Sphere d => ShortKernel.shortK ((d : ℝ) - 1) 1 (R_scale d N * ‖y.1 - ζ.1‖)) (σ d) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hR : 0 < R_scale d N := R_scale_pos hN
  refine (((newton_shell_inner hd (x := y.1) (by rw [norm_sphere_val])).1).const_mul ((R_scale d N) ^ (-((d : ℝ) - 1)))).mono'
    ((shortK_measurable hs zero_lt_one).comp
      (continuous_const.mul (continuous_const.sub continuous_subtype_val).norm).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_dist_mem_Ioo hd y] with ζ hζ
  have hpos : 0 < ‖y.1 - ζ.1‖ := by rw [norm_sub_rev]; exact hζ.1
  rw [Real.norm_eq_abs, abs_of_nonneg (ShortKernel.shortK_nonneg hs zero_lt_one _)]
  exact (ShortKernel.shortK_le_rpow hs zero_lt_one (mul_pos hR hpos)).trans_eq (Real.mul_rpow hR.le hpos.le)

lemma sum_sphere_exp_decay (d : ℕ) (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∃ C_se > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (y0 : Sphere d), ∑ j : Fin N, Real.exp (-c * (R_scale d N * ‖y0.1 - (x j).1‖) ^ 2) ≤ C_se := by
  obtain ⟨C_pack, hCpack_pos, hpack⟩ := cap_point_count_le hd
  obtain ⟨C_pd, hCpd_pos, hCpd⟩ := pow_mul_exp_neg_sq_le d (c := c / 2) (half_pos hc)
  have h1s : 0 < 1 - Real.exp (-(c / 2)) := by linarith [Real.exp_lt_one_iff.mpr (show -(c / 2) < 0 by linarith)]
  let C_se : ℝ := C_pack * (1 + (2 : ℝ) ^ d * (C_pd + 1)) / (1 - Real.exp (-(c / 2)))
  refine ⟨C_se, by positivity, fun {N} hN {x} hx y0 => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  let M_rad : ℕ := ⌈2 * R⌉₊ + 1
  let sh : ℕ → Finset (Fin N) := fun m => Finset.univ.filter fun j => ⌊R * ‖y0.1 - (x j).1‖⌋₊ = m
  have hpart : (Finset.univ : Finset (Fin N)) = (Finset.range M_rad).biUnion sh := by
    ext j; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, sh, Finset.mem_filter, true_and, true_iff]
    have h2 : ‖y0.1 - (x j).1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_sphere_val, norm_sphere_val]; norm_num)
    have hmul : R * ‖y0.1 - (x j).1‖ ≤ 2 * R := by linarith [mul_le_mul_of_nonneg_left h2 hR.le]
    have hceil : 2 * R ≤ (⌈2 * R⌉₊ : ℝ) := Nat.le_ceil (2 * R)
    have hltM : (⌈2 * R⌉₊ : ℝ) < (M_rad : ℝ) := by dsimp [M_rad]; push_cast; linarith
    exact ⟨_, (Nat.floor_lt (by positivity)).mpr (by linarith), rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range M_rad : Set ℕ) sh := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hsh : ∀ m ∈ Finset.range M_rad, ∑ j ∈ sh m, Real.exp (-c * (R * ‖y0.1 - (x j).1‖) ^ 2) ≤
      (C_pack * (1 + (2 : ℝ) ^ d * (C_pd + 1))) * Real.exp (-(c / 2) * (m : ℝ) ^ 2) := fun m _ => by
    have hcard : ((sh m).card : ℝ) ≤ C_pack * (1 + ((m : ℝ) + 1) ^ d) := by
      have hsub : sh m ⊆ Finset.univ.filter fun j : Fin N => ‖(x j).1 - y0.1‖ ≤ ((m : ℝ) + 1) * hScale d N := fun j hj => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩; rw [norm_sub_rev]
        have hlt : R * ‖y0.1 - (x j).1‖ < (m : ℝ) + 1 := by rw [← (Finset.mem_filter.mp hj).2]; exact Nat.lt_floor_add_one _
        have hh := hScale_pos (d := d) (N := N) (by omega)
        have hc' : R * ‖y0.1 - (x j).1‖ * hScale d N = ‖y0.1 - (x j).1‖ := by
          dsimp [R, R_scale]; rw [mul_right_comm, inv_mul_cancel₀ hh.ne', one_mul]
        linarith [mul_le_mul_of_nonneg_right hlt.le hh.le]
      refine (by exact_mod_cast Finset.card_le_card hsub : ((sh m).card : ℝ) ≤ _).trans
        ((hpack hN hx y0 (by have := hScale_pos (d := d) (N := N) (by omega); positivity)).trans_eq ?_)
      congr 2; rw [mul_div_cancel_right₀ _ (hScale_pos (d := d) (N := N) (by omega)).ne']; push_cast; rfl
    have hterm : ∀ j ∈ sh m, Real.exp (-c * (R * ‖y0.1 - (x j).1‖) ^ 2) ≤ Real.exp (-c * (m : ℝ) ^ 2) := fun j hj => by
      have hm : (m : ℝ) ≤ R * ‖y0.1 - (x j).1‖ := by rw [← (Finset.mem_filter.mp hj).2]; exact Nat.floor_le (by positivity)
      exact Real.exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2])
    have habs : (1 + ((m : ℝ) + 1) ^ d) * Real.exp (-(c / 2) * (m : ℝ) ^ 2) ≤ 1 + (2 : ℝ) ^ d * (C_pd + 1) := by
      have hexp1 : Real.exp (-(c / 2) * (m : ℝ) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (m : ℝ)])
      have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [Nat.cast_zero, zero_add, one_pow, sq, mul_zero, Real.exp_zero, mul_one]; nlinarith [hCpd_pos]
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hpow : ((m : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d * (m : ℝ) ^ d := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
        have h1 : ((m : ℝ) + 1) ^ d * Real.exp (-(c / 2) * (m : ℝ) ^ 2) ≤ (2 : ℝ) ^ d * C_pd :=
          (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans
            (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hCpd (m : ℝ) (by positivity)) (by positivity))
        nlinarith [h1, hexp1, h2d, hCpd_pos]
    have hsp : Real.exp (-c * (m : ℝ) ^ 2) = Real.exp (-(c / 2) * (m : ℝ) ^ 2) * Real.exp (-(c / 2) * (m : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ ((sh m).card : ℝ) * Real.exp (-c * (m : ℝ) ^ 2) := by
          refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_pack * (1 + ((m : ℝ) + 1) ^ d)) * Real.exp (-c * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = C_pack * ((1 + ((m : ℝ) + 1) ^ d) * Real.exp (-(c / 2) * (m : ℝ) ^ 2)) * Real.exp (-(c / 2) * (m : ℝ) ^ 2) := by rw [hsp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hCpack_pos.le) (Real.exp_pos _).le
  calc _ ≤ (C_pack * (1 + (2 : ℝ) ^ d * (C_pd + 1))) * ∑ m ∈ Finset.range M_rad, Real.exp (-(c / 2) * (m : ℝ) ^ 2) :=
        (Finset.sum_le_sum hsh).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ C_se := (mul_le_mul_of_nonneg_left (sum_exp_neg_sq_le (half_pos hc) M_rad) (by positivity)).trans_eq (by dsimp [C_se]; ring)

lemma shortK_zonal_integral_decay (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_z > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ (y : Sphere d) {r0 : ℝ}, 0 ≤ r0 →
      (N : ℝ) * ∫ ζ in {ζ : Sphere d | r0 ≤ R_scale d N * ‖y.1 - ζ.1‖},
        ShortKernel.shortK ((d : ℝ) - 1) 1 (R_scale d N * ‖y.1 - ζ.1‖) ∂(σ d) ≤
        C_z * Real.exp (-r0 ^ 2 / 4) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨Cg, hCg_pos, hCg⟩ := ShortKernel.shortK_gauss_bound ((d : ℝ) - 1) hs
  have hcap_pos : 0 < capA d 2 := capA_two_pos hd
  let C_z : ℝ := Cg * 2 * Real.exp (1 / 4) / capA d 2
  refine ⟨C_z, by positivity, fun {N} hN y {r0} hr0 => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  let B : Set (Sphere d) := {ζ : Sphere d | r0 ≤ R * ‖y.1 - ζ.1‖}
  have hB_m : MeasurableSet B := (isClosed_le continuous_const
    (continuous_const.mul (continuous_const.sub continuous_subtype_val).norm)).measurableSet
  have hint_lin : ∫ ζ in B, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖y.1 - ζ.1‖) ∂(σ d) =
      (∫⁻ ζ in B, ENNReal.ofReal (ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖y.1 - ζ.1‖)) ∂(σ d)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ShortKernel.shortK_nonneg hs zero_lt_one _)
      ((shortK_measurable hs zero_lt_one).comp
        (continuous_const.mul (continuous_const.sub continuous_subtype_val).norm).measurable).aestronglyMeasurable
  rw [hint_lin]
  let hrad : ℝ → ℝ≥0∞ := (Set.Ici (r0 / R)).indicator fun t => ENNReal.ofReal (ShortKernel.shortK ((d : ℝ) - 1) 1 (R * t))
  have hlin : ∫⁻ ζ in B, ENNReal.ofReal (ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖y.1 - ζ.1‖)) ∂(σ d) =
      ∫⁻ ζ : Sphere d, hrad ‖ζ.1 - y.1‖ ∂(σ d) := by
    rw [← lintegral_indicator hB_m]; refine lintegral_congr fun ζ => ?_
    have hnorm : ‖y.1 - ζ.1‖ = ‖ζ.1 - y.1‖ := norm_sub_rev _ _
    have hiff : r0 ≤ R * ‖ζ.1 - y.1‖ ↔ r0 / R ≤ ‖ζ.1 - y.1‖ := (div_le_iff₀' hR).symm
    dsimp only [hrad]
    by_cases hζ : r0 ≤ R * ‖y.1 - ζ.1‖
    · rw [Set.indicator_of_mem (show ζ ∈ B from hζ),
        Set.indicator_of_mem (show ‖ζ.1 - y.1‖ ∈ Set.Ici (r0 / R) from hiff.mp (hnorm ▸ hζ)), hnorm]
    · rw [Set.indicator_of_notMem (show ζ ∉ B from hζ),
        Set.indicator_of_notMem (show ‖ζ.1 - y.1‖ ∉ Set.Ici (r0 / R) from fun h => hζ (hnorm.symm ▸ hiff.mpr h))]
  rw [hlin, lintegral_zonal_dist hd y hrad ((ENNReal.measurable_ofReal.comp
    ((shortK_measurable hs zero_lt_one).comp (measurable_const_mul R))).indicator measurableSet_Ici)]
  have hint_exp : ∫ t in Set.Ioo (0 : ℝ) 2, Real.exp (-(R / 2) * t) ∂volume ≤ 2 / R := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    let a : ℝ := R / 2; have ha : 0 < a := half_pos hR
    have hanti : ∀ t ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun s => -(a⁻¹ * Real.exp (-a * s))) (Real.exp (-a * t)) t :=
      fun t _ => (((by simpa using (hasDerivAt_id t).const_mul (-a) : HasDerivAt (fun s => -a * s) (-a) t).exp.const_mul
        a⁻¹).neg).congr_deriv (by field_simp [ha.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (by fun_prop : Continuous fun t => Real.exp (-a * t)).continuousOn.intervalIntegrable]
    simp only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
    have : -(a⁻¹ * Real.exp (-a * 2)) + a⁻¹ ≤ a⁻¹ := by linarith [mul_pos (inv_pos.mpr ha) (Real.exp_pos (-a * 2))]
    exact this.trans_eq (by dsimp [a]; field_simp [hR.ne'])
  have hinner_le : ∫⁻ t in Set.Ioo (0 : ℝ) 2, hrad t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
      ENNReal.ofReal (Cg * Real.exp (-r0 ^ 2 / 4) * Real.exp (1 / 4) * R ^ (-((d : ℝ) - 1)) * (2 / R)) := by
    calc ∫⁻ t in Set.Ioo (0 : ℝ) 2, hrad t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))
        ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 2, ENNReal.ofReal (Cg * Real.exp (-r0 ^ 2 / 4) * Real.exp (1 / 4) *
            R ^ (-((d : ℝ) - 1)) * Real.exp (-(R / 2) * t)) := setLIntegral_mono' measurableSet_Ioo fun t ht => by
          by_cases ht_ge : r0 / R ≤ t
          · simp only [hrad, Set.indicator, Set.mem_Ici, ht_ge, ↓reduceIte]
            rw [← ENNReal.ofReal_mul (ShortKernel.shortK_nonneg hs zero_lt_one _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hgb := hCg 1 zero_lt_one (R * t) (mul_pos hR ht.1); simp only [one_pow, mul_one] at hgb
            have hexp : Real.exp (-(R * t) ^ 2 / 2) ≤ Real.exp (-r0 ^ 2 / 4) * (Real.exp (1 / 4) * Real.exp (-(R / 2) * t)) := by
              rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
              nlinarith [pow_le_pow_left₀ hr0 ((div_le_iff₀' hR).mp ht_ge) 2, sq_nonneg (R * t / 2 - 1 / 2)]
            have hcancel : (R * t) ^ (-((d : ℝ) - 1)) * t ^ (d - 1) = R ^ (-((d : ℝ) - 1)) := by
              rw [Real.mul_rpow hR.le ht.1.le, mul_assoc, ← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht.1,
                Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; simp
            have hfac : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
              Real.rpow_le_one (by nlinarith [ht.1, ht.2]) (by nlinarith [sq_nonneg t]) (by linarith)
            calc ShortKernel.shortK ((d : ℝ) - 1) 1 (R * t) * (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))
                ≤ ShortKernel.shortK ((d : ℝ) - 1) 1 (R * t) * t ^ (d - 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg ht.1.le _) hfac) (ShortKernel.shortK_nonneg hs zero_lt_one _)
              _ ≤ Cg * ((R * t) ^ (-((d : ℝ) - 1)) * t ^ (d - 1)) * Real.exp (-(R * t) ^ 2 / 2) := by nlinarith [pow_nonneg ht.1.le (d - 1)]
              _ ≤ _ := by rw [hcancel]; nlinarith [mul_nonneg hCg_pos.le (Real.rpow_nonneg hR.le (-((d : ℝ) - 1)))]
          · simp only [hrad, Set.indicator, Set.mem_Ici, ht_ge, ↓reduceIte, zero_mul, zero_le]
      _ ≤ _ := by
          have hint_c : IntegrableOn (fun t : ℝ => Cg * Real.exp (-r0 ^ 2 / 4) * Real.exp (1 / 4) *
              R ^ (-((d : ℝ) - 1)) * Real.exp (-(R / 2) * t)) (Set.Ioo 0 2) volume :=
            (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hint_c (Eventually.of_forall fun _ => by positivity)]
          exact ENNReal.ofReal_le_ofReal (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hint_exp (by positivity))
  have hmul_le : (ENNReal.ofReal (capA d 2))⁻¹ *
        ∫⁻ t in Set.Ioo (0 : ℝ) 2, hrad t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
      ENNReal.ofReal ((capA d 2)⁻¹ * (Cg * Real.exp (-r0 ^ 2 / 4) * Real.exp (1 / 4) * R ^ (-((d : ℝ) - 1)) * (2 / R))) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hcap_pos.le), ENNReal.ofReal_inv_of_pos hcap_pos]
    exact mul_le_mul_right hinner_le _
  have hto := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul_le).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hNR : (N : ℝ) * (R ^ (-((d : ℝ) - 1)) * (2 / R)) = 2 := by
    have hpow : R ^ (-((d : ℝ) - 1)) * R⁻¹ = (R ^ d)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hR, show -((d : ℝ) - 1) + (-1 : ℝ) = -(d : ℝ) by ring,
        Real.rpow_neg hR.le, Real.rpow_natCast]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc _ = 2 * ((N : ℝ) * (R ^ (-((d : ℝ) - 1)) * R⁻¹)) := by ring
      _ = 2 * ((N : ℝ) * (N : ℝ)⁻¹) := by rw [hpow, R_scale_pow_d (by omega) (by omega)]
      _ = 2 := by field_simp [hN_ne]
  calc (N : ℝ) * _ ≤ (N : ℝ) * ((capA d 2)⁻¹ * (Cg * Real.exp (-r0 ^ 2 / 4) * Real.exp (1 / 4) *
          R ^ (-((d : ℝ) - 1)) * (2 / R))) := mul_le_mul_of_nonneg_left hto (Nat.cast_nonneg N)
    _ = ((capA d 2)⁻¹ * Cg * Real.exp (1 / 4) * Real.exp (-r0 ^ 2 / 4)) *
          ((N : ℝ) * (R ^ (-((d : ℝ) - 1)) * (2 / R))) := by ring
    _ = C_z * Real.exp (-r0 ^ 2 / 4) := by rw [hNR]; dsimp [C_z]; ring

lemma shortK_ball_integral_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_bi > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (w0 : Ed d) {S : Set (Ed d)}, MeasurableSet S →
        S ⊆ Metric.closedBall w0 (d : ℝ) → ‖w0‖ + (d : ℝ) < R_scale d N / 2 →
        ∀ (J_set : Finset (Fin N)) {r0 : ℝ}, 0 ≤ r0 →
          (∀ u ∈ S, ∀ j ∈ J_set, r0 ≤ R_scale d N * ‖eaUnit d hd U ((R_scale d N)⁻¹ • u) - (x j).1‖) →
          ∫ u in S, (∑ j ∈ J_set, ShortKernel.shortK ((d : ℝ) - 1) 1
            (R_scale d N * ‖eaUnit d hd U ((R_scale d N)⁻¹ • u) - (x j).1‖)) ∂volume ≤
            C_bi * Real.exp (-r0 ^ 2 / 4) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨Cg, hCg_pos, hCg⟩ := ShortKernel.shortK_gauss_bound ((d : ℝ) - 1) hs
  obtain ⟨C_z, hCz_pos, hCz⟩ := shortK_zonal_integral_decay d hd
  obtain ⟨C_pack, hCpack_pos, hpack⟩ := cap_point_count_le hd
  obtain ⟨C_se, hCse_pos, hse⟩ := sum_sphere_exp_decay d hd (c := 1 / 16) (by norm_num)
  have hρ_pos : 0 < ρ_sph d := ρ_sph_pos d
  let C_bi : ℝ := (ρ_sph d)⁻¹ * (C_pack * (1 + (4 * (d : ℝ) + 1) ^ d) * C_z) + (2 * (d : ℝ)) ^ d * Cg * C_se
  refine ⟨C_bi, by positivity, fun {N} hN {x} hx U w0 {S} hSm hS_cb hw0 J_set {r0} hr0 hr0_le => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  have hS_sub2 : S ⊆ Metric.ball 0 (R / 2) := fun u hu => by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖u - w0‖ ≤ (d : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hS_cb hu
    have htri := norm_add_le (u - w0) w0; rw [sub_add_cancel] at htri; linarith
  let S_sph := eaMicroSph d N hd U S
  have hSsph_m : MeasurableSet S_sph := measurableSet_eaMicroSph d N hd (by omega) U hSm hS_sub2
  have hpull : ρ_sph d * ∫ u in S, (∑ j ∈ J_set, ShortKernel.shortK ((d : ℝ) - 1) 1
        (R * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖)) ∂volume =
      ∑ j ∈ J_set, (N : ℝ) * ∫ ζ in S_sph, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖ζ.1 - (x j).1‖) ∂(σ d) := by
    have hint_j : ∀ j ∈ J_set, IntegrableOn (fun u => ShortKernel.shortK ((d : ℝ) - 1) 1
        (R * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖)) S volume := fun j _ => by
      let fj : E d → ℝ := fun w => ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖w - (x j).1‖)
      have hf : IntegrableOn (fun ζ : Sphere d => fj ζ.1) S_sph (σ d) :=
        ((shortK_sphere_integrable hd (by omega) (x j) (N := N)).integrableOn).congr_fun
          (fun _ _ => by dsimp only [fj, R]; rw [norm_sub_rev]) hSsph_m
      exact (integrableOn_eaMicro_iff d N hd (by omega) U hSm hS_sub2 (f := fj) hf.1).mpr hf
    rw [integral_finsetSum J_set hint_j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => integral_eaMicro_eq_sigma d N hd (by omega) U hSm hS_sub2
      (f := fun w => ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖w - (x j).1‖))
      ((shortK_measurable hs zero_lt_one).comp
        (continuous_const.mul (continuous_subtype_val.sub continuous_const).norm).measurable).aestronglyMeasurable
  have hw0_le : ‖w0‖ ≤ R / 2 := by linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
  have hw0'_le : ‖R⁻¹ • w0‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc R⁻¹ * ‖w0‖ ≤ R⁻¹ * (R / 2) := mul_le_mul_of_nonneg_left hw0_le (inv_nonneg.mpr hR.le)
      _ = 1 / 2 := by field_simp [hR.ne']
  let y0 : Sphere d := eaUnitSphere d hd U (R⁻¹ • w0)
  have hy0 : y0.1 = eaUnit d hd U (R⁻¹ • w0) := eaUnitSphere_val_of_le d hd U hw0'_le
  have hSsph_vol : (N : ℝ) * (σ d).real S_sph ≤ ρ_sph d * (2 * (d : ℝ)) ^ d := by
    have h1 := integral_eaMicro_eq_sigma d N hd (by omega) U hSm hS_sub2 (f := fun _ => (1 : ℝ)) aestronglyMeasurable_const
    simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
    change (N : ℝ) * (σ d).real (Subtype.val ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' S))) ≤ _
    rw [← h1]
    have hvol_S : volume S ≤ ENNReal.ofReal ((2 * (d : ℝ)) ^ d) := by
      let P : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d => Set.Icc (w0.ofLp i - (d : ℝ)) (w0.ofLp i + (d : ℝ))
      let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
      have hpre : S ⊆ e '' P := fun u hu => ⟨u.ofLp, fun i _ => by
        have hc := (PiLp.norm_apply_le (u - w0) i).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hS_cb hu)
        rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le] at hc; exact ⟨by linarith, by linarith⟩, rfl⟩
      have h2' : volume (e '' P) = volume P := by
        rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
          (e.measurableEmbedding.measurableSet_image.mpr (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).nullMeasurableSet]
        change volume (e ⁻¹' (e '' P)) = volume P; rw [Set.preimage_image_eq P e.injective]
      refine (measure_mono hpre).trans ?_; rw [h2', volume_pi_pi]
      simp only [Real.volume_Icc, show ∀ i : Fin d, w0.ofLp i + (d : ℝ) - (w0.ofLp i - (d : ℝ)) = 2 * (d : ℝ) from fun _ => by ring,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * (d : ℝ))]
      exact le_rfl
    refine mul_le_mul_of_nonneg_left ?_ hρ_pos.le
    rw [Measure.real]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_S).trans_eq (ENNReal.toReal_ofReal (by positivity))
  let J_near := J_set.filter fun j => R * ‖y0.1 - (x j).1‖ ≤ 4 * (d : ℝ)
  let J_far := J_set.filter fun j => ¬ R * ‖y0.1 - (x j).1‖ ≤ 4 * (d : ℝ)
  have hnear_bd : ∑ j ∈ J_near, (N : ℝ) * ∫ ζ in S_sph, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖ζ.1 - (x j).1‖) ∂(σ d) ≤
      C_pack * (1 + (4 * (d : ℝ) + 1) ^ d) * C_z * Real.exp (-r0 ^ 2 / 4) := by
    have hcard : (J_near.card : ℝ) ≤ C_pack * (1 + (4 * (d : ℝ) + 1) ^ d) := by
      have hsub : J_near ⊆ Finset.univ.filter fun j : Fin N => ‖(x j).1 - y0.1‖ ≤ (4 * (d : ℝ) + 1) * hScale d N := fun j hj => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩; rw [norm_sub_rev]
        have h1 : R * ‖y0.1 - (x j).1‖ ≤ 4 * (d : ℝ) := (Finset.mem_filter.mp hj).2
        have hh := hScale_pos (d := d) (N := N) (by omega)
        have hc : R * ‖y0.1 - (x j).1‖ * hScale d N = ‖y0.1 - (x j).1‖ := by
          dsimp [R, R_scale]; rw [mul_right_comm, inv_mul_cancel₀ hh.ne', one_mul]
        linarith [mul_le_mul_of_nonneg_right (by linarith : R * ‖y0.1 - (x j).1‖ ≤ 4 * (d : ℝ) + 1) hh.le]
      refine (by exact_mod_cast Finset.card_le_card hsub : (J_near.card : ℝ) ≤ _).trans
        ((hpack hN hx y0 (by have := hScale_pos (d := d) (N := N) (by omega); positivity)).trans_eq ?_)
      congr 2; rw [mul_div_cancel_right₀ _ (hScale_pos (d := d) (N := N) (by omega)).ne']; push_cast; rfl
    have heach : ∀ j ∈ J_near, (N : ℝ) * ∫ ζ in S_sph, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖ζ.1 - (x j).1‖) ∂(σ d) ≤
        C_z * Real.exp (-r0 ^ 2 / 4) := fun j hj => by
      have hsub_r0 : S_sph ⊆ {ζ : Sphere d | r0 ≤ R * ‖(x j).1 - ζ.1‖} := by
        rintro ζ ⟨_, ⟨u, huS, rfl⟩, hζ⟩
        show r0 ≤ R * ‖(x j).1 - ζ.1‖; rw [← hζ, norm_sub_rev]; exact hr0_le u huS j (Finset.mem_filter.mp hj).1
      rw [setIntegral_congr_fun hSsph_m fun _ _ => by rw [norm_sub_rev]]
      exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set (shortK_sphere_integrable hd (by omega) (x j) (N := N)).integrableOn
        (Eventually.of_forall fun _ => ShortKernel.shortK_nonneg hs zero_lt_one _) (Eventually.of_forall fun _ hx => hsub_r0 hx)) (Nat.cast_nonneg N)).trans
        (hCz hN (x j) hr0)
    calc _ ≤ (J_near.card : ℝ) * (C_z * Real.exp (-r0 ^ 2 / 4)) := by
          refine (Finset.sum_le_sum heach).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hfar_bd : ∑ j ∈ J_far, (N : ℝ) * ∫ ζ in S_sph, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖ζ.1 - (x j).1‖) ∂(σ d) ≤
      ρ_sph d * ((2 * (d : ℝ)) ^ d * Cg * C_se) * Real.exp (-r0 ^ 2 / 4) := by
    have hterm : ∀ j ∈ J_far, (N : ℝ) * ∫ ζ in S_sph, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖ζ.1 - (x j).1‖) ∂(σ d) ≤
        (ρ_sph d * (2 * (d : ℝ)) ^ d * Cg * Real.exp (-r0 ^ 2 / 4)) * Real.exp (-(1 / 16 : ℝ) * (R * ‖y0.1 - (x j).1‖) ^ 2) := fun j hj => by
      have hj_far : 4 * (d : ℝ) < R * ‖y0.1 - (x j).1‖ := lt_of_not_ge (Finset.mem_filter.mp hj).2
      have hpt : ∀ ζ ∈ S_sph, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖ζ.1 - (x j).1‖) ≤
          Cg * Real.exp (-r0 ^ 2 / 4) * Real.exp (-(1 / 16 : ℝ) * (R * ‖y0.1 - (x j).1‖) ^ 2) := by
        rintro ζ ⟨_, ⟨u, huS, rfl⟩, hζ⟩
        have hu_le : ‖u‖ ≤ R / 2 := (by simpa [Metric.mem_ball, dist_zero_right] using hS_sub2 huS : ‖u‖ < R / 2).le
        have hbi := (eaMicro_bilipschitz d hd U hR hu_le hw0_le).2
        have hdist_y0 : R * ‖ζ.1 - y0.1‖ ≤ 2 * (d : ℝ) := by
          have hd_eq : ‖eaMicro d hd U R u - eaMicro d hd U R w0‖ = R * ‖ζ.1 - y0.1‖ := by
            unfold eaMicro; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hζ, hy0]
          have h1 : ‖u - w0‖ ≤ (d : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hS_cb huS
          linarith
        have htri : R * ‖y0.1 - (x j).1‖ ≤ R * ‖ζ.1 - y0.1‖ + R * ‖ζ.1 - (x j).1‖ := by
          have := norm_add_le (y0.1 - ζ.1) (ζ.1 - (x j).1); rw [sub_add_sub_cancel, norm_sub_rev y0.1 ζ.1] at this; nlinarith
        have hhalf : (1 / 2 : ℝ) * (R * ‖y0.1 - (x j).1‖) ≤ R * ‖ζ.1 - (x j).1‖ := by linarith
        have hge1 : 1 ≤ R * ‖ζ.1 - (x j).1‖ := by linarith
        have hr0_j : r0 ≤ R * ‖ζ.1 - (x j).1‖ := by rw [← hζ]; exact hr0_le u huS j (Finset.mem_filter.mp hj).1
        have hgb := hCg 1 zero_lt_one (R * ‖ζ.1 - (x j).1‖) (by linarith); simp only [one_pow, mul_one] at hgb
        have hrp1 : (R * ‖ζ.1 - (x j).1‖) ^ (-((d : ℝ) - 1)) ≤ 1 := by
          rw [Real.rpow_neg (by linarith)]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hge1 hs.le)
        have hexp : Real.exp (-(R * ‖ζ.1 - (x j).1‖) ^ 2 / 2) ≤
            Real.exp (-r0 ^ 2 / 4) * Real.exp (-(1 / 16 : ℝ) * (R * ‖y0.1 - (x j).1‖) ^ 2) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          nlinarith [pow_le_pow_left₀ hr0 hr0_j 2, pow_le_pow_left₀ (by positivity) hhalf 2]
        exact (hgb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrp1 hCg_pos.le) hexp (Real.exp_pos _).le (by positivity))).trans_eq (by ring)
      have hint_j : IntegrableOn (fun ζ : Sphere d => ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖ζ.1 - (x j).1‖)) S_sph (σ d) :=
        ((shortK_sphere_integrable hd (by omega) (x j) (N := N)).integrableOn).congr_fun
          (fun _ _ => by dsimp only [R]; rw [norm_sub_rev]) hSsph_m
      have hmono := setIntegral_mono_on hint_j (integrableOn_const (measure_ne_top _ _)) hSsph_m hpt
      rw [setIntegral_const, smul_eq_mul] at hmono
      calc _ ≤ ((N : ℝ) * (σ d).real S_sph) * (Cg * Real.exp (-r0 ^ 2 / 4) * Real.exp (-(1 / 16 : ℝ) * (R * ‖y0.1 - (x j).1‖) ^ 2)) := by
            have := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg N); linarith
        _ ≤ _ := (mul_le_mul_of_nonneg_right hSsph_vol (by positivity)).trans_eq (by ring)
    calc _ ≤ (ρ_sph d * (2 * (d : ℝ)) ^ d * Cg * Real.exp (-r0 ^ 2 / 4)) *
            ∑ j ∈ J_far, Real.exp (-(1 / 16 : ℝ) * (R * ‖y0.1 - (x j).1‖) ^ 2) :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ (ρ_sph d * (2 * (d : ℝ)) ^ d * Cg * Real.exp (-r0 ^ 2 / 4)) * C_se :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le).trans
            (hse hN hx y0)) (by positivity)
      _ = _ := by ring
  have htot : ρ_sph d * ∫ u in S, (∑ j ∈ J_set, ShortKernel.shortK ((d : ℝ) - 1) 1
      (R * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖)) ∂volume ≤ ρ_sph d * C_bi * Real.exp (-r0 ^ 2 / 4) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not J_set (fun j => R * ‖y0.1 - (x j).1‖ ≤ 4 * (d : ℝ))
      (fun j => (N : ℝ) * ∫ ζ in S_sph, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖ζ.1 - (x j).1‖) ∂(σ d))).symm
    have h1 : ρ_sph d * C_bi = C_pack * (1 + (4 * (d : ℝ) + 1) ^ d) * C_z + ρ_sph d * ((2 * (d : ℝ)) ^ d * Cg * C_se) := by
      dsimp [C_bi]; field_simp [hρ_pos.ne']
    rw [hpull, hsp, h1, add_mul]; exact add_le_add hnear_bd hfar_bd
  exact le_of_mul_le_mul_left (htot.trans_eq (by ring)) hρ_pos

lemma micro_dist_ge_half_boxDistIn {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d) {z0 u : Ed d} {W : ℝ}
    (hdW : (d : ℝ) * W ≤ R_scale d N / 128) (hz0 : ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16)
    (hW : 1 ≤ W) (hu : u ∈ extBox d z0 W)
    {ζ : Sphere d} (hζ : ζ ∉ eaMicroSph d N hd U (extBox d z0 W)) :
    (1 / 2 : ℝ) * boxDistIn d (by omega) z0 W u ≤
      R_scale d N * ‖eaUnit d hd U ((R_scale d N)⁻¹ • u) - ζ.1‖ := by
  let R := R_scale d N; have hR : 0 < R := R_scale_pos hN
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hu_ball16 : ‖u‖ < R / 16 := by
    have hcb : ‖u - z0‖ ≤ (d : ℝ) * W := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using extBox_subset_closedBall d (by omega) z0 (by linarith) hu
    have htri := norm_add_le (u - z0) z0; rw [sub_add_cancel] at htri; nlinarith
  by_cases hchart : ζ ∈ eaMicroSph d N hd U (Metric.ball 0 (R / 4))
  · rcases hchart with ⟨_, ⟨v, hv_ball, rfl⟩, hv_eq⟩
    have hv_lt : ‖v‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
    have hv_notD : v ∉ extBox d z0 W := fun hvD => hζ ⟨R⁻¹ • v, ⟨v, hvD, rfl⟩, hv_eq⟩
    have hbi := (eaMicro_bilipschitz d hd U hR (by linarith : ‖u‖ ≤ R / 2) (by linarith : ‖v‖ ≤ R / 2)).1
    rw [show ‖eaMicro d hd U R u - eaMicro d hd U R v‖ = R * ‖eaUnit d hd U (R⁻¹ • u) - ζ.1‖ by
      unfold eaMicro; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hv_eq]] at hbi
    exact (mul_le_mul_of_nonneg_left (boxDistIn_le_norm_sub (by omega) hu hv_notD) (by norm_num)).trans hbi
  · have hge16 := dist_outside_chart_ge d N hd hN U hu_ball16 hchart
    have hhalf := boxDistIn_le_half (by omega : 1 ≤ d) (z0 := z0) (u := u) (W := W)
    have hW_le : W ≤ R / 256 := by nlinarith
    have hge16' := mul_le_mul_of_nonneg_left hge16 hR.le
    dsimp only [R] at hge16' hW_le; linarith

lemma P_near_bounds (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_near > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 : Ed d) {W : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 →
        ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        let D := extBox d z0 W
        let P_near : Ed d → ℝ := fun u =>
          potOnSph d N x (eaMicroSph d N hd U D)ᶜ (ShortKernel.shortK ((d : ℝ) - 1) 1)
            (eaUnit d hd U ((R_scale d N)⁻¹ • u))
        IntegrableOn P_near D volume ∧
        (∀ u ∈ D, -C_near ≤ P_near u) ∧
        (∫ u in D, |P_near u| ∂volume ≤ C_near * W ^ (d - 1)) ∧
        (|eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D P_near| ≤
          C_near * W ^ (d - 1)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨Cg, hCg_pos, hCg⟩ := ShortKernel.shortK_gauss_bound ((d : ℝ) - 1) hs
  obtain ⟨C_z, hCz_pos, hCz⟩ := shortK_zonal_integral_decay d hd
  obtain ⟨C_bi, hCbi_pos, hbi⟩ := shortK_ball_integral_bound d hd
  obtain ⟨C_se, hCse_pos, hse⟩ := sum_sphere_exp_decay d hd (c := 1 / 4) (by norm_num)
  have h1s16 : 0 < 1 - Real.exp (-(1 / 16 : ℝ)) := by linarith [Real.exp_lt_one_iff.mpr (show -(1 / 16 : ℝ) < 0 by norm_num)]
  have hc_pos : 0 < c_sep d := c_sep_pos hd; have hρ_pos : 0 < ρ_sph d := ρ_sph_pos d
  let C_lay : ℝ := 2 * (d : ℝ) * (2 : ℝ) ^ (d - 1) * (1 + 1 / (1 - Real.exp (-(1 / 16 : ℝ))))
  let C_int : ℝ := (C_bi + C_z) * C_lay
  let C_disc_pt : ℝ := Cg * (c_sep d) ^ (-((d : ℝ) - 1)) * C_se
  let C_ball_pt : ℝ := ((4 * (d : ℝ) + c_sep d) / c_sep d) ^ d
  let C_sum_tot : ℝ := (C_disc_pt + C_z) * C_ball_pt * C_lay
  let C_near : ℝ := max C_z (max C_int (C_sum_tot + ρ_sph d * C_int))
  refine ⟨C_near, lt_of_lt_of_le hCz_pos (le_max_left _ _), fun {N} hN {x} hx U z0 {W} hW1 hdW hz0 => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  let D := extBox d z0 W; have hD_meas : MeasurableSet D := extBox_measurableSet d z0 W
  have hD_sub16 : D ⊆ Metric.ball 0 (R / 16) := fun u hu => by
    rw [Metric.mem_ball, dist_zero_right]
    have hcb : ‖u - z0‖ ≤ (d : ℝ) * W := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using extBox_subset_closedBall d (by omega) z0 (by linarith) hu
    have htri := norm_add_le (u - z0) z0; rw [sub_add_cancel] at htri; nlinarith
  have hD_sub2 : D ⊆ Metric.ball 0 (R / 2) := hD_sub16.trans (Metric.ball_subset_ball (by linarith))
  let D_sph := eaMicroSph d N hd U D
  have hDsph_m : MeasurableSet D_sph := measurableSet_eaMicroSph d N hd (by omega) U hD_meas hD_sub2
  classical
  let OutSph := Finset.univ.filter (fun j : Fin N => x j ∉ D_sph)
  let P_disc : Ed d → ℝ := fun u => ∑ j ∈ OutSph, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖)
  let P_cont : Ed d → ℝ := fun u => (N : ℝ) * ∫ ζ in D_sphᶜ, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖eaUnit d hd U (R⁻¹ • u) - ζ.1‖) ∂(σ d)
  let P_near : Ed d → ℝ := fun u => potOnSph d N x D_sphᶜ (ShortKernel.shortK ((d : ℝ) - 1) 1) (eaUnit d hd U (R⁻¹ • u))
  have hP_eq : ∀ u, P_near u = P_disc u - P_cont u := fun u => by
    simp only [P_near, P_disc, P_cont, OutSph, potOnSph, R]
    congr 1; exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  have hPd_nn : ∀ u, 0 ≤ P_disc u := fun _ => Finset.sum_nonneg fun _ _ => ShortKernel.shortK_nonneg hs zero_lt_one _
  have hPc_nn : ∀ u, 0 ≤ P_cont u := fun _ => mul_nonneg (Nat.cast_nonneg N) (setIntegral_nonneg hDsph_m.compl fun _ _ => ShortKernel.shortK_nonneg hs zero_lt_one _)
  have hPc_dec : ∀ u ∈ D, P_cont u ≤ C_z * Real.exp (-(1 / 16 : ℝ) * (boxDistIn d (by omega) z0 W u) ^ 2) := fun u hu => by
    have hu_le : ‖u‖ ≤ R / 2 := (by simpa [Metric.mem_ball, dist_zero_right] using hD_sub2 hu : ‖u‖ < R / 2).le
    have hu' : ‖R⁻¹ • u‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact (mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hR.le)).trans_eq (by field_simp [hR.ne'])
    let y : Sphere d := eaUnitSphere d hd U (R⁻¹ • u)
    have hy : y.1 = eaUnit d hd U (R⁻¹ • u) := eaUnitSphere_val_of_le d hd U hu'
    let r0 : ℝ := (1 / 2 : ℝ) * boxDistIn d (by omega) z0 W u
    have hsub : D_sphᶜ ⊆ {ζ : Sphere d | r0 ≤ R * ‖y.1 - ζ.1‖} := fun ζ hζ =>
      hy ▸ micro_dist_ge_half_boxDistIn hd (by omega) U hdW hz0 hW1 hu hζ
    have hr0_nn : 0 ≤ r0 := mul_nonneg (by norm_num) (boxDistIn_nonneg (by omega) hu)
    have hdec := hCz hN y hr0_nn
    rw [show -r0 ^ 2 / 4 = -(1 / 16 : ℝ) * (boxDistIn d (by omega) z0 W u) ^ 2 by dsimp [r0]; ring] at hdec
    have hmono : P_cont u ≤ (N : ℝ) * ∫ ζ in {ζ : Sphere d | r0 ≤ R_scale d N * ‖y.1 - ζ.1‖},
        ShortKernel.shortK ((d : ℝ) - 1) 1 (R_scale d N * ‖y.1 - ζ.1‖) ∂(σ d) := by
      dsimp only [P_cont, R]; rw [← hy]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (shortK_sphere_integrable hd (by omega) y (N := N)).integrableOn
        (Eventually.of_forall fun _ => ShortKernel.shortK_nonneg hs zero_lt_one _) (Eventually.of_forall fun _ hx => hsub hx)) (Nat.cast_nonneg N)
    exact hmono.trans hdec
  have hPc_le : ∀ u ∈ D, P_cont u ≤ C_z := fun u hu =>
    (hPc_dec u hu).trans (mul_le_of_le_one_right hCz_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (boxDistIn d (by omega) z0 W u)])))
  have hPd_int : IntegrableOn P_disc D volume := integrable_finsetSum OutSph fun j _ => by
    let fj : E d → ℝ := fun w => ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖w - (x j).1‖)
    have hf : IntegrableOn (fun ζ : Sphere d => fj ζ.1) D_sph (σ d) :=
      ((shortK_sphere_integrable hd (by omega) (x j) (N := N)).integrableOn).congr_fun
        (fun _ _ => by dsimp only [fj, R]; rw [norm_sub_rev]) hDsph_m
    exact (integrableOn_eaMicro_iff d N hd (by omega) U hD_meas hD_sub2 (f := fj) hf.1).mpr hf
  have hPc_int : IntegrableOn P_cont D volume := by
    have hmp : Measurable (fun p : Ed d × Sphere d =>
        ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖eaUnit d hd U (R⁻¹ • p.1) - p.2.1‖)) :=
      (shortK_measurable hs zero_lt_one).comp (continuous_const.mul
        (((U.continuous.comp (eaChart0_continuous d hd)).comp ((continuous_const_smul R⁻¹).comp continuous_fst)).sub
          (continuous_subtype_val.comp continuous_snd)).norm).measurable
    refine Integrable.mono' (integrableOn_const (C := C_z) (by rw [extBox_volume d z0 (by linarith)]; exact ENNReal.ofReal_ne_top))
      ((hmp.stronglyMeasurable.integral_prod_right' (ν := (σ d).restrict D_sphᶜ)).const_mul (N : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_meas] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hPc_nn u)]; exact hPc_le u hu
  have hPn_int : IntegrableOn P_near D volume := (hPd_int.sub hPc_int).congr_fun (fun u _ => (hP_eq u).symm) hD_meas
  let K := ⌈W / 1⌉₊; let Grid : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range K
  obtain ⟨hcov, hlay, _⟩ := extBox_grid_layer_props (by omega : 1 ≤ d) z0 zero_lt_one hW1
  have hsum_grid_exp : ∑ q ∈ Grid, Real.exp (-(1 / 16 : ℝ) * (((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) ^ 2)) ≤
      C_lay * W ^ (d - 1) :=
    (sum_grid_exp_le (by omega : 1 ≤ d) (c := 1 / 16) (by norm_num) z0 zero_lt_one hW1).trans_eq (by dsimp only [C_lay]; rw [div_one])
  have hInt_cont : ∫ u in D, P_cont u ∂volume ≤ C_z * C_lay * W ^ (d - 1) := by
    have hcont_dist : Continuous (boxDistIn d (by omega) z0 W) := continuous_iff_continuousAt.mpr fun u => by
      rw [Metric.continuousAt_iff]; intro ε hε; refine ⟨ε, hε, fun v hv => ?_⟩
      rw [Real.dist_eq, abs_lt]; rw [dist_eq_norm] at hv
      have h1 := boxDistIn_lipschitz (by omega) z0 W u v; have h2 := boxDistIn_lipschitz (by omega) z0 W v u
      rw [norm_sub_rev] at h1; exact ⟨by linarith, by linarith⟩
    have hexp_int : IntegrableOn (fun u => C_z * Real.exp (-(1 / 16 : ℝ) * (boxDistIn d (by omega) z0 W u) ^ 2 / 1 ^ 2)) D volume :=
      Integrable.mono' (integrableOn_const (C := C_z) (by rw [extBox_volume d z0 (by linarith)]; exact ENNReal.ofReal_ne_top))
        (by fun_prop : Continuous fun u => C_z * Real.exp (-(1 / 16 : ℝ) * (boxDistIn d (by omega) z0 W u) ^ 2 / 1 ^ 2)).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right hCz_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (boxDistIn d (by omega) z0 W u)])))
    calc _ ≤ ∫ u in D, C_z * Real.exp (-(1 / 16 : ℝ) * (boxDistIn d (by omega) z0 W u) ^ 2 / 1 ^ 2) ∂volume :=
          setIntegral_mono_on hPc_int hexp_int hD_meas fun u hu => by simpa using hPc_dec u hu
      _ = C_z * ∫ u in D, Real.exp (-(1 / 16 : ℝ) * (boxDistIn d (by omega) z0 W u) ^ 2 / 1 ^ 2) ∂volume := integral_const_mul _ _
      _ ≤ C_z * C_lay * W ^ (d - 1) := by
          have := mul_le_mul_of_nonneg_left (integral_extBox_exp_neg_sq_le (by omega) (c := 1 / 16) (by norm_num) z0 zero_lt_one hW1) hCz_pos.le
          dsimp [C_lay]; linarith
  have hInt_disc : ∫ u in D, P_disc u ∂volume ≤ C_bi * C_lay * W ^ (d - 1) := by
    have hD_sub_u : D ⊆ ⋃ q ∈ Grid, (gridCell d z0 1 q ∩ D) := fun u hu => by
      obtain ⟨q, hq, huc⟩ := hcov u hu; exact Set.mem_biUnion hq ⟨huc, hu⟩
    have h1 := (setIntegral_mono_set (hPd_int.mono_set (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right))
      (Eventually.of_forall hPd_nn) (Eventually.of_forall fun _ hx => hD_sub_u hx)).trans
      (setIntegral_biUnion_finset_le (fun _ _ => (extBox_measurableSet d _ 1).inter hD_meas)
        (fun _ _ => hPd_int.mono_set Set.inter_subset_right) hPd_nn)
    have hcell : ∀ q ∈ Grid, ∫ u in (gridCell d z0 1 q ∩ D), P_disc u ∂volume ≤
        C_bi * Real.exp (-(1 / 16 : ℝ) * (((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) ^ 2)) := fun q hq => by
      let w0 : Ed d := WithLp.toLp 2 fun i => z0.ofLp i + (q i : ℝ) * 1
      by_cases hne_q : (gridCell d z0 1 q ∩ D).Nonempty
      · obtain ⟨u0, hu0c, hu0D⟩ := hne_q
        have hsub_cb : gridCell d z0 1 q ∩ D ⊆ Metric.closedBall w0 (d : ℝ) :=
          Set.inter_subset_left.trans (by
            have h := extBox_subset_closedBall d (by omega) w0 zero_le_one; rwa [mul_one] at h)
        have hw0_lt : ‖w0‖ + (d : ℝ) < R / 2 := by
          have hu0_16 : ‖u0‖ < R / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hD_sub16 hu0D
          have hu0_w0 : ‖w0 - u0‖ ≤ (d : ℝ) := by rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hsub_cb ⟨hu0c, hu0D⟩
          have hd_le : (d : ℝ) ≤ R / 128 := by nlinarith
          have htri := norm_add_le (w0 - u0) u0; rw [sub_add_cancel] at htri; linarith
        let r0 : ℝ := (1 / 2 : ℝ) * ((gridLayer d (by omega) K q - 1 : ℕ) : ℝ)
        have hbi_q := hbi hN hx U w0 ((extBox_measurableSet d w0 1).inter hD_meas) hsub_cb hw0_lt OutSph (by positivity : 0 ≤ r0)
          fun u hu j hj => by
            have hle := hlay q hq u hu; rw [mul_one] at hle
            exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans
              (micro_dist_ge_half_boxDistIn hd (by omega) U hdW hz0 hW1 hu.2 (Finset.mem_filter.mp hj).2)
        rwa [show -r0 ^ 2 / 4 = -(1 / 16 : ℝ) * (((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) ^ 2) by dsimp [r0]; ring] at hbi_q
      · rw [Set.not_nonempty_iff_eq_empty.mp hne_q, setIntegral_empty]; positivity
    exact (h1.trans (Finset.sum_le_sum hcell)).trans (by rw [← Finset.mul_sum]; linarith [mul_le_mul_of_nonneg_left hsum_grid_exp hCbi_pos.le])
  have hSum_pts : ∑ p ∈ Finset.univ.filter (fun p : Fin (chartCard d hd U N x) => chartPts d hd U N x p ∈ D),
      |P_near (chartPts d hd U N x p)| ≤ C_sum_tot * W ^ (d - 1) := by
    have hdisc_pt : ∀ p : Fin (chartCard d hd U N x), chartPts d hd U N x p ∈ D →
        P_disc (chartPts d hd U N x p) ≤
          C_disc_pt * Real.exp (-(1 / 16 : ℝ) * (boxDistIn d (by omega) z0 W (chartPts d hd U N x p)) ^ 2) := fun p hpD => by
      let jp : Fin N := (chartEquiv d hd U N x p).1
      have hea_eq : eaUnit d hd U (R⁻¹ • chartPts d hd U N x p) = (x jp).1 := chartPts_eaUnit d N hd (by omega) U x p
      have hjp_in : x jp ∈ D_sph := ⟨R⁻¹ • chartPts d hd U N x p, ⟨chartPts d hd U N x p, hpD, rfl⟩, hea_eq⟩
      have hpt : ∀ j ∈ OutSph, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖eaUnit d hd U (R⁻¹ • chartPts d hd U N x p) - (x j).1‖) ≤
          (Cg * (c_sep d) ^ (-((d : ℝ) - 1)) * Real.exp (-(1 / 16 : ℝ) * (boxDistIn d (by omega) z0 W (chartPts d hd U N x p)) ^ 2)) *
            Real.exp (-(1 / 4 : ℝ) * (R * ‖(x jp).1 - (x j).1‖) ^ 2) := fun j hj => by
        rw [hea_eq]; have hj_out : x j ∉ D_sph := (Finset.mem_filter.mp hj).2
        have hRc : c_sep d ≤ R * ‖(x jp).1 - (x j).1‖ := by
          have hh := hScale_pos (d := d) (N := N) (by omega)
          have hne : jp ≠ j := fun h => hj_out (h ▸ hjp_in)
          have h1 := mul_le_mul_of_nonneg_left (minimizer_separation hd hN hx hne) hR.le
          have hc' : R * (c_sep d * hScale d N) = c_sep d := by
            dsimp [R, R_scale]; rw [mul_left_comm, inv_mul_cancel₀ hh.ne', mul_one]
          linarith
        have hRd := hea_eq ▸ micro_dist_ge_half_boxDistIn hd (by omega) U hdW hz0 hW1 hpD hj_out
        have hgb := hCg 1 zero_lt_one (R * ‖(x jp).1 - (x j).1‖) (lt_of_lt_of_le hc_pos hRc); simp only [one_pow, mul_one] at hgb
        have hexp : Real.exp (-(R * ‖(x jp).1 - (x j).1‖) ^ 2 / 2) ≤
            Real.exp (-(1 / 16 : ℝ) * (boxDistIn d (by omega) z0 W (chartPts d hd U N x p)) ^ 2) *
              Real.exp (-(1 / 4 : ℝ) * (R * ‖(x jp).1 - (x j).1‖) ^ 2) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          nlinarith [pow_le_pow_left₀ (mul_nonneg (by norm_num) (boxDistIn_nonneg (by omega) hpD)) hRd 2]
        exact (hgb.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc_pos hRc (by linarith)) hCg_pos.le)
          hexp (Real.exp_pos _).le (by positivity))).trans_eq (by ring)
      calc P_disc (chartPts d hd U N x p)
          ≤ (Cg * (c_sep d) ^ (-((d : ℝ) - 1)) * Real.exp (-(1 / 16 : ℝ) * (boxDistIn d (by omega) z0 W (chartPts d hd U N x p)) ^ 2)) *
              ∑ j ∈ OutSph, Real.exp (-(1 / 4 : ℝ) * (R * ‖(x jp).1 - (x j).1‖) ^ 2) :=
            (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ _ := (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le).trans
            (hse hN hx (x jp))) (by positivity)).trans_eq (by dsimp [C_disc_pt]; ring)
    let Act := Finset.univ.filter (fun p : Fin (chartCard d hd U N x) => chartPts d hd U N x p ∈ D)
    let cellPts : (Fin d → ℕ) → Finset (Fin (chartCard d hd U N x)) := fun q => Act.filter fun p => chartPts d hd U N x p ∈ gridCell d z0 1 q
    have hcov_act : Act ⊆ Grid.biUnion cellPts := fun p hp => by
      obtain ⟨q, hq, hqc⟩ := hcov (chartPts d hd U N x p) (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hp, hqc⟩⟩
    have hsep := chartPts_separation hd hN U hx
    have hcell_sum : ∀ q ∈ Grid, ∑ p ∈ cellPts q, |P_near (chartPts d hd U N x p)| ≤
        ((C_disc_pt + C_z) * C_ball_pt) * Real.exp (-(1 / 16 : ℝ) * (((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) ^ 2)) := fun q hq => by
      let w0 : Ed d := WithLp.toLp 2 fun i => z0.ofLp i + (q i : ℝ) * 1
      have hcard_q : ((cellPts q).card : ℝ) ≤ C_ball_pt := by
        have hsub : cellPts q ⊆ Finset.univ.filter fun p => ‖chartPts d hd U N x p - w0‖ ≤ (d : ℝ) := fun p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
            simpa [Metric.mem_closedBall, dist_eq_norm] using
              extBox_subset_closedBall d (by omega) w0 zero_le_one (Finset.mem_filter.mp hp).2⟩
        refine (by exact_mod_cast Finset.card_le_card hsub : ((cellPts q).card : ℝ) ≤ _).trans
          ((separated_ball_card_le (half_pos hc_pos) hsep w0 (by positivity)).trans_eq ?_)
        dsimp [C_ball_pt]; congr 1; field_simp [hc_pos.ne']; ring
      have hpt_q : ∀ p ∈ cellPts q, |P_near (chartPts d hd U N x p)| ≤
          (C_disc_pt + C_z) * Real.exp (-(1 / 16 : ℝ) * (((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) ^ 2)) := fun p hp => by
        have hpD : chartPts d hd U N x p ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hle := hlay q hq (chartPts d hd U N x p) ⟨(Finset.mem_filter.mp hp).2, hpD⟩; rw [mul_one] at hle
        have habs_p : |P_near (chartPts d hd U N x p)| ≤ (C_disc_pt + C_z) *
            Real.exp (-(1 / 16 : ℝ) * (boxDistIn d (by omega) z0 W (chartPts d hd U N x p)) ^ 2) := by
          rw [hP_eq]; have h1 : |P_disc (chartPts d hd U N x p) - P_cont (chartPts d hd U N x p)| ≤
              P_disc (chartPts d hd U N x p) + P_cont (chartPts d hd U N x p) := by
            rw [abs_le]; constructor <;> linarith [hPd_nn (chartPts d hd U N x p), hPc_nn (chartPts d hd U N x p)]
          linarith [hdisc_pt p hpD, hPc_dec (chartPts d hd U N x p) hpD]
        exact habs_p.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2]))
          (by dsimp [C_disc_pt]; positivity))
      calc _ ≤ ((cellPts q).card : ℝ) * ((C_disc_pt + C_z) * Real.exp (-(1 / 16 : ℝ) * (((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) ^ 2))) := by
            refine (Finset.sum_le_sum hpt_q).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_right hcard_q (by dsimp [C_disc_pt]; positivity)).trans_eq (by ring)
    calc ∑ p ∈ Act, |P_near (chartPts d hd U N x p)|
        ≤ ∑ p ∈ Grid.biUnion cellPts, |P_near (chartPts d hd U N x p)| := Finset.sum_le_sum_of_subset_of_nonneg hcov_act fun _ _ _ => abs_nonneg _
      _ ≤ ∑ q ∈ Grid, ∑ p ∈ cellPts q, |P_near (chartPts d hd U N x p)| := finset_sum_biUnion_le fun _ => abs_nonneg _
      _ ≤ ((C_disc_pt + C_z) * C_ball_pt) * ∑ q ∈ Grid, Real.exp (-(1 / 16 : ℝ) * (((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) ^ 2)) :=
          (Finset.sum_le_sum hcell_sum).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ C_sum_tot * W ^ (d - 1) := (mul_le_mul_of_nonneg_left hsum_grid_exp (by dsimp [C_disc_pt, C_ball_pt]; positivity)).trans_eq (by dsimp [C_sum_tot]; ring)
  have hL1 : ∫ u in D, |P_near u| ∂volume ≤ C_int * W ^ (d - 1) := by
    calc _ ≤ ∫ u in D, (P_disc u + P_cont u) ∂volume := setIntegral_mono_on hPn_int.abs (hPd_int.add hPc_int) hD_meas fun u _ => by
            rw [hP_eq, abs_le]; constructor <;> linarith [hPd_nn u, hPc_nn u]
      _ = (∫ u in D, P_disc u ∂volume) + ∫ u in D, P_cont u ∂volume := integral_add hPd_int hPc_int
      _ ≤ C_int * W ^ (d - 1) := by dsimp [C_int]; linarith
  have hCz_le : C_z ≤ C_near := le_max_left _ _
  have hCint_le : C_int ≤ C_near := (le_max_left _ _).trans (le_max_right _ _)
  have hCtot_le : C_sum_tot + ρ_sph d * C_int ≤ C_near := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hPn_int, fun u hu => by change -C_near ≤ P_near u; rw [hP_eq]; linarith [hPd_nn u, hPc_le u hu],
    hL1.trans (mul_le_mul_of_nonneg_right hCint_le (by positivity)), ?_⟩
  have hsigned : |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D P_near| ≤
      (∑ p ∈ Finset.univ.filter (fun p : Fin (chartCard d hd U N x) => chartPts d hd U N x p ∈ D), |P_near (chartPts d hd U N x p)|) +
        ρ_sph d * ∫ u in D, |P_near u| ∂volume := by
    unfold eucSigned
    have h1 := abs_sub (∑ p ∈ (letI := Classical.decPred (fun p : Fin (chartCard d hd U N x) => chartPts d hd U N x p ∈ D);
      Finset.univ.filter (fun p => chartPts d hd U N x p ∈ D)), P_near (chartPts d hd U N x p)) (ρ_sph d * ∫ u in D, P_near u ∂volume)
    rw [abs_mul, abs_of_pos hρ_pos] at h1
    have h2 : |∑ p ∈ (letI := Classical.decPred (fun p : Fin (chartCard d hd U N x) => chartPts d hd U N x p ∈ D);
        Finset.univ.filter (fun p => chartPts d hd U N x p ∈ D)), P_near (chartPts d hd U N x p)| ≤
        ∑ p ∈ Finset.univ.filter (fun p : Fin (chartCard d hd U N x) => chartPts d hd U N x p ∈ D), |P_near (chartPts d hd U N x p)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr (by ext p; simp) fun _ _ => rfl)
    have h3 : |∫ u in D, P_near u ∂volume| ≤ ∫ u in D, |P_near u| ∂volume := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm P_near
    exact h1.trans (add_le_add h2 (mul_le_mul_of_nonneg_left h3 hρ_pos.le))
  exact hsigned.trans (by nlinarith [show (0 : ℝ) ≤ W ^ (d - 1) by positivity])

/-! ### Section 3.5: Dyadic Bounds, Smooth Calculus, Radial Cutoffs, and Kernel Splitting -/

lemma dyadic_clog_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h2 : a ≤ 2 * b) :
    let k := Nat.clog 2 ⌈b / a⌉₊
    b ≤ (2 : ℝ) ^ k * a ∧ (2 : ℝ) ^ k * a ≤ 2 * b := by
  intro k
  by_cases hba : b ≤ a
  · have hle1 : ⌈b / a⌉₊ ≤ 1 := Nat.ceil_le.mpr (by rw [Nat.cast_one]; exact (div_le_one ha).mpr hba)
    have hge1 : 1 ≤ ⌈b / a⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hb ha)).ne'
    have hceq : ⌈b / a⌉₊ = 1 := by omega
    have hk0 : k = 0 := by dsimp [k]; rw [hceq]; simp
    rw [hk0, pow_zero, one_mul]; exact ⟨hba, h2⟩
  · push Not at hba
    have hge : b ≤ (2 : ℝ) ^ k * a := by
      have h1 : (⌈b / a⌉₊ : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_pow_clog (by norm_num) _
      have h2' := (div_le_iff₀ ha).mp ((Nat.le_ceil _).trans h1)
      linarith
    have hceil_gt1 : 1 < ⌈b / a⌉₊ := by
      by_contra hle; push Not at hle
      have hle' : b / a ≤ 1 := by
        have := Nat.le_ceil (b / a)
        have hcast : (⌈b / a⌉₊ : ℝ) ≤ 1 := by exact_mod_cast hle
        linarith
      linarith [(div_le_one ha).mp hle']
    have hk_pos : 1 ≤ k := by
      by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0
      have := Nat.le_pow_clog (by norm_num : 1 < 2) ⌈b / a⌉₊
      change ⌈b / a⌉₊ ≤ 2 ^ k at this; rw [h0, pow_zero] at this; omega
    have hnat : 2 ^ (k - 1) ≤ ⌈b / a⌉₊ - 1 := Nat.le_sub_one_of_lt (Nat.pow_pred_clog_lt_self 2 hceil_gt1)
    have hcast : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ ((⌈b / a⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ ⌈b / a⌉₊), Nat.cast_one] at hcast
    have hlt' : (2 : ℝ) ^ (k - 1) < b / a :=
      lt_of_le_of_lt hcast (by linarith [Nat.ceil_lt_add_one (div_nonneg hb.le ha.le)])
    have hmul := (lt_div_iff₀ ha).mp hlt'
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk_pos]
    exact ⟨hge, by rw [hpow]; linarith⟩

lemma exp_neg_div_le {a c₁ c₂ : ℝ} (ha : 0 ≤ a) (hc1 : 0 < c₁) (hc : c₁ ≤ c₂) :
    Real.exp (-a / c₁) ≤ Real.exp (-a / c₂) :=
  Real.exp_le_exp.mpr (by rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left ha hc1 hc)

lemma norm_fderiv_fderiv_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (f : E₁ → E₂) (x : E₁) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]

lemma norm_iteratedFDeriv_comp_two_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H : E₂ → ℝ} {g : E₁ → E₂} {u : E₁}
    (hH : ContDiffAt ℝ 2 H (g u)) (hg : ContDiffAt ℝ 2 g u)
    {H1 H2 G1 G2 : ℝ} (hH1 : ‖fderiv ℝ H (g u)‖ ≤ H1)
    (hH2 : ‖fderiv ℝ (fderiv ℝ H) (g u)‖ ≤ H2)
    (hG1 : ‖fderiv ℝ g u‖ ≤ G1) (hG2 : ‖fderiv ℝ (fderiv ℝ g) u‖ ≤ G2)
    (hH1_nn : 0 ≤ H1) (hH2_nn : 0 ≤ H2) (hG1_nn : 0 ≤ G1) (_hG2_nn : 0 ≤ G2) :
    ‖iteratedFDeriv ℝ 2 (H ∘ g) u‖ ≤ H1 * G2 + H2 * G1 ^ 2 := by
  have hfd_eq : fderiv ℝ (H ∘ g) =ᶠ[𝓝 u] fun z => (fderiv ℝ H (g z)).comp (fderiv ℝ g z) := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (hH.eventually (by decide)),
      hg.eventually (by decide)] with z hHz hgz
    have hHz' : ContDiffAt ℝ 2 H (g z) := hHz
    exact ((hHz'.differentiableAt (by norm_num)).hasFDerivAt.comp z
      (hgz.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hH1_cd : ContDiffAt ℝ 1 (fderiv ℝ H) (g u) := hH.fderiv_right (m := 1) (by norm_num)
  have hg1_cd : ContDiffAt ℝ 1 (fderiv ℝ g) u := hg.fderiv_right (m := 1) (by norm_num)
  have hdf_at : DifferentiableAt ℝ (fun z => fderiv ℝ H (g z)) u :=
    (hH1_cd.differentiableAt one_ne_zero).comp u (hg.differentiableAt (by norm_num))
  have hfd2 : fderiv ℝ (fderiv ℝ (H ∘ g)) u =
      (fderiv ℝ H (g u)).compL ℝ E₁ E₂ ℝ ∘L fderiv ℝ (fderiv ℝ g) u +
      ((ContinuousLinearMap.compL ℝ E₁ E₂ ℝ).flip (fderiv ℝ g u)) ∘L
        fderiv ℝ (fun z => fderiv ℝ H (g z)) u :=
    ((hdf_at.hasFDerivAt.clm_comp (hg1_cd.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq hfd_eq).fderiv
  have hchain : fderiv ℝ (fun z => fderiv ℝ H (g z)) u =
      (fderiv ℝ (fderiv ℝ H) (g u)).comp (fderiv ℝ g u) :=
    ((hH1_cd.differentiableAt one_ne_zero).hasFDerivAt.comp u (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [← norm_fderiv_fderiv_eq, hfd2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  have ht1 : ‖(fderiv ℝ H (g u)).comp (fderiv ℝ (fderiv ℝ g) u v)‖ ≤ H1 * G2 * ‖v‖ :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((fderiv ℝ (fderiv ℝ g) u).le_opNorm v) (norm_nonneg _))).trans
      ((mul_le_mul hH1 (mul_le_mul_of_nonneg_right hG2 (norm_nonneg v)) (by positivity) hH1_nn).trans_eq (by ring))
  have ht2 : ‖(fderiv ℝ (fun z => fderiv ℝ H (g z)) u v).comp (fderiv ℝ g u)‖ ≤ H2 * G1 ^ 2 * ‖v‖ := by
    rw [hchain]
    calc _ ≤ (‖fderiv ℝ (fderiv ℝ H) (g u)‖ * (‖fderiv ℝ g u‖ * ‖v‖)) * ‖fderiv ℝ g u‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
            (((fderiv ℝ (fderiv ℝ H) (g u)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((fderiv ℝ g u).le_opNorm v) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ (H2 * (G1 * ‖v‖)) * G1 :=
          mul_le_mul (mul_le_mul hH2 (mul_le_mul_of_nonneg_right hG1 (norm_nonneg v)) (by positivity) hH2_nn)
            hG1 (norm_nonneg _) (by positivity)
      _ = H2 * G1 ^ 2 * ‖v‖ := by ring
  exact (norm_add_le _ _).trans (by linarith)

def unitBump (m : ℕ) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  1 - Real.smoothTransition ((inner ℝ w w - 1) / 3)

def radCut {m : ℕ} (z0 : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  unitBump m (r⁻¹ • (u - z0))

lemma radCut_bound_exists (m : ℕ) :
    ∃ C_ψ : ℝ, 1 ≤ C_ψ ∧ ∀ (z0 : EuclideanSpace ℝ (Fin m)) {r : ℝ}, 0 < r →
      ContDiff ℝ (⊤ : ℕ∞) (radCut z0 r) ∧
      (∀ u, 0 ≤ radCut z0 r u ∧ radCut z0 r u ≤ 1) ∧
      (∀ u, ‖u - z0‖ ≤ r → radCut z0 r u = 1) ∧
      (∀ u, 2 * r ≤ ‖u - z0‖ → radCut z0 r u = 0) ∧
      (∀ k ≤ 2, ∀ u, ‖iteratedFDeriv ℝ k (radCut z0 r) u‖ ≤ C_ψ * r ^ (-(k : ℤ))) := by
  have hψ_s : ContDiff ℝ (⊤ : ℕ∞) (unitBump m) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_id.inner ℝ contDiff_id).sub contDiff_const).div_const 3))
  have hψ_zero : ∀ w : EuclideanSpace ℝ (Fin m), 2 ≤ ‖w‖ → unitBump m w = 0 := fun w hw => by
    unfold unitBump; rw [real_inner_self_eq_norm_sq, Real.smoothTransition.one_of_one_le (by nlinarith), sub_self]
  have hexM : ∀ k : ℕ, ∃ M : ℝ, ∀ w : EuclideanSpace ℝ (Fin m), ‖iteratedFDeriv ℝ k (unitBump m) w‖ ≤ M := fun k => by
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 3).exists_bound_of_continuousOn
      ((hψ_s.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedFDeriv le_rfl).continuousOn
    refine ⟨max M0 0, fun w => ?_⟩
    by_cases hw : ‖w‖ ≤ 3
    · exact (hM0 w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)).trans (le_max_left _ _)
    · push Not at hw
      have hw2 : w ∈ {y : EuclideanSpace ℝ (Fin m) | (2 : ℝ) < ‖y‖} := by show (2 : ℝ) < ‖w‖; linarith
      have hev : unitBump m =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw2] with y hy
        exact hψ_zero y (le_of_lt hy)
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]; exact le_max_right _ _
  choose Mk hMk using hexM
  let C_ψ : ℝ := max 1 (max (Mk 0) (max (Mk 1) (Mk 2)))
  refine ⟨C_ψ, le_max_left _ _, fun z0 {r} hr => ?_⟩
  have haff : ∀ u : EuclideanSpace ℝ (Fin m),
      r⁻¹ • (u - z0) = ((r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ _) u + (-r⁻¹ • z0) := fun u => by
    change r⁻¹ • (u - z0) = r⁻¹ • u + (-r⁻¹ • z0); rw [smul_sub, sub_eq_add_neg, neg_smul]
  refine ⟨hψ_s.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹),
    fun u => by
      simp only [radCut, unitBump]
      exact ⟨by linarith [Real.smoothTransition.le_one ((inner ℝ (r⁻¹ • (u - z0)) (r⁻¹ • (u - z0)) - 1) / 3)],
             by linarith [Real.smoothTransition.nonneg ((inner ℝ (r⁻¹ • (u - z0)) (r⁻¹ • (u - z0)) - 1) / 3)]⟩,
    fun u hu => by
      unfold radCut unitBump; rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      have hle : r⁻¹ * ‖u - z0‖ ≤ 1 := by rw [inv_mul_le_iff₀ hr]; linarith
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg (u - z0))]), sub_zero],
    fun u hu => hψ_zero _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), le_inv_mul_iff₀ hr]; linarith),
    fun k hk u => ?_⟩
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := (r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ _
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun v => unitBump m (v + (-r⁻¹ • z0))) := hψ_s.comp (contDiff_id.add contDiff_const)
  rw [show radCut z0 r = (fun v => unitBump m (v + (-r⁻¹ • z0))) ∘ L from funext fun v => by
      simp only [Function.comp_apply, radCut]; rw [← haff v],
    L.iteratedFDeriv_comp_right hshift u (by simp), iteratedFDeriv_comp_add_right]
  have hL : ‖L‖ ≤ r⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le) fun v => by
    simp [L, norm_smul, abs_of_pos hr]
  have hMk_le : Mk k ≤ C_ψ := by
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [C_ψ]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact mul_le_mul ((hMk k _).trans hMk_le) (pow_le_pow_left₀ (norm_nonneg _) hL k) (pow_nonneg (norm_nonneg _) k) (by positivity)

lemma norm_iteratedFDeriv_mul_pt_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s)
    (hf_bd : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j f x‖ ≤ A * s ^ (-(j : ℤ)))
    (hg_bd : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j g x‖ ≤ B * s ^ (-(j : ℤ)))
    {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ 4 * A * B * s ^ (-(k : ℤ)) := by
  have hf0 : |f x| ≤ A := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hf_bd 0 (by omega)
  have hg0 : |g x| ≤ B := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hg_bd 0 (by omega)
  have hf1 : ‖fderiv ℝ f x‖ ≤ A * s⁻¹ := by simpa [norm_iteratedFDeriv_one, zpow_neg, zpow_one] using hf_bd 1 (by omega)
  have hg1 : ‖fderiv ℝ g x‖ ≤ B * s⁻¹ := by simpa [norm_iteratedFDeriv_one, zpow_neg, zpow_one] using hg_bd 1 (by omega)
  have hf2 : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ A * s ^ (-(2 : ℤ)) := by simpa [norm_fderiv_fderiv_eq] using hf_bd 2 (by omega)
  have hg2 : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ B * s ^ (-(2 : ℤ)) := by simpa [norm_fderiv_fderiv_eq] using hg_bd 2 (by omega)
  have hfd_eq : fderiv ℝ (fun y => f y * g y) =ᶠ[𝓝 x] fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with y hfy hgy
    have hfy' : ContDiffAt ℝ 2 f y := hfy
    have hgy' : ContDiffAt ℝ 2 g y := hgy
    exact ((hfy'.differentiableAt (by norm_num)).hasFDerivAt.mul (hgy'.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hk_c : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_c with rfl | rfl | rfl
  · simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    have := mul_le_mul hf0 hg0 (abs_nonneg _) hA; nlinarith [mul_nonneg hA hB]
  · rw [norm_iteratedFDeriv_one, hfd_eq.self_of_nhds, Nat.cast_one, zpow_neg, zpow_one]
    have ht1 : ‖f x • fderiv ℝ g x‖ ≤ A * B * s⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul hf0 hg1 (norm_nonneg _) hA).trans_eq (by ring)
    have ht2 : ‖g x • fderiv ℝ f x‖ ≤ A * B * s⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul hg0 hf1 (norm_nonneg _) hB).trans_eq (by ring)
    exact (norm_add_le _ _).trans (by nlinarith [show 0 ≤ A * B * s⁻¹ by positivity])
  · rw [← norm_fderiv_fderiv_eq]
    have hd1 := (hf.differentiableAt (by norm_num)).hasFDerivAt.smul
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hd2 := (hg.differentiableAt (by norm_num)).hasFDerivAt.smul
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    rw [((hd1.add hd2).congr_of_eventuallyEq hfd_eq).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have hsm : ∀ (c : ℝ) (L : V →L[ℝ] V →L[ℝ] ℝ) (L1 L2 : V →L[ℝ] ℝ) (C0 C2 C1a C1b : ℝ),
        0 ≤ C0 → 0 ≤ C1a → |c| ≤ C0 → ‖L‖ ≤ C2 → ‖L1‖ ≤ C1a → ‖L2‖ ≤ C1b →
        ‖c • L v + L1 v • L2‖ ≤ (C0 * C2 + C1a * C1b) * ‖v‖ := fun c L L1 L2 C0 C2 C1a C1b hC0 hC1a hc hL hL1 hL2 => by
      have ha : ‖c • L v‖ ≤ C0 * C2 * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hc ((L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg v))) (norm_nonneg _) hC0).trans_eq (by ring)
      have hb : ‖L1 v • L2‖ ≤ C1a * C1b * ‖v‖ := by
        rw [norm_smul]
        exact (mul_le_mul ((L1.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL1 (norm_nonneg v))) hL2 (norm_nonneg _) (mul_nonneg hC1a (norm_nonneg v))).trans_eq (by ring)
      exact (norm_add_le _ _).trans (by linarith)
    have ht1 := hsm (f x) (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ f x) (fderiv ℝ g x) A (B * s ^ (-(2 : ℤ))) (A * s⁻¹) (B * s⁻¹)
      hA (by positivity) hf0 hg2 hf1 hg1
    have ht2 := hsm (g x) (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ g x) (fderiv ℝ f x) B (A * s ^ (-(2 : ℤ))) (B * s⁻¹) (A * s⁻¹)
      hB (by positivity) hg0 hf2 hg1 hf1
    have hsq : s⁻¹ * s⁻¹ = s ^ (-(2 : ℤ)) := by rw [zpow_neg, zpow_two, mul_inv]
    have hsum1 : (A * (B * s ^ (-(2 : ℤ))) + A * s⁻¹ * (B * s⁻¹)) = 2 * A * B * s ^ (-(2 : ℤ)) := by
      rw [show A * s⁻¹ * (B * s⁻¹) = A * B * (s⁻¹ * s⁻¹) by ring, hsq]; ring
    have hsum2 : (B * (A * s ^ (-(2 : ℤ))) + B * s⁻¹ * (A * s⁻¹)) = 2 * A * B * s ^ (-(2 : ℤ)) := by
      rw [show B * s⁻¹ * (A * s⁻¹) = A * B * (s⁻¹ * s⁻¹) by ring, hsq]; ring
    rw [hsum1] at ht1; rw [hsum2] at ht2
    simp only [Nat.cast_ofNat]
    exact (norm_add_le _ _).trans (by linarith)

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotential

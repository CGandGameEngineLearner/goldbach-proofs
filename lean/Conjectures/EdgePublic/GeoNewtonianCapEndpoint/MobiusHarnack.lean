import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint

/-! ### Cylindrical slice formula and exact Möbius change of variables on `S^d` -/

/-- Inverse of `splitME d`: builds a unit vector on `S^d` from `(u, ω) ∈ (-1, 1) × S^{d-1}`. -/
def cylMap (d : ℕ) (u : ℝ) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Sphere d :=
  if hu : u ∈ Ioo (-1 : ℝ) 1 then
    ⟨(splitME d).symm (u, Real.sqrt (1 - u ^ 2) • ω.1), by
      simp only [Sphere, Metric.mem_sphere, dist_zero_right]
      have hsq := splitME_norm_sq ((splitME d).symm (u, Real.sqrt (1 - u ^ 2) • ω.1))
      rw [(splitME d).apply_symm_apply] at hsq
      have hω : ‖ω.1‖ = 1 := by simp
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hω, mul_one,
        Real.sq_sqrt (by nlinarith [hu.1, hu.2])] at hsq
      have h1 : ‖(splitME d).symm (u, Real.sqrt (1 - u ^ 2) • ω.1)‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg ((splitME d).symm (u, Real.sqrt (1 - u ^ 2) • ω.1))]⟩
  else e0 d

lemma cylMap_apply_splitME {d : ℕ} {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    splitME d (cylMap d u ω).1 = (u, Real.sqrt (1 - u ^ 2) • ω.1) := by
  simp [cylMap, hu]

lemma measurable_cylMap (d : ℕ) :
    Measurable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => cylMap d p.1 p.2) := by
  have h1 : Measurable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      (splitME d).symm (p.1, Real.sqrt (1 - p.1 ^ 2) • p.2.1)) :=
    (splitME d).symm.measurable.comp (measurable_fst.prodMk
      ((Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_fst.pow_const 2))).smul
        (continuous_subtype_val.measurable.comp measurable_snd)))
  have hset : MeasurableSet {p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | p.1 ∈ Ioo (-1 : ℝ) 1} :=
    measurableSet_Ioo.preimage measurable_fst
  have hval : (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (cylMap d p.1 p.2).1) =
      Set.piecewise {p | p.1 ∈ Ioo (-1 : ℝ) 1}
        (fun p => (splitME d).symm (p.1, Real.sqrt (1 - p.1 ^ 2) • p.2.1))
        (fun _ => (e0 d).1) := by
    funext p
    by_cases hp : p.1 ∈ Ioo (-1 : ℝ) 1
    · simp only [cylMap, Set.piecewise, mem_ofPred_eq, hp, ↓reduceDIte, ↓reduceIte]
    · simp only [cylMap, Set.piecewise, mem_ofPred_eq, hp, ↓reduceDIte, ↓reduceIte]
  have hval_m : Measurable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (cylMap d p.1 p.2).1) := by
    rw [hval]
    exact h1.piecewise hset measurable_const
  exact hval_m.subtype_mk

/-- Exact cylindrical slice formula for `lintegral` on `S^d` (`d ≥ 2`). -/
theorem lintegral_sphere_cylindrical {d : ℕ} (hd : 2 ≤ d)
    (f : Sphere d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : Sphere d, f y ∂(σ d) =
      (zonalNorm d)⁻¹ *
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)⁻¹ *
        ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫⁻ u in Ioo (-1 : ℝ) 1, f (cylMap d u ω) *
            ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  let S_d1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let normSph : E d → Sphere d := fun x =>
    if hx : x = 0 then e0 d else
      ⟨‖x‖⁻¹ • x, by
        simp [Sphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  have hnormSph_meas : Measurable normSph := by
    have hval : (fun x : E d => (normSph x).1) =
        Set.piecewise {(0 : E d)} (fun _ => (e0 d).1) (fun x => ‖x‖⁻¹ • x) := by
      funext x
      by_cases hx : x = 0
      · simp [normSph, Set.piecewise, hx]
      · simp [normSph, Set.piecewise, hx]
    have hval_m : Measurable (fun x : E d => (normSph x).1) := by
      rw [hval]
      exact measurable_const.piecewise (measurableSet_singleton 0)
        ((continuous_norm.measurable.inv).smul measurable_id)
    exact hval_m.subtype_mk
  let F : E d → ℝ≥0∞ := fun x => f (normSph x) * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2))
  -- LHS via spherical polar coordinates on `E d`
  have hlhs : ∫⁻ x : E d, F x ∂volume =
      (∫⁻ y : Sphere d, f y ∂(volume : Measure (E d)).toSphere) * gaussMoment d := by
    have hmp := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
    have h0 : ∫⁻ x : E d, F x ∂volume =
        ∫⁻ x : ({(0 : E d)}ᶜ : Set (E d)), F x.1 ∂(volume.comap Subtype.val) := by
      conv_lhs => rw [← restrict_compl_singleton (μ := (volume : Measure (E d))) (a := (0 : E d))]
      exact (lintegral_subtype_comap (measurableSet_singleton (0 : E d)).compl F).symm
    rw [h0]
    let H : Sphere d × Ioi (0 : ℝ) → ℝ≥0∞ :=
      fun p => f p.1 * ENNReal.ofReal (Real.exp (-p.2.1 ^ 2))
    have hHmeas : Measurable H := (hf.comp measurable_fst).mul (by fun_prop)
    have hcomp : ∀ x : ({(0 : E d)}ᶜ : Set (E d)),
        H (homeomorphUnitSphereProd (E d) x) = F x.1 := by
      intro x
      have hx0 : x.1 ≠ 0 := x.2
      dsimp [H, F]
      congr 1
      · congr 1
        apply Subtype.ext
        simp [normSph, hx0, homeomorphUnitSphereProd_apply_fst_coe]
      · simp [homeomorphUnitSphereProd_apply_snd_coe]
    simp_rw [← hcomp]
    rw [hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) H,
      lintegral_prod H hHmeas.aemeasurable]
    have hdim : Module.finrank ℝ (E d) - 1 = d := by rw [finrank_euclideanSpace_fin]; omega
    rw [hdim]
    have hinner : ∀ y : Sphere d,
        ∫⁻ r : Ioi (0 : ℝ), H (y, r) ∂Measure.volumeIoiPow d = f y * gaussMoment d := by
      intro y
      dsimp [H]
      have hmexp : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (-r.1 ^ 2))) := by fun_prop
      have hmpow : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ d)) := by fun_prop
      rw [lintegral_const_mul _ hmexp]
      congr 1
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀
        hmpow.aemeasurable hmexp.aemeasurable]
      simp only [Pi.mul_apply]
      rw [lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r ^ d) * ENNReal.ofReal (Real.exp (-r ^ 2)))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg hr.out.le d)]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hf]
  -- RHS via `splitME` and polar on `EuclideanSpace ℝ (Fin d)`
  let F' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p => F ((splitME d).symm p)
  have hF'meas : Measurable F' :=
    ((hf.comp hnormSph_meas).mul (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (continuous_norm.measurable.pow_const 2).neg))).comp
      (splitME d).symm.measurable
  have hrhs1 : ∫⁻ x : E d, F x ∂volume = ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin d), F' p ∂(volume.prod volume) := by
    have heq : ∀ x : E d, F x = F' (splitME d x) := fun x => by
      dsimp [F']; rw [(splitME d).symm_apply_apply]
    simp_rw [heq]
    exact (measurePreserving_splitME d).lintegral_comp_emb (splitME d).measurableEmbedding F'
  rw [lintegral_prod F' hF'meas.aemeasurable] at hrhs1
  -- Polar on the `ℝ^d` factor for each `t0`
  let G : ℝ × S_d1 × ℝ → ℝ≥0∞ := fun q =>
    f (cylMap d (q.1 / Real.sqrt (q.1 ^ 2 + q.2.2 ^ 2)) q.2.1) *
      ENNReal.ofReal (q.2.2 ^ (d - 1) * Real.exp (-(q.1 ^ 2 + q.2.2 ^ 2)))
  have hGmeas : Measurable G := by
    have hq1 : Measurable (fun q : ℝ × S_d1 × ℝ => q.1) := measurable_fst
    have hqω : Measurable (fun q : ℝ × S_d1 × ℝ => q.2.1) := measurable_fst.comp measurable_snd
    have hqρ : Measurable (fun q : ℝ × S_d1 × ℝ => q.2.2) := measurable_snd.comp measurable_snd
    have hsq := (hq1.pow_const 2).add (hqρ.pow_const 2)
    have hu := hq1.div (Real.continuous_sqrt.measurable.comp hsq)
    exact (hf.comp ((measurable_cylMap d).comp (hu.prodMk hqω))).mul
      (ENNReal.measurable_ofReal.comp ((hqρ.pow_const (d - 1)).mul
        (Real.continuous_exp.measurable.comp hsq.neg)))
  have hpolar_t0 : ∀ t0 : ℝ,
      ∫⁻ x' : EuclideanSpace ℝ (Fin d), F' (t0, x') ∂volume =
      ∫⁻ ω : S_d1, (∫⁻ ρ in Ioi (0 : ℝ), G (t0, ω, ρ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
    intro t0
    have hmp' := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_homeomorphUnitSphereProd
    have h0 : ∫⁻ x' : EuclideanSpace ℝ (Fin d), F' (t0, x') ∂volume =
        ∫⁻ x' : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _),
          F' (t0, x'.1) ∂(volume.comap Subtype.val) := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
      conv_lhs =>
        rw [← restrict_compl_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (a := 0)]
      exact (lintegral_subtype_comap (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl
        (fun x' => F' (t0, x'))).symm
    rw [h0]
    let H' : S_d1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun q =>
      f (cylMap d (t0 / Real.sqrt (t0 ^ 2 + q.2.1 ^ 2)) q.1) *
        ENNReal.ofReal (Real.exp (-(t0 ^ 2 + q.2.1 ^ 2)))
    have hH'meas : Measurable H' := by
      have hω : Measurable (fun q : S_d1 × Ioi (0 : ℝ) => q.1) := measurable_fst
      have hρ : Measurable (fun q : S_d1 × Ioi (0 : ℝ) => q.2.1) :=
        continuous_subtype_val.measurable.comp measurable_snd
      have hsq := (hρ.pow_const 2).const_add (t0 ^ 2)
      exact (hf.comp ((measurable_cylMap d).comp ((measurable_const.div (Real.continuous_sqrt.measurable.comp hsq)).prodMk hω))).mul
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hsq.neg))
    have hcomp' : ∀ x' : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _),
        H' (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) x') = F' (t0, x'.1) := by
      intro x'
      have hx'ne : x'.1 ≠ 0 := x'.2
      have hρpos : 0 < ‖x'.1‖ := norm_pos_iff.mpr hx'ne
      let v : E d := (splitME d).symm (t0, x'.1)
      have hvnorm_sq : ‖v‖ ^ 2 = t0 ^ 2 + ‖x'.1‖ ^ 2 := by
        have h := splitME_norm_sq v
        dsimp [v] at h ⊢
        rwa [(splitME d).apply_symm_apply] at h
      have hvpos : 0 < ‖v‖ := by
        have : 0 < ‖v‖ ^ 2 := by rw [hvnorm_sq]; positivity
        exact lt_of_le_of_ne (norm_nonneg _) (fun heq => by rw [← heq] at this; norm_num at this)
      have hvne : v ≠ 0 := norm_ne_zero_iff.mp hvpos.ne'
      have hsqrt : Real.sqrt (t0 ^ 2 + ‖x'.1‖ ^ 2) = ‖v‖ := by
        rw [← hvnorm_sq, Real.sqrt_sq hvpos.le]
      have hu_in : t0 / Real.sqrt (t0 ^ 2 + ‖x'.1‖ ^ 2) ∈ Ioo (-1 : ℝ) 1 := by
        rw [hsqrt]
        have hlt : |t0| < ‖v‖ := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hvpos.le, hvnorm_sq]
          exact Real.sqrt_lt_sqrt (sq_nonneg t0) (by nlinarith [sq_pos_of_pos hρpos])
        rw [abs_lt] at hlt
        exact ⟨by rw [lt_div_iff₀ hvpos]; linarith, by rw [div_lt_iff₀ hvpos]; linarith⟩
      dsimp [H', F', F]
      rw [homeomorphUnitSphereProd_apply_snd_coe, hvnorm_sq]
      congr 2
      apply Subtype.ext
      apply (splitME d).injective
      rw [cylMap_apply_splitME hu_in]
      have hnormSph_v : splitME d (normSph v).1 = (t0 / ‖v‖, ‖v‖⁻¹ • x'.1) := by
        simp only [normSph, hvne, ↓reduceDIte]
        have hlin : ∀ c : ℝ, ∀ w : E d, splitME d (c • w) = (c * (splitME d w).1, c • (splitME d w).2) := by
          intro c w
          refine Prod.ext rfl ?_
          ext i
          rfl
        rw [hlin, (splitME d).apply_symm_apply, div_eq_inv_mul]
      rw [hnormSph_v, hsqrt]
      refine Prod.ext rfl ?_
      rw [homeomorphUnitSphereProd_apply_fst_coe]
      have h1u : Real.sqrt (1 - (t0 / ‖v‖) ^ 2) = ‖x'.1‖ / ‖v‖ := by
        have heq : 1 - (t0 / ‖v‖) ^ 2 = (‖x'.1‖ / ‖v‖) ^ 2 := by
          field_simp [hvpos.ne']
          linarith [hvnorm_sq]
        rw [heq, Real.sqrt_sq (div_nonneg hρpos.le hvpos.le)]
      rw [h1u, smul_smul]
      congr 1
      field_simp [hvpos.ne', hρpos.ne']
    simp_rw [← hcomp']
    rw [hmp'.lintegral_comp_emb (Homeomorph.measurableEmbedding _) H',
      lintegral_prod H' hH'meas.aemeasurable]
    have hdim' : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by
      rw [finrank_euclideanSpace_fin]
    rw [hdim']
    refine lintegral_congr fun ω => ?_
    have hmpow : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (d - 1))) := by fun_prop
    have hmH' : Measurable (fun r : Ioi (0 : ℝ) => H' (ω, r)) :=
      hH'meas.comp (measurable_const.prodMk measurable_id)
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀
      hmpow.aemeasurable hmH'.aemeasurable]
    simp only [Pi.mul_apply, H']
    rw [lintegral_subtype_comap measurableSet_Ioi
      (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (d - 1)) *
        (f (cylMap d (t0 / Real.sqrt (t0 ^ 2 + ρ ^ 2)) ω) *
          ENNReal.ofReal (Real.exp (-(t0 ^ 2 + ρ ^ 2)))))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    dsimp [G]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (pow_nonneg hρ.out.le (d - 1))]
  simp_rw [hpolar_t0] at hrhs1
  -- Swap `t0` and `ω`
  have hG_inner_meas : Measurable (fun p : ℝ × S_d1 => ∫⁻ ρ in Ioi (0 : ℝ), G (p.1, p.2, ρ)) :=
    Measurable.lintegral_prod_right' (hGmeas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  rw [lintegral_lintegral_swap hG_inner_meas.aemeasurable] at hrhs1
  -- For each fixed `ω`, evaluate `∫⁻ t0, ∫⁻ ρ > 0, G (t0, ω, ρ)` exactly as in `lintegral_zonal_e0`!
  have hω_eval : ∀ ω : S_d1,
      ∫⁻ t0 : ℝ, (∫⁻ ρ in Ioi (0 : ℝ), G (t0, ω, ρ)) =
      (∫⁻ u in Ioo (-1 : ℝ) 1, f (cylMap d u ω) *
        ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2))) * gaussMoment d := by
    intro ω
    have hKω_meas : Measurable (fun p : ℝ × ℝ => G (p.1, ω, p.2)) :=
      hGmeas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    rw [lintegral_lintegral_swap hKω_meas.aemeasurable]
    have hscale_t0 : ∀ ρ ∈ Ioi (0 : ℝ),
        ∫⁻ t0 : ℝ, G (t0, ω, ρ) =
        ∫⁻ t : ℝ, f (cylMap d (t / Real.sqrt (1 + t ^ 2)) ω) *
          ENNReal.ofReal (ρ ^ d * Real.exp (-(ρ ^ 2 * (1 + t ^ 2)))) := by
      intro ρ hρ
      have hρpos : 0 < ρ := hρ
      have hs := lintegral_real_scale hρpos (fun t0 => G (t0, ω, ρ))
      have hs' : ∫⁻ t0 : ℝ, G (t0, ω, ρ) = ENNReal.ofReal ρ * ∫⁻ t : ℝ, G (ρ * t, ω, ρ) := by
        calc ∫⁻ t0 : ℝ, G (t0, ω, ρ)
            = ENNReal.ofReal ρ * (ENNReal.ofReal ρ⁻¹ * ∫⁻ t0 : ℝ, G (t0, ω, ρ)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hρpos.le, mul_inv_cancel₀ hρpos.ne',
                ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal ρ * ∫⁻ t : ℝ, G (ρ * t, ω, ρ) := by rw [← hs]
      rw [hs', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun t => ?_
      dsimp [G]
      have hsq : (ρ * t) ^ 2 + ρ ^ 2 = ρ ^ 2 * (1 + t ^ 2) := by ring
      have hratio : ρ * t / Real.sqrt ((ρ * t) ^ 2 + ρ ^ 2) = t / Real.sqrt (1 + t ^ 2) := by
        rw [hsq, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρpos.le]
        field_simp [hρpos.ne']
      rw [hratio, hsq, mul_left_comm, ← ENNReal.ofReal_mul hρpos.le]
      congr 2
      have hd1 : d = (d - 1) + 1 := by omega
      conv_rhs => rw [hd1, pow_succ]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hscale_t0]
    have hK2meas : Measurable (fun p : ℝ × ℝ =>
        f (cylMap d (p.2 / Real.sqrt (1 + p.2 ^ 2)) ω) *
          ENNReal.ofReal (p.1 ^ d * Real.exp (-(p.1 ^ 2 * (1 + p.2 ^ 2))))) := by
      have h1 : Measurable (fun p : ℝ × ℝ => 1 + p.2 ^ 2) := (measurable_snd.pow_const 2).const_add (1 : ℝ)
      exact (hf.comp ((measurable_cylMap d).comp ((measurable_snd.div (Real.continuous_sqrt.measurable.comp h1)).prodMk measurable_const))).mul
        (ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const d).mul
          (Real.continuous_exp.measurable.comp (((measurable_fst.pow_const 2).mul h1).neg))))
    rw [lintegral_lintegral_swap hK2meas.aemeasurable]
    have hscale_ρ : ∀ t : ℝ,
        ∫⁻ ρ in Ioi (0 : ℝ), f (cylMap d (t / Real.sqrt (1 + t ^ 2)) ω) *
          ENNReal.ofReal (ρ ^ d * Real.exp (-(ρ ^ 2 * (1 + t ^ 2)))) =
        f (cylMap d (t / Real.sqrt (1 + t ^ 2)) ω) *
          ENNReal.ofReal ((1 + t ^ 2) ^ (-((d : ℝ) + 1) / 2)) * gaussMoment d := by
      intro t
      have h1pos : 0 < 1 + t ^ 2 := by positivity
      have hc : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr h1pos
      have hmρ : Measurable (fun ρ : ℝ => ENNReal.ofReal (ρ ^ d * Real.exp (-(ρ ^ 2 * (1 + t ^ 2))))) := by fun_prop
      rw [lintegral_const_mul _ hmρ]
      have hsub := lintegral_Ioi_scale hc (fun s => ENNReal.ofReal (s ^ d * Real.exp (-s ^ 2)))
      have hrew : ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ d * Real.exp (-(ρ ^ 2 * (1 + t ^ 2)))) =
          ENNReal.ofReal ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹ *
            ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ((Real.sqrt (1 + t ^ 2) * ρ) ^ d *
              Real.exp (-(Real.sqrt (1 + t ^ 2) * ρ) ^ 2)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hc.le d))]
        congr 1
        rw [mul_pow, mul_pow, Real.sq_sqrt h1pos.le]
        field_simp [(pow_pos hc d).ne']
      rw [hrew, hsub, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hc.le d))]
      congr 2
      rw [← mul_inv, ← pow_succ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1pos.le,
        ← Real.rpow_neg h1pos.le]
      congr 1
      push_cast
      ring
    simp_rw [hscale_ρ]
    rw [lintegral_mul_const' _ _ (gaussMoment_ne_top d),
      lintegral_real_to_Ioo (fun u => f (cylMap d u ω)) d]
  simp_rw [hω_eval] at hrhs1
  rw [lintegral_mul_const' _ _ (gaussMoment_ne_top d)] at hrhs1
  have hcancel : ∫⁻ y : Sphere d, f y ∂(volume : Measure (E d)).toSphere =
      ∫⁻ ω : S_d1, (∫⁻ u in Ioo (-1 : ℝ) 1, f (cylMap d u ω) *
        ENNReal.ofReal ((1 - u ^ 2) ^ (((d : ℝ) - 2) / 2)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere :=
    (ENNReal.mul_left_inj (gaussMoment_pos d).ne' (gaussMoment_ne_top d)).mp (hlhs.symm.trans hrhs1)
  have hnorm_tot := lintegral_zonal_e0 hd (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul] at hnorm_tot
  change (volume : Measure (E d)).toSphere Set.univ =
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ * zonalNorm d at hnorm_tot
  simp only [σ, lintegral_smul_measure, smul_eq_mul]
  rw [hcancel, hnorm_tot, ENNReal.mul_inv (Or.inr (zonalNorm_ne_top hd)) (Or.inr (zonalNorm_pos hd).ne'),
    mul_comm _ (zonalNorm d)⁻¹]

/-- Spherical Möbius involution `T_a` mapping `S^d` to `S^d` and `a` to `0` (for `0 < ‖a‖ < 1`). -/
def mobiusVec {d : ℕ} (a x : E d) : E d :=
  let c : E d := (‖a‖ ^ 2)⁻¹ • a
  let r2 : ℝ := (‖a‖ ^ 2)⁻¹ - 1
  c + (r2 / ‖x - c‖ ^ 2) • (x - c)

lemma mobiusVec_dist_center_sphere {d : ℕ} {a : E d} (ha0 : a ≠ 0) (y : Sphere d) :
    ‖y.1 - (‖a‖ ^ 2)⁻¹ • a‖ ^ 2 = (‖a‖ ^ 2)⁻¹ * ‖y.1 - a‖ ^ 2 := by
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sphere_val y, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos ha)), inner_smul_right]
  field_simp [ha.ne']
  ring

lemma mobiusVec_norm_sq_sub_one {d : ℕ} {a x : E d} (ha0 : a ≠ 0) (hx : x ≠ (‖a‖ ^ 2)⁻¹ • a) :
    ‖mobiusVec a x‖ ^ 2 - 1 = (((‖a‖ ^ 2)⁻¹ - 1) / ‖x - (‖a‖ ^ 2)⁻¹ • a‖ ^ 2) * (‖x‖ ^ 2 - 1) := by
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  let c : E d := (‖a‖ ^ 2)⁻¹ • a
  let r2 : ℝ := (‖a‖ ^ 2)⁻¹ - 1
  have hcnorm : ‖c‖ ^ 2 = (‖a‖ ^ 2)⁻¹ := by
    dsimp [c]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ha))]
    field_simp [ha.ne']
  have hxc_ne : ‖x - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  have hinner : 2 * inner ℝ c (x - c) = ‖x‖ ^ 2 - ‖c‖ ^ 2 - ‖x - c‖ ^ 2 := by
    have h := norm_sub_sq_real x c
    have hcomm : inner ℝ x c = inner ℝ c x := real_inner_comm c x
    have hsub : inner ℝ c (x - c) = inner ℝ c x - inner ℝ c c := inner_sub_right c x c
    rw [hcomm] at h
    linarith [hsub, real_inner_self_eq_norm_sq c]
  have hterm : ‖(r2 / ‖x - c‖ ^ 2) • (x - c)‖ ^ 2 = r2 ^ 2 / ‖x - c‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
    field_simp [hxc_ne]
  dsimp [mobiusVec]
  change ‖c + (r2 / ‖x - c‖ ^ 2) • (x - c)‖ ^ 2 - 1 = (r2 / ‖x - c‖ ^ 2) * (‖x‖ ^ 2 - 1)
  rw [norm_add_sq_real, hterm, inner_smul_right]
  have hr2 : ‖c‖ ^ 2 - r2 = 1 := by dsimp [r2]; linarith [hcnorm]
  apply mul_right_cancel₀ hxc_ne
  have h1 : r2 / ‖x - c‖ ^ 2 * ‖x - c‖ ^ 2 = r2 := div_mul_cancel₀ _ hxc_ne
  have h2 : r2 ^ 2 / ‖x - c‖ ^ 2 * ‖x - c‖ ^ 2 = r2 ^ 2 := div_mul_cancel₀ _ hxc_ne
  have hl : (‖c‖ ^ 2 + 2 * (r2 / ‖x - c‖ ^ 2 * inner ℝ c (x - c)) + r2 ^ 2 / ‖x - c‖ ^ 2 - 1) * ‖x - c‖ ^ 2 =
      (‖c‖ ^ 2 - 1) * ‖x - c‖ ^ 2 + r2 * (2 * inner ℝ c (x - c)) + r2 ^ 2 := by
    linear_combination (2 * inner ℝ c (x - c)) * h1 + h2
  have hr : r2 / ‖x - c‖ ^ 2 * (‖x‖ ^ 2 - 1) * ‖x - c‖ ^ 2 = r2 * (‖x‖ ^ 2 - 1) := by
    linear_combination (‖x‖ ^ 2 - 1) * h1
  rw [hl, hr, hinner]
  linear_combination (‖x - c‖ ^ 2 - r2) * hr2

lemma mobiusVec_dist {d : ℕ} {a u v : E d} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (hu : u ≠ (‖a‖ ^ 2)⁻¹ • a) (hv : v ≠ (‖a‖ ^ 2)⁻¹ • a) :
    ‖mobiusVec a u - mobiusVec a v‖ =
      (((‖a‖ ^ 2)⁻¹ - 1) * ‖u - v‖) / (‖u - (‖a‖ ^ 2)⁻¹ • a‖ * ‖v - (‖a‖ ^ 2)⁻¹ • a‖) := by
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  let c : E d := (‖a‖ ^ 2)⁻¹ • a
  let r2 : ℝ := (‖a‖ ^ 2)⁻¹ - 1
  have hr2pos : 0 < r2 := by
    dsimp [r2]
    rw [sub_pos, one_lt_inv₀ (sq_pos_of_pos ha)]
    nlinarith
  let pu : E d := u - c
  let pv : E d := v - c
  have hpu_pos : 0 < ‖pu‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
  have hpv_pos : 0 < ‖pv‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have hpu : ‖pu‖ ≠ 0 := hpu_pos.ne'
  have hpv : ‖pv‖ ≠ 0 := hpv_pos.ne'
  have hdiff : mobiusVec a u - mobiusVec a v = r2 • ((‖pu‖ ^ 2)⁻¹ • pu - (‖pv‖ ^ 2)⁻¹ • pv) := by
    change (c + (r2 / ‖pu‖ ^ 2) • pu) - (c + (r2 / ‖pv‖ ^ 2) • pv) = _
    rw [add_sub_add_left_eq_sub]
    conv_rhs => rw [smul_sub, smul_smul, smul_smul]
    simp only [div_eq_mul_inv]
  have hsq : ‖mobiusVec a u - mobiusVec a v‖ ^ 2 =
      (r2 * ‖pu - pv‖ / (‖pu‖ * ‖pv‖)) ^ 2 := by
    have hpupv_sq : ‖pu - pv‖ ^ 2 = ‖pu‖ ^ 2 - 2 * inner ℝ pu pv + ‖pv‖ ^ 2 := norm_sub_sq_real pu pv
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hr2pos, mul_pow,
      norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hpu_pos)),
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hpv_pos)),
      inner_smul_left, inner_smul_right, div_pow, mul_pow, mul_pow, mul_pow, hpupv_sq]
    simp only [conj_trivial]
    field_simp [hpu, hpv]
    ring
  have hpupv : pu - pv = u - v := by dsimp [pu, pv]; abel
  rw [hpupv] at hsq
  have h1 : 0 ≤ ‖mobiusVec a u - mobiusVec a v‖ := norm_nonneg _
  have h2 : 0 ≤ r2 * ‖u - v‖ / (‖pu‖ * ‖pv‖) := by positivity
  nlinarith

lemma mobiusVec_apply_self {d : ℕ} {a : E d} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) :
    mobiusVec a a = 0 := by
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have ha2 : ‖a‖ ^ 2 < 1 := by nlinarith
  dsimp [mobiusVec]
  have hdiff : a - (‖a‖ ^ 2)⁻¹ • a = (1 - (‖a‖ ^ 2)⁻¹) • a := by
    rw [sub_smul, one_smul]
  have hne : 1 - (‖a‖ ^ 2)⁻¹ ≠ 0 := by
    have : 1 < (‖a‖ ^ 2)⁻¹ := (one_lt_inv₀ (sq_pos_of_pos ha)).mpr ha2
    linarith
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
  have hcoef : ((‖a‖ ^ 2)⁻¹ - 1) / ((1 - (‖a‖ ^ 2)⁻¹) ^ 2 * ‖a‖ ^ 2) * (1 - (‖a‖ ^ 2)⁻¹) =
      -(‖a‖ ^ 2)⁻¹ := by
    have ha2_ne : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hne) ha2_ne)]
    rw [mul_comm ((1 - (‖a‖ ^ 2)⁻¹) ^ 2), ← mul_assoc, neg_mul, inv_mul_cancel₀ ha2_ne]
    ring
  rw [hcoef, neg_smul, add_neg_cancel]

def mobiusSphere {d : ℕ} {a : E d} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) (y : Sphere d) : Sphere d :=
  ⟨mobiusVec a y.1, by
    have hyc : y.1 ≠ (‖a‖ ^ 2)⁻¹ • a := by
      intro h
      have h1 := norm_sphere_val y
      rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr ha0)))] at h1
      have ha : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      have h2 : (‖a‖ ^ 2)⁻¹ * ‖a‖ = ‖a‖⁻¹ := by field_simp [ha.ne']
      rw [h2] at h1
      have : 1 < ‖a‖⁻¹ := (one_lt_inv₀ ha).mpr ha1
      linarith
    have hsq := mobiusVec_norm_sq_sub_one ha0 hyc
    rw [norm_sphere_val y, one_pow, sub_self, mul_zero, sub_eq_zero] at hsq
    simp only [Sphere, Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg (mobiusVec a y.1)]⟩

/-- Exact Möbius change of variables on `S^d` for `0 < ‖a‖ < 1`. -/
theorem lintegral_mobius_sphere {d : ℕ} (hd : 2 ≤ d) {a : E d} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (f : Sphere d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : Sphere d, f (mobiusSphere ha0 ha1 y) *
        ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖y.1 - a‖ ^ 2) ^ d) ∂(σ d) =
      ∫⁻ y : Sphere d, f y ∂(σ d) := by
  let ρ : ℝ := ‖a‖
  have hρpos : 0 < ρ := norm_pos_iff.mpr ha0
  let za : Sphere d := ⟨ρ⁻¹ • a, by
    simp only [Sphere, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hρpos]
    exact inv_mul_cancel₀ hρpos.ne'⟩
  obtain ⟨U, hU⟩ := exists_isometry_map (e0 d) za
  have hUa : U (ρ • (e0 d).1) = a := by
    rw [map_smul, hU]
    dsimp [za]
    rw [smul_smul, mul_inv_cancel₀ hρpos.ne', one_smul]
  -- Reduce to `a0 = ρ • e0` by orthogonal rotation `U`
  let a0 : E d := ρ • (e0 d).1
  have ha0_norm : ‖a0‖ = ρ := by
    dsimp [a0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρpos, norm_sphere_val, mul_one]
  have ha0_ne : a0 ≠ 0 := by rw [← norm_ne_zero_iff, ha0_norm]; exact hρpos.ne'
  have ha0_lt : ‖a0‖ < 1 := by rwa [ha0_norm]
  let g : Sphere d → ℝ≥0∞ := fun y => f (restrictSphere U y)
  have hg : Measurable g := hf.comp (restrictSphere U).continuous.measurable
  have hmpU := measurePreserving_restrictSphere U
  have hrot_rhs : ∫⁻ y : Sphere d, f y ∂(σ d) = ∫⁻ y : Sphere d, g y ∂(σ d) :=
    (hmpU.lintegral_comp_emb (restrictSphere U).measurableEmbedding f).symm
  have hrot_lhs : ∫⁻ y : Sphere d, f (mobiusSphere ha0 ha1 y) *
        ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖y.1 - a‖ ^ 2) ^ d) ∂(σ d) =
      ∫⁻ y : Sphere d, g (mobiusSphere ha0_ne ha0_lt y) *
        ENNReal.ofReal (((1 - ρ ^ 2) / ‖y.1 - a0‖ ^ 2) ^ d) ∂(σ d) := by
    rw [← hmpU.lintegral_comp_emb (restrictSphere U).measurableEmbedding]
    refine lintegral_congr fun y => ?_
    have hcomm : mobiusSphere ha0 ha1 (restrictSphere U y) =
        restrictSphere U (mobiusSphere ha0_ne ha0_lt y) := by
      apply Subtype.ext
      change mobiusVec a (U y.1) = U (mobiusVec a0 y.1)
      have hUa0 : U a0 = a := hUa
      have hU_sub : U (y.1 - (ρ ^ 2)⁻¹ • a0) = U y.1 - (ρ ^ 2)⁻¹ • a := by
        rw [map_sub, map_smul, hUa0]
      have hdist_eq : ‖U y.1 - (ρ ^ 2)⁻¹ • a‖ = ‖y.1 - (ρ ^ 2)⁻¹ • a0‖ := by
        rw [← hUa0, ← map_smul, ← map_sub, U.norm_map]
      dsimp [mobiusVec]
      rw [ha0_norm, map_add, map_smul, hUa0, map_smul, hU_sub, hdist_eq]
    have hdist2 : ‖U y.1 - a‖ = ‖y.1 - a0‖ := by
      rw [← hUa, ← map_sub, U.norm_map]
    change f (mobiusSphere ha0 ha1 (restrictSphere U y)) *
        ENNReal.ofReal (((1 - ρ ^ 2) / ‖U y.1 - a‖ ^ 2) ^ d) =
      f (restrictSphere U (mobiusSphere ha0_ne ha0_lt y)) *
        ENNReal.ofReal (((1 - ρ ^ 2) / ‖y.1 - a0‖ ^ 2) ^ d)
    rw [hcomm, hdist2]
  rw [hrot_lhs, hrot_rhs]
  -- Now prove for `a0 = ρ • e0` using `lintegral_sphere_cylindrical`!
  have hmeas_lhs : Measurable (fun y : Sphere d => g (mobiusSphere ha0_ne ha0_lt y) *
      ENNReal.ofReal (((1 - ρ ^ 2) / ‖y.1 - a0‖ ^ 2) ^ d)) := by
    have hm1 : Measurable (mobiusSphere ha0_ne ha0_lt) := by
      refine Measurable.subtype_mk ?_
      dsimp [mobiusVec]
      fun_prop
    exact (hg.comp hm1).mul (ENNReal.measurable_ofReal.comp (by fun_prop))
  rw [lintegral_sphere_cylindrical hd _ hmeas_lhs, lintegral_sphere_cylindrical hd g hg]
  congr 1
  refine lintegral_congr fun ω => ?_
  -- 1D change of variable `ψ(u) = (2*ρ - (1 + ρ^2) * u) / (1 - 2*ρ*u + ρ^2)` on `Ioo (-1) 1`!
  let D : ℝ → ℝ := fun u => ρ ^ 2 - 2 * ρ * u + 1
  let ψ : ℝ → ℝ := fun u => (2 * ρ - (1 + ρ ^ 2) * u) / D u
  have hDpos : ∀ u ∈ Icc (-1 : ℝ) 1, 0 < D u := fun u hu => by
    have := denom_ge_sq hρpos.le hu.2
    have : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
    dsimp [D]; linarith
  have hderiv : ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivWithinAt ψ (-((1 - ρ ^ 2) ^ 2) / (D u) ^ 2) (Ioo (-1) 1) u := by
    intro u hu
    have hdpos : 0 < D u := hDpos u (Ioo_subset_Icc_self hu)
    have hnum : HasDerivAt (fun x : ℝ => 2 * ρ - (1 + ρ ^ 2) * x) (-(1 + ρ ^ 2)) u := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * ρ - (1 + ρ ^ 2) * x) (0 - (1 + ρ ^ 2) * 1) u :=
        (hasDerivAt_const u (2 * ρ)).sub ((hasDerivAt_id u).const_mul (1 + ρ ^ 2))
      convert h1 using 1; ring
    have hden : HasDerivAt D (-2 * ρ) u := by
      have h1 : HasDerivAt (fun x : ℝ => ρ ^ 2 - 2 * ρ * x + 1) (0 - 2 * ρ * 1 + 0) u :=
        ((hasDerivAt_const u (ρ ^ 2)).sub ((hasDerivAt_id u).const_mul (2 * ρ))).add
          (hasDerivAt_const u 1)
      convert h1 using 1; ring
    have hdiv := hnum.div hden hdpos.ne'
    refine HasDerivAt.hasDerivWithinAt ?_
    convert hdiv using 1
    dsimp [D]
    field_simp [hdpos.ne']
    ring
  have hcont_ψ : ContinuousOn ψ (Icc (-1) 1) :=
    (by fun_prop : Continuous (fun x : ℝ => 2 * ρ - (1 + ρ ^ 2) * x)).continuousOn.div
      (by fun_prop : Continuous D).continuousOn (fun u hu => (hDpos u hu).ne')
  have hanti : StrictAntiOn ψ (Icc (-1) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 1) hcont_ψ ?_
    intro u hu
    rw [interior_Icc] at hu
    have hdpos : 0 < D u := hDpos u (Ioo_subset_Icc_self hu)
    rw [((hderiv u hu).hasDerivAt (Ioo_mem_nhds hu.1 hu.2)).deriv]
    have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos h1ρ)) (sq_pos_of_pos hdpos)
  have hψ_neg1 : ψ (-1) = 1 := by
    dsimp [ψ, D]
    have hne : ρ ^ 2 - 2 * ρ * (-1) + 1 ≠ 0 := by nlinarith
    rw [div_eq_iff hne]; ring
  have hψ_pos1 : ψ 1 = -1 := by
    dsimp [ψ, D]
    have hne : ρ ^ 2 - 2 * ρ * 1 + 1 ≠ 0 := by nlinarith [sq_pos_of_pos (show 0 < 1 - ρ by linarith)]
    rw [div_eq_iff hne]; ring
  have himg : ψ '' Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext w
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      have h1 : ψ u < ψ (-1) := hanti ⟨le_rfl, by norm_num⟩ ⟨hu1.le, hu2.le⟩ hu1
      have h2 : ψ 1 < ψ u := hanti ⟨hu1.le, hu2.le⟩ ⟨by norm_num, le_rfl⟩ hu2
      rw [hψ_neg1] at h1; rw [hψ_pos1] at h2
      exact ⟨h2, h1⟩
    · intro ⟨hw1, hw2⟩
      have hmem : w ∈ Ioo (ψ 1) (ψ (-1)) := by rw [hψ_neg1, hψ_pos1]; exact ⟨hw1, hw2⟩
      have hsub := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 1) hcont_ψ hmem
      rcases hsub with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
    (hanti.injOn.mono Ioo_subset_Icc_self)
    (fun w => g (cylMap d w ω) * ENNReal.ofReal ((1 - w ^ 2) ^ (((d : ℝ) - 2) / 2)))
  rw [himg] at hsub
  rw [hsub]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hdpos : 0 < D u := hDpos u (Ioo_subset_Icc_self hu)
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hψ_mem : ψ u ∈ Ioo (-1 : ℝ) 1 := by
    rw [← himg]; exact ⟨u, hu, rfl⟩
  have hmob_cyl : mobiusSphere ha0_ne ha0_lt (cylMap d u ω) = cylMap d (ψ u) ω := by
    apply Subtype.ext
    apply (splitME d).injective
    rw [cylMap_apply_splitME hψ_mem]
    have hy_sp := cylMap_apply_splitME hu ω
    have hnorm_a0 : ‖(cylMap d u ω).1 - a0‖ ^ 2 = D u := by
      rw [norm_sub_sq_real, norm_sphere_val, ha0_norm]
      have hinner : inner ℝ (cylMap d u ω).1 a0 = ρ * u := by
        dsimp [a0]
        rw [inner_smul_right, inner_e0_eq]
        have hf := splitME_fst (cylMap d u ω).1
        rw [hy_sp] at hf
        rw [← hf]
      rw [hinner]
      dsimp [D]; ring
    have hdist_c := mobiusVec_dist_center_sphere ha0_ne (cylMap d u ω)
    rw [ha0_norm, hnorm_a0] at hdist_c
    have hscale : ((ρ ^ 2)⁻¹ - 1) / ‖(cylMap d u ω).1 - (ρ ^ 2)⁻¹ • a0‖ ^ 2 = (1 - ρ ^ 2) / D u := by
      rw [hdist_c]
      field_simp [hρpos.ne', hdpos.ne']
    have hsplit_lin : ∀ c1 c2 : ℝ, ∀ v1 v2 : E d,
        splitME d (c1 • v1 + c2 • v2) =
          (c1 * (splitME d v1).1 + c2 * (splitME d v2).1,
           c1 • (splitME d v1).2 + c2 • (splitME d v2).2) := by
      intro c1 c2 v1 v2
      refine Prod.ext rfl ?_
      ext i
      rfl
    have ha0_sp : splitME d a0 = (ρ, 0) := by
      refine Prod.ext ?_ ?_
      · change (ρ • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)).ofLp 0 = ρ
        simp
      · ext i
        change ρ * (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)).ofLp i.succ = 0
        have hne : i.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero i
        simp [EuclideanSpace.single, hne]
    change splitME d (mobiusVec a0 (cylMap d u ω).1) = (ψ u, Real.sqrt (1 - (ψ u) ^ 2) • ω.1)
    dsimp [mobiusVec]
    rw [ha0_norm, hscale]
    have hrew : (ρ ^ 2)⁻¹ • a0 + ((1 - ρ ^ 2) / D u) • ((cylMap d u ω).1 - (ρ ^ 2)⁻¹ • a0) =
        ((1 - ρ ^ 2) / D u) • (cylMap d u ω).1 + ((ρ ^ 2)⁻¹ * (1 - (1 - ρ ^ 2) / D u)) • a0 := by
      rw [smul_sub, smul_smul]; module
    have h1ψ : 1 - (ψ u) ^ 2 = ((1 - ρ ^ 2) / D u) ^ 2 * (1 - u ^ 2) := by
      have hD_ne : D u ≠ 0 := hdpos.ne'
      dsimp only [ψ]
      field_simp [hD_ne]
      dsimp only [D]
      ring
    rw [hrew, hsplit_lin, hy_sp, ha0_sp]
    dsimp only
    rw [smul_zero, add_zero, smul_smul]
    refine Prod.ext ?_ ?_
    · dsimp only
      have hD_ne : D u ≠ 0 := hdpos.ne'
      dsimp only [ψ]
      field_simp [hρpos.ne', hD_ne]
      dsimp only [D]
      ring
    · dsimp only
      congr 1
      rw [h1ψ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg h1ρ.le hdpos.le)]
  have hnorm_a0 : ‖(cylMap d u ω).1 - a0‖ ^ 2 = D u := by
    rw [norm_sub_sq_real, norm_sphere_val, ha0_norm]
    have hinner : inner ℝ (cylMap d u ω).1 a0 = ρ * u := by
      dsimp [a0]
      rw [inner_smul_right, inner_e0_eq]
      have hf := splitME_fst (cylMap d u ω).1
      rw [cylMap_apply_splitME hu ω] at hf
      rw [← hf]
    rw [hinner]; dsimp [D]; ring
  rw [hmob_cyl, hnorm_a0]
  have habs : |-((1 - ρ ^ 2) ^ 2) / (D u) ^ 2| = (1 - ρ ^ 2) ^ 2 / (D u) ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos h1ρ), abs_of_pos (sq_pos_of_pos hdpos)]
  rw [habs, mul_assoc, mul_left_comm (ENNReal.ofReal ((1 - ρ ^ 2) ^ 2 / (D u) ^ 2)) (g _)]
  congr 1
  rw [← ENNReal.ofReal_mul (pow_nonneg (div_nonneg h1ρ.le hdpos.le) d),
    ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  congr 1
  have h1ψ : 1 - (ψ u) ^ 2 = ((1 - ρ ^ 2) / D u) ^ 2 * (1 - u ^ 2) := by
    have hD_ne : D u ≠ 0 := hdpos.ne'
    dsimp only [ψ]
    field_simp [hD_ne]
    dsimp only [D]
    ring
  rw [h1ψ, Real.mul_rpow (sq_nonneg _) (by nlinarith [hu.1, hu.2]),
    ← Real.rpow_natCast ((1 - ρ ^ 2) / D u) 2,
    ← Real.rpow_mul (div_nonneg h1ρ.le hdpos.le)]
  have hexp : ((2 : ℕ) : ℝ) * (((d : ℝ) - 2) / 2) = (d : ℝ) - 2 := by push_cast; ring
  have hpow2 : (1 - ρ ^ 2) ^ 2 / D u ^ 2 = ((1 - ρ ^ 2) / D u) ^ (2 : ℕ) := (div_pow _ _ 2).symm
  rw [hexp, hpow2, ← Real.rpow_natCast ((1 - ρ ^ 2) / D u) 2,
    ← mul_assoc, ← Real.rpow_add (div_pos h1ρ hdpos)]
  have hexp2 : ((2 : ℕ) : ℝ) + ((d : ℝ) - 2) = (d : ℝ) := by push_cast; ring
  rw [hexp2, Real.rpow_natCast]

/-- Exact Poisson integral of the Newton kernel: for `‖a‖ < 1` and `1 ≤ ‖w‖`,
`∫_{S^d} P(a, y) ‖y - w‖^{-(d-1)} dσ(y) = ‖a - w‖^{-(d-1)}`. -/
theorem poisson_newton_kernel {d : ℕ} (hd : 2 ≤ d) {a w : E d} (ha : ‖a‖ < 1) (hw : 1 ≤ ‖w‖) :
    Integrable (fun y : Sphere d => poissonK d a y.1 * ‖y.1 - w‖ ^ (-((d : ℝ) - 1))) (σ d) ∧
    ∫ y : Sphere d, poissonK d a y.1 * ‖y.1 - w‖ ^ (-((d : ℝ) - 1)) ∂(σ d) =
      ‖a - w‖ ^ (-((d : ℝ) - 1)) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hrew : ∀ y : Sphere d, poissonK d 0 y.1 * ‖y.1 - w‖ ^ (-((d : ℝ) - 1)) =
        ‖w - y.1‖ ^ (-((d : ℝ) - 1)) := fun y => by
      simp [poissonK, norm_sphere_val y, norm_sub_rev]
    simp_rw [hrew]
    simpa [norm_neg] using newton_shell_outer hd hw
  · have hpos_a : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    -- Main algebraic case: `w ≠ (‖a‖^2)⁻¹ • a`
    have hmain : ∀ w' : E d, 1 ≤ ‖w'‖ → w' ≠ (‖a‖ ^ 2)⁻¹ • a →
        Integrable (fun y : Sphere d => poissonK d a y.1 * ‖y.1 - w'‖ ^ (-((d : ℝ) - 1))) (σ d) ∧
        ∫ y : Sphere d, poissonK d a y.1 * ‖y.1 - w'‖ ^ (-((d : ℝ) - 1)) ∂(σ d) =
          ‖a - w'‖ ^ (-((d : ℝ) - 1)) := by
      intro w' hw' hwc
      let c : E d := (‖a‖ ^ 2)⁻¹ • a
      let Tw : E d := mobiusVec a w'
      have hTw_ge1 : 1 ≤ ‖Tw‖ := by
        have hsq := mobiusVec_norm_sq_sub_one ha0 hwc
        have hr2pos : 0 < (‖a‖ ^ 2)⁻¹ - 1 := by
          rw [sub_pos, one_lt_inv₀ (sq_pos_of_pos hpos_a)]; nlinarith
        have hnn : 0 ≤ ‖Tw‖ ^ 2 - 1 := by
          rw [hsq]
          exact mul_nonneg (div_nonneg hr2pos.le (sq_nonneg _)) (by nlinarith)
        nlinarith [norm_nonneg Tw]
      have hwc_pos : 0 < ‖w' - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwc)
      have hTw_norm : ‖Tw‖ = ‖w' - a‖ / (‖a‖ * ‖w' - c‖) := by
        have h1 : ‖Tw‖ = ‖mobiusVec a w' - mobiusVec a a‖ := by
          rw [mobiusVec_apply_self ha0 ha, sub_zero]
        have hac : a ≠ c := by
          intro h
          have := congrArg norm h
          dsimp [c] at this
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hpos_a))] at this
          have hmul : (‖a‖ ^ 2)⁻¹ * ‖a‖ = ‖a‖⁻¹ := by
            rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hpos_a.ne', mul_one]
          rw [hmul] at this
          have : 1 < ‖a‖⁻¹ := (one_lt_inv₀ hpos_a).mpr ha
          linarith
        rw [h1, mobiusVec_dist ha0 ha hwc hac]
        have hdist_ac : ‖a - c‖ = ((‖a‖ ^ 2)⁻¹ - 1) * ‖a‖ := by
          dsimp [c]
          have hsub : a - (‖a‖ ^ 2)⁻¹ • a = -(((‖a‖ ^ 2)⁻¹ - 1) • a) := by
            rw [sub_smul, one_smul]; abel
          have hr2pos : 0 < (‖a‖ ^ 2)⁻¹ - 1 := by
            rw [sub_pos, one_lt_inv₀ (sq_pos_of_pos hpos_a)]; nlinarith
          rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr2pos]
        rw [hdist_ac]
        have hr2ne : (‖a‖ ^ 2)⁻¹ - 1 ≠ 0 := by
          have : 1 < (‖a‖ ^ 2)⁻¹ := (one_lt_inv₀ (sq_pos_of_pos hpos_a)).mpr (by nlinarith)
          linarith
        change (((‖a‖ ^ 2)⁻¹ - 1) * ‖w' - a‖) / (‖w' - c‖ * (((‖a‖ ^ 2)⁻¹ - 1) * ‖a‖)) =
          ‖w' - a‖ / (‖a‖ * ‖w' - c‖)
        rw [← mul_assoc, mul_comm ‖w' - c‖, mul_assoc, mul_div_mul_left _ _ hr2ne, mul_comm ‖w' - c‖]
      -- Apply `lintegral_mobius_sphere` to `f(u) = ENNReal.ofReal (‖u.1 - Tw‖^(-(d-1)))`
      have hmob := lintegral_mobius_sphere hd ha0 ha
        (fun u : Sphere d => ENNReal.ofReal (‖u.1 - Tw‖ ^ (-((d : ℝ) - 1)))) (by fun_prop)
      have hout := newton_shell_outer hd hTw_ge1
      have hrhs_lin : ∫⁻ u : Sphere d, ENNReal.ofReal (‖u.1 - Tw‖ ^ (-((d : ℝ) - 1))) ∂(σ d) =
          ENNReal.ofReal (‖Tw‖ ^ (-((d : ℝ) - 1))) := by
        have heq : ∀ u : Sphere d, ‖u.1 - Tw‖ ^ (-((d : ℝ) - 1)) = ‖Tw - u.1‖ ^ (-((d : ℝ) - 1)) :=
          fun u => by rw [norm_sub_rev]
        simp_rw [heq]
        rw [← ofReal_integral_eq_lintegral_ofReal hout.1 (Eventually.of_forall fun _ =>
          Real.rpow_nonneg (norm_nonneg _) _), hout.2]
      rw [hrhs_lin] at hmob
      -- Simplify the LHS integrand pointwise!
      have hlhs_eq : ∀ y : Sphere d,
          ENNReal.ofReal (‖(mobiusSphere ha0 ha y).1 - Tw‖ ^ (-((d : ℝ) - 1))) *
            ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖y.1 - a‖ ^ 2) ^ d) =
          ENNReal.ofReal ((‖a‖ * ‖w' - c‖) ^ ((d : ℝ) - 1)) *
            ENNReal.ofReal (poissonK d a y.1 * ‖y.1 - w'‖ ^ (-((d : ℝ) - 1))) := by
        intro y
        have hyc : y.1 ≠ c := by
          intro h
          have h1 := norm_sphere_val y
          dsimp [c] at h
          rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hpos_a))] at h1
          have h2 : (‖a‖ ^ 2)⁻¹ * ‖a‖ = ‖a‖⁻¹ := by
            rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hpos_a.ne', mul_one]
          rw [h2] at h1
          have : 1 < ‖a‖⁻¹ := (one_lt_inv₀ hpos_a).mpr ha
          linarith
        have hya_pos : 0 < ‖y.1 - a‖ := by
          have := norm_sub_norm_le y.1 a
          rw [norm_sphere_val y] at this
          linarith
        have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
        congr 1
        by_cases hyw : y.1 = w'
        · subst hyw
          have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
          have h0 : (mobiusSphere ha0 ha y).1 - Tw = 0 := sub_self _
          rw [h0]
          simp only [sub_self, norm_zero, Real.zero_rpow (by linarith : -((d : ℝ) - 1) ≠ 0),
            zero_mul, mul_zero]
        · have hyw_pos : 0 < ‖y.1 - w'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyw)
          have hmd := mobiusVec_dist ha0 ha hyc hwc
          have hdc := mobiusVec_dist_center_sphere ha0 y
          have hyc_norm : ‖y.1 - c‖ = ‖a‖⁻¹ * ‖y.1 - a‖ := by
            have hsq : ‖y.1 - c‖ ^ 2 = (‖a‖⁻¹ * ‖y.1 - a‖) ^ 2 := by
              rw [mul_pow, inv_pow]; exact hdc
            nlinarith [norm_nonneg (y.1 - c), mul_nonneg (inv_nonneg.mpr hpos_a.le) hya_pos.le]
          change ‖mobiusVec a y.1 - mobiusVec a w'‖ ^ (-((d : ℝ) - 1)) *
              ((1 - ‖a‖ ^ 2) / ‖y.1 - a‖ ^ 2) ^ d =
            (‖a‖ * ‖w' - c‖) ^ ((d : ℝ) - 1) * (poissonK d a y.1 * ‖y.1 - w'‖ ^ (-((d : ℝ) - 1)))
          rw [hmd, hyc_norm]
          have hfrac : (((‖a‖ ^ 2)⁻¹ - 1) * ‖y.1 - w'‖) / (‖a‖⁻¹ * ‖y.1 - a‖ * ‖w' - c‖) =
              ((1 - ‖a‖ ^ 2) * ‖y.1 - w'‖) / (‖a‖ * ‖w' - c‖ * ‖y.1 - a‖) := by
            field_simp [hpos_a.ne', hya_pos.ne', hwc_pos.ne']
          rw [hfrac, Real.div_rpow (by positivity) (by positivity),
            Real.mul_rpow h1a.le hyw_pos.le,
            Real.mul_rpow (mul_nonneg hpos_a.le hwc_pos.le) hya_pos.le,
            Real.rpow_neg h1a.le, Real.rpow_neg (mul_nonneg hpos_a.le hwc_pos.le),
            Real.rpow_neg hya_pos.le]
          unfold poissonK
          rw [norm_sub_rev a y.1, div_pow, ← pow_mul]
          have h1a_pow : (1 - ‖a‖ ^ 2) ^ ((d : ℝ) - 1) = (1 - ‖a‖ ^ 2) ^ (d - 1) := by
            rw [← Real.rpow_natCast (1 - ‖a‖ ^ 2) (d - 1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          have hya_pow : ‖y.1 - a‖ ^ ((d : ℝ) - 1) = ‖y.1 - a‖ ^ (d - 1) := by
            rw [← Real.rpow_natCast ‖y.1 - a‖ (d - 1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          have hp1 : (1 - ‖a‖ ^ 2) ^ d = (1 - ‖a‖ ^ 2) ^ (d - 1) * (1 - ‖a‖ ^ 2) := by
            rw [← pow_succ, show d - 1 + 1 = d by omega]
          have hp2 : ‖y.1 - a‖ ^ (2 * d) = ‖y.1 - a‖ ^ (d - 1) * ‖y.1 - a‖ ^ (d + 1) := by
            rw [← pow_add, show d - 1 + (d + 1) = 2 * d by omega]
          rw [h1a_pow, hya_pow, hp1, hp2]
          field_simp [h1a.ne', hya_pos.ne', (Real.rpow_pos_of_pos (mul_pos hpos_a hwc_pos) _).ne']
      simp_rw [hlhs_eq] at hmob
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmob
      have hfactor_pos : 0 < (‖a‖ * ‖w' - c‖) ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos (mul_pos hpos_a hwc_pos) _
      have hlin_val : ∫⁻ y : Sphere d, ENNReal.ofReal (poissonK d a y.1 * ‖y.1 - w'‖ ^ (-((d : ℝ) - 1))) ∂(σ d) =
          ENNReal.ofReal (‖a - w'‖ ^ (-((d : ℝ) - 1))) := by
        have hinv := congrArg (fun t => (ENNReal.ofReal ((‖a‖ * ‖w' - c‖) ^ ((d : ℝ) - 1)))⁻¹ * t) hmob
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hfactor_pos).ne' ENNReal.ofReal_ne_top,
          one_mul] at hinv
        rw [hinv, ← ENNReal.ofReal_inv_of_pos hfactor_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hfactor_pos.le)]
        congr 1
        rw [hTw_norm, Real.div_rpow (norm_nonneg _) (by positivity), norm_sub_rev w' a,
          Real.rpow_neg (mul_pos hpos_a hwc_pos).le]
        field_simp [hfactor_pos.ne']
      have hnn : ∀ y : Sphere d, 0 ≤ poissonK d a y.1 * ‖y.1 - w'‖ ^ (-((d : ℝ) - 1)) := fun y =>
        mul_nonneg (div_nonneg (by nlinarith) (pow_nonneg (norm_nonneg _) _))
          (Real.rpow_nonneg (norm_nonneg _) _)
      have hmeas : Measurable (fun y : Sphere d => poissonK d a y.1 * ‖y.1 - w'‖ ^ (-((d : ℝ) - 1))) := by
        unfold poissonK; fun_prop
      have hint : Integrable (fun y : Sphere d => poissonK d a y.1 * ‖y.1 - w'‖ ^ (-((d : ℝ) - 1))) (σ d) := by
        refine ⟨hmeas.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have heq : ∫⁻ y : Sphere d, ‖poissonK d a y.1 * ‖y.1 - w'‖ ^ (-((d : ℝ) - 1))‖ₑ ∂(σ d) =
            ∫⁻ y : Sphere d, ENNReal.ofReal (poissonK d a y.1 * ‖y.1 - w'‖ ^ (-((d : ℝ) - 1))) ∂(σ d) :=
          lintegral_congr fun y => Real.eNorm_eq_ofReal (hnn y)
        rw [heq, hlin_val]
        exact ENNReal.ofReal_lt_top
      refine ⟨hint, ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas.aestronglyMeasurable,
        hlin_val, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hwc : w ≠ (‖a‖ ^ 2)⁻¹ • a
    · exact hmain w hw hwc
    · have hwc' : w = (‖a‖ ^ 2)⁻¹ • a := not_ne_iff.mp hwc
      have hw_gt1 : 1 < ‖w‖ := by
        rw [hwc', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hpos_a))]
        have h1 : (‖a‖ ^ 2)⁻¹ * ‖a‖ = ‖a‖⁻¹ := by
          rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hpos_a.ne', mul_one]
        rw [h1]; exact (one_lt_inv₀ hpos_a).mpr ha
      have hcont_P : Continuous (fun y : Sphere d => poissonK d a y.1) := by
        unfold poissonK
        exact continuous_const.div ((continuous_const.sub continuous_subtype_val).norm.pow (d + 1))
          (fun y => pow_ne_zero (d + 1) (ne_of_gt (show 0 < ‖a - y.1‖ by
            have := norm_sub_norm_le y.1 a; rw [norm_sphere_val y, norm_sub_rev] at this; linarith)))
      have hcont_w : Continuous (fun y : Sphere d => poissonK d a y.1 * ‖y.1 - w‖ ^ (-((d : ℝ) - 1))) :=
        hcont_P.mul (Continuous.rpow_const (continuous_subtype_val.sub continuous_const).norm fun y => Or.inl (by
          have := norm_sub_norm_le w y.1; rw [norm_sphere_val y, norm_sub_rev] at this; linarith))
      refine ⟨hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
      let wn : ℕ → E d := fun n => (1 + 1 / ((n : ℝ) + 1)) • w
      have hwn_norm : ∀ n, 1 < ‖wn n‖ := fun n => by
        dsimp [wn]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have : 1 < 1 + 1 / ((n : ℝ) + 1) := by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
        nlinarith
      have hwn_ne : ∀ n, wn n ≠ (‖a‖ ^ 2)⁻¹ • a := fun n h => by
        rw [← hwc'] at h
        have := congrArg norm h
        dsimp [wn] at this
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        nlinarith
      have htend_wn : Tendsto wn atTop (nhds w) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have h1 := h0.smul_const w
        simpa [wn] using h1
      have hlim_rhs : Tendsto (fun n => ‖a - wn n‖ ^ (-((d : ℝ) - 1))) atTop
          (nhds (‖a - w‖ ^ (-((d : ℝ) - 1)))) := by
        have hne : ‖a - w‖ ≠ 0 := by
          have := norm_sub_norm_le w a; rw [norm_sub_rev] at this; linarith
        exact ((tendsto_const_nhds.sub htend_wn).norm).rpow_const (Or.inl hne)
      have hlim_lhs : Tendsto (fun n => ∫ y : Sphere d, poissonK d a y.1 * ‖y.1 - wn n‖ ^ (-((d : ℝ) - 1)) ∂(σ d))
          atTop (nhds (∫ y : Sphere d, poissonK d a y.1 * ‖y.1 - w‖ ^ (-((d : ℝ) - 1)) ∂(σ d))) := by
        let M : ℝ := ((1 - ‖a‖ ^ 2) / (1 - ‖a‖) ^ (d + 1)) * (‖w‖ - 1) ^ (-((d : ℝ) - 1))
        refine tendsto_integral_of_dominated_convergence (fun _ => M)
          (fun n => (hmain (wn n) (hwn_norm n).le (hwn_ne n)).1.aestronglyMeasurable)
          (integrable_const M) ?_ ?_
        · intro n
          refine Eventually.of_forall fun y => ?_
          have hya : 1 - ‖a‖ ≤ ‖a - y.1‖ := by
            have := norm_sub_norm_le y.1 a; rw [norm_sphere_val y, norm_sub_rev] at this; linarith
          have hyw : ‖w‖ - 1 ≤ ‖y.1 - wn n‖ := by
            have h1 := norm_sub_norm_le (wn n) y.1
            rw [norm_sphere_val y, norm_sub_rev] at h1
            have h2 : ‖w‖ ≤ ‖wn n‖ := by
              dsimp [wn]
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
              have : 0 < 1 / ((n : ℝ) + 1) := by positivity
              nlinarith
            linarith
          have hp_nn : 0 ≤ poissonK d a y.1 := div_nonneg (by nlinarith) (pow_nonneg (norm_nonneg _) _)
          have h1a_pos : 0 < 1 - ‖a‖ := by linarith
          have h1a2_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith
          have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp_nn (Real.rpow_nonneg (norm_nonneg _) _))]
          refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
          · unfold poissonK
            exact div_le_div_of_nonneg_left h1a2_pos.le (pow_pos h1a_pos _)
              (pow_le_pow_left₀ h1a_pos.le hya _)
          · exact Real.rpow_le_rpow_of_nonpos (by linarith) hyw (by linarith)
        · refine Eventually.of_forall fun y => ?_
          have hne : ‖y.1 - w‖ ≠ 0 := by
            have := norm_sub_norm_le w y.1; rw [norm_sphere_val y, norm_sub_rev] at this; linarith
          exact tendsto_const_nhds.mul (((tendsto_const_nhds.sub htend_wn).norm).rpow_const (Or.inl hne))
      have heq_n : ∀ n, ∫ y : Sphere d, poissonK d a y.1 * ‖y.1 - wn n‖ ^ (-((d : ℝ) - 1)) ∂(σ d) =
          ‖a - wn n‖ ^ (-((d : ℝ) - 1)) := fun n => (hmain (wn n) (hwn_norm n).le (hwn_ne n)).2
      simp_rw [heq_n] at hlim_lhs
      exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-! ### Harnack inequality and mean-value maximum principle for Newtonian potentials -/

lemma poissonK_bounds {d : ℕ} {u : E d} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : ‖u‖ ≤ r)
    (y : Sphere d) :
    (1 - r) / (1 + r) ^ d ≤ poissonK d u y.1 ∧ poissonK d u y.1 ≤ (1 + r) / (1 - r) ^ d := by
  unfold poissonK
  have hlo : 1 - r ≤ ‖u - y.1‖ := by
    have := norm_sub_norm_le y.1 u; rw [norm_sphere_val y, norm_sub_rev] at this; linarith
  have hhi : ‖u - y.1‖ ≤ 1 + r := by
    calc ‖u - y.1‖ ≤ ‖u‖ + ‖y.1‖ := norm_sub_le _ _
      _ ≤ r + 1 := by rw [norm_sphere_val y]; linarith
      _ = 1 + r := by ring
  have h1r_pos : 0 < 1 - r := by linarith
  have h1pr_pos : 0 < 1 + r := by linarith
  have h1u_ge : (1 - r) * (1 + r) ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h1u_le : 1 - ‖u‖ ^ 2 ≤ (1 + r) * (1 - ‖u‖) := by nlinarith [norm_nonneg u]
  constructor
  · calc (1 - r) / (1 + r) ^ d
        = ((1 - r) * (1 + r)) / (1 + r) ^ (d + 1) := by
          rw [pow_succ]; field_simp [h1pr_pos.ne']
      _ ≤ (1 - ‖u‖ ^ 2) / ‖u - y.1‖ ^ (d + 1) := by
          refine le_trans (div_le_div_of_nonneg_right h1u_ge (pow_nonneg h1pr_pos.le _)) ?_
          exact div_le_div_of_nonneg_left (by nlinarith [norm_nonneg u])
            (pow_pos (lt_of_lt_of_le h1r_pos hlo) _) (pow_le_pow_left₀ (lt_of_lt_of_le h1r_pos hlo).le hhi _)
  · calc (1 - ‖u‖ ^ 2) / ‖u - y.1‖ ^ (d + 1)
        ≤ (1 - ‖u‖ ^ 2) / (1 - ‖u‖) ^ (d + 1) := by
          have hlo' : 1 - ‖u‖ ≤ ‖u - y.1‖ := by
            have := norm_sub_norm_le y.1 u; rw [norm_sphere_val y, norm_sub_rev] at this; linarith
          exact div_le_div_of_nonneg_left (by nlinarith [norm_nonneg u])
            (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hlo' _)
      _ = (1 + ‖u‖) / (1 - ‖u‖) ^ d := by
          have hfac : 1 - ‖u‖ ^ 2 = (1 + ‖u‖) * (1 - ‖u‖) := by ring
          rw [hfac, pow_succ]; field_simp [show (1 - ‖u‖ : ℝ) ≠ 0 by linarith]
      _ ≤ (1 + r) / (1 - r) ^ d := by
          exact div_le_div₀ (by linarith) (by linarith) (pow_pos h1r_pos _)
            (pow_le_pow_left₀ h1r_pos.le (by linarith) _)

/-- Scaled Poisson representation on any ball `B(c, R)` avoiding `w`. -/
theorem poisson_ball_rep {d : ℕ} (hd : 2 ≤ d) (c w : E d) {R : ℝ} (hR : 0 < R)
    {x : E d} (hx : ‖x - c‖ < R) (hw : R ≤ ‖w - c‖) :
    Integrable (fun y : Sphere d => poissonK d (R⁻¹ • (x - c)) y.1 *
      ‖(c + R • y.1) - w‖ ^ (-((d : ℝ) - 1))) (σ d) ∧
    ∫ y : Sphere d, poissonK d (R⁻¹ • (x - c)) y.1 *
      ‖(c + R • y.1) - w‖ ^ (-((d : ℝ) - 1)) ∂(σ d) =
      ‖x - w‖ ^ (-((d : ℝ) - 1)) := by
  let a : E d := R⁻¹ • (x - c)
  let w' : E d := R⁻¹ • (w - c)
  have ha : ‖a‖ < 1 := by
    dsimp [a]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
    exact (div_lt_one hR).mpr hx
  have hw' : 1 ≤ ‖w'‖ := by
    dsimp [w']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
    exact (one_le_div hR).mpr hw
  have hrew : ∀ y : Sphere d, poissonK d a y.1 * ‖(c + R • y.1) - w‖ ^ (-((d : ℝ) - 1)) =
      R ^ (-((d : ℝ) - 1)) * (poissonK d a y.1 * ‖y.1 - w'‖ ^ (-((d : ℝ) - 1))) := fun y => by
    have hvec : (c + R • y.1) - w = R • (y.1 - w') := by
      dsimp [w']; rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]; abel
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg _)]
    ring
  change Integrable (fun y : Sphere d => poissonK d a y.1 * ‖(c + R • y.1) - w‖ ^ (-((d : ℝ) - 1))) (σ d) ∧
    ∫ y : Sphere d, poissonK d a y.1 * ‖(c + R • y.1) - w‖ ^ (-((d : ℝ) - 1)) ∂(σ d) =
      ‖x - w‖ ^ (-((d : ℝ) - 1))
  simp_rw [hrew]
  have hp := poisson_newton_kernel hd ha hw'
  refine ⟨hp.1.const_mul _, ?_⟩
  rw [integral_const_mul, hp.2]
  have haw : x - w = R • (a - w') := by
    dsimp [a, w']; rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, one_smul]; abel
  rw [haw, norm_smul, Real.norm_eq_abs, abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg _)]

lemma continuous_poissonK_right {d : ℕ} {u : E d} (hu : ‖u‖ < 1) :
    Continuous (fun y : Sphere d => poissonK d u y.1) := by
  unfold poissonK
  exact continuous_const.div ((continuous_const.sub continuous_subtype_val).norm.pow (d + 1))
    (fun y => pow_ne_zero (d + 1) (ne_of_gt (show 0 < ‖u - y.1‖ by
      have := norm_sub_norm_le y.1 u; rw [norm_sphere_val y, norm_sub_rev] at this; linarith)))

/-- Harnack inequality for finite sums of Newtonian potentials on a singularity-free ball `B(c, R)`. -/
theorem harnack_newton_sum {d : ℕ} (hd : 2 ≤ d) {ι : Type*} (s : Finset ι) (pts : ι → E d)
    (c : E d) {R : ℝ} (hR : 0 < R) (hfar : ∀ i ∈ s, R ≤ ‖pts i - c‖)
    {m : ℝ} (hlow : ∀ y : Sphere d, m ≤ ∑ i ∈ s, ‖(c + R • y.1) - pts i‖ ^ (-((d : ℝ) - 1)))
    {x : E d} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx : ‖x - c‖ ≤ r * R) :
    (∑ i ∈ s, ‖x - pts i‖ ^ (-((d : ℝ) - 1))) - m ≤
      ((1 + r) / (1 - r) ^ d) * ((∑ i ∈ s, ‖c - pts i‖ ^ (-((d : ℝ) - 1))) - m) := by
  have hxR : ‖x - c‖ < R := lt_of_le_of_lt hx (by nlinarith)
  let u : E d := R⁻¹ • (x - c)
  have hu : ‖u‖ ≤ r := by
    dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
    exact (div_le_iff₀ hR).mpr hx
  have hu1 : ‖u‖ < 1 := lt_of_le_of_lt hu hr1
  have hrep_x : ∑ i ∈ s, ‖x - pts i‖ ^ (-((d : ℝ) - 1)) =
      ∫ y : Sphere d, poissonK d u y.1 *
        (∑ i ∈ s, ‖(c + R • y.1) - pts i‖ ^ (-((d : ℝ) - 1))) ∂(σ d) := by
    have hsum : ∀ y : Sphere d, poissonK d u y.1 *
        (∑ i ∈ s, ‖(c + R • y.1) - pts i‖ ^ (-((d : ℝ) - 1))) =
        ∑ i ∈ s, (poissonK d u y.1 * ‖(c + R • y.1) - pts i‖ ^ (-((d : ℝ) - 1))) :=
      fun _ => Finset.mul_sum _ _ _
    simp_rw [hsum]
    rw [integral_finsetSum s fun i hi => (poisson_ball_rep hd c (pts i) hR hxR (hfar i hi)).1]
    refine Finset.sum_congr rfl fun i hi => ((poisson_ball_rep hd c (pts i) hR hxR (hfar i hi)).2).symm
  have hrep_c : ∑ i ∈ s, ‖c - pts i‖ ^ (-((d : ℝ) - 1)) =
      ∫ y : Sphere d, (∑ i ∈ s, ‖(c + R • y.1) - pts i‖ ^ (-((d : ℝ) - 1))) ∂(σ d) := by
    rw [integral_finsetSum s fun i hi => (newton_shell_sphere hd c (pts i) hR).1]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(newton_shell_sphere hd c (pts i) hR).2, norm_sub_rev c (pts i), max_eq_right (hfar i hi)]
  have hm_x : m = ∫ y : Sphere d, poissonK d u y.1 * m ∂(σ d) := by
    rw [integral_mul_const, poisson_integral_eq_one hd hu1, one_mul]
  have hm_c : m = ∫ _ : Sphere d, m ∂(σ d) := by
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  have hint_Psum : Integrable (fun y : Sphere d => poissonK d u y.1 *
      (∑ i ∈ s, ‖(c + R • y.1) - pts i‖ ^ (-((d : ℝ) - 1)))) (σ d) := by
    have hsum : (fun y : Sphere d => poissonK d u y.1 *
        (∑ i ∈ s, ‖(c + R • y.1) - pts i‖ ^ (-((d : ℝ) - 1)))) =
        fun y => ∑ i ∈ s, poissonK d u y.1 * ‖(c + R • y.1) - pts i‖ ^ (-((d : ℝ) - 1)) := by
      funext y; exact Finset.mul_sum _ _ _
    rw [hsum]
    exact integrable_finsetSum s fun i hi => (poisson_ball_rep hd c (pts i) hR hxR (hfar i hi)).1
  have hint_Pm : Integrable (fun y : Sphere d => poissonK d u y.1 * m) (σ d) :=
    ((continuous_poissonK_right hu1).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_sum : Integrable (fun y : Sphere d => ∑ i ∈ s, ‖(c + R • y.1) - pts i‖ ^ (-((d : ℝ) - 1))) (σ d) :=
    integrable_finsetSum s fun i _ => (newton_shell_sphere hd c (pts i) hR).1
  have hlhs_eq : (∑ i ∈ s, ‖x - pts i‖ ^ (-((d : ℝ) - 1))) - m =
      ∫ y : Sphere d, (poissonK d u y.1 * (∑ i ∈ s, ‖(c + R • y.1) - pts i‖ ^ (-((d : ℝ) - 1))) -
        poissonK d u y.1 * m) ∂(σ d) := by
    conv_lhs => rw [hrep_x, hm_x]
    exact (integral_sub hint_Psum hint_Pm).symm
  have hrhs_eq : ((1 + r) / (1 - r) ^ d) * ((∑ i ∈ s, ‖c - pts i‖ ^ (-((d : ℝ) - 1))) - m) =
      ∫ y : Sphere d, ((1 + r) / (1 - r) ^ d) *
        ((∑ i ∈ s, ‖(c + R • y.1) - pts i‖ ^ (-((d : ℝ) - 1))) - m) ∂(σ d) := by
    conv_lhs => rw [hrep_c, hm_c]
    rw [← integral_sub hint_sum (integrable_const m), ← integral_const_mul]
  rw [hlhs_eq, hrhs_eq]
  refine integral_mono (hint_Psum.sub hint_Pm) ((hint_sum.sub (integrable_const m)).const_mul _) fun y => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_right (poissonK_bounds hr0 hr1 hu y).2 (sub_nonneg.mpr (hlow y))

private def smearedU {d N : ℕ} (pts : Fin N → E d) (δ : ℝ) (z : E d) : ℝ :=
  ∑ j : Fin N, (max δ ‖z - pts j‖) ^ (-((d : ℝ) - 1))

private lemma continuous_smearedU {d N : ℕ} (pts : Fin N → E d) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (smearedU pts δ) :=
  continuous_finsetSum Finset.univ fun _ _ =>
    Continuous.rpow_const (continuous_const.max (continuous_id.sub continuous_const).norm) fun _ =>
      Or.inl (lt_of_lt_of_le hδ (le_max_left _ _)).ne'

private lemma smearedU_interior_le {d N : ℕ} (hd : 2 ≤ d) (pts : Fin N → E d) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j : Fin N, i ≠ j → 2 * δ < ‖pts i - pts j‖)
    {M : ℝ} (hM : ∀ i : Fin N, ∀ y : Sphere d, smearedU pts δ (pts i + δ • y.1) ≤ M)
    (i0 : Fin N) {zstar : E d} (hlt : ‖zstar - pts i0‖ < δ) :
    smearedU pts δ zstar ≤ M := by
  let u : E d := δ⁻¹ • (zstar - pts i0)
  have hu1 : ‖u‖ < 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), ← div_eq_inv_mul]
    exact (div_lt_one hδ).mpr hlt
  have hcontP : Continuous (fun y : Sphere d => poissonK d u y.1) := continuous_poissonK_right hu1
  have hterm : ∀ j : Fin N, (max δ ‖zstar - pts j‖) ^ (-((d : ℝ) - 1)) =
      ∫ y : Sphere d, poissonK d u y.1 *
        (max δ ‖(pts i0 + δ • y.1) - pts j‖) ^ (-((d : ℝ) - 1)) ∂(σ d) := by
    intro j
    by_cases hj : j = i0
    · subst hj
      rw [max_eq_left hlt.le]
      have hconst : ∀ y : Sphere d,
          (max δ ‖(pts j + δ • y.1) - pts j‖) ^ (-((d : ℝ) - 1)) = δ ^ (-((d : ℝ) - 1)) := fun y => by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ,
          norm_sphere_val y, mul_one, max_self]
      simp_rw [hconst]
      rw [integral_mul_const, poisson_integral_eq_one hd hu1, one_mul]
    · have hsepj : 2 * δ < ‖pts i0 - pts j‖ := hsep i0 j (Ne.symm hj)
      have hzj : δ ≤ ‖zstar - pts j‖ := by
        have htri : ‖pts i0 - pts j‖ ≤ ‖pts i0 - zstar‖ + ‖zstar - pts j‖ := by
          have := norm_add_le (pts i0 - zstar) (zstar - pts j)
          rwa [sub_add_sub_cancel] at this
        rw [norm_sub_rev (pts i0) zstar] at htri
        linarith
      have hfar : δ ≤ ‖pts j - pts i0‖ := by rw [norm_sub_rev]; linarith
      have hrep := (poisson_ball_rep hd (pts i0) (pts j) hδ hlt hfar).2
      rw [max_eq_right hzj, ← hrep]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [u]
      have hyj : δ ≤ ‖(pts i0 + δ • y.1) - pts j‖ := by
        have htri : ‖pts i0 - pts j‖ ≤ ‖pts i0 - (pts i0 + δ • y.1)‖ + ‖(pts i0 + δ • y.1) - pts j‖ := by
          have := norm_add_le (pts i0 - (pts i0 + δ • y.1)) ((pts i0 + δ • y.1) - pts j)
          rwa [sub_add_sub_cancel] at this
        have h1 : ‖pts i0 - (pts i0 + δ • y.1)‖ = δ := by
          rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ,
            norm_sphere_val y, mul_one]
        linarith
      rw [max_eq_right hyj]
  have hint_each : ∀ j : Fin N, Integrable (fun y : Sphere d =>
      poissonK d u y.1 * (max δ ‖(pts i0 + δ • y.1) - pts j‖) ^ (-((d : ℝ) - 1))) (σ d) := fun j =>
    (hcontP.mul (Continuous.rpow_const (continuous_const.max
      ((continuous_const.add (continuous_subtype_val.const_smul δ)).sub continuous_const).norm)
      fun _ => Or.inl (lt_of_lt_of_le hδ (le_max_left _ _)).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hU_eq : smearedU pts δ zstar =
      ∫ y : Sphere d, poissonK d u y.1 * smearedU pts δ (pts i0 + δ • y.1) ∂(σ d) := by
    have hsum_fn : (fun y : Sphere d => poissonK d u y.1 * smearedU pts δ (pts i0 + δ • y.1)) =
        fun y => ∑ j : Fin N, poissonK d u y.1 * (max δ ‖(pts i0 + δ • y.1) - pts j‖) ^ (-((d : ℝ) - 1)) := by
      funext y; exact Finset.mul_sum _ _ _
    rw [hsum_fn, integral_finsetSum Finset.univ (fun j _ => hint_each j)]
    exact Finset.sum_congr rfl fun j _ => hterm j
  have hint_PU : Integrable (fun y : Sphere d =>
      poissonK d u y.1 * smearedU pts δ (pts i0 + δ • y.1)) (σ d) :=
    (hcontP.mul ((continuous_smearedU pts hδ).comp
      (continuous_const.add (continuous_subtype_val.const_smul δ)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_PM : Integrable (fun y : Sphere d => poissonK d u y.1 * M) (σ d) :=
    (hcontP.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hU_eq]
  calc ∫ y : Sphere d, poissonK d u y.1 * smearedU pts δ (pts i0 + δ • y.1) ∂(σ d)
      ≤ ∫ y : Sphere d, poissonK d u y.1 * M ∂(σ d) := by
        refine integral_mono hint_PU hint_PM fun y => ?_
        have hp_nn : 0 ≤ poissonK d u y.1 :=
          div_nonneg (by nlinarith [norm_nonneg u]) (pow_nonneg (norm_nonneg _) _)
        exact mul_le_mul_of_nonneg_left (hM i0 y) hp_nn
    _ = M := by rw [integral_mul_const, poisson_integral_eq_one hd hu1, one_mul]

/-- Mean-value maximum principle for smeared Newtonian potentials `U_δ(z) = ∑ (max δ ‖z - x_i‖)^{-(d-1)}`:
if `U_δ ≤ M` on every small sphere `S(x_i, δ)` (with disjoint balls `‖x_i - x_j‖ > 2 δ`),
then `U_δ(z) ≤ M` for EVERY `z ∈ E d`! -/
theorem max_principle_smeared_newton {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (pts : Fin N → E d) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j : Fin N, i ≠ j → 2 * δ < ‖pts i - pts j‖)
    {M : ℝ} (hM : ∀ i : Fin N, ∀ y : Sphere d,
      ∑ j : Fin N, (max δ ‖(pts i + δ • y.1) - pts j‖) ^ (-((d : ℝ) - 1)) ≤ M) :
    ∀ z : E d, ∑ j : Fin N, (max δ ‖z - pts j‖) ^ (-((d : ℝ) - 1)) ≤ M := by
  change ∀ z : E d, smearedU pts δ z ≤ M
  have hM' : ∀ i : Fin N, ∀ y : Sphere d, smearedU pts δ (pts i + δ • y.1) ≤ M := hM
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hU_cont : Continuous (smearedU pts δ) := continuous_smearedU pts hδ
  have hU_pos : ∀ z : E d, 0 < smearedU pts δ z := fun z => by
    have h0 : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    exact Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (le_max_left _ _)) _)
      ⟨⟨0, by omega⟩, h0⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (hU_pos _) (hM' ⟨0, by omega⟩ (e0 d))
  let Pmax : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j : Fin N => ‖pts j‖)
  let R_big : ℝ := Pmax + δ + ((2 * (N : ℝ)) / M) ^ (1 / ((d : ℝ) - 1)) + 1
  have hR_big_pos : 0 < R_big := by
    have hP : 0 ≤ Pmax := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j : Fin N => ‖pts j‖) (Finset.mem_univ ⟨0, by omega⟩))
    positivity
  have hU_outside : ∀ z : E d, R_big ≤ ‖z‖ → smearedU pts δ z < M := by
    intro z hz
    have hterm : ∀ j : Fin N, (max δ ‖z - pts j‖) ^ (-((d : ℝ) - 1)) < M / (N : ℝ) := by
      intro j
      have hpj : ‖pts j‖ ≤ Pmax := Finset.le_sup' (fun j : Fin N => ‖pts j‖) (Finset.mem_univ j)
      have hdist : ((2 * (N : ℝ)) / M) ^ (1 / ((d : ℝ) - 1)) < ‖z - pts j‖ := by
        have htri := norm_sub_norm_le z (pts j)
        have : Pmax + δ + ((2 * (N : ℝ)) / M) ^ (1 / ((d : ℝ) - 1)) + 1 ≤ ‖z‖ := hz
        linarith
      have hmax : ((2 * (N : ℝ)) / M) ^ (1 / ((d : ℝ) - 1)) < max δ ‖z - pts j‖ :=
        lt_of_lt_of_le hdist (le_max_right _ _)
      have hbase_pos : 0 < (2 * (N : ℝ)) / M := by
        have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
        positivity
      have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
      have hlt := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hbase_pos _) hmax
        (neg_neg_of_pos hd1_pos)
      rw [← Real.rpow_mul hbase_pos.le] at hlt
      have hexp : 1 / ((d : ℝ) - 1) * -((d : ℝ) - 1) = -1 := by field_simp [hd1_pos.ne']
      rw [hexp, Real.rpow_neg_one, inv_div] at hlt
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hhalf : M / (2 * (N : ℝ)) < M / (N : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hNpos]; nlinarith
      exact lt_trans hlt hhalf
    have hsum : smearedU pts δ z < ∑ _ : Fin N, M / (N : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j _ => hterm j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rwa [mul_div_cancel₀ _ hNpos.ne'] at hsum
  by_contra hnot
  have hex : ∃ z0 : E d, M < smearedU pts δ z0 := by
    by_contra hno
    exact hnot fun z => le_of_not_gt fun hlt => hno ⟨z, hlt⟩
  rcases hex with ⟨z0, hz0⟩
  have hcomp : IsCompact (Metric.closedBall (0 : E d) R_big) := isCompact_closedBall 0 R_big
  have hne_ball : (Metric.closedBall (0 : E d) R_big).Nonempty := ⟨0, by simp [hR_big_pos.le]⟩
  obtain ⟨z_m, hzm_in, hzm_max⟩ := hcomp.exists_isMaxOn hne_ball hU_cont.continuousOn
  have hglobal_max : ∀ z : E d, smearedU pts δ z ≤ smearedU pts δ z_m := by
    intro z
    by_cases hz : ‖z‖ ≤ R_big
    · exact hzm_max (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    · have hgt : R_big < ‖z‖ := lt_of_not_ge hz
      have hz0_in : z0 ∈ Metric.closedBall (0 : E d) R_big := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt0
        linarith [hU_outside z0 (lt_of_not_ge hgt0).le]
      exact le_trans (hU_outside z hgt.le).le (le_trans hz0.le (hzm_max hz0_in))
  have hM_lt : M < smearedU pts δ z_m := lt_of_lt_of_le hz0 (hglobal_max z0)
  let MaxSet : Set (E d) := Metric.closedBall (0 : E d) R_big ∩ {z : E d | smearedU pts δ z = smearedU pts δ z_m}
  have hMax_comp : IsCompact MaxSet :=
    hcomp.inter_right (isClosed_eq hU_cont continuous_const)
  have hMax_ne : MaxSet.Nonempty := ⟨z_m, hzm_in, rfl⟩
  obtain ⟨zstar, ⟨hzstar_ball, hzstar_val⟩, hzstar_norm⟩ :=
    hMax_comp.exists_isMaxOn hMax_ne continuous_norm.continuousOn
  have hzstar_eq : smearedU pts δ zstar = smearedU pts δ z_m := hzstar_val
  by_cases hin : ∃ i : Fin N, ‖zstar - pts i‖ ≤ δ
  · rcases hin with ⟨i0, hi0⟩
    by_cases hbd : ‖zstar - pts i0‖ = δ
    · let y0 : Sphere d := ⟨δ⁻¹ • (zstar - pts i0), by
        simp only [Sphere, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hδ, hbd]
        exact inv_mul_cancel₀ hδ.ne'⟩
      have hzeq : zstar = pts i0 + δ • y0.1 := by
        dsimp [y0]; rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]; abel
      have hle := hM' i0 y0
      rw [← hzeq] at hle
      linarith
    · have hlt : ‖zstar - pts i0‖ < δ := lt_of_le_of_ne hi0 hbd
      have hU_le_M := smearedU_interior_le hd pts hδ hsep hM' i0 hlt
      linarith
  · have hin' : ∀ i : Fin N, δ < ‖zstar - pts i‖ := fun i => lt_of_not_ge fun h => hin ⟨i, h⟩
    have hne_fin : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let r_min : ℝ := Finset.univ.inf' hne_fin (fun j : Fin N => ‖zstar - pts j‖ - δ)
    have hr_min_pos : 0 < r_min := by
      exact (Finset.lt_inf'_iff hne_fin).mpr fun j _ => by linarith [hin' j]
    let ε : ℝ := r_min / 2
    have hεpos : 0 < ε := half_pos hr_min_pos
    have hfar_all : ∀ j : Fin N, δ + ε < ‖zstar - pts j‖ := fun j => by
      have hle : r_min ≤ ‖zstar - pts j‖ - δ :=
        Finset.inf'_le (fun j : Fin N => ‖zstar - pts j‖ - δ) (Finset.mem_univ j)
      dsimp [ε]; linarith
    have hmv : smearedU pts δ zstar = ∫ y : Sphere d, smearedU pts δ (zstar + ε • y.1) ∂(σ d) := by
      have hsum : ∀ y : Sphere d, smearedU pts δ (zstar + ε • y.1) =
          ∑ j : Fin N, ‖(zstar + ε • y.1) - pts j‖ ^ (-((d : ℝ) - 1)) := fun y => by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdist : δ ≤ ‖(zstar + ε • y.1) - pts j‖ := by
          have htri : ‖zstar - pts j‖ ≤ ‖ε • y.1‖ + ‖(zstar + ε • y.1) - pts j‖ := by
            have h1 := norm_add_le (-(ε • y.1)) ((zstar + ε • y.1) - pts j)
            rw [norm_neg] at h1
            have hvec : -(ε • y.1) + ((zstar + ε • y.1) - pts j) = zstar - pts j := by abel
            rwa [hvec] at h1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεpos, norm_sphere_val y, mul_one] at htri
          linarith [hfar_all j]
        rw [max_eq_right hdist]
      simp_rw [hsum]
      rw [integral_finsetSum Finset.univ (fun j _ => (newton_shell_sphere hd zstar (pts j) hεpos).1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(newton_shell_sphere hd zstar (pts j) hεpos).2,
        max_eq_right (hin' j).le, max_eq_right (by linarith [hfar_all j] : ε ≤ ‖zstar - pts j‖)]
    have hcont_shift : Continuous (fun y : Sphere d => smearedU pts δ (zstar + ε • y.1)) :=
      hU_cont.comp (continuous_const.add (continuous_subtype_val.const_smul ε))
    have hdiff_zero : ∀ y : Sphere d, smearedU pts δ zstar - smearedU pts δ (zstar + ε • y.1) = 0 := by
      refine eq_zero_of_continuous_nonneg_integral_zero hd
        (continuous_const.sub hcont_shift)
        (fun y => sub_nonneg.mpr (by rw [hzstar_eq]; exact hglobal_max _)) ?_
      rw [integral_sub (integrable_const _)
        (hcont_shift.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        ← hmv, sub_self]
    let y_out : Sphere d :=
      if hz : zstar = 0 then e0 d else
        ⟨‖zstar‖⁻¹ • zstar, by
          simp [Sphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩
    have hnorm_gt : ‖zstar‖ < ‖zstar + ε • y_out.1‖ := by
      by_cases hz : zstar = 0
      · simp [hz, y_out, norm_smul, abs_of_pos hεpos, hεpos]
      · have hpos : 0 < ‖zstar‖ := norm_pos_iff.mpr hz
        have hvec : zstar + ε • y_out.1 = (1 + ε * ‖zstar‖⁻¹) • zstar := by
          simp only [y_out, hz, ↓reduceDIte]
          rw [smul_smul, add_smul, one_smul]
        rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have : 0 < ε * ‖zstar‖⁻¹ * ‖zstar‖ := by field_simp [hpos.ne']; exact hεpos
        nlinarith
    have hU_out : smearedU pts δ (zstar + ε • y_out.1) = smearedU pts δ z_m := by
      linarith [hdiff_zero y_out, hzstar_eq]
    have hball_out : zstar + ε • y_out.1 ∈ Metric.closedBall (0 : E d) R_big := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      linarith [hU_outside (zstar + ε • y_out.1) (lt_of_not_ge hgt).le]
    have hle_norm : ‖zstar + ε • y_out.1‖ ≤ ‖zstar‖ :=
      hzstar_norm ⟨hball_out, hU_out⟩
    linarith

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint

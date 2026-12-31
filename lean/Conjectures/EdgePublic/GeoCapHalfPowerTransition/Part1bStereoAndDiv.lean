import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Pointwise
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv

/-! ### Stereographic projection and exact Jacobian -/

noncomputable def stdTangentEmbed (d : ℕ) : Ed d →ₗᵢ[ℝ] Amb d where
  toFun u := (splitAmb d).symm (WithLp.toLp 2 (0, u))
  map_add' u v := by
    rw [← map_add]
    congr 1
    apply WithLp.ofLp_injective
    ext <;> simp
  map_smul' c u := by
    rw [← map_smul]
    congr 1
    apply WithLp.ofLp_injective
    ext <;> simp
  norm_map' u := by
    change ‖(splitAmb d).symm (WithLp.toLp 2 (0, u))‖ = ‖u‖
    rw [LinearIsometryEquiv.norm_map, WithLp.norm_toLp_snd]

lemma stdTangentEmbed_ortho {d : ℕ} (u : Ed d) :
    ⟪stdTangentEmbed d u, (northPole d : Amb d)⟫ = 0 := by
  rw [northPole, EuclideanSpace.inner_single_right, one_mul]
  rfl

noncomputable def tangentFrame {d : ℕ} (z : S d) : Ed d →ₗᵢ[ℝ] Amb d :=
  (Classical.choose (exists_isometry_map_eq (northPole d) z)).toLinearIsometry.comp
    (stdTangentEmbed d)

lemma tangentFrame_ortho {d : ℕ} (z : S d) (u : Ed d) :
    ⟪tangentFrame z u, (z : Amb d)⟫ = 0 := by
  unfold tangentFrame
  set U := Classical.choose (exists_isometry_map_eq (northPole d) z)
  have hU : U (northPole d).1 = z.1 := Classical.choose_spec (exists_isometry_map_eq (northPole d) z)
  change ⟪U (stdTangentEmbed d u), z.1⟫ = 0
  rw [← hU, LinearIsometryEquiv.inner_map_map]
  exact stdTangentEmbed_ortho u

noncomputable def stereoWeight (h : ℝ) {d : ℕ} (u : Ed d) : ℝ :=
  Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4)

lemma stereoWeight_pos (h : ℝ) {d : ℕ} (u : Ed d) : 0 < stereoWeight h u :=
  Real.sqrt_pos.mpr (by positivity)

lemma stereoWeight_sq (h : ℝ) {d : ℕ} (u : Ed d) :
    stereoWeight h u ^ 2 = 1 + h ^ 2 * ‖u‖ ^ 2 / 4 :=
  Real.sq_sqrt (by positivity)

noncomputable def stereo {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (h : ℝ) (u : Ed d) : Amb d :=
  ((1 - h ^ 2 * ‖u‖ ^ 2 / 4) / (1 + h ^ 2 * ‖u‖ ^ 2 / 4)) • (z : Amb d) +
  (h / (1 + h ^ 2 * ‖u‖ ^ 2 / 4)) • U u

lemma stereo_norm {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) (h : ℝ) (u : Ed d) :
    ‖stereo z U h u‖ = 1 := by
  have hz : ‖(z : Amb d)‖ = 1 := by simp [Metric.mem_sphere]
  have hden : 0 < 1 + h ^ 2 * ‖u‖ ^ 2 / 4 := by positivity
  have hsq : ‖stereo z U h u‖ ^ 2 = 1 := by
    unfold stereo
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, hU u, mul_zero, mul_zero, mul_zero, add_zero,
      norm_smul, norm_smul, hz, mul_one, U.norm_map,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
    field_simp [hden.ne']
    ring
  nlinarith [norm_nonneg (stereo z U h u)]

noncomputable def stereoS {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) (h : ℝ) (u : Ed d) : S d :=
  ⟨stereo z U h u, by rw [Metric.mem_sphere, dist_zero_right]; exact stereo_norm z U hU h u⟩

lemma stereo_chord_dist {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) {h : ℝ} (hh : 0 < h) (u v : Ed d) :
    ‖stereo z U h u - stereo z U h v‖ / h =
      ‖u - v‖ / (stereoWeight h u * stereoWeight h v) := by
  have hz : ‖(z : Amb d)‖ = 1 := by simp [Metric.mem_sphere]
  have hbu : 0 < stereoWeight h u := stereoWeight_pos h u
  have hbv : 0 < stereoWeight h v := stereoWeight_pos h v
  have hdenu : 1 + h ^ 2 * ‖u‖ ^ 2 / 4 = stereoWeight h u ^ 2 := (stereoWeight_sq h u).symm
  have hdenv : 1 + h ^ 2 * ‖v‖ ^ 2 / 4 = stereoWeight h v ^ 2 := (stereoWeight_sq h v).symm
  have hinn : ⟪stereo z U h u, stereo z U h v⟫ =
      ((1 - h ^ 2 * ‖u‖ ^ 2 / 4) * (1 - h ^ 2 * ‖v‖ ^ 2 / 4) + h ^ 2 * ⟪u, v⟫) /
        (stereoWeight h u ^ 2 * stereoWeight h v ^ 2) := by
    unfold stereo
    have hzv : ⟪(z : Amb d), U v⟫ = 0 := by rw [real_inner_comm]; exact hU v
    rw [hdenu, hdenv, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hz, one_pow, mul_one, hzv, hU u,
      LinearIsometry.inner_map_map]
    field_simp [hbu.ne', hbv.ne']
    ring
  have hsq : (‖stereo z U h u - stereo z U h v‖ / h) ^ 2 =
      (‖u - v‖ / (stereoWeight h u * stereoWeight h v)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, norm_sub_sq_real,
      stereo_norm z U hU h u, stereo_norm z U hU h v, hinn, norm_sub_sq_real]
    have h1 := stereoWeight_sq h u
    have h2 := stereoWeight_sq h v
    field_simp [hh.ne', hbu.ne', hbv.ne']
    nlinarith
  have hnn1 : 0 ≤ ‖stereo z U h u - stereo z U h v‖ / h := by positivity
  have hnn2 : 0 ≤ ‖u - v‖ / (stereoWeight h u * stereoWeight h v) := by positivity
  nlinarith

lemma stereo_dist_center {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) {h : ℝ} (hh : 0 < h) (u : Ed d) :
    ‖stereo z U h u - (z : Amb d)‖ / h = ‖u‖ / stereoWeight h u := by
  have h0 : stereo z U h 0 = (z : Amb d) := by
    unfold stereo
    simp
  have hbw0 : stereoWeight h (0 : Ed d) = 1 := by
    unfold stereoWeight; simp
  have := stereo_chord_dist z U hU hh u 0
  simpa [h0, hbw0] using this

noncomputable def tangentProj {d : ℕ} (U : Ed d →ₗᵢ[ℝ] Amb d) (y : Amb d) : Ed d :=
  WithLp.toLp 2 fun i : Fin d => ⟪y, U (EuclideanSpace.single i 1)⟫

lemma tangentProj_apply_U {d : ℕ} (U : Ed d →ₗᵢ[ℝ] Amb d) (u : Ed d) :
    tangentProj U (U u) = u := by
  ext i
  simp [tangentProj, LinearIsometry.inner_map_map, EuclideanSpace.inner_single_right]

lemma tangentProj_apply_orth {d : ℕ} {z : S d} (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) :
    tangentProj U (z : Amb d) = 0 := by
  ext i
  simp [tangentProj, real_inner_comm (U _) (z : Amb d), hU]

lemma tangentProj_linear {d : ℕ} (U : Ed d →ₗᵢ[ℝ] Amb d) :
    (∀ x y, tangentProj U (x + y) = tangentProj U x + tangentProj U y) ∧
    (∀ (c : ℝ) x, tangentProj U (c • x) = c • tangentProj U x) := by
  constructor
  · intro x y; ext i; simp [tangentProj, inner_add_left]
  · intro c x; ext i; simp [tangentProj, real_inner_smul_left]

lemma inner_tangentProj {d : ℕ} (U : Ed d →ₗᵢ[ℝ] Amb d) (y : Amb d) (w : Ed d) :
    ⟪tangentProj U y, w⟫ = ⟪y, U w⟫ := by
  have hw : w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hw, map_sum]
  simp_rw [map_smul, inner_sum, real_inner_smul_right]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, tangentProj, mul_comm]

lemma amb_ortho_decomp {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) (y : Amb d) :
    y = ⟪y, (z : Amb d)⟫ • (z : Amb d) + U (tangentProj U y) := by
  have hz : ‖(z : Amb d)‖ = 1 := by simp [Metric.mem_sphere]
  let T : ℝ × Ed d →ₗ[ℝ] Amb d :=
    { toFun := fun p => p.1 • (z : Amb d) + U p.2
      map_add' := fun p q => by simp [add_smul, map_add]; abel
      map_smul' := fun c p => by simp [smul_add, smul_smul, map_smul] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, u⟩ h0
    have hnorm : ‖a • (z : Amb d) + U u‖ ^ 2 = a ^ 2 + ‖u‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm (U u) (z : Amb d), hU u,
        mul_zero, mul_zero, add_zero, norm_smul, hz, mul_one, Real.norm_eq_abs, sq_abs,
        U.norm_map]
    have hsq : a ^ 2 + ‖u‖ ^ 2 = 0 := by
      rw [← hnorm]; change ‖T (a, u)‖ ^ 2 = 0; rw [h0, norm_zero, zero_pow two_ne_zero]
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg ‖u‖]
    have hu : u = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg a, sq_nonneg ‖u‖, norm_nonneg u])
    exact Prod.ext ha hu
  have hT_surj : Function.Surjective T := by
    have hdim : Module.finrank ℝ (ℝ × Ed d) = Module.finrank ℝ (Amb d) := by
      simp [Ed, Amb, Module.finrank_prod]; omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hT_inj
  obtain ⟨⟨a, u⟩, hy⟩ := hT_surj y
  have hy_eq : y = a • (z : Amb d) + U u := hy.symm
  have ha : ⟪y, (z : Amb d)⟫ = a := by
    rw [hy_eq, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hz, one_pow,
      mul_one, hU u, add_zero]
  have hu : tangentProj U y = u := by
    rw [hy_eq, (tangentProj_linear U).1, (tangentProj_linear U).2,
      tangentProj_apply_orth U hU, smul_zero, zero_add, tangentProj_apply_U]
  rw [ha, hu, hy_eq]

noncomputable def stereoInv {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (h : ℝ) (y : Amb d) : Ed d :=
  (2 / (h * (1 + ⟪y, (z : Amb d)⟫))) • tangentProj U y

lemma stereoInv_stereo {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) {h : ℝ} (hh : 0 < h) (u : Ed d) :
    stereoInv z U h (stereo z U h u) = u := by
  have hz : ‖(z : Amb d)‖ = 1 := by simp [Metric.mem_sphere]
  have hden : 0 < 1 + h ^ 2 * ‖u‖ ^ 2 / 4 := by positivity
  have hinn : ⟪stereo z U h u, (z : Amb d)⟫ =
      (1 - h ^ 2 * ‖u‖ ^ 2 / 4) / (1 + h ^ 2 * ‖u‖ ^ 2 / 4) := by
    unfold stereo
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hz, one_pow, mul_one, hU u, mul_zero, add_zero]
  have h1c : 1 + ⟪stereo z U h u, (z : Amb d)⟫ = 2 / (1 + h ^ 2 * ‖u‖ ^ 2 / 4) := by
    rw [hinn]; field_simp [hden.ne']; ring
  have htp : tangentProj U (stereo z U h u) = (h / (1 + h ^ 2 * ‖u‖ ^ 2 / 4)) • u := by
    unfold stereo
    rw [(tangentProj_linear U).1, (tangentProj_linear U).2, (tangentProj_linear U).2,
      tangentProj_apply_orth U hU, smul_zero, zero_add, tangentProj_apply_U]
  unfold stereoInv
  rw [h1c, htp, smul_smul]
  have hcoef : 2 / (h * (2 / (1 + h ^ 2 * ‖u‖ ^ 2 / 4))) * (h / (1 + h ^ 2 * ‖u‖ ^ 2 / 4)) = 1 := by
    field_simp [hh.ne', hden.ne']
  rw [hcoef, one_smul]

lemma stereo_stereoInv {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) {h : ℝ} (hh : 0 < h)
    {y : S d} (hy : (y : Amb d) ≠ -(z : Amb d)) :
    stereo z U h (stereoInv z U h (y : Amb d)) = (y : Amb d) := by
  have hz : ‖(z : Amb d)‖ = 1 := by simp [Metric.mem_sphere]
  have hy1 : ‖(y : Amb d)‖ = 1 := by simp [Metric.mem_sphere]
  set c := ⟪(y : Amb d), (z : Amb d)⟫
  set v := tangentProj U (y : Amb d)
  have hdecomp : (y : Amb d) = c • (z : Amb d) + U v := amb_ortho_decomp z U hU y
  have h1c_pos : 0 < 1 + c := by
    have hnorm_pos : 0 < ‖(y : Amb d) + (z : Amb d)‖ ^ 2 := by
      refine pow_pos (norm_pos_iff.mpr ?_) 2
      intro h0
      exact hy (eq_neg_of_add_eq_zero_left h0)
    have hsq : ‖(y : Amb d) + (z : Amb d)‖ ^ 2 = 2 * (1 + c) := by
      rw [norm_add_sq_real, hy1, hz]; ring
    linarith
  have hv_sq : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    have h1 : ‖(y : Amb d)‖ ^ 2 = c ^ 2 + ‖v‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm (U v) (z : Amb d), hU v,
        mul_zero, mul_zero, add_zero, norm_smul, hz, mul_one, Real.norm_eq_abs, sq_abs,
        U.norm_map]
    rw [hy1, one_pow] at h1
    linarith
  have hu_sq : h ^ 2 * ‖stereoInv z U h (y : Amb d)‖ ^ 2 / 4 = (1 - c) / (1 + c) := by
    change h ^ 2 * ‖(2 / (h * (1 + c))) • v‖ ^ 2 / 4 = (1 - c) / (1 + c)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv_sq]
    field_simp [hh.ne', h1c_pos.ne']
    ring
  unfold stereo
  rw [hu_sq]
  have hc1 : (1 - (1 - c) / (1 + c)) / (1 + (1 - c) / (1 + c)) = c := by
    field_simp [h1c_pos.ne']; ring
  have hc2 : h / (1 + (1 - c) / (1 + c)) = h * (1 + c) / 2 := by
    field_simp [h1c_pos.ne']; ring
  rw [hc1, hc2]
  change c • (z : Amb d) + (h * (1 + c) / 2) • U ((2 / (h * (1 + c))) • v) = (y : Amb d)
  rw [map_smul, smul_smul]
  have hc3 : h * (1 + c) / 2 * (2 / (h * (1 + c))) = 1 := by
    field_simp [hh.ne', h1c_pos.ne']
  rw [hc3, one_smul, ← hdecomp]

lemma stereoWeight_stereoInv {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0) {h : ℝ} (hh : 0 < h)
    {y : S d} (hy : (y : Amb d) ≠ -(z : Amb d)) :
    stereoWeight h (stereoInv z U h (y : Amb d)) =
      Real.sqrt (2 / (1 + ⟪(y : Amb d), (z : Amb d)⟫)) := by
  have hz : ‖(z : Amb d)‖ = 1 := by simp
  have hy1 : ‖(y : Amb d)‖ = 1 := by simp
  set c := ⟪(y : Amb d), (z : Amb d)⟫
  set v := tangentProj U (y : Amb d)
  have h1c_pos : 0 < 1 + c := by
    have hnorm_pos : 0 < ‖(y : Amb d) + (z : Amb d)‖ ^ 2 := by
      refine pow_pos (norm_pos_iff.mpr ?_) 2
      intro h0; exact hy (eq_neg_of_add_eq_zero_left h0)
    have hsq : ‖(y : Amb d) + (z : Amb d)‖ ^ 2 = 2 * (1 + c) := by
      rw [norm_add_sq_real, hy1, hz]; ring
    linarith
  have hv_sq : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    have h1 : ‖(y : Amb d)‖ ^ 2 = c ^ 2 + ‖v‖ ^ 2 := by
      conv_lhs => rw [amb_ortho_decomp z U hU y]
      change ‖c • (z : Amb d) + U v‖ ^ 2 = c ^ 2 + ‖v‖ ^ 2
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm (U v) (z : Amb d), hU v,
        mul_zero, mul_zero, add_zero, norm_smul, hz, mul_one, Real.norm_eq_abs, sq_abs,
        U.norm_map]
    rw [hy1, one_pow] at h1
    linarith
  unfold stereoWeight
  congr 1
  change 1 + h ^ 2 * ‖(2 / (h * (1 + c))) • v‖ ^ 2 / 4 = 2 / (1 + c)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv_sq]
  field_simp [hh.ne', h1c_pos.ne']
  ring

private lemma stereo_radial_subst {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh : 0 < h)
    {g : S d → ℝ≥0∞} (hg : Measurable g) (ω : Metric.sphere (0 : Ed d) 1) :
    ENNReal.ofReal (h ^ (-(d : ℝ))) *
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal ((Real.sin θ) ^ (d - 1)) * g (slicePt θ ω) ∂volume =
    ∫⁻ ρ in Ioi (0 : ℝ),
      ENNReal.ofReal (ρ ^ (d - 1)) *
        (g (stereoS (northPole d) (stdTangentEmbed d) stdTangentEmbed_ortho h (ρ • (ω : Ed d))) *
          ENNReal.ofReal ((stereoWeight h (ρ • (ω : Ed d))) ^ (-2 * (d : ℝ)))) ∂volume := by
  let ψ : ℝ → ℝ := fun ρ => 2 * Real.arctan (h * ρ / 2)
  let ψ' : ℝ → ℝ := fun ρ => h / (1 + h ^ 2 * ρ ^ 2 / 4)
  have hderiv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' ρ) (Ioi 0) ρ := by
    intro ρ _
    have h1 : HasDerivAt (fun x : ℝ => h * x / 2) (h / 2) ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul h).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => Real.arctan (h * x / 2))
        ((1 / (1 + (h * ρ / 2) ^ 2)) * (h / 2)) ρ :=
      HasDerivAt.comp (h₂ := Real.arctan) (h := fun x : ℝ => h * x / 2) ρ
        (Real.hasDerivAt_arctan (h * ρ / 2)) h1
    have h3 : HasDerivAt ψ (2 * ((1 / (1 + (h * ρ / 2) ^ 2)) * (h / 2))) ρ := h2.const_mul 2
    have heq : 2 * ((1 / (1 + (h * ρ / 2) ^ 2)) * (h / 2)) = ψ' ρ := by
      simp only [ψ']
      have hpos : 0 < 1 + h ^ 2 * ρ ^ 2 / 4 := by positivity
      have hsq : (h * ρ / 2) ^ 2 = h ^ 2 * ρ ^ 2 / 4 := by ring
      rw [hsq]
      field_simp [hpos.ne']
    rw [heq] at h3
    exact h3.hasDerivWithinAt
  have hinj : InjOn ψ (Ioi 0) := by
    intro ρ₁ _ ρ₂ _ heq
    have harc : Real.arctan (h * ρ₁ / 2) = Real.arctan (h * ρ₂ / 2) := by linarith
    have heq' : h * ρ₁ / 2 = h * ρ₂ / 2 := Real.arctan_injective harc
    have : h * ρ₁ = h * ρ₂ := by linarith
    exact mul_left_cancel₀ hh.ne' this
  have himg : ψ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) Real.pi := by
    ext θ
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, ψ]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact ⟨by linarith [Real.arctan_pos.mpr (by positivity : 0 < h * ρ / 2)],
        by linarith [Real.arctan_lt_pi_div_two (h * ρ / 2)]⟩
    · rintro ⟨hθ1, hθ2⟩
      have htan_pos : 0 < Real.tan (θ / 2) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
      refine ⟨2 * Real.tan (θ / 2) / h, by positivity, ?_⟩
      have hsimp : h * (2 * Real.tan (θ / 2) / h) / 2 = Real.tan (θ / 2) := by
        field_simp [hh.ne']
      rw [hsimp, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)]
      ring
  have hψ_cont : Continuous ψ :=
    continuous_const.mul (Real.continuous_arctan.comp ((continuous_const.mul continuous_id).div_const 2))
  have hψ'_cont : Continuous ψ' :=
    continuous_const.div
      (continuous_const.add ((continuous_const.mul (continuous_id.pow 2)).div_const 4))
      (fun ρ => (by positivity : 0 < 1 + h ^ 2 * ρ ^ 2 / 4).ne')
  have hm_integrand : Measurable (fun ρ : ℝ =>
      ENNReal.ofReal |ψ' ρ| * (ENNReal.ofReal (Real.sin (ψ ρ) ^ (d - 1)) * g (slicePt (ψ ρ) ω))) := by
    refine (ENNReal.measurable_ofReal.comp hψ'_cont.abs.measurable).mul ?_
    refine (ENNReal.measurable_ofReal.comp ((Real.continuous_sin.comp hψ_cont).pow (d - 1)).measurable).mul ?_
    refine hg.comp (Measurable.subtype_mk ?_)
    exact (splitAmb d).symm.continuous.measurable.comp
      ((MeasurableEquiv.toLp 2 (ℝ × Ed d)).measurable.comp
        ((Real.continuous_cos.comp hψ_cont).measurable.prodMk
          ((Real.continuous_sin.comp hψ_cont).measurable.smul measurable_const)))
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj,
    ← lintegral_const_mul _ hm_integrand]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
  have hω1 : ‖(ω : Ed d)‖ = 1 := by simp [Metric.mem_sphere]
  have hnorm_u : ‖ρ • (ω : Ed d)‖ = ρ := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le, hω1, mul_one]
  set t := h * ρ / 2
  have hden : 1 + t ^ 2 = 1 + h ^ 2 * ρ ^ 2 / 4 := by simp [t]; ring
  have hden_pos : 0 < 1 + h ^ 2 * ρ ^ 2 / 4 := by positivity
  have hcos_psi : Real.cos (ψ ρ) = (1 - h ^ 2 * ρ ^ 2 / 4) / (1 + h ^ 2 * ρ ^ 2 / 4) := by
    simp only [ψ]
    rw [Real.cos_two_mul, Real.cos_arctan]
    have hsq : (1 / Real.sqrt (1 + t ^ 2)) ^ 2 = 1 / (1 + t ^ 2) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [hsq, hden]
    field_simp [hden_pos.ne']
    ring
  have hsin_psi : Real.sin (ψ ρ) = h * ρ / (1 + h ^ 2 * ρ ^ 2 / 4) := by
    simp only [ψ]
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    calc 2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2))
        = (2 * t) / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by ring
      _ = (2 * t) / (1 + t ^ 2) := by rw [hsq]
      _ = h * ρ / (1 + h ^ 2 * ρ ^ 2 / 4) := by rw [hden]; simp [t]; ring
  have hpt : slicePt (ψ ρ) ω =
      stereoS (northPole d) (stdTangentEmbed d) stdTangentEmbed_ortho h (ρ • (ω : Ed d)) := by
    apply Subtype.ext
    change (splitAmb d).symm (WithLp.toLp 2 (Real.cos (ψ ρ), (Real.sin (ψ ρ)) • (ω : Ed d))) =
      stereo (northPole d) (stdTangentEmbed d) h (ρ • (ω : Ed d))
    unfold stereo
    rw [hcos_psi, hsin_psi, hnorm_u, map_smul]
    change (splitAmb d).symm (WithLp.toLp 2
      ((1 - h ^ 2 * ρ ^ 2 / 4) / (1 + h ^ 2 * ρ ^ 2 / 4),
        (h * ρ / (1 + h ^ 2 * ρ ^ 2 / 4)) • (ω : Ed d))) =
      ((1 - h ^ 2 * ρ ^ 2 / 4) / (1 + h ^ 2 * ρ ^ 2 / 4)) • (northPole d).1 +
      (h / (1 + h ^ 2 * ρ ^ 2 / 4)) • (ρ • (splitAmb d).symm (WithLp.toLp 2 (0, (ω : Ed d))))
    have hnp : (northPole d).1 = (splitAmb d).symm (WithLp.toLp 2 (1, (0 : Ed d))) := by
      apply (splitAmb d).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [northPole, splitAmb, EuclideanSpace.single]
      · ext j; simp [northPole, splitAmb, EuclideanSpace.single, Fin.succ_ne_zero]
    rw [hnp, ← map_smul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp [smul_eq_mul]
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_mk, smul_zero,
        zero_add, smul_smul]
      congr 1; ring
  have hwt_eq : h ^ (-(d : ℝ)) * (|ψ' ρ| * (Real.sin (ψ ρ)) ^ (d - 1)) =
      ρ ^ (d - 1) * (stereoWeight h (ρ • (ω : Ed d))) ^ (-2 * (d : ℝ)) := by
    have hψ'_pos : 0 < ψ' ρ := by unfold ψ'; positivity
    rw [abs_of_pos hψ'_pos, hsin_psi]
    simp only [ψ', stereoWeight, hnorm_u]
    rw [div_pow, mul_pow]
    have hden_rpow : (Real.sqrt (1 + h ^ 2 * ρ ^ 2 / 4)) ^ (-2 * (d : ℝ)) =
        (1 + h ^ 2 * ρ ^ 2 / 4) ^ (-(d : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hden_pos.le]
      congr 1
      ring
    rw [hden_rpow, Real.rpow_neg hden_pos.le, Real.rpow_natCast,
      Real.rpow_neg hh.le, Real.rpow_natCast]
    have hd_pow_h : h * h ^ (d - 1) = h ^ d := by
      have : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm
      conv_rhs => rw [this, pow_succ]
      ring
    have hd_pow_den : (1 + h ^ 2 * ρ ^ 2 / 4) * (1 + h ^ 2 * ρ ^ 2 / 4) ^ (d - 1) =
        (1 + h ^ 2 * ρ ^ 2 / 4) ^ d := by
      have : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm
      conv_rhs => rw [this, pow_succ]
      ring
    calc (h ^ d)⁻¹ * (h / (1 + h ^ 2 * ρ ^ 2 / 4) *
          (h ^ (d - 1) * ρ ^ (d - 1) / (1 + h ^ 2 * ρ ^ 2 / 4) ^ (d - 1)))
        = (h ^ d)⁻¹ * ((h * h ^ (d - 1)) * ρ ^ (d - 1) /
          ((1 + h ^ 2 * ρ ^ 2 / 4) * (1 + h ^ 2 * ρ ^ 2 / 4) ^ (d - 1))) := by
          rw [div_mul_div_comm]; ring
      _ = (h ^ d)⁻¹ * (h ^ d * ρ ^ (d - 1) / (1 + h ^ 2 * ρ ^ 2 / 4) ^ d) := by
          rw [hd_pow_h, hd_pow_den]
      _ = ρ ^ (d - 1) * ((1 + h ^ 2 * ρ ^ 2 / 4) ^ d)⁻¹ := by
          field_simp [hh.ne', hden_pos.ne']
  rw [hpt]
  have h1 : ENNReal.ofReal (h ^ (-(d : ℝ))) *
      (ENNReal.ofReal |ψ' ρ| * (ENNReal.ofReal (Real.sin (ψ ρ) ^ (d - 1)) *
        g (stereoS (northPole d) (stdTangentEmbed d) stdTangentEmbed_ortho h (ρ • (ω : Ed d))))) =
      ENNReal.ofReal (h ^ (-(d : ℝ)) * (|ψ' ρ| * Real.sin (ψ ρ) ^ (d - 1))) *
        g (stereoS (northPole d) (stdTangentEmbed d) stdTangentEmbed_ortho h (ρ • (ω : Ed d))) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _), ENNReal.ofReal_mul (abs_nonneg _)]
    ring
  rw [h1, hwt_eq, ENNReal.ofReal_mul (pow_nonneg hρ.le _)]
  ring

lemma stereo_change_of_var_lintegral {d : ℕ} (hd : 2 ≤ d) (z : S d)
    (U : Ed d →ₗᵢ[ℝ] Amb d) (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0)
    {h : ℝ} (hh : 0 < h) {f : S d → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (h ^ (-(d : ℝ))) * ∫⁻ y : S d, f y ∂(surfMeasure d) =
      ∫⁻ u : Ed d, f (stereoS z U hU h u) *
        ENNReal.ofReal ((stereoWeight h u) ^ (-2 * (d : ℝ))) ∂volume := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  haveI : Nontrivial (Ed d) := inferInstance
  let W_fun : Amb d → Amb d := fun x =>
    (x 0) • (z : Amb d) + U ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ))
  let W_lin : Amb d →ₗ[ℝ] Amb d :=
    { toFun := W_fun
      map_add' := fun x y => by
        simp only [W_fun, PiLp.add_apply, add_smul]
        have hsum : (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ + y i.succ) =
            (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ) +
            (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => y i.succ) := by
          ext i; rfl
        rw [hsum, map_add]
        abel
      map_smul' := fun c x => by
        simp only [W_fun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsc : (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => c * x i.succ) =
            c • (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ) := by
          ext i; rfl
        rw [hsc, map_smul, smul_add, smul_smul] }
  have hW_norm : ∀ x : Amb d, ‖W_lin x‖ = ‖x‖ := by
    intro x
    have hz : ‖(z : Amb d)‖ = 1 := by simp [Metric.mem_sphere]
    have hsq : ‖W_lin x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖(x 0) • (z : Amb d) + U ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ))‖ ^ 2 = ‖x‖ ^ 2
      have hzu : ⟪(z : Amb d), U ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ))⟫ = 0 := by
        rw [real_inner_comm]; exact hU _
      rw [norm_add_sq_real, real_inner_smul_left, hzu, mul_zero,
        mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hz, mul_one, U.norm_map, sq_abs,
        norm_sq_amb, Fin.sum_univ_succ]
      congr 1
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
    nlinarith [norm_nonneg (W_lin x), norm_nonneg x]
  have hW_inj : Function.Injective W_lin := by
    intro x y hxy
    have h0 : W_lin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hn := hW_norm (x - y)
    rw [h0, norm_zero] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)
  let W_equiv : Amb d ≃ₗ[ℝ] Amb d :=
    LinearEquiv.ofBijective W_lin ⟨hW_inj, LinearMap.surjective_of_injective hW_inj⟩
  let W : Amb d ≃ₗᵢ[ℝ] Amb d :=
    { toLinearEquiv := W_equiv
      norm_map' := hW_norm }
  have hW_pole : W (northPole d).1 = z.1 := by
    change ((northPole d).1 0) • z.1 +
      U ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (northPole d).1 i.succ)) = z.1
    have h0 : (northPole d).1 0 = 1 := by
      simp [northPole, EuclideanSpace.single, Pi.single_apply]
    have hs : (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (northPole d).1 i.succ) = 0 := by
      ext i
      simp [northPole, EuclideanSpace.single, Pi.single_apply, Fin.succ_ne_zero]
    rw [h0, one_smul, hs, map_zero, add_zero]
  have hW_tan : ∀ u : Ed d, W (stdTangentEmbed d u) = U u := by
    intro u
    change ((stdTangentEmbed d u) 0) • z.1 +
      U ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (stdTangentEmbed d u) i.succ)) = U u
    have h0 : (stdTangentEmbed d u) 0 = 0 := rfl
    have hs : (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (stdTangentEmbed d u) i.succ) = u := by
      ext i; rfl
    rw [h0, zero_smul, zero_add, hs]
  have hW_stereo : ∀ u : Ed d,
      sphereEquivOfIsometry W (stereoS (northPole d) (stdTangentEmbed d) stdTangentEmbed_ortho h u) =
        stereoS z U hU h u := by
    intro u
    apply Subtype.ext
    change W (stereo (northPole d) (stdTangentEmbed d) h u) = stereo z U h u
    unfold stereo
    rw [map_add, map_smul, map_smul, hW_pole, hW_tan]
  have hmpW := measurePreserving_surfMeasure_of_isometry W
  have hW_int : ∫⁻ y : S d, f y ∂(surfMeasure d) =
      ∫⁻ y : S d, f (sphereEquivOfIsometry W y) ∂(surfMeasure d) := by
    rw [← hmpW.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding
      (Homeomorph.toMeasurableEquiv
        { toEquiv := sphereEquivOfIsometry W
          continuous_toFun := continuous_sphereEquivOfIsometry W
          continuous_invFun := continuous_sphereEquivOfIsometry W.symm }))]
  rw [hW_int]
  simp_rw [← hW_stereo]
  let g : S d → ℝ≥0∞ := fun y => f (sphereEquivOfIsometry W y)
  have hg : Measurable g := hf.comp (measurable_sphereEquivOfIsometry W)
  rw [surfMeasure_slice_lintegral (by omega : 1 ≤ d) hg]
  have hmpE := (volume : Measure (Ed d)).measurePreserving_homeomorphUnitSphereProd
  have hdimE : Module.finrank ℝ (Ed d) - 1 = d - 1 := by simp [Ed]
  rw [hdimE] at hmpE
  let H : Ed d → ℝ≥0∞ := fun u =>
    g (stereoS (northPole d) (stdTangentEmbed d) stdTangentEmbed_ortho h u) *
      ENNReal.ofReal ((stereoWeight h u) ^ (-2 * (d : ℝ)))
  have hH_meas : Measurable H := by
    have hden : ∀ u : Ed d, 1 + h ^ 2 * ‖u‖ ^ 2 / 4 ≠ 0 := fun u => by positivity
    have hc_den : Continuous (fun u : Ed d => 1 + h ^ 2 * ‖u‖ ^ 2 / 4) :=
      continuous_const.add ((continuous_const.mul (continuous_norm.pow 2)).div_const 4)
    have hc_num : Continuous (fun u : Ed d => 1 - h ^ 2 * ‖u‖ ^ 2 / 4) :=
      continuous_const.sub ((continuous_const.mul (continuous_norm.pow 2)).div_const 4)
    have hst : Continuous (stereo (northPole d) (stdTangentEmbed d) h) :=
      ((hc_num.div hc_den hden).smul continuous_const).add
        ((continuous_const.div hc_den hden).smul (stdTangentEmbed d).continuous)
    refine (hg.comp (hst.subtype_mk _).measurable).mul ?_
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_sqrt.comp hc_den).measurable.pow_const _)
  have hRHS : ∫⁻ u : Ed d, H u ∂volume =
      ∫⁻ ω : Metric.sphere (0 : Ed d) 1,
        ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (d - 1)) * H (ρ • (ω : Ed d))
        ∂volume ∂((volume : Measure (Ed d)).toSphere) := by
    conv_lhs =>
      rw [← restrict_compl_singleton (μ := (volume : Measure (Ed d))) 0,
        ← lintegral_subtype_comap (measurableSet_singleton _).compl]
    let H' : Metric.sphere (0 : Ed d) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun q =>
      H ((q.2 : ℝ) • (q.1 : Ed d))
    have hcomp : ∀ u : ({(0 : Ed d)}ᶜ : Set (Ed d)),
        H u.1 = H' (homeomorphUnitSphereProd (Ed d) u) := by
      intro u
      simp only [H', homeomorphUnitSphereProd_apply_snd_coe]
      congr 1
      have hne : ‖u.1‖ ≠ 0 := norm_ne_zero_iff.mpr u.2
      simp [homeomorphUnitSphereProd, smul_inv_smul₀ hne]
    simp_rw [hcomp]
    rw [hmpE.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
    have hH' : Measurable H' :=
      hH_meas.comp ((measurable_subtype_coe.comp measurable_snd).smul
        (measurable_subtype_coe.comp measurable_fst))
    rw [lintegral_prod _ hH'.aemeasurable]
    refine lintegral_congr fun ω => ?_
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul
      (Measure.comap Subtype.val volume)
      (f := fun ρ : Ioi (0 : ℝ) => ENNReal.ofReal (ρ.1 ^ (d - 1)))
      (g := fun ρ : Ioi (0 : ℝ) => H' (ω, ρ))
      (by fun_prop) (hH'.comp (measurable_const.prodMk measurable_id))]
    simp only [Pi.mul_apply, H']
    rw [lintegral_subtype_comap measurableSet_Ioi
      (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (d - 1)) * H (ρ • (ω : Ed d)))]
  change ENNReal.ofReal (h ^ (-(d : ℝ))) * _ = ∫⁻ u : Ed d, H u ∂volume
  rw [hRHS, ← lintegral_const_mul]
  swap
  · refine Measurable.lintegral_prod_right ?_
    refine (ENNReal.measurable_ofReal.comp
      ((Real.measurable_sin.comp measurable_snd).pow_const _)).mul ?_
    refine hg.comp (Measurable.subtype_mk ?_)
    exact (splitAmb d).symm.continuous.measurable.comp
      ((MeasurableEquiv.toLp 2 (ℝ × Ed d)).measurable.comp
        ((Real.measurable_cos.comp measurable_snd).prodMk
          ((Real.measurable_sin.comp measurable_snd).smul
            (measurable_subtype_coe.comp measurable_fst))))
  refine lintegral_congr fun ω => ?_
  exact stereo_radial_subst hd hh hg ω

lemma stereo_change_of_var_integral {d : ℕ} (hd : 2 ≤ d) (z : S d)
    (U : Ed d →ₗᵢ[ℝ] Amb d) (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0)
    {h : ℝ} (hh : 0 < h) {f : S d → ℝ} (hf : Measurable f)
    (hint : Integrable f (surfMeasure d)) :
    Integrable (fun u : Ed d => f (stereoS z U hU h u) *
      (stereoWeight h u) ^ (-2 * (d : ℝ))) volume ∧
    h ^ (-(d : ℝ)) * ∫ y : S d, f y ∂(surfMeasure d) =
      ∫ u : Ed d, f (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
  have hcont : Continuous (stereo z U h) := by
    unfold stereo
    have hden : ∀ u : Ed d, 1 + h ^ 2 * ‖u‖ ^ 2 / 4 ≠ 0 := fun u => by positivity
    have hc_den : Continuous (fun u : Ed d => 1 + h ^ 2 * ‖u‖ ^ 2 / 4) :=
      continuous_const.add ((continuous_const.mul (continuous_norm.pow 2)).div_const 4)
    have hc_num : Continuous (fun u : Ed d => 1 - h ^ 2 * ‖u‖ ^ 2 / 4) :=
      continuous_const.sub ((continuous_const.mul (continuous_norm.pow 2)).div_const 4)
    exact ((hc_num.div hc_den hden).smul continuous_const).add
      ((continuous_const.div hc_den hden).smul U.continuous)
  have hst_meas : Measurable (stereoS z U hU h) := (hcont.subtype_mk _).measurable
  have hwt_meas : Measurable (fun u : Ed d => (stereoWeight h u) ^ (-2 * (d : ℝ))) :=
    (Real.continuous_sqrt.comp
      (continuous_const.add ((continuous_const.mul (continuous_norm.pow 2)).div_const 4))).measurable.pow_const _
  have hpos_part : ∀ (g : S d → ℝ), Measurable g → (∀ y, 0 ≤ g y) → Integrable g (surfMeasure d) →
      Integrable (fun u : Ed d => g (stereoS z U hU h u) *
        (stereoWeight h u) ^ (-2 * (d : ℝ))) volume ∧
      h ^ (-(d : ℝ)) * ∫ y : S d, g y ∂(surfMeasure d) =
        ∫ u : Ed d, g (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
    intro g hg hg_nn hg_int
    have hlint := stereo_change_of_var_lintegral hd z U hU hh
      (f := fun y => ENNReal.ofReal (g y)) (ENNReal.measurable_ofReal.comp hg)
    have h1 : ∫⁻ y : S d, ENNReal.ofReal (g y) ∂(surfMeasure d) =
        ENNReal.ofReal (∫ y : S d, g y ∂(surfMeasure d)) :=
      (ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)).symm
    rw [h1, ← ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _)] at hlint
    have hnn_u : ∀ u : Ed d, 0 ≤ g (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ)) :=
      fun u => mul_nonneg (hg_nn _) (Real.rpow_nonneg (stereoWeight_pos h u).le _)
    have hlint_u : ∫⁻ u : Ed d, ENNReal.ofReal (g (stereoS z U hU h u) *
        (stereoWeight h u) ^ (-2 * (d : ℝ))) ∂volume =
        ENNReal.ofReal (h ^ (-(d : ℝ)) * ∫ y : S d, g y ∂(surfMeasure d)) := by
      calc ∫⁻ u : Ed d, ENNReal.ofReal (g (stereoS z U hU h u) *
            (stereoWeight h u) ^ (-2 * (d : ℝ))) ∂volume
          = ∫⁻ u : Ed d, ENNReal.ofReal (g (stereoS z U hU h u)) *
              ENNReal.ofReal ((stereoWeight h u) ^ (-2 * (d : ℝ))) ∂volume :=
            lintegral_congr fun u => ENNReal.ofReal_mul (hg_nn _)
        _ = ENNReal.ofReal (h ^ (-(d : ℝ)) * ∫ y : S d, g y ∂(surfMeasure d)) := hlint.symm
    have hint_u : Integrable (fun u : Ed d => g (stereoS z U hU h u) *
        (stereoWeight h u) ^ (-2 * (d : ℝ))) volume := by
      refine ⟨((hg.comp hst_meas).mul hwt_meas).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn_u), hlint_u]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint_u, ?_⟩
    have h2 := ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ hnn_u)
    rw [hlint_u] at h2
    exact ((ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg hnn_u)
      (mul_nonneg (Real.rpow_nonneg hh.le _) (integral_nonneg hg_nn))).mp h2).symm
  have hpos := hpos_part (fun y => max (f y) 0) (hf.max measurable_const)
    (fun y => le_max_right _ _) (hint.pos_part)
  have hneg := hpos_part (fun y => max (-f y) 0) (hf.neg.max measurable_const)
    (fun y => le_max_right _ _) (hint.neg_part)
  have hdecomp : ∀ u : Ed d,
      f (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ)) =
        max (f (stereoS z U hU h u)) 0 * (stereoWeight h u) ^ (-2 * (d : ℝ)) -
        max (-f (stereoS z U hU h u)) 0 * (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
    intro u
    have : f (stereoS z U hU h u) =
        max (f (stereoS z U hU h u)) 0 - max (-f (stereoS z U hU h u)) 0 := by
      by_cases hf0 : 0 ≤ f (stereoS z U hU h u)
      · rw [max_eq_left hf0, max_eq_right (by linarith), sub_zero]
      · push_neg at hf0
        rw [max_eq_right hf0.le, max_eq_left (by linarith), zero_sub, neg_neg]
    rw [← sub_mul, ← this]
  refine ⟨(hpos.1.sub hneg.1).congr (ae_of_all _ fun u => (hdecomp u).symm), ?_⟩
  have hfy : ∀ y : S d, f y = max (f y) 0 - max (-f y) 0 := by
    intro y
    by_cases hf0 : 0 ≤ f y
    · rw [max_eq_left hf0, max_eq_right (by linarith), sub_zero]
    · push_neg at hf0
      rw [max_eq_right hf0.le, max_eq_left (by linarith), zero_sub, neg_neg]
  calc h ^ (-(d : ℝ)) * ∫ y : S d, f y ∂(surfMeasure d)
      = h ^ (-(d : ℝ)) * ∫ y : S d, (max (f y) 0 - max (-f y) 0) ∂(surfMeasure d) := by
        simp_rw [← hfy]
    _ = h ^ (-(d : ℝ)) * ∫ y : S d, max (f y) 0 ∂(surfMeasure d) -
        h ^ (-(d : ℝ)) * ∫ y : S d, max (-f y) 0 ∂(surfMeasure d) := by
        rw [integral_sub hint.pos_part hint.neg_part, mul_sub]
    _ = (∫ u : Ed d, max (f (stereoS z U hU h u)) 0 * (stereoWeight h u) ^ (-2 * (d : ℝ))) -
        (∫ u : Ed d, max (-f (stereoS z U hU h u)) 0 * (stereoWeight h u) ^ (-2 * (d : ℝ))) := by
        rw [hpos.2, hneg.2]
    _ = ∫ u : Ed d, (max (f (stereoS z U hU h u)) 0 * (stereoWeight h u) ^ (-2 * (d : ℝ)) -
          max (-f (stereoS z U hU h u)) 0 * (stereoWeight h u) ^ (-2 * (d : ℝ))) :=
        (integral_sub (f := fun u => max (f (stereoS z U hU h u)) 0 * (stereoWeight h u) ^ (-2 * (d : ℝ)))
          (g := fun u => max (-f (stereoS z U hU h u)) 0 * (stereoWeight h u) ^ (-2 * (d : ℝ)))
          hpos.1 hneg.1).symm
    _ = ∫ u : Ed d, f (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
        simp_rw [← hdecomp]

/-! ### Smoothness and derivative bounds for stereographic projection -/

lemma stereo_contDiff {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (h : ℝ) :
    ContDiff ℝ ⊤ (stereo z U h) := by
  unfold stereo
  have hden : ∀ u : Ed d, 1 + h ^ 2 * ‖u‖ ^ 2 / 4 ≠ 0 := fun u => by positivity
  have hnormsq : ContDiff ℝ ⊤ (fun u : Ed d => ‖u‖ ^ 2) := by
    have : (fun u : Ed d => ‖u‖ ^ 2) = fun u => ⟪u, u⟫ := by
      ext u; exact (real_inner_self_eq_norm_sq u).symm
    rw [this]
    exact contDiff_id.inner ℝ contDiff_id
  have h1 : ContDiff ℝ ⊤ (fun u : Ed d => (1 - h ^ 2 * ‖u‖ ^ 2 / 4) / (1 + h ^ 2 * ‖u‖ ^ 2 / 4)) :=
    (contDiff_const.sub ((contDiff_const.mul hnormsq).div_const 4)).div
      (contDiff_const.add ((contDiff_const.mul hnormsq).div_const 4)) hden
  have h2 : ContDiff ℝ ⊤ (fun u : Ed d => h / (1 + h ^ 2 * ‖u‖ ^ 2 / 4)) :=
    contDiff_const.div (contDiff_const.add ((contDiff_const.mul hnormsq).div_const 4)) hden
  exact (h1.smul contDiff_const).add (h2.smul U.toContinuousLinearMap.contDiff)

lemma stereo_iteratedFDeriv_bounds {d : ℕ} (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (h : ℝ) (u : Ed d) (j : ℕ),
        0 < h → h * ‖u‖ ≤ 2 → 1 ≤ j → j ≤ k →
        ‖iteratedFDeriv ℝ j (stereo z U h) u‖ ≤ C * h ^ (j : ℕ) := by
  -- Scaling identity: stereo z U h u = stereo z U 1 (h • u)
  -- and stereo z U 1 = W ∘ stereo (northPole d) (stdTangentEmbed d) 1
  -- So iteratedFDeriv ℝ j (stereo z U h) u has norm = h^j * ‖iteratedFDeriv ℝ j (stereo_std 1) (h • u)‖!
  let f0 : Ed d → Amb d := stereo (northPole d) (stdTangentEmbed d) 1
  have hf0 : ContDiff ℝ ⊤ f0 := stereo_contDiff (northPole d) (stdTangentEmbed d) 1
  have hbdd : ∀ j : ℕ, ∃ M : ℝ, 0 < M ∧
      ∀ w ∈ Metric.closedBall (0 : Ed d) 2, ‖iteratedFDeriv ℝ j f0 w‖ ≤ M := by
    intro j
    have hcont : Continuous (fun w : Ed d => ‖iteratedFDeriv ℝ j f0 w‖) :=
      (hf0.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    have hcomp : IsCompact (Metric.closedBall (0 : Ed d) 2) := isCompact_closedBall 0 2
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 1, by positivity, fun w hw => ?_⟩
    have := hM w hw
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact le_trans this (le_max_left _ _)
  choose M hMpos hM using hbdd
  refine ⟨2 * ∑ j ∈ Finset.range (k + 1), M j,
    mul_pos two_pos (Finset.sum_pos (fun j _ => hMpos j) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩), ?_⟩
  intro z U h u j hh hhu hj1 hjk
  let f1 : Ed d → Amb d := stereo z U 1
  have hscale : stereo z U h = fun v => f1 (h • v) := by
    ext v
    simp only [f1, stereo, one_pow, one_mul, norm_smul, Real.norm_of_nonneg hh.le,
      mul_pow, map_smul, smul_smul]
    have : h / (1 + h ^ 2 * ‖v‖ ^ 2 / 4) = 1 / (1 + h ^ 2 * ‖v‖ ^ 2 / 4) * h := by ring
    rw [this]
  let s1 : Ed d → ℝ := fun w => (1 - ‖w‖ ^ 2 / 4) / (1 + ‖w‖ ^ 2 / 4)
  let s2 : Ed d → ℝ := fun w => 1 / (1 + ‖w‖ ^ 2 / 4)
  let L : ℝ × Ed d →L[ℝ] Amb d :=
    (ContinuousLinearMap.fst ℝ ℝ (Ed d)).smulRight (z : Amb d) +
    U.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (Ed d))
  have hL_norm : ‖L‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p => ?_
    have hz : ‖(z : Amb d)‖ = 1 := by simp [Metric.mem_sphere]
    calc ‖L p‖ = ‖p.1 • (z : Amb d) + U p.2‖ := rfl
      _ ≤ ‖p.1 • (z : Amb d)‖ + ‖U p.2‖ := norm_add_le _ _
      _ = ‖p.1‖ * 1 + ‖p.2‖ := by rw [norm_smul, hz, U.norm_map]
      _ ≤ ‖p‖ + ‖p‖ := by
          rw [mul_one]
          exact add_le_add (norm_fst_le p) (norm_snd_le p)
      _ = 2 * ‖p‖ := by ring
  let g0 : Ed d → ℝ × Ed d := fun w => (s1 w, s2 w • w)
  have hf1_eq : f1 = L ∘ g0 := by
    ext w
    simp [f1, stereo, L, g0, s1, s2, map_smul]
  have hg0 : ContDiff ℝ ⊤ g0 := by
    have hden : ∀ w : Ed d, 1 + ‖w‖ ^ 2 / 4 ≠ 0 := fun w => by positivity
    have hnsq : ContDiff ℝ ⊤ (fun w : Ed d => ‖w‖ ^ 2) := by
      have : (fun w : Ed d => ‖w‖ ^ 2) = fun w => ⟪w, w⟫ := by
        ext w; exact (real_inner_self_eq_norm_sq w).symm
      rw [this]; exact contDiff_id.inner ℝ contDiff_id
    have hs1 : ContDiff ℝ ⊤ s1 :=
      (contDiff_const.sub (hnsq.div_const 4)).div (contDiff_const.add (hnsq.div_const 4)) hden
    have hs2 : ContDiff ℝ ⊤ s2 :=
      contDiff_const.div (contDiff_const.add (hnsq.div_const 4)) hden
    exact hs1.prodMk (hs2.smul contDiff_id)
  have hnorm_f1 : ‖iteratedFDeriv ℝ j f1 (h • u)‖ ≤ 2 * ‖iteratedFDeriv ℝ j g0 (h • u)‖ := by
    rw [hf1_eq, L.iteratedFDeriv_comp_left hg0.contDiffAt (by exact_mod_cast le_top)]
    calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ j g0 (h • u))‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ j g0 (h • u)‖ :=
          L.norm_compContinuousMultilinearMap_le _
      _ ≤ 2 * ‖iteratedFDeriv ℝ j g0 (h • u)‖ := by gcongr
  have hproj : ∀ w : Ed d, g0 w = (splitAmb d (f0 w)).ofLp := by
    intro w
    simp only [g0, f0, stereo, s1, s2, one_pow, one_mul, stdTangentEmbed, LinearIsometry.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hnp : (northPole d).1 = (splitAmb d).symm (WithLp.toLp 2 (1, (0 : Ed d))) := by
      apply (splitAmb d).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [northPole, splitAmb, EuclideanSpace.single]
      · ext l; simp [northPole, splitAmb, EuclideanSpace.single, Fin.succ_ne_zero]
    rw [hnp, ← map_smul, ← map_smul, ← map_add, LinearIsometryEquiv.apply_symm_apply]
    apply Prod.ext
    · simp [smul_eq_mul]
    · simp [smul_smul]
  let Q : Amb d →L[ℝ] ℝ × Ed d :=
    ((WithLp.linearEquiv 2 ℝ (ℝ × Ed d)).toLinearMap.comp (splitAmb d).toLinearMap).toContinuousLinearMap
  have hQ_norm : ‖Q‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    change ‖(splitAmb d x).ofLp‖ ≤ ‖x‖
    rw [← (splitAmb d).norm_map x]
    set p := splitAmb d x
    rw [Prod.norm_def, max_le_iff, WithLp.prod_norm_eq_of_L2]
    constructor
    · calc ‖p.ofLp.1‖ = Real.sqrt (‖p.ofLp.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p.ofLp.2‖])
    · calc ‖p.ofLp.2‖ = Real.sqrt (‖p.ofLp.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p.ofLp.1‖])
  have hg0_eq : g0 = Q ∘ f0 := funext fun w => hproj w
  have hnorm_g0 : ‖iteratedFDeriv ℝ j g0 (h • u)‖ ≤ ‖iteratedFDeriv ℝ j f0 (h • u)‖ := by
    rw [hg0_eq, Q.iteratedFDeriv_comp_left hf0.contDiffAt (by exact_mod_cast le_top)]
    calc ‖Q.compContinuousMultilinearMap (iteratedFDeriv ℝ j f0 (h • u))‖
        ≤ ‖Q‖ * ‖iteratedFDeriv ℝ j f0 (h • u)‖ :=
          Q.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ j f0 (h • u)‖ := by gcongr
      _ = ‖iteratedFDeriv ℝ j f0 (h • u)‖ := one_mul _
  -- Scale rule for iteratedFDeriv of v ↦ f1 (h • v)
  let S_h : Ed d →L[ℝ] Ed d := h • ContinuousLinearMap.id ℝ (Ed d)
  have hS_norm : ‖S_h‖ ≤ h := by
    refine ContinuousLinearMap.opNorm_le_bound _ hh.le fun v => ?_
    simp [S_h, norm_smul, Real.norm_of_nonneg hh.le]
  have hf1_smooth : ContDiff ℝ ⊤ f1 := stereo_contDiff z U 1
  have hcomp_eq : stereo z U h = f1 ∘ S_h := funext fun v => congrFun hscale v
  have hscale_norm : ‖iteratedFDeriv ℝ j (stereo z U h) u‖ ≤
      ‖iteratedFDeriv ℝ j f1 (h • u)‖ * h ^ j := by
    have hSu : S_h u = h • u := by simp [S_h]
    rw [hcomp_eq, S_h.iteratedFDeriv_comp_right hf1_smooth u (by exact_mod_cast le_top), hSu]
    calc ‖(iteratedFDeriv ℝ j f1 (h • u)).compContinuousLinearMap (fun _ => S_h)‖
        ≤ ‖iteratedFDeriv ℝ j f1 (h • u)‖ * ∏ _ : Fin j, ‖S_h‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ j f1 (h • u)‖ * ∏ _ : Fin j, h := by
          gcongr
      _ = ‖iteratedFDeriv ℝ j f1 (h • u)‖ * h ^ j := by simp [Finset.prod_const]
  have hmem : h • u ∈ Metric.closedBall (0 : Ed d) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hh.le]
    exact hhu
  have hMj_le : M j ≤ ∑ l ∈ Finset.range (k + 1), M l :=
    Finset.single_le_sum (fun l _ => (hMpos l).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
  calc ‖iteratedFDeriv ℝ j (stereo z U h) u‖
      ≤ ‖iteratedFDeriv ℝ j f1 (h • u)‖ * h ^ j := hscale_norm
    _ ≤ (2 * ‖iteratedFDeriv ℝ j g0 (h • u)‖) * h ^ j := by gcongr
    _ ≤ (2 * ‖iteratedFDeriv ℝ j f0 (h • u)‖) * h ^ j := by gcongr
    _ ≤ (2 * M j) * h ^ j := by gcongr; exact hM j (h • u) hmem
    _ ≤ (2 * ∑ l ∈ Finset.range (k + 1), M l) * h ^ j := by gcongr

/-! ### Ambient spherical divergence theorem -/

noncomputable def ambGrad {d : ℕ} (f : Amb d → ℝ) (x : Amb d) : Amb d :=
  (InnerProductSpace.toDual ℝ (Amb d)).symm (fderiv ℝ f x)

noncomputable def sphereGrad {d : ℕ} (R : ℝ) (f : Amb d → ℝ) (x : Amb d) : Amb d :=
  ambGrad f x - (R ^ (-2 : ℤ) * ⟪ambGrad f x, x⟫) • x

noncomputable def ambDiv {d : ℕ} (v : Amb d → Amb d) (x : Amb d) : ℝ :=
  ∑ i : Fin (d + 1), fderiv ℝ (fun y => v y i) x (EuclideanSpace.single i 1)

noncomputable def sphereDiv {d : ℕ} (R : ℝ) (v : Amb d → Amb d) (x : Amb d) : ℝ :=
  ambDiv v x - R ^ (-2 : ℤ) * ⟪fderiv ℝ v x x, x⟫

lemma inner_ambGrad {d : ℕ} (f : Amb d → ℝ) (x w : Amb d) :
    ⟪ambGrad f x, w⟫ = fderiv ℝ f x w := by
  unfold ambGrad
  exact InnerProductSpace.toDual_symm_apply

lemma inner_sphereGrad_of_tangent {d : ℕ} {R : ℝ} (f : Amb d → ℝ) {x w : Amb d}
    (hw : ⟪w, x⟫ = 0) :
    ⟪sphereGrad R f x, w⟫ = fderiv ℝ f x w := by
  unfold sphereGrad
  have hxw : ⟪x, w⟫ = 0 := by rw [real_inner_comm]; exact hw
  rw [inner_sub_left, real_inner_smul_left, hxw, mul_zero, sub_zero, inner_ambGrad]

lemma eucDiv_integral_zero {d : ℕ} {W : Amb d → Amb d}
    (hW : ContDiff ℝ 1 W) (hsupp : HasCompactSupport W) :
    ∫ x : Amb d, ambDiv W x ∂volume = 0 := by
  unfold ambDiv
  have hterm : ∀ i : Fin (d + 1),
      Integrable (fun x : Amb d => fderiv ℝ (fun y => W y i) x (EuclideanSpace.single i 1)) volume ∧
      ∫ x : Amb d, fderiv ℝ (fun y => W y i) x (EuclideanSpace.single i 1) ∂volume = 0 := by
    intro i
    let g : Amb d → ℝ := fun y => W y i
    have hg : ContDiff ℝ 1 g :=
      ((EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).contDiff).comp hW
    have hgsupp : HasCompactSupport g := hsupp.comp_left (g := fun x : Amb d => x i) rfl
    have hderiv_cont : Continuous (fun x : Amb d => fderiv ℝ g x (EuclideanSpace.single i 1)) :=
      (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hderiv_supp : HasCompactSupport (fun x : Amb d => fderiv ℝ g x (EuclideanSpace.single i 1)) :=
      (hgsupp.fderiv ℝ).comp_left (g := fun L : Amb d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl
    have hint : Integrable (fun x : Amb d => fderiv ℝ g x (EuclideanSpace.single i 1)) volume :=
      hderiv_cont.integrable_of_hasCompactSupport hderiv_supp
    refine ⟨hint, ?_⟩
    -- Use volume-preserving PiLp.ofLp to switch to Fin (d + 1) → ℝ, then split off coordinate i
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
    have hmpe : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) i
    let eqv : Amb d ≃ᵐ ℝ × (Fin d → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans e
    have hcomp : MeasurePreserving eqv volume (volume.prod volume) :=
      hmpe.comp (PiLp.volume_preserving_ofLp (Fin (d + 1)))
    have hinv_eq : ∀ p : ℝ × (Fin d → ℝ), eqv.symm p = WithLp.toLp 2 (e.symm p) := fun _ => rfl
    have hcomp_int := hcomp.integral_comp eqv.measurableEmbedding
      (fun p : ℝ × (Fin d → ℝ) => fderiv ℝ g (WithLp.toLp 2 (e.symm p)) (EuclideanSpace.single i 1))
    rw [show (∫ x : Amb d, fderiv ℝ g x (EuclideanSpace.single i 1) ∂volume) =
        ∫ p : ℝ × (Fin d → ℝ), fderiv ℝ g (WithLp.toLp 2 (e.symm p)) (EuclideanSpace.single i 1)
          ∂(volume.prod volume) by
      rw [← hcomp_int]
      congr 1; funext x
      simp [eqv, MeasurableEquiv.symm_apply_apply]]
    have hint_p : Integrable (fun p : ℝ × (Fin d → ℝ) =>
        fderiv ℝ g (WithLp.toLp 2 (e.symm p)) (EuclideanSpace.single i 1)) (volume.prod volume) := by
      refine (hcomp.integrable_comp_emb eqv.measurableEmbedding).mp ?_
      convert hint using 1
      ext x
      simp [eqv]
    rw [MeasureTheory.integral_prod_symm _ hint_p]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    -- For fixed y : Fin d → ℝ, the slice t ↦ g(WithLp.toLp 2 (e.symm (t, y))) is C^1 with compact support!
    let γ : ℝ → Amb d := fun t => WithLp.toLp 2 (Fin.insertNth i t y)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single i 1) t := by
      intro t
      rw [hasDerivAt_iff_tendsto_slope]
      have hdiff : ∀ s : ℝ, s ≠ t →
          (s - t)⁻¹ • (γ s - γ t) = EuclideanSpace.single i 1 := by
        intro s hst
        ext j
        simp only [γ, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          EuclideanSpace.single, Pi.single_apply]
        by_cases hj : j = i
        · subst hj
          simp [Fin.insertNth_apply_same, inv_mul_cancel₀ (sub_ne_zero.mpr hst)]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
      exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (hdiff s hs).symm)
    have hfg : ∀ t : ℝ,
        HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) (EuclideanSpace.single i 1)) t := fun t =>
      (hg.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hslice_eq : ∀ t : ℝ,
        fderiv ℝ g (WithLp.toLp 2 (e.symm (t, y))) (EuclideanSpace.single i 1) =
          deriv (g ∘ γ) t := fun t => (hfg t).deriv.symm
    simp_rw [hslice_eq]
    -- Compact support of g ∘ γ gives a bounded interval [-R, R] outside which g ∘ γ = 0
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Amb d) |>.mp hgsupp.isBounded
    have hR0 : 0 < max R 1 := by positivity
    set B := max R 1 + 1
    have hzero : ∀ t : ℝ, B ≤ |t| → g (γ t) = 0 := by
      intro t ht
      by_contra hne
      have hmem : γ t ∈ tsupport g := subset_tsupport g hne
      have hle : ‖γ t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have hcoord : |t| ≤ ‖γ t‖ := by
        have := PiLp.norm_apply_le (γ t) i
        simpa [γ, Real.norm_eq_abs, Fin.insertNth_apply_same] using this
      linarith [le_max_left R 1]
    have hderiv_zero : ∀ t : ℝ, B < |t| → deriv (g ∘ γ) t = 0 := by
      intro t ht
      have hev : (g ∘ γ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {s : ℝ | B < |s|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds ht] with s hs
        exact hzero s hs.le
      rw [hev.deriv_eq, deriv_const]
    have hint_slice : Integrable (deriv (g ∘ γ)) volume := by
      have hcont_d : Continuous (deriv (g ∘ γ)) := by
        have : deriv (g ∘ γ) = fun t => fderiv ℝ g (γ t) (EuclideanSpace.single i 1) :=
          funext fun t => (hfg t).deriv
        rw [this]
        have hγc : Continuous γ := by
          refine continuous_iff_continuousAt.mpr fun t => (hγ_deriv t).continuousAt
        exact hderiv_cont.comp hγc
      have hsupp_d : HasCompactSupport (deriv (g ∘ γ)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -B) (b := B)) ?_
        intro t ht
        simp only [Function.mem_support, ne_eq] at ht
        by_contra hnot
        have hgt : B < |t| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact ht (hderiv_zero t hgt)
      exact hcont_d.integrable_of_hasCompactSupport hsupp_d
    have h1 : ∫ t : ℝ, deriv (g ∘ γ) t = ∫ t in Ioc (-B) B, deriv (g ∘ γ) t := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
      by_cases hgt : B < |t|
      · exact hderiv_zero t hgt
      · -- At endpoints t = ±B, deriv is still 0 since g ∘ γ = 0 on (-∞,-B] and [B,∞)
        push_neg at hgt
        have hbe : t = -B ∨ t = B := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h1 | h2
          · left; have := (abs_le.mp hgt).1; linarith
          · exfalso; have := (abs_le.mp hgt).2; linarith
        rcases hbe with rfl | rfl
        · -- left derivative is 0 since g ∘ γ = 0 on (-∞, -B]
          have h0 : HasDerivWithinAt (g ∘ γ) 0 (Iic (-B)) (-B) := by
            refine (hasDerivWithinAt_const (-B) (Iic (-B)) (0 : ℝ)).congr
              (fun s hs => hzero s (by rw [abs_of_nonpos (by linarith [hs.out])]; linarith [hs.out]))
              (hzero (-B) (by rw [abs_neg, abs_of_pos (by positivity)]))
          have huniq : HasDerivWithinAt (g ∘ γ) (fderiv ℝ g (γ (-B)) (EuclideanSpace.single i 1))
              (Iic (-B)) (-B) := (hfg (-B)).hasDerivWithinAt
          exact (hfg (-B)).deriv.trans
            ((huniq.derivWithin (uniqueDiffWithinAt_Iic (-B))).symm.trans
              (h0.derivWithin (uniqueDiffWithinAt_Iic (-B))))
        · have h0 : HasDerivWithinAt (g ∘ γ) 0 (Ici B) B := by
            refine (hasDerivWithinAt_const B (Ici B) (0 : ℝ)).congr
              (fun s hs => hzero s (by rw [abs_of_nonneg (by linarith [hs.out])]; exact hs.out))
              (hzero B (by rw [abs_of_pos (by positivity)]))
          have huniq : HasDerivWithinAt (g ∘ γ) (fderiv ℝ g (γ B) (EuclideanSpace.single i 1))
              (Ici B) B := (hfg B).hasDerivWithinAt
          exact (hfg B).deriv.trans
            ((huniq.derivWithin (uniqueDiffWithinAt_Ici B)).symm.trans
              (h0.derivWithin (uniqueDiffWithinAt_Ici B)))
    rw [h1, ← intervalIntegral.integral_of_le (by linarith : -B ≤ B),
      intervalIntegral.integral_deriv_eq_sub (fun t _ => (hfg t).differentiableAt)
        hint_slice.intervalIntegrable]
    simp only [Function.comp_apply, Pi.zero_apply]
    rw [hzero B (by rw [abs_of_pos (by positivity)]),
      hzero (-B) (by rw [abs_neg, abs_of_pos (by positivity)]), sub_self]
  rw [integral_finsetSum _ (fun i _ => (hterm i).1)]
  exact Finset.sum_eq_zero fun i _ => (hterm i).2

lemma ambDiv_smul {d : ℕ} {g : Amb d → ℝ} {V : Amb d → Amb d} {x : Amb d}
    (hg : DifferentiableAt ℝ g x) (hV : DifferentiableAt ℝ V x) :
    ambDiv (fun y => g y • V y) x = fderiv ℝ g x (V x) + g x * ambDiv V x := by
  unfold ambDiv
  have hcoord : ∀ i : Fin (d + 1),
      fderiv ℝ (fun y => (g y • V y) i) x (EuclideanSpace.single i 1) =
        fderiv ℝ g x (EuclideanSpace.single i 1) * V x i +
        g x * fderiv ℝ (fun y => V y i) x (EuclideanSpace.single i 1) := by
    intro i
    have hVi : DifferentiableAt ℝ (fun y => V y i) x :=
      ((EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).differentiableAt).comp x hV
    have hmul : HasFDerivAt (fun y => g y * V y i)
        (V x i • fderiv ℝ g x + g x • fderiv ℝ (fun y => V y i) x) x := by
      refine (hg.hasFDerivAt.mul hVi.hasFDerivAt).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun u => by simp [add_comm]
    have heq : (fun y => (g y • V y) i) = fun y => g y * V y i := by
      ext y; simp [PiLp.smul_apply]
    rw [heq, hmul.fderiv]
    simp [mul_comm]
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hVx : V x = ∑ i : Fin (d + 1), (V x i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hVx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma hasFDerivAt_amb_norm {d : ℕ} {w : Amb d} (hw : w ≠ 0) :
    HasFDerivAt (fun y : Amb d => ‖y‖) ((‖w‖⁻¹ : ℝ) • innerSL ℝ w) w := by
  have hsq : HasFDerivAt (fun y : Amb d => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
    have : (fun y : Amb d => ‖y‖ ^ 2) = fun y => ⟪y, y⟫ := by
      ext y; exact (real_inner_self_eq_norm_sq y).symm
    rw [this]
    refine ((hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun u => by simp [real_inner_comm]; ring
  have hsqrt : HasDerivAt Real.sqrt (2 * Real.sqrt (‖w‖ ^ 2))⁻¹ (‖w‖ ^ 2) := by
    simpa [one_div] using Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hw) 2).ne'
  have hcomp : HasFDerivAt (fun y : Amb d => Real.sqrt (‖y‖ ^ 2))
      ((2 * Real.sqrt (‖w‖ ^ 2))⁻¹ • ((2 : ℝ) • innerSL ℝ w)) w :=
    hsqrt.comp_hasFDerivAt w hsq
  have heq : (fun y : Amb d => Real.sqrt (‖y‖ ^ 2)) = fun y => ‖y‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [heq, Real.sqrt_sq (norm_nonneg w)] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  field_simp [hwn]

private lemma hasFDerivAt_radial_proj {d : ℕ} {R : ℝ} {w : Amb d} (hw : w ≠ 0) :
    HasFDerivAt (fun y : Amb d => (R / ‖y‖) • y)
      ((R / ‖w‖) • ContinuousLinearMap.id ℝ (Amb d) -
        (R / ‖w‖ ^ 3) • (innerSL ℝ w).smulRight w) w := by
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hinv : HasFDerivAt (fun y : Amb d => R / ‖y‖)
      ((-(R / ‖w‖ ^ 3)) • innerSL ℝ w) w := by
    have h1 : HasDerivAt (fun t : ℝ => R * t⁻¹) (R * (-(‖w‖ ^ 2)⁻¹)) ‖w‖ :=
      (hasDerivAt_inv hwn).const_mul R
    have h1' : HasDerivAt (fun t : ℝ => R / t) (-(R / ‖w‖ ^ 2)) ‖w‖ := by
      have heq_fn : (fun t : ℝ => R * t⁻¹) = fun t => R / t :=
        funext fun t => (div_eq_mul_inv R t).symm
      rw [heq_fn] at h1
      have heq_d : R * (-(‖w‖ ^ 2)⁻¹) = -(R / ‖w‖ ^ 2) := by ring
      rwa [heq_d] at h1
    have hc := h1'.comp_hasFDerivAt w (hasFDerivAt_amb_norm hw)
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hwn]
  have hsmul := hinv.smul (hasFDerivAt_id w)
  refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp only [add_apply, sub_apply, smul_apply, neg_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, id_eq, neg_smul, smul_assoc]
  rw [sub_eq_add_neg, add_comm]

private lemma hasFDerivAt_norm_div {d : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (θ : S d) :
    HasFDerivAt (fun y : Amb d => ‖y‖ / R)
      ((1 / (R * r)) • innerSL ℝ (r • (θ : Amb d))) (r • (θ : Amb d)) := by
  have hθ1 : ‖(θ : Amb d)‖ = 1 := by simp
  have hnw : ‖r • (θ : Amb d)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hθ1, mul_one]
  have hw0 : r • (θ : Amb d) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnw; linarith
  have h1 : HasFDerivAt (fun y : Amb d => ‖y‖ * R⁻¹)
      ((R⁻¹ : ℝ) • ((‖r • (θ : Amb d)‖⁻¹ : ℝ) • innerSL ℝ (r • (θ : Amb d)))) (r • (θ : Amb d)) := by
    simpa [smul_smul, mul_comm] using (hasFDerivAt_amb_norm hw0).mul_const R⁻¹
  have heq_f : (fun y : Amb d => ‖y‖ * R⁻¹) = fun y => ‖y‖ / R :=
    funext fun y => (div_eq_mul_inv ‖y‖ R).symm
  rw [heq_f] at h1
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hnw]
  field_simp [hR.ne', hr.ne']

private lemma hasFDerivAt_vtilde {d : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (θ : S d)
    {v : Amb d → Amb d} (hv : ContDiff ℝ 1 v) :
    HasFDerivAt (fun y : Amb d => (‖y‖ / R) • v ((R / ‖y‖) • y))
      (((1 / (R * r)) • innerSL ℝ (r • (θ : Amb d))).smulRight (v (R • (θ : Amb d))) +
        (r / R) • ((fderiv ℝ v (R • (θ : Amb d))).comp
          ((R / r) • ContinuousLinearMap.id ℝ (Amb d) -
            (R / r ^ 3) • (innerSL ℝ (r • (θ : Amb d))).smulRight (r • (θ : Amb d)))))
      (r • (θ : Amb d)) := by
  have hθ1 : ‖(θ : Amb d)‖ = 1 := by simp
  have hnw : ‖r • (θ : Amb d)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hθ1, mul_one]
  have hw0 : r • (θ : Amb d) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnw; linarith
  have hproj_w : (R / ‖r • (θ : Amb d)‖) • (r • (θ : Amb d)) = R • (θ : Amb d) := by
    rw [hnw, smul_smul, div_mul_cancel₀ _ hr.ne']
  have hvd : HasFDerivAt (fun y : Amb d => v ((R / ‖y‖) • y))
      ((fderiv ℝ v (R • (θ : Amb d))).comp
        ((R / r) • ContinuousLinearMap.id ℝ (Amb d) -
          (R / r ^ 3) • (innerSL ℝ (r • (θ : Amb d))).smulRight (r • (θ : Amb d))))
      (r • (θ : Amb d)) := by
    have h1 : HasFDerivAt v (fderiv ℝ v ((R / ‖r • (θ : Amb d)‖) • (r • (θ : Amb d))))
        ((R / ‖r • (θ : Amb d)‖) • (r • (θ : Amb d))) :=
      (hv.differentiable one_ne_zero _).hasFDerivAt
    have hc := HasFDerivAt.comp (g := v) (f := fun y : Amb d => (R / ‖y‖) • y)
      (r • (θ : Amb d)) h1 (hasFDerivAt_radial_proj (R := R) hw0)
    rwa [hproj_w, hnw] at hc
  have hsm := (hasFDerivAt_norm_div hR hr θ).smul hvd
  rw [hproj_w, hnw] at hsm
  refine hsm.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul]
  abel

private lemma ambDiv_vtilde_eval {d : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (θ : S d)
    {v : Amb d → Amb d} (hv : ContDiff ℝ 1 v)
    (hv_tan : ∀ x : S d, ⟪v (R • (x : Amb d)), (x : Amb d)⟫ = 0) :
    ambDiv (fun y : Amb d => (‖y‖ / R) • v ((R / ‖y‖) • y)) (r • (θ : Amb d)) =
      sphereDiv R v (R • (θ : Amb d)) := by
  have hvt_d := hasFDerivAt_vtilde hR hr θ hv
  have hvtan_w : ⟪v (R • (θ : Amb d)), r • (θ : Amb d)⟫ = 0 := by
    rw [real_inner_smul_right, hv_tan θ, mul_zero]
  unfold ambDiv sphereDiv
  have hcoord : ∀ i : Fin (d + 1),
      fderiv ℝ (fun y : Amb d => ((‖y‖ / R) • v ((R / ‖y‖) • y)) i) (r • (θ : Amb d))
          (EuclideanSpace.single i 1) =
        (1 / (R * r)) * ⟪r • (θ : Amb d), EuclideanSpace.single i (1 : ℝ)⟫ * v (R • (θ : Amb d)) i +
        fderiv ℝ (fun y => v y i) (R • (θ : Amb d)) (EuclideanSpace.single i 1) -
        (1 / r ^ 2) * ⟪r • (θ : Amb d), EuclideanSpace.single i (1 : ℝ)⟫ *
          (fderiv ℝ v (R • (θ : Amb d)) (r • (θ : Amb d))) i := by
    intro i
    have hproj_i :=
      ((EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).hasFDerivAt).comp (r • (θ : Amb d)) hvt_d
    have heq_i : (fun y : Amb d => ((‖y‖ / R) • v ((R / ‖y‖) • y)) i) =
        (EuclideanSpace.proj i : Amb d →L[ℝ] ℝ) ∘
          (fun y : Amb d => (‖y‖ / R) • v ((R / ‖y‖) • y)) := rfl
    have hproj_val : ∀ z : Amb d, (EuclideanSpace.proj i : Amb d →L[ℝ] ℝ) z = z.ofLp i :=
      fun _ => rfl
    rw [heq_i, hproj_i.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, hproj_val, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hvi : fderiv ℝ (fun y => v y i) (R • (θ : Amb d)) (EuclideanSpace.single i 1) =
        (fderiv ℝ v (R • (θ : Amb d)) (EuclideanSpace.single i 1)) i := by
      have := ((EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).hasFDerivAt).comp (R • (θ : Amb d))
        (hv.differentiable one_ne_zero (R • (θ : Amb d))).hasFDerivAt
      exact congrArg (fun L => L (EuclideanSpace.single i 1)) this.fderiv
    rw [hvi, map_sub, map_smul, map_smul, map_smul,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hR.ne', hr.ne']
    ring
  simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum1 : ∑ i : Fin (d + 1),
      (1 / (R * r)) * ⟪r • (θ : Amb d), EuclideanSpace.single i (1 : ℝ)⟫ *
        v (R • (θ : Amb d)) i = 0 := by
    have : ∀ i : Fin (d + 1),
        (1 / (R * r)) * ⟪r • (θ : Amb d), EuclideanSpace.single i (1 : ℝ)⟫ *
          v (R • (θ : Amb d)) i =
        (1 / (R * r)) * (v (R • (θ : Amb d)) i * (r • (θ : Amb d)) i) := by
      intro i
      rw [EuclideanSpace.inner_single_right]
      simp only [one_mul, starRingEnd_apply, star_trivial, PiLp.smul_apply, smul_eq_mul]
      ring
    simp_rw [this, ← Finset.mul_sum]
    have hinn : ∑ i : Fin (d + 1), v (R • (θ : Amb d)) i * (r • (θ : Amb d)) i =
        ⟪v (R • (θ : Amb d)), r • (θ : Amb d)⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hinn, hvtan_w, mul_zero]
  have hsum3 : ∑ i : Fin (d + 1),
      (1 / r ^ 2) * ⟪r • (θ : Amb d), EuclideanSpace.single i (1 : ℝ)⟫ *
        (fderiv ℝ v (R • (θ : Amb d)) (r • (θ : Amb d))) i =
      R ^ (-2 : ℤ) * ⟪fderiv ℝ v (R • (θ : Amb d)) (R • (θ : Amb d)), R • (θ : Amb d)⟫ := by
    have : ∀ i : Fin (d + 1),
        (1 / r ^ 2) * ⟪r • (θ : Amb d), EuclideanSpace.single i (1 : ℝ)⟫ *
          (fderiv ℝ v (R • (θ : Amb d)) (r • (θ : Amb d))) i =
        (1 / r ^ 2) * ((fderiv ℝ v (R • (θ : Amb d)) (r • (θ : Amb d))) i *
          (r • (θ : Amb d)) i) := by
      intro i
      rw [EuclideanSpace.inner_single_right]
      simp only [one_mul, starRingEnd_apply, star_trivial, PiLp.smul_apply, smul_eq_mul]
      ring
    simp_rw [this, ← Finset.mul_sum]
    have hinn : ∑ i : Fin (d + 1),
        (fderiv ℝ v (R • (θ : Amb d)) (r • (θ : Amb d))) i * (r • (θ : Amb d)) i =
        ⟪fderiv ℝ v (R • (θ : Amb d)) (r • (θ : Amb d)), r • (θ : Amb d)⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hinn]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right, zpow_neg, zpow_two]
    field_simp [hr.ne', hR.ne']
  rw [hsum1, zero_add, hsum3]
  rfl

private lemma fderiv_scalar_vtilde_eval {d : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (θ : S d)
    {η : ℝ → ℝ} (hη_smooth : ContDiff ℝ 1 η)
    {f : Amb d → ℝ} (hf : ContDiff ℝ 1 f)
    {u : Amb d} (hu_tan : ⟪u, (θ : Amb d)⟫ = 0) :
    DifferentiableAt ℝ (fun y : Amb d => η (‖y‖ / R) * f ((R / ‖y‖) • y)) (r • (θ : Amb d)) ∧
    fderiv ℝ (fun y : Amb d => η (‖y‖ / R) * f ((R / ‖y‖) • y)) (r • (θ : Amb d)) ((r / R) • u) =
      η (r / R) * ⟪sphereGrad R f (R • (θ : Amb d)), u⟫ := by
  have hθ1 : ‖(θ : Amb d)‖ = 1 := by simp
  have hnw : ‖r • (θ : Amb d)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hθ1, mul_one]
  have hw0 : r • (θ : Amb d) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnw; linarith
  have hproj_w : (R / ‖r • (θ : Amb d)‖) • (r • (θ : Amb d)) = R • (θ : Amb d) := by
    rw [hnw, smul_smul, div_mul_cancel₀ _ hr.ne']
  have hρ_d : HasFDerivAt (fun y : Amb d => η (‖y‖ / R))
      ((deriv η (r / R) / (R * r)) • innerSL ℝ (r • (θ : Amb d))) (r • (θ : Amb d)) := by
    have h2 : HasDerivAt η (deriv η (‖r • (θ : Amb d)‖ / R)) (‖r • (θ : Amb d)‖ / R) :=
      (hη_smooth.differentiable one_ne_zero _).hasDerivAt
    have hc := h2.comp_hasFDerivAt (r • (θ : Amb d)) (hasFDerivAt_norm_div hR hr θ)
    rw [hnw] at hc
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hft_d : HasFDerivAt (fun y : Amb d => f ((R / ‖y‖) • y))
      ((fderiv ℝ f (R • (θ : Amb d))).comp
        ((R / r) • ContinuousLinearMap.id ℝ (Amb d) -
          (R / r ^ 3) • (innerSL ℝ (r • (θ : Amb d))).smulRight (r • (θ : Amb d))))
      (r • (θ : Amb d)) := by
    have hfd : HasFDerivAt f (fderiv ℝ f ((R / ‖r • (θ : Amb d)‖) • (r • (θ : Amb d))))
        ((R / ‖r • (θ : Amb d)‖) • (r • (θ : Amb d))) :=
      (hf.differentiable one_ne_zero _).hasFDerivAt
    have hc := HasFDerivAt.comp (g := f) (f := fun y : Amb d => (R / ‖y‖) • y)
      (r • (θ : Amb d)) hfd (hasFDerivAt_radial_proj (R := R) hw0)
    rwa [hproj_w, hnw] at hc
  have hmul_d : HasFDerivAt (fun y : Amb d => η (‖y‖ / R) * f ((R / ‖y‖) • y)) _
      (r • (θ : Amb d)) := hρ_d.mul hft_d
  refine ⟨hmul_d.differentiableAt, ?_⟩
  rw [hmul_d.fderiv]
  have huw : ⟪r • (θ : Amb d), (r / R) • u⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u (θ : Amb d), hu_tan,
      mul_zero, mul_zero]
  have h1 : ((deriv η (r / R) / (R * r)) • innerSL ℝ (r • (θ : Amb d))) ((r / R) • u) = 0 := by
    change (deriv η (r / R) / (R * r)) * ⟪r • (θ : Amb d), (r / R) • u⟫ = 0
    rw [huw, mul_zero]
  have harg : ((R / r) • ContinuousLinearMap.id ℝ (Amb d) -
      (R / r ^ 3) • (innerSL ℝ (r • (θ : Amb d))).smulRight (r • (θ : Amb d)))
      ((r / R) • u) = u := by
    change (R / r) • ((r / R) • u) -
      (R / r ^ 3) • (⟪r • (θ : Amb d), (r / R) • u⟫ • (r • (θ : Amb d))) = u
    rw [huw, zero_smul, smul_zero, sub_zero, smul_smul,
      show R / r * (r / R) = 1 by field_simp [hR.ne', hr.ne'], one_smul]
  have h2 : ((fderiv ℝ f (R • (θ : Amb d))).comp
      ((R / r) • ContinuousLinearMap.id ℝ (Amb d) -
        (R / r ^ 3) • (innerSL ℝ (r • (θ : Amb d))).smulRight (r • (θ : Amb d))))
      ((r / R) • u) = ⟪sphereGrad R f (R • (θ : Amb d)), u⟫ := by
    rw [ContinuousLinearMap.comp_apply, harg, inner_sphereGrad_of_tangent f (by
      rw [real_inner_smul_right, hu_tan, mul_zero])]
  change η (‖r • (θ : Amb d)‖ / R) *
      ((fderiv ℝ f (R • (θ : Amb d))).comp _) ((r / R) • u) +
    f ((R / ‖r • (θ : Amb d)‖) • (r • (θ : Amb d))) *
      ((deriv η (r / R) / (R * r)) • innerSL ℝ (r • (θ : Amb d))) ((r / R) • u) =
    η (r / R) * ⟪sphereGrad R f (R • (θ : Amb d)), u⟫
  rw [hnw, h1, mul_zero, add_zero, h2]

private lemma sphere_div_radial_eval {d : ℕ} {R : ℝ} (hR : 0 < R)
    {η : ℝ → ℝ} (hη_smooth : ContDiff ℝ 1 η)
    {f : Amb d → ℝ} {v : Amb d → Amb d}
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v)
    (hv_tan : ∀ x : S d, ⟪v (R • (x : Amb d)), (x : Amb d)⟫ = 0)
    {r : ℝ} (hr : 0 < r) (θ : S d) :
    ambDiv (fun w : Amb d => if w = 0 then 0 else
      (η (‖w‖ / R) * f ((R / ‖w‖) • w)) • ((‖w‖ / R) • v ((R / ‖w‖) • w))) (r • (θ : Amb d)) =
      η (r / R) * (⟪sphereGrad R f (R • (θ : Amb d)), v (R • (θ : Amb d))⟫ +
        f (R • (θ : Amb d)) * sphereDiv R v (R • (θ : Amb d))) := by
  have hθ1 : ‖(θ : Amb d)‖ = 1 := by simp
  have hnw : ‖r • (θ : Amb d)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hθ1, mul_one]
  have hw0 : r • (θ : Amb d) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnw; linarith
  have hproj_w : (R / ‖r • (θ : Amb d)‖) • (r • (θ : Amb d)) = R • (θ : Amb d) := by
    rw [hnw, smul_smul, div_mul_cancel₀ _ hr.ne']
  have hdiv_eq :
      ambDiv (fun w : Amb d => if w = 0 then 0 else
        (η (‖w‖ / R) * f ((R / ‖w‖) • w)) • ((‖w‖ / R) • v ((R / ‖w‖) • w))) (r • (θ : Amb d)) =
      ambDiv (fun y : Amb d =>
        (η (‖y‖ / R) * f ((R / ‖y‖) • y)) • ((‖y‖ / R) • v ((R / ‖y‖) • y)))
        (r • (θ : Amb d)) := by
    unfold ambDiv
    refine Finset.sum_congr rfl fun i _ => ?_
    have hevi :
        (fun y : Amb d => (if y = 0 then (0 : Amb d) else
          (η (‖y‖ / R) * f ((R / ‖y‖) • y)) • ((‖y‖ / R) • v ((R / ‖y‖) • y))) i) =ᶠ[𝓝 (r • (θ : Amb d))]
        (fun y : Amb d =>
          ((η (‖y‖ / R) * f ((R / ‖y‖) • y)) • ((‖y‖ / R) • v ((R / ‖y‖) • y))) i) := by
      filter_upwards [(isOpen_ne (x := (0 : Amb d))).mem_nhds hw0] with y hy
      simp [hy]
    rw [hevi.fderiv_eq]
  rw [hdiv_eq]
  have hsc := fderiv_scalar_vtilde_eval hR hr θ hη_smooth hf (hv_tan θ)
  have hvt_d := hasFDerivAt_vtilde hR hr θ hv
  rw [ambDiv_smul hsc.1 hvt_d.differentiableAt, ambDiv_vtilde_eval hR hr θ hv hv_tan,
    hproj_w, hnw, hsc.2]
  ring

lemma sphere_div_theorem {d : ℕ} {R : ℝ} (hR : 0 < R)
    {f : Amb d → ℝ} {v : Amb d → Amb d}
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v)
    (hv_tan : ∀ x : S d, ⟪v (R • (x : Amb d)), (x : Amb d)⟫ = 0) :
    ∫ x : S d, (⟪sphereGrad R f (R • (x : Amb d)), v (R • (x : Amb d))⟫ +
      f (R • (x : Amb d)) * sphereDiv R v (R • (x : Amb d))) ∂(surfMeasure d) = 0 := by
  let bump : ContDiffBump (1 : ℝ) :=
    { rIn := 1 / 4
      rOut := 1 / 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let η : ℝ → ℝ := bump
  have hη_smooth : ContDiff ℝ 1 η := bump.contDiff
  have hη_zero_lo : ∀ t : ℝ, t ≤ 1 / 2 → η t = 0 := fun t ht =>
    bump.zero_of_le_dist (by
      change (1 / 2 : ℝ) ≤ dist t 1
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith)
  have hη_zero_hi : ∀ t : ℝ, 3 / 2 ≤ t → η t = 0 := fun t ht =>
    bump.zero_of_le_dist (by
      change (1 / 2 : ℝ) ≤ dist t 1
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith)
  have hη_nonneg : ∀ t : ℝ, 0 ≤ η t := fun t => bump.nonneg
  have hη_int_pos : 0 < ∫ r in Ioi (0 : ℝ), r ^ d * η (r / R) := by
    have hcont : Continuous (fun r : ℝ => r ^ d * η (r / R)) := by
      have : Continuous η := hη_smooth.continuous
      fun_prop
    have hsupp : HasCompactSupport (fun r : ℝ => r ^ d * η (r / R)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 2 * R)) ?_
      intro r hr
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hr
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        exact hr.2 (hη_zero_lo (r / R) (by
          have : r / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlt.le hR.le
          linarith))
      · by_contra hgt
        push Not at hgt
        exact hr.2 (hη_zero_hi (r / R) (by
          rw [le_div_iff₀ hR]
          linarith))
    have hint : IntegrableOn (fun r : ℝ => r ^ d * η (r / R)) (Ioi 0) volume :=
      (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo (3 / 4 * R) (5 / 4 * R) ⊆
          Function.support (fun r : ℝ => r ^ d * η (r / R)) ∩ Ioi 0 := by
        intro r hr
        have hpos : 0 < r := by linarith [hr.1]
        have hmem : r / R ∈ Metric.closedBall (1 : ℝ) bump.rIn := by
          change dist (r / R) 1 ≤ 1 / 4
          rw [Real.dist_eq, abs_le]
          constructor
          · rw [le_sub_iff_add_le, le_div_iff₀ hR]; linarith [hr.1]
          · rw [sub_le_iff_le_add, div_le_iff₀ hR]; linarith [hr.2]
        have h1 : η (r / R) = 1 := bump.one_of_mem_closedBall hmem
        exact ⟨by simp [h1, hpos.ne'], hpos⟩
      have hvol : 0 < volume (Ioo (3 / 4 * R) (5 / 4 * R)) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact lt_of_lt_of_le hvol (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (pow_nonneg hr.le d) (hη_nonneg _)
    · exact hint
  let proj : Amb d → Amb d := fun w => (R / ‖w‖) • w
  let ρ : Amb d → ℝ := fun w => η (‖w‖ / R)
  let ftilde : Amb d → ℝ := fun w => f (proj w)
  let vtilde : Amb d → Amb d := fun w => (‖w‖ / R) • v (proj w)
  let W : Amb d → Amb d := fun w => if w = 0 then 0 else (ρ w * ftilde w) • vtilde w
  have hW_zero_ball : ∀ w ∈ Metric.ball (0 : Amb d) (R / 2), W w = 0 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · simp [W, hw0]
    · simp only [W, hw0, ↓reduceIte, ρ]
      have hle : ‖w‖ / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
      rw [hη_zero_lo _ hle, zero_mul, zero_smul]
  have hW_smooth : ContDiff ℝ 1 W := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : ‖w‖ < R / 2
    · have hev : W =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isOpen_ball (x := (0 : Amb d)) (ε := R / 2)).mem_nhds
          (by simpa [Metric.mem_ball] using hw)] with y hy
        exact hW_zero_ball y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hw
      have hw0 : w ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hw; linarith
      have hev : W =ᶠ[𝓝 w] fun y => (ρ y * ftilde y) • vtilde y := by
        filter_upwards [(isOpen_ne (x := (0 : Amb d))).mem_nhds hw0] with y hy
        simp [W, hy]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hnorm_cd : ContDiffAt ℝ 1 (fun y : Amb d => ‖y‖) w :=
        contDiffAt_norm ℝ hw0
      have hproj_cd : ContDiffAt ℝ 1 proj w :=
        (contDiffAt_const.div hnorm_cd (norm_ne_zero_iff.mpr hw0)).smul contDiffAt_id
      have hρ_cd : ContDiffAt ℝ 1 ρ w :=
        hη_smooth.contDiffAt.comp w (hnorm_cd.div_const R)
      have hft_cd : ContDiffAt ℝ 1 ftilde w := hf.contDiffAt.comp w hproj_cd
      have hvt_cd : ContDiffAt ℝ 1 vtilde w :=
        (hnorm_cd.div_const R).smul (hv.contDiffAt.comp w hproj_cd)
      exact (hρ_cd.mul hft_cd).smul hvt_cd
  have hW_supp : HasCompactSupport W := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Amb d) (2 * R)) ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    have hge : 3 / 2 ≤ ‖w‖ / R := by rw [le_div_iff₀ hR]; linarith
    apply hw
    simp [W, hw0, ρ, hη_zero_hi _ hge]
  have hzero : ∫ w : Amb d, ambDiv W w ∂volume = 0 := eucDiv_integral_zero hW_smooth hW_supp
  have hpolar : ∫ w : Amb d, ambDiv W w ∂volume =
      (∫ r in Ioi (0 : ℝ), r ^ d * η (r / R)) *
      ∫ x : S d, (⟪sphereGrad R f (R • (x : Amb d)), v (R • (x : Amb d))⟫ +
        f (R • (x : Amb d)) * sphereDiv R v (R • (x : Amb d))) ∂(surfMeasure d) := by
    rw [← restrict_compl_singleton (μ := (volume : Measure (Amb d))) 0,
      ← integral_subtype_comap (measurableSet_singleton _).compl]
    have hmp := (volume : Measure (Amb d)).measurePreserving_homeomorphUnitSphereProd
    have hdim : Module.finrank ℝ (Amb d) - 1 = d := by simp [Amb]
    rw [hdim] at hmp
    let G : S d × Ioi (0 : ℝ) → ℝ := fun p =>
      η ((p.2 : ℝ) / R) * (⟪sphereGrad R f (R • (p.1 : Amb d)), v (R • (p.1 : Amb d))⟫ +
        f (R • (p.1 : Amb d)) * sphereDiv R v (R • (p.1 : Amb d)))
    have hcomp : ∀ w : ({(0 : Amb d)}ᶜ : Set (Amb d)),
        ambDiv W w.1 = G (homeomorphUnitSphereProd (Amb d) w) := by
      intro w
      set r := ‖w.1‖
      have hr : 0 < r := norm_pos_iff.mpr w.2
      set θ : S d := (homeomorphUnitSphereProd (Amb d) w).1
      have hw_eq : w.1 = r • (θ : Amb d) := by
        simp [θ, r, homeomorphUnitSphereProd, smul_inv_smul₀ hr.ne']
      have := sphere_div_radial_eval hR hη_smooth hf hv hv_tan hr θ
      rw [← hw_eq] at this
      simpa [W, ρ, ftilde, vtilde, proj, G, r, θ, homeomorphUnitSphereProd_apply_snd_coe] using this
    simp_rw [hcomp]
    rw [hmp.integral_comp (Homeomorph.measurableEmbedding _)]
    have hint_prod :
        ∫ p : S d × Ioi (0 : ℝ), G p ∂((surfMeasure d).prod (Measure.volumeIoiPow d)) =
        (∫ x : S d, (⟪sphereGrad R f (R • (x : Amb d)), v (R • (x : Amb d))⟫ +
          f (R • (x : Amb d)) * sphereDiv R v (R • (x : Amb d))) ∂(surfMeasure d)) *
        ∫ r : Ioi (0 : ℝ), η ((r : ℝ) / R) ∂(Measure.volumeIoiPow d) := by
      simpa [G, mul_comm] using
        integral_prod_mul (μ := surfMeasure d) (ν := Measure.volumeIoiPow d)
          (f := fun x : S d =>
            ⟪sphereGrad R f (R • (x : Amb d)), v (R • (x : Amb d))⟫ +
              f (R • (x : Amb d)) * sphereDiv R v (R • (x : Amb d)))
          (g := fun r : Ioi (0 : ℝ) => η ((r : ℝ) / R))
    rw [hint_prod]
    rw [mul_comm]
    congr 1
    rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul]
    · rw [integral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => (ENNReal.ofReal (r ^ d)).toReal • η (r / R))]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [ENNReal.toReal_ofReal (pow_nonneg hr.le d), smul_eq_mul]
    · exact (measurable_subtype_coe.pow_const d).ennreal_ofReal
    · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [hpolar] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hη_int_pos.ne'

lemma sphere_div_integral_zero {d : ℕ} {R : ℝ} (hR : 0 < R)
    {v : Amb d → Amb d} (hv : ContDiff ℝ 1 v)
    (hv_tan : ∀ x : S d, ⟪v (R • (x : Amb d)), (x : Amb d)⟫ = 0) :
    ∫ x : S d, sphereDiv R v (R • (x : Amb d)) ∂(surfMeasure d) = 0 := by
  have h := sphere_div_theorem hR (f := fun _ => (1 : ℝ)) contDiff_const hv hv_tan
  have hgrad0 : ∀ x : Amb d, sphereGrad R (fun _ => (1 : ℝ)) x = 0 := by
    intro x
    unfold sphereGrad ambGrad
    simp
  simpa [hgrad0] using h

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv

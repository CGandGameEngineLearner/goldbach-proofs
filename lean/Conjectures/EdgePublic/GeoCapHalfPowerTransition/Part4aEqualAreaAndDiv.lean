import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aDivAndSpec
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aChartCore

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal
open MeasureTheory Set Filter

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv

/-! ### 1.4 Unit-Jacobian Determinant on Tangent Space (eaChart_det_one) -/

private lemma abs_det_adjoint_comp_of_orth {d : ℕ} {p : Amb d} (hp : ‖p‖ = 1)
    (W₁ W₂ : Ed d →ₗᵢ[ℝ] Amb d) (hW₁ : ∀ w, ⟪W₁ w, p⟫_ℝ = 0) (hW₂ : ∀ w, ⟪W₂ w, p⟫_ℝ = 0) :
    |LinearMap.det ((ContinuousLinearMap.adjoint W₁.toContinuousLinearMap).toLinearMap.comp
      W₂.toLinearMap)| = 1 := by
  let L : Ed d →ₗᵢ[ℝ] Ed d :=
    { toLinearMap := (ContinuousLinearMap.adjoint W₁.toContinuousLinearMap).toLinearMap.comp W₂.toLinearMap
      norm_map' := fun w => by
        have hdec := orth_decomp_amb p hp W₁ hW₁ (W₂ w)
        rw [hW₂ w, zero_smul, zero_add] at hdec
        calc ‖ContinuousLinearMap.adjoint W₁.toContinuousLinearMap (W₂ w)‖
            = ‖W₁ (ContinuousLinearMap.adjoint W₁.toContinuousLinearMap (W₂ w))‖ := (W₁.norm_map _).symm
          _ = ‖W₂ w‖ := by rw [← hdec]
          _ = ‖w‖ := W₂.norm_map w }
  rw [← LinearMap.normDet_eq_abs_det]
  exact L.normDet_eq_one

private lemma det_radial_stretch {d : ℕ} (hd : 2 ≤ d) (e : Ed d) (he : ‖e‖ = 1) (a b : ℝ) :
    let S : Ed d →ₗ[ℝ] Ed d :=
      { toFun := fun h => (a * ⟪e, h⟫_ℝ) • e + b • (h - ⟪e, h⟫_ℝ • e)
        map_add' := fun x y => by simp only [inner_add_right, mul_add, add_smul, smul_add, smul_sub]; abel
        map_smul' := fun r x => by
          simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_sub, smul_smul]; ring_nf }
    LinearMap.det S = a * b ^ (d - 1) := by
  intro S
  set i0 : Fin d := ⟨0, by omega⟩
  set e0 : Ed d := EuclideanSpace.single i0 (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let Q : Ed d →ₗ[ℝ] Ed d :=
    if h : e = e0 then LinearMap.id
    else
      { toFun := fun x => x - ((2 / ‖e - e0‖ ^ 2) * ⟪e - e0, x⟫_ℝ) • (e - e0)
        map_add' := fun x y => by simp only [inner_add_right, mul_add, add_smul]; abel
        map_smul' := fun r x => by
          simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; ring_nf }
  have hQ_invol : Q.comp Q = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    dsimp only [Q, LinearMap.comp_apply, LinearMap.id_apply]
    split_ifs with h
    · rfl
    · have hne : ‖e - e0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
      have hinn : ⟪e - e0, x - ((2 / ‖e - e0‖ ^ 2) * ⟪e - e0, x⟫_ℝ) • (e - e0)⟫_ℝ = -⟪e - e0, x⟫_ℝ := by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hne]; ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hinn]; simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hQ_inner : ∀ x : Ed d, ⟪e, Q x⟫_ℝ = ⟪e0, x⟫_ℝ := fun x => by
    dsimp only [Q]
    split_ifs with h
    · rw [h]; rfl
    · have hne : ‖e - e0‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))).ne'
      have hnsq : ‖e - e0‖ ^ 2 = 2 * (1 - ⟪e, e0⟫_ℝ) := by
        rw [norm_sub_sq_real, he, he0]; ring
      have hea : ⟪e, e - e0⟫_ℝ = 1 - ⟪e, e0⟫_ℝ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, he]; ring
      have h1 : 1 - ⟪e, e0⟫_ℝ ≠ 0 := by intro h0; apply hne; rw [hnsq, h0]; ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_right, inner_smul_right, hea, hnsq]
      have hcancel : 2 / (2 * (1 - ⟪e, e0⟫_ℝ)) * ⟪e - e0, x⟫_ℝ * (1 - ⟪e, e0⟫_ℝ) = ⟪e - e0, x⟫_ℝ := by
        field_simp [h1]
      rw [hcancel, inner_sub_left]; ring
  have hQ_e0 : Q e0 = e := by
    dsimp only [Q]
    split_ifs with h
    · exact h.symm
    · have hne : ‖e - e0‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))).ne'
      have hnsq : ‖e - e0‖ ^ 2 = 2 * (1 - ⟪e, e0⟫_ℝ) := by
        rw [norm_sub_sq_real, he, he0]; ring
      have hae0 : ⟪e - e0, e0⟫_ℝ = -(1 - ⟪e, e0⟫_ℝ) := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, he0]; ring
      have h1 : 1 - ⟪e, e0⟫_ℝ ≠ 0 := by intro h0; apply hne; rw [hnsq, h0]; ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hae0, hnsq, show 2 / (2 * (1 - ⟪e, e0⟫_ℝ)) * -(1 - ⟪e, e0⟫_ℝ) = -1 by field_simp [h1]]
      simp only [neg_one_smul, sub_neg_eq_add]; abel
  have hQ_e : Q e = e0 := by
    have := LinearMap.congr_fun hQ_invol e0
    simpa [hQ_e0] using this
  have hdetQ2 : LinearMap.det Q * LinearMap.det Q = 1 := by
    rw [← LinearMap.det_comp, hQ_invol, LinearMap.det_id]
  let B := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hdiag : LinearMap.toMatrix B B (Q.comp (S.comp Q)) =
      Matrix.diagonal (fun i : Fin d => if i = i0 then a else b) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hBj : B j = EuclideanSpace.single j (1 : ℝ) := by ext k; simp [B]
    have hQe : ⟪e, Q (B j)⟫_ℝ = if j = i0 then 1 else 0 := by
      rw [hQ_inner, hBj, EuclideanSpace.inner_single_right]; simp [e0]
    have hSQ : Q (S (Q (B j))) = (if j = i0 then a else b) • B j := by
      dsimp only [S, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hQe]
      by_cases hj : j = i0
      · subst hj
        simp only [ite_true, mul_one, one_smul]
        rw [hBj, ← show e0 = EuclideanSpace.single i0 1 from rfl, hQ_e0, sub_self, smul_zero, add_zero, map_smul, hQ_e]
      · simp only [hj, ite_false, mul_zero, zero_smul, sub_zero, zero_add, map_smul]
        have := LinearMap.congr_fun hQ_invol (B j)
        simpa using congr_arg (b • ·) this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hSQ, map_smul, Finsupp.smul_apply,
      B.repr_self, Finsupp.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji]
  have hdet_conj : LinearMap.det (Q.comp (S.comp Q)) = a * b ^ (d - 1) := by
    rw [← LinearMap.det_toMatrix B, hdiag, Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    simp only [ite_true]
    congr 1
    have hprod_eq : ∏ i ∈ Finset.univ.erase i0, (if i = i0 then a else b) =
        ∏ _i ∈ Finset.univ.erase i0, b :=
      Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [hprod_eq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin]
  rw [LinearMap.det_comp, LinearMap.det_comp] at hdet_conj
  calc LinearMap.det S = (LinearMap.det Q * LinearMap.det Q) * LinearMap.det S := by rw [hdetQ2, one_mul]
    _ = LinearMap.det Q * (LinearMap.det S * LinearMap.det Q) := by ring
    _ = a * b ^ (d - 1) := hdet_conj

private noncomputable def eaModelTangentFrame (d : ℕ) (_hd : 2 ≤ d) (v : Ed d) : Ed d →ₗᵢ[ℝ] Amb d :=
  if hv : v = 0 then U0 d
  else
    let e : Ed d := ‖v‖⁻¹ • v
    let r : ℝ := Real.arccos (α_ea d (‖v‖ ^ 2))
    let t_rad : Amb d := (-Real.sin r) • z0 d + Real.cos r • U0 d e
    { toFun := fun h => ⟪e, h⟫_ℝ • t_rad + U0 d (h - ⟪e, h⟫_ℝ • e)
      map_add' := fun x y => by simp only [inner_add_right, add_smul, map_sub, map_add, map_smul]; abel
      map_smul' := fun c x => by
        simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_sub, smul_smul, map_sub, map_smul]
      norm_map' := fun h => by
        set ev : Ed d := e
        set tr : Amb d := t_rad
        change ‖⟪ev, h⟫_ℝ • tr + U0 d (h - ⟪ev, h⟫_ℝ • ev)‖ = ‖h‖
        have he : ‖ev‖ = 1 := by
          dsimp only [ev, e]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
        have ht_norm : ‖tr‖ ^ 2 = 1 := by
          dsimp only [tr, t_rad]
          rw [norm_add_sq_real, norm_smul, norm_smul, z0_norm, (U0 d).norm_map, he, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, neg_sq,
            inner_smul_left, inner_smul_right, real_inner_comm (U0 d ev) (z0 d), U0_orth_z0 d ev]
          simp only [mul_zero, add_zero]; exact Real.sin_sq_add_cos_sq r
        have hperp : ⟪ev, h - ⟪ev, h⟫_ℝ • ev⟫_ℝ = 0 := by
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
        have ht_orth : ⟪tr, U0 d (h - ⟪ev, h⟫_ℝ • ev)⟫_ℝ = 0 := by
          have h1 : ⟪(-Real.sin r) • z0 d, U0 d (h - ⟪ev, h⟫_ℝ • ev)⟫_ℝ = 0 := by
            rw [inner_smul_left, real_inner_comm (U0 d _) (z0 d), U0_orth_z0 d]; simp
          have h2 : ⟪Real.cos r • U0 d ev, U0 d (h - ⟪ev, h⟫_ℝ • ev)⟫_ℝ = 0 := by
            rw [inner_smul_left, (U0 d).inner_map_map, hperp]; simp
          dsimp only [tr, t_rad]; rw [inner_add_left, h1, h2, add_zero]
        have hpyth : ⟪ev, h⟫_ℝ ^ 2 + ‖h - ⟪ev, h⟫_ℝ • ev‖ ^ 2 = ‖h‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
            inner_smul_right, real_inner_comm ev h]; ring
        have hcross : ⟪⟪ev, h⟫_ℝ • tr, U0 d (h - ⟪ev, h⟫_ℝ • ev)⟫_ℝ = 0 := by
          rw [inner_smul_left, ht_orth]; simp
        have hsq : ‖⟪ev, h⟫_ℝ • tr + U0 d (h - ⟪ev, h⟫_ℝ • ev)‖ ^ 2 = ‖h‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ht_norm, mul_one,
            (U0 d).norm_map, hcross, mul_zero, add_zero, hpyth]
        nlinarith [norm_nonneg (⟪ev, h⟫_ℝ • tr + U0 d (h - ⟪ev, h⟫_ℝ • ev)), norm_nonneg h] }

private lemma eaModelTangentFrame_apply_ne (d : ℕ) (hd : 2 ≤ d) {v : Ed d} (hv : v ≠ 0) (h : Ed d) :
    eaModelTangentFrame d hd v h =
      ⟪‖v‖⁻¹ • v, h⟫_ℝ • ((-Real.sin (Real.arccos (α_ea d (‖v‖ ^ 2)))) • z0 d +
        Real.cos (Real.arccos (α_ea d (‖v‖ ^ 2))) • U0 d (‖v‖⁻¹ • v)) +
      U0 d (h - ⟪‖v‖⁻¹ • v, h⟫_ℝ • (‖v‖⁻¹ • v)) := by
  dsimp only [eaModelTangentFrame]
  split_ifs with h0
  · exact absurd h0 hv
  · rfl

private lemma eaModelTangentFrame_orth (d : ℕ) (hd : 2 ≤ d) {v : Ed d}
    (hv : ‖v‖ < Real.sqrt (δ_ea d)) (h : Ed d) :
    ⟪eaModelTangentFrame d hd v h, eaModel d v⟫_ℝ = 0 := by
  by_cases h0 : v = 0
  · subst h0
    dsimp only [eaModelTangentFrame]
    split_ifs with h0'
    · simp only [eaModel, eaChart_zero d hd, one_smul]; exact U0_orth_z0 d h
    · exact absurd rfl h0'
  · rw [eaModelTangentFrame_apply_ne d hd h0 h]
    set e : Ed d := ‖v‖⁻¹ • v
    set r : ℝ := Real.arccos (α_ea d (‖v‖ ^ 2))
    have harea := ea_radial_area_eq d hd ⟨norm_nonneg v, hv⟩
    have hv_eq : v = ‖v‖ • e := by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
    have hP : eaModel d v = Real.cos r • z0 d + Real.sin r • U0 d e := by
      have hU0v : U0 d v = ‖v‖ • U0 d e := by rw [← (U0 d).map_smul, ← hv_eq]
      have hcos : Real.cos r = α_ea d (‖v‖ ^ 2) := harea.2.2.1
      have hsin : Real.sin r = ‖v‖ * β_ea d (‖v‖ ^ 2) := harea.2.2.2.1
      rw [hcos, hsin]
      change (1 * α_ea d (‖v‖ ^ 2 / 1 ^ 2)) • z0 d + β_ea d (‖v‖ ^ 2 / 1 ^ 2) • U0 d v = _
      rw [one_pow, div_one, one_mul, hU0v, smul_smul, mul_comm]
    have he : ‖e‖ = 1 := by
      dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    have hperp : ⟪e, h - ⟪e, h⟫_ℝ • e⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
    set t_rad : Amb d := (-Real.sin r) • z0 d + Real.cos r • U0 d e
    have htP : ⟪t_rad, eaModel d v⟫_ℝ = 0 := by
      have h1 : ⟪(-Real.sin r) • z0 d, Real.cos r • z0 d + Real.sin r • U0 d e⟫_ℝ =
          -Real.sin r * Real.cos r := by
        rw [inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, z0_norm, real_inner_comm (U0 d e) (z0 d), U0_orth_z0 d e]
        simp
      have h2 : ⟪Real.cos r • U0 d e, Real.cos r • z0 d + Real.sin r • U0 d e⟫_ℝ =
          Real.cos r * Real.sin r := by
        rw [inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          U0_orth_z0 d e, (U0 d).inner_map_map, real_inner_self_eq_norm_sq, he]
        simp
      rw [hP]; dsimp only [t_rad]; rw [inner_add_left, h1, h2]; ring
    have huP : ⟪U0 d (h - ⟪e, h⟫_ℝ • e), eaModel d v⟫_ℝ = 0 := by
      rw [hP, inner_add_right, inner_smul_right, inner_smul_right, U0_orth_z0 d,
        (U0 d).inner_map_map, real_inner_comm e (h - ⟪e, h⟫_ℝ • e), hperp]; simp
    rw [inner_add_left, inner_smul_left, htP, huP]; simp

private lemma eaModel_radial_derivs (d : ℕ) (hd : 2 ≤ d) {u0 : ℝ} (hu0_pos : 0 < u0)
    (hu0_lt : u0 < Real.sqrt (δ_ea d)) :
    let τ : ℝ := u0 ^ 2
    let r : ℝ := Real.arccos (α_ea d τ)
    ∃ r' : ℝ,
      2 * u0 * deriv (α_ea d) τ = -Real.sin r * r' ∧
      β_ea d τ + 2 * u0 ^ 2 * deriv (β_ea d) τ = Real.cos r * r' ∧
      r' * (β_ea d τ) ^ (d - 1) = 1 := by
  intro τ r
  have hspec := delta_ea_spec d hd
  have hτ_lt : τ < δ_ea d := by
    have : u0 ^ 2 < (Real.sqrt (δ_ea d)) ^ 2 := by nlinarith [hu0_pos, hu0_lt]
    rwa [Real.sq_sqrt hspec.δ_pos.le] at this
  have hτ_mem : τ ∈ Set.Ioo (-δ_ea d) (δ_ea d) := ⟨by nlinarith [hspec.δ_pos], hτ_lt⟩
  set rFun : ℝ → ℝ := fun t => Real.sqrt (eaPhi d (t ^ 2))
  have harea := ea_radial_area_eq d hd ⟨hu0_pos.le, hu0_lt⟩
  have hphi_pos : 0 < eaPhi d τ := by
    rw [← hspec.q_mul τ hτ_mem]; nlinarith [sq_pos_of_pos hu0_pos, hspec.q_ge τ hτ_mem]
  have hrFun_eq_arccos : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.sqrt (δ_ea d)),
      rFun t = Real.arccos (α_ea d (t ^ 2)) := fun t ht => by
    have ht2 : t ^ 2 ∈ Set.Ioo (-δ_ea d) (δ_ea d) := by
      have h1 : t ^ 2 < (Real.sqrt (δ_ea d)) ^ 2 := by nlinarith [ht.1, ht.2]
      rw [Real.sq_sqrt hspec.δ_pos.le] at h1; exact ⟨by nlinarith [hspec.δ_pos], h1⟩
    have hph : 0 ≤ eaPhi d (t ^ 2) := by
      rw [← hspec.q_mul _ ht2]; nlinarith [sq_nonneg t, hspec.q_ge _ ht2]
    have hcos : Real.cos (rFun t) = α_ea d (t ^ 2) := by rw [α_ea, ← Real.sq_sqrt hph, cosSq_sq]
    have hlt : rFun t ≤ Real.pi := by
      have hlt1 : rFun t < 1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt hph (abs_lt.mp (hspec.phi_lt1 _ ht2)).2
      linarith [Real.pi_gt_three]
    rw [← hcos, Real.arccos_cos (Real.sqrt_nonneg _) hlt]
  have hr_eq : rFun u0 = r := hrFun_eq_arccos u0 ⟨hu0_pos, hu0_lt⟩
  have hrFun_da : HasDerivAt rFun (deriv rFun u0) u0 := by
    have hsqrt_cd : ContDiffAt ℝ ∞ Real.sqrt (eaPhi d τ) :=
      (Real.contDiffAt_rpow_const_of_ne hphi_pos.ne').congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hphi_pos)) fun x _ =>
          Real.sqrt_eq_rpow x)
    have hphi_cd : ContDiffAt ℝ ∞ (fun t : ℝ => eaPhi d (t ^ 2)) u0 :=
      (hspec.phi_cd.contDiffAt (isOpen_Ioo.mem_nhds hτ_mem)).comp u0 (contDiff_id.pow 2).contDiffAt
    exact ((hsqrt_cd.comp u0 hphi_cd).differentiableAt (by simp)).hasDerivAt
  set r' : ℝ := deriv rFun u0
  have hnhds : Set.Ioo (0 : ℝ) (Real.sqrt (δ_ea d)) ∈ 𝓝 u0 := isOpen_Ioo.mem_nhds ⟨hu0_pos, hu0_lt⟩
  have hsq_da : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u0) u0 := by simpa using hasDerivAt_pow 2 u0
  refine ⟨r', ?_, ?_, ?_⟩
  · have hα_da : HasDerivAt (α_ea d) (deriv (α_ea d) τ) τ :=
      ((hspec.α_cd.contDiffAt (isOpen_Ioo.mem_nhds hτ_mem)).differentiableAt (by simp)).hasDerivAt
    have hl : HasDerivAt (α_ea d ∘ fun t : ℝ => t ^ 2) (deriv (α_ea d) τ * (2 * u0)) u0 :=
      hα_da.comp u0 hsq_da
    have hr : HasDerivAt (Real.cos ∘ rFun) (-Real.sin (rFun u0) * r') u0 :=
      (Real.hasDerivAt_cos (rFun u0)).comp u0 hrFun_da
    have hev : (α_ea d ∘ fun t : ℝ => t ^ 2) =ᶠ[𝓝 u0] (Real.cos ∘ rFun) :=
      Filter.eventually_of_mem hnhds fun t ht => by
        dsimp only [Function.comp_apply]
        rw [hrFun_eq_arccos t ht, (ea_radial_area_eq d hd ⟨ht.1.le, ht.2⟩).2.2.1]
    have heq := hl.unique (hr.congr_of_eventuallyEq hev)
    rw [hr_eq] at heq; linarith
  · have hβ_da : HasDerivAt (β_ea d) (deriv (β_ea d) τ) τ :=
      ((hspec.β_cd.contDiffAt (isOpen_Ioo.mem_nhds hτ_mem)).differentiableAt (by simp)).hasDerivAt
    have hl : HasDerivAt (fun t => t * (β_ea d ∘ fun s : ℝ => s ^ 2) t)
        (1 * β_ea d τ + u0 * (deriv (β_ea d) τ * (2 * u0))) u0 :=
      (hasDerivAt_id u0).mul (hβ_da.comp u0 hsq_da)
    have hr : HasDerivAt (Real.sin ∘ rFun) (Real.cos (rFun u0) * r') u0 :=
      (Real.hasDerivAt_sin (rFun u0)).comp u0 hrFun_da
    have hev : (fun t => t * (β_ea d ∘ fun s : ℝ => s ^ 2) t) =ᶠ[𝓝 u0] (Real.sin ∘ rFun) :=
      Filter.eventually_of_mem hnhds fun t ht => by
        dsimp only [Function.comp_apply]
        rw [hrFun_eq_arccos t ht, (ea_radial_area_eq d hd ⟨ht.1.le, ht.2⟩).2.2.2.1]
    have heq := hl.unique (hr.congr_of_eventuallyEq hev)
    rw [hr_eq] at heq; linarith
  · have hl : HasDerivAt (fun t : ℝ => t ^ d) ((d : ℝ) * u0 ^ (d - 1)) u0 := hasDerivAt_pow d u0
    have hcont : Continuous (fun w : ℝ => (Real.sin w) ^ (d - 1)) := Real.continuous_sin.pow _
    have hint_da : HasDerivAt (fun s : ℝ => (d : ℝ) * ∫ w in (0 : ℝ)..s, (Real.sin w) ^ (d - 1))
        ((d : ℝ) * (Real.sin (rFun u0)) ^ (d - 1)) (rFun u0) :=
      (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (rFun u0))
        (hcont.stronglyMeasurableAtFilter volume (𝓝 (rFun u0))) hcont.continuousAt).const_mul (d : ℝ)
    have hr : HasDerivAt ((fun s : ℝ => (d : ℝ) * ∫ w in (0 : ℝ)..s, (Real.sin w) ^ (d - 1)) ∘ rFun)
        ((d : ℝ) * (Real.sin (rFun u0)) ^ (d - 1) * r') u0 :=
      hint_da.comp u0 hrFun_da
    have hev : (fun t : ℝ => t ^ d) =ᶠ[𝓝 u0]
        ((fun s : ℝ => (d : ℝ) * ∫ w in (0 : ℝ)..s, (Real.sin w) ^ (d - 1)) ∘ rFun) :=
      Filter.eventually_of_mem hnhds fun t ht => by
        dsimp only [Function.comp_apply]
        rw [hrFun_eq_arccos t ht]; exact (ea_radial_area_eq d hd ⟨ht.1.le, ht.2⟩).2.2.2.2
    have heq := hl.unique (hr.congr_of_eventuallyEq hev)
    rw [hr_eq, harea.2.2.2.1, mul_pow] at heq
    have hpos : (d : ℝ) * u0 ^ (d - 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos (by linarith : (d : ℝ) * u0 ^ (d - 1) * (r' * (β_ea d τ) ^ (d - 1)) =
      (d : ℝ) * u0 ^ (d - 1) * 1)

private lemma eaModel_det_one (d : ℕ) (hd : 2 ≤ d) {v : Ed d} (hv : ‖v‖ < c_ea d)
    (W : Ed d →ₗᵢ[ℝ] Amb d) (hWp : ∀ w, ⟪W w, eaModel d v⟫_ℝ = 0) :
    |LinearMap.det ((ContinuousLinearMap.adjoint W.toContinuousLinearMap).toLinearMap.comp
      (fderiv ℝ (eaModel d) v).toLinearMap)| = 1 := by
  have hv_lt : ‖v‖ < Real.sqrt (δ_ea d) := lt_trans hv (by unfold c_ea; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)])
  have hp_norm : ‖eaModel d v‖ = 1 := eaChart_norm d hd (z0_norm d) (U0_orth_z0 d) one_pos (by simpa using hv_lt)
  by_cases h0 : v = 0
  · subst h0
    have hfd0 : fderiv ℝ (eaModel d) 0 = (U0 d).toContinuousLinearMap := by
      rw [(eaModel_hasFDerivAt d hd hv_lt).fderiv]
      simp [beta_ea_zero d hd]
    rw [hfd0]
    exact abs_det_adjoint_comp_of_orth hp_norm W (U0 d) hWp (by
      simpa [eaModel, eaChart_zero d hd] using U0_orth_z0 d)
  · set u0 : ℝ := ‖v‖
    have hu0_pos : 0 < u0 := norm_pos_iff.mpr h0
    set e : Ed d := u0⁻¹ • v
    have he : ‖e‖ = 1 := by
      dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu0_pos),
        inv_mul_cancel₀ hu0_pos.ne']
    have hv_eq : v = u0 • e := by dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hu0_pos.ne', one_smul]
    set τ : ℝ := u0 ^ 2
    set r : ℝ := Real.arccos (α_ea d τ)
    obtain ⟨r', hα_deriv, hβ_deriv, hdet_prod⟩ := eaModel_radial_derivs d hd hu0_pos hv_lt
    let R_map : Ed d →ₗᵢ[ℝ] Amb d := eaModelTangentFrame d hd v
    let S_map : Ed d →ₗ[ℝ] Ed d :=
      { toFun := fun h => (r' * ⟪e, h⟫_ℝ) • e + β_ea d τ • (h - ⟪e, h⟫_ℝ • e)
        map_add' := fun x y => by simp only [inner_add_right, mul_add, add_smul, smul_add, smul_sub]; abel
        map_smul' := fun c x => by
          simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_sub, smul_smul]; ring_nf }
    have hfact : (fderiv ℝ (eaModel d) v).toLinearMap = R_map.toLinearMap.comp S_map := by
      refine LinearMap.ext fun h => ?_
      have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
      have heS : ⟪e, S_map h⟫_ℝ = r' * ⟪e, h⟫_ℝ := by
        change ⟪e, (r' * ⟪e, h⟫_ℝ) • e + β_ea d τ • (h - ⟪e, h⟫_ℝ • e)⟫_ℝ = _
        rw [inner_add_right, inner_smul_right, hee, mul_one,
          inner_smul_right, inner_sub_right, inner_smul_right, hee]; ring
      have hSsub : S_map h - ⟪e, S_map h⟫_ℝ • e = β_ea d τ • (h - ⟪e, h⟫_ℝ • e) := by
        rw [heS]; dsimp only [S_map, LinearMap.coe_mk, AddHom.coe_mk]; abel
      have hRHS_eq : R_map (S_map h) =
          (r' * ⟪e, h⟫_ℝ * -Real.sin r) • z0 d + (r' * ⟪e, h⟫_ℝ * Real.cos r) • U0 d e +
          (β_ea d τ • U0 d h - (β_ea d τ * ⟪e, h⟫_ℝ) • U0 d e) := by
        dsimp only [R_map]
        rw [eaModelTangentFrame_apply_ne d hd h0 (S_map h)]
        change ⟪e, S_map h⟫_ℝ • ((-Real.sin r) • z0 d + Real.cos r • U0 d e) +
          U0 d (S_map h - ⟪e, S_map h⟫_ℝ • e) = _
        rw [hSsub, heS, smul_add, smul_smul, smul_smul, (U0 d).map_smul (β_ea d τ),
          (U0 d).map_sub, (U0 d).map_smul ⟪e, h⟫_ℝ, smul_sub, smul_smul]
      have hvh : ⟪v, h⟫_ℝ = u0 * ⟪e, h⟫_ℝ := by rw [hv_eq, inner_smul_left]; simp
      have hU0v : U0 d v = u0 • U0 d e := by rw [← (U0 d).map_smul, ← hv_eq]
      have hLHS_eq : fderiv ℝ (eaModel d) v h =
          (2 * deriv (α_ea d) τ * (u0 * ⟪e, h⟫_ℝ)) • z0 d +
          (2 * deriv (β_ea d) τ * (u0 * ⟪e, h⟫_ℝ) * u0) • U0 d e +
          β_ea d τ • U0 d h := by
        rw [eaModel_fderiv_apply d hd hv_lt, hvh, hU0v, smul_smul]
      change fderiv ℝ (eaModel d) v h = R_map (S_map h)
      rw [hLHS_eq, hRHS_eq]
      have h1 : 2 * deriv (α_ea d) τ * (u0 * ⟪e, h⟫_ℝ) = r' * ⟪e, h⟫_ℝ * -Real.sin r := by
        calc _ = (2 * u0 * deriv (α_ea d) τ) * ⟪e, h⟫_ℝ := by ring
          _ = (-Real.sin r * r') * ⟪e, h⟫_ℝ := by rw [hα_deriv]
          _ = _ := by ring
      have h2 : 2 * deriv (β_ea d) τ * (u0 * ⟪e, h⟫_ℝ) * u0 + β_ea d τ * ⟪e, h⟫_ℝ =
          r' * ⟪e, h⟫_ℝ * Real.cos r := by
        calc _ = (β_ea d τ + 2 * u0 ^ 2 * deriv (β_ea d) τ) * ⟪e, h⟫_ℝ := by ring
          _ = (Real.cos r * r') * ⟪e, h⟫_ℝ := by rw [hβ_deriv]
          _ = _ := by ring
      rw [h1, ← h2, add_smul]; abel
    rw [hfact, ← LinearMap.comp_assoc, LinearMap.det_comp, abs_mul,
      abs_det_adjoint_comp_of_orth hp_norm W R_map hWp (eaModelTangentFrame_orth d hd hv_lt),
      det_radial_stretch hd e he r' (β_ea d τ), hdet_prod, abs_one, mul_one]

theorem eaChart_det_one (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    {u : Ed d} (hu : ‖u‖ < c_ea d * R)
    (V : Ed d →ₗᵢ[ℝ] Amb d) (hVp : ∀ w, ⟪V w, eaChart d z U R u⟫_ℝ = 0) :
    |LinearMap.det
      ((ContinuousLinearMap.adjoint V.toContinuousLinearMap).toLinearMap.comp
        (fderiv ℝ (eaChart d z U R) u).toLinearMap)| = 1 := by
  let J := frameIso d z hz U hUz
  set v : Ed d := R⁻¹ • u
  have hv : ‖v‖ < c_ea d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]
    exact hu
  have hu_lt : ‖u‖ < Real.sqrt (δ_ea d) * R := lt_trans hu <| by
    unfold c_ea; nlinarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)]
  let W : Ed d →ₗᵢ[ℝ] Amb d := J.symm.toLinearIsometry.comp V
  have hWp : ∀ w, ⟪W w, eaModel d v⟫_ℝ = 0 := fun w => by
    have h0 := hVp w
    rw [eaChart_eq_scale_frame d z hz U hUz hR u, inner_smul_right] at h0
    have h0' : ⟪V w, J (eaModel d v)⟫_ℝ = 0 := (mul_eq_zero.mp h0).resolve_left hR.ne'
    simpa [W, J.symm.inner_map_map] using (J.symm.inner_map_map (V w) (J (eaModel d v))).trans h0'
  have hadj : (ContinuousLinearMap.adjoint V.toContinuousLinearMap).toLinearMap.comp
      J.toContinuousLinearMap.toLinearMap =
      (ContinuousLinearMap.adjoint W.toContinuousLinearMap).toLinearMap := by
    refine LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    change ⟪ContinuousLinearMap.adjoint V.toContinuousLinearMap (J x), y⟫_ℝ =
      ⟪ContinuousLinearMap.adjoint W.toContinuousLinearMap x, y⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    change ⟪J x, V y⟫_ℝ = ⟪x, J.symm (V y)⟫_ℝ
    simpa using (J.symm.inner_map_map (J x) (V y)).symm
  rw [fderiv_eaChart_eq d hd hz hUz hR hu_lt]
  change |LinearMap.det
    (((ContinuousLinearMap.adjoint V.toContinuousLinearMap).toLinearMap.comp
      J.toContinuousLinearMap.toLinearMap).comp (fderiv ℝ (eaModel d) v).toLinearMap)| = 1
  rw [hadj]
  exact eaModel_det_one d hd hv W hWp

theorem eaChart_det_one_equiv (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    {u : Ed d} (hu : ‖u‖ < c_ea d * R)
    (Vu : Ed d ≃ₗᵢ[ℝ] (Submodule.span ℝ {eaChart d z U R u})ᗮ) :
    let V : Ed d →ₗᵢ[ℝ] Amb d :=
      ((Submodule.span ℝ {eaChart d z U R u})ᗮ).subtypeₗᵢ.comp Vu.toLinearIsometry
    |LinearMap.det
      ((ContinuousLinearMap.adjoint V.toContinuousLinearMap).toLinearMap.comp
        (fderiv ℝ (eaChart d z U R) u).toLinearMap)| = 1 :=
  eaChart_det_one d hd hz hUz hR hu _ fun w =>
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Vu w).2)

/-! ### 1.5 Exact Polar Measure-Preservation Identity on S_R^d (eaChart_toSphere_integral) -/

private noncomputable def projEd (d : ℕ) : Amb d →L[ℝ] Ed d :=
  LinearMap.mkContinuous
    { toFun := fun y : Amb d => WithLp.toLp 2 (fun i : Fin d => y i.castSucc)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp } 1 fun y => by
        rw [one_mul]
        change ‖(WithLp.toLp 2 (fun i : Fin d => y i.castSucc) : Ed d)‖ ≤ ‖y‖
        have hsq : ‖(WithLp.toLp 2 (fun i : Fin d => y i.castSucc) : Ed d)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          linarith [sq_nonneg ‖y (Fin.last d)‖]
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin d => y i.castSucc) : Ed d), norm_nonneg y]

private lemma projEd_apply (d : ℕ) (y : Amb d) :
    projEd d y = WithLp.toLp 2 (fun i : Fin d => y i.castSucc) := rfl

private noncomputable def splitAmb (d : ℕ) : Amb d ≃ᵐ ℝ × Ed d :=
  ((MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)))

private lemma splitAmb_apply (d : ℕ) (y : Amb d) :
    splitAmb d y = (y (Fin.last d), projEd d y) := by
  refine Prod.ext rfl ?_
  ext i
  change y.ofLp ((Fin.last d).succAbove i) = y.ofLp i.castSucc
  rw [Fin.succAbove_last]

private lemma volume_preserving_splitAmb (d : ℕ) :
    MeasurePreserving (splitAmb d) (volume : Measure (Amb d))
      ((volume : Measure ℝ).prod (volume : Measure (Ed d))) :=
  (((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin d))).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d))).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1)))

private lemma measurableSet_eaCap (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) :
    MeasurableSet (eaChart d z U 1 '' Metric.ball (0 : Ed d) (c_ea d)) := by
  have hinj : Set.InjOn (eaChart d z U 1) (Metric.ball (0 : Ed d) (c_ea d)) := fun u₁ hu₁ u₂ hu₂ heq => by
    have h1 := eaChartInv_eaChart d hd z hUz one_pos (u := u₁)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using (Metric.mem_ball.mp hu₁).le)
    have h2 := eaChartInv_eaChart d hd z hUz one_pos (u := u₂)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using (Metric.mem_ball.mp hu₂).le)
    rw [← h1, ← h2, heq]
  have hcont : ContinuousOn (eaChart d z U 1) (Metric.ball (0 : Ed d) (c_ea d)) := by
    have hsub : eaChart d z U 1 = fun x => frameIso d z hz U hUz (eaModel d x) :=
      funext fun x => by simpa using eaChart_eq_scale_frame d z hz U hUz one_pos x
    rw [hsub]
    exact (frameIso d z hz U hUz).continuous.comp_continuousOn
      ((eaModel_contDiffOn d hd).continuousOn.mono fun u hu => by
        simp only [Metric.mem_ball, dist_zero_right] at hu ⊢
        unfold c_ea at hu; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)])
  exact measurableSet_ball.image_of_continuousOn_injOn hcont hinj

private lemma norm_sq_const_fderiv_orth {d : ℕ} {g : Ed d → Amb d} {u : Ed d}
    (hg : DifferentiableAt ℝ g u) (h1 : ∀ᶠ x in 𝓝 u, ‖g x‖ = 1) (w : Ed d) :
    ⟪fderiv ℝ g u w, g u⟫_ℝ = 0 := by
  have hnsq_p : HasFDerivAt (fun x : Amb d => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ (g u)) (g u) := by
    have h := (hasStrictFDerivAt_norm_sq (g u)).hasFDerivAt
    have h2 : (2 : ℕ) • innerSL ℝ (g u) = (2 : ℝ) • innerSL ℝ (g u) :=
      ContinuousLinearMap.ext fun v => by simp [two_smul]
    rwa [h2] at h
  have hnsq_d : HasFDerivAt ((fun x : Amb d => ‖x‖ ^ 2) ∘ g)
      (((2 : ℝ) • innerSL ℝ (g u)).comp (fderiv ℝ g u)) u :=
    hnsq_p.comp u hg.hasFDerivAt
  have hconst : ((fun x : Amb d => ‖x‖ ^ 2) ∘ g) =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
    h1.mono fun x hx => by dsimp only [Function.comp_apply]; rw [hx, one_pow]
  have hzero := hnsq_d.unique ((hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq hconst)
  have h0 := congr_arg (fun L => L w) hzero
  change 2 * ⟪g u, fderiv ℝ g u w⟫_ℝ = 0 at h0
  rw [real_inner_comm] at h0; linarith

private lemma eaChart1_fderiv_orth (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {u : Ed d} (hu_lt : ‖u‖ < Real.sqrt (δ_ea d)) (w : Ed d) :
    ⟪fderiv ℝ (eaChart d z U 1) u w, eaChart d z U 1 u⟫_ℝ = 0 := by
  let J := frameIso d z hz U hUz
  have hsub : eaChart d z U 1 = fun x => J (eaModel d x) := funext fun x => by
    simpa using eaChart_eq_scale_frame d z hz U hUz one_pos x
  have hu_mem : u ∈ Metric.ball (0 : Ed d) (Real.sqrt (δ_ea d)) := by
    simpa [Metric.mem_ball, dist_zero_right] using hu_lt
  have hcd : ContDiffAt ℝ ∞ (eaChart d z U 1) u := by
    rw [hsub]
    exact J.toContinuousLinearMap.contDiff.contDiffAt.comp u
      ((eaModel_contDiffOn d hd).contDiffAt (Metric.isOpen_ball.mem_nhds hu_mem))
  refine norm_sq_const_fderiv_orth (hcd.differentiableAt (by simp)) ?_ w
  refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu_mem) fun x hx => ?_
  have hx' : ‖x‖ < Real.sqrt (δ_ea d) * 1 := by
    simp only [Metric.mem_ball, dist_zero_right] at hx; linarith
  exact eaChart_norm d hd hz hUz one_pos hx'

private lemma abs_det_cone_fderiv (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {ρ : ℝ} (hρ : 0 < ρ)
    {u : Ed d} (hu : ‖u‖ < c_ea d) :
    let P1 : Ed d → Amb d := eaChart d z U 1
    let L : Amb d →L[ℝ] Amb d :=
      ρ • (fderiv ℝ P1 u).comp (projEd d) +
        (EuclideanSpace.proj (Fin.last d) : Amb d →L[ℝ] ℝ).smulRight (P1 u)
    |LinearMap.det L.toLinearMap| = ρ ^ d := by
  intro P1 L
  have hu_lt : ‖u‖ < Real.sqrt (δ_ea d) := lt_trans hu (by unfold c_ea; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)])
  set p : Amb d := P1 u
  have hp : ‖p‖ = 1 := eaChart_norm d hd hz hUz one_pos (by simpa using hu_lt)
  let J := frameIso d z hz U hUz
  let V : Ed d →ₗᵢ[ℝ] Amb d := J.toLinearIsometry.comp (eaModelTangentFrame d hd u)
  have hVp : ∀ w, ⟪V w, p⟫_ℝ = 0 := fun w => by
    have hp_eq : p = J (eaModel d u) := by
      simpa [p, P1] using eaChart_eq_scale_frame d z hz U hUz one_pos u
    rw [hp_eq]
    simpa [V, J.inner_map_map] using eaModelTangentFrame_orth d hd hu_lt w
  let Jp := frameIso d p hp V hVp
  let A : Ed d →ₗ[ℝ] Ed d :=
    (ContinuousLinearMap.adjoint V.toContinuousLinearMap).toLinearMap.comp (fderiv ℝ P1 u).toLinearMap
  have hdetA : |LinearMap.det A| = 1 :=
    eaChart_det_one d hd hz hUz one_pos (by simpa using hu) V hVp
  let M : Amb d →ₗ[ℝ] Amb d := Jp.symm.toLinearMap.comp L.toLinearMap
  have hM_apply : ∀ h : Amb d, M h = h (Fin.last d) • z0 d + ρ • U0 d (A (projEd d h)) := fun h => by
    have hp_z0 : Jp.symm p = z0 d := by
      have := congr_arg Jp.symm (frameIso_apply_z0 d p hp V hVp)
      simpa [Jp] using this.symm
    have hfp_V : Jp.symm (fderiv ℝ P1 u (projEd d h)) = U0 d (A (projEd d h)) := by
      have hdec := orth_decomp_amb p hp V hVp (fderiv ℝ P1 u (projEd d h))
      rw [eaChart1_fderiv_orth d hd hz hUz hu_lt, zero_smul, zero_add] at hdec
      have hU0 := frameIso_apply_U0 d p hp V hVp (A (projEd d h))
      have : fderiv ℝ P1 u (projEd d h) = Jp (U0 d (A (projEd d h))) := by
        simpa [Jp, A] using hdec.trans hU0.symm
      rw [this, Jp.symm_apply_apply]
    change Jp.symm (ρ • fderiv ℝ P1 u (projEd d h) + h (Fin.last d) • p) = _
    rw [map_add, map_smul, map_smul, hp_z0, hfp_V, add_comm]
  let B1 := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
  let Bd := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hmat_last : ∀ j : Fin (d + 1),
      LinearMap.toMatrix B1 B1 M (Fin.last d) j = if j = Fin.last d then 1 else 0 := fun j => by
    rw [LinearMap.toMatrix_apply, show B1 j = EuclideanSpace.single j (1 : ℝ) by ext k; simp [B1],
      hM_apply]
    change (EuclideanSpace.single j (1 : ℝ) (Fin.last d) • z0 d +
      ρ • U0 d (A (projEd d (EuclideanSpace.single j (1 : ℝ))))) (Fin.last d) = _
    by_cases hj : j = Fin.last d
    · subst hj; simp [z0, U0]
    · simp [z0, U0, hj, Ne.symm hj]
  have hmat_sub : (LinearMap.toMatrix B1 B1 M).submatrix (Fin.last d).succAbove (Fin.last d).succAbove =
      ρ • LinearMap.toMatrix Bd Bd A := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, LinearMap.toMatrix_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hBj1 : B1 j.castSucc = EuclideanSpace.single j.castSucc (1 : ℝ) := by ext k; simp [B1]
    have hBjd : Bd j = EuclideanSpace.single j (1 : ℝ) := by ext k; simp [Bd]
    have hproj : projEd d (B1 j.castSucc) = Bd j := by
      rw [hBj1, hBjd]; ext k; rw [projEd_apply]
      change (EuclideanSpace.single j.castSucc (1 : ℝ)) k.castSucc = (EuclideanSpace.single j (1 : ℝ)) k
      by_cases hkj : k = j
      · subst hkj; simp
      · have : k.castSucc ≠ j.castSucc := fun h => hkj (Fin.castSucc_injective d h)
        simp [hkj, this]
    rw [hM_apply, hproj]
    have hlast : B1 j.castSucc (Fin.last d) = 0 := by rw [hBj1]; simp [Fin.castSucc_ne_last]
    rw [hlast, zero_smul, zero_add]
    change (ρ • U0 d (A (Bd j))) i.castSucc = ρ * (A (Bd j)) i
    simp [U0]
  have hdetM : LinearMap.det M = ρ ^ d * LinearMap.det A := by
    rw [← LinearMap.det_toMatrix B1, Matrix.det_succ_row _ (Fin.last d),
      Finset.sum_eq_single (Fin.last d)
        (fun j _ hj => by simp [hmat_last j, hj])
        (fun h => absurd (Finset.mem_univ _) h),
      hmat_last, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one, hmat_sub, Matrix.det_smul,
      Fintype.card_fin, LinearMap.det_toMatrix Bd]
    have hsign : (-1 : ℝ) ^ ((Fin.last d : ℕ) + (Fin.last d : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsign, one_mul]
  have hdetJp : |LinearMap.det Jp.symm.toLinearMap| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]; exact Jp.symm.toLinearIsometry.normDet_eq_one
  have hdetML : |LinearMap.det M| = |LinearMap.det L.toLinearMap| := by
    dsimp only [M]; rw [LinearMap.det_comp, abs_mul, hdetJp, one_mul]
  rw [← hdetML, hdetM, abs_mul, hdetA, mul_one, abs_of_pos (pow_pos hρ d)]

private lemma integral_shell_eq_toSphere_mul (d : ℕ) {cap : Set (Amb d)} (hcap_m : MeasurableSet cap)
    (R : ℝ) (f : Amb d → ℝ) :
    ∫ x in {x : Amb d | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ cap}, f (R • (‖x‖⁻¹ • x)) =
      (∫ x in ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' cap),
        f (R • (x : Amb d)) ∂(volume : Measure (Amb d)).toSphere) *
      (∫ ρ in Set.Ioo (1 / 2 : ℝ) 1, ρ ^ d) := by
  set S : Set (Amb d) := {x : Amb d | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ cap}
  have hS_meas : MeasurableSet S := by
    change MeasurableSet ({x : Amb d | (1 / 2 : ℝ) < ‖x‖} ∩
      ({x : Amb d | ‖x‖ < 1} ∩ (fun x : Amb d => ‖x‖⁻¹ • x) ⁻¹' cap))
    exact (measurableSet_lt measurable_const measurable_norm).inter
      ((measurableSet_lt measurable_norm measurable_const).inter
        ((measurable_norm.inv.smul measurable_id) hcap_m))
  set G : Amb d → ℝ := fun x => f (R • (‖x‖⁻¹ • x))
  have hstep1 : ∫ x in S, G x =
      ∫ x : ({(0 : Amb d)}ᶜ : Set (Amb d)),
        ((Subtype.val : ({(0 : Amb d)}ᶜ : Set (Amb d)) → Amb d) ⁻¹' S).indicator
          (fun y => G y.1) x ∂((volume : Measure (Amb d)).comap Subtype.val) := by
    conv_lhs =>
      rw [← integral_indicator hS_meas,
        ← restrict_compl_singleton (μ := (volume : Measure (Amb d))) (0 : Amb d),
        ← integral_subtype_comap (measurableSet_singleton _).compl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x.1 ∈ S <;> simp [Set.indicator, hx]
  rw [hstep1]
  have hmp := (volume : Measure (Amb d)).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ (Amb d) - 1 = d := by simp [Amb, finrank_euclideanSpace]
  rw [hdim] at hmp
  set capS : Set (Metric.sphere (0 : Amb d) 1) := Subtype.val ⁻¹' cap
  set radS : Set (Set.Ioi (0 : ℝ)) := Subtype.val ⁻¹' Set.Ioo (1 / 2 : ℝ) 1
  have hstep2 : ∫ x : ({(0 : Amb d)}ᶜ : Set (Amb d)),
      ((Subtype.val : ({(0 : Amb d)}ᶜ : Set (Amb d)) → Amb d) ⁻¹' S).indicator (fun y => G y.1) x
      ∂((volume : Measure (Amb d)).comap Subtype.val) =
      ∫ p : Metric.sphere (0 : Amb d) 1 × Set.Ioi (0 : ℝ),
        (capS ×ˢ radS).indicator (fun p => f (R • (p.1 : Amb d)) * (1 : ℝ)) p
      ∂((volume : Measure (Amb d)).toSphere.prod (Measure.volumeIoiPow d)) := by
    rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hmem_iff : x.1 ∈ S ↔ homeomorphUnitSphereProd (Amb d) x ∈ capS ×ˢ radS := by
      simp only [S, Set.mem_ofPred_eq, Set.mem_prod, capS, radS, Set.mem_preimage, Set.mem_Ioo,
        homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
      tauto
    by_cases hx : x.1 ∈ S
    · have hx' := hmem_iff.mp hx
      simp only [Set.indicator_of_mem (Set.mem_preimage.mpr hx), Set.indicator_of_mem hx',
        mul_one, G, homeomorphUnitSphereProd_apply_fst_coe]
    · have hx' : homeomorphUnitSphereProd (Amb d) x ∉ capS ×ˢ radS := mt hmem_iff.mpr hx
      simp [Set.indicator_of_notMem, hx, hx']
  rw [hstep2, integral_indicator ((continuous_subtype_val.measurable hcap_m).prod
    (continuous_subtype_val.measurable measurableSet_Ioo)),
    setIntegral_prod_mul (f := fun x : Metric.sphere (0 : Amb d) 1 => f (R • (x : Amb d)))
      (g := fun _ : Set.Ioi (0 : ℝ) => (1 : ℝ))]
  congr 1
  rw [← integral_indicator (continuous_subtype_val.measurable measurableSet_Ioo)]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal]
  change ∫ x : Set.Ioi (0 : ℝ),
      (fun a : ℝ => Real.toNNReal (a ^ d) • (Set.Ioo (1 / 2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) a) x.1
      ∂((volume : Measure ℝ).comap Subtype.val) = _
  rw [integral_subtype_comap measurableSet_Ioi fun a =>
      Real.toNNReal (a ^ d) • (Set.Ioo (1 / 2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) a,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Ioo (1 / 2 : ℝ) 1
  · have ha0 : a ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [ha.1])
    rw [Set.indicator_of_mem ha0, Set.indicator_of_mem ha, Set.indicator_of_mem ha,
      NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ha0.out.le d), smul_eq_mul, mul_one]
  · rw [Set.indicator_of_notMem ha]
    by_cases ha0 : a ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ha0, Set.indicator_of_notMem ha, smul_zero]
    · rw [Set.indicator_of_notMem ha0]

theorem eaChart_toSphere_integral (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    (f : Amb d → ℝ) :
    R ^ d * ∫ x in ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹'
        (eaChart d z U 1 '' Metric.ball (0 : Ed d) (c_ea d))),
      f (R • (x : Amb d)) ∂(volume : Measure (Amb d)).toSphere =
      ∫ u in Metric.ball (0 : Ed d) (c_ea d * R), f (eaChart d z U R u) := by
  set P1 : Ed d → Amb d := eaChart d z U 1
  set cap : Set (Amb d) := P1 '' Metric.ball (0 : Ed d) (c_ea d)
  have hcap_m : MeasurableSet cap := measurableSet_eaCap d hd hz hUz
  let projLast : Amb d →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last d)
  set Ω : Set (Amb d) := splitAmb d ⁻¹' (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Metric.ball (0 : Ed d) (c_ea d))
  set Φ : Amb d → Amb d := fun y => y (Fin.last d) • P1 (projEd d y)
  have hΩ_meas : MeasurableSet Ω := (splitAmb d).measurable (measurableSet_Ioo.prod measurableSet_ball)
  have hP1_norm : ∀ u ∈ Metric.ball (0 : Ed d) (c_ea d), ‖P1 u‖ = 1 := fun u hu => by
    have hu' : ‖u‖ < Real.sqrt (δ_ea d) * 1 := by
      simp only [Metric.mem_ball, dist_zero_right] at hu
      unfold c_ea at hu; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)]
    exact eaChart_norm d hd hz hUz one_pos hu'
  have hΦ_norm : ∀ y ∈ Ω, ‖Φ y‖ = y (Fin.last d) := fun y hy => by
    simp only [Ω, Set.mem_preimage, splitAmb_apply, Set.mem_prod, Set.mem_Ioo] at hy
    have hρ : 0 < y (Fin.last d) := by linarith [hy.1.1]
    dsimp only [Φ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, hP1_norm _ hy.2, mul_one]
  have hΦ_inj : Set.InjOn Φ Ω := fun y₁ hy₁ y₂ hy₂ heq => by
    have hn₁ := hΦ_norm y₁ hy₁
    have hn₂ := hΦ_norm y₂ hy₂
    simp only [Ω, Set.mem_preimage, splitAmb_apply, Set.mem_prod, Set.mem_Ioo] at hy₁ hy₂
    have hρ₁ : 0 < y₁ (Fin.last d) := by linarith [hy₁.1.1]
    have hρ_eq : y₁ (Fin.last d) = y₂ (Fin.last d) := by rw [← hn₁, ← hn₂, heq]
    have hP_eq : P1 (projEd d y₁) = P1 (projEd d y₂) := by
      dsimp only [Φ] at heq
      exact smul_right_injective (Amb d) hρ₁.ne' (by simpa [hρ_eq] using heq)
    have hu_eq : projEd d y₁ = projEd d y₂ := by
      have h1 := eaChartInv_eaChart d hd z hUz one_pos (u := projEd d y₁)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using (Metric.mem_ball.mp hy₁.2).le)
      have h2 := eaChartInv_eaChart d hd z hUz one_pos (u := projEd d y₂)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using (Metric.mem_ball.mp hy₂.2).le)
      change eaChartInv d z U 1 (P1 (projEd d y₁)) = projEd d y₁ at h1
      change eaChartInv d z U 1 (P1 (projEd d y₂)) = projEd d y₂ at h2
      rw [← h1, ← h2, hP_eq]
    exact (splitAmb d).injective (by rw [splitAmb_apply, splitAmb_apply, hρ_eq, hu_eq])
  have hΦ_deriv : ∀ y ∈ Ω, HasFDerivWithinAt Φ
      (y (Fin.last d) • (fderiv ℝ P1 (projEd d y)).comp (projEd d) +
        projLast.smulRight (P1 (projEd d y))) Ω y := fun y hy => by
    simp only [Ω, Set.mem_preimage, splitAmb_apply, Set.mem_prod, Set.mem_Ioo] at hy
    have hu_lt : ‖projEd d y‖ < Real.sqrt (δ_ea d) := by
      have : ‖projEd d y‖ < c_ea d := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
      unfold c_ea at this; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)]
    have hP1_cd : ContDiffAt ℝ ∞ P1 (projEd d y) := by
      have hsub : P1 = fun x => frameIso d z hz U hUz (eaModel d x) :=
        funext fun x => by simpa [P1] using eaChart_eq_scale_frame d z hz U hUz one_pos x
      rw [hsub]
      exact (frameIso d z hz U hUz).toContinuousLinearMap.contDiff.contDiffAt.comp (projEd d y)
        ((eaModel_contDiffOn d hd).contDiffAt (Metric.isOpen_ball.mem_nhds
          (by simpa [Metric.mem_ball, dist_zero_right] using hu_lt)))
    have hcomp : HasFDerivAt (P1 ∘ projEd d) ((fderiv ℝ P1 (projEd d y)).comp (projEd d)) y :=
      ((hP1_cd.differentiableAt (by simp)).hasFDerivAt).comp y (projEd d).hasFDerivAt
    exact (projLast.hasFDerivAt.smul hcomp).hasFDerivWithinAt
  have hΦ_img : Φ '' Ω = {x : Amb d | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ cap} := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      have hn := hΦ_norm y hy
      simp only [Ω, Set.mem_preimage, splitAmb_apply, Set.mem_prod, Set.mem_Ioo] at hy
      have hρ : 0 < y (Fin.last d) := by linarith [hy.1.1]
      refine ⟨by rw [hn]; exact hy.1.1, by rw [hn]; exact hy.1.2, ?_⟩
      rw [hn]; dsimp only [Φ]
      rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      exact ⟨projEd d y, hy.2, rfl⟩
    · rintro ⟨h1, h2, u, hu, hux⟩
      refine ⟨(splitAmb d).symm (‖x‖, u), ?_, ?_⟩
      · simp only [Ω, Set.mem_preimage, MeasurableEquiv.apply_symm_apply, Set.mem_prod, Set.mem_Ioo]
        exact ⟨⟨h1, h2⟩, hu⟩
      · have hsp : splitAmb d ((splitAmb d).symm (‖x‖, u)) = (‖x‖, u) := (splitAmb d).apply_symm_apply _
        rw [splitAmb_apply] at hsp
        have hlast : ((splitAmb d).symm (‖x‖, u)) (Fin.last d) = ‖x‖ := congr_arg Prod.fst hsp
        have hed : projEd d ((splitAmb d).symm (‖x‖, u)) = u := congr_arg Prod.snd hsp
        dsimp only [Φ]
        rw [hlast, hed, hux, smul_smul, mul_inv_cancel₀ (by linarith : ‖x‖ ≠ 0), one_smul]
  set G : Amb d → ℝ := fun x => f (R • (‖x‖⁻¹ • x))
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hΩ_meas hΦ_deriv hΦ_inj G
  have hRHS : ∫ y in Ω, |(y (Fin.last d) • (fderiv ℝ P1 (projEd d y)).comp (projEd d) +
      projLast.smulRight (P1 (projEd d y))).det| • G (Φ y) =
      (∫ ρ in Set.Ioo (1 / 2 : ℝ) 1, ρ ^ d) * ∫ u in Metric.ball (0 : Ed d) (c_ea d), f (R • P1 u) := by
    have hcongr : ∫ y in Ω, |(y (Fin.last d) • (fderiv ℝ P1 (projEd d y)).comp (projEd d) +
        projLast.smulRight (P1 (projEd d y))).det| • G (Φ y) =
        ∫ y in Ω, (fun p : ℝ × Ed d => p.1 ^ d * f (R • P1 p.2)) (splitAmb d y) := by
      refine setIntegral_congr_fun hΩ_meas fun y hy => ?_
      have hn := hΦ_norm y hy
      simp only [Ω, Set.mem_preimage, splitAmb_apply, Set.mem_prod, Set.mem_Ioo] at hy
      have hρ : 0 < y (Fin.last d) := by linarith [hy.1.1]
      have hu : ‖projEd d y‖ < c_ea d := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
      have hdet := abs_det_cone_fderiv d hd hz hUz hρ hu
      have hG : G (Φ y) = f (R • P1 (projEd d y)) := by
        dsimp only [G]; rw [hn]; dsimp only [Φ]
        rw [smul_smul (y (Fin.last d))⁻¹ (y (Fin.last d)), inv_mul_cancel₀ hρ.ne', one_smul]
      rw [smul_eq_mul, hG, splitAmb_apply]
      exact congr_arg (· * f (R • P1 (projEd d y))) hdet
    rw [hcongr]
    have hpre := (volume_preserving_splitAmb d).setIntegral_preimage_emb (splitAmb d).measurableEmbedding
      (fun p : ℝ × Ed d => p.1 ^ d * f (R • P1 p.2))
      (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Metric.ball (0 : Ed d) (c_ea d))
    exact hpre.trans (setIntegral_prod_mul (fun ρ : ℝ => ρ ^ d) (fun u : Ed d => f (R • P1 u))
      (Set.Ioo (1 / 2 : ℝ) 1) (Metric.ball (0 : Ed d) (c_ea d)))
  have hLHS : ∫ x in Φ '' Ω, G x =
      (∫ x in ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' cap),
        f (R • (x : Amb d)) ∂(volume : Measure (Amb d)).toSphere) *
      (∫ ρ in Set.Ioo (1 / 2 : ℝ) 1, ρ ^ d) := by
    rw [hΦ_img]; exact integral_shell_eq_toSphere_mul d hcap_m R f
  have hrad_pos : 0 < ∫ ρ in Set.Ioo (1 / 2 : ℝ) 1, ρ ^ d := by
    have hle : ∫ _ρ in Set.Ioo (1 / 2 : ℝ) 1, ((1 / 2 : ℝ) ^ d) ≤ ∫ ρ in Set.Ioo (1 / 2 : ℝ) 1, ρ ^ d :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo]))
        (((continuous_pow d).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo fun ρ hρ => pow_le_pow_left₀ (by norm_num) hρ.1.le d
    have hc : 0 < ∫ _ρ in Set.Ioo (1 / 2 : ℝ) 1, ((1 / 2 : ℝ) ^ d) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num)]
      positivity
    linarith
  have hunit : ∫ x in ((Subtype.val : Metric.sphere (0 : Amb d) 1 → Amb d) ⁻¹' cap),
      f (R • (x : Amb d)) ∂(volume : Measure (Amb d)).toSphere =
      ∫ u in Metric.ball (0 : Ed d) (c_ea d), f (R • P1 u) := by
    rw [hLHS, hRHS] at hcov
    exact mul_left_cancel₀ hrad_pos.ne' (by linarith)
  rw [hunit]
  have hscale_ball : ∀ u : Ed d, R • u ∈ Metric.ball (0 : Ed d) (c_ea d * R) ↔
      u ∈ Metric.ball (0 : Ed d) (c_ea d) := fun u => by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    constructor <;> intro h <;> nlinarith
  have hscale_chart : ∀ u : Ed d, R • P1 u = eaChart d z U R (R • u) := fun u => by
    have h1 := eaChart_eq_scale_frame d z hz U hUz hR (R • u)
    have h2 := eaChart_eq_scale_frame d z hz U hUz one_pos u
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul] at h1
    rw [inv_one, one_smul, one_smul] at h2
    dsimp only [P1]; rw [h1, h2]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hcomp := Measure.integral_comp_smul (μ := (volume : Measure (Ed d)))
    (fun v : Ed d => (Metric.ball (0 : Ed d) (c_ea d * R)).indicator (fun w => f (eaChart d z U R w)) v) R
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hR d))] at hcomp
  have hcongr : ∫ u : Ed d, (Metric.ball (0 : Ed d) (c_ea d)).indicator (fun w => f (R • P1 w)) u =
      ∫ u : Ed d, (Metric.ball (0 : Ed d) (c_ea d * R)).indicator (fun w => f (eaChart d z U R w)) (R • u) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Metric.ball (0 : Ed d) (c_ea d)
    · simp [Set.indicator_of_mem hu, Set.indicator_of_mem ((hscale_ball u).mpr hu), hscale_chart]
    · simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt (hscale_ball u).mp hu)]
  rw [hcongr, hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_pos hR d).ne', one_mul]

theorem eaChart_toSphere_integral_of_support (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    {f : Amb d → ℝ}
    (hf : ∀ x : Amb d, x ∉ eaChart d z U R '' Metric.ball (0 : Ed d) (c_ea d * R) → f x = 0) :
    R ^ d * ∫ x : Metric.sphere (0 : Amb d) 1,
      f (R • (x : Amb d)) ∂(volume : Measure (Amb d)).toSphere =
      ∫ u in Metric.ball (0 : Ed d) (c_ea d * R), f (eaChart d z U R u) := by
  rw [← eaChart_toSphere_integral d hd hz hUz hR f]
  congr 1
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf (R • (x : Amb d)) ?_
  rintro ⟨u, hu, hux⟩
  apply hx
  refine ⟨R⁻¹ • u, ?_, ?_⟩
  · simp only [Metric.mem_ball, dist_zero_right] at hu ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]
    exact hu
  · have h1 := eaChart_eq_scale_frame d z hz U hUz hR u
    have h2 := eaChart_eq_scale_frame d z hz U hUz one_pos (R⁻¹ • u)
    rw [inv_one, one_smul, one_smul] at h2
    have h3 : R • eaChart d z U 1 (R⁻¹ • u) = eaChart d z U R u := by rw [h1, h2]
    exact smul_right_injective (Amb d) hR.ne' (h3.trans hux)

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv

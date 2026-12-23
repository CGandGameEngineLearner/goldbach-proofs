import Conjectures.ArxivProblems.KuperbergArea.Defs

open MeasureTheory Set Filter
open scoped Pointwise Topology ENNReal

namespace KuperbergArea

/-! ### 1. Volume-Preserving Equivalence Between `EuclideanSpace ℝ (Fin 2)` and `Pt` -/

/-- Canonical continuous linear equivalence `EuclideanSpace ℝ (Fin 2) ≃L[ℝ] Pt`. -/
noncomputable def toPt : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] Pt :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv

@[simp]
lemma toPt_apply (v : EuclideanSpace ℝ (Fin 2)) : toPt v = (v 0, v 1) := rfl

@[simp]
lemma toPt_symm_apply_zero (p : Pt) : toPt.symm p 0 = p.1 := rfl

@[simp]
lemma toPt_symm_apply_one (p : Pt) : toPt.symm p 1 = p.2 := rfl

lemma inner_toPt_symm (u v : Pt) :
    inner ℝ (toPt.symm u) (toPt.symm v) = dot2 u v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    star_trivial, toPt_symm_apply_zero, toPt_symm_apply_one, dot2]
  ring

lemma norm_toPt_symm_sq (u : Pt) : ‖toPt.symm u‖ ^ 2 = dot2 u u := by
  rw [← real_inner_self_eq_norm_sq, inner_toPt_symm]

private def toPtMeasurableEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ Pt :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma toPtMeasurableEquiv_coe (v : EuclideanSpace ℝ (Fin 2)) :
    toPtMeasurableEquiv v = toPt v := rfl

private lemma toPtMeasurableEquiv_symm_coe (p : Pt) :
    toPtMeasurableEquiv.symm p = toPt.symm p := by
  ext i
  fin_cases i <;> rfl

private lemma volume_preserving_toPtMeasurableEquiv :
    MeasurePreserving toPtMeasurableEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

lemma volume_image_toPt (S : Set (EuclideanSpace ℝ (Fin 2))) :
    MeasureTheory.volume (toPt '' S) = MeasureTheory.volume S := by
  have hImg : toPt '' S = toPtMeasurableEquiv.symm ⁻¹' S := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_preimage, toPtMeasurableEquiv_symm_coe, toPt.symm_apply_apply]
      exact hv
    · intro hp
      refine ⟨toPt.symm p, ?_, toPt.apply_symm_apply p⟩
      rwa [mem_preimage, toPtMeasurableEquiv_symm_coe] at hp
  rw [hImg, ← MeasurableEquiv.map_apply, volume_preserving_toPtMeasurableEquiv.symm.map_eq]

lemma volume_image_toPt_symm (S : Set Pt) :
    MeasureTheory.volume (toPt.symm '' S) = MeasureTheory.volume S := by
  have hImg : toPt.symm '' S = toPtMeasurableEquiv ⁻¹' S := by
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_preimage, toPtMeasurableEquiv_coe, toPt.apply_symm_apply]
      exact hp
    · intro hv
      refine ⟨toPt v, ?_, toPt.symm_apply_apply v⟩
      rwa [mem_preimage, toPtMeasurableEquiv_coe] at hv
  rw [hImg, ← MeasurableEquiv.map_apply, volume_preserving_toPtMeasurableEquiv.map_eq]

lemma convex_image_toPt {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S) :
    Convex ℝ (toPt '' S) :=
  hS.linear_image (toPt : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Pt)

lemma convex_image_toPt_symm {S : Set Pt} (hS : Convex ℝ S) :
    Convex ℝ (toPt.symm '' S) :=
  hS.linear_image (toPt.symm : Pt →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))

lemma convex_image_toPt_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    Convex ℝ (toPt '' S) ↔ Convex ℝ S := by
  refine ⟨fun h => ?_, convex_image_toPt⟩
  have hS : S = toPt.symm '' (toPt '' S) := by
    ext v
    simp
  rw [hS]
  exact convex_image_toPt_symm h

lemma isCompact_image_toPt {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S) :
    IsCompact (toPt '' S) :=
  hS.image toPt.continuous

lemma isCompact_image_toPt_symm {S : Set Pt} (hS : IsCompact S) :
    IsCompact (toPt.symm '' S) :=
  hS.image toPt.symm.continuous

lemma isCompact_image_toPt_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    IsCompact (toPt '' S) ↔ IsCompact S := by
  refine ⟨fun h => ?_, isCompact_image_toPt⟩
  have hS : S = toPt.symm '' (toPt '' S) := by
    ext v
    simp
  rw [hS]
  exact isCompact_image_toPt_symm h

lemma interior_image_toPt (S : Set (EuclideanSpace ℝ (Fin 2))) :
    interior (toPt '' S) = toPt '' interior S :=
  (toPt.toHomeomorph.image_interior S).symm

lemma interior_image_toPt_symm (S : Set Pt) :
    interior (toPt.symm '' S) = toPt.symm '' interior S :=
  (toPt.symm.toHomeomorph.image_interior S).symm

lemma convexHull_image_toPt (S : Set (EuclideanSpace ℝ (Fin 2))) :
    convexHull ℝ (toPt '' S) = toPt '' convexHull ℝ S :=
  ((toPt : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Pt).image_convexHull S).symm

lemma convexHull_image_toPt_symm (S : Set Pt) :
    convexHull ℝ (toPt.symm '' S) = toPt.symm '' convexHull ℝ S :=
  ((toPt.symm : Pt →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).image_convexHull S).symm

/-! ### 2. Basic Properties of `area`, Affine Maps, and `qVal` / `mVal` Invariance -/

lemma area_nonneg (S : Set Pt) : 0 ≤ area S :=
  ENNReal.toReal_nonneg

@[simp]
lemma area_empty : area (∅ : Set Pt) = 0 := by
  simp [area]

lemma volume_ne_top_of_isBounded {S : Set Pt} (hS : Bornology.IsBounded S) :
    MeasureTheory.volume S ≠ ⊤ :=
  hS.measure_lt_top.ne

lemma volume_ne_top_of_isCompact {K : Set Pt} (hK : IsCompact K) :
    MeasureTheory.volume K ≠ ⊤ :=
  hK.measure_lt_top.ne

lemma volume_ne_top_of_body {K : Set Pt} (hK : Body K) :
    MeasureTheory.volume K ≠ ⊤ :=
  volume_ne_top_of_isCompact hK.compact

lemma area_mono {S T : Set Pt} (hST : S ⊆ T) (hT : MeasureTheory.volume T ≠ ⊤) :
    area S ≤ area T :=
  ENNReal.toReal_mono hT (measure_mono hST)

lemma area_mono_of_isBounded {S T : Set Pt} (hST : S ⊆ T) (hT : Bornology.IsBounded T) :
    area S ≤ area T :=
  area_mono hST (volume_ne_top_of_isBounded hT)

lemma area_mono_of_isCompact {S T : Set Pt} (hST : S ⊆ T) (hT : IsCompact T) :
    area S ≤ area T :=
  area_mono hST (volume_ne_top_of_isCompact hT)

lemma area_mono_of_body {S K : Set Pt} (hSK : S ⊆ K) (hK : Body K) :
    area S ≤ area K :=
  area_mono hSK (volume_ne_top_of_body hK)

lemma area_pos_of_nonempty_interior {S : Set Pt}
    (hne : (interior S).Nonempty) (hfin : MeasureTheory.volume S ≠ ⊤) :
    0 < area S := by
  have hpos_int : 0 < MeasureTheory.volume (interior S) :=
    isOpen_interior.measure_pos volume hne
  have hpos : MeasureTheory.volume S ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le hpos_int (measure_mono interior_subset))
  exact ENNReal.toReal_pos hpos hfin

lemma area_pos_of_body {K : Set Pt} (hK : Body K) : 0 < area K :=
  area_pos_of_nonempty_interior hK.nonempty_int (volume_ne_top_of_body hK)

private lemma combo_mem_interior_of_mem_interior {K : Set Pt} (hK : Convex ℝ K)
    {x y : Pt} (hx : x ∈ K) (hy : y ∈ interior K) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) • x + t • y ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy ⊢
  rcases hy with ⟨r, hr, hball⟩
  refine ⟨t * r, mul_pos ht0 hr, fun z hz => ?_⟩
  let y' : Pt := y + t⁻¹ • (z - ((1 - t) • x + t • y))
  have hy' : y' ∈ Metric.ball y r := by
    rw [Metric.mem_ball] at hz ⊢
    have hdist : dist y' y = t⁻¹ * dist z ((1 - t) • x + t • y) := by
      simp only [y', dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos ht0]
    rw [hdist]
    calc
      t⁻¹ * dist z ((1 - t) • x + t • y) < t⁻¹ * (t * r) := by
        exact mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
      _ = r := by field_simp [ne_of_gt ht0]
  have hy'K : y' ∈ K := hball hy'
  have hz_eq : z = (1 - t) • x + t • y' := by
    simp only [y', smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht0), one_smul]
    abel
  rw [hz_eq]
  exact hK hx hy'K (by linarith) (le_of_lt ht0) (by ring)

lemma area_lt_of_ssubset_closed {L K : Set Pt} (hL : IsClosed L) (hK : Body K)
    (hLK : L ⊆ K) (hstrict : ∃ x ∈ K, x ∉ L) : area L < area K := by
  rcases hstrict with ⟨x, hxK, hxL⟩
  rcases hK.nonempty_int with ⟨y, hyInt⟩
  have hopen_c : IsOpen Lᶜ := hL.isOpen_compl
  have hcont : Continuous (fun t : ℝ => (1 - t) • x + t • y) := by fun_prop
  have h0 : (1 - (0 : ℝ)) • x + (0 : ℝ) • y ∈ Lᶜ := by
    simpa using hxL
  have hnhds : { t : ℝ | (1 - t) • x + t • y ∈ Lᶜ } ∈ 𝓝 (0 : ℝ) :=
    (hopen_c.preimage hcont).mem_nhds h0
  rw [Metric.mem_nhds_iff] at hnhds
  rcases hnhds with ⟨ε, hε, hεsub⟩
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht0 : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let p : Pt := (1 - t) • x + t • y
  have hp_notL : p ∉ L := hεsub ht_ball
  have hp_int : p ∈ interior K := combo_mem_interior_of_mem_interior hK.convex hxK hyInt ht0 ht1
  let U : Set Pt := interior K ∩ Lᶜ
  have hU_open : IsOpen U := isOpen_interior.inter hopen_c
  have hU_ne : U.Nonempty := ⟨p, hp_int, hp_notL⟩
  have hU_pos : 0 < MeasureTheory.volume U := hU_open.measure_pos volume hU_ne
  have hU_sub : U ⊆ K := inter_subset_left.trans interior_subset
  have hdisj : Disjoint L U := disjoint_left.mpr fun z hzL hzU => hzU.2 hzL
  have hsub : L ∪ U ⊆ K := union_subset hLK hU_sub
  have hK_fin : MeasureTheory.volume K ≠ ⊤ := volume_ne_top_of_body hK
  have hL_fin : MeasureTheory.volume L ≠ ⊤ :=
    ne_top_of_le_ne_top hK_fin (measure_mono hLK)
  have hU_fin : MeasureTheory.volume U ≠ ⊤ :=
    ne_top_of_le_ne_top hK_fin (measure_mono hU_sub)
  have hsum : MeasureTheory.volume L + MeasureTheory.volume U ≤ MeasureTheory.volume K := by
    rw [← measure_union hdisj hU_open.measurableSet]
    exact measure_mono hsub
  have hreal : area L + area U ≤ area K := by
    have h1 := ENNReal.toReal_mono hK_fin hsum
    rwa [ENNReal.toReal_add hL_fin hU_fin] at h1
  have hU_area_pos : 0 < area U := ENNReal.toReal_pos (ne_of_gt hU_pos) hU_fin
  linarith

lemma area_lt_of_ssubset_body {L K : Set Pt} (hL : Body L) (hK : Body K)
    (hLK : L ⊆ K) (hstrict : ∃ x ∈ K, x ∉ L) : area L < area K :=
  area_lt_of_ssubset_closed hL.compact.isClosed hK hLK hstrict

/-- Linear map on `Pt` associated with a `2 × 2` real matrix `M`. -/
def matLin (M : Matrix (Fin 2) (Fin 2) ℝ) : Pt →ₗ[ℝ] Pt where
  toFun := matMulPt M
  map_add' := matMulPt_add M
  map_smul' := matMulPt_smul M

@[simp]
lemma matLin_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Pt) :
    matLin M v = matMulPt M v := rfl

private noncomputable def ptBasis : Module.Basis (Fin 2) ℝ Pt :=
  (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)

private lemma ptBasis_zero : ptBasis 0 = (1, 0) := by
  simp [ptBasis, LinearEquiv.finTwoArrow]

private lemma ptBasis_one : ptBasis 1 = (0, 1) := by
  simp [ptBasis, LinearEquiv.finTwoArrow]

private lemma ptBasis_repr_apply (p : Pt) :
    ptBasis.repr p 0 = p.1 ∧ ptBasis.repr p 1 = p.2 := by
  simp [ptBasis, LinearEquiv.finTwoArrow]

lemma det_matLin (M : Matrix (Fin 2) (Fin 2) ℝ) : LinearMap.det (matLin M) = M.det := by
  rw [← LinearMap.det_toMatrix ptBasis]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [ptBasis_zero, ptBasis_one, ptBasis_repr_apply, matMulPt]

/-- Affine map `x ↦ b + M x` on `Pt`. -/
def affMap (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt) (x : Pt) : Pt :=
  b + matMulPt M x

/-- Bundled affine map corresponding to `affMap`. -/
def affMapHom (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt) : Pt →ᵃ[ℝ] Pt :=
  (matLin M).toAffineMap + AffineMap.const ℝ Pt b

@[simp]
lemma affMapHom_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (b x : Pt) :
    affMapHom M b x = affMap M b x := by
  simp [affMapHom, affMap, add_comm]

lemma affMap_comp (M N : Matrix (Fin 2) (Fin 2) ℝ) (b c x : Pt) :
    affMap M b (affMap N c x) = affMap (M * N) (b + matMulPt M c) x := by
  simp only [affMap, matMulPt_add, matMulPt_mul, add_assoc]

lemma affMap_one_zero (x : Pt) : affMap 1 0 x = x := by
  simp [affMap, matMulPt_one]

lemma affMap_inv_left {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) (b x : Pt) :
    affMap M⁻¹ (-matMulPt M⁻¹ b) (affMap M b x) = x := by
  rw [affMap_comp, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM), neg_add_cancel,
    affMap_one_zero]

lemma affMap_inv_right {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) (b x : Pt) :
    affMap M b (affMap M⁻¹ (-matMulPt M⁻¹ b) x) = x := by
  rw [affMap_comp, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)]
  have hneg : matMulPt M (-matMulPt M⁻¹ b) = -b := by
    have h := matMulPt_smul M (-1 : ℝ) (matMulPt M⁻¹ b)
    simp only [neg_one_smul] at h
    rw [h, ← matMulPt_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), matMulPt_one]
  rw [hneg, add_neg_cancel, affMap_one_zero]

lemma continuous_matMulPt (M : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (matMulPt M) := by
  unfold matMulPt
  fun_prop

lemma continuous_affMap (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt) : Continuous (affMap M b) :=
  continuous_const.add (continuous_matMulPt M)

lemma affMap_image_convexHull (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt) (S : Set Pt) :
    affMap M b '' convexHull ℝ S = convexHull ℝ (affMap M b '' S) := by
  simpa only [affMapHom_apply] using (affMapHom M b).image_convexHull S

lemma convex_image_affMap (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt) {S : Set Pt}
    (hS : Convex ℝ S) : Convex ℝ (affMap M b '' S) := by
  simpa only [affMapHom_apply] using hS.affine_image (affMapHom M b)

lemma volume_image_matMulPt (M : Matrix (Fin 2) (Fin 2) ℝ) (S : Set Pt) :
    MeasureTheory.volume (matMulPt M '' S) = ENNReal.ofReal |M.det| * MeasureTheory.volume S := by
  change MeasureTheory.volume (matLin M '' S) = _
  rw [Measure.addHaar_image_linearMap, det_matLin]

lemma volume_image_add_left (b : Pt) (S : Set Pt) :
    MeasureTheory.volume ((fun x : Pt => b + x) '' S) = MeasureTheory.volume S := by
  have hEq : (fun x : Pt => b + x) '' S = (fun x : Pt => -b + x) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨-b + x, hx, by simp⟩
  rw [hEq, measure_preimage_add]

lemma volume_image_affMap (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt) (S : Set Pt) :
    MeasureTheory.volume (affMap M b '' S) = ENNReal.ofReal |M.det| * MeasureTheory.volume S := by
  have hcomp : affMap M b '' S = (fun x : Pt => b + x) '' (matMulPt M '' S) := by
    rw [← Set.image_comp]
    rfl
  rw [hcomp, volume_image_add_left, volume_image_matMulPt]

theorem area_affMap (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt) (S : Set Pt) :
    area (affMap M b '' S) = |M.det| * area S := by
  unfold area
  rw [volume_image_affMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

lemma area_translate (b : Pt) (S : Set Pt) :
    area ((fun x : Pt => b + x) '' S) = area S := by
  unfold area
  rw [volume_image_add_left]

lemma area_smul_image (c : ℝ) (S : Set Pt) :
    area ((fun x : Pt => c • x) '' S) = c ^ 2 * area S := by
  have hfun : (fun x : Pt => c • x) = affMap (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 := by
    ext x <;> simp [affMap, matMulPt]
  rw [hfun, area_affMap]
  have hdet : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = c ^ 2 := by simp
  rw [hdet, abs_of_nonneg (sq_nonneg c)]

lemma area_smul_set (c : ℝ) (S : Set Pt) : area (c • S) = c ^ 2 * area S := by
  have hEq : c • S = (fun x : Pt => c • x) '' S := by
    ext x
    simp [Set.mem_smul_set]
  rw [hEq, area_smul_image]

/-- Homeomorphism induced by an invertible affine map `affMap M b`. -/
noncomputable def affMapHomeomorph {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) (b : Pt) :
    Pt ≃ₜ Pt where
  toFun := affMap M b
  invFun := affMap M⁻¹ (-matMulPt M⁻¹ b)
  left_inv := affMap_inv_left hM b
  right_inv := affMap_inv_right hM b
  continuous_toFun := continuous_affMap M b
  continuous_invFun := continuous_affMap M⁻¹ (-matMulPt M⁻¹ b)

lemma Body.image_affMap {K : Set Pt} (hK : Body K)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) (b : Pt) :
    Body (affMap M b '' K) where
  convex := convex_image_affMap M b hK.convex
  compact := hK.compact.image (continuous_affMap M b)
  nonempty_int := by
    rcases hK.nonempty_int with ⟨x, hx⟩
    refine ⟨affMap M b x, ?_⟩
    have hEq : interior (affMap M b '' K) = affMap M b '' interior K :=
      ((affMapHomeomorph hM b).image_interior K).symm
    rw [hEq]
    exact ⟨x, hx, rfl⟩

lemma Body.smul {K : Set Pt} (hK : Body K) {c : ℝ} (hc : c ≠ 0) : Body (c • K) := by
  have hfun : c • K = affMap (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 '' K := by
    ext x
    simp [Set.mem_smul_set, affMap, matMulPt]
  rw [hfun]
  refine hK.image_affMap ?_ 0
  have hdet : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = c ^ 2 := by simp
  rw [hdet]
  exact pow_ne_zero 2 hc

private lemma sInf_mul_image {c : ℝ} (hc : 0 < c) (S : Set ℝ) :
    sInf ((fun x => c * x) '' S) = c * sInf S := by
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddBelow S
    · have hbdd' : BddBelow ((fun x => c * x) '' S) := by
        rcases hbdd with ⟨m, hm⟩
        refine ⟨c * m, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (hm hx) (le_of_lt hc)
      refine le_antisymm ?_ ?_
      · rw [← div_le_iff₀' hc]
        refine le_csInf hne fun x hx => ?_
        rw [div_le_iff₀' hc]
        exact csInf_le hbdd' ⟨x, hx, rfl⟩
      · refine le_csInf (hne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) (le_of_lt hc)
    · have hbdd' : ¬ BddBelow ((fun x => c * x) '' S) := by
        rintro ⟨m, hm⟩
        apply hbdd
        refine ⟨m / c, fun x hx => ?_⟩
        rw [div_le_iff₀ hc]
        have hmx := hm ⟨x, hx, rfl⟩
        linarith
      rw [Real.sInf_of_not_bddBelow hbdd', Real.sInf_of_not_bddBelow hbdd, mul_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma sSup_mul_image {c : ℝ} (hc : 0 ≤ c) (S : Set ℝ) :
    sSup ((fun x => c * x) '' S) = c * sSup S := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · by_cases hne : S.Nonempty
    · have hEq : (fun x : ℝ => (0 : ℝ) * x) '' S = {0} := by
        ext y
        simp only [zero_mul, mem_image, mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => by rcases hne with ⟨x, hx⟩; exact ⟨x, hx, h.symm⟩⟩
      rw [hEq, csSup_singleton, zero_mul]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  · by_cases hne : S.Nonempty
    · by_cases hbdd : BddAbove S
      · have hbdd' : BddAbove ((fun x => c * x) '' S) := by
          rcases hbdd with ⟨m, hm⟩
          refine ⟨c * m, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          exact mul_le_mul_of_nonneg_left (hm hx) (le_of_lt hc_pos)
        refine le_antisymm ?_ ?_
        · refine csSup_le (hne.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) (le_of_lt hc_pos)
        · rw [← le_div_iff₀' hc_pos]
          refine csSup_le hne fun x hx => ?_
          rw [le_div_iff₀' hc_pos]
          exact le_csSup hbdd' ⟨x, hx, rfl⟩
      · have hbdd' : ¬ BddAbove ((fun x => c * x) '' S) := by
          rintro ⟨m, hm⟩
          apply hbdd
          refine ⟨m / c, fun x hx => ?_⟩
          rw [le_div_iff₀ hc_pos]
          have hmx := hm ⟨x, hx, rfl⟩
          linarith
        rw [Real.sSup_of_not_bddAbove hbdd', Real.sSup_of_not_bddAbove hbdd, mul_zero]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp

theorem qVal_affMap {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) (b : Pt) (K : Set Pt) :
    qVal (affMap M b '' K) = |M.det| * qVal K := by
  unfold qVal
  have hset :
      { a : ℝ | ∃ q : Fin 4 → Pt, affMap M b '' K ⊆ convexHull ℝ (Set.range q) ∧
          a = area (convexHull ℝ (Set.range q)) } =
      (fun a => |M.det| * a) ''
      { a : ℝ | ∃ q : Fin 4 → Pt, K ⊆ convexHull ℝ (Set.range q) ∧
          a = area (convexHull ℝ (Set.range q)) } := by
    ext a
    constructor
    · rintro ⟨q', hsub', rfl⟩
      let q : Fin 4 → Pt := fun i => affMap M⁻¹ (-matMulPt M⁻¹ b) (q' i)
      have hq' : Set.range q' = affMap M b '' Set.range q := by
        ext y
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨q i, ⟨i, rfl⟩, affMap_inv_right hM b (q' i)⟩
        · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, (affMap_inv_right hM b (q' i)).symm⟩
      have hhull' : convexHull ℝ (Set.range q') = affMap M b '' convexHull ℝ (Set.range q) := by
        rw [hq', affMap_image_convexHull]
      have hsub : K ⊆ convexHull ℝ (Set.range q) := by
        intro x hx
        have hx' : affMap M b x ∈ convexHull ℝ (Set.range q') := hsub' ⟨x, hx, rfl⟩
        rw [hhull'] at hx'
        rcases hx' with ⟨y, hy, hxy⟩
        have hEq : x = y := by
          have := congr_arg (affMap M⁻¹ (-matMulPt M⁻¹ b)) hxy
          simpa only [affMap_inv_left hM b] using this.symm
        rwa [hEq]
      refine ⟨area (convexHull ℝ (Set.range q)), ⟨q, hsub, rfl⟩, ?_⟩
      rw [hhull', area_affMap]
    · rintro ⟨a₀, ⟨q, hsub, rfl⟩, rfl⟩
      refine ⟨fun i => affMap M b (q i), ?_, ?_⟩
      · have hr : Set.range (fun i => affMap M b (q i)) = affMap M b '' Set.range q := by
          ext y; simp
        rw [hr, ← affMap_image_convexHull]
        exact Set.image_mono hsub
      · have hr : Set.range (fun i => affMap M b (q i)) = affMap M b '' Set.range q := by
          ext y; simp
        rw [hr, ← affMap_image_convexHull, area_affMap]
  rw [hset, sInf_mul_image (abs_pos.mpr hM)]

theorem mVal_affMap (j : ℕ) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) (b : Pt) (K : Set Pt) :
    mVal j (affMap M b '' K) = |M.det| * mVal j K := by
  unfold mVal
  have hset :
      { a : ℝ | ∃ q : Fin j → Pt, (∀ i, q i ∈ affMap M b '' K) ∧
          a = area (convexHull ℝ (Set.range q)) } =
      (fun a => |M.det| * a) ''
      { a : ℝ | ∃ q : Fin j → Pt, (∀ i, q i ∈ K) ∧
          a = area (convexHull ℝ (Set.range q)) } := by
    ext a
    constructor
    · rintro ⟨q', hmem', rfl⟩
      let q : Fin j → Pt := fun i => affMap M⁻¹ (-matMulPt M⁻¹ b) (q' i)
      have hmem : ∀ i, q i ∈ K := by
        intro i
        rcases hmem' i with ⟨x, hx, hxq⟩
        have hEq : q i = x := by
          simp only [q, ← hxq, affMap_inv_left hM b]
        rwa [hEq]
      have hq' : Set.range q' = affMap M b '' Set.range q := by
        ext y
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨q i, ⟨i, rfl⟩, affMap_inv_right hM b (q' i)⟩
        · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, (affMap_inv_right hM b (q' i)).symm⟩
      refine ⟨area (convexHull ℝ (Set.range q)), ⟨q, hmem, rfl⟩, ?_⟩
      rw [hq', ← affMap_image_convexHull, area_affMap]
    · rintro ⟨a₀, ⟨q, hmem, rfl⟩, rfl⟩
      refine ⟨fun i => affMap M b (q i), fun i => ⟨q i, hmem i, rfl⟩, ?_⟩
      have hr : Set.range (fun i => affMap M b (q i)) = affMap M b '' Set.range q := by
        ext y; simp
      rw [hr, ← affMap_image_convexHull, area_affMap]
  rw [hset, sSup_mul_image (abs_nonneg _)]

lemma qVal_smul {c : ℝ} (hc : c ≠ 0) (K : Set Pt) : qVal (c • K) = c ^ 2 * qVal K := by
  have hfun : c • K = affMap (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 '' K := by
    ext x
    simp [Set.mem_smul_set, affMap, matMulPt]
  have hdet : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = c ^ 2 := by simp
  rw [hfun, qVal_affMap (by rw [hdet]; exact pow_ne_zero 2 hc), hdet, abs_of_nonneg (sq_nonneg c)]

lemma mVal_smul (j : ℕ) {c : ℝ} (hc : c ≠ 0) (K : Set Pt) : mVal j (c • K) = c ^ 2 * mVal j K := by
  have hfun : c • K = affMap (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 '' K := by
    ext x
    simp [Set.mem_smul_set, affMap, matMulPt]
  have hdet : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = c ^ 2 := by simp
  rw [hfun, mVal_affMap j (by rw [hdet]; exact pow_ne_zero 2 hc), hdet, abs_of_nonneg (sq_nonneg c)]

/-! ### 3. Triangles, Disjoint-Interior Unions, and Convex Polygon Shoelace Formulas -/

/-- The standard right triangle `{(x, y) : 0 ≤ x, 0 ≤ y, x + y ≤ 1}` of area `1 / 2`. -/
def stdSimplex2 : Set Pt := { p : Pt | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 }

lemma convex_stdSimplex2 : Convex ℝ stdSimplex2 := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩

lemma convexHull_stdSimplex2 :
    convexHull ℝ ({((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} : Set Pt) = stdSimplex2 := by
  refine subset_antisymm ?_ ?_
  · refine convexHull_min ?_ convex_stdSimplex2
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> simp [stdSimplex2]
  · intro p hp
    rcases hp with ⟨hx, hy, hxy⟩
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ ({((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} : Set Pt) :=
      subset_convexHull ℝ _ (by simp)
    have h1 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ ({((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} : Set Pt) :=
      subset_convexHull ℝ _ (by simp)
    have h2 : ((0 : ℝ), (1 : ℝ)) ∈ convexHull ℝ ({((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} : Set Pt) :=
      subset_convexHull ℝ _ (by simp)
    by_cases ht : p.1 + p.2 = 0
    · have hp0 : p = (0, 0) := by
        ext <;> simp <;> linarith
      rwa [hp0]
    · have htpos : 0 < p.1 + p.2 := lt_of_le_of_ne (by linarith) (Ne.symm ht)
      set t : ℝ := p.1 + p.2
      let q : Pt := (p.1 / t) • ((1 : ℝ), (0 : ℝ)) + (p.2 / t) • ((0 : ℝ), (1 : ℝ))
      have hq : q ∈ convexHull ℝ ({((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} : Set Pt) := by
        refine (convex_convexHull ℝ _ ) h1 h2 (div_nonneg hx (le_of_lt htpos))
          (div_nonneg hy (le_of_lt htpos)) ?_
        field_simp [ne_of_gt htpos]
        rfl
      have hp_eq : p = (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • q := by
        ext
        · simp [q]
          field_simp [ne_of_gt htpos]
        · simp [q]
          field_simp [ne_of_gt htpos]
      rw [hp_eq]
      exact (convex_convexHull ℝ _) h0 hq (by linarith) (le_of_lt htpos) (by ring)

lemma volume_line_eq_zero (a u : Pt) (hu : u ≠ 0) :
    MeasureTheory.volume { p : Pt | det2 u (p - a) = 0 } = 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![u.1, 0; u.2, 0]
  have hMdet : M.det = 0 := by simp [M, Matrix.det_fin_two]
  have hsub : { p : Pt | det2 u (p - a) = 0 } ⊆ affMap M a '' Set.univ := by
    intro p hp
    have hu2 : 0 < dot2 u u := by
      unfold dot2
      by_contra hle
      push Not at hle
      have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      exact hu (Prod.ext h1 h2)
    let t : ℝ := dot2 u (p - a) / dot2 u u
    refine ⟨(t, 0), trivial, ?_⟩
    have hdet0 : u.1 * (p.2 - a.2) - u.2 * (p.1 - a.1) = 0 := by
      simpa [det2] using hp
    have hne : u.1 * u.1 + u.2 * u.2 ≠ 0 := ne_of_gt hu2
    have hnum1 : u.1 * (u.1 * (p.1 - a.1) + u.2 * (p.2 - a.2)) =
        (p.1 - a.1) * (u.1 * u.1 + u.2 * u.2) := by
      linear_combination u.2 * hdet0
    have hnum2 : u.2 * (u.1 * (p.1 - a.1) + u.2 * (p.2 - a.2)) =
        (p.2 - a.2) * (u.1 * u.1 + u.2 * u.2) := by
      linear_combination -u.1 * hdet0
    ext
    · simp only [affMap, matMulPt, M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_add, mul_zero, add_zero, t, dot2,
        Prod.fst_sub, Prod.snd_sub]
      rw [← mul_div_assoc, hnum1, mul_div_cancel_right₀ _ hne]
      ring
    · simp only [affMap, matMulPt, M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.snd_add, mul_zero, add_zero, t, dot2,
        Prod.fst_sub, Prod.snd_sub]
      rw [← mul_div_assoc, hnum2, mul_div_cancel_right₀ _ hne]
      ring
  have hvol : MeasureTheory.volume (affMap M a '' Set.univ) = 0 := by
    rw [volume_image_affMap, hMdet]
    simp
  exact measure_mono_null hsub hvol

lemma area_stdSimplex2 : area stdSimplex2 = 1 / 2 := by
  let Q : Set Pt := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let T1 : Set Pt := stdSimplex2
  let T2 : Set Pt := { p : Pt | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 1 ∧ p.2 ≤ 1 ∧ 1 ≤ p.1 + p.2 }
  have hQ_vol : MeasureTheory.volume Q = 1 := by
    change (volume.prod volume) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1
    rw [Measure.prod_prod, Real.volume_Icc]
    simp
  have hT2_eq : T2 = affMap (-1) (1, 1) '' T1 := by
    ext p
    constructor
    · rintro ⟨hp1, hp2, hp1', hp2', hsum⟩
      refine ⟨(1 - p.1, 1 - p.2), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
      ext <;> simp [affMap, matMulPt]
    · rintro ⟨q, ⟨hq1, hq2, hqsum⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [affMap, matMulPt] <;> linarith
  have hT2_vol : MeasureTheory.volume T2 = MeasureTheory.volume T1 := by
    rw [hT2_eq, volume_image_affMap]
    have hdet : (-1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      simp [Matrix.det_fin_two]
    rw [hdet]
    simp
  have hunion : T1 ∪ T2 = Q := by
    ext p
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, _⟩)
      · exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
      · exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
    · rintro ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
      rcases le_total (p.1 + p.2) 1 with hle | hge
      · exact Or.inl ⟨h1, h2, hle⟩
      · exact Or.inr ⟨h1, h2, h1', h2', hge⟩
  have hinter_vol : MeasureTheory.volume (T1 ∩ T2) = 0 := by
    have hsub : T1 ∩ T2 ⊆ { p : Pt | det2 (1, -1) (p - (1, 0)) = 0 } := by
      intro p ⟨⟨_, _, hle⟩, ⟨_, _, _, _, hge⟩⟩
      simp only [mem_ofPred_eq, det2, Prod.fst_sub, Prod.snd_sub]
      linarith
    have hne : ((1 : ℝ), (-1 : ℝ)) ≠ 0 := by
      intro h
      have := congr_arg Prod.fst h
      norm_num at this
    exact measure_mono_null hsub (volume_line_eq_zero (1, 0) (1, -1) hne)
  have hT2_closed : IsClosed T2 := by
    have h1 : IsClosed { p : Pt | 0 ≤ p.1 } := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed { p : Pt | 0 ≤ p.2 } := isClosed_le continuous_const continuous_snd
    have h3 : IsClosed { p : Pt | p.1 ≤ 1 } := isClosed_le continuous_fst continuous_const
    have h4 : IsClosed { p : Pt | p.2 ≤ 1 } := isClosed_le continuous_snd continuous_const
    have h5 : IsClosed { p : Pt | 1 ≤ p.1 + p.2 } :=
      isClosed_le continuous_const (continuous_fst.add continuous_snd)
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hadd := measure_union_add_inter T1 hT2_closed.measurableSet (μ := volume)
  rw [hunion, hQ_vol, hinter_vol, add_zero, hT2_vol] at hadd
  have hT1_fin : MeasureTheory.volume T1 ≠ ⊤ := by
    have hsub : T1 ⊆ Q := by rw [← hunion]; exact subset_union_left
    exact ne_top_of_le_ne_top (by rw [hQ_vol]; simp) (measure_mono hsub)
  have hreal : (1 : ℝ) = area T1 + area T1 := by
    have h1 := congr_arg ENNReal.toReal hadd
    simpa [area, ENNReal.toReal_add hT1_fin hT1_fin] using h1
  linarith

/-- Exact area formula for any triangle `convexHull ℝ {a, b, c}` (including degenerate cases). -/
theorem area_triangle (a b c : Pt) :
    2 * area (convexHull ℝ ({a, b, c} : Set Pt)) = |det2 (b - a) (c - a)| := by
  let u : Pt := b - a
  let v : Pt := c - a
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![u.1, v.1; u.2, v.2]
  have hMdet : M.det = det2 u v := by
    simp [M, Matrix.det_fin_two, det2]
    ring
  have himg : affMap M a '' ({((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} : Set Pt) = {a, b, c} := by
    ext p
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · left; ext <;> simp [affMap, matMulPt, M]
      · right; left; ext <;> simp [affMap, matMulPt, M, u]
      · right; right; ext <;> simp [affMap, matMulPt, M, v]
    · rintro (rfl | rfl | rfl)
      · exact ⟨(0, 0), Or.inl rfl, by ext <;> simp [affMap, matMulPt, M]⟩
      · exact ⟨(1, 0), Or.inr (Or.inl rfl), by ext <;> simp [affMap, matMulPt, M, u]⟩
      · exact ⟨(0, 1), Or.inr (Or.inr rfl), by ext <;> simp [affMap, matMulPt, M, v]⟩
  have hhull : convexHull ℝ ({a, b, c} : Set Pt) = affMap M a '' stdSimplex2 := by
    rw [← himg, ← affMap_image_convexHull, convexHull_stdSimplex2]
  rw [hhull, area_affMap, area_stdSimplex2, hMdet]
  ring

lemma volume_inter_eq_zero_of_disjoint_interior {A B : Set Pt}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hdisj : Disjoint (interior A) (interior B)) :
    MeasureTheory.volume (A ∩ B) = 0 := by
  have hsub : A ∩ B ⊆ frontier A ∪ frontier B := by
    intro x ⟨hxA, hxB⟩
    by_cases hIntA : x ∈ interior A
    · right
      exact ⟨subset_closure hxB, fun hIntB => disjoint_left.mp hdisj hIntA hIntB⟩
    · left
      exact ⟨subset_closure hxA, hIntA⟩
  have hfront : MeasureTheory.volume (frontier A ∪ frontier B) = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      MeasureTheory.volume (frontier A ∪ frontier B)
          ≤ MeasureTheory.volume (frontier A) + MeasureTheory.volume (frontier B) :=
        measure_union_le _ _
      _ = 0 := by simp [hA.addHaar_frontier volume, hB.addHaar_frontier volume]
  exact measure_mono_null hsub hfront

lemma area_union_of_volume_inter_eq_zero {A B : Set Pt}
    (hB_meas : NullMeasurableSet B volume)
    (hA_fin : MeasureTheory.volume A ≠ ⊤) (hB_fin : MeasureTheory.volume B ≠ ⊤)
    (hinter : MeasureTheory.volume (A ∩ B) = 0) :
    area (A ∪ B) = area A + area B := by
  have hEq : MeasureTheory.volume (A ∪ B) = MeasureTheory.volume A + MeasureTheory.volume B := by
    have h := measure_union_add_inter₀' (μ := volume) hB_meas A
    rw [union_comm, inter_comm, hinter, add_zero, add_comm] at h
    exact h
  unfold area
  rw [hEq, ENNReal.toReal_add hA_fin hB_fin]

lemma area_union_of_disjoint_interior {A B : Set Pt}
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hA_fin : MeasureTheory.volume A ≠ ⊤) (hB_fin : MeasureTheory.volume B ≠ ⊤)
    (hdisj : Disjoint (interior A) (interior B)) :
    area (A ∪ B) = area A + area B :=
  area_union_of_volume_inter_eq_zero (hB.nullMeasurableSet volume) hA_fin hB_fin
    (volume_inter_eq_zero_of_disjoint_interior hA hB hdisj)

lemma area_biUnion_of_volume_inter_eq_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (T : ι → Set Pt)
    (hmeas : ∀ i ∈ s, NullMeasurableSet (T i) volume)
    (hfin : ∀ i ∈ s, MeasureTheory.volume (T i) ≠ ⊤)
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → MeasureTheory.volume (T i ∩ T j) = 0) :
    area (⋃ i ∈ s, T i) = ∑ i ∈ s, area (T i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hmeas_t : ∀ i ∈ t, NullMeasurableSet (T i) volume :=
      fun i hi => hmeas i (Finset.mem_insert_of_mem hi)
    have hfin_t : ∀ i ∈ t, MeasureTheory.volume (T i) ≠ ⊤ :=
      fun i hi => hfin i (Finset.mem_insert_of_mem hi)
    have hinter_t : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → MeasureTheory.volume (T i ∩ T j) = 0 :=
      fun i hi j hj hij => hinter i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hfin_union : MeasureTheory.volume (⋃ i ∈ t, T i) ≠ ⊤ := by
      have hle : MeasureTheory.volume (⋃ i ∈ t, T i) ≤ ∑ i ∈ t, MeasureTheory.volume (T i) :=
        measure_biUnion_finset_le t T
      exact ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun i hi => lt_top_iff_ne_top.mpr (hfin_t i hi)).ne hle
    have hinter_a : MeasureTheory.volume ((⋃ i ∈ t, T i) ∩ T a) = 0 := by
      rw [Set.iUnion₂_inter]
      refine le_antisymm ?_ bot_le
      calc
        MeasureTheory.volume (⋃ i ∈ t, T i ∩ T a)
            ≤ ∑ i ∈ t, MeasureTheory.volume (T i ∩ T a) :=
          measure_biUnion_finset_le t (fun i => T i ∩ T a)
        _ = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          exact hinter i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a t)
            (fun h => hat (h ▸ hi))
    have hEq : (⋃ i ∈ insert a t, T i) = (⋃ i ∈ t, T i) ∪ T a := by
      ext x
      simp [or_comm]
    rw [hEq, Finset.sum_insert hat,
      area_union_of_volume_inter_eq_zero (hmeas a (Finset.mem_insert_self a t))
        hfin_union (hfin a (Finset.mem_insert_self a t)) hinter_a,
      ih hmeas_t hfin_t hinter_t, add_comm]

lemma area_biUnion_of_disjoint_interior {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (T : ι → Set Pt)
    (hconv : ∀ i ∈ s, Convex ℝ (T i))
    (hfin : ∀ i ∈ s, MeasureTheory.volume (T i) ≠ ⊤)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (interior (T i)) (interior (T j))) :
    area (⋃ i ∈ s, T i) = ∑ i ∈ s, area (T i) :=
  area_biUnion_of_volume_inter_eq_zero s T
    (fun i hi => (hconv i hi).nullMeasurableSet volume)
    hfin
    (fun i hi j hj hij => volume_inter_eq_zero_of_disjoint_interior
      (hconv i hi) (hconv j hj) (hdisj i hi j hj hij))

lemma mem_convexHull_range_iff {m : ℕ} (V : Fin m → Pt) (p : Pt) :
    p ∈ convexHull ℝ (Set.range V) ↔
      ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • V i = p := by
  constructor
  · intro hp
    let C : Set Pt :=
      { q | ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • V i = q }
    have hC_conv : Convex ℝ C := by
      rintro q1 ⟨w1, hw1_nn, hw1_sum, rfl⟩ q2 ⟨w2, hw2_nn, hw2_sum, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * w1 i + b * w2 i, fun i => by nlinarith [hw1_nn i, hw2_nn i], ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1_sum, hw2_sum]
        linarith
      · simp_rw [add_smul, mul_smul]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
    have hrange : Set.range V ⊆ C := by
      rintro _ ⟨j, rfl⟩
      refine ⟨fun i => if i = j then 1 else 0, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs <;> norm_num
      · simp
      · simp
    exact convexHull_min hrange hC_conv hp
  · rintro ⟨w, hw_nn, hw_sum, rfl⟩
    exact (convex_convexHull ℝ (Set.range V)).sum_mem (fun i _ => hw_nn i) hw_sum
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

lemma plucker_identity_2d (a b c d : Pt) :
    det2 (c - a) (d - a) • b + det2 (b - a) (c - a) • d =
      det2 (c - b) (d - b) • a + det2 (d - b) (a - b) • c := by
  ext <;> simp [det2] <;> ring

lemma det2_quad_diag_sum (a b c d : Pt) :
    det2 (b - a) (c - a) + det2 (c - a) (d - a) =
      det2 (c - b) (d - b) + det2 (d - b) (a - b) := by
  unfold det2; simp; ring

lemma det2_cyclic_rev (a b c : Pt) :
    det2 (c - b) (a - b) = det2 (b - a) (c - a) := by
  unfold det2; simp; ring

lemma det2_triangle_expand (a b c : Pt) :
    det2 (b - a) (c - a) = det2 a b + det2 b c + det2 c a := by
  unfold det2; simp; ring

private lemma volume_convexHull_range_ne_top {m : ℕ} (V : Fin m → Pt) :
    MeasureTheory.volume (convexHull ℝ (Set.range V)) ≠ ⊤ :=
  volume_ne_top_of_isCompact ((Set.finite_range V).isCompact_convexHull (𝕜 := ℝ))

private lemma combo_sub (p q v0 : Pt) {a b : ℝ} (hab : a + b = 1) :
    a • p + b • q - v0 = a • (p - v0) + b • (q - v0) := by
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination v0.1 * hab
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination v0.2 * hab

private lemma shoelace_sum_succ {k : ℕ} (V : Fin (k + 3) → Pt) :
    (∑ i : Fin (k + 3), det2 (V i) (V (i + 1))) =
      (∑ i : Fin (k + 2), det2 (V i.castSucc) (V (i + 1).castSucc)) +
        det2 (V (Fin.last (k + 1)).castSucc - V 0) (V (Fin.last (k + 2)) - V 0) := by
  let V' : Fin (k + 2) → Pt := fun i => V i.castSucc
  have hlast1 : Fin.last (k + 2) + (1 : Fin (k + 3)) = 0 := by
    ext
    simp
  have hlast2 : (Fin.last (k + 1)).castSucc + (1 : Fin (k + 3)) = Fin.last (k + 2) := by
    ext
    simp
  have hlast3 : Fin.last (k + 1) + (1 : Fin (k + 2)) = 0 := by
    ext
    simp
  have h1 :
      ∑ i : Fin (k + 3), det2 (V i) (V (i + 1)) =
        (∑ i : Fin (k + 2), det2 (V i.castSucc) (V (i.castSucc + 1))) +
          det2 (V (Fin.last (k + 2))) (V 0) := by
    rw [Fin.sum_univ_castSucc, hlast1]
  have h2 :
      ∑ i : Fin (k + 2), det2 (V i.castSucc) (V (i.castSucc + 1)) =
        (∑ i : Fin (k + 1), det2 (V i.castSucc.castSucc) (V (i.castSucc.castSucc + 1))) +
          det2 (V (Fin.last (k + 1)).castSucc) (V (Fin.last (k + 2))) := by
    rw [Fin.sum_univ_castSucc, hlast2]
  have h3 :
      ∑ i : Fin (k + 2), det2 (V' i) (V' (i + 1)) =
        (∑ i : Fin (k + 1), det2 (V' i.castSucc) (V' (i.castSucc + 1))) +
          det2 (V (Fin.last (k + 1)).castSucc) (V 0) := by
    rw [Fin.sum_univ_castSucc, hlast3]
    rfl
  have h4 :
      (∑ i : Fin (k + 1), det2 (V i.castSucc.castSucc) (V (i.castSucc.castSucc + 1))) =
        (∑ i : Fin (k + 1), det2 (V' i.castSucc) (V' (i.castSucc + 1))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [V']
    congr 2
    ext
    simp only [Fin.val_castSucc, Fin.val_add, Fin.val_one]
    have hi : i.val < k + 1 := i.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, h4]
  have h5 := det2_triangle_expand (V 0) (V (Fin.last (k + 1)).castSucc) (V (Fin.last (k + 2)))
  have hanti : det2 (V 0) (V (Fin.last (k + 1)).castSucc) =
      -det2 (V (Fin.last (k + 1)).castSucc) (V 0) := det2_antisymm _ _
  linarith

private lemma area_zero_of_all_pairwise_det2_zero {m : ℕ} (hm : 1 ≤ m) (V : Fin m → Pt)
    (hdet : ∀ i j : Fin m, det2 (V i - V ⟨0, by omega⟩) (V j - V ⟨0, by omega⟩) = 0) :
    area (convexHull ℝ (Set.range V)) = 0 := by
  let v0 : Pt := V ⟨0, by omega⟩
  by_cases hall : ∀ i : Fin m, V i - v0 = 0
  · have hsub : Set.range V ⊆ {v0} := by
      rintro _ ⟨i, rfl⟩
      simp [sub_eq_zero.mp (hall i)]
    have hhull : convexHull ℝ (Set.range V) ⊆ {v0} :=
      convexHull_min hsub (convex_singleton v0)
    have hvol : MeasureTheory.volume (convexHull ℝ (Set.range V)) = 0 :=
      measure_mono_null hhull (measure_singleton v0)
    simp [area, hvol]
  · push Not at hall
    rcases hall with ⟨i0, hi0⟩
    let u : Pt := V i0 - v0
    have hline_conv : Convex ℝ { p : Pt | det2 u (p - v0) = 0 } := by
      intro p hp q hq a b _ _ hab
      simp only [mem_ofPred_eq] at hp hq ⊢
      rw [combo_sub p q v0 hab, det2_add_right, det2_smul_right, det2_smul_right, hp, hq]
      ring
    have hsub : Set.range V ⊆ { p : Pt | det2 u (p - v0) = 0 } := by
      rintro _ ⟨j, rfl⟩
      exact hdet i0 j
    have hhull : convexHull ℝ (Set.range V) ⊆ { p : Pt | det2 u (p - v0) = 0 } :=
      convexHull_min hsub hline_conv
    have hvol : MeasureTheory.volume (convexHull ℝ (Set.range V)) = 0 :=
      measure_mono_null hhull (volume_line_eq_zero v0 u hi0)
    simp [area, hvol]

private lemma area_ccw_polygon_aux (k : ℕ) (V : Fin (k + 3) → Pt)
    (hccw : ∀ i j l : Fin (k + 3), i < j → j < l → 0 ≤ det2 (V j - V i) (V l - V i)) :
    2 * area (convexHull ℝ (Set.range V)) = ∑ i : Fin (k + 3), det2 (V i) (V (i + 1)) := by
  induction k with
  | zero =>
    have hrange : Set.range V = {V 0, V 1, V 2} := by
      ext p
      simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rw [hrange, area_triangle]
    have hnn : 0 ≤ det2 (V 1 - V 0) (V 2 - V 0) :=
      hccw 0 1 2 (by change (0 : ℕ) < 1; omega) (by change (1 : ℕ) < 2; omega)
    rw [abs_of_nonneg hnn, det2_triangle_expand, Fin.sum_univ_three]
    rfl
  | succ k ih =>
    let V' : Fin (k + 3) → Pt := fun i => V i.castSucc
    have hccw' : ∀ i j l : Fin (k + 3), i < j → j < l → 0 ≤ det2 (V' j - V' i) (V' l - V' i) :=
      fun i j l hij hjl => hccw i.castSucc j.castSucc l.castSucc
        (Fin.castSucc_lt_castSucc_iff.mpr hij) (Fin.castSucc_lt_castSucc_iff.mpr hjl)
    have hih := ih V' hccw'
    let P' : Set Pt := convexHull ℝ (Set.range V')
    let idx0 : Fin (k + 4) := 0
    let idxLast' : Fin (k + 4) := (Fin.last (k + 2)).castSucc
    let idxLast : Fin (k + 4) := Fin.last (k + 3)
    have h0_lt_last' : idx0 < idxLast' := by
      change (0 : ℕ) < k + 2
      omega
    have hlast'_lt_last : idxLast' < idxLast := by
      change k + 2 < k + 3
      omega
    let D2 : ℝ := det2 (V idxLast' - V idx0) (V idxLast - V idx0)
    have hD2_nn : 0 ≤ D2 := hccw idx0 idxLast' idxLast h0_lt_last' hlast'_lt_last
    have hsum_eq := shoelace_sum_succ (k := k + 1) V
    change (∑ i : Fin (k + 4), det2 (V i) (V (i + 1))) =
      (∑ i : Fin (k + 3), det2 (V' i) (V' (i + 1))) + D2 at hsum_eq
    rw [hsum_eq, ← hih]
    let D1 : Fin (k + 3) → ℝ := fun i => det2 (V i.castSucc - V idx0) (V idxLast' - V idx0)
    let D3 : Fin (k + 3) → ℝ := fun i => det2 (V idxLast' - V i.castSucc) (V idxLast - V i.castSucc)
    let D4 : Fin (k + 3) → ℝ := fun i => det2 (V idxLast - V i.castSucc) (V idx0 - V i.castSucc)
    have hD1_nn : ∀ i : Fin (k + 3), 0 ≤ D1 i := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0; simp [D1, idx0, det2]
      · by_cases hil : i = Fin.last (k + 2)
        · subst hil; simp [D1, idxLast', det2_self]
        · have h1 : idx0 < i.castSucc := by
            change (0 : ℕ) < i.val
            have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            omega
          have h2 : i.castSucc < idxLast' := by
            change i.val < k + 2
            have : i.val ≠ k + 2 := fun h => hil (Fin.ext h)
            have := i.isLt
            omega
          exact hccw idx0 i.castSucc idxLast' h1 h2
    have hD3_nn : ∀ i : Fin (k + 3), 0 ≤ D3 i := by
      intro i
      by_cases hil : i = Fin.last (k + 2)
      · subst hil; simp [D3, idxLast', det2]
      · have h1 : i.castSucc < idxLast' := by
          change i.val < k + 2
          have : i.val ≠ k + 2 := fun h => hil (Fin.ext h)
          have := i.isLt
          omega
        exact hccw i.castSucc idxLast' idxLast h1 hlast'_lt_last
    have hD4_nn : ∀ i : Fin (k + 3), 0 ≤ D4 i := by
      intro i
      change 0 ≤ det2 (V idxLast - V i.castSucc) (V idx0 - V i.castSucc)
      rw [det2_cyclic_rev (V idx0) (V i.castSucc) (V idxLast)]
      by_cases hi0 : i = 0
      · subst hi0; simp [idx0, det2]
      · have h1 : idx0 < i.castSucc := by
          change (0 : ℕ) < i.val
          have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          omega
        have h2 : i.castSucc < idxLast := by
          change i.val < k + 3
          exact i.isLt
        exact hccw idx0 i.castSucc idxLast h1 h2
    rcases eq_or_lt_of_le hD2_nn with hD2_zero | hD2_pos
    · have hD2_0 : D2 = 0 := hD2_zero.symm
      rw [hD2_0, add_zero]
      by_cases hex : ∃ i : Fin (k + 3), 0 < D1 i
      · rcases hex with ⟨i, hi_pos⟩
        have hpl : D2 • V i.castSucc + D1 i • V idxLast =
            D3 i • V idx0 + D4 i • V idxLast' :=
          plucker_identity_2d (V idx0) (V i.castSucc) (V idxLast') (V idxLast)
        have hsumD : D1 i + D2 = D3 i + D4 i :=
          det2_quad_diag_sum (V idx0) (V i.castSucc) (V idxLast') (V idxLast)
        rw [hD2_0, zero_smul, zero_add] at hpl
        rw [hD2_0, add_zero] at hsumD
        have hVn_mem : V idxLast ∈ P' := by
          have h0_mem : V idx0 ∈ P' := subset_convexHull ℝ _ ⟨0, rfl⟩
          have hl_mem : V idxLast' ∈ P' := subset_convexHull ℝ _ ⟨Fin.last (k + 2), rfl⟩
          have hEq : V idxLast = (D3 i / D1 i) • V idx0 + (D4 i / D1 i) • V idxLast' := by
            have h1 := congr_arg (fun z : Pt => (D1 i)⁻¹ • z) hpl
            simp only [smul_smul, smul_add, inv_mul_cancel₀ (ne_of_gt hi_pos), one_smul] at h1
            simpa [div_eq_inv_mul] using h1
          rw [hEq]
          refine (convex_convexHull ℝ _) h0_mem hl_mem
            (div_nonneg (hD3_nn i) (le_of_lt hi_pos))
            (div_nonneg (hD4_nn i) (le_of_lt hi_pos)) ?_
          field_simp [ne_of_gt hi_pos]
          linarith
        have hPeq : convexHull ℝ (Set.range V) = P' := by
          refine subset_antisymm ?_ ?_
          · refine convexHull_min ?_ (convex_convexHull ℝ _)
            rintro _ ⟨j, rfl⟩
            refine Fin.lastCases ?_ ?_ j
            · exact hVn_mem
            · intro j'
              exact subset_convexHull ℝ _ ⟨j', rfl⟩
          · refine convexHull_mono ?_
            rintro _ ⟨j, rfl⟩
            exact ⟨j.castSucc, rfl⟩
        rw [hPeq]
      · push Not at hex
        have hD1_zero : ∀ i : Fin (k + 3), D1 i = 0 :=
          fun i => le_antisymm (hex i) (hD1_nn i)
        by_cases hveq : V idxLast' = V idx0
        · by_cases hpair : ∃ i j : Fin (k + 3), i < j ∧
              0 < det2 (V' i - V idx0) (V' j - V idx0)
          · rcases hpair with ⟨i, j, hij, hpos⟩
            have hdet_n : ∀ r : Fin (k + 3), det2 (V r.castSucc - V idx0) (V idxLast - V idx0) = 0 := by
              intro r
              have hle1 : 0 ≤ det2 (V r.castSucc - V idx0) (V idxLast - V idx0) := by
                have := hD4_nn r
                change 0 ≤ det2 (V idxLast - V r.castSucc) (V idx0 - V r.castSucc) at this
                rwa [det2_cyclic_rev] at this
              have hle2 : det2 (V r.castSucc - V idx0) (V idxLast - V idx0) ≤ 0 := by
                have := hD3_nn r
                change 0 ≤ det2 (V idxLast' - V r.castSucc) (V idxLast - V r.castSucc) at this
                rw [hveq] at this
                have hneg : det2 (V idx0 - V r.castSucc) (V idxLast - V r.castSucc) =
                    -det2 (V r.castSucc - V idx0) (V idxLast - V idx0) := by
                  unfold det2; simp; ring
                linarith
              linarith
            have hVn_eq : V idxLast = V idx0 := by
              have h1 : det2 (V' i - V idx0) (V idxLast - V idx0) = 0 := hdet_n i
              have h2 : det2 (V' j - V idx0) (V idxLast - V idx0) = 0 := hdet_n j
              have h3 : det2 (V' i - V idx0) (V' j - V idx0) * (V idxLast - V idx0).1 = 0 := by
                unfold det2 at h1 h2 ⊢
                simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
                linear_combination ((V' j).1 - (V idx0).1) * h1 - ((V' i).1 - (V idx0).1) * h2
              have h4 : det2 (V' i - V idx0) (V' j - V idx0) * (V idxLast - V idx0).2 = 0 := by
                unfold det2 at h1 h2 ⊢
                simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
                linear_combination ((V' j).2 - (V idx0).2) * h1 - ((V' i).2 - (V idx0).2) * h2
              have hx1 : (V idxLast - V idx0).1 = 0 :=
                (mul_eq_zero.mp h3).resolve_left (ne_of_gt hpos)
              have hx2 : (V idxLast - V idx0).2 = 0 :=
                (mul_eq_zero.mp h4).resolve_left (ne_of_gt hpos)
              exact sub_eq_zero.mp (Prod.ext hx1 hx2)
            have hPeq : convexHull ℝ (Set.range V) = P' := by
              refine subset_antisymm ?_ ?_
              · refine convexHull_min ?_ (convex_convexHull ℝ _)
                rintro _ ⟨r, rfl⟩
                refine Fin.lastCases ?_ ?_ r
                · rw [hVn_eq]
                  exact subset_convexHull ℝ _ ⟨0, rfl⟩
                · intro r'
                  exact subset_convexHull ℝ _ ⟨r', rfl⟩
              · refine convexHull_mono ?_
                rintro _ ⟨r, rfl⟩
                exact ⟨r.castSucc, rfl⟩
            rw [hPeq]
          · push Not at hpair
            have hall_det0 : ∀ r s : Fin (k + 4),
                det2 (V r - V idx0) (V s - V idx0) = 0 := by
              have hdet_n : ∀ r : Fin (k + 3),
                  det2 (V r.castSucc - V idx0) (V idxLast - V idx0) = 0 := by
                intro r
                have hle1 : 0 ≤ det2 (V r.castSucc - V idx0) (V idxLast - V idx0) := by
                  have := hD4_nn r
                  change 0 ≤ det2 (V idxLast - V r.castSucc) (V idx0 - V r.castSucc) at this
                  rwa [det2_cyclic_rev] at this
                have hle2 : det2 (V r.castSucc - V idx0) (V idxLast - V idx0) ≤ 0 := by
                  have := hD3_nn r
                  change 0 ≤ det2 (V idxLast' - V r.castSucc) (V idxLast - V r.castSucc) at this
                  rw [hveq] at this
                  have hneg : det2 (V idx0 - V r.castSucc) (V idxLast - V r.castSucc) =
                      -det2 (V r.castSucc - V idx0) (V idxLast - V idx0) := by
                    unfold det2; simp; ring
                  linarith
                linarith
              have hdet_lt : ∀ i j : Fin (k + 3), i < j →
                  det2 (V' i - V idx0) (V' j - V idx0) = 0 := by
                intro i j hij
                by_cases hi0 : i = 0
                · subst hi0; simp [V', idx0, det2]
                · have h0i : idx0 < i.castSucc := by
                    change (0 : ℕ) < i.val
                    have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
                    omega
                  have hnn := hccw idx0 i.castSucc j.castSucc h0i
                    (Fin.castSucc_lt_castSucc_iff.mpr hij)
                  exact le_antisymm (hpair i j hij) hnn
              have hdet' : ∀ i j : Fin (k + 3), det2 (V' i - V idx0) (V' j - V idx0) = 0 := by
                intro i j
                rcases lt_trichotomy i j with hij | rfl | hji
                · exact hdet_lt i j hij
                · exact det2_self _
                · rw [det2_antisymm, hdet_lt j i hji, neg_zero]
              intro r s
              refine Fin.lastCases ?_ ?_ r
              · refine Fin.lastCases ?_ ?_ s
                · exact det2_self _
                · intro s'
                  rw [det2_antisymm, hdet_n s', neg_zero]
              · intro r'
                refine Fin.lastCases ?_ ?_ s
                · exact hdet_n r'
                · intro s'
                  exact hdet' r' s'
            have harea_full : area (convexHull ℝ (Set.range V)) = 0 :=
              area_zero_of_all_pairwise_det2_zero (by omega) V hall_det0
            have harea_P' : area P' = 0 :=
              area_zero_of_all_pairwise_det2_zero (by omega) V'
                (fun i j => hall_det0 i.castSucc j.castSucc)
            rw [harea_full, harea_P']
        · have hu : V idxLast' - V idx0 ≠ 0 := sub_ne_zero.mpr hveq
          have hline_conv : Convex ℝ { p : Pt | det2 (V idxLast' - V idx0) (p - V idx0) = 0 } := by
            intro p hp q hq a b _ _ hab
            simp only [mem_ofPred_eq] at hp hq ⊢
            rw [combo_sub p q (V idx0) hab, det2_add_right, det2_smul_right, det2_smul_right, hp, hq]
            ring
          have hsub : Set.range V ⊆ { p : Pt | det2 (V idxLast' - V idx0) (p - V idx0) = 0 } := by
            rintro _ ⟨r, rfl⟩
            refine Fin.lastCases ?_ ?_ r
            · exact hD2_0
            · intro r'
              have h1 := hD1_zero r'
              simp only [mem_ofPred_eq]
              rw [det2_antisymm]
              linarith
          have hvol_full : MeasureTheory.volume (convexHull ℝ (Set.range V)) = 0 :=
            measure_mono_null (convexHull_min hsub hline_conv)
              (volume_line_eq_zero (V idx0) (V idxLast' - V idx0) hu)
          have hsub' : P' ⊆ convexHull ℝ (Set.range V) := by
            refine convexHull_mono ?_
            rintro _ ⟨r, rfl⟩
            exact ⟨r.castSucc, rfl⟩
          have hvol_P' : MeasureTheory.volume P' = 0 :=
            measure_mono_null hsub' hvol_full
          change 2 * area (convexHull ℝ (Set.range V)) = 2 * area P'
          simp [area, hvol_full, hvol_P']
    · -- Main case: `0 < D2`. Split `convexHull ℝ (Set.range V)` into `P' ∪ T`.
      let T : Set Pt := convexHull ℝ ({V idx0, V idxLast', V idxLast} : Set Pt)
      have hT_area : 2 * area T = D2 := by
        rw [area_triangle, abs_of_nonneg (le_of_lt hD2_pos)]
      have hU_eq : convexHull ℝ (Set.range V) = P' ∪ T := by
        refine subset_antisymm ?_ ?_
        · intro p hp
          rw [mem_convexHull_range_iff] at hp
          rcases hp with ⟨w, hw_nn, hw_sum, rfl⟩
          let w' : Fin (k + 3) → ℝ := fun i => w i.castSucc
          let wn : ℝ := w idxLast
          have hw_split_sum : (∑ i : Fin (k + 3), w' i) + wn = 1 := by
            simpa [w', wn, idxLast] using (Fin.sum_univ_castSucc w).symm.trans hw_sum
          have hw_split_pt : (∑ i : Fin (k + 4), w i • V i) =
              (∑ i : Fin (k + 3), w' i • V' i) + wn • V idxLast := by
            simpa [w', wn, V', idxLast] using Fin.sum_univ_castSucc (fun i => w i • V i)
          let A : ℝ := ∑ i : Fin (k + 3), w' i * D1 i
          have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hw_nn i.castSucc) (hD1_nn i)
          have hwn_nn : 0 ≤ wn := hw_nn idxLast
          rcases le_total (wn * D2) A with hle | hge
          · left
            by_cases hA0 : A = 0
            · have hwn0 : wn = 0 := by nlinarith
              have hsum' : ∑ i : Fin (k + 3), w' i = 1 := by linarith
              rw [hw_split_pt, hwn0, zero_smul, add_zero]
              exact (mem_convexHull_range_iff V' _).mpr ⟨w', fun i => hw_nn i.castSucc, hsum', rfl⟩
            · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
              let lam : ℝ := (wn * D2) / A
              have hlam_nn : 0 ≤ lam := div_nonneg (mul_nonneg hwn_nn (le_of_lt hD2_pos)) (le_of_lt hA_pos)
              have hlam_le1 : lam ≤ 1 := (div_le_one hA_pos).mpr hle
              let c0 : ℝ := ∑ i : Fin (k + 3), (lam * w' i / D2) * D3 i
              let cl : ℝ := ∑ i : Fin (k + 3), (lam * w' i / D2) * D4 i
              have hc0_nn : 0 ≤ c0 := Finset.sum_nonneg fun i _ =>
                mul_nonneg (div_nonneg (mul_nonneg hlam_nn (hw_nn i.castSucc)) (le_of_lt hD2_pos)) (hD3_nn i)
              have hcl_nn : 0 ≤ cl := Finset.sum_nonneg fun i _ =>
                mul_nonneg (div_nonneg (mul_nonneg hlam_nn (hw_nn i.castSucc)) (le_of_lt hD2_pos)) (hD4_nn i)
              let u : Fin (k + 3) → ℝ := fun i =>
                (1 - lam) * w' i + (if i = 0 then c0 else 0) + (if i = Fin.last (k + 2) then cl else 0)
              have hu_nn : ∀ i, 0 ≤ u i := by
                intro i
                have h1 : 0 ≤ (1 - lam) * w' i := mul_nonneg (by linarith) (hw_nn i.castSucc)
                have h2 : 0 ≤ if i = 0 then c0 else 0 := by split_ifs <;> linarith
                have h3 : 0 ≤ if i = Fin.last (k + 2) then cl else 0 := by split_ifs <;> linarith
                linarith
              have hc0_add_cl : c0 + cl = wn + lam * ∑ i : Fin (k + 3), w' i := by
                have hpl_sum : c0 + cl = ∑ i : Fin (k + 3), (lam * w' i / D2) * (D1 i + D2) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hsumD := det2_quad_diag_sum (V idx0) (V i.castSucc) (V idxLast') (V idxLast)
                  change D1 i + D2 = D3 i + D4 i at hsumD
                  rw [← mul_add, ← hsumD]
                rw [hpl_sum]
                have hsplit : (∑ i : Fin (k + 3), (lam * w' i / D2) * (D1 i + D2)) =
                    (lam / D2) * A + lam * ∑ i : Fin (k + 3), w' i := by
                  simp only [A, Finset.mul_sum]
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  field_simp [ne_of_gt hD2_pos]
                rw [hsplit]
                have hlamA : (lam / D2) * A = wn := by
                  simp only [lam]
                  field_simp [ne_of_gt hA_pos, ne_of_gt hD2_pos]
                linarith
              have hu_sum : ∑ i : Fin (k + 3), u i = 1 := by
                simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
                  Finset.mem_univ, ite_true]
                linarith
              have hpt_eq : (∑ i : Fin (k + 3), u i • V' i) = ∑ i : Fin (k + 4), w i • V i := by
                have hleft : (∑ i : Fin (k + 3), u i • V' i) =
                    (∑ i : Fin (k + 3), ((1 - lam) * w' i) • V' i) + c0 • V idx0 + cl • V idxLast' := by
                  simp only [u, add_smul, Finset.sum_add_distrib]
                  have hs0 : (∑ i : Fin (k + 3), (if i = 0 then c0 else 0) • V' i) = c0 • V idx0 := by
                    simp [V', idx0]
                  have hsl : (∑ i : Fin (k + 3), (if i = Fin.last (k + 2) then cl else 0) • V' i) =
                      cl • V idxLast' := by
                    simp [V', idxLast']
                  rw [hs0, hsl]
                have hpl_comb : c0 • V idx0 + cl • V idxLast' =
                    (∑ i : Fin (k + 3), (lam * w' i) • V' i) + wn • V idxLast := by
                  have h1 : c0 • V idx0 + cl • V idxLast' =
                      ∑ i : Fin (k + 3), (lam * w' i / D2) • (D3 i • V idx0 + D4 i • V idxLast') := by
                    simp only [c0, cl, Finset.sum_smul, smul_add, smul_smul, Finset.sum_add_distrib]
                  rw [h1]
                  have h2 : (∑ i : Fin (k + 3), (lam * w' i / D2) • (D3 i • V idx0 + D4 i • V idxLast')) =
                      ∑ i : Fin (k + 3), ((lam * w' i) • V' i + ((lam * w' i / D2) * D1 i) • V idxLast) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    have hpl : D2 • V' i + D1 i • V idxLast = D3 i • V idx0 + D4 i • V idxLast' :=
                      plucker_identity_2d (V idx0) (V i.castSucc) (V idxLast') (V idxLast)
                    rw [← hpl, smul_add, smul_smul, smul_smul]
                    congr 2
                    field_simp [ne_of_gt hD2_pos]
                  rw [h2, Finset.sum_add_distrib, ← Finset.sum_smul]
                  congr 1
                  have hcoeff : (∑ i : Fin (k + 3), (lam * w' i / D2) * D1 i) = wn := by
                    have h3 : (∑ i : Fin (k + 3), (lam * w' i / D2) * D1 i) = (lam / D2) * A := by
                      simp only [A, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      ring
                    rw [h3]
                    simp only [lam]
                    field_simp [ne_of_gt hA_pos, ne_of_gt hD2_pos]
                  rw [hcoeff]
                rw [hleft, add_assoc, hpl_comb, ← add_assoc, ← Finset.sum_add_distrib, hw_split_pt]
                congr 1
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← add_smul]
                congr 1
                ring
              exact (mem_convexHull_range_iff V' _).mpr ⟨u, hu_nn, hu_sum, hpt_eq⟩
          · right
            let c0 : ℝ := ∑ i : Fin (k + 3), (w' i / D2) * D3 i
            let cl : ℝ := ∑ i : Fin (k + 3), (w' i / D2) * D4 i
            let cn : ℝ := wn - A / D2
            have hc0_nn : 0 ≤ c0 := Finset.sum_nonneg fun i _ =>
              mul_nonneg (div_nonneg (hw_nn i.castSucc) (le_of_lt hD2_pos)) (hD3_nn i)
            have hcl_nn : 0 ≤ cl := Finset.sum_nonneg fun i _ =>
              mul_nonneg (div_nonneg (hw_nn i.castSucc) (le_of_lt hD2_pos)) (hD4_nn i)
            have hcn_nn : 0 ≤ cn := by
              have : A / D2 ≤ wn := (div_le_iff₀ hD2_pos).mpr hge
              linarith
            have hsum_c : c0 + cl + cn = 1 := by
              have hc0l : c0 + cl = (A / D2) + ∑ i : Fin (k + 3), w' i := by
                have h1 : c0 + cl = ∑ i : Fin (k + 3), (w' i / D2) * (D1 i + D2) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hsumD := det2_quad_diag_sum (V idx0) (V i.castSucc) (V idxLast') (V idxLast)
                  change D1 i + D2 = D3 i + D4 i at hsumD
                  rw [← mul_add, ← hsumD]
                rw [h1]
                simp only [A, Finset.sum_div]
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                field_simp [ne_of_gt hD2_pos]
              linarith
            have hpt_T : (∑ i : Fin (k + 4), w i • V i) =
                c0 • V idx0 + cl • V idxLast' + cn • V idxLast := by
              rw [hw_split_pt]
              have h1 : c0 • V idx0 + cl • V idxLast' =
                  (∑ i : Fin (k + 3), w' i • V' i) + (A / D2) • V idxLast := by
                have h2 : c0 • V idx0 + cl • V idxLast' =
                    ∑ i : Fin (k + 3), (w' i / D2) • (D3 i • V idx0 + D4 i • V idxLast') := by
                  simp only [c0, cl, Finset.sum_smul, smul_add, smul_smul, Finset.sum_add_distrib]
                rw [h2]
                have h3 : (∑ i : Fin (k + 3), (w' i / D2) • (D3 i • V idx0 + D4 i • V idxLast')) =
                    ∑ i : Fin (k + 3), (w' i • V' i + ((w' i / D2) * D1 i) • V idxLast) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hpl : D2 • V' i + D1 i • V idxLast = D3 i • V idx0 + D4 i • V idxLast' :=
                    plucker_identity_2d (V idx0) (V i.castSucc) (V idxLast') (V idxLast)
                  rw [← hpl, smul_add, smul_smul, smul_smul]
                  congr 2
                  field_simp [ne_of_gt hD2_pos]
                rw [h3, Finset.sum_add_distrib, ← Finset.sum_smul]
                congr 2
                simp only [A, Finset.sum_div]
                refine Finset.sum_congr rfl fun i _ => ?_
                ring
              rw [h1, add_assoc, ← add_smul]
              congr 2
              ring
            rw [hpt_T]
            have hT_range : ({V idx0, V idxLast', V idxLast} : Set Pt) =
                Set.range ![V idx0, V idxLast', V idxLast] := by
              ext q
              simp only [mem_insert_iff, mem_singleton_iff, mem_range]
              constructor
              · rintro (rfl | rfl | rfl)
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩
              · rintro ⟨j, rfl⟩
                fin_cases j
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
            change c0 • V idx0 + cl • V idxLast' + cn • V idxLast ∈
              convexHull ℝ ({V idx0, V idxLast', V idxLast} : Set Pt)
            rw [hT_range, mem_convexHull_range_iff]
            refine ⟨![c0, cl, cn], ?_, ?_, ?_⟩
            · intro j; fin_cases j <;> assumption
            · simpa [Fin.sum_univ_three] using hsum_c
            · simp [Fin.sum_univ_three, add_assoc]
        · refine union_subset ?_ ?_
          · refine convexHull_mono ?_
            rintro _ ⟨i, rfl⟩
            exact ⟨i.castSucc, rfl⟩
          · refine convexHull_mono ?_
            intro q hq
            simp only [mem_insert_iff, mem_singleton_iff] at hq
            rcases hq with rfl | rfl | rfl
            · exact ⟨idx0, rfl⟩
            · exact ⟨idxLast', rfl⟩
            · exact ⟨idxLast, rfl⟩
      have hu_ne : V idxLast' - V idx0 ≠ 0 := by
        intro h0
        have : D2 = 0 := by simp [D2, h0, det2]
        linarith
      have hP'_side : P' ⊆ { p : Pt | det2 (V idxLast' - V idx0) (p - V idx0) ≤ 0 } := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨i, rfl⟩
          simp only [mem_ofPred_eq]
          have h1 := hD1_nn i
          change 0 ≤ det2 (V i.castSucc - V idx0) (V idxLast' - V idx0) at h1
          rw [det2_antisymm]
          linarith
        · intro p hp q hq a b ha hb hab
          simp only [mem_ofPred_eq] at hp hq ⊢
          rw [combo_sub p q (V idx0) hab, det2_add_right, det2_smul_right, det2_smul_right]
          nlinarith
      have hT_side : T ⊆ { p : Pt | 0 ≤ det2 (V idxLast' - V idx0) (p - V idx0) } := by
        refine convexHull_min ?_ ?_
        · intro q hq
          simp only [mem_insert_iff, mem_singleton_iff] at hq
          simp only [mem_ofPred_eq]
          rcases hq with rfl | rfl | rfl
          · simp [det2]
          · simp [det2_self]
          · exact le_of_lt hD2_pos
        · intro p hp q hq a b ha hb hab
          simp only [mem_ofPred_eq] at hp hq ⊢
          rw [combo_sub p q (V idx0) hab, det2_add_right, det2_smul_right, det2_smul_right]
          nlinarith
      have hinter_vol : MeasureTheory.volume (P' ∩ T) = 0 := by
        have hsub : P' ∩ T ⊆ { p : Pt | det2 (V idxLast' - V idx0) (p - V idx0) = 0 } :=
          fun p ⟨hp1, hp2⟩ => le_antisymm (hP'_side hp1) (hT_side hp2)
        exact measure_mono_null hsub (volume_line_eq_zero (V idx0) (V idxLast' - V idx0) hu_ne)
      have hT_fin : MeasureTheory.volume T ≠ ⊤ := by
        refine volume_ne_top_of_isCompact ?_
        exact (Set.toFinite ({V idx0, V idxLast', V idxLast} : Set Pt)).isCompact_convexHull (𝕜 := ℝ)
      have harea_union := area_union_of_volume_inter_eq_zero
        ((convex_convexHull ℝ _).nullMeasurableSet volume)
        (volume_convexHull_range_ne_top V') hT_fin hinter_vol
      rw [hU_eq, harea_union]
      linarith

/-- Exact shoelace area formula for any counterclockwise convex polygon `V : Fin m → Pt` (`m ≥ 3`). -/
theorem area_ccw_polygon {m : ℕ} [NeZero m] (hm : 3 ≤ m) (V : Fin m → Pt)
    (hccw : ∀ i j k : Fin m, i < j → j < k → 0 ≤ det2 (V j - V i) (V k - V i)) :
    2 * area (convexHull ℝ (Set.range V)) = ∑ i : Fin m, det2 (V i) (V (i + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  convert area_ccw_polygon_aux k V hccw using 1

/-- Inscribed CCW polygon upper bound on the shoelace sum: `∑ det2 (V i) (V (i + 1)) ≤ 2 * area K`. -/
theorem two_area_le_of_inscribed_ccw {K : Set Pt} (hK : Body K) {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (V : Fin m → Pt) (hV : ∀ i : Fin m, V i ∈ K)
    (hccw : ∀ i j k : Fin m, i < j → j < k → 0 ≤ det2 (V j - V i) (V k - V i)) :
    ∑ i : Fin m, det2 (V i) (V (i + 1)) ≤ 2 * area K := by
  rw [← area_ccw_polygon hm V hccw]
  have hsub : convexHull ℝ (Set.range V) ⊆ K := by
    refine convexHull_min ?_ hK.convex
    rintro _ ⟨i, rfl⟩
    exact hV i
  linarith [area_mono_of_body hsub hK]

/-- Inscribed moving-frame polygon shoelace bound. -/
theorem two_area_le_of_movingFrame {K : Set Pt} (hK : Body K) (F : MovingFrame K)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (s : Fin m → ℝ) (hs_mono : Monotone s)
    (hs_span : ∀ i j : Fin m, i ≤ j → s j ≤ s i + 4) :
    ∑ i : Fin m, det2 (F.p (s i)) (F.p (s (i + 1))) ≤ 2 * area K := by
  refine two_area_le_of_inscribed_ccw hK hm (fun i => F.p (s i)) (fun i => F.mem_K (s i)) ?_
  intro i j k hij hjk
  exact F.ccw (s i) (s j) (s k) (hs_mono (le_of_lt hij)) (hs_mono (le_of_lt hjk))
    (hs_span i k (le_of_lt (lt_trans hij hjk)))

/-- Exact shoelace area formula for a counterclockwise convex quadrilateral. -/
theorem area_quad_ccw (a b c d : Pt)
    (habc : 0 ≤ det2 (b - a) (c - a))
    (hacd : 0 ≤ det2 (c - a) (d - a))
    (hbcd : 0 ≤ det2 (c - b) (d - b))
    (hbda : 0 ≤ det2 (d - b) (a - b)) :
    2 * area (convexHull ℝ ({a, b, c, d} : Set Pt)) =
      det2 a b + det2 b c + det2 c d + det2 d a := by
  let V : Fin 4 → Pt := ![a, b, c, d]
  have hrange : Set.range V = {a, b, c, d} := by
    ext p
    simp only [mem_range, mem_insert_iff, mem_singleton_iff, V]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hccw : ∀ i j k : Fin 4, i < j → j < k → 0 ≤ det2 (V j - V i) (V k - V i) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk
    rw [Fin.lt_def] at hij hjk
    dsimp only at hij hjk
    have hcases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact habc
    · change 0 ≤ det2 (b - a) (d - a)
      rwa [← det2_cyclic_rev a b d]
    · exact hacd
    · exact hbcd
  have h := area_ccw_polygon (by norm_num) V hccw
  rw [hrange, Fin.sum_univ_four] at h
  simpa [V, add_assoc] using h

/-- Area of the centrally symmetric parallelogram spanned by `c ± u, c ± v`. -/
theorem area_parallelogram (c u v : Pt) :
    area (convexHull ℝ ({c + u, c + v, c - u, c - v} : Set Pt)) = 2 * |det2 u v| := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![u.1, v.1; u.2, v.2]
  have hMdet : M.det = det2 u v := by
    simp [M, Matrix.det_fin_two, det2]
    ring
  have himg :
      affMap M c '' ({((1 : ℝ), (0 : ℝ)), (0, 1), (-1, 0), (0, -1)} : Set Pt) =
        {c + u, c + v, c - u, c - v} := by
    ext p
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩
      · left; ext <;> simp [affMap, matMulPt, M]
      · right; left; ext <;> simp [affMap, matMulPt, M]
      · right; right; left; ext <;> simp [affMap, matMulPt, M, sub_eq_add_neg]
      · right; right; right; ext <;> simp [affMap, matMulPt, M, sub_eq_add_neg]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(1, 0), Or.inl rfl, by ext <;> simp [affMap, matMulPt, M]⟩
      · exact ⟨(0, 1), Or.inr (Or.inl rfl), by ext <;> simp [affMap, matMulPt, M]⟩
      · exact ⟨(-1, 0), Or.inr (Or.inr (Or.inl rfl)),
          by ext <;> simp [affMap, matMulPt, M, sub_eq_add_neg]⟩
      · exact ⟨(0, -1), Or.inr (Or.inr (Or.inr rfl)),
          by ext <;> simp [affMap, matMulPt, M, sub_eq_add_neg]⟩
  have hbase : area (convexHull ℝ ({((1 : ℝ), (0 : ℝ)), (0, 1), (-1, 0), (0, -1)} : Set Pt)) = 2 := by
    have hq := area_quad_ccw ((1 : ℝ), (0 : ℝ)) (0, 1) (-1, 0) (0, -1)
      (by simp [det2]) (by simp [det2]) (by simp [det2]) (by simp [det2])
    simp only [det2] at hq
    linarith
  rw [← himg, ← affMap_image_convexHull, area_affMap, hbase, hMdet]
  ring

/-! ### 4. Support Function Basics and Hausdorff/Support Stability `(2.1)` -/

lemma continuous_dot2_right (v : Pt) : Continuous (fun x : Pt => dot2 v x) := by
  unfold dot2
  fun_prop

lemma continuous_dot2_left (x : Pt) : Continuous (fun v : Pt => dot2 v x) := by
  unfold dot2
  fun_prop

lemma suppFun_bddAbove {K : Set Pt} (hK : IsCompact K) (v : Pt) :
    BddAbove ((fun x => dot2 v x) '' K) :=
  (hK.image (continuous_dot2_right v)).bddAbove

lemma le_suppFun {K : Set Pt} (hK : IsCompact K) {x : Pt} (hx : x ∈ K) (v : Pt) :
    dot2 v x ≤ suppFun K v :=
  le_csSup (suppFun_bddAbove hK v) ⟨x, hx, rfl⟩

lemma suppFun_le {K : Set Pt} (hne : K.Nonempty) {v : Pt} {c : ℝ}
    (h : ∀ x ∈ K, dot2 v x ≤ c) : suppFun K v ≤ c := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

lemma exists_mem_eq_suppFun {K : Set Pt} (hK : IsCompact K) (hne : K.Nonempty) (v : Pt) :
    ∃ x ∈ K, dot2 v x = suppFun K v := by
  obtain ⟨x, hxK, hxMax⟩ := hK.exists_isMaxOn hne (continuous_dot2_right v).continuousOn
  refine ⟨x, hxK, le_antisymm (le_suppFun hK hxK v) ?_⟩
  exact suppFun_le hne fun y hy => hxMax hy

lemma suppFun_zero {K : Set Pt} (hne : K.Nonempty) : suppFun K 0 = 0 := by
  refine le_antisymm ?_ ?_
  · refine suppFun_le hne fun _ _ => ?_
    simp [dot2]
  · rcases hne with ⟨x, hx⟩
    have hbdd : BddAbove ((fun y : Pt => dot2 0 y) '' K) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, _, rfl⟩
      simp [dot2]
    exact le_trans (by simp [dot2]) (le_csSup hbdd ⟨x, hx, rfl⟩)

lemma suppFun_mono {K L : Set Pt} (hKne : K.Nonempty) (hL : IsCompact L)
    (hKL : K ⊆ L) (v : Pt) : suppFun K v ≤ suppFun L v :=
  suppFun_le hKne fun _ hx => le_suppFun hL (hKL hx) v

lemma suppFun_add_le {K : Set Pt} (hK : IsCompact K) (hne : K.Nonempty) (u v : Pt) :
    suppFun K (u + v) ≤ suppFun K u + suppFun K v := by
  refine suppFun_le hne fun x hx => ?_
  rw [dot2_add_left]
  exact add_le_add (le_suppFun hK hx u) (le_suppFun hK hx v)

lemma suppFun_smul (K : Set Pt) {c : ℝ} (hc : 0 ≤ c) (v : Pt) :
    suppFun K (c • v) = c * suppFun K v := by
  unfold suppFun
  have hEq : (fun x => dot2 (c • v) x) '' K =
      (fun r => c * r) '' ((fun x => dot2 v x) '' K) := by
    ext y
    simp only [mem_image, dot2_smul_left]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨dot2 v x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [hEq, sSup_mul_image hc]

lemma suppFun_smul_set (K : Set Pt) {c : ℝ} (hc : 0 ≤ c) (v : Pt) :
    suppFun (c • K) v = c * suppFun K v := by
  unfold suppFun
  have hEq : (fun x => dot2 v x) '' (c • K) =
      (fun r => c * r) '' ((fun x => dot2 v x) '' K) := by
    ext y
    simp only [mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨dot2 v x, ⟨x, hx, rfl⟩, (dot2_smul_right c v x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨c • x, ⟨x, hx, rfl⟩, dot2_smul_right c v x⟩
  rw [hEq, sSup_mul_image hc]

lemma suppFun_translate {K : Set Pt} (hK : IsCompact K) (hne : K.Nonempty) (b v : Pt) :
    suppFun ((fun x : Pt => b + x) '' K) v = dot2 v b + suppFun K v := by
  refine le_antisymm ?_ ?_
  · refine suppFun_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [dot2_add_right]
    linarith [le_suppFun hK hx v]
  · rcases exists_mem_eq_suppFun hK hne v with ⟨x, hx, hxEq⟩
    rw [← hxEq, ← dot2_add_right]
    exact le_suppFun (hK.image (continuous_const.add continuous_id)) ⟨x, hx, rfl⟩ v

lemma lipschitz_suppFun_bound {K : Set Pt} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : Pt, |suppFun K u - suppFun K v| ≤ C * dist u v := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Pt)
  let R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  refine ⟨2 * R', by linarith, fun u v => ?_⟩
  have hcoord : ∀ x ∈ K, |x.1| ≤ R' ∧ |x.2| ≤ R' := by
    intro x hx
    have hxB : x ∈ Metric.closedBall (0 : Pt) R := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hxB
    have h1 : |x.1| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le x
    have h2 : |x.2| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_snd_le x
    exact ⟨le_trans h1 (le_trans hxB (le_max_left R 0)),
      le_trans h2 (le_trans hxB (le_max_left R 0))⟩
  have hstep : ∀ a b : Pt, suppFun K a - suppFun K b ≤ (2 * R') * dist a b := by
    intro a b
    have hle : suppFun K a ≤ suppFun K b + (2 * R') * dist a b := by
      refine suppFun_le hne fun x hx => ?_
      rcases hcoord x hx with ⟨hx1, hx2⟩
      have hdiff : dot2 a x - dot2 b x = (a.1 - b.1) * x.1 + (a.2 - b.2) * x.2 := by
        unfold dot2; ring
      have hd1 : |a.1 - b.1| ≤ dist a b := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using norm_fst_le (a - b)
      have hd2 : |a.2 - b.2| ≤ dist a b := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using norm_snd_le (a - b)
      have hbound : dot2 a x - dot2 b x ≤ (2 * R') * dist a b := by
        calc
          dot2 a x - dot2 b x = (a.1 - b.1) * x.1 + (a.2 - b.2) * x.2 := hdiff
          _ ≤ |(a.1 - b.1) * x.1| + |(a.2 - b.2) * x.2| := by
            exact add_le_add (le_abs_self _) (le_abs_self _)
          _ = |a.1 - b.1| * |x.1| + |a.2 - b.2| * |x.2| := by rw [abs_mul, abs_mul]
          _ ≤ dist a b * R' + dist a b * R' := by
            exact add_le_add
              (mul_le_mul hd1 hx1 (abs_nonneg _) dist_nonneg)
              (mul_le_mul hd2 hx2 (abs_nonneg _) dist_nonneg)
          _ = (2 * R') * dist a b := by ring
      linarith [le_suppFun hK hx b]
    linarith
  rw [abs_le]
  refine ⟨?_, hstep u v⟩
  have hrev := hstep v u
  rw [dist_comm] at hrev
  linarith

theorem continuous_suppFun {K : Set Pt} (hK : IsCompact K) : Continuous (suppFun K) := by
  by_cases hne : K.Nonempty
  · obtain ⟨C, hC_nn, hLip⟩ := lipschitz_suppFun_bound hK hne
    rw [Metric.continuous_iff]
    intro v ε hε
    refine ⟨ε / (C + 1), div_pos hε (by linarith), fun u hu => ?_⟩
    rw [Real.dist_eq]
    calc
      |suppFun K u - suppFun K v| ≤ C * dist u v := hLip u v
      _ ≤ (C + 1) * dist u v := by nlinarith [dist_nonneg (x := u) (y := v)]
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hu (by linarith)
      _ = ε := by field_simp [show C + 1 ≠ 0 by linarith]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    have hconst : suppFun (∅ : Set Pt) = fun _ => 0 := by
      ext v; simp [suppFun]
    rw [hconst]
    exact continuous_const

/-- Hahn–Banach characterization of a compact convex nonempty set via its support function. -/
theorem mem_iff_forall_dot2_le_suppFun {K : Set Pt}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hne : K.Nonempty) (x : Pt) :
    x ∈ K ↔ ∀ v : Pt, dot2 v x ≤ suppFun K v := by
  constructor
  · intro hx v
    exact le_suppFun hK_comp hx v
  · intro hforall
    by_contra hx
    obtain ⟨f, u, hfK, hfx⟩ := geometric_hahn_banach_closed_point hK_conv hK_comp.isClosed hx
    let v : Pt := (f (1, 0), f (0, 1))
    have hf_eq : ∀ p : Pt, f p = dot2 v p := by
      intro p
      have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hp]
      rw [map_add, map_smul, map_smul]
      simp [v, dot2, smul_eq_mul, mul_comm]
    have hsupp : suppFun K v ≤ u := by
      refine suppFun_le hne fun y hy => ?_
      rw [← hf_eq y]
      exact le_of_lt (hfK y hy)
    have h1 := hforall v
    rw [← hf_eq x] at h1
    linarith

lemma mem_iff_forall_dot2_le_suppFun_of_body {K : Set Pt} (hK : Body K) (x : Pt) :
    x ∈ K ↔ ∀ v : Pt, dot2 v x ≤ suppFun K v :=
  mem_iff_forall_dot2_le_suppFun hK.convex hK.compact
    (hK.nonempty_int.mono interior_subset) x

lemma exists_unitVec_of_dot2_eq_one {v : Pt} (hv : dot2 v v = 1) :
    ∃ a : ℝ, unitVec a = v := by
  let z : ℂ := ⟨v.1, v.2⟩
  have hnorm : ‖z‖ = 1 := by
    have hnsq : Complex.normSq z = 1 := by
      simpa [z, Complex.normSq_apply, dot2] using hv
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  refine ⟨z.arg, ?_⟩
  ext
  · have h := Complex.norm_mul_cos_arg z
    simpa [unitVec, hnorm, z] using h
  · have h := Complex.norm_mul_sin_arg z
    simpa [unitVec, hnorm, z] using h

lemma exists_pos_smul_unitVec {v : Pt} (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ a : ℝ, v = r • unitVec a := by
  have hpos : 0 < dot2 v v := by
    unfold dot2
    by_contra hle
    push Not at hle
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hv (Prod.ext h1 h2)
  let r : ℝ := Real.sqrt (dot2 v v)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  let u : Pt := r⁻¹ • v
  have hu : dot2 u u = 1 := by
    simp only [u, dot2_smul_left, dot2_smul_right]
    have hsq : r ^ 2 = dot2 v v := Real.sq_sqrt (le_of_lt hpos)
    have hrne : r ≠ 0 := ne_of_gt hr
    field_simp [hrne]
    linarith
  obtain ⟨a, ha⟩ := exists_unitVec_of_dot2_eq_one hu
  refine ⟨r, hr, a, ?_⟩
  rw [ha]
  simp only [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]

theorem mem_iff_forall_unitVec_dot2_le_suppFun {K : Set Pt}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hne : K.Nonempty) (x : Pt) :
    x ∈ K ↔ ∀ a : ℝ, dot2 (unitVec a) x ≤ suppFun K (unitVec a) := by
  rw [mem_iff_forall_dot2_le_suppFun hK_conv hK_comp hne x]
  constructor
  · intro h a
    exact h (unitVec a)
  · intro h v
    by_cases hv : v = 0
    · subst hv
      rw [suppFun_zero hne]
      simp [dot2]
    · obtain ⟨r, hr, a, rfl⟩ := exists_pos_smul_unitVec hv
      rw [dot2_smul_left, suppFun_smul K (le_of_lt hr)]
      exact mul_le_mul_of_nonneg_left (h a) (le_of_lt hr)

lemma mem_iff_forall_halfPlane {K : Set Pt}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hne : K.Nonempty) (x : Pt) :
    x ∈ K ↔ ∀ a : ℝ, x ∈ halfPlane K a :=
  mem_iff_forall_unitVec_dot2_le_suppFun hK_conv hK_comp hne x

lemma le_suppFun_of_closedBall_subset {K : Set Pt} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hball : Metric.closedBall (0 : Pt) ρ ⊆ K) {v : Pt} (hv : dot2 v v = 1) :
    ρ ≤ suppFun K v := by
  have hmem : ρ • v ∈ Metric.closedBall (0 : Pt) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hρ]
    have hv1 : |v.1| ≤ 1 := by
      have : v.1 ^ 2 ≤ 1 := by unfold dot2 at hv; nlinarith [sq_nonneg v.2]
      exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
    have hv2 : |v.2| ≤ 1 := by
      have : v.2 ^ 2 ≤ 1 := by unfold dot2 at hv; nlinarith [sq_nonneg v.1]
      exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
    exact max_le (by nlinarith) (by nlinarith)
  have hle := le_suppFun hK (hball hmem) v
  rw [dot2_smul_right, hv, mul_one] at hle
  exact hle

lemma le_suppFun_of_disk_subset {K : Set Pt} (hK : IsCompact K) {ρ : ℝ}
    (hdisk : { x : Pt | dot2 x x ≤ ρ ^ 2 } ⊆ K) {v : Pt} (hv : dot2 v v = 1) :
    ρ ≤ suppFun K v := by
  have hmem : ρ • v ∈ { x : Pt | dot2 x x ≤ ρ ^ 2 } := by
    simp only [mem_ofPred_eq, dot2_smul_left, dot2_smul_right, hv]
    nlinarith
  have hle := le_suppFun hK (hdisk hmem) v
  rw [dot2_smul_right, hv, mul_one] at hle
  exact hle

/-- Inclusion estimate `(2.1)`: if `suppFun K ≥ ρ` and `|suppFun K - suppFun L| ≤ δ` on unit
vectors with `δ < ρ`, then `(1 - δ / ρ) • K ⊆ L` and `L ⊆ (1 + δ / ρ) • K`. -/
theorem smul_subset_of_suppFun_dist_le {K L : Set Pt}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hKne : K.Nonempty)
    (hL_conv : Convex ℝ L) (hL_comp : IsCompact L) (hLne : L.Nonempty)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : δ < ρ)
    (hK_lb : ∀ v : Pt, dot2 v v = 1 → ρ ≤ suppFun K v)
    (hdiff : ∀ v : Pt, dot2 v v = 1 → |suppFun K v - suppFun L v| ≤ δ) :
    (1 - δ / ρ) • K ⊆ L ∧ L ⊆ (1 + δ / ρ) • K := by
  have hδ_nn : 0 ≤ δ := by
    have h1 := hdiff (1, 0) (by simp [dot2])
    exact le_trans (abs_nonneg _) h1
  have hc1_pos : 0 < 1 - δ / ρ := by
    have : δ / ρ < 1 := (div_lt_one hρ).mpr hδ
    linarith
  have hc2_pos : 0 < 1 + δ / ρ := by
    have : 0 ≤ δ / ρ := div_nonneg hδ_nn (le_of_lt hρ)
    linarith
  have hunit_bounds : ∀ v : Pt, dot2 v v = 1 →
      (1 - δ / ρ) * suppFun K v ≤ suppFun L v ∧ suppFun L v ≤ (1 + δ / ρ) * suppFun K v := by
    intro v hv
    have hlb := hK_lb v hv
    have hd := abs_le.mp (hdiff v hv)
    have hscaled : δ ≤ (δ / ρ) * suppFun K v := by
      calc
        δ = (δ / ρ) * ρ := by field_simp [ne_of_gt hρ]
        _ ≤ (δ / ρ) * suppFun K v := mul_le_mul_of_nonneg_left hlb (div_nonneg hδ_nn (le_of_lt hρ))
    constructor <;> linarith
  have hall_bounds : ∀ w : Pt,
      (1 - δ / ρ) * suppFun K w ≤ suppFun L w ∧ suppFun L w ≤ (1 + δ / ρ) * suppFun K w := by
    intro w
    by_cases hw : w = 0
    · subst hw
      simp [suppFun_zero hKne, suppFun_zero hLne]
    · obtain ⟨r, hr, a, rfl⟩ := exists_pos_smul_unitVec hw
      have hu := hunit_bounds (unitVec a) (unitVec_dot_self a)
      rw [suppFun_smul K (le_of_lt hr), suppFun_smul L (le_of_lt hr)]
      constructor
      · nlinarith
      · nlinarith
  constructor
  · rintro _ ⟨y, hyK, rfl⟩
    rw [mem_iff_forall_dot2_le_suppFun hL_conv hL_comp hLne]
    intro w
    rw [dot2_smul_right]
    calc
      (1 - δ / ρ) * dot2 w y ≤ (1 - δ / ρ) * suppFun K w :=
        mul_le_mul_of_nonneg_left (le_suppFun hK_comp hyK w) (le_of_lt hc1_pos)
      _ ≤ suppFun L w := (hall_bounds w).1
  · intro x hxL
    let y : Pt := (1 + δ / ρ)⁻¹ • x
    have hyK : y ∈ K := by
      rw [mem_iff_forall_dot2_le_suppFun hK_conv hK_comp hKne]
      intro w
      simp only [y, dot2_smul_right]
      have h1 : dot2 w x ≤ (1 + δ / ρ) * suppFun K w :=
        le_trans (le_suppFun hL_comp hxL w) (hall_bounds w).2
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hc2_pos))
      simpa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc2_pos)] using h2
    refine ⟨y, hyK, ?_⟩
    simp only [y, smul_smul, mul_inv_cancel₀ (ne_of_gt hc2_pos), one_smul]

/-- Inclusion estimate `(2.1)` using `Metric.closedBall (0 : Pt) ρ ⊆ K`. -/
theorem smul_subset_of_closedBall_suppFun_dist_le {K L : Set Pt}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hL_conv : Convex ℝ L) (hL_comp : IsCompact L) (hLne : L.Nonempty)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : δ < ρ)
    (hball : Metric.closedBall (0 : Pt) ρ ⊆ K)
    (hdiff : ∀ v : Pt, dot2 v v = 1 → |suppFun K v - suppFun L v| ≤ δ) :
    (1 - δ / ρ) • K ⊆ L ∧ L ⊆ (1 + δ / ρ) • K :=
  smul_subset_of_suppFun_dist_le hK_conv hK_comp
    ⟨0, hball (Metric.mem_closedBall_self (le_of_lt hρ))⟩
    hL_conv hL_comp hLne hρ hδ
    (fun _ hv => le_suppFun_of_closedBall_subset hK_comp (le_of_lt hρ) hball hv)
    hdiff

/-- Inclusion estimate `(2.1)` parameterized by angles `unitVec a`. -/
theorem smul_subset_of_closedBall_unitVec_dist_le {K L : Set Pt}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hL_conv : Convex ℝ L) (hL_comp : IsCompact L) (hLne : L.Nonempty)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : δ < ρ)
    (hball : Metric.closedBall (0 : Pt) ρ ⊆ K)
    (hdiff : ∀ a : ℝ, |suppFun K (unitVec a) - suppFun L (unitVec a)| ≤ δ) :
    (1 - δ / ρ) • K ⊆ L ∧ L ⊆ (1 + δ / ρ) • K :=
  smul_subset_of_closedBall_suppFun_dist_le hK_conv hK_comp hL_conv hL_comp hLne hρ hδ hball
    fun v hv => by
      obtain ⟨a, rfl⟩ := exists_unitVec_of_dot2_eq_one hv
      exact hdiff a

/-- Inclusion estimate `(2.1)` using the Euclidean disk `{x : Pt | dot2 x x ≤ ρ ^ 2} ⊆ K`. -/
theorem smul_subset_of_disk_suppFun_dist_le {K L : Set Pt}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hL_conv : Convex ℝ L) (hL_comp : IsCompact L) (hLne : L.Nonempty)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : δ < ρ)
    (hdisk : { x : Pt | dot2 x x ≤ ρ ^ 2 } ⊆ K)
    (hdiff : ∀ v : Pt, dot2 v v = 1 → |suppFun K v - suppFun L v| ≤ δ) :
    (1 - δ / ρ) • K ⊆ L ∧ L ⊆ (1 + δ / ρ) • K :=
  smul_subset_of_suppFun_dist_le hK_conv hK_comp
    ⟨0, hdisk (by simp [dot2, sq_nonneg])⟩
    hL_conv hL_comp hLne hρ hδ
    (fun _ hv => le_suppFun_of_disk_subset hK_comp hdisk hv)
    hdiff

end KuperbergArea

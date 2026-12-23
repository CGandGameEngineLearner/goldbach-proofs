import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartMinkowski
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/- AFPolytopeFormula -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/PolytopeFormula.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality

open Set MeasureTheory
open scoped Pointwise Topology RealInnerProductSpace

variable {m : ℕ}

theorem IsPolytope.add {K L : Body m} (hK : IsPolytope K) (hL : IsPolytope L) :
    IsPolytope (K+L) := by
  obtain ⟨V,hV,hK⟩ := hK
  obtain ⟨W,hW,hL⟩ := hL
  refine ⟨V+W, hV.add hW, ?_⟩
  rw [ConvexBody.coe_add, hK, hL, convexHull_add]

theorem IsPolytope.smul {K : Body m} (hK : IsPolytope K) (t : ℝ) :
    IsPolytope (t • K) := by
  obtain ⟨V,hV,hK⟩ := hK
  refine ⟨t • V, hV.smul_set, ?_⟩
  change t • (K : Set (Space m)) = _
  rw [hK, convexHull_smul]

theorem isExposed_exposedFace (K : Body m) (u : Space m) :
    IsExposed ℝ (K : Set (Space m)) (exposedFace K u) := by
  intro _
  refine ⟨innerSL ℝ u, ?_⟩
  ext x
  change (x ∈ K ∧ (innerSL ℝ u) x = support K (innerSL ℝ u)) ↔
    x ∈ K ∧ ∀ y ∈ K, (innerSL ℝ u) y ≤ (innerSL ℝ u) x
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, fun y hy ↦ he ▸ le_support K _ hy⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, le_antisymm (le_support _ _ hx) ((support_le _ _).mpr he)⟩

theorem exposedFace_eq_convexHull_generators {K : Body m} {V : Set (Space m)}
    (hV : V.Finite) (hK : (K : Set (Space m)) = convexHull ℝ V) (u : Space m) :
    exposedFace K u = convexHull ℝ (V ∩ exposedFace K u) := by
  let F := exposedFace K u
  have he := isExposed_exposedFace K u
  have hf : IsCompact F := he.isCompact K.isCompact
  have hv : Convex ℝ F := he.convex K.convex
  have sub : F.extremePoints ℝ ⊆ V ∩ F := by
    intro x hx
    have h := he.isExtreme.extremePoints_subset_extremePoints hx
    rw [hK] at h
    exact ⟨extremePoints_convexHull_subset h, hx.1⟩
  change F = convexHull ℝ (V ∩ F)
  apply Subset.antisymm
  · conv_lhs => rw [← closure_convexHull_extremePoints hf hv]
    exact closure_minimal (convexHull_mono sub)
      ((hV.subset inter_subset_left).isCompact_convexHull ℝ).isClosed
  · exact convexHull_min inter_subset_right hv

theorem finite_exposedFaces {K : Body m} (hK : IsPolytope K) :
    (Set.range (exposedFace K)).Finite := by
  obtain ⟨V, hV, hK⟩ := hK
  refine (hV.powerset.image (convexHull ℝ)).subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨V ∩ exposedFace K u, inter_subset_left, (exposedFace_eq_convexHull_generators hV hK u).symm⟩

theorem exists_normal_of_mem_frontier {K : Body m} (hI : (interior (K : Set (Space m))).Nonempty)
    {x : Space m} (hx : x ∈ frontier (K : Set (Space m))) :
    ∃ u : Space m, u ≠ 0 ∧ x ∈ exposedFace K u := by
  obtain ⟨f, hf, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point K.convex hx.2 hI
  let u := (InnerProductSpace.toDual ℝ (Space m)).symm f
  have huf (y : Space m) : (innerSL ℝ u) y = f y := by
    simpa only [innerSL_apply_apply, u] using
      (InnerProductSpace.toDual_symm_apply (x := y) (y := f))
  have hne : u ≠ 0 := by
    intro h
    apply hf
    ext y
    rw [← huf, h]
    simp
  have hxK : x ∈ K := K.isCompact.isClosed.closure_subset_iff.mpr Subset.rfl hx.1
  refine ⟨u, hne, hxK, le_antisymm (le_support K (innerSL ℝ u) hxK) ?_⟩
  apply (support_le K _).mpr
  intro y hy
  change (innerSL ℝ u) y ≤ (innerSL ℝ u) x
  simpa only [huf] using hmax y hy

theorem exists_radial_exposedFace {K : Body m} (h₀ : (0 : Space m) ∈ interior (K : Set (Space m)))
    {x : Space m} (hx : x ∈ K) (hx₀ : x ≠ 0) :
    ∃ (u y : Space m) (t : ℝ), u ≠ 0 ∧ y ∈ exposedFace K u ∧
      t ∈ Ioc (0 : ℝ) 1 ∧ x = t • y := by
  let t := gauge (K : Set (Space m)) x
  have hN := mem_interior_iff_mem_nhds.mp h₀
  have ht : 0 < t :=
    (gauge_pos (absorbent_nhds_zero hN) (K.isCompact.isVonNBounded ℝ)).mpr hx₀
  have hfront : t⁻¹ • x ∈ frontier (K : Set (Space m)) := by
    apply (gauge_eq_one_iff_mem_frontier K.convex hN).mp
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr ht.le), smul_eq_mul]
    exact inv_mul_cancel₀ ht.ne'
  obtain ⟨u,hu,hy⟩ := exists_normal_of_mem_frontier ⟨0,h₀⟩ hfront
  exact ⟨u, t⁻¹ • x, t, hu, hy, ⟨ht, gauge_le_one_of_mem hx⟩,
    by simp [smul_smul, ht.ne']⟩

theorem support_pos_of_zero_mem_interior {K : Body m}
    (h₀ : (0 : Space m) ∈ interior (K : Set (Space m))) {u : Space m} (hu : u ≠ 0) :
    0 < h K u := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h₀)
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let a := ε / (2 * ‖u‖)
  have ha : 0 < a := div_pos hε (by positivity)
  have hau : ‖a • u‖ = ε/2 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    dsimp [a]
    field_simp
  have hx : a • u ∈ K := hb (Metric.mem_ball.mpr (by
    rw [dist_zero_right, hau]
    linarith))
  have hsup := le_support K (innerSL ℝ u) hx
  change ⟪u, a • u⟫ ≤ h K u at hsup
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hsup
  exact (mul_pos ha (sq_pos_of_pos hnu)).trans_le hsup

def facePyramid (F : Set (Space m)) : Set (Space m) :=
  (fun q : ℝ × Space m ↦ q.1 • q.2) '' (Icc 0 1 ×ˢ F)

theorem isCompact_facePyramid {F : Set (Space m)} (hF : IsCompact F) :
    IsCompact (facePyramid F) :=
  (isCompact_Icc.prod hF).image (by fun_prop)

private def normalForm (K : Body m) (u : Space m) : Space m →ₗ[ℝ] ℝ :=
  (h K u)⁻¹ • (innerSL ℝ u).toLinearMap

private theorem normalForm_le {K : Body m} {u x : Space m}
    (hu : 0 < h K u) (hx : x ∈ K) : normalForm K u x ≤ 1 := by
  have hx' := le_support K (innerSL ℝ u) hx
  change (innerSL ℝ u) x ≤ h K u at hx'
  change (h K u)⁻¹ * (innerSL ℝ u) x ≤ 1
  simpa [hu.ne'] using mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr hu.le)

private theorem exposedFace_iff_normalForm {K : Body m} {u x : Space m} (hu : 0 < h K u) :
    x ∈ exposedFace K u ↔ x ∈ K ∧ normalForm K u x = 1 := by
  change (x ∈ K ∧ (innerSL ℝ u) x = h K u) ↔
    x ∈ K ∧ (h K u)⁻¹ * (innerSL ℝ u) x = 1
  rw [inv_mul_eq_div, div_eq_one_iff_eq hu.ne']

theorem aeDisjoint_facePyramids {K : Body m} {u v : Space m}
    (hu : 0 < h K u) (hv : 0 < h K v) (hne : exposedFace K u ≠ exposedFace K v) :
    AEDisjoint volume (facePyramid (exposedFace K u)) (facePyramid (exposedFace K v)) := by
  let f := normalForm K u - normalForm K v
  have hf : f ≠ 0 := by
    intro he
    have eqv : normalForm K u = normalForm K v := sub_eq_zero.mp he
    apply hne
    ext x
    rw [exposedFace_iff_normalForm hu, exposedFace_iff_normalForm hv, eqv]
  apply measure_mono_null (t := (LinearMap.ker f : Set (Space m))) _ (Measure.addHaar_submodule
    volume _ (fun h ↦ hf (LinearMap.ker_eq_top.mp h)))
  rintro x ⟨⟨⟨t,a⟩, ⟨ht, ha⟩, htx⟩, ⟨⟨s,b⟩, ⟨hs,hb⟩, hsx⟩⟩
  change t • a = x at htx
  change s • b = x at hsx
  have hua : normalForm K u a = 1 := ((exposedFace_iff_normalForm hu).mp ha).2
  have hvb : normalForm K v b = 1 := ((exposedFace_iff_normalForm hv).mp hb).2
  have hux : normalForm K u x = t := by rw [← htx, map_smul, hua, smul_eq_mul, mul_one]
  have hvx : normalForm K v x = s := by rw [← hsx, map_smul, hvb, smul_eq_mul, mul_one]
  have hts : t ≤ s := by
    rw [← hux, ← hsx, map_smul, smul_eq_mul]
    exact mul_le_of_le_one_right hs.1 (normalForm_le hu hb.1)
  have hst : s ≤ t := by
    rw [← hvx, ← htx, map_smul, smul_eq_mul]
    exact mul_le_of_le_one_right ht.1 (normalForm_le hv ha.1)
  change normalForm K u x - normalForm K v x = 0
  rw [hux, hvx, le_antisymm hts hst, sub_self]

def polytopeFaces (K : Body m) (hK : IsPolytope K) : Finset (Set (Space m)) :=
  ((finite_exposedFaces hK).subset
    (show {F | ∃ u : Space m, u ≠ 0 ∧ F = exposedFace K u} ⊆ range (exposedFace K) from
      fun _ ⟨u, _, hu⟩ ↦ ⟨u,hu.symm⟩)).toFinset

theorem mem_polytopeFaces {K : Body m} {hK : IsPolytope K} {F : Set (Space m)} :
    F ∈ polytopeFaces K hK ↔ ∃ u : Space m, u ≠ 0 ∧ F = exposedFace K u :=
  Set.Finite.mem_toFinset _

theorem polytope_eq_union_facePyramids {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) :
    (K : Set (Space (m+1))) = ⋃ F ∈ polytopeFaces K hK, facePyramid F := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    by_cases hz : x = 0
    · subst x
      obtain ⟨u,hu⟩ := exists_ne (0 : Space (m+1))
      obtain ⟨y,hy⟩ := exposedFace_nonempty K u
      exact ⟨exposedFace K u, mem_polytopeFaces.mpr ⟨u,hu,rfl⟩,
        (0,y), ⟨⟨le_rfl, zero_le_one⟩,hy⟩, zero_smul _ _⟩
    · obtain ⟨u,y,t,hu,hy,ht,he⟩ := exists_radial_exposedFace h₀ hx hz
      exact ⟨exposedFace K u, mem_polytopeFaces.mpr ⟨u,hu,rfl⟩,
        (t,y), ⟨⟨ht.1.le,ht.2⟩,hy⟩,he.symm⟩
  · rintro ⟨F, hF, ⟨t,y⟩, ⟨ht,hy⟩, rfl⟩
    obtain ⟨u,_,rfl⟩ := mem_polytopeFaces.mp hF
    simpa using K.convex (interior_subset h₀) hy.1 (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)

theorem bodyVolume_eq_sum_facePyramids {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) :
    bodyVolume K = ∑ F ∈ polytopeFaces K hK, volume.real (facePyramid F) := by
  have hc (F) (hF : F ∈ polytopeFaces K hK) : IsCompact (facePyramid F) := by
    obtain ⟨u, _, rfl⟩ := mem_polytopeFaces.mp hF
    exact isCompact_facePyramid ((isExposed_exposedFace K u).isCompact K.isCompact)
  unfold bodyVolume
  rw [polytope_eq_union_facePyramids hK h₀]
  apply measureReal_biUnion_finset₀
  · intro F hF G hG hne
    obtain ⟨u,hu,rfl⟩ := mem_polytopeFaces.mp hF
    obtain ⟨v,hv,rfl⟩ := mem_polytopeFaces.mp hG
    exact aeDisjoint_facePyramids (support_pos_of_zero_mem_interior h₀ hu)
      (support_pos_of_zero_mem_interior h₀ hv) hne
  · exact fun F hF ↦ (hc F hF).measurableSet.nullMeasurableSet
  · exact fun F hF ↦ (hc F hF).measure_lt_top.ne

def normalPyramid (H : ℝ) (B : Set (Space m)) : Set (ℝ × Space m) :=
  {q | q.1 ∈ Icc 0 H ∧ q.2 ∈ (q.1 / H) • B}

theorem isCompact_normalPyramid {B : Set (Space m)} (hB : IsCompact B) (H : ℝ) :
    IsCompact (normalPyramid H B) := by
  let p := fun q : ℝ × Space m ↦ (q.1, (q.1 / H) • q.2)
  have he : normalPyramid H B = p '' (Icc 0 H ×ˢ B) := by
    ext q
    constructor
    · rintro ⟨ht, b, hb, he⟩
      exact ⟨(q.1, b), ⟨ht, hb⟩, Prod.ext rfl he⟩
    · rintro ⟨⟨t,b⟩, ⟨ht,hb⟩, rfl⟩
      exact ⟨ht,b,hb,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod hB).image (by dsimp [p]; fun_prop)

theorem normalPyramid_eq_convexHull {H : ℝ} (hH : 0 < H) {B : Set (Space m)}
    (hv : Convex ℝ B) (hne : B.Nonempty) :
    normalPyramid H B = convexHull ℝ (insert (0 : ℝ × Space m) ({H} ×ˢ B)) := by
  rw [convexHull_insert ((singleton_nonempty H).prod hne),
    ((convex_singleton H).prod hv).convexHull_eq]
  ext q
  rw [mem_convexJoin]
  constructor
  · rintro ⟨ht, b, hb, he⟩
    refine ⟨0, rfl, (H, b), ⟨rfl, hb⟩, 1 - q.1/H, q.1/H,
      sub_nonneg.mpr ((div_le_one hH).mpr ht.2), div_nonneg ht.1 hH.le, by ring, ?_⟩
    rw [smul_zero, zero_add]
    exact Prod.ext (div_mul_cancel₀ _ hH.ne') he
  · rintro ⟨_, rfl, ⟨t,b⟩, ⟨ht,hb⟩, a, c, ha, hc, hac, rfl⟩
    have ht' : t = H := ht
    subst t
    simp only [smul_zero, zero_add]
    change c * H ∈ Icc 0 H ∧ _ ∈ (c * H / H) • B
    rw [mul_div_cancel_right₀ _ hH.ne']
    exact ⟨⟨mul_nonneg hc hH.le, by nlinarith⟩, b, hb, rfl⟩

theorem volume_normalPyramid {H : ℝ} (hH : 0 < H) {B : Set (Space m)} (hB : IsCompact B) :
    volume.real (normalPyramid H B) = H * volume.real B / (m + 1 : ℝ) := by
  classical
  let T := normalPyramid H B
  have hc : IsCompact T := isCompact_normalPyramid hB H
  have hi : Integrable (T.indicator (1 : ℝ × Space m → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hc.measurableSet]
    exact integrableOn_const hc.measure_lt_top.ne
  have per (t : ℝ) :
      (∫ x : Space m, T.indicator (1 : ℝ × Space m → ℝ) (t,x)) =
        (Icc 0 H).indicator (fun r : ℝ ↦ (r/H)^m * volume.real B) t := by
    by_cases ht : t ∈ Icc 0 H
    · rw [indicator_of_mem ht]
      have he : (fun x : Space m ↦ T.indicator (1 : ℝ × Space m → ℝ) (t,x)) =
          ((t/H) • B).indicator (1 : Space m → ℝ) := by
        ext x
        simp [T, normalPyramid, indicator, ht.1, ht.2]
      rw [he, integral_indicator_one (hB.smul (t/H)).measurableSet, measureReal_def,
        Measure.addHaar_smul_of_nonneg _ (div_nonneg ht.1 hH.le),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (div_nonneg ht.1 hH.le) _)]
      simp [measureReal_def, finrank_euclideanSpace]
    · have hn : ¬ (0 ≤ t ∧ t ≤ H) := ht
      simp [T, normalPyramid, indicator, hn]
  change volume.real T = _
  rw [← integral_indicator_one hc.measurableSet, Measure.volume_eq_prod,
    integral_prod _ hi]
  simp_rw [per]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hH.le, intervalIntegral.integral_mul_const]
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, pow_succ]
  field_simp [hH.ne']

private def rotateNormal (u : Sphere (m+1)) : Space (m+1) ≃ₗᵢ[ℝ] Space (m+1) :=
  Submodule.reflection (ℝ ∙ (u.val - EuclideanSpace.single 0 (1 : ℝ)))ᗮ

private theorem rotateNormal_self (u : Sphere (m+1)) :
    rotateNormal u u.val = EuclideanSpace.single 0 (1 : ℝ) := by
  apply Submodule.reflection_sub
  simp

private def normalCoordinates (u : Sphere (m+1)) : Space (m+1) →ₗ[ℝ] (ℝ × Space m) where
  toFun x := ((rotateNormal u x) 0, WithLp.toLp 2 (fun j ↦ (rotateNormal u x) ((0 : Fin (m+1)).succAbove j)))
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

private theorem normalCoordinates_fst (u : Sphere (m+1)) (x : Space (m+1)) :
    (normalCoordinates u x).1 = ⟪u.val,x⟫ := by
  rw [← (rotateNormal u).inner_map_map u.val x, rotateNormal_self, EuclideanSpace.inner_single_left]
  simp [normalCoordinates]

private theorem normalCoordinates_volume (u : Sphere (m+1)) (T : Set (Space (m+1))) :
    volume (normalCoordinates u '' T) = volume T := by
  let e₁ := (rotateNormal u).toHomeomorph.toMeasurableEquiv
  let e₂ := (MeasurableEquiv.toLp 2 (Fin (m+1) → ℝ)).symm
  let e₃ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) 0
  let e₄ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))
  let e := ((e₁.trans e₂).trans e₃).trans e₄
  have hp₄ : MeasurePreserving e₄ volume volume := by
    exact (MeasurePreserving.id (μ := (volume : Measure ℝ))).prod (PiLp.volume_preserving_toLp (Fin m))
  have hp : MeasurePreserving e volume volume :=
    hp₄.comp ((volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).comp
      ((PiLp.volume_preserving_ofLp (Fin (m+1))).comp (rotateNormal u).measurePreserving))
  change volume (e '' T) = _
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact hp.symm.measure_preimage_equiv T

def exposedFaceArea (K : Body (m+1)) (u : Sphere (m+1)) : ℝ :=
  volume.real ((fun x ↦ (normalCoordinates u x).2) '' exposedFace K u)

private def tangentCoordinates (u : Sphere (m+1)) : Space (m+1) →ₗ[ℝ] Space m :=
  (LinearMap.snd ℝ ℝ (Space m)).comp (normalCoordinates u)

def projectedFace (K : Body (m+1)) (u : Sphere (m+1)) : Body m :=
  let F := exposedFace K u.val
  let A := tangentCoordinates u
  let he := isExposed_exposedFace K u.val
  ⟨A '' F, (he.convex K.convex).linear_image A,
    (he.isCompact K.isCompact).image A.continuous_of_finiteDimensional,
    (exposedFace_nonempty K u.val).image _⟩

theorem projectedFace_isPolytope {K : Body (m+1)} (hK : IsPolytope K) (u : Sphere (m+1)) :
    IsPolytope (projectedFace K u) := by
  obtain ⟨V,hV,hK⟩ := hK
  refine ⟨tangentCoordinates u '' (V ∩ exposedFace K u.val),
    (hV.subset inter_subset_left).image _, ?_⟩
  change tangentCoordinates u '' exposedFace K u.val = _
  conv_lhs => rw [exposedFace_eq_convexHull_generators hV hK u.val]
  exact (tangentCoordinates u).image_convexHull _

theorem exposedFace_add (K L : Body m) (u : Space m) :
    exposedFace (K+L) u = exposedFace K u + exposedFace L u := by
  ext x
  constructor
  · rintro ⟨⟨a,ha,b,hb,rfl⟩, he⟩
    rw [inner_add_right, h_add] at he
    have hak : ⟪u,a⟫ ≤ h K u := le_support K (innerSL ℝ u) ha
    have hbl : ⟪u,b⟫ ≤ h L u := le_support L (innerSL ℝ u) hb
    exact ⟨a,⟨ha,by linarith⟩,b,⟨hb,by linarith⟩,rfl⟩
  · rintro ⟨a,⟨ha,he⟩,b,⟨hb,hf⟩,rfl⟩
    exact ⟨⟨a,ha,b,hb,rfl⟩, by rw [inner_add_right, he, hf, h_add]⟩

private theorem add_mem_exposedFace_iff {K L : Body m} {x y : Space m}
    (hx : x ∈ K) (hy : y ∈ L) (u : Space m) :
    x+y ∈ exposedFace (K+L) u ↔ x ∈ exposedFace K u ∧ y ∈ exposedFace L u := by
  constructor
  · intro hxy
    have he := hxy.2
    rw [inner_add_right, h_add] at he
    have hk : ⟪u,x⟫ ≤ h K u := le_support K (innerSL ℝ u) hx
    have hl : ⟪u,y⟫ ≤ h L u := le_support L (innerSL ℝ u) hy
    exact ⟨⟨hx,by linarith⟩,⟨hy,by linarith⟩⟩
  · rintro ⟨hku,hlu⟩
    rw [exposedFace_add]
    exact Set.add_mem_add hku hlu

theorem faceNormalCone_add (K L : Body m) (u : Space m) :
    faceNormalCone (K+L) u = faceNormalCone K u ∩ faceNormalCone L u := by
  ext v
  change (exposedFace (K+L) u ⊆ exposedFace (K+L) v) ↔
    (exposedFace K u ⊆ exposedFace K v) ∧ (exposedFace L u ⊆ exposedFace L v)
  constructor
  · intro hsum
    obtain ⟨a,ha⟩ := exposedFace_nonempty K u
    obtain ⟨b,hb⟩ := exposedFace_nonempty L u
    constructor
    · intro x hx
      exact ((add_mem_exposedFace_iff hx.1 hb.1 v).mp
        (hsum ((add_mem_exposedFace_iff hx.1 hb.1 u).mpr ⟨hx,hb⟩))).1
    · intro y hy
      exact ((add_mem_exposedFace_iff ha.1 hy.1 v).mp
        (hsum ((add_mem_exposedFace_iff ha.1 hy.1 u).mpr ⟨ha,hy⟩))).2
  · rintro ⟨hK,hL⟩
    rw [exposedFace_add, exposedFace_add]
    exact Set.add_subset_add hK hL

theorem exposedFace_smul_body (K : Body m) (u : Space m) {c : ℝ} (hc : 0 < c) :
    exposedFace (c • K) u = c • exposedFace K u := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,he⟩
    rw [h_smul hc.le, real_inner_smul_right, mul_right_inj' hc.ne'] at he
    exact ⟨y,⟨hy,he⟩,rfl⟩
  · rintro ⟨y,⟨hy,he⟩,rfl⟩
    exact ⟨Set.smul_mem_smul_set hy, by rw [h_smul hc.le, real_inner_smul_right, he]⟩

theorem projectedFace_add (K L : Body (m+1)) (u : Sphere (m+1)) :
    projectedFace (K+L) u = projectedFace K u + projectedFace L u := by
  apply SetLike.coe_injective
  change tangentCoordinates u '' exposedFace (K+L) u.val =
    tangentCoordinates u '' exposedFace K u.val + tangentCoordinates u '' exposedFace L u.val
  rw [exposedFace_add, Set.image_add]

theorem projectedFace_smul (K : Body (m+1)) (u : Sphere (m+1)) {c : ℝ} (hc : 0 < c) :
    projectedFace (c • K) u = c • projectedFace K u := by
  apply SetLike.coe_injective
  change tangentCoordinates u '' exposedFace (c • K) u.val = c • (tangentCoordinates u '' exposedFace K u.val)
  rw [exposedFace_smul_body K u.val hc]
  ext x
  constructor
  · rintro ⟨_, ⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_, ⟨y,hy,rfl⟩, (map_smul _ _ _).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨c • y, smul_mem_smul_set hy, map_smul _ _ _⟩

private theorem exposedFace_add_eq_iff (K L : Body m) (u v : Space m) :
    exposedFace (K+L) u = exposedFace (K+L) v ↔
      exposedFace K u = exposedFace K v ∧ exposedFace L u = exposedFace L v := by
  have inc (a b : Space m) :
      exposedFace (K+L) a ⊆ exposedFace (K+L) b ↔
        (exposedFace K a ⊆ exposedFace K b) ∧ (exposedFace L a ⊆ exposedFace L b) :=
    Set.ext_iff.mp (faceNormalCone_add K L a) b
  constructor
  · intro he
    obtain ⟨ha,hb⟩ := (inc u v).mp he.subset
    obtain ⟨ha',hb'⟩ := (inc v u).mp he.symm.subset
    exact ⟨ha.antisymm ha', hb.antisymm hb'⟩
  · rintro ⟨hK,hL⟩
    rw [exposedFace_add, exposedFace_add, hK, hL]

theorem exposedFace_pencil_eq_iff (K L : Body m) (u v : Space m) {t : ℝ} (ht : 0 < t) :
    exposedFace (K+t • L) u = exposedFace (K+t • L) v ↔
      exposedFace (K+L) u = exposedFace (K+L) v := by
  rw [exposedFace_add_eq_iff, exposedFace_add_eq_iff, exposedFace_smul_body L u ht,
    exposedFace_smul_body L v ht]
  congr! 1
  constructor
  · intro he
    have hs := congrArg (fun S : Set (Space m) ↦ t⁻¹ • S) he
    simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hs
  · exact congrArg (fun S : Set (Space m) ↦ t • S)

theorem projectedFace_volume (K : Body (m+1)) (u : Sphere (m+1)) :
    bodyVolume (projectedFace K u) = exposedFaceArea K u := rfl

theorem exposedFaceArea_eq_zero_of_finrank_lt (K : Body (m+1)) (u : Sphere (m+1))
    (hd : Module.finrank ℝ (affineSpan ℝ (exposedFace K u.val)).direction < m) :
    exposedFaceArea K u = 0 := by
  let L := tangentCoordinates u
  let S := affineSpan ℝ (exposedFace K u.val)
  let T := S.map L.toAffineMap
  have hne : T ≠ ⊤ := by
    intro he
    have hdim : Module.finrank ℝ T.direction ≤ Module.finrank ℝ S.direction := by
      change Module.finrank ℝ (S.map L.toAffineMap).direction ≤ _
      rw [AffineSubspace.map_direction]
      exact Submodule.finrank_map_le _ _
    rw [he, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace] at hdim
    exact (not_le_of_gt (show Module.finrank ℝ S.direction < m from hd))
      (by simpa only [Fintype.card_fin] using hdim)
  have hsub : L '' exposedFace K u.val ⊆ (T : Set (Space m)) :=
    image_mono (subset_affineSpan ℝ _)
  change (volume (L '' exposedFace K u.val)).toReal = 0
  rw [measure_mono_null hsub (Measure.addHaar_affineSubspace volume T hne), ENNReal.toReal_zero]

theorem volume_facePyramid_eq_support_mul_area (K : Body (m+1)) (u : Sphere (m+1))
    (hu : 0 < h K u.val) :
    volume.real (facePyramid (exposedFace K u.val)) =
      h K u.val * exposedFaceArea K u / (m+1 : ℝ) := by
  let H := h K u.val
  let F := exposedFace K u.val
  let A := normalCoordinates u
  let B := (fun x ↦ (A x).2) '' F
  have hc : IsCompact B := ((isExposed_exposedFace K u.val).isCompact K.isCompact).image
    (continuous_snd.comp A.continuous_of_finiteDimensional)
  have hxF (x) (hx : x ∈ F) : (A x).1 = H := (normalCoordinates_fst _ x).trans hx.2
  have he : A '' (facePyramid F) = normalPyramid H B := by
    ext q
    constructor
    · rintro ⟨_, ⟨⟨t,x⟩, ⟨ht,hx⟩, rfl⟩, rfl⟩
      change (A (t • x)).1 ∈ Icc 0 H ∧ (A (t • x)).2 ∈ ((A (t • x)).1 / H) • B
      rw [map_smul]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hxF x hx]
      exact ⟨⟨mul_nonneg ht.1 hu.le, mul_le_of_le_one_left hu.le ht.2⟩, (A x).2, ⟨x,hx,rfl⟩,
        congrArg (fun r : ℝ ↦ r • (A x).2) (mul_div_cancel_right₀ t hu.ne')⟩
    · rintro ⟨ht, _, ⟨x,hx,rfl⟩, he⟩
      have ht' : q.1/H ∈ Icc 0 1 := ⟨div_nonneg ht.1 hu.le, (div_le_one hu).mpr ht.2⟩
      refine ⟨(q.1/H) • x, ⟨(q.1/H,x),⟨ht',hx⟩,rfl⟩, ?_⟩
      rw [map_smul]
      apply Prod.ext
      · change (q.1/H) * (A x).1 = q.1
        rw [hxF x hx, div_mul_cancel₀ _ hu.ne']
      · exact he
  change (volume (facePyramid F)).toReal = H * volume.real B / _
  rw [← normalCoordinates_volume u (facePyramid F), show normalCoordinates u '' facePyramid F =
    normalPyramid H B from he]
  exact volume_normalPyramid hu hc

theorem h_smul_normal (K : Body m) (u : Space m) {c : ℝ} (hc : 0 ≤ c) :
    h K (c • u) = c * h K u := by
  apply le_antisymm
  · apply (support_le K (innerSL ℝ (c • u))).mpr
    intro y hy
    change ⟪c • u,y⟫ ≤ c * h K u
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ u) hy) hc
  · obtain ⟨x, hx, hmax⟩ := support_attained K (innerSL ℝ u)
    have hs := le_support K (innerSL ℝ (c • u)) hx
    change ⟪c • u,x⟫ ≤ h K (c • u) at hs
    change ⟪u,x⟫ = h K u at hmax
    rwa [real_inner_smul_left, hmax] at hs

theorem exists_unitNormal_of_mem_polytopeFaces {K : Body m} {hK : IsPolytope K}
    {F : Set (Space m)} (hF : F ∈ polytopeFaces K hK) :
    ∃ u : Sphere m, F = exposedFace K u.val := by
  obtain ⟨u,hu,rfl⟩ := mem_polytopeFaces.mp hF
  have hnu := norm_pos_iff.mpr hu
  let c := ‖u‖⁻¹
  have hc : 0 < c := inv_pos.mpr hnu
  have hh : ‖c • u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hnu.ne']
  refine ⟨⟨c • u, mem_sphere_zero_iff_norm.mpr hh⟩, ?_⟩
  ext x
  change (x ∈ K ∧ ⟪u,x⟫ = h K u) ↔ (x ∈ K ∧ ⟪c • u,x⟫ = h K (c • u))
  rw [h_smul_normal K u hc.le, real_inner_smul_left, mul_right_inj' hc.ne']

theorem polytope_eq_iInter_face_halfspaces {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1))))
    (u : (F : polytopeFaces K hK) → Sphere (m+1))
    (hu : ∀ F, F.val = exposedFace K (u F).val) :
    (K : Set (Space (m+1))) = ⋂ F, {x | ⟪(u F).val,x⟫ ≤ h K (u F).val} := by
  ext x
  rw [mem_iInter]
  constructor
  · exact fun hx F ↦ le_support K (innerSL ℝ (u F).val) hx
  intro htests
  by_contra hx
  let t := gauge (K : Set (Space (m+1))) x
  have hn := mem_interior_iff_mem_nhds.mp h₀
  have ht : 1 < t := by
    apply lt_of_not_ge
    intro hle
    apply hx
    exact K.isCompact.isClosed.closure_subset_iff.mpr Subset.rfl
      ((gauge_le_one_iff_mem_closure K.convex hn).mp hle)
  have ht₀ := zero_lt_one.trans ht
  let y := t⁻¹ • x
  have hfront : y ∈ frontier (K : Set (Space (m+1))) := by
    apply (gauge_eq_one_iff_mem_frontier K.convex hn).mp
    rw [show y = t⁻¹ • x from rfl, gauge_smul_of_nonneg (inv_nonneg.mpr ht₀.le), smul_eq_mul]
    exact inv_mul_cancel₀ ht₀.ne'
  obtain ⟨v,hv,hy⟩ := exists_normal_of_mem_frontier ⟨0,h₀⟩ hfront
  let F : polytopeFaces K hK := ⟨exposedFace K v, mem_polytopeFaces.mpr ⟨v,hv,rfl⟩⟩
  have hyF : y ∈ exposedFace K (u F).val := by
    rw [← hu F]
    exact hy
  have hp : 0 < h K (u F).val := by
    apply support_pos_of_zero_mem_interior h₀
    exact fun h ↦ zero_ne_one (by simpa only [h, norm_zero] using mem_sphere_zero_iff_norm.mp (u F).property)
  have htest : ⟪(u F).val,x⟫ ≤ h K (u F).val := htests F
  have hxy : t • y = x := by simp [y, smul_smul, ht₀.ne']
  rw [← hxy, real_inner_smul_right, hyF.2] at htest
  nlinarith [mul_pos (sub_pos.mpr ht) hp]

theorem facet_pyramid_formula {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) :
    ∃ u : (F : polytopeFaces K hK) → Sphere (m+1),
      (∀ F, F.val = exposedFace K (u F).val) ∧
      (m+1 : ℝ) * bodyVolume K = ∑ F, h K (u F).val * exposedFaceArea K (u F) := by
  classical
  choose u hu using fun F : polytopeFaces K hK ↦ exists_unitNormal_of_mem_polytopeFaces F.property
  refine ⟨u,hu,?_⟩
  rw [bodyVolume_eq_sum_facePyramids hK h₀, ← Finset.sum_coe_sort, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  have hn : (u F).val ≠ 0 := by
    intro he
    have hh := mem_sphere_zero_iff_norm.mp (u F).property
    rw [he, norm_zero] at hh
    exact zero_ne_one hh
  rw [hu F, volume_facePyramid_eq_support_mul_area K (u F) (support_pos_of_zero_mem_interior h₀ hn)]
  field_simp

theorem exists_facet_measure_diagonal {K : Body (m+1)} (hK : IsPolytope K)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) :
    ∃ (μ : FiniteMeasure (Sphere (m+1))) (u : (F : polytopeFaces K hK) → Sphere (m+1)),
      (∀ F, F.val = exposedFace K (u F).val) ∧
      (∀ P : Body (m+1), ∫ v, sphereSupport P v ∂μ =
        ∑ F, h P (u F).val * bodyVolume (projectedFace K (u F))) ∧
      ∫ v, sphereSupport K v ∂μ = (m+1 : ℝ) * mixedVolume (fun _ ↦ K) := by
  classical
  obtain ⟨u,hu,hvol⟩ := facet_pyramid_formula hK h₀
  let w (F : polytopeFaces K hK) : NNReal :=
    ⟨exposedFaceArea K (u F), ENNReal.toReal_nonneg⟩
  let atom (F : polytopeFaces K hK) : FiniteMeasure (Sphere (m+1)) :=
    w F • ⟨Measure.dirac (u F), inferInstance⟩
  let μ := ∑ F, atom F
  have hint (P : Body (m+1)) (F : polytopeFaces K hK) :
      Integrable (sphereSupport P) (atom F : Measure (Sphere (m+1))) := by
    change Integrable _ ((w F) • Measure.dirac (u F))
    exact (integrable_dirac (by simp)).smul_measure_nnreal
  have hsum (P : Body (m+1)) : ∫ v, sphereSupport P v ∂μ =
      ∑ F, h P (u F).val * bodyVolume (projectedFace K (u F)) := by
    rw [show (μ : Measure (Sphere (m+1))) =
        ∑ F : polytopeFaces K hK, (atom F : Measure (Sphere (m+1))) from
        FiniteMeasure.toMeasure_sum (s := Finset.univ) (ν := atom),
      integral_finsetSum_measure (fun i _ ↦ hint P i)]
    apply Finset.sum_congr rfl
    intro F _
    change (∫ v, sphereSupport P v ∂((w F) • Measure.dirac (u F))) = _
    rw [integral_smul_nnreal_measure, integral_dirac, projectedFace_volume, mul_comm]
    rfl
  exact ⟨μ,u,hu,hsum, by
    rw [hsum K, mixedVolume_self, hvol]
    simp only [projectedFace_volume]⟩

theorem facet_pencil_formula {K L : Body (m+1)} (hK : IsPolytope K) (hL : IsPolytope L)
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1)))) (hL₀ : 0 ∈ L) :
    ∃ u : (F : polytopeFaces (K+L) (hK.add hL)) → Sphere (m+1),
      (∀ F, F.val = exposedFace (K+L) (u F).val) ∧
      ∀ t : ℝ, 0 < t →
        ((K+t • L : Body (m+1)) : Set (Space (m+1))) =
          (⋂ F, {x | ⟪(u F).val,x⟫ ≤ h K (u F).val + t * h L (u F).val}) ∧
        (m+1 : ℝ) * bodyVolume (K+t • L) =
          ∑ F, (h K (u F).val + t * h L (u F).val) *
            bodyVolume (projectedFace K (u F) + t • projectedFace L (u F)) := by
  classical
  let faces := polytopeFaces (K+L) (hK.add hL)
  choose u hu using fun F : faces ↦ exists_unitNormal_of_mem_polytopeFaces F.property
  refine ⟨u, hu, ?_⟩
  intro t ht
  let Q := K+t • L
  have hQ : IsPolytope Q := hK.add (hL.smul t)
  have h₀Q : (0 : Space (m+1)) ∈ interior (Q : Set (Space (m+1))) := by
    apply interior_mono (t := (Q : Set (Space (m+1)))) (s := (K : Set (Space (m+1)))) _ h₀
    intro x hx
    exact ⟨x,hx,t • (0 : Space (m+1)),smul_mem_smul_set hL₀,by simp⟩
  have hnu (F : faces) : (u F).val ≠ 0 := by
    intro he
    have hh := mem_sphere_zero_iff_norm.mp (u F).property
    simp only [he,norm_zero,zero_ne_one] at hh
  let f (F : faces) : polytopeFaces Q hQ :=
    ⟨exposedFace Q (u F).val, mem_polytopeFaces.mpr ⟨_,hnu F,rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro F G he
      apply Subtype.ext
      rw [hu F, hu G]
      exact (exposedFace_pencil_eq_iff K L _ _ ht).mp (congrArg Subtype.val he)
    · intro G
      obtain ⟨v,hv,hG⟩ := mem_polytopeFaces.mp G.property
      let F : faces := ⟨exposedFace (K+L) v, mem_polytopeFaces.mpr ⟨v,hv,rfl⟩⟩
      refine ⟨F, Subtype.ext ?_⟩
      rw [hG]
      exact (exposedFace_pencil_eq_iff K L _ _ ht).mpr (hu F).symm
  let e := Equiv.ofBijective f hbij
  constructor
  · let v (G : polytopeFaces Q hQ) := u (e.symm G)
    have hv (G : polytopeFaces Q hQ) : G.val = exposedFace Q (v G).val := by
      exact congrArg Subtype.val (e.apply_symm_apply G).symm
    rw [polytope_eq_iInter_face_halfspaces hQ h₀Q v hv]
    ext x
    simp only [mem_iInter, mem_setOf_eq]
    constructor
    · intro h F
      simpa only [v, Equiv.symm_apply_apply, Q, h_add, h_smul ht.le] using h (e F)
    · intro h G
      simpa only [v,Q,h_add,h_smul ht.le] using h (e.symm G)
  rw [bodyVolume_eq_sum_facePyramids hQ h₀Q, ← Finset.sum_coe_sort,
    ← e.sum_comp (fun F ↦ volume.real (facePyramid F.val)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  change (m+1 : ℝ) * volume.real (facePyramid (exposedFace Q (u F).val)) = _
  rw [volume_facePyramid_eq_support_mul_area Q (u F) (support_pos_of_zero_mem_interior h₀Q (hnu F)),
    ← projectedFace_volume, show Q = K+t • L from rfl, h_add, h_smul ht.le, projectedFace_add,
    projectedFace_smul L _ ht]
  field_simp

def sweptFace (K L : Body (m+1)) (u : Sphere (m+1)) (s t : ℝ) : Set (Space (m+1)) :=
  {x | ∃ r ∈ Icc s t, x ∈ exposedFace (K+r • L) u.val}

theorem isCompact_sweptFace (K L : Body (m+1)) (u : Sphere (m+1)) {s t : ℝ} (hs : 0 < s) :
    IsCompact (sweptFace K L u s t) := by
  let p := fun q : ℝ × Space (m+1) × Space (m+1) ↦ q.2.1 + q.1 • q.2.2
  have he : sweptFace K L u s t =
      p '' (Icc s t ×ˢ (exposedFace K u.val ×ˢ exposedFace L u.val)) := by
    ext x
    constructor
    · rintro ⟨r,hr,hx⟩
      rw [exposedFace_add, exposedFace_smul_body L _ (hs.trans_le hr.1)] at hx
      obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := hx
      exact ⟨(r,a,b),⟨hr,ha,hb⟩,rfl⟩
    · rintro ⟨⟨r,a,b⟩,⟨hr,ha,hb⟩,rfl⟩
      refine ⟨r,hr,?_⟩
      rw [exposedFace_add, exposedFace_smul_body L _ (hs.trans_le hr.1)]
      exact Set.add_mem_add ha (Set.smul_mem_smul_set hb)
  rw [he]
  exact (isCompact_Icc.prod (((isExposed_exposedFace K u.val).isCompact K.isCompact).prod
    ((isExposed_exposedFace L u.val).isCompact L.isCompact))).image (by dsimp [p]; fun_prop)

private theorem real_volume_prod_sections {T : Set (ℝ × Space m)} (hc : IsCompact T) :
    volume.real T = ∫ y : ℝ, volume.real ((fun x : Space m ↦ (y,x)) ⁻¹' T) := by
  have hi : Integrable (T.indicator (1 : ℝ × Space m → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hc.measurableSet]
    exact integrableOn_const hc.measure_lt_top.ne
  rw [← integral_indicator_one hc.measurableSet, Measure.volume_eq_prod, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with y
  exact integral_indicator_one (hc.measurableSet.preimage (by fun_prop : Measurable (fun x : Space m ↦ (y,x))))

theorem volume_sweptFace (K L : Body (m+1)) (u : Sphere (m+1)) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hg : 0 < h L u.val) :
    volume.real (sweptFace K L u s t) =
      h L u.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • L) u) := by
  classical
  let H := h K u.val
  let g := h L u.val
  let A := normalCoordinates u
  let T := A '' sweptFace K L u s t
  let κ := fun y : ℝ ↦ (y-H)/g
  let J := Icc (H+s*g) (H+t*g)
  let f := fun r : ℝ ↦ bodyVolume (projectedFace (K+r • L) u)
  have hg' : 0 < g := hg
  have hcard (r : ℝ) : κ (H+r*g) = r := by simp [κ, hg'.ne']
  have coord (r : ℝ) (hr : 0 < r) (x : Space (m+1)) (hx : x ∈ exposedFace (K+r • L) u.val) :
      (A x).1 = H + r*g := by
    rw [show (A x).1 = ⟪u.val,x⟫ from normalCoordinates_fst _ _, hx.2, h_add, h_smul hr.le]
  have belongs (r : ℝ) (hr : r ∈ Icc s t) : H+r*g ∈ J :=
    ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right hr.1 hg'.le), add_le_add le_rfl (mul_le_mul_of_nonneg_right hr.2 hg'.le)⟩
  have slices (y : ℝ) : volume.real ((fun x : Space m ↦ (y,x)) ⁻¹' T) = J.indicator (f ∘ κ) y := by
    by_cases hy : y ∈ J
    · rw [indicator_of_mem hy]
      have hr : κ y ∈ Icc s t := ⟨(le_div_iff₀ hg').mpr (by linarith [hy.1]),
        (div_le_iff₀ hg').mpr (by linarith [hy.2])⟩
      change volume.real _ = volume.real ((fun x ↦ (A x).2) '' exposedFace (K+κ y • L) u.val)
      congr 1
      ext x
      constructor
      · rintro ⟨q,⟨r,hr',hq⟩,hqx⟩
        have hyr : H+r*g = y := (coord r (hs.trans_le hr'.1) q hq).symm.trans (congrArg Prod.fst hqx)
        have he : κ y = r := hyr ▸ hcard r
        exact ⟨q, he.symm ▸ hq, congrArg Prod.snd hqx⟩
      · rintro ⟨q,hq,he⟩
        refine ⟨q,⟨κ y,hr,hq⟩,Prod.ext ?_ he⟩
        rw [coord _ (hs.trans_le hr.1) q hq]
        dsimp [κ]
        field_simp [hg'.ne']
        ring
    · rw [indicator_of_notMem hy]
      have hempty : ((fun x : Space m ↦ (y,x)) ⁻¹' T) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨q,⟨r,hr,hq⟩,hqx⟩
        have he : H+r*g = y := (coord r (hs.trans_le hr.1) q hq).symm.trans (congrArg Prod.fst hqx)
        exact hy (he ▸ belongs r hr)
      simp [hempty]
  change (volume (sweptFace K L u s t)).toReal = _
  rw [← normalCoordinates_volume u (sweptFace K L u s t)]
  change volume.real T = _
  rw [real_volume_prod_sections ((isCompact_sweptFace K L u hs).image A.continuous_of_finiteDimensional)]
  change (∫ y : ℝ, volume.real ((fun x : Space m ↦ (y,x)) ⁻¹' T)) = _
  rw [show (∫ y : ℝ, volume.real ((fun x : Space m ↦ (y,x)) ⁻¹' T)) =
    ∫ y, J.indicator (f ∘ κ) y from integral_congr_ae (.of_forall slices)]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (add_le_add (le_refl H) (mul_le_mul_of_nonneg_right hst hg'.le))]
  change (∫ y in (H+s*g)..(H+t*g), f ((y-H)/g)) = g * ∫ r in s..t, f r
  rw [intervalIntegral.integral_comp_sub_right (fun y ↦ f (y/g)) H,
    intervalIntegral.integral_comp_div f hg'.ne']
  simp [hg'.ne', smul_eq_mul]

private def arrival (K L : Body (m+1)) (u : Sphere (m+1)) (x : Space (m+1)) :=
  normalForm L u.val x - h K u.val / h L u.val

private theorem arrival_le_iff {K L : Body (m+1)} {u : Sphere (m+1)} (hg : 0 < h L u.val)
    (x : Space (m+1)) (r : ℝ) :
    arrival K L u x ≤ r ↔ ⟪u.val,x⟫ ≤ h K u.val + r * h L u.val := by
  change (h L u.val)⁻¹ * ⟪u.val,x⟫ - h K u.val / h L u.val ≤ r ↔ _
  rw [inv_mul_eq_div, ← sub_div, div_le_iff₀ hg]
  constructor <;> intro hh <;> linarith

private theorem arrival_eq_iff {K L : Body (m+1)} {u : Sphere (m+1)} (hg : 0 < h L u.val)
    (x : Space (m+1)) (r : ℝ) :
    arrival K L u x = r ↔ ⟪u.val,x⟫ = h K u.val + r * h L u.val := by
  change (h L u.val)⁻¹ * ⟪u.val,x⟫ - h K u.val / h L u.val = r ↔ _
  rw [inv_mul_eq_div, ← sub_div, div_eq_iff hg.ne']
  constructor <;> intro hh <;> linarith

private theorem arrival_le_of_mem {K L : Body (m+1)} {u : Sphere (m+1)} (hg : 0 < h L u.val)
    {x : Space (m+1)} {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ K+r • L) : arrival K L u x ≤ r := by
  apply (arrival_le_iff hg x r).mpr
  simpa only [h_add, h_smul hr] using
    (show ⟪u.val,x⟫ ≤ h (K+r • L) u.val from le_support _ (innerSL ℝ u.val) hx)

private theorem arrival_eq_of_mem_face {K L : Body (m+1)} {u : Sphere (m+1)} (hg : 0 < h L u.val)
    {x : Space (m+1)} {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ exposedFace (K+r • L) u.val) :
    arrival K L u x = r := (arrival_eq_iff hg x r).mpr (by simpa only [h_add, h_smul hr] using hx.2)

private theorem volume_level_linear (f : Space m →ₗ[ℝ] ℝ) (a : ℝ) (hex : ∃ y, f y ≠ a) :
    volume {x | f x = a} = 0 := by
  let T : AffineSubspace ℝ (Space m) :=
    { carrier := {x | f x = a}
      smul_vsub_vadd_mem' := by
        intro c x y z hx hy hz
        change f (c • (x-y) + z) = a
        change f x = a at hx
        change f y = a at hy
        change f z = a at hz
        simp [hx,hy,hz] }
  apply Measure.addHaar_affineSubspace volume T
  intro htop
  obtain ⟨y,hy⟩ := hex
  apply hy
  change y ∈ T
  rw [htop]
  exact Set.mem_univ y

theorem aeDisjoint_sweptFaces (K L : Body (m+1)) {u v : Sphere (m+1)}
    {s t : ℝ} (hs : 0 < s) (hu : 0 < h L u.val) (hv : 0 < h L v.val)
    (hne : exposedFace (K+L) u.val ≠ exposedFace (K+L) v.val) :
    AEDisjoint volume (sweptFace K L u s t) (sweptFace K L v s t) := by
  let f := normalForm L u.val - normalForm L v.val
  let c := h K u.val / h L u.val - h K v.val / h L v.val
  have hlevel (x : Space (m+1)) : f x = c ↔ arrival K L u x = arrival K L v x := by
    simp only [f,c,arrival,LinearMap.sub_apply]
    constructor <;> intro he <;> linarith
  have hp : ∃ x, f x ≠ c := by
    by_contra! hall
    apply hne
    ext x
    change (_ ∧ _ = _) ↔ (_ ∧ _ = _)
    simp only [h_add]
    have eu := arrival_eq_iff (K := K) hu x 1
    have ev := arrival_eq_iff (K := K) hv x 1
    simp only [one_mul] at eu ev
    rw [← eu, ← ev, (hlevel x).mp (hall x)]
  apply measure_mono_null (t := {x | f x = c}) _ (volume_level_linear f c hp)
  rintro x ⟨⟨r,hr,hrx⟩,⟨q,hq,hqx⟩⟩
  apply (hlevel x).mpr
  have eu := arrival_eq_of_mem_face hu (hs.trans_le hr.1).le hrx
  have ev := arrival_eq_of_mem_face hv (hs.trans_le hq.1).le hqx
  exact le_antisymm ((arrival_le_of_mem hu (hs.trans_le hq.1).le hqx.1).trans_eq ev.symm)
    ((arrival_le_of_mem hv (hs.trans_le hr.1).le hrx.1).trans_eq eu.symm)

theorem facet_pencil_volume_increment {K L : Body (m+1)} (hK : IsPolytope K) (hL : IsPolytope L)
    (hK₀ : (0 : Space (m+1)) ∈ interior (K : Set (Space (m+1))))
    (hL₀ : (0 : Space (m+1)) ∈ interior (L : Set (Space (m+1)))) :
    ∃ u : (F : polytopeFaces (K+L) (hK.add hL)) → Sphere (m+1),
      (∀ F, F.val = exposedFace (K+L) (u F).val) ∧
      ∀ s t : ℝ, 0 < s → s ≤ t →
        bodyVolume (K+t • L) - bodyVolume (K+s • L) =
          ∑ F, h L (u F).val * ∫ r in s..t, bodyVolume (projectedFace (K+r • L) (u F)) := by
  classical
  let faces := polytopeFaces (K+L) (hK.add hL)
  obtain ⟨u,hu,hpencil⟩ := facet_pencil_formula hK hL hK₀ (interior_subset hL₀)
  refine ⟨u,hu,?_⟩
  intro s t hs hst
  let Q (r : ℝ) := K+r • L
  let A (i : faces) := sweptFace K L (u i) s t
  have hi (i : faces) : (u i).val ≠ 0 := by
    intro he
    have hn := mem_sphere_zero_iff_norm.mp (u i).property
    simp only [he, norm_zero, zero_ne_one] at hn
  have hg (i : faces) : 0 < h L (u i).val := support_pos_of_zero_mem_interior hL₀ (hi i)
  have hp (r : ℝ) (hr : 0 < r) (x : Space (m+1)) :
      x ∈ Q r ↔ ∀ i : faces, arrival K L (u i) x ≤ r := by
    change x ∈ ((K+r • L : Body (m+1)) : Set (Space (m+1))) ↔ _
    rw [(hpencil r hr).1]
    simp only [mem_iInter, mem_setOf_eq, arrival_le_iff (hg _)]
    rfl
  have ht := hs.trans_le hst
  have hcover : (Q t : Set (Space (m+1))) = (Q s : Set (Space (m+1))) ∪ ⋃ i, A i := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · intro hxt
      by_cases hxs : x ∈ Q s
      · exact Or.inl hxs
      · right
        have hn : ¬ ∀ i, arrival K L (u i) x ≤ s := fun hall ↦ hxs ((hp s hs x).mpr hall)
        push Not at hn
        obtain ⟨j,hj⟩ := hn
        letI : Nonempty faces := ⟨j⟩
        obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset faces)
          (fun i ↦ arrival K L (u i) x) Finset.univ_nonempty
        let r := arrival K L (u i) x
        have hsr : s < r := hj.trans_le (hmax j (Finset.mem_univ _))
        have hrx : x ∈ Q r := (hp r (hs.trans hsr) x).mpr (fun j ↦ hmax j (Finset.mem_univ _))
        refine ⟨i,r,⟨hsr.le,(hp t ht x).mp hxt i⟩,hrx,?_⟩
        rw [h_add, h_smul (hs.trans hsr).le]
        exact (arrival_eq_iff (hg i) x r).mp rfl
    · rintro (hx | ⟨i,r,hr,hx⟩)
      · exact (hp t ht x).mpr fun i ↦ ((hp s hs x).mp hx i).trans hst
      · exact (hp t ht x).mpr fun j ↦ (arrival_le_of_mem (hg j) (hs.trans_le hr.1).le hx.1).trans hr.2
  have hc (i : faces) : IsCompact (A i) := isCompact_sweptFace _ _ _ hs
  have hd (i j : faces) (hn : i ≠ j) : AEDisjoint volume (A i) (A j) := by
    apply aeDisjoint_sweptFaces _ _ hs (hg i) (hg j)
    exact fun he ↦ hn (Subtype.ext ((hu i).trans (he.trans (hu j).symm)))
  have hsum : volume.real (⋃ i, A i) = ∑ i, volume.real (A i) := by
    simpa using (measureReal_biUnion_finset₀ (μ := volume) (s := Finset.univ) (f := A)
      (fun i _ j _ hij ↦ hd i j hij) (fun i _ ↦ (hc i).measurableSet.nullMeasurableSet)
      (fun i _ ↦ (hc i).measure_lt_top.ne))
  have hdis : AEDisjoint volume (Q s : Set (Space (m+1))) (⋃ i, A i) := by
    rw [AEDisjoint, inter_iUnion, measure_iUnion_null_iff]
    intro i
    let c := h K (u i).val + s * h L (u i).val
    have hcpos : 0 < c := add_pos (support_pos_of_zero_mem_interior hK₀ (hi i)) (mul_pos hs (hg i))
    apply measure_mono_null (t := {x | (innerSL ℝ (u i).val) x = c}) _
      (volume_level_linear _ _ ⟨0, by simpa using hcpos.ne⟩)
    rintro x ⟨hxs,r,hr,hxf⟩
    have he := arrival_eq_of_mem_face (hg i) (hs.trans_le hr.1).le hxf
    have hr' := (hp s hs x).mp hxs i
    exact (arrival_eq_iff (hg i) x s).mp (le_antisymm hr' (hr.1.trans_eq he.symm))
  have hcu : IsCompact (⋃ i, A i) := isCompact_iUnion hc
  have hvol : bodyVolume (Q t) = bodyVolume (Q s) + ∑ i, volume.real (A i) := by
    unfold bodyVolume
    rw [hcover, measureReal_union₀ hcu.measurableSet.nullMeasurableSet hdis
      (Q s).isCompact.measure_lt_top.ne hcu.measure_lt_top.ne, hsum]
  change bodyVolume (Q t) - bodyVolume (Q s) = _
  rw [hvol, add_sub_cancel_left]
  exact Finset.sum_congr rfl (fun i _ ↦ volume_sweptFace _ _ _ hs hst (hg i))

end AFEquality
end
end

/- AFSimpleSupportFan -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/SimpleSupportFan.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality.FacetMatrix

open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ae_independent_active_normals {n : ℕ} (u : ι → Space n) :
    ∀ᵐ b : ι → ℝ, ∀ I : Finset ι, (∃ x : Space n, ∀ i : I, ⟪u i,x⟫ = b i) →
      Function.Surjective (fun x : Space n => fun i : I => ⟪u i,x⟫) := by
  classical
  apply ae_all_iff.2
  intro I
  let E : Space n →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (innerSL ℝ (u i)).toLinearMap
  let π : (ι → ℝ) →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => LinearMap.proj (i : ι)
  have hπ : Function.Surjective π := by
    intro y
    refine ⟨fun i => if hi : i ∈ I then y ⟨i,hi⟩ else 0, funext fun i => ?_⟩
    change (if hi : (i : ι) ∈ I then y ⟨i,hi⟩ else 0) = y i
    simp
  by_cases he : Function.Surjective E
  · exact Eventually.of_forall fun _ _ => he
  let bad := E.range.comap π
  have hbad : bad ≠ ⊤ := by
    intro h
    have hn := LinearMap.range_le_iff_comap.mpr h
    rw [LinearMap.range_eq_top.mpr hπ] at hn
    exact he (LinearMap.range_eq_top.mp (top_le_iff.mp hn))
  have hz := MeasureTheory.Measure.addHaar_submodule (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)) bad hbad
  have hao : ∀ᵐ b : ι → ℝ, b ∉ bad := (MeasureTheory.ae_iff.mpr (by simpa using hz))
  filter_upwards [hao] with b hb
  rintro ⟨x,hx⟩
  exact (hb ⟨x,funext hx⟩).elim

theorem dense_simple_heights {n : ℕ} (u : ι → Space n) :
    Dense {b : ι → ℝ | ∀ (I : Finset ι) (x : Space n), (∀ i : I, ⟪u i,x⟫ = b i) → I.card ≤ n} := by
  apply MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.volume)
  filter_upwards [ae_independent_active_normals u] with b hb
  intro I x hx
  let E : Space n →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (innerSL ℝ (u i)).toLinearMap
  have hE : Function.Surjective E := hb I ⟨x,hx⟩
  simpa using LinearMap.finrank_le_finrank_of_surjective hE

def supportRegion {n : ℕ} (u : ι → Space n) (b : ι → ℝ) : Set (Space n) :=
  {x | ∀ i, ⟪u i,x⟫ ≤ b i}

omit [DecidableEq ι] in
private theorem feasible_perturbation {n : ℕ} (u : ι → Space n) (b : ι → ℝ)
    {x v : Space n} (hx : x ∈ supportRegion u b)
    (hv : ∀ i, ⟪u i,x⟫ = b i → ⟪u i,v⟫ = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x+t • v ∈ supportRegion u b := by
  apply eventually_all.2
  intro i
  by_cases he : ⟪u i,x⟫ = b i
  · apply Eventually.of_forall
    intro t
    simp [inner_add_right, real_inner_smul_right, hv i he, he]
  · have H : ⟪u i,x⟫ < b i := lt_of_le_of_ne (hx i) he
    have hg : Continuous (fun t : ℝ => ⟪u i,x+t • v⟫) := by fun_prop
    apply Eventually.mono ((isOpen_Iio.preimage hg).mem_nhds (show (0 : ℝ) ∈ _ by simpa using H))
    intro t ht
    exact le_of_lt ht

theorem active_normals_separate_extreme {n : ℕ} (u : ι → Space n) (b : ι → ℝ)
    {x y : Space n} (hx : x ∈ (supportRegion u b).extremePoints ℝ)
    (hy : ∀ i, ⟪u i,x⟫ = b i → ⟪u i,y⟫ = b i) : x = y := by
  have hnull (i) (hi : ⟪u i,x⟫ = b i) : ⟪u i,x-y⟫ = 0 := by rw [inner_sub_right, hi, hy i hi, sub_self]
  have hpos := feasible_perturbation u b hx.1 hnull
  have hneg := feasible_perturbation (v := -(x-y)) u b hx.1 (fun i hi => by rw [inner_neg_right, hnull i hi, neg_zero])
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ x+t • (x-y) ∈ supportRegion u b ∧ x+t • (-(x-y)) ∈ supportRegion u b :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ((hpos.and hneg).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,hp,hm⟩ := he.exists
  have H := hx.2 hp (by simpa [smul_neg,sub_eq_add_neg] using hm) (mem_openSegment_add_sub x (t • (x-y)))
  have hz : t • (x-y) = 0 := by simpa using H
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left ht.ne')

theorem finite_extremePoints_supportRegion {n : ℕ} (u : ι → Space n) (b : ι → ℝ) :
    ((supportRegion u b).extremePoints ℝ).Finite := by
  classical
  let active := fun x : Space n => Finset.univ.filter (fun i => ⟪u i,x⟫ = b i)
  apply Set.Finite.of_injOn (f := active) (t := Set.univ) (fun _ _ => Set.mem_univ _) _ (Set.finite_univ)
  intro x hx y hy he
  apply active_normals_separate_extreme u b hx
  intro i hi
  have hi' : i ∈ active x := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
  rw [he] at hi'
  exact (Finset.mem_filter.mp hi').2

theorem isPolytope_of_supportRegion {n : ℕ} (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set (Space n)) = supportRegion u b) : IsPolytope K := by
  have hf : ((K : Set (Space n)).extremePoints ℝ).Finite := he ▸ finite_extremePoints_supportRegion u b
  refine ⟨_,hf,?_⟩
  exact (closure_convexHull_extremePoints K.isCompact K.convex).symm.trans (hf.isCompact_convexHull ℝ).isClosed.closure_eq

omit [Fintype ι] [DecidableEq ι] in
theorem supportRegion_isClosed {n : ℕ} (u : ι → Space n) (b : ι → ℝ) : IsClosed (supportRegion u b) := by
  rw [show supportRegion u b = ⋂ i, {x | ⟪u i,x⟫ ≤ b i} by ext; simp [supportRegion]]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

omit [Fintype ι] [DecidableEq ι] in

private theorem isClosed_active_heights {n : ℕ} (u : ι → Space n) (I : Finset ι)
    (X : Set (Space n)) (hX : IsCompact X) :
    IsClosed {b : ι → ℝ | ∃ x ∈ X, x ∈ supportRegion u b ∧ ∀ i : I, ⟪u i,x⟫ = b i} := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let T : Set ((ι → ℝ) × X) :=
    (⋂ i, {p | ⟪u i,p.2.val⟫ ≤ p.1 i}) ∩ (⋂ i : I, {p | ⟪u i,p.2.val⟫ = p.1 i})
  have hT : IsClosed T := (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))
  have hp := isClosedMap_fst_of_compactSpace T hT
  convert hp using 1
  ext b
  simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists, Subtype.exists, exists_prop, Set.mem_inter_iff,
    Set.mem_iInter, T, supportRegion]
  constructor
  · rintro ⟨x,hx,hp,ha⟩; exact ⟨b,x,hx,⟨hp,ha⟩,rfl⟩
  · rintro ⟨_,x,hx,⟨hp,ha⟩,rfl⟩; exact ⟨x,hx,hp,ha⟩

theorem eventually_active_sets_refine {n : ℕ} (u : ι → Space n) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) (hc : IsCompact (supportRegion u h)) :
    ∀ᶠ b in 𝓝 h, ∀ (I : Finset ι), (∃ x ∈ supportRegion u b, ∀ i : I, ⟪u i,x⟫ = b i) →
      ∃ y ∈ supportRegion u h, ∀ i : I, ⟪u i,y⟫ = h i := by
  classical
  let X := (fun x : Space n => (2 : ℝ) • x) '' supportRegion u h
  have hX : IsCompact X := hc.image (by fun_prop)
  have bound : ∀ᶠ b in 𝓝 h, supportRegion u b ⊆ X := by
    have hp : ∀ᶠ b in 𝓝 h, ∀ i, b i < 2*h i := eventually_all.2 fun i =>
      (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (by dsimp; linarith [hh i])
    filter_upwards [hp] with b hb
    intro x hx
    refine ⟨(2:ℝ)⁻¹ • x,?_,by simp [smul_smul]⟩
    intro i
    rw [real_inner_smul_right]
    linarith [hx i, hb i]
  apply eventually_all.2
  intro I
  by_cases he : ∃ y ∈ supportRegion u h, ∀ i : I, ⟪u i,y⟫ = h i
  · exact Eventually.of_forall fun _ _ => he
  have no : h ∈ {b : ι → ℝ | ∃ x ∈ X, x ∈ supportRegion u b ∧ ∀ i : I, ⟪u i,x⟫ = b i}ᶜ :=
    fun ⟨x,_,hx,ha⟩ => he ⟨x,hx,ha⟩
  filter_upwards [(isClosed_active_heights u I X hX).isOpen_compl.mem_nhds no, bound] with b hbad hb
  rintro ⟨x,hx,ha⟩
  exact (hbad ⟨x,hb hx,hx,ha⟩).elim

omit [DecidableEq ι] in
private theorem feasible_inward {n : ℕ} (u : ι → Space n) (b : ι → ℝ)
    {x v : Space n} (hx : x ∈ supportRegion u b)
    (hv : ∀ i, ⟪u i,x⟫ = b i → ⟪u i,v⟫ ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • v ∈ supportRegion u b := by
  apply eventually_all.2
  intro i
  by_cases he : ⟪u i,x⟫ = b i
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [inner_add_right, real_inner_smul_right, he]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (hv i he))
  · have H : ⟪u i,x⟫ < b i := lt_of_le_of_ne (hx i) he
    have hg : Continuous (fun t : ℝ => ⟪u i,x+t • v⟫) := by fun_prop
    have ht := (isOpen_Iio.preimage hg).mem_nhds (show (0 : ℝ) ∈ _ by simpa using H)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ht] with t h
    exact le_of_lt h

theorem transfer_supporting_normal {n : ℕ} (u : ι → Space n) {b h : ι → ℝ}
    {x y : Space n} (hx : x ∈ supportRegion u b)
    (active : ∀ i, ⟪u i,x⟫ = b i → ⟪u i,y⟫ = h i) (v : Space n)
    (maximal : ∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,x⟫) :
    ∀ z ∈ supportRegion u h, ⟪v,z⟫ ≤ ⟪v,y⟫ := by
  intro z hz
  have hstep := feasible_inward u b hx (v := z-y) (fun i hi => by rw [inner_sub_right, active i hi]; exact sub_nonpos.mpr (hz i))
  obtain ⟨t,ht,hm⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and hstep).exists
  have H := maximal _ hm
  rw [inner_add_right, real_inner_smul_right, inner_sub_right, add_le_iff_nonpos_right] at H
  by_contra! hn
  exact (mul_pos ht (sub_pos.mpr hn)).not_ge H

theorem eventually_normal_cones_refine {n : ℕ} (u : ι → Space n) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) (hc : IsCompact (supportRegion u h)) :
    ∀ᶠ b in 𝓝 h, ∀ x ∈ supportRegion u b, ∃ y ∈ supportRegion u h, ∀ v : Space n,
      (∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ supportRegion u h, ⟪v,z⟫ ≤ ⟪v,y⟫ := by
  classical
  filter_upwards [eventually_active_sets_refine u h hh hc] with b hb
  intro x hx
  let I := Finset.univ.filter (fun i => ⟪u i,x⟫ = b i)
  obtain ⟨y,hy,ha⟩ := hb I ⟨x,hx,fun i => (Finset.mem_filter.mp i.property).2⟩
  exact ⟨y,hy,transfer_supporting_normal u hx (fun i hi => ha ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)⟩

private theorem exposedFace_iff_maximal {n : ℕ} (K : Body n) {x : Space n} (hx : x ∈ K) (u : Space n) :
    x ∈ exposedFace K u ↔ ∀ z ∈ K, ⟪u,z⟫ ≤ ⟪u,x⟫ := by
  constructor
  · exact fun hu z hz => hu.2 ▸ le_support K (innerSL ℝ u) hz
  · intro H
    exact ⟨hx,le_antisymm (le_support K (innerSL ℝ u) hx) ((support_le K _).mpr H)⟩

private theorem eventually_tilt_normal {n : ℕ} (R : Body n) (hR : IsPolytope R) (u v x : Space n)
    (he : exposedFace R u = exposedFace R v) (hx : x ∈ exposedFace R u) :
    ∀ᶠ t : ℝ in 𝓝 0, x ∈ exposedFace R (u-t • v) := by
  classical
  obtain ⟨V,hV,hK⟩ := hR
  letI : Fintype V := hV.fintype
  have hxv : x ∈ exposedFace R v := he ▸ hx
  have hi : ∀ᶠ t : ℝ in 𝓝 0, ∀ w : V, ⟪u-t • v,w.val⟫ ≤ ⟪u-t • v,x⟫ := by
    apply eventually_all.2
    intro w
    have hw : w.val ∈ (R : Set _) := by rw [hK]; exact subset_convexHull ℝ V w.property
    have hu : ⟪u,w.val⟫ ≤ AFEquality.h R u := le_support R (innerSL ℝ u) hw
    rcases hu.eq_or_lt with hw' | hw'
    · have wv : w.val ∈ exposedFace R v := he ▸ show w.val ∈ exposedFace R u from ⟨hw,hw'⟩
      apply Eventually.of_forall
      intro t
      simp [inner_sub_left, real_inner_smul_left, hw', wv.2, hx.2, hxv.2]
    · have hf (z : Space n) : Continuous fun t : ℝ => ⟪u-t • v,z⟫ := by fun_prop
      have ht := (isOpen_lt (hf w.val) (hf x)).mem_nhds (show (0 : ℝ) ∈ _ by simp [hx.2, hw'])
      exact Eventually.mono ht fun _ h => le_of_lt h
  filter_upwards [hi] with t ht
  apply (exposedFace_iff_maximal R hx.1 _).2
  intro z hz
  have inc : V ⊆ {w | ⟪u-t • v,w⟫ ≤ ⟪u-t • v,x⟫} := fun w hw => ht ⟨w,hw⟩
  exact convexHull_min inc (convex_halfSpace_le (innerSL ℝ (u-t • v)).toLinearMap.isLinear _) (hK ▸ hz)

theorem face_equality_of_vertex_cones {n : ℕ} (R K : Body n) (hR : IsPolytope R)
    (hcones : ∀ x ∈ (R : Set (Space n)).extremePoints ℝ, ∃ y ∈ K, ∀ v : Space n, (∀ z ∈ R, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ K, ⟪v,z⟫ ≤ ⟪v,y⟫)
    (u v : Space n) (he : exposedFace R u = exposedFace R v) : exposedFace K u = exposedFace K v := by
  have inc (p q : Space n) (heq : exposedFace R p = exposedFace R q) : exposedFace K p ⊆ exposedFace K q := by
    have hF := isExposed_exposedFace R p
    obtain ⟨x,hvertex⟩ := (hF.isCompact R.isCompact).extremePoints_nonempty (exposedFace_nonempty R p)
    have hx := hvertex.1
    have hxq : x ∈ exposedFace R q := heq ▸ hx
    obtain ⟨y,hy,transfer⟩ := hcones x (hF.isExtreme.extremePoints_subset_extremePoints hvertex)
    have keep (w : Space n) (hw : x ∈ exposedFace R w) : y ∈ exposedFace K w :=
      (exposedFace_iff_maximal K hy w).2 (transfer w ((exposedFace_iff_maximal R hx.1 w).1 hw))
    have hyp := keep p hx
    have hyq := keep q hxq
    have ht := (eventually_tilt_normal R hR p q x heq hx).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    obtain ⟨t,ht,htx⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ht).exists
    have hyt := (exposedFace_iff_maximal K hy _).1 (keep _ htx)
    intro z hz
    have hz' := hyt z hz.1
    simp only [inner_sub_left, real_inner_smul_left, hz.2, hyp.2, hyq.2] at hz'
    refine ⟨hz.1,le_antisymm (le_support K (innerSL ℝ q) hz.1) ?_⟩
    by_contra! H
    nlinarith only [hz',mul_pos ht (sub_pos.mpr H)]
  exact (inc u v he).antisymm (inc v u he.symm)

noncomputable def activeSet {n : ℕ} (u : ι → Space n) (b : ι → ℝ) (x : Space n) : Finset ι :=
  Finset.univ.filter (fun i => ⟪u i,x⟫ = b i)

private theorem extreme_active_injective {n : ℕ} (u : ι → Space n) (b : ι → ℝ) (x : Space n)
    (hx : x ∈ (supportRegion u b).extremePoints ℝ) :
    Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫) := by
  intro v w h
  have he : x = x+(v-w) := active_normals_separate_extreme u b hx (fun i hi => by
    have hj : i ∈ activeSet u b x := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
    have h' : ⟪u i,v⟫ = ⟪u i,w⟫ := congrFun h ⟨i,hj⟩
    rw [inner_add_right, inner_sub_right, h', sub_self, add_zero, hi])
  exact sub_eq_zero.mp (show v-w=0 by simpa using he.symm)

omit [Fintype ι] [DecidableEq ι] in
theorem convex_supportRegion {n : ℕ} (u : ι → Space n) (b : ι → ℝ) : Convex ℝ (supportRegion u b) := by
  intro x hx y hy a c ha hc hac i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    _ ≤ a*b i + c*b i := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hc)
    _ = b i := by rw [←add_mul,hac,one_mul]

theorem exists_simple_refinement_of_supportRegion {n : ℕ} (K : Body n) (u : ι → Space n) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (hK : (K : Set (Space n)) = supportRegion u h)
    {U : Set (ι → ℝ)} (hU : U ∈ 𝓝 h) :
    ∃ (b : ι → ℝ) (R : Body n), b ∈ U ∧ (R : Set (Space n)) = supportRegion u b ∧
      IsPolytope R ∧ (0 : Space n) ∈ interior (R : Set _) ∧
      (∀ x ∈ (R : Set (Space n)).extremePoints ℝ,
        Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫)) ∧
      ∀ s t : Space n, exposedFace R s = exposedFace R t → exposedFace K s = exposedFace K t := by
  classical
  have hd := MeasureTheory.Measure.dense_of_ae (μ := volume) (ae_independent_active_normals u)
  have hnear : ∀ᶠ b : ι → ℝ in 𝓝 h, ∀ i, 0 < b i ∧ b i < 2*h i := by
    apply eventually_all.2
    intro i
    have h1 : ∀ᶠ b : ι → ℝ in 𝓝 h, 0 < b i := (isOpen_lt continuous_const (continuous_apply i)).mem_nhds (hp i)
    have h2 : ∀ᶠ b : ι → ℝ in 𝓝 h, b i < 2*h i := (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (by dsimp; linarith [hp i])
    exact h1.and h2
  have hc : IsCompact (supportRegion u h) := hK ▸ K.isCompact
  have hnormal := eventually_normal_cones_refine u h hp hc
  obtain ⟨b, hgood, hb, hbU, hcone⟩ := ((mem_closure_iff_frequently.mp (hd h)).and_eventually
    (hnear.and (Eventually.and hU hnormal))).exists
  have h0 : (0 : Space n) ∈ interior (supportRegion u b) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply eventually_all.2
    intro i
    have H := (isOpen_lt (show Continuous (fun x : Space n => ⟪u i,x⟫) by fun_prop) continuous_const).mem_nhds
      (show (0:Space n) ∈ _ by simpa using (hb i).1)
    exact Eventually.mono H fun _ hx => le_of_lt hx
  have hcmp : IsCompact (supportRegion u b) := by
    apply (hc.image (show Continuous (fun x : Space n => (2:ℝ) • x) by fun_prop)).of_isClosed_subset (supportRegion_isClosed u b)
    intro x hx
    refine ⟨(2:ℝ)⁻¹ • x,?_,by simp [smul_smul]⟩
    intro i
    rw [real_inner_smul_right]
    linarith [hx i,(hb i).2]
  let R : Body n := ⟨_, convex_supportRegion u b, hcmp, ⟨0,interior_subset h0⟩⟩
  have hR : IsPolytope R := isPolytope_of_supportRegion R u b rfl
  refine ⟨b,R,hbU,rfl,hR,h0,?_,face_equality_of_vertex_cones R K hR ?_⟩
  · intro x hx
    exact ⟨extreme_active_injective u b x hx, hgood _ ⟨x,fun i => (Finset.mem_filter.mp i.property).2⟩⟩
  · intro x hx
    change ∃ y ∈ (K : Set _), ∀ v : Space n, (∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ (K : Set _), ⟪v,z⟫ ≤ ⟪v,y⟫
    rw [hK]
    exact hcone x hx.1

theorem exists_simple_refinement {n : ℕ} (K : Body (n+1)) (hK : IsPolytope K)
    (h0 : (0 : Space (n+1)) ∈ interior (K : Set _)) :
    ∃ (u : polytopeFaces K hK → Sphere (n+1)) (b : polytopeFaces K hK → ℝ) (R : Body (n+1)),
      (R : Set (Space (n+1))) = supportRegion (fun i => (u i).val) b ∧ IsPolytope R ∧
      (0 : Space (n+1)) ∈ interior (R : Set _) ∧
      (∀ x ∈ (R : Set (Space (n+1))).extremePoints ℝ,
        Function.Bijective (fun y : Space (n+1) => fun i : activeSet (fun j => (u j).val) b x => ⟪(u i).val,y⟫)) ∧
      ∀ s t : Space (n+1), exposedFace R s = exposedFace R t → exposedFace K s = exposedFace K t := by
  classical
  choose u hu using fun F : polytopeFaces K hK => exists_unitNormal_of_mem_polytopeFaces F.property
  have he := polytope_eq_iInter_face_halfspaces hK h0 u hu
  have hp (i) : 0 < AFEquality.h K (u i).val := by
    apply support_pos_of_zero_mem_interior h0
    intro hv
    have hnorm := mem_sphere_zero_iff_norm.mp (u i).property
    simp [hv] at hnorm
  have hr : (K : Set (Space (n+1))) = supportRegion (fun i => (u i).val) (fun i => AFEquality.h K (u i).val) := by
    ext; rw [he]; simp [supportRegion]
  obtain ⟨b,R,_,hm,hp,hc,hV,hF⟩ := exists_simple_refinement_of_supportRegion K _ _ hp hr (U := univ) Filter.univ_mem
  exact ⟨u,b,R,hm,hp,hc,hV,hF⟩

end AFEquality.FacetMatrix
end
end

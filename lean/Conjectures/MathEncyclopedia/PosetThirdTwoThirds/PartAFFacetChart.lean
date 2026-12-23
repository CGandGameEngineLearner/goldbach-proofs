import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartAFTranslations

/- AFFacetChart -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/FacetChart.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality

open Set
open scoped RealInnerProductSpace
variable {m : ℕ}

def rotateNormal (u : Sphere (m+1)) : Space (m+1) ≃ₗᵢ[ℝ] Space (m+1) :=
  Submodule.reflection (ℝ ∙ (u.val - EuclideanSpace.single 0 (1 : ℝ)))ᗮ

theorem rotateNormal_self (u : Sphere (m+1)) :
    rotateNormal u u.val = EuclideanSpace.single 0 (1 : ℝ) := by
  apply Submodule.reflection_sub
  simp

def normalCoordinates (u : Sphere (m+1)) : Space (m+1) →ₗ[ℝ] (ℝ × Space m) where
  toFun x := ((rotateNormal u x) 0,
    WithLp.toLp 2 (fun j ↦ (rotateNormal u x) ((0 : Fin (m+1)).succAbove j)))
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

theorem normalCoordinates_fst (u : Sphere (m+1)) (x : Space (m+1)) :
    (normalCoordinates u x).1 = ⟪u.val,x⟫ := by
  rw [← (rotateNormal u).inner_map_map u.val x, rotateNormal_self, EuclideanSpace.inner_single_left]
  simp [normalCoordinates]

def tangentCoordinates (u : Sphere (m+1)) : Space (m+1) →ₗ[ℝ] Space m :=
  (LinearMap.snd ℝ ℝ (Space m)).comp (normalCoordinates u)

theorem coe_projectedFace_eq_image_tangentCoordinates (K : Body (m+1)) (u : Sphere (m+1)) :
    (projectedFace K u : Set (Space m)) = tangentCoordinates u '' exposedFace K u.val := rfl

theorem tangentCoordinates_inner (u : Sphere (m+1)) (v x : Space (m+1)) :
    ⟪tangentCoordinates u v,tangentCoordinates u x⟫ = ⟪v,x⟫ - ⟪u.val,v⟫ * ⟪u.val,x⟫ := by
  have split : ⟪rotateNormal u v,rotateNormal u x⟫ =
      (normalCoordinates u v).1 * (normalCoordinates u x).1 +
        ⟪tangentCoordinates u v,tangentCoordinates u x⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_succAbove _ (0 : Fin (m+1)),PiLp.inner_apply]
    change ⟪(rotateNormal u v) 0,(rotateNormal u x) 0⟫ +
      (∑ j : Fin m, ⟪(rotateNormal u v) ((0 : Fin (m+1)).succAbove j),
        (rotateNormal u x) ((0 : Fin (m+1)).succAbove j)⟫) = _
    rw [Real.inner_apply ((rotateNormal u v) 0) ((rotateNormal u x) 0)]
    rfl
  rw [(rotateNormal u).inner_map_map,normalCoordinates_fst,normalCoordinates_fst] at split
  linarith

end AFEquality
end
end

/- AFFacetWeightsAll -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/FacetWeightsAll.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise

namespace AFEquality

theorem projectedFace_pointBody {n : ℕ} (x : Space (n+1)) (u : Sphere (n+1)) :
    projectedFace (pointBody x) u = pointBody (tangentCoordinates u x) := by
  have face : exposedFace (pointBody x) u.val = {x} := by
    ext y
    change (y ∈ ({x} : Set _) ∧ _) ↔ y ∈ ({x} : Set _)
    simp only [mem_singleton_iff, h_point]
    exact ⟨And.left, fun h => ⟨h, h ▸ rfl⟩⟩
  apply SetLike.coe_injective
  change tangentCoordinates u '' exposedFace (pointBody x) u.val = {tangentCoordinates u x}
  rw [face, Set.image_singleton]

private theorem mixedVolume_translated_tuple {m : ℕ} (D : Fin (m+1) → Body (m+1))
    (v : Fin (m+1) → Space (m+1)) :
    mixedVolume (fun i => D i + pointBody (v i)) = mixedVolume D := by
  let F := fun i => D i + pointBody (v i)
  change mixedVolume F = _
  rw [← Fin.cons_self_tail F]
  change mixedVolume (Fin.cons (D 0 + pointBody (v 0))
    (fun j => Fin.tail D j + pointBody (Fin.tail v j))) = _
  rw [mixedVolume_translate_first, mixedVolume_translate_references, Fin.cons_self_tail]

theorem mixed_face_weight_translate {m : ℕ} (C : Fin (m+1) → Body (m+2))
    (v : Fin (m+1) → Space (m+2)) (u : Sphere (m+2)) :
    mixedVolume (fun i => projectedFace (C i + pointBody (v i)) u) =
      mixedVolume (fun i => projectedFace (C i) u) := by
  simp_rw [projectedFace_add, projectedFace_pointBody]
  exact mixedVolume_translated_tuple _ _

theorem polytopal_face_weights_all_tests {m : ℕ} (C : Fin (m+1) → Body (m+2))
    (hc : ∀ i, IsPolytope (C i)) :
    ∃ S : Finset (Sphere (m+2)),
      (∀ u, 0 ≤ mixedVolume (fun i => projectedFace (C i) u)) ∧
      (∀ u, mixedVolume (fun i => projectedFace (C i) u) ≠ 0 → u ∈ S) ∧
      ∀ P : Body (m+2),
        ∑ u ∈ S, h P u.val * mixedVolume (fun i => projectedFace (C i) u) =
          ((m+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P C) := by
  classical
  choose x hx using fun i => (C i).nonempty
  let D := fun i => C i + pointBody (-x i)
  have hD (i) : IsPolytope (D i) := (hc i).add (isPolytope_pointBody _)
  have cen (i) : (0 : Space (m+2)) ∈ D i := by
    exact ⟨x i, hx i, -x i, rfl, add_neg_cancel _⟩
  obtain ⟨S,hn,hs,formula⟩ := centered_polytopal_facet_formula
    (fun E => (existsUnique_mixedAreaMeasure m E).exists) D hD cen
  let W := fun u : Sphere (m+2) => mixedVolume (fun i => projectedFace (C i) u)
  have w (u : Sphere (m+2)) : mixedVolume (fun i => projectedFace (D i) u) = W u :=
    mixed_face_weight_translate C (fun i => -x i) u
  simp_rw [w] at hs hn formula
  obtain ⟨μ,hμ⟩ := finiteMeasure_of_face_weights S W (fun u _ => hn u)
  have area : IsMixedAreaMeasure C μ := by
    apply isMixedAreaMeasure_of_centered_tests
    intro P hp p₀
    rw [hμ P, formula P hp p₀]
    exact congrArg (fun a : ℝ => ((m+2 : ℕ) : ℝ) * a)
      (mixedVolume_translate_references P C (fun i => -x i))
  exact ⟨S,hn,hs,fun P => (hμ P).symm.trans (area.2 P)⟩

end AFEquality
end
end

/- AFFacetNormals -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/FacetNormals.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

theorem faceRefines_pointBody {n : ℕ} (K : Body n) (x : Space n) :
    faceRefines K (pointBody x) := by
  have face (v : Space n) : exposedFace (pointBody x) v = {x} := by
    ext y
    change (y ∈ ({x} : Set _) ∧ _) ↔ y ∈ ({x} : Set _)
    exact ⟨And.left,fun h => ⟨h,by rw [show y = x from h,h_point]⟩⟩
  intro v w _
  rw [face,face]

private theorem boundary_of_exposed {n : ℕ} (K : Body n) (v x : Space n)
    (hpos : 0 < h K v) (hx : x ∈ exposedFace K v) : x ∈ frontier (K : Set _) := by
  refine ⟨subset_closure hx.1, ?_⟩
  intro hi
  have H : Continuous (fun t : ℝ => t • x) := by fun_prop
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
    simpa using ((H.tendsto 1).mono_left (show 𝓝[>] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds))
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht1,htx⟩ := (ev.and (ht.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
  have hle := le_support K (innerSL ℝ v) htx
  change ⟪v,t • x⟫ ≤ h K v at hle
  rw [real_inner_smul_right,hx.2] at hle
  linarith [mul_lt_mul_of_pos_right ht1 hpos]

theorem positive_facet_normal_in_range {n : ℕ} {ι : Type*} [Fintype ι]
    (K : Body (n+1)) (u : ι → Sphere (n+1)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (h0 : (0 : Space (n+1)) ∈ interior (K : Set _)) (v : Sphere (n+1))
    (hv : exposedFaceArea K v ≠ 0) : ∃ i, u i = v ∧ h K (u i).val = b i := by
  classical
  let T := {i : ι // h K (u i).val = b i}
  let P := facePyramid (exposedFace K v.val)
  let Q := fun i : T => facePyramid (exposedFace K (u i).val)
  have pos (w : Sphere (n+1)) : 0 < h K w.val :=
    support_pos_of_zero_mem_interior h0 (fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp w.property)
  have cover : P ⊆ ⋃ i : T, P ∩ Q i := by
    intro y hy
    obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := hy
    have ex : ∃ i, ⟪(u i).val,x⟫ = b i := by
      by_contra! hall
      apply (boundary_of_exposed K v.val x (pos v) hx).2
      rw [he]
      apply mem_interior_iff_mem_nhds.mpr
      apply eventually_all.2
      intro i
      have strict : ⟪(u i).val,x⟫ < b i :=
        lt_of_le_of_ne ((he ▸ hx.1 : x ∈ supportRegion (fun i => (u i).val) b) i) (hall i)
      have H : ∀ᶠ y in 𝓝 x, ⟪(u i).val,y⟫ < b i :=
        (isOpen_lt (show Continuous (fun y => ⟪(u i).val,y⟫) by fun_prop) continuous_const).mem_nhds strict
      exact H.mono fun _ hy => hy.le
    obtain ⟨i,hi⟩ := ex
    have hp : h K (u i).val = b i := le_antisymm
      ((support_le K _).mpr fun z hz => (he ▸ hz : z ∈ supportRegion (fun i => (u i).val) b) i)
      (hi ▸ le_support K (innerSL ℝ (u i).val) hx.1)
    refine mem_iUnion.mpr ⟨⟨i,hp⟩, ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩, ?_⟩
    exact ⟨⟨t,x⟩,⟨ht,⟨hx.1,hi.trans hp.symm⟩⟩,rfl⟩
  by_contra hbad
  have null (i : T) : volume (P ∩ Q i) = 0 :=
    aeDisjoint_facePyramids (pos v) (pos (u i)) fun eq =>
      hbad ⟨i,(unitNormal_eq_of_face_area_ne_zero K h0 eq hv).symm,i.property⟩
  have zero := measure_mono_null cover (measure_iUnion_null null)
  have hh := volume_facePyramid_eq_support_mul_area K v (pos v)
  change volume P = 0 at zero
  change volume.real P = _ at hh
  rw [measureReal_def,zero,ENNReal.toReal_zero] at hh
  exact (div_ne_zero (mul_ne_zero (pos v).ne' hv) (by positivity)) hh.symm

end AFEquality.FacetMatrix
end
end

/- AFFacetReindexing -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/FacetReindexing.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped Pointwise RealInnerProductSpace
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mixedVolume_on_support_chart (K : Body (m+2)) (u : ι → Sphere (m+2)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (h0 : (0 : Space (m+2)) ∈ interior (K : Set _)) (hu : Function.Injective u)
    (simple : ∀ x ∈ (K : Set (Space (m+2))).extremePoints ℝ,
      Function.Injective (fun y : Space (m+2) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (C : Fin (m+1) → Body (m+2)) (hc : ∀ i, IsPolytope (C i)) (href : ∀ i, faceRefines K (C i))
    (P : Body (m+2)) :
    ∑ i, h P (u i).val * mixedVolume (fun j => projectedFace (C j) (u i)) =
      ((m+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P C) := by
  classical
  let W := fun v : Sphere (m+2) => mixedVolume (fun j => projectedFace (C j) v)
  let f := fun v : Sphere (m+2) => h P v.val * W v
  let S := ∑ j, C j
  obtain ⟨x,hx⟩ := S.nonempty
  let B := K + (S + pointBody (-x))
  have cen : (0 : Space (m+2)) ∈ interior (B : Set _) := by
    have hS : (0 : Space (m+2)) ∈ S + pointBody (-x) := ⟨x,hx,-x,rfl,add_neg_cancel _⟩
    simpa [B,add_comm K] using mem_interior_body_add (S + pointBody (-x)) K hS h0
  have refB : faceRefines K B := (faceRefines.refl K).add
    ((faceRefines.sum Finset.univ C (fun j _ => href j)).add (faceRefines_pointBody K (-x)))
  have capture (v : Sphere (m+2)) (hv : W v ≠ 0) : v ∈ Finset.univ.image u := by
    have pos : exposedFaceArea B v ≠ 0 := by
      intro hz
      apply hv
      apply mixedVolume_eq_zero_of_sum_null
      have hle := bodyVolume_le_add (projectedFace S v) (projectedFace (K+pointBody (-x)) v)
      have eq : S+(K+pointBody (-x)) = B := by dsimp only [B]; abel
      rw [← projectedFace_add,eq,projectedFace_volume B v,hz] at hle
      change bodyVolume (∑ j, projectedFace (C j) v) = 0
      rw [← projectedFace_sum]
      exact hle.antisymm ENNReal.toReal_nonneg
    obtain ⟨j,hj,_⟩ := positive_facet_normal_in_range B u _ (supportRegion_of_coarser_fan K B _ b he simple refB) cen v pos
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  obtain ⟨U,_,support,formula⟩ := polytopal_face_weights_all_tests C hc
  change ∑ i, f (u i) = _
  rw [← Finset.sum_image (f := f) (s := Finset.univ) (g := u) (fun _ _ _ _ h => hu h)]
  exact (sum_eq_of_common_support _ _ f
    (fun v hv => capture v (fun hw => hv (by simp [f,hw]))) (fun v hv => support v (fun hw => hv (by simp [f,W,hw])))).trans (formula P)

end AFEquality.FacetMatrix
end
end

/- AFEqualityCriterion -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/EqualityCriterion.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open MeasureTheory Filter
open scoped Topology NNReal

variable {k : ℕ} {C : Fin k → Body (k+2)}

private theorem test_integrable (T : Body (k+2)) (μ : Measure (Sphere (k+2))) [IsFiniteMeasure μ] :
    Integrable (sphereSupport T) μ :=
  (sphereSupport T).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem afVolume_perturb {L : Body (k+2)} {μ : Measure (Sphere (k+2))}
    (hμ : IsMixedAreaMeasure (Fin.cons L C) μ) (K T : Body (k+2)) {t : ℝ} (ht : 0 ≤ t) :
    afVolume (K+t • T) L C = afVolume K L C + t * afVolume T L C := by
  letI := hμ.1
  have hf (u : Sphere (k+2)) : sphereSupport (K+t • T) u =
      sphereSupport K u + t * sphereSupport T u := by
    change h (K+t • T) _ = _
    rw [h_add, h_smul ht]
    rfl
  have hh := hμ.2 (K+t • T)
  simp_rw [hf] at hh
  rw [integral_add (test_integrable K μ) ((test_integrable T μ).const_mul _),
    integral_const_mul, hμ.2 K, hμ.2 T] at hh
  have hd : 0 < ((k+2 : ℕ) : ℝ) := by positivity
  change ((k+2 : ℕ) : ℝ) * afVolume K L C + t * (((k+2 : ℕ) : ℝ) * afVolume T L C) =
    ((k+2 : ℕ) : ℝ) * afVolume (K+t • T) L C at hh
  apply mul_left_cancel₀ hd.ne'
  linear_combination -hh

theorem afVolume_nonneg_of_measure {L : Body (k+2)} {μ : Measure (Sphere (k+2))}
    (hμ : IsMixedAreaMeasure (Fin.cons L C) μ) (K : Body (k+2)) : 0 ≤ afVolume K L C := by
  obtain ⟨x,hx⟩ := K.nonempty
  let P := K + pointBody (-x)
  have hzero : (0 : Space (k+2)) ∈ P := by
    exact ⟨x,hx,-x,rfl,add_neg_cancel x⟩
  have hn (u : Sphere (k+2)) : 0 ≤ sphereSupport P u := by
    simpa [sphereSupport, h] using le_support P (innerSL ℝ u.val) hzero
  have hpos := integral_nonneg (μ := μ) (f := fun u => sphereSupport P u) hn
  rw [hμ.2] at hpos
  change 0 ≤ ((k+2 : ℕ) : ℝ) * afVolume (K+pointBody (-x)) L C at hpos
  rw [afVolume_translate] at hpos
  exact nonneg_of_mul_nonneg_right hpos (by positivity)

private theorem slope {b c : ℝ} (hs : ∀ t : ℝ, 0 < t → 0 ≤ t*b + t^2*c) : 0 ≤ b := by
  apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => 0) (g := fun t : ℝ => b+t*c)
    (b := 𝓝[>] (0 : ℝ)) tendsto_const_nhds
  · have hc : Continuous fun t : ℝ => b+t*c := by fun_prop
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    apply nonneg_of_mul_nonneg_right (a := t) _ ht
    nlinarith only [hs t ht]

private theorem tangent {p q r x y z : ℝ} (he : q^2 = p*r)
    (h : ∀ t : ℝ, 0 < t → (p+2*t*x+t^2*z)*r ≤ (q+t*y)^2) :
    x*r ≤ q*y := by
  have hs : 0 ≤ 2*(q*y-x*r) := by
    apply slope (c := y^2-z*r)
    intro t ht
    nlinarith only [h t ht, he]
  linarith

theorem equality_iff_proportional_measure
    (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ L, IsMixedAreaMeasure (Fin.cons L C) (μ L))
    (af : ∀ K L, afVolume K K C * afVolume L L C ≤ afVolume K L C ^ 2)
    (K L : Body (k+2)) (hp : 0 < afVolume K L C) :
    AFEqualityCase K L C ↔ ∃ a : ℝ≥0, 0 < a ∧ μ K = a • μ L := by
  let V := fun P Q => afVolume P Q C
  have symm (P Q) : V P Q = V Q P := afVolume_comm ..
  have lin (P Q T) {t : ℝ} (ht : 0 ≤ t) : V (P+t • T) Q = V P Q + t*V T Q :=
    afVolume_perturb (area Q) P T ht
  have swap (P Q T) {t : ℝ} (ht : 0 ≤ t) : V P (Q+t • T) = V P Q + t*V P T := by
    rw [symm, lin _ _ _ ht, symm Q P, symm T P]
  have step (P Q T) (he : V P Q ^ 2 = V P P * V Q Q) : V T P * V Q Q ≤ V P Q * V T Q := by
    apply tangent (z := V T T) he
    intro t ht
    have hh : V (P+t • T) (P+t • T) * V Q Q ≤ V (P+t • T) Q ^ 2 := af _ _
    rw [lin _ _ _ ht.le, lin _ _ _ ht.le, swap _ _ _ ht.le, swap _ _ _ ht.le, symm P T] at hh
    linarith only [hh]
  constructor
  · intro he
    change V K L ^ 2 = V K K * V L L at he
    have hq : 0 < V K L := hp
    have hr : 0 < V L L := by
      have hn : 0 ≤ V L L := afVolume_nonneg_of_measure (area L) L
      by_contra! h
      have hh := le_antisymm h hn
      rw [hh, mul_zero] at he
      nlinarith
    let a : ℝ≥0 := ⟨V K L / V L L, (div_pos hq hr).le⟩
    refine ⟨a, div_pos hq hr, ?_⟩
    letI := (area K).1
    letI := (area L).1
    apply measure_ext_support
    intro T
    rw [integral_smul_nnreal_measure, (area K).2, (area L).2]
    have h₁ := step K L T he
    have he' : V L K ^ 2 = V L L * V K K := by rw [symm L K, mul_comm, he]
    have h₂ := step L K T he'
    rw [symm L K] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h₂ hr.le
    have hh : V K L * (V K L * V T L) ≤ V K L * (V T K * V L L) := by
      calc
        V K L * (V K L * V T L) = (V T L * V K K) * V L L := by
          linear_combination (V T L) * he
        _ ≤ _ := by simpa only [mul_assoc] using h₃
    have heq := le_antisymm h₁ (le_of_mul_le_mul_left hh hq)
    change ((k+2 : ℕ) : ℝ) * V T K = (V K L / V L L) * (((k+2 : ℕ) : ℝ) * V T L)
    field_simp
    exact heq
  · rintro ⟨a, -, ha⟩
    have ht (T) : V T K = (a:ℝ)*V T L := by
      have hh := (area K).2 T
      rw [ha, integral_smul_nnreal_measure, (area L).2] at hh
      apply mul_left_cancel₀ (show ((k+2 : ℕ) : ℝ) ≠ 0 by positivity)
      change (a:ℝ)*(((k+2 : ℕ) : ℝ)*V T L) = ((k+2 : ℕ) : ℝ)*V T K at hh
      linear_combination -hh
    change V K L ^ 2 = V K K * V L L
    rw [ht K]
    have hl := ht L
    rw [symm L K] at hl
    linear_combination V K L * hl

end AFEquality
end
end

import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartAFPolytopeFormula
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/- AFAuxiliary -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/Auxiliary.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise Topology

variable {n m : ℕ}

def faceRefines (A B : Body n) : Prop :=
  ∀ u v : Space n, exposedFace A u = exposedFace A v → exposedFace B u = exposedFace B v

theorem faceRefines.refl (K : Body n) : faceRefines K K := fun _ _ h => h

theorem faceRefines.trans {K L P : Body n} (h : faceRefines K L) (g : faceRefines L P) :
    faceRefines K P := fun u v he => g u v (h u v he)

theorem faceRefines.left (K L : Body n) : faceRefines (K+L) K := by
  intro u v he
  have inc (p q : Space n) (h : exposedFace (K+L) p ⊆ exposedFace (K+L) q) :
      exposedFace K p ⊆ exposedFace K q :=
    ((Set.ext_iff.mp (faceNormalCone_add K L p) q).mp h).1
  exact (inc _ _ he.subset).antisymm (inc _ _ he.symm.subset)

theorem faceRefines.right (K L : Body n) : faceRefines (K+L) L := add_comm L K ▸ faceRefines.left L K

theorem faceRefines.add {A K L : Body n} (hK : faceRefines A K) (hL : faceRefines A L) :
    faceRefines A (K+L) := by
  intro u v he
  rw [exposedFace_add,exposedFace_add,hK _ _ he,hL _ _ he]

theorem faceRefines.zero (A : Body n) : faceRefines A 0 := by
  have hz (u : Space n) : exposedFace 0 u = {0} := by
    ext x
    change (x ∈ ({0} : Set (Space n)) ∧ _ = _) ↔ x = 0
    exact ⟨fun h => h.1,fun he => ⟨he,by simp [he]⟩⟩
  exact fun _ _ _ => (hz _).trans (hz _).symm

theorem faceRefines.smul {A K : Body n} (h : faceRefines A K) {r : ℝ} (hr : 0 ≤ r) :
    faceRefines A (r • K) := by
  rcases hr.eq_or_lt with rfl | hr
  · have he : (0 : ℝ) • K = 0 := SetLike.ext' (Set.zero_smul_set K.nonempty)
    rw [he]
    exact faceRefines.zero A
  · intro u v he
    rw [exposedFace_smul_body K u hr, exposedFace_smul_body K v hr,h u v he]

theorem faceRefines.sum {ι : Type*} {A : Body n} (I : Finset ι) (C : ι → Body n)
    (hc : ∀ i ∈ I, faceRefines A (C i)) : faceRefines A (∑ i ∈ I, C i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using faceRefines.zero A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hc _ (Finset.mem_insert_self ..)).add (ih fun i hi => hc _ (Finset.mem_insert_of_mem hi))

theorem faceRefines.summand {ι : Type*} [DecidableEq ι] (I : Finset ι) (C : ι → Body n) {i : ι}
    (hi : i ∈ I) : faceRefines (∑ j ∈ I, C j) (C i) := by
  rw [← Finset.add_sum_erase I C hi]
  exact faceRefines.left _ _

private theorem normal_nonzero (u : Sphere n) : u.val ≠ 0 :=
  fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp u.property

theorem unitNormal_eq_of_face_area_ne_zero (K : Body (m+1)) {u v : Sphere (m+1)}
    (h₀ : (0 : Space (m+1)) ∈ interior (K : Set _))
    (hf : exposedFace K u.val = exposedFace K v.val) (ha : exposedFaceArea K u ≠ 0) : u = v := by
  have hu := support_pos_of_zero_mem_interior h₀ (normal_nonzero u)
  have hv := support_pos_of_zero_mem_interior h₀ (normal_nonzero v)
  let w := h K v.val • u.val - h K u.val • v.val
  by_contra hne
  have hw : w ≠ 0 := by
    intro he
    have heq := sub_eq_zero.mp he
    have hs := congrArg norm heq
    simp only [norm_smul,Real.norm_of_nonneg hu.le,Real.norm_of_nonneg hv.le,
      mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp v.property,mul_one] at hs
    have heq' : h K u.val • u.val = h K u.val • v.val := hs ▸ heq
    exact hne (Subtype.ext (by
      simpa [smul_smul,hu.ne'] using congrArg (fun z : Space (m+1) => (h K u.val)⁻¹ • z) heq'))
  have hproper : (ℝ ∙ w)ᗮ ≠ ⊤ := by
    intro he
    have hm : w ∈ (ℝ ∙ w)ᗮ := he ▸ Submodule.mem_top
    exact hw (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hm))
  have sub : facePyramid (exposedFace K u.val) ⊆ ((ℝ ∙ w)ᗮ : Submodule ℝ (Space (m+1))) := by
    rintro _ ⟨⟨t,a⟩,⟨_,ha⟩,rfl⟩
    apply Submodule.smul_mem
    have ha' : a ∈ exposedFace K v.val := hf ▸ ha
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp only [w,inner_sub_left,real_inner_smul_left,ha.2,ha'.2]
    ring
  have hz := measure_mono_null sub (Measure.addHaar_submodule volume _ hproper)
  have he := volume_facePyramid_eq_support_mul_area K u hu
  rw [measureReal_def,hz,ENNReal.toReal_zero] at he
  exact (div_ne_zero (mul_ne_zero hu.ne' ha) (by positivity)) he.symm

def faceRepresentative (A : Body n) (hA : IsPolytope A) (F : polytopeFaces A hA) : Sphere n :=
  (exists_unitNormal_of_mem_polytopeFaces F.property).choose

theorem faceRepresentative_spec (A : Body n) (hA : IsPolytope A) (F : polytopeFaces A hA) :
    F.val = exposedFace A (faceRepresentative A hA F).val :=
  (exists_unitNormal_of_mem_polytopeFaces F.property).choose_spec

def polytopeNormals (A : Body n) (hA : IsPolytope A) : Finset (Sphere n) := by
  classical
  exact Finset.univ.image (faceRepresentative A hA)

theorem mem_polytopeNormals_of_area_ne_zero (A B : Body (m+1)) (hA : IsPolytope A)
    (h₀ : (0 : Space (m+1)) ∈ interior (B : Set _)) (refines : faceRefines A B)
    (u : Sphere (m+1)) (ha : exposedFaceArea B u ≠ 0) : u ∈ polytopeNormals A hA := by
  classical
  let F : polytopeFaces A hA := ⟨exposedFace A u.val,mem_polytopeFaces.mpr ⟨u.val,normal_nonzero u,rfl⟩⟩
  have he := unitNormal_eq_of_face_area_ne_zero B h₀
    (refines _ _ (faceRepresentative_spec A hA F)) ha
  exact Finset.mem_image.mpr ⟨F,Finset.mem_univ _,he.symm⟩

theorem sum_faces_eq_sum_polytopeNormals {K A : Body (m+1)} (hK : IsPolytope K)
    (hA : IsPolytope A) (p : (F : polytopeFaces K hK) → Sphere (m+1))
    (hp : ∀ F, F.val = exposedFace K (p F).val) (f : Sphere (m+1) → ℝ)
    (hf : ∀ u, f u ≠ 0 → ∃ B : Body (m+1),
      (0 : Space (m+1)) ∈ interior (B : Set _) ∧ faceRefines K B ∧ faceRefines A B ∧
        exposedFaceArea B u ≠ 0) :
    ∑ F, f (p F) = ∑ u ∈ polytopeNormals A hA, f u := by
  classical
  let S := Finset.univ.image p
  let T := polytopeNormals A hA
  have inj : Function.Injective p := by
    intro i j he
    exact Subtype.ext ((hp i).trans ((congrArg (fun u : Sphere (m+1) => exposedFace K u.val) he).trans (hp j).symm))
  have hs : ∀ u, f u ≠ 0 → u ∈ S ∧ u ∈ T := by
    intro u h
    obtain ⟨B,h₀,rK,rA,ha⟩ := hf u h
    let F : polytopeFaces K hK := ⟨exposedFace K u.val,mem_polytopeFaces.mpr ⟨u.val,normal_nonzero u,rfl⟩⟩
    have he : u = p F := unitNormal_eq_of_face_area_ne_zero B h₀ (rK _ _ (hp F)) ha
    exact ⟨Finset.mem_image.mpr ⟨F,Finset.mem_univ _,he.symm⟩,mem_polytopeNormals_of_area_ne_zero _ _ hA h₀ rA u ha⟩
  calc
    _ = ∑ u ∈ S, f u := (Finset.sum_image (fun i _ j _ e => inj e)).symm
    _ = ∑ u ∈ S ∩ T, f u := (Finset.sum_subset Finset.inter_subset_left (by
      intro u hu hn
      by_contra h
      exact hn (Finset.mem_inter.mpr (hs u h)))).symm
    _ = _ := Finset.sum_subset Finset.inter_subset_right (by
      intro u hu hn
      by_contra h
      exact hn (Finset.mem_inter.mpr (hs u h)))

theorem bodyVolume_le_add (K L : Body n) : bodyVolume K ≤ bodyVolume (K+L) := by
  obtain ⟨x,hx⟩ := L.nonempty
  rw [← bodyVolume_add_point K x]
  exact measureReal_mono (show (K+pointBody x : Body n) ≤ K+L by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    obtain rfl : b = x := hb
    exact Set.add_mem_add ha hx) (K+L).isCompact.measure_ne_top

theorem volumeDifferences_eq_zero_of_sum_null (D : List (Body n)) (K : Body n)
    (hz : bodyVolume (K+D.sum) = 0) : volumeDifferences D K = 0 := by
  induction D generalizing K with
  | nil => simpa [volumeDifferences] using hz
  | cons a s ih =>
    change volumeDifferences s (K+a) - volumeDifferences s K = 0
    have big : bodyVolume (K+a+s.sum) = 0 := by simpa [add_assoc] using hz
    have small := bodyVolume_le_add (K+s.sum) a
    rw [add_right_comm,big] at small
    rw [ih _ big,ih _ (small.antisymm ENNReal.toReal_nonneg),sub_self]

theorem mixedVolume_eq_zero_of_sum_null (D : Fin n → Body n) (hz : bodyVolume (∑ i, D i) = 0) :
    mixedVolume D = 0 := by
  have hn : bodyVolume (0+(List.ofFn D).sum) = 0 := by simpa [Fin.sum_ofFn] using hz
  simp [mixedVolume, volumeDifferences_eq_zero_of_sum_null _ _ hn]

@[simp] theorem projectedFace_zero (u : Sphere (m+1)) : projectedFace 0 u = 0 := by
  apply SetLike.coe_injective
  ext x
  change (∃ a ∈ exposedFace (0 : Body (m+1)) u.val, _ = x) ↔ x = 0
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain rfl : a = 0 := ha.1
    exact map_zero _
  · rintro rfl
    exact ⟨0,⟨rfl,by simp⟩,map_zero _⟩

theorem projectedFace_sum {ι : Type*} (I : Finset ι) (C : ι → Body (m+1)) (u : Sphere (m+1)) :
    projectedFace (∑ i ∈ I, C i) u = ∑ i ∈ I, projectedFace (C i) u := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,projectedFace_add,ih]

theorem mixed_face_weight_supported (Q : Body (m+1)) (C : Fin m → Body (m+1))
    (hA : IsPolytope (Q + ∑ i, C i)) (h₀ : (0 : Space (m+1)) ∈ interior ((Q + ∑ i, C i : Body (m+1)) : Set _))
    (u : Sphere (m+1)) (hw : mixedVolume (fun i => projectedFace (C i) u) ≠ 0) :
    u ∈ polytopeNormals (Q + ∑ i, C i) hA := by
  apply mem_polytopeNormals_of_area_ne_zero _ _ hA h₀ (faceRefines.refl _) u
  intro hz
  apply hw
  apply mixedVolume_eq_zero_of_sum_null
  have hle := bodyVolume_le_add (projectedFace (∑ i, C i) u) (projectedFace Q u)
  rw [add_comm (projectedFace (∑ i, C i) u) (projectedFace Q u),← projectedFace_add,
    projectedFace_volume (Q + ∑ i, C i) u,hz,projectedFace_sum] at hle
  exact hle.antisymm ENNReal.toReal_nonneg

theorem finiteMeasure_of_face_weights (S : Finset (Sphere n)) (w : Sphere n → ℝ)
    (hw : ∀ u ∈ S, 0 ≤ w u) :
    ∃ μ : FiniteMeasure (Sphere n), ∀ P : Body n,
      ∫ u, sphereSupport P u ∂μ = ∑ u ∈ S, h P u.val * w u := by
  classical
  let α (u : Sphere n) := Real.toNNReal (w u)
  let atom (u : Sphere n) : FiniteMeasure (Sphere n) := α u • ⟨Measure.dirac u,inferInstance⟩
  refine ⟨∑ u ∈ S, atom u,fun P => ?_⟩
  rw [FiniteMeasure.toMeasure_sum]
  have hint (u : Sphere n) : Integrable (sphereSupport P) (atom u : Measure _) := by
    exact (integrable_dirac (by simp)).smul_measure_nnreal
  rw [integral_finsetSum_measure (fun u _ => hint u)]
  apply Finset.sum_congr rfl
  intro u hu
  change (∫ v, sphereSupport P v ∂(α u • Measure.dirac u)) = _
  rw [integral_smul_nnreal_measure,integral_dirac]
  change (Real.toNNReal (w u) : ℝ) * h P u.val = _
  rw [Real.coe_toNNReal _ (hw u hu),mul_comm]

theorem tendsto_smul_body_zero (Q : Body n) :
    Filter.Tendsto (fun t : ℝ => t • Q) (𝓝 0) (𝓝 0) := by
  obtain ⟨R,hR,hb⟩ := Q.isBounded.exists_pos_norm_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hR)] with t ht
  have ht' : ‖t‖ < ε/R := by simpa [Real.norm_eq_abs,Metric.mem_ball] using ht
  have hlt := (lt_div_iff₀ hR).mp ht'
  apply lt_of_le_of_lt _ hlt
  apply Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (norm_nonneg _) hR.le)
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨0,rfl,?_⟩
    simpa [dist_zero_right,norm_smul] using mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg t)
  · intro y hy
    obtain rfl : y = 0 := hy
    obtain ⟨x,hx⟩ := Q.nonempty
    refine ⟨t • x,Set.smul_mem_smul_set hx,?_⟩
    simpa [dist_zero_left,norm_smul] using mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg t)

private theorem continuous_volumeDifferences_base (D : List (Body n)) :
    Continuous (volumeDifferences D) := by
  induction D with
  | nil => exact continuous_bodyVolume n
  | cons a s ih =>
    exact (ih.comp ((continuous_body_add n).comp (continuous_id.prodMk (continuous_const (y := a))))).sub ih

theorem remove_auxiliary_base (Q P : Body (m+1)) (C : Fin m → Body (m+1)) (value : ℝ)
    (h : ∀ t : ℝ, 0 < t → volumeDifferences (List.ofFn C) (t • Q + P) -
      volumeDifferences (List.ofFn C) (t • Q) = value) :
    ((m+1).factorial : ℝ) * mixedVolume (Fin.cons P C) = value := by
  let F (B : Body (m+1)) := volumeDifferences (List.ofFn C) (B+P) - volumeDifferences (List.ofFn C) B
  have hc : Continuous F := (continuous_volumeDifferences_base _).comp
    ((continuous_body_add _).comp (continuous_id.prodMk continuous_const)) |>.sub
      (continuous_volumeDifferences_base _)
  have lim := hc.continuousAt.tendsto.comp ((tendsto_smul_body_zero Q).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have eqv : F 0 = value := tendsto_nhds_unique lim
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht using (h t ht).symm))
  unfold mixedVolume
  rw [List.ofFn_cons]
  change _ * (F 0 / _) = value
  rw [eqv]
  field_simp

end AFEquality
end
end

/- AFSupportDetermination -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/SupportDetermination.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_active_exposes_vertex (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b) {x : Space n} (hx : x ∈ K)
    (separate : Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫)) :
    exposedFace K (∑ i ∈ activeSet u b x, u i) = {x} := by
  classical
  let A := activeSet u b x
  let w := ∑ i ∈ A, u i
  have eqb (i : ι) (hi : i ∈ A) : ⟪u i,x⟫ = b i := (Finset.mem_filter.mp hi).2
  have eqv : ⟪w,x⟫ = ∑ i ∈ A, b i := by
    rw [sum_inner]
    exact Finset.sum_congr rfl eqb
  have bound (y : Space n) (hy : y ∈ K) : ⟪w,y⟫ ≤ ⟪w,x⟫ := by
    rw [eqv, sum_inner]
    exact Finset.sum_le_sum fun i _ => (he ▸ hy : y ∈ supportRegion u b) i
  have hw : ⟪w,x⟫ = h K w := le_antisymm (le_support K (innerSL ℝ w) hx) ((support_le K _).2 bound)
  ext y
  constructor
  · intro hy
    have heq : ⟪w,y⟫ = ⟪w,x⟫ := hy.2.trans hw.symm
    have hsum : ∑ i ∈ A, (b i-⟪u i,y⟫) = 0 := by
      rw [Finset.sum_sub_distrib, ← sum_inner, heq, eqv, sub_self]
    have nonneg (i) (_ : i ∈ A) : 0 ≤ b i-⟪u i,y⟫ :=
      sub_nonneg.mpr ((he ▸ hy.1 : y ∈ supportRegion u b) i)
    apply separate
    funext i
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nonneg).mp hsum i i.property)).symm.trans
      (eqb i i.property).symm
  · rintro rfl
    exact ⟨hx,hw⟩

private theorem exposed_singleton_add_ray (K : Body n) {w v x : Space n}
    (hw : exposedFace K w = {x}) (hv : x ∈ exposedFace K v) {t : ℝ} (ht : 0 ≤ t) :
    exposedFace K (w+t • v) = {x} := by
  have hx : x ∈ exposedFace K w := hw ▸ mem_singleton _
  have bound (y : Space n) (hy : y ∈ K) : ⟪w+t • v,y⟫ ≤ ⟪w+t • v,x⟫ := by
    simp only [inner_add_left,real_inner_smul_left,hx.2,hv.2]
    exact add_le_add (le_support K (innerSL ℝ w) hy)
      (mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ v) hy) ht)
  have ha : ⟪w+t • v,x⟫ = h K (w+t • v) :=
    le_antisymm (le_support K (innerSL ℝ (w+t • v)) hx.1) ((support_le K _).2 bound)
  ext y
  constructor
  · intro hy
    have h := hy.2.trans ha.symm
    simp only [inner_add_left,real_inner_smul_left] at h
    rw [← hw]
    refine ⟨hy.1, le_antisymm (le_support K (innerSL ℝ w) hy.1) ?_⟩
    have H := mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ v) hy.1) ht
    change t * ⟪v,y⟫ ≤ t * AFEquality.h K v at H
    rw [← hv.2] at H
    rw [← hx.2]
    linarith
  · rintro rfl
    exact ⟨hx.1,ha⟩

theorem coarse_face_contains_vertex_normal_cone (K P : Body n) {w x : Space n}
    (href : faceRefines K P) (hvert : exposedFace K w = {x})
    {y : Space n} (hy : y ∈ exposedFace P w) {v : Space n} (hx : x ∈ exposedFace K v) :
    y ∈ exposedFace P v := by
  refine ⟨hy.1, le_antisymm (le_support P (innerSL ℝ v) hy.1) ?_⟩
  obtain ⟨z,hz⟩ := exposedFace_nonempty P v
  by_contra! he
  change ⟪v,y⟫ < h P v at he
  let d := h P v - ⟪v,y⟫
  have hd : 0 < d := sub_pos.mpr he
  let a := ⟪w,y⟫ - ⟪w,z⟫
  have ha : 0 ≤ a := sub_nonneg.mpr (hy.2 ▸ le_support P (innerSL ℝ w) hz.1)
  let t := (a+1)/d
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have equal := href w (w+t • v) (hvert.trans (exposed_singleton_add_ray K hvert hx ht).symm)
  have hyy : y ∈ exposedFace P (w+t • v) := equal ▸ hy
  have H := le_support P (innerSL ℝ (w+t • v)) hz.1
  change ⟪w+t • v,z⟫ ≤ h P (w+t • v) at H
  rw [← hyy.2] at H
  simp only [inner_add_left,real_inner_smul_left,hz.2] at H
  have cancel : t*d = a+1 := div_mul_cancel₀ _ hd.ne'
  dsimp only [d,a] at cancel
  linarith only [H, cancel, mul_sub t (h P v) ⟪v,y⟫]

theorem eq_of_support_on_simple_fan (K P Q : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (hp : faceRefines K P) (hq : faceRefines K Q)
    (hh : ∀ i, h K (u i) = b i → h P (u i) = h Q (u i)) : P = Q := by
  classical
  apply support_injective
  funext f
  let v := (InnerProductSpace.toDual ℝ (Space n)).symm f
  have hv : innerSL ℝ v = f := ContinuousLinearMap.ext fun y =>
    (InnerProductSpace.toDual_symm_apply (x := y) (y := f))
  rw [← hv]
  let F := exposedFace K v
  have hF := isExposed_exposedFace K v
  obtain ⟨x,hx⟩ := (hF.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K v)
  have xext := hF.isExtreme.extremePoints_subset_extremePoints hx
  let w := ∑ i ∈ activeSet u b x, u i
  have hw := sum_active_exposes_vertex K u b he hx.1.1 (simple x xext)
  obtain ⟨p,hp'⟩ := exposedFace_nonempty P w
  obtain ⟨q,hq'⟩ := exposedFace_nonempty Q w
  have hpoint : p = q := by
    apply simple x xext
    funext i
    have hei : ⟪u i,x⟫ = b i := (Finset.mem_filter.mp i.property).2
    have hi : h K (u i) = b i := le_antisymm
      ((support_le K _).mpr fun y hy => (he ▸ hy : y ∈ supportRegion u b) i)
      (hei ▸ le_support K (innerSL ℝ (u i)) hx.1.1)
    have xi : x ∈ exposedFace K (u i) := ⟨hx.1.1,hei.trans hi.symm⟩
    exact (coarse_face_contains_vertex_normal_cone K P hp hw hp' xi).2.trans
      ((hh i hi).trans (coarse_face_contains_vertex_normal_cone K Q hq hw hq' xi).2.symm)
  have pp := (coarse_face_contains_vertex_normal_cone K P hp hw hp' hx.1).2
  have qq := (coarse_face_contains_vertex_normal_cone K Q hq hw hq' hx.1).2
  exact pp.symm.trans (hpoint ▸ qq)

theorem supportRegion_of_coarser_fan (K P : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (hp : faceRefines K P) : (P : Set _) = supportRegion u (fun i => h P (u i)) := by
  classical
  ext z
  constructor
  · exact fun hz i => le_support P (innerSL ℝ (u i)) hz
  · intro hz
    apply (mem_iff_le_support P z).mpr
    intro f
    let v := (InnerProductSpace.toDual ℝ (Space n)).symm f
    have hv : innerSL ℝ v = f := ContinuousLinearMap.ext fun y =>
      (InnerProductSpace.toDual_symm_apply (x := y) (y := f))
    rw [← hv]
    let F := exposedFace K v
    have hF := isExposed_exposedFace K v
    obtain ⟨x,hx⟩ := (hF.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K v)
    have xext := hF.isExtreme.extremePoints_subset_extremePoints hx
    let w := ∑ i ∈ activeSet u b x, u i
    have hw := sum_active_exposes_vertex K u b he hx.1.1 (simple x xext)
    obtain ⟨p,ph⟩ := exposedFace_nonempty P w
    have px (i) (hi : ⟪u i,x⟫ = b i) : ⟪u i,p⟫ = h P (u i) := by
      have hi' : h K (u i) ≤ b i := (support_le K _).mpr fun y hy => (he ▸ hy : y ∈ supportRegion u b) i
      exact (coarse_face_contains_vertex_normal_cone K P hp hw ph
        ⟨hx.1.1, le_antisymm (le_support K (innerSL ℝ (u i)) hx.1.1) (hi ▸ hi')⟩).2
    have vbound (y : Space n) (hy : y ∈ supportRegion u b) : ⟪v,y⟫ ≤ ⟪v,x⟫ := by
      rw [← he] at hy
      exact hx.1.2 ▸ le_support K (innerSL ℝ v) hy
    have bound := transfer_supporting_normal u (he ▸ hx.1.1 : x ∈ supportRegion u b) px v vbound z hz
    exact bound.trans_eq (coarse_face_contains_vertex_normal_cone K P hp hw ph hx.1).2

end AFEquality.FacetMatrix
end
end

/- AFSupportPerturbation -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/SupportPerturbation.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality.FacetMatrix

open Set Filter
open scoped Topology RealInnerProductSpace Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem vertex_continuation (u : ι → Space n) (h : ι → ℝ) (x : Space n)
    (hx : x ∈ supportRegion u h)
    (simple : Function.Bijective (fun y : Space n => fun i : activeSet u h x => ⟪u i,y⟫)) :
    ∃ V : (ι → ℝ) → Space n, Continuous V ∧ V h = x ∧
      (∀ b i, ⟪u i,x⟫ = h i → ⟪u i,V b⟫ = b i) ∧
      ∀ᶠ b in 𝓝 h, V b ∈ supportRegion u b := by
  classical
  let I := activeSet u h x
  let E : Space n →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (innerSL ℝ (u i)).toLinearMap
  let e := LinearEquiv.ofBijective E simple
  let V := fun b : ι → ℝ => e.symm (fun j : I => b j)
  have hV : Continuous V := e.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_pi fun i : I => continuous_apply (i:ι))
  have base : V h = x := by
    apply e.injective
    rw [show e (V h) = _ from e.apply_symm_apply _]
    exact funext fun i => (Finset.mem_filter.mp i.property).2.symm
  have contact (b : ι → ℝ) (i : ι) (hi : ⟪u i,x⟫ = h i) : ⟪u i,V b⟫ = b i :=
    congrFun (e.apply_symm_apply (fun j : I => b j)) ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨V,hV,base,contact,eventually_all.2 fun i => ?_⟩
  by_cases hi : ⟪u i,x⟫ = h i
  · exact Eventually.of_forall fun b => (contact b i hi).le
  · have hi' : ⟪u i,V h⟫ < h i := base ▸ lt_of_le_of_ne (hx i) hi
    have cont : Continuous (fun b => ⟪u i,V b⟫) := continuous_const.inner hV
    exact Eventually.mono ((isOpen_lt cont (continuous_apply i)).mem_nhds hi') fun _ hb => le_of_lt hb

private theorem exists_touching_vertex (K : Body n) (w : Space n) :
    ∃ x ∈ (K : Set (Space n)).extremePoints ℝ, ⟪w,x⟫ = AFEquality.h K w := by
  have hF := isExposed_exposedFace K w
  obtain ⟨x,hx⟩ := (hF.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K w)
  exact ⟨x,hF.isExtreme.extremePoints_subset_extremePoints hx,hx.1.2⟩

theorem eventually_realize_support_heights (K : Body n) (u : ι → Space n) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) (hK : (K : Set (Space n)) = supportRegion u h) (hpoly : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u h x => ⟪u i,y⟫)) :
    ∀ᶠ b in 𝓝 h, ∃ R : Body n, (R : Set (Space n)) = supportRegion u b ∧ IsPolytope R ∧
      (0 : Space n) ∈ interior (R : Set _) ∧ faceRefines K R ∧ faceRefines R K ∧
      ∀ i, AFEquality.h K (u i) = h i → AFEquality.h R (u i) = b i := by
  classical
  let E := (K : Set (Space n)).extremePoints ℝ
  have hE : E.Finite := by
    dsimp only [E]
    rw [hK]
    exact finite_extremePoints_supportRegion u h
  letI : Fintype E := hE.fintype
  have continuation (x : E) := vertex_continuation u h x.val (hK ▸ x.property.1) (simple _ x.property)
  choose V cont base contact nearby using continuation
  have allnear : ∀ᶠ b in 𝓝 h, ∀ x : E, V x b ∈ supportRegion u b := eventually_all.2 nearby
  have hn := eventually_normal_cones_refine u h hh (hK ▸ K.isCompact)
  have height : ∀ᶠ b : ι → ℝ in 𝓝 h, ∀ i, 0 < b i ∧ b i < 2*h i := by
    apply eventually_all.2
    intro i
    have h1 : ∀ᶠ b : ι → ℝ in 𝓝 h, 0 < b i := (isOpen_lt continuous_const (continuous_apply i)).mem_nhds (hh i)
    have h2 : ∀ᶠ b : ι → ℝ in 𝓝 h, b i < 2*h i := (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (by dsimp; linarith [hh i])
    exact h1.and h2
  filter_upwards [allnear,hn,height] with b hb hcone hheight
  have h0 : (0 : Space n) ∈ interior (supportRegion u b) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply eventually_all.2
    intro i
    have H : ∀ᶠ x : Space n in 𝓝 0, ⟪u i,x⟫ < b i :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hheight i])
    exact H.mono fun _ hx => hx.le
  have hc : IsCompact (supportRegion u b) := by
    have hk : IsCompact (supportRegion u h) := hK ▸ K.isCompact
    apply (hk.image (show Continuous (fun x : Space n => (2:ℝ) • x) by fun_prop)).of_isClosed_subset (supportRegion_isClosed u b)
    intro x hx
    refine ⟨(2:ℝ)⁻¹ • x,?_,by simp [smul_smul]⟩
    intro i
    rw [real_inner_smul_right]
    linarith [hx i,(hheight i).2]
  let R : Body n := ⟨_,convex_supportRegion u b,hc,⟨0,interior_subset h0⟩⟩
  have hR : IsPolytope R := isPolytope_of_supportRegion R u b rfl
  refine ⟨R,rfl,hR,h0,face_equality_of_vertex_cones K R hpoly ?_,face_equality_of_vertex_cones R K hR ?_,?_⟩
  · intro x hx
    let e : E := ⟨x,hx⟩
    refine ⟨V e b,hb e,?_⟩
    change ∀ v, (∀ z ∈ (K : Set _), ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,V e b⟫
    rw [hK]
    exact transfer_supporting_normal u (hK ▸ hx.1) (contact e b)
  · intro x hx
    change ∃ y ∈ (K : Set _), ∀ v : Space n, (∀ z ∈ supportRegion u b, ⟪v,z⟫ ≤ ⟪v,x⟫) → ∀ z ∈ (K : Set _), ⟪v,z⟫ ≤ ⟪v,y⟫
    rw [hK]
    exact hcone x hx.1
  · intro i hi
    obtain ⟨x,hx,he⟩ := exists_touching_vertex K (u i)
    let e : E := ⟨x,hx⟩
    have H := le_support R (innerSL ℝ (u i)) (hb e)
    change ⟪u i,V e b⟫ ≤ _ at H
    rw [contact e b i (he.trans hi)] at H
    exact le_antisymm ((support_le R _).2 fun z hz => (show z ∈ supportRegion u b from hz) i) H

theorem signed_support_realization (K : Body n) (u : ι → Space n) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i) (hK : (K : Set (Space n)) = supportRegion u h) (hpoly : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u h x => ⟪u i,y⟫)) (v : ι → ℝ) :
    ∃ (R : Body n) (a : ℝ), 0 < a ∧ IsPolytope R ∧ faceRefines K R ∧ faceRefines R K ∧
      ∀ i, AFEquality.h K (u i) = h i → AFEquality.h R (u i) = v i + a*h i := by
  have H := eventually_realize_support_heights K u h hh hK hpoly simple
  have hc : Continuous (fun t : ℝ => fun i => h i + t*v i) := by fun_prop
  have lim : Tendsto (fun t : ℝ => fun i => h i+t*v i) (𝓝[>] 0) (𝓝 h) := by
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,R,_,hR,_,hKR,hRK,he⟩ := (hpos.and (lim.eventually H)).exists
  have hti := inv_pos.mpr ht
  refine ⟨t⁻¹ • R,t⁻¹,hti,hR.smul _,hKR.smul hti.le,?_,?_⟩
  · intro p q hEq
    apply hRK p q
    rw [exposedFace_smul_body _ _ hti, exposedFace_smul_body _ _ hti] at hEq
    have h' := congrArg (fun S : Set (Space n) => t • S) hEq
    simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] using h'
  · intro i hi
    rw [h_smul hti.le, he i hi]
    field_simp
    ring

end AFEquality.FacetMatrix
end
end

/- AFSupportLinear -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/SupportLinear.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace Pointwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem conic_sum_value (f : Body n → ℝ) (f0 : f 0 = 0)
    (fa : ∀ P Q, f (P+Q) = f P + f Q)
    (fs : ∀ (c : ℝ), 0 ≤ c → ∀ P, f (c • P) = c * f P)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (X : ι → Body n) :
    f (∑ i ∈ s, w i • X i) = ∑ i ∈ s, w i * f (X i) := by
  induction s using Finset.induction_on with
  | empty => simp [f0]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, fa, fs _ (hw i), ih]

theorem exists_support_basis (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (he : (K : Set _) = supportRegion u b) (hk : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫)) :
    ∃ (X : ι → Body n) (a : ι → ℝ), (∀ i, 0 < a i) ∧ (∀ i, IsPolytope (X i)) ∧
      (∀ i, faceRefines K (X i) ∧ faceRefines (X i) K) ∧
      ∀ i j, h K (u j) = b j → h (X i) (u j) = (if j=i then 1 else 0) + a i * b j := by
  choose X a ha hx hkr hrk coords using fun i : ι =>
    signed_support_realization K u b hb he hk simple (fun j => if j=i then 1 else 0)
  exact ⟨X,a,ha,hx,fun i => ⟨hkr i,hrk i⟩,coords⟩

theorem value_from_support_basis (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (X : ι → Body n) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, faceRefines K (X i))
    (coords : ∀ i j, h K (u j) = b j → h (X i) (u j) = (if j=i then 1 else 0) + a i * b j)
    (f : Body n → ℝ) (f0 : f 0 = 0) (fa : ∀ P Q, f (P+Q) = f P + f Q)
    (fs : ∀ (c : ℝ), 0 ≤ c → ∀ P, f (c • P) = c * f P) (P : Body n) (hP : faceRefines K P) :
    f P = ∑ i, h P (u i) * (f (X i) - a i * f K) := by
  classical
  let v := fun i => h P (u i)
  let p := fun i => max (v i) 0
  let q := fun i => max (-v i) 0
  have hp (i) : 0 ≤ p i := le_max_right _ _
  have hq (i) : 0 ≤ q i := le_max_right _ _
  have diff (i) : p i - q i = v i := by
    by_cases h : 0 ≤ v i <;> simp [p,q,le_of_not_ge, *]
  let B := fun w : ι → ℝ => ∑ i, w i • X i
  let A := fun w : ι → ℝ => ∑ i, w i * a i
  have pos (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : 0 ≤ A w :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ha i)
  have ref (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : faceRefines K (B w) :=
    faceRefines.sum _ _ fun i _ => (hr i).smul (hw i)
  have supp (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (j : ι) (ht : h K (u j) = b j) :
      h (B w) (u j) = w j + A w * b j := by
    trans ∑ i, w i * h (X i) (u j)
    · exact conic_sum_value (fun Q => h Q (u j)) (h_zero _) (fun _ _ => h_add ..)
        (fun c hc Q => h_smul hc Q (u j)) Finset.univ w hw X
    simp only [coords _ _ ht, mul_add, Finset.sum_add_distrib, A, Finset.sum_mul, mul_assoc]
    congr 1
    simp [mul_ite]
  have bodies : P + B q + A p • K = B p + A q • K := by
    apply eq_of_support_on_simple_fan K _ _ u b he simple
      ((hP.add (ref q hq)).add ((faceRefines.refl K).smul (pos p hp)))
      ((ref p hp).add ((faceRefines.refl K).smul (pos q hq)))
    intro j hj
    rw [h_add, h_add, h_add, h_smul (pos p hp), h_smul (pos q hq), supp p hp j hj, supp q hq j hj, hj]
    change v j + _ + _ = _
    linarith only [diff j]
  have H := congrArg f bodies
  simp only [fa, fs _ (pos p hp), fs _ (pos q hq), B, conic_sum_value f f0 fa fs _ p hp X,
    conic_sum_value f f0 fa fs _ q hq X] at H
  rw [show (∑ i, h P (u i)*(f (X i)-a i*f K)) =
    (∑ i, p i*f (X i))-(∑ i, q i*f (X i)) - A p*f K + A q*f K by
      simp only [A,Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        change v i * _ = _
        rw [← diff i]
        ring]
  linarith only [H]

theorem exists_minkowski_complement_on_simple_fan (K P : Body n) (u : ι → Space n) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (he : (K : Set _) = supportRegion u b) (hk : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (href : faceRefines K P) :
    ∃ (c : ℝ) (T : Body n), 0 < c ∧ IsPolytope T ∧ faceRefines K T ∧ P+T = c • K := by
  obtain ⟨T,c,hc,poly,ref,_,hv⟩ := signed_support_realization K u b hb he hk simple
    (fun i => -h P (u i))
  refine ⟨c,T,hc,poly,ref,eq_of_support_on_simple_fan K _ _ u b he (fun x hx => (simple x hx).1)
    (href.add ref) ((faceRefines.refl K).smul hc.le) ?_⟩
  intro j hj
  rw [h_add,h_smul hc.le,hv j hj,hj]
  ring

end AFEquality.FacetMatrix
end
end

/- AFPolytopalDifferences -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/PolytopalDifferences.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
open MeasureTheory
namespace AFEquality

theorem volumeDifferences_at_base {m : ℕ} (B A : Body (m+1)) (C : Fin m → Body (m+1)) :
    volumeDifferences (A :: List.ofFn C) B =
      ((m+1).factorial : ℝ) *
        (mixedVolume (Fin.cons (B+A) C) - mixedVolume (Fin.cons B C)) := by
  have hfac : ((m+1).factorial : ℝ) ≠ 0 := by positivity
  simp only [mixedVolume, List.ofFn_cons, volumeDifferences, List.foldr_cons, fwdDiff, zero_add]
  field_simp
  ring

theorem volumeDifferences_base_of_area {m : ℕ} {C : Fin m → Body (m+1)}
    {μ : Measure (Sphere (m+1))} (hμ : IsMixedAreaMeasure C μ) (B A : Body (m+1)) :
    volumeDifferences (A :: List.ofFn C) B =
      ((m+1).factorial : ℝ) * mixedVolume (Fin.cons A C) := by
  letI := hμ.1
  have hI (K : Body (m+1)) : Integrable (sphereSupport K) μ :=
    (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (∫ u, sphereSupport (B+A) u ∂μ) =
      (∫ u, sphereSupport B u ∂μ) + ∫ u, sphereSupport A u ∂μ := by
    change (∫ u : Sphere (m+1), h (B+A) u.val ∂μ) = _
    simp_rw [h_add]
    exact integral_add (hI B) (hI A)
  simp only [hμ.2] at hsum
  have hd : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← mul_add, mul_right_inj' hd] at hsum
  rw [volumeDifferences_at_base, hsum, add_sub_cancel_left]

theorem volumeDifferences_base_of_polytope_tests {m : ℕ} (C : Fin m → Body (m+1))
    (μ : FiniteMeasure (Sphere (m+1))) (h : ∀ K : Body (m+1), IsPolytope K →
      (∫ u, sphereSupport K u ∂μ) = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons K C))
    (B A : Body (m+1)) : volumeDifferences (A :: List.ofFn C) B =
      ((m+1).factorial : ℝ) * mixedVolume (Fin.cons A C) :=
  volumeDifferences_base_of_area (isMixedAreaMeasure_of_polytope_tests μ h) B A

theorem mixedVolume_mono_of_area {m : ℕ} {C : Fin m → Body (m+1)}
    {μ : Measure (Sphere (m+1))} (hμ : IsMixedAreaMeasure C μ)
    {K L : Body (m+1)} (hKL : (K : Set (Space (m+1))) ⊆ L) :
    mixedVolume (Fin.cons K C) ≤ mixedVolume (Fin.cons L C) := by
  letI := hμ.1
  have hI (B : Body (m+1)) : Integrable (sphereSupport B) μ :=
    (sphereSupport B).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H := integral_mono (hI K) (hI L) fun u => (support_le K (innerSL ℝ u.val)).mpr
    fun _ hx => le_support L _ (hKL hx)
  rw [hμ.2, hμ.2] at H
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < ((m+1 : ℕ) : ℝ))).mp H

theorem mixedVolume_nonneg_of_area {m : ℕ} {C : Fin m → Body (m+1)}
    {μ : Measure (Sphere (m+1))} (hμ : IsMixedAreaMeasure C μ) (K : Body (m+1)) :
    0 ≤ mixedVolume (Fin.cons K C) := by
  obtain ⟨x, hx⟩ := K.nonempty
  have hs : (pointBody x : Set (Space (m+1))) ⊆ K := Set.singleton_subset_iff.mpr hx
  have h := mixedVolume_mono_of_area hμ hs
  rw [mixedVolume_point (Ks := Fin.cons (pointBody x) C) 0 x (Fin.cons_zero ..)] at h
  exact h

theorem integrated_projected_differences {m : ℕ} (A : Body (m+2))
    (C : Fin m → Body (m+2)) (π : Body (m+2) → Body (m+1))
    {μ : Measure (Sphere (m+1))} (hμ : IsMixedAreaMeasure (π ∘ C) μ)
    (B : ℝ → Body (m+1)) (s t : ℝ) :
    (∫ r in s..t, volumeDifferences ((A :: List.ofFn C).map π) (B r)) =
      (t-s) * ((m+1).factorial : ℝ) * mixedVolume (Fin.cons (π A) (π ∘ C)) := by
  simp only [List.map_cons, List.map_ofFn]
  simp_rw [volumeDifferences_base_of_area hμ]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc]

theorem volumeDifferences_shell {m : ℕ} {ι : Type*} [Fintype ι]
    (P : Body (m+1)) (s t : ℝ) (D : Set (Body (m+1))) (w : ι → ℝ)
    (π : ι → Body (m+1) → Body m)
    (hπ : ∀ i K A, π i (K+A) = π i K + π i A)
    (hI : ∀ K ∈ D, ∀ i, IntervalIntegrable (fun r : ℝ => bodyVolume (π i (K+r • P))) volume s t)
    (hV : ∀ K ∈ D, bodyVolume (K+t • P) - bodyVolume (K+s • P) =
      ∑ i, w i * ∫ r in s..t, bodyVolume (π i (K+r • P))) :
    ∀ (L : List (Body (m+1))), (∀ K ∈ D, ∀ A ∈ L, K+A ∈ D) → ∀ K ∈ D,
      (∀ i, IntervalIntegrable
        (fun r : ℝ => volumeDifferences (L.map (π i)) (π i (K+r • P))) volume s t) ∧
      volumeDifferences L (K+t • P) - volumeDifferences L (K+s • P) =
        ∑ i, w i * ∫ r in s..t, volumeDifferences (L.map (π i)) (π i (K+r • P)) := by
  intro L
  induction L with
  | nil => exact fun _ K hK => ⟨hI K hK, hV K hK⟩
  | cons A L ih =>
    intro hD K hK
    have hD' : ∀ B ∈ D, ∀ X ∈ L, B+X ∈ D :=
      fun B hB X hX => hD B hB X (List.mem_cons_of_mem A hX)
    obtain ⟨i₀,v₀⟩ := ih hD' K hK
    obtain ⟨i₁,v₁⟩ := ih hD' (K+A) (hD K hK A (List.mem_cons_self ..))
    have face (i : ι) (r : ℝ) :
        volumeDifferences ((A::L).map (π i)) (π i (K+r • P)) =
        volumeDifferences (L.map (π i)) (π i (K+A+r • P)) -
        volumeDifferences (L.map (π i)) (π i (K+r • P)) := by
      have eq : π i (K+r • P) + π i A = π i (K+A+r • P) := by
        rw [← hπ i (K+r • P) A, add_right_comm K (r • P) A]
      exact congrArg (fun X => volumeDifferences (L.map (π i)) X -
        volumeDifferences (L.map (π i)) (π i (K+r • P))) eq
    simp_rw [face]
    refine ⟨fun i => (i₁ i).sub (i₀ i), ?_⟩
    simp_rw [intervalIntegral.integral_sub (i₁ _) (i₀ _), mul_sub]
    rw [Finset.sum_sub_distrib, ← v₁, ← v₀]
    change (volumeDifferences L (K+t • P+A) - volumeDifferences L (K+t • P)) -
      (volumeDifferences L (K+s • P+A) - volumeDifferences L (K+s • P)) = _
    rw [add_right_comm K (t • P) A, add_right_comm K (s • P) A]
    abel

theorem mixedVolume_update_first {m : ℕ} (D : Fin (m+1) → Body (m+1)) (i : Fin (m+1))
    (P : Body (m+1)) :
    mixedVolume (Function.update D i P) =
      mixedVolume (Fin.cons P (Fin.tail (D ∘ Equiv.swap 0 i))) := by
  classical
  let σ := Equiv.swap 0 i
  have hs : σ 0 = i := Equiv.swap_apply_left 0 i
  rw [← mixedVolume_perm (Function.update D i P) σ]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Function.comp_apply, hs]
  · have hn : σ k.succ ≠ i := fun h => Fin.succ_ne_zero k (σ.injective (h.trans hs.symm))
    change Function.update D i P (σ k.succ) = D (σ k.succ)
    exact Function.update_of_ne hn _ _

end AFEquality
end
end

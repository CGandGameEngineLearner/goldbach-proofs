import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartAFAuxiliary
import Mathlib.Analysis.Normed.Affine.Convex

/- AFTranslations -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/Translations.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

namespace AFEquality

variable {k n : ℕ}

theorem differences_translate_slot (A : Body n) (Ks : List (Body n)) (v : Space n) :
    volumeDifferences ((A + pointBody v) :: Ks) = volumeDifferences (A :: Ks) := by
  funext P
  change volumeDifferences Ks (P+(A+pointBody v)) - volumeDifferences Ks P = _
  rw [← add_assoc, volumeDifferences_add_point]
  rfl

theorem afVolume_comm (K L : Body (k+2)) (C : Fin k → Body (k+2)) :
    afVolume K L C = afVolume L K C := by
  unfold afVolume mixedVolume
  simp only [List.ofFn_cons]
  rw [volumeDifferences_perm (List.Perm.swap _ _ _)]

@[simp] theorem afVolume_translate (K L : Body (k+2)) (C : Fin k → Body (k+2))
    (v : Space (k+2)) : afVolume (K + pointBody v) L C = afVolume K L C := by
  unfold afVolume mixedVolume
  simp only [List.ofFn_cons, differences_translate_slot]

@[simp] theorem afVolume_translate_right (K L : Body (k+2)) (C : Fin k → Body (k+2))
    (v : Space (k+2)) : afVolume K (L + pointBody v) C = afVolume K L C := by
  rw [afVolume_comm, afVolume_translate, afVolume_comm]

theorem translated_pair (L : Body (k+2)) (v : Space (k+2)) (C : Fin k → Body (k+2))
    (s : Set (Sphere (k+2))) :
    AFEqualityCase (L + pointBody v) L C ∧ EqualityOn C (L + pointBody v) L s := by
  constructor
  · simp [AFEqualityCase, pow_two]
  · refine ⟨1, zero_lt_one, v, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    simp [Set.EqOn]

end AFEquality
end

/- AFCenteredTests -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/CenteredTests.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Pointwise Topology

variable {n m : ℕ}

theorem exists_centered_polytope (n : ℕ) :
    ∃ Q : Body n, IsPolytope Q ∧ (0 : Space n) ∈ interior (Q : Set _) := by
  obtain ⟨b,hi,_⟩ := exists_mem_interior_convexHull_affineBasis
    (s := (univ : Set (Space n))) (x := (0 : Space n)) univ_mem
  let V := range b
  exact ⟨⟨convexHull ℝ V,convex_convexHull _ _,(finite_range b).isCompact_convexHull _,
    ⟨0,interior_subset hi⟩⟩,⟨V,finite_range b,rfl⟩,hi⟩

theorem isPolytope_pointBody (x : Space n) : IsPolytope (pointBody x) :=
  ⟨{x},finite_singleton _,(convexHull_singleton (𝕜 := ℝ) x).symm⟩

theorem mem_interior_body_add (K L : Body n) {x y : Space n} (hx : x ∈ K)
    (hy : y ∈ interior (L : Set _)) : x+y ∈ interior ((K+L : Body n) : Set _) :=
  subset_interior_add_right (Set.add_mem_add hx hy)

theorem smul_body_centered (Q : Body n) (hQ : (0 : Space n) ∈ interior (Q : Set _))
    {t : ℝ} (ht : 0 < t) : (0 : Space n) ∈ interior ((t • Q : Body n) : Set _) := by
  change (0 : Space n) ∈ interior (t • (Q : Set _))
  rw [interior_smul₀ ht.ne']
  simpa using (smul_mem_smul_set (a := t) hQ)

theorem mixedVolume_translate_first (P : Body (m+1)) (C : Fin m → Body (m+1)) (v : Space (m+1)) :
    mixedVolume (Fin.cons (P+pointBody v) C) = mixedVolume (Fin.cons P C) := by
  simp only [mixedVolume,List.ofFn_cons,differences_translate_slot]

theorem integral_point_eq_zero_of_centered_tests {C : Fin m → Body (m+1)}
    (μ : FiniteMeasure (Sphere (m+1))) (tests : ∀ P : Body (m+1), IsPolytope P →
      (0 : Space (m+1)) ∈ interior (P : Set _) → ∫ u, sphereSupport P u ∂μ =
        ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C)) (v : Space (m+1)) :
    ∫ u, sphereSupport (pointBody v) u ∂μ = 0 := by
  obtain ⟨Q,hQ,hQ₀⟩ := exists_centered_polytope (m+1)
  let V : Set (Space (m+1)) := {0,-v}
  have hvf : V.Finite := (finite_singleton _).insert _
  have hv0 : (0 : Space (m+1)) ∈ V := by simp [V]
  have hv1 : -v ∈ V := by simp [V]
  let H : Body (m+1) := ⟨convexHull ℝ V,convex_convexHull _ _,hvf.isCompact_convexHull _,
    ⟨0,subset_convexHull _ _ hv0⟩⟩
  have hh : IsPolytope H := ⟨V,hvf,rfl⟩
  let K := H+Q
  have hk₀ : (0 : Space (m+1)) ∈ interior (K : Set _) := by
    simpa only [K,add_zero] using mem_interior_body_add H Q (subset_convexHull ℝ V hv0) hQ₀
  have hkv : -v ∈ interior (K : Set _) := by
    simpa only [K,add_zero] using mem_interior_body_add H Q (subset_convexHull ℝ V hv1) hQ₀
  have hk' : (0 : Space (m+1)) ∈ interior ((K+pointBody v : Body (m+1)) : Set _) := by
    rw [add_comm K]
    simpa using mem_interior_body_add (pointBody v) K (x := v) rfl hkv
  have eq := (tests (K+pointBody v) ((hh.add hQ).add (isPolytope_pointBody _)) hk').trans
    ((congrArg (fun a : ℝ => ((m+1 : ℕ) : ℝ)*a) (mixedVolume_translate_first K C v)).trans
      (tests K (hh.add hQ) hk₀).symm)
  have integ (P : Body (m+1)) : Integrable (sphereSupport P) (μ : Measure _) :=
    (sphereSupport P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have add (u : Sphere _) : sphereSupport (K+pointBody v) u =
      sphereSupport K u + sphereSupport (pointBody v) u := h_add ..
  simp_rw [add] at eq
  rw [integral_add (integ _) (integ _)] at eq
  linarith

theorem isMixedAreaMeasure_of_centered_tests {C : Fin m → Body (m+1)}
    (μ : FiniteMeasure (Sphere (m+1))) (tests : ∀ P : Body (m+1), IsPolytope P →
      (0 : Space (m+1)) ∈ interior (P : Set _) → ∫ u, sphereSupport P u ∂μ =
        ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C)) : IsMixedAreaMeasure C μ := by
  obtain ⟨Q,hQ,hQ₀⟩ := exists_centered_polytope (m+1)
  let S := {P : Body (m+1) | ∫ u, sphereSupport P u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C)}
  have closed : IsClosed S := isClosed_eq
    ((continuous_sphere_integral (μ : Measure (Sphere (m+1)))).comp (lipschitz_sphereSupport (m+1)).continuous)
    (continuous_areaValue_body C)
  apply isMixedAreaMeasure_of_polytope_tests μ
  intro P hP
  obtain ⟨x,hx⟩ := P.nonempty
  have full (B : Body (m+1)) (hB : IsPolytope B) (hi : x ∈ interior (B : Set _)) : B ∈ S := by
    have hc : (0 : Space (m+1)) ∈ interior ((B + pointBody (-x) : Body (m+1)) : Set _) := by
      rw [add_comm B]
      simpa using mem_interior_body_add (pointBody (-x)) B (x := -x) rfl hi
    have he := tests _ (hB.add (isPolytope_pointBody _)) hc
    have add (u : Sphere _) : sphereSupport (B+pointBody (-x)) u =
        sphereSupport B u + sphereSupport (pointBody (-x)) u := h_add ..
    have integ (K : Body (m+1)) : Integrable (sphereSupport K) (μ : Measure _) :=
      (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [add] at he
    rwa [integral_add (integ _) (integ _),integral_point_eq_zero_of_centered_tests μ tests,add_zero,
      mixedVolume_translate_first] at he
  have lim : Tendsto (fun t : ℝ => P+t • Q) (𝓝[>] 0) (𝓝 P) := by
    have h : Tendsto (fun t : ℝ => P+t • Q) (𝓝 0) (𝓝 (P+0)) :=
      ((continuous_body_add _).tendsto (P,0)).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_smul_body_zero Q))
    simpa using h.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply closed.mem_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  apply full _ (hP.add (hQ.smul t))
  simpa only [add_zero] using mem_interior_body_add P (t • Q) hx (smul_body_centered Q hQ₀ ht)

theorem volumeDifferences_translate_references (k : ℕ) (C : Fin k → Body n) (v : Fin k → Space n) :
    volumeDifferences (List.ofFn (fun i => C i+pointBody (v i))) = volumeDifferences (List.ofFn C) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f := C),differences_translate_slot]
    exact congrArg (fwdDiff (C 0)) (ih (C ∘ Fin.succ) (v ∘ Fin.succ))

theorem mixedVolume_translate_references (K : Body (m+1)) (C : Fin m → Body (m+1))
    (v : Fin m → Space (m+1)) :
    mixedVolume (Fin.cons K (fun i => C i + pointBody (v i))) = mixedVolume (Fin.cons K C) := by
  simp only [mixedVolume,List.ofFn_cons]
  exact congrArg (fun f : Body (m+1) → ℝ => fwdDiff K f 0 / ((m+1).factorial : ℝ))
    (volumeDifferences_translate_references _ C v)

theorem dense_full_polytopes (n : ℕ) :
    Dense {P : Body n | IsPolytope P ∧ (interior (P : Set (Space n))).Nonempty} := by
  obtain ⟨Q,hQ,hQ₀⟩ := exists_centered_polytope n
  intro K
  apply closure_minimal _ isClosed_closure ((dense_polytopes n) K)
  intro P hP
  obtain ⟨x,hx⟩ := P.nonempty
  have lim : Tendsto (fun t : ℝ => P+t • Q) (𝓝[>] 0) (𝓝 P) := by
    have h : Tendsto (fun t : ℝ => P+t • Q) (𝓝 0) (𝓝 (P+0)) :=
      ((continuous_body_add _).tendsto (P,0)).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_smul_body_zero Q))
    simpa using h.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  refine ⟨IsPolytope.add hP (hQ.smul t),x,?_⟩
  simpa only [add_zero] using mem_interior_body_add P (t • Q) hx (smul_body_centered Q hQ₀ ht)

theorem existsUnique_area_of_centered_polytope_formula
    (hp : ∀ D : Fin m → Body (m+1), (∀ i, IsPolytope (D i)) →
      (∀ i, (0 : Space (m+1)) ∈ interior (D i : Set _)) →
      ∃ μ : FiniteMeasure (Sphere (m+1)), ∀ P : Body (m+1), IsPolytope P →
        (0 : Space (m+1)) ∈ interior (P : Set _) →
        ∫ u, sphereSupport P u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P D))
    (C : Fin m → Body (m+1)) : ∃! μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ := by
  let P : Set (Fin m → Body (m+1)) := univ.pi fun _ : Fin m =>
    {K : Body (m+1) | IsPolytope K ∧ (interior (K : Set (Space (m+1)))).Nonempty}
  apply existsUnique_area_of_dense_references P (dense_pi _ (fun _ _ => dense_full_polytopes _)) _ C
  intro D hD
  choose x hx using fun i => (hD i trivial).2
  let F (i : Fin m) := D i + pointBody (-x i)
  have pf (i) : IsPolytope (F i) := (IsPolytope.add (hD i trivial).1 (isPolytope_pointBody _))
  have center (i) : (0 : Space (m+1)) ∈ interior (F i : Set _) := by
    dsimp only [F]
    rw [add_comm (D i) (pointBody (-x i))]
    simpa using mem_interior_body_add (pointBody (-x i)) (D i) (x := -x i) rfl (hx i)
  obtain ⟨μ,hm⟩ := hp F pf center
  have rep := isMixedAreaMeasure_of_centered_tests μ hm
  exact ⟨μ,rep.1,fun K => (rep.2 K).trans (congrArg (fun a : ℝ => ((m+1 : ℕ) : ℝ)*a)
    (mixedVolume_translate_references K D (fun i => -x i)))⟩

end AFEquality
end
end

/- AFFixedPencil -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/FixedPencil.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality
open Set MeasureTheory Metric
open scoped Pointwise Topology RealInnerProductSpace
variable {m : ℕ}

theorem continuous_body_dilation (K : Body m) : Continuous fun r : ℝ ↦ r • K := by
  obtain ⟨M,hM,hbound⟩ := K.isBounded.exists_pos_norm_le
  have hdist (s t : ℝ) (x : Space m) (hx : x ∈ K) :
      dist (s • x) (t • x) ≤ M * dist s t := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (hbound x hx) dist_nonneg).trans_eq (mul_comm _ _)
  have hLip : LipschitzWith ⟨M,hM.le⟩ (fun r : ℝ ↦ r • K) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    apply hausdorffDist_le_of_mem_dist (mul_nonneg hM.le dist_nonneg)
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨t • x, smul_mem_smul_set hx, hdist s t x hx⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨s • x, smul_mem_smul_set hx, (hdist t s x hx).trans_eq (by rw [dist_comm t s])⟩
  exact hLip.continuous

theorem intervalIntegrable_projectedFace_pencil (K P : Body (m+1)) (u : Sphere (m+1))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    IntervalIntegrable (fun r : ℝ ↦ bodyVolume (projectedFace (K+r • P) u)) volume s t := by
  have hc : Continuous (fun r : ℝ ↦ bodyVolume (projectedFace K u+r • projectedFace P u)) :=
    (continuous_bodyVolume m).comp ((continuous_body_add m).comp
      (continuous_const.prodMk (continuous_body_dilation (projectedFace P u))))
  apply ContinuousOn.intervalIntegrable_of_Icc hst
  apply hc.continuousOn.congr
  intro r hr
  change bodyVolume (projectedFace (K+r • P) u) = bodyVolume (projectedFace K u+r • projectedFace P u)
  rw [projectedFace_add,projectedFace_smul P u (hs.trans_le hr.1)]

theorem facet_pencil_volume_increment_fixedNormals {A K P : Body (m+1)}
    (hA : IsPolytope A) (hK : IsPolytope K) (hP : IsPolytope P)
    (hK₀ : (0 : Space (m+1)) ∈ interior (K : Set _))
    (hP₀ : (0 : Space (m+1)) ∈ interior (P : Set _))
    (hAK : faceRefines A K) (hAP : faceRefines A P) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    bodyVolume (K+t • P) - bodyVolume (K+s • P) =
      ∑ u ∈ polytopeNormals A hA, h P u.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • P) u) := by
  classical
  obtain ⟨p,hp,hinc⟩ := facet_pencil_volume_increment hK hP hK₀ hP₀
  rw [hinc s t hs hst]
  apply sum_faces_eq_sum_polytopeNormals (hK.add hP) hA p hp
    (fun u ↦ h P u.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • P) u))
  intro u hn
  have hex : ∃ r ∈ Ioo s t, bodyVolume (projectedFace (K+r • P) u) ≠ 0 := by
    by_contra! hall
    have hz : (∫ r in s..t, bodyVolume (projectedFace (K+r • P) u)) = ∫ _ in s..t, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hst (fun {r} hr ↦ hall r hr)
    exact hn (by simp [hz])
  obtain ⟨r,hr,ha⟩ := hex
  have hr₀ := hs.trans hr.1
  refine ⟨K+r • P,?_,?_,hAK.add (hAP.smul hr₀.le),ha⟩
  · apply interior_mono (s := (K : Set (Space (m+1)))) _ hK₀
    intro x hx
    exact ⟨x,hx,r • (0 : Space (m+1)),smul_mem_smul_set (interior_subset hP₀),by simp⟩
  · intro u v he
    exact (exposedFace_pencil_eq_iff K P u v hr₀).mpr he

theorem facet_pencil_volume_increment_fixedNormals_subtype {A K P : Body (m+1)}
    (hA : IsPolytope A) (hK : IsPolytope K) (hP : IsPolytope P)
    (hK₀ : (0 : Space (m+1)) ∈ interior (K : Set _))
    (hP₀ : (0 : Space (m+1)) ∈ interior (P : Set _))
    (hAK : faceRefines A K) (hAP : faceRefines A P) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    bodyVolume (K+t • P) - bodyVolume (K+s • P) = ∑ u : polytopeNormals A hA,
      h P u.val.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • P) u.val) := by
  rw [Finset.sum_coe_sort (polytopeNormals A hA)
    (fun u ↦ h P u.val * ∫ r in s..t, bodyVolume (projectedFace (K+r • P) u))]
  exact facet_pencil_volume_increment_fixedNormals hA hK hP hK₀ hP₀ hAK hAP hs hst

theorem facet_pencil_volume_increment_integral_sum {A K P : Body (m+1)}
    (hA : IsPolytope A) (hK : IsPolytope K) (hP : IsPolytope P)
    (hK₀ : (0 : Space (m+1)) ∈ interior (K : Set _))
    (hP₀ : (0 : Space (m+1)) ∈ interior (P : Set _))
    (hAK : faceRefines A K) (hAP : faceRefines A P) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    bodyVolume (K+t • P) - bodyVolume (K+s • P) =
      ∫ r in s..t, ∑ u ∈ polytopeNormals A hA, h P u.val * bodyVolume (projectedFace (K+r • P) u) := by
  rw [facet_pencil_volume_increment_fixedNormals hA hK hP hK₀ hP₀ hAK hAP hs hst,
    intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · exact fun u _ ↦ (intervalIntegrable_projectedFace_pencil K P u hs hst).const_mul _

end AFEquality
end
end

/- AFLineMeasure -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/LineMeasure.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open Set MeasureTheory
open scoped RealInnerProductSpace

private def pole (s : ℝ) (hs : |s| = 1) : Sphere 1 :=
  ⟨EuclideanSpace.single 0 s, mem_sphere_zero_iff_norm.mpr (by simpa using hs)⟩

def positivePole : Sphere 1 := pole 1 (by norm_num)
def negativePole : Sphere 1 := pole (-1) (by norm_num)

private theorem positive_inner (x : Space 1) : ⟪positivePole.val, x⟫ = x 0 := by
  simp [positivePole, pole, EuclideanSpace.inner_single_left]

private theorem negative_inner (x : Space 1) : ⟪negativePole.val, x⟫ = -x 0 := by
  simp [negativePole, pole, EuclideanSpace.inner_single_left]

theorem bodyVolume_line (K : Body 1) :
    bodyVolume K = sphereSupport K positivePole + sphereSupport K negativePole := by
  let e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  let a := -h K negativePole.val
  let b := h K positivePole.val
  obtain ⟨x,hx⟩ := exposedFace_nonempty K negativePole.val
  obtain ⟨y,hy⟩ := exposedFace_nonempty K positivePole.val
  have hx' : e x = a := by
    change x 0 = -h K negativePole.val
    have hh := hx.2
    rw [negative_inner] at hh
    linarith
  have hy' : e y = b := by
    change y 0 = h K positivePole.val
    simpa only [positive_inner] using hy.2
  have hle (z : Space 1) (hz : z ∈ K) : e z ∈ Icc a b := by
    have h₁ : ⟪negativePole.val,z⟫ ≤ h K negativePole.val := le_support K (innerSL ℝ negativePole.val) hz
    have h₂ : ⟪positivePole.val,z⟫ ≤ h K positivePole.val := le_support K (innerSL ℝ positivePole.val) hz
    rw [negative_inner] at h₁
    rw [positive_inner] at h₂
    exact ⟨by change -h K negativePole.val ≤ z 0; linarith, h₂⟩
  have hab := (hle x hx.1).2
  rw [hx'] at hab
  let f : Space 1 →ₗ[ℝ] ℝ := EuclideanSpace.projₗ (0 : Fin 1)
  have hconv : Convex ℝ (e '' (K : Set (Space 1))) := K.convex.linear_image f
  have hset : e '' (K : Set (Space 1)) = Icc a b := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact hle z hz
    · rw [← segment_eq_Icc hab]
      exact hconv.segment_subset ⟨x,hx.1,hx'⟩ ⟨y,hy.1,hy'⟩
  have hv := he.symm.measure_preimage_equiv (K : Set _)
  rw [e.preimage_symm, hset, Real.volume_Icc] at hv
  change (volume (K : Set (Space 1))).toReal = _
  rw [← hv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  change b - (-h K negativePole.val) = b + h K negativePole.val
  ring

def lineAreaMeasure : Measure (Sphere 1) :=
  Measure.dirac positivePole + Measure.dirac negativePole

theorem lineAreaMeasure_represents (C : Fin 0 → Body 1) : IsMixedAreaMeasure C lineAreaMeasure := by
  refine ⟨(inferInstance : IsFiniteMeasure (Measure.dirac positivePole + Measure.dirac negativePole)),
    fun K => ?_⟩
  have he : Fin.cons K C = fun _ : Fin 1 => K := funext (fun j =>
    Fin.cases rfl (fun i => i.elim0) j)
  rw [he, mixedVolume_self, bodyVolume_line]
  simp [lineAreaMeasure, integral_add_measure, integrable_dirac]

end AFEquality
end
end

/- AFFacetInduction -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/FacetInduction.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise NNReal
namespace AFEquality

private theorem sum_isPolytope {ι : Type*} {n : ℕ} (I : Finset ι) (C : ι → Body n)
    (hc : ∀ i, IsPolytope (C i)) : IsPolytope (∑ i ∈ I, C i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isPolytope_pointBody (0 : Space n)
  | insert i I hi ih => rw [Finset.sum_insert hi]; exact (hc i).add ih

private theorem zero_mem_sum {ι : Type*} {n : ℕ} (I : Finset ι) (C : ι → Body n)
    (hc : ∀ i, (0 : Space n) ∈ C i) : (0 : Space n) ∈ ∑ i ∈ I, C i := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact rfl
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact ⟨0,hc i,0,ih,zero_add 0⟩

private theorem centered_add_right {n : ℕ} (K L : Body n) (hK : (0 : Space n) ∈ K)
    (hL : (0 : Space n) ∈ interior (L : Set _)) :
    (0 : Space n) ∈ interior ((K+L : Body n) : Set _) := by
  simpa using mem_interior_body_add K L hK hL

private theorem succ_smul_body {n : ℕ} (P : Body n) {t : ℝ} (ht : 0 ≤ t) :
    (t+1) • P = t • P + P := by
  let a : ℝ≥0 := ⟨t, ht⟩
  change (a+1) • P = a • P + P
  exact (add_smul a (1 : ℝ≥0) P).trans (congrArg (fun X => a • P + X) (one_smul ℝ≥0 P))

private theorem polarized_pencil {m : ℕ}
    (lower : ∀ D : Fin m → Body (m+1), ∃ μ : Measure (Sphere (m+1)), IsMixedAreaMeasure D μ)
    (Q P : Body (m+2)) (C : Fin (m+1) → Body (m+2))
    (hq : IsPolytope Q) (hp : IsPolytope P) (hc : ∀ i, IsPolytope (C i))
    (q₀ : (0 : Space (m+2)) ∈ interior (Q : Set _))
    (p₀ : (0 : Space (m+2)) ∈ interior (P : Set _))
    (c₀ : ∀ i, (0 : Space (m+2)) ∈ C i) :
    let M := (Q+P) + ∑ i, C i
    let hm := (hq.add hp).add (sum_isPolytope Finset.univ C hc)
    ((m+2).factorial : ℝ) * mixedVolume (Fin.cons P C) =
      ((m+1).factorial : ℝ) * ∑ u ∈ polytopeNormals M hm,
        h P u.val * mixedVolume (fun j => projectedFace (C j) u) := by
  classical
  dsimp only
  let M := (Q+P) + ∑ i, C i
  have hm : IsPolytope M := (hq.add hp).add (sum_isPolytope Finset.univ C hc)
  let U := polytopeNormals M hm
  have rQP : faceRefines M (Q+P) := faceRefines.left (Q+P) (∑ i, C i)
  have rQ := rQP.trans (faceRefines.left Q P)
  have rP := rQP.trans (faceRefines.right Q P)
  have rC (i) : faceRefines M (C i) :=
    (faceRefines.right (Q+P) _).trans (faceRefines.summand Finset.univ C (Finset.mem_univ i))
  let D := {K : Body (m+2) | IsPolytope K ∧ (0 : Space (m+2)) ∈ interior (K : Set _) ∧ faceRefines M K}
  apply remove_auxiliary_base (Q+P) P C
  intro t ht
  have hts : t ≤ t+1 := by linarith
  let π (u : U) (K : Body (m+2)) := projectedFace K u.val
  have K₀ : t • Q ∈ D := ⟨hq.smul t, smul_body_centered _ q₀ ht, rQ.smul ht.le⟩
  have step : ∀ B ∈ D, ∀ A ∈ List.ofFn C, B+A ∈ D := by
    rintro B ⟨bpoly,bc,br⟩ A ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have cen := centered_add_right _ _ (c₀ i) bc
    rw [add_comm (C i) B] at cen
    exact ⟨bpoly.add (hc i), cen, br.add (rC i)⟩
  have eq := (volumeDifferences_shell P t (t+1) D (fun u : U => h P u.val.val) π
    (fun u K A => projectedFace_add K A u.val)
    (fun B _ u => intervalIntegrable_projectedFace_pencil B P u.val ht hts)
    (fun B hB => facet_pencil_volume_increment_fixedNormals_subtype hm hB.1 hp hB.2.1 p₀
      hB.2.2 rP ht hts) (List.ofFn C) step (t • Q) K₀).2
  have value (u : U) :
      (∫ r in t..t+1, volumeDifferences ((List.ofFn C).map (π u)) (π u (t • Q+r • P))) =
        ((m+1).factorial : ℝ) * mixedVolume (fun j => projectedFace (C j) u.val) := by
    obtain ⟨μ,area⟩ := lower (π u ∘ Fin.tail C)
    have H := integrated_projected_differences (C 0) (Fin.tail C) (π u) area
      (fun r => π u (t • Q+r • P)) t (t+1)
    rw [show t+1-t=1 by ring,one_mul] at H
    have ev : Fin.cons (π u (C 0)) (π u ∘ Fin.tail C) =
        (fun j => projectedFace (C j) u.val) :=
      Fin.cons_self_tail (fun j => projectedFace (C j) u.val)
    rw [ev] at H
    rw [List.ofFn_succ (f := C)]
    exact H
  simp_rw [value] at eq
  rw [succ_smul_body P ht.le, ← add_assoc (t • Q) (t • P) P, ← smul_add t Q P] at eq
  rw [eq, Finset.mul_sum]
  rw [Finset.sum_coe_sort U (fun u => h P u.val *
    (((m+1).factorial : ℝ) * mixedVolume (fun j => projectedFace (C j) u)))]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem sum_eq_of_common_support {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (f : ι → ℝ) (hs : ∀ i, f i ≠ 0 → i ∈ S) (ht : ∀ i, f i ≠ 0 → i ∈ T) :
    ∑ i ∈ S, f i = ∑ i ∈ T, f i := by
  calc _ = ∑ i ∈ S ∩ T, f i := (Finset.sum_subset Finset.inter_subset_left (by
         intro i his hn
         by_contra h
         exact hn (Finset.mem_inter.mpr ⟨his,ht i h⟩))).symm
       _ = _ := Finset.sum_subset Finset.inter_subset_right (by
         intro i hit hn
         by_contra h
         exact hn (Finset.mem_inter.mpr ⟨hs i h,hit⟩))

theorem centered_polytopal_facet_formula {m : ℕ}
    (lower : ∀ D : Fin m → Body (m+1), ∃ μ : Measure (Sphere (m+1)), IsMixedAreaMeasure D μ)
    (C : Fin (m+1) → Body (m+2)) (hc : ∀ i, IsPolytope (C i))
    (c₀ : ∀ i, (0 : Space (m+2)) ∈ C i) :
    ∃ S : Finset (Sphere (m+2)),
      (∀ u, 0 ≤ mixedVolume (fun i => projectedFace (C i) u)) ∧
      (∀ u, mixedVolume (fun i => projectedFace (C i) u) ≠ 0 → u ∈ S) ∧
      ∀ P : Body (m+2), IsPolytope P → (0 : Space (m+2)) ∈ interior (P : Set _) →
        ∑ u ∈ S, h P u.val * mixedVolume (fun i => projectedFace (C i) u) =
          ((m+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P C) := by
  classical
  obtain ⟨Q,hq,q₀⟩ := exists_centered_polytope (m+2)
  let sumC := ∑ i, C i
  have hC : IsPolytope sumC := sum_isPolytope Finset.univ C hc
  have hC₀ : (0 : Space (m+2)) ∈ sumC := zero_mem_sum Finset.univ C c₀
  let S := polytopeNormals (Q+sumC) (hq.add hC)
  let W (u : Sphere (m+2)) := mixedVolume (fun i => projectedFace (C i) u)
  have supp (B : Body (m+2)) (hB : IsPolytope B) (b₀ : (0 : Space (m+2)) ∈ interior (B : Set _))
      (u : Sphere (m+2)) (hw : W u ≠ 0) : u ∈ polytopeNormals (B+sumC) (hB.add hC) := by
    apply mixed_face_weight_supported B C (hB.add hC) _ u hw
    simpa only [add_comm sumC B] using centered_add_right sumC B hC₀ b₀
  refine ⟨S, fun u => ?_, supp Q hq q₀, fun P hp p₀ => ?_⟩
  · let E (i : Fin (m+1)) := projectedFace (C i) u
    obtain ⟨μ,area⟩ := lower (Fin.tail E)
    have hh := mixedVolume_nonneg_of_area area (E 0)
    rw [Fin.cons_self_tail E] at hh
    exact hh
  · have hb := polarized_pencil lower Q P C hq hp hc q₀ p₀ c₀
    let T := polytopeNormals ((Q+P)+sumC) ((hq.add hp).add hC)
    let f (u : Sphere (m+2)) := h P u.val * W u
    have he : ∑ u ∈ S, f u = ∑ u ∈ T, f u :=
      sum_eq_of_common_support S T f
        (fun u hu => supp Q hq q₀ u (right_ne_zero_of_mul hu))
        (fun u hu => supp (Q+P) (hq.add hp) (centered_add_right _ _ (interior_subset q₀) p₀)
          u (right_ne_zero_of_mul hu))
    change ∑ u ∈ S, f u = _
    change ((m+2).factorial : ℝ) * _ = ((m+1).factorial : ℝ) * ∑ u ∈ T, f u at hb
    rw [he]
    have fac : ((m+1).factorial : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ fac
    rw [← hb, Nat.factorial_succ, Nat.cast_mul]
    ring

theorem existsUnique_mixedAreaMeasure (m : ℕ) (C : Fin m → Body (m+1)) :
    ∃! μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ := by
  induction m with
  | zero =>
    have h := lineAreaMeasure_represents C
    exact ⟨lineAreaMeasure,h,fun _ hν => hν.unique h⟩
  | succ m ih =>
    apply existsUnique_area_of_centered_polytope_formula _ C
    intro D hd d₀
    obtain ⟨S,hn,_,formula⟩ := centered_polytopal_facet_formula
      (fun E => (ih E).exists) D hd (fun i => interior_subset (d₀ i))
    obtain ⟨μ,hμ⟩ := finiteMeasure_of_face_weights S
      (fun u => mixedVolume (fun j => projectedFace (D j) u)) (fun u _ => hn u)
    exact ⟨μ,fun P hp p₀ => (hμ P).trans (formula P hp p₀)⟩

def mixedAreaMeasure {m : ℕ} (C : Fin m → Body (m+1)) : FiniteMeasure (Sphere (m+1)) :=
  let H := (existsUnique_mixedAreaMeasure m C).exists
  ⟨H.choose, H.choose_spec.1⟩

theorem mixedAreaMeasure_represents {m : ℕ} (C : Fin m → Body (m+1)) :
    IsMixedAreaMeasure C (mixedAreaMeasure C) :=
  (existsUnique_mixedAreaMeasure m C).exists.choose_spec

end AFEquality
end
end

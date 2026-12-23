import Mathlib.Topology.UniformSpace.HeineCantor
import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartAFDegenerate

/- AFRadialApproximation -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/RadialApproximation.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open Set MeasureTheory Metric
open scoped RealInnerProductSpace

variable {n : ℕ}

def shiftedSupports (n : ℕ) : Set C(Sphere n, ℝ) :=
  {f | ∃ (K : Body n) (R : ℝ), f = sphereSupport K - ContinuousMap.const _ R}

theorem dense_shiftedSupports (n : ℕ) : Dense (shiftedSupports n) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have he : 0 < ε/2 := by positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) _ he
  let M := ‖f‖
  let A := 4*M/δ^2
  let R := M+A
  have hM : 0 ≤ M := norm_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR (v : Sphere n) : A ≤ R+f v := by
    have hv : -M ≤ f v := f.neg_norm_le_apply v
    dsimp only [R]
    linarith
  let p := fun v : Sphere n => (R+f v) • v.val
  let S := insert 0 (range p)
  have hp : Continuous p := (continuous_const.add f.continuous).smul continuous_subtype_val
  have hc : IsCompact S := (isCompact_range hp).insert _
  let K : Body n := ⟨closure (convexHull ℝ S), (convex_convexHull _ _).closure,
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(totallyBounded_convexHull.mpr hc.totallyBounded).closure,isClosed_closure.isComplete⟩,
    ⟨0,subset_closure (subset_convexHull ℝ S (mem_insert _ _))⟩⟩
  have hu (u : Sphere n) : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have lower (u : Sphere n) : R+f u ≤ h K u.val := by
    have hi := le_support K (innerSL ℝ u.val) (x := p u)
      (subset_closure (subset_convexHull ℝ S (mem_insert_of_mem _ (mem_range_self u))))
    change ⟪u.val,(R+f u) • u.val⟫ ≤ _ at hi
    simpa only [h, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] using hi
  have upper (u : Sphere n) : h K u.val ≤ R+f u+ε/2 := by
    let l := innerSL ℝ u.val
    let b := R+f u+ε/2
    apply (support_le K l).mpr
    change closure (convexHull ℝ S) ⊆ {x | l x ≤ b}
    apply closure_minimal _ (isClosed_le l.continuous continuous_const)
    apply convexHull_min _ (convex_halfSpace_le l.toLinearMap.isLinear b)
    rintro x (hx | ⟨v,rfl⟩)
    · subst x
      simp only [mem_setOf_eq, map_zero, b]
      linarith [hR u]
    · change ⟪u.val, (R+f v) • v.val⟫ ≤ _
      rw [real_inner_smul_right]
      have hdot : ⟪u.val,v.val⟫ ≤ 1 := by simpa [hu] using real_inner_le_norm u.val v.val
      change (R+f v)*⟪u.val,v.val⟫ ≤ R+f u+ε/2
      by_cases close : dist v u < δ
      · have hv := hmod close
        rw [Real.dist_eq, abs_lt] at hv
        have hmul := mul_le_mul_of_nonneg_left hdot (hA.trans (hR v))
        linarith
      · have hdist : δ ≤ ‖u.val-v.val‖ := by
          change δ ≤ dist u.val v.val
          exact (not_lt.mp close).trans_eq (dist_comm v u)
        have hsq := sq_le_sq' (by linarith [norm_nonneg (u.val-v.val)]) hdist
        rw [norm_sub_sq_real, hu, hu] at hsq
        have hgap : δ^2/2 ≤ 1-⟪u.val,v.val⟫ := by linarith
        have hcost := mul_le_mul (hR v) hgap (by positivity) (hA.trans (hR v))
        have hAcost : A * (δ^2/2) = 2*M := by dsimp [A]; field_simp; ring
        rw [hAcost] at hcost
        have hfu : -M ≤ f u := f.neg_norm_le_apply u
        have hfv : f v ≤ M := f.apply_le_norm v
        nlinarith
  refine ⟨sphereSupport K - ContinuousMap.const _ R, ?_, ⟨K,R,rfl⟩⟩
  change dist (sphereSupport K - ContinuousMap.const _ R) f < ε
  apply lt_of_le_of_lt (b := ε/2) _ (by linarith)
  apply (ContinuousMap.dist_le he.le).mpr
  intro u
  rw [Real.dist_eq, abs_le]
  change -(ε/2) ≤ h K u.val - R - f u ∧ h K u.val - R - f u ≤ ε/2
  constructor <;> linarith [lower u,upper u]

theorem measure_eq_of_support_integral_le {μ ν : Measure (Sphere n)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (mass : μ.real univ = ν.real univ)
    (leq : ∀ K : Body n, ∫ u, sphereSupport K u ∂μ ≤ ∫ u, sphereSupport K u ∂ν) : μ = ν := by
  let A := fun (f : C(Sphere n, ℝ)) => ∫ u, f u ∂μ
  let B := fun (f : C(Sphere n, ℝ)) => ∫ u, f u ∂ν
  have h : shiftedSupports n ⊆ {f | A f ≤ B f} := by
    rintro _ ⟨K,R,rfl⟩
    change (∫ u, sphereSupport K u - R ∂μ) ≤ ∫ u, sphereSupport K u - R ∂ν
    rw [integral_sub, integral_sub, integral_const, integral_const, mass]
    · exact sub_le_sub_right (leq K) _
    all_goals
      first
      | exact integrable_const _
      | exact (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hall (f : C(Sphere n, ℝ)) := closure_minimal h
    (isClosed_le (continuous_sphere_integral μ) (continuous_sphere_integral ν)) ((dense_shiftedSupports n) f)
  apply measure_ext_support
  intro K
  refine le_antisymm (leq K) ?_
  have hh := hall (-sphereSupport K)
  change (∫ u, -sphereSupport K u ∂μ) ≤ ∫ u, -sphereSupport K u ∂ν at hh
  rw [integral_neg,integral_neg] at hh
  exact neg_le_neg_iff.mp hh

end AFEquality
end
end

/- AFSufficiency -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/Sufficiency.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open MeasureTheory Set

variable {k : ℕ} {C : Fin k → Body (k+2)}

theorem area_reciprocity (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P)) (P Q : Body (k+2)) :
    ∫ u, sphereSupport P u ∂μ Q = ∫ u, sphereSupport Q u ∂μ P := by
  rw [(area Q).2, (area P).2]
  exact congrArg (fun z : ℝ => ((k+2 : ℕ) : ℝ)*z) (afVolume_comm P Q C)

theorem area_eq_of_agree_on_ball_support (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P)) {P Q : Body (k+2)}
    (he : EqOn (sphereSupport P) (sphereSupport Q) (μ (ballBody _)).support) : μ P = μ Q := by
  let B := ballBody (k+2)
  have integrable (K T : Body (k+2)) : Integrable (sphereSupport K) (μ T) := by
    letI := (area T).1
    exact (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ball_mass (K : Body (k+2)) : (∫ u, sphereSupport B u ∂μ K) = (μ K).real univ := by
    have hb (u : Sphere (k+2)) : sphereSupport B u = 1 := h_unitBall u
    simp [hb]
  have lift (K H : Body (k+2)) (hKH : ∀ u, sphereSupport K u ≤ sphereSupport H u)
      (agree : EqOn (sphereSupport K) (sphereSupport H) (μ B).support) : μ K = μ H := by
    letI := (area K).1
    letI := (area H).1
    apply measure_eq_of_support_integral_le
    · rw [← ball_mass K, ← ball_mass H, area_reciprocity μ area B K, area_reciprocity μ area B H]
      exact integral_congr_ae (Filter.mem_of_superset Measure.support_mem_ae (fun _ hu => agree hu))
    · intro T
      rw [area_reciprocity μ area T K, area_reciprocity μ area T H]
      exact integral_mono (integrable K T) (integrable H T) hKH
  let H := hullPair P Q
  have hh (u : Sphere (k+2)) :
      sphereSupport H u = max (sphereSupport P u) (sphereSupport Q u) := h_hullPair P Q _
  have hP := lift P H (fun u => (le_max_left _ _).trans_eq (hh u).symm)
    (fun u hu => by rw [hh,he hu,max_self])
  have hQ := lift Q H (fun u => (le_max_right _ _).trans_eq (hh u).symm)
    (fun u hu => by rw [hh,he hu,max_self])
  exact hP.trans hQ.symm

theorem area_support_subset_ball (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P)) (T : Body (k+2)) :
    (μ T).support ⊆ (μ (ballBody _)).support := by
  let B := ballBody (k+2)
  intro u hu
  by_contra outside
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (μ B).isOpen_compl_support u outside
  let R := 1+δ^2/2
  let H := hullPair B (pointBody (R • u.val))
  have unit (w : Sphere (k+2)) : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  have cap (w : Sphere (k+2)) :
      sphereSupport H w = max 1 (R*inner ℝ w.val u.val) := by
    change h (hullPair (ballBody _) _) _ = _
    rw [h_hullPair,h_unitBall,h_point,real_inner_smul_right]
  have agrees : EqOn (sphereSupport B) (sphereSupport H) (μ B).support := by
    intro w hw
    have hd : δ ≤ ‖w.val-u.val‖ := by
      apply le_of_not_gt
      exact fun hd => hball (show w ∈ Metric.ball u δ from hd) hw
    have hs := sq_le_sq' (by linarith [norm_nonneg (w.val-u.val)]) hd
    rw [norm_sub_sq_real,unit,unit] at hs
    have hdot : inner ℝ w.val u.val ≤ 1-δ^2/2 := by linarith
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hle := mul_le_mul_of_nonneg_left hdot hR
    rw [cap, max_eq_left]
    · exact h_unitBall w
    · dsimp only [R] at hle ⊢
      nlinarith only [hle,sq_nonneg (δ^2/2)]
  have same := area_eq_of_agree_on_ball_support μ area agrees
  have he : (∫ w, sphereSupport B w ∂μ T) = ∫ w, sphereSupport H w ∂μ T := by
    rw [area_reciprocity μ area B T,area_reciprocity μ area H T,same]
  letI := (area T).1
  have intg (P : Body (k+2)) : Integrable (sphereSupport P) (μ T) :=
    (sphereSupport P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cmp (w : Sphere (k+2)) : sphereSupport B w ≤ sphereSupport H w := by
    rw [cap, show sphereSupport B w = 1 from h_unitBall w]
    exact le_max_left _ _
  have ae := (integral_eq_iff_of_ae_le (intg B) (intg H) (Filter.Eventually.of_forall cmp)).mp he
  have atU := Measure.support_subset_of_isClosed (isClosed_eq (sphereSupport B).continuous
    (sphereSupport H).continuous) ae hu
  change sphereSupport B u = sphereSupport H u at atU
  rw [cap,show sphereSupport B u = 1 from h_unitBall u,real_inner_self_eq_norm_sq,unit] at atU
  have hR : 1 < R := by dsimp [R]; linarith [sq_pos_of_pos hδ]
  simp only [one_pow,mul_one,max_eq_right hR.le] at atU
  exact hR.ne atU

theorem equality_of_supported_decomposition (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P))
    (af : ∀ P Q, afVolume P P C * afVolume Q Q C ≤ afVolume P Q C ^ 2)
    {K L : Body (k+2)} (hd : EqualityOn C K L (μ (ballBody _)).support) : AFEqualityCase K L C := by
  obtain ⟨a,ha,v,m,M,N,deg,e⟩ := hd
  have measureEq := area_eq_of_agree_on_ball_support μ area e
  have matchPair (P Q : Body (k+2)) (he : μ P = μ Q) (T : Body (k+2)) :
      afVolume P T C = afVolume Q T C := by
    have h := (area P).2 T
    rw [he,(area Q).2] at h
    have hv : afVolume T Q C = afVolume T P C :=
      mul_left_cancel₀ (show ((k+2 : ℕ) : ℝ) ≠ 0 by positivity) h
    rw [afVolume_comm P T, afVolume_comm Q T, hv]
  have hzero (T : Body (k+2)) : afVolume 0 T C = 0 :=
    mixedVolume_point 0 0 (by simp [pointBody]; rfl)
  have add (P Q T) := afVolume_add_of_measure (area T) P Q
  have pairing (F : Fin m → Body (k+2)) (I : Finset (Fin m)) (T : Body (k+2)) :
      afVolume (∑ i ∈ I, F i) T C = ∑ i ∈ I, afVolume (F i) T C := by
    induction I using Finset.induction_on with
    | empty => simp [hzero]
    | insert j J hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, add, ih]
  have pairs (i : Fin m) (T) : afVolume (M i) T C = afVolume (N i) T C :=
    matchPair _ _ (degeneratePair_equal_measures μ area af (deg i)) T
  have prop (T) : afVolume K T C = a * afVolume L T C := by
    have hh := matchPair _ _ measureEq T
    rw [add, add, afVolume_translate, pairing, pairing] at hh
    simp_rw [pairs] at hh
    have hscale := afVolume_perturb (area T) 0 L ha.le
    simp only [zero_add, hzero] at hscale
    exact (add_right_cancel hh).trans hscale
  unfold AFEqualityCase
  rw [prop K, afVolume_comm L K]
  linear_combination (afVolume K L C) * (prop L)

end AFEquality
end
end

/- AFPolytopeReduction -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/PolytopeReduction.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open Set MeasureTheory

variable {k : ℕ}

private theorem continuous_pairing {X : Type*} [TopologicalSpace X]
    {U V : X → Body (k+2)} {C : X → Fin k → Body (k+2)} (hU : Continuous U)
    (hV : Continuous V) (hC : Continuous C) : Continuous fun x => afVolume (U x) (V x) (C x) := by
  apply (continuous_mixedVolume _).comp
  apply continuous_pi
  intro i
  refine Fin.cases hU (fun j => ?_) i
  exact Fin.cases hV (fun a => (continuous_apply a).comp hC) j

set_option maxHeartbeats 850000 in
theorem af_of_polytopal_inequality
    (hp : ∀ (P Q : Body (k+2)) (D : Fin k → Body (k+2)), IsPolytope P → IsPolytope Q →
      (∀ i, IsPolytope (D i)) → afVolume P P D * afVolume Q Q D ≤ afVolume P Q D ^ 2)
    (P Q : Body (k+2)) (D : Fin k → Body (k+2)) :
    afVolume P P D * afVolume Q Q D ≤ afVolume P Q D ^ 2 := by
  let S := {x : Body (k+2) × Body (k+2) × (Fin k → Body (k+2)) |
    afVolume x.1 x.1 x.2.2 * afVolume x.2.1 x.2.1 x.2.2 ≤ afVolume x.1 x.2.1 x.2.2 ^ 2}
  have hD : Continuous (fun x : Body (k+2) × Body (k+2) × (Fin k → Body (k+2)) => x.2.2) :=
    continuous_snd.comp continuous_snd
  have hQ : Continuous (fun x : Body (k+2) × Body (k+2) × (Fin k → Body (k+2)) => x.2.1) :=
    continuous_fst.comp continuous_snd
  have hS : IsClosed S := isClosed_le
    ((continuous_pairing continuous_fst continuous_fst hD).mul (continuous_pairing hQ hQ hD))
    ((continuous_pairing continuous_fst hQ hD).pow 2)
  let T := {K : Body (k+2) | IsPolytope K}
  let A := Set.univ.pi (fun _ : Fin k => T)
  have hd : Dense (T ×ˢ (T ×ˢ A)) :=
    (dense_polytopes _).prod ((dense_polytopes _).prod (dense_pi _ fun _ _ => dense_polytopes _))
  have hin : T ×ˢ (T ×ˢ A) ⊆ S := by
    rintro ⟨K,L,C⟩ ⟨hK,hL,hC⟩
    exact hp K L C hK hL fun i => hC i trivial
  exact closure_minimal hin hS (hd (P,Q,D))

theorem sufficient_of_polytopal_inputs
    (facet : ∀ C : Fin (k+1) → Body (k+2), (∀ i, IsPolytope (C i)) →
      ∃ μ : FiniteMeasure (Sphere (k+2)), ∀ P : Body (k+2), IsPolytope P →
        ∫ u, sphereSupport P u ∂μ = ((k+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P C))
    (af : ∀ (P Q : Body (k+2)) (D : Fin k → Body (k+2)), IsPolytope P → IsPolytope Q →
      (∀ i, IsPolytope (D i)) → afVolume P P D * afVolume Q Q D ≤ afVolume P Q D ^ 2)
    (C : Fin k → Body (k+2)) :
    ∃ μ : Measure (Sphere (k+2)), IsMixedAreaMeasure (Fin.cons (ballBody _) C) μ ∧
      ∀ K L, EqualityOn C K L μ.support → AFEqualityCase K L C := by
  have h (T : Body (k+2)) := (existsUnique_area_of_polytope_formula facet (Fin.cons T C)).exists
  choose μ area using h
  exact ⟨μ (ballBody _),area _,fun _ _ => equality_of_supported_decomposition μ area
    (fun K L => af_of_polytopal_inequality af K L C)⟩

end AFEquality
end
end

/- AFPolytopalFacetChart -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/PolytopalFacetChart.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality
namespace FacetMatrix

open Matrix Set Filter MeasureTheory
open scoped Matrix BigOperators NNReal RealInnerProductSpace Topology Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ}

theorem faceRefines_positive_pencil {n : ℕ} {R K : Body n} (href : faceRefines R K)
    {t : ℝ} (ht : 0 < t) : faceRefines R (K+t • R) ∧ faceRefines (K+t • R) R := by
  refine ⟨href.add ((faceRefines.refl R).smul ht.le), ?_⟩
  intro u v he
  exact faceRefines.right K R u v ((exposedFace_pencil_eq_iff K R u v ht).1 he)

theorem common_fan_approximation {n : ℕ} (K : ι → Body n) (hp : ∀ i, IsPolytope (K i)) :
    ∃ R : Body n, IsPolytope R ∧ (0 : Space n) ∈ interior (R : Set _) ∧
      (∀ i, Filter.Tendsto (fun t : ℝ => K i+t • R) (𝓝[>] 0) (𝓝 (K i))) ∧
      ∀ i (t : ℝ), 0 < t → IsPolytope (K i+t • R) ∧
        (interior ((K i+t • R : Body n) : Set (Space n))).Nonempty ∧
        faceRefines R (K i+t • R) ∧ faceRefines (K i+t • R) R := by
  classical
  obtain ⟨Q,hQ,h0⟩ := exists_centered_polytope n
  let S := ∑ i, K i
  have hs : IsPolytope S := by
    change IsPolytope (∑ i ∈ Finset.univ, K i)
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact isPolytope_pointBody (0 : Space n)
    | insert i F hi ih => rw [Finset.sum_insert hi]; exact (hp i).add ih
  obtain ⟨z,hz⟩ := S.nonempty
  let R := (S + pointBody (-z)) + Q
  have hc : (0 : Space n) ∈ S + pointBody (-z) := ⟨z,hz,-z,rfl,add_neg_cancel z⟩
  have hR : (0 : Space n) ∈ interior (R : Set _) := by
    simpa [R] using mem_interior_body_add (S+pointBody (-z)) Q hc h0
  have hpoly : IsPolytope R := (hs.add (isPolytope_pointBody _)).add hQ
  refine ⟨R,hpoly,hR,?_,?_⟩
  · intro i
    have H : Filter.Tendsto (fun t : ℝ => K i+t • R) (𝓝 0) (𝓝 (K i+0)) :=
      ((continuous_body_add _).tendsto (K i,0)).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_smul_body_zero R))
    simpa using H.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · intro i t ht
    have href : faceRefines R (K i) := ((faceRefines.left (S+pointBody (-z)) Q).trans
      (faceRefines.left S (pointBody (-z)))).trans (faceRefines.summand Finset.univ K (Finset.mem_univ i))
    obtain ⟨x,hx⟩ := (K i).nonempty
    have inside := mem_interior_body_add (K i) (t • R) hx (smul_body_centered R hR ht)
    exact ⟨(hp i).add (hpoly.smul t), ⟨x,by simpa using inside⟩, faceRefines_positive_pencil href ht⟩

theorem af_of_common_fan_polytopes {k : ℕ}
    (common : ∀ R : Body (k+2), IsPolytope R → (0 : Space (k+2)) ∈ interior (R : Set _) →
      ∀ (K L : Body (k+2)) (D : Fin k → Body (k+2)),
        (∀ P ∈ Set.range (Fin.cons K (Fin.cons L D)), IsPolytope P ∧ (interior (P : Set (Space (k+2)))).Nonempty ∧
          faceRefines R P ∧ faceRefines P R) →
        afVolume K K D * afVolume L L D ≤ afVolume K L D^2)
    (K L : Body (k+2)) (D : Fin k → Body (k+2)) :
    afVolume K K D * afVolume L L D ≤ afVolume K L D^2 := by
  apply af_of_polytopal_inequality _ K L D
  intro A B E hA hB hE
  let S : Fin (k+2) → Body (k+2) := Fin.cons A (Fin.cons B E)
  have hp (j) : IsPolytope (S j) := Fin.cases hA (fun i => Fin.cases hB hE i) j
  obtain ⟨R,hR,h0,lim,member⟩ := common_fan_approximation S hp
  let pencil := fun (P : Body (k+2)) (t : ℝ) => P+t • R
  let F := fun (t : ℝ) (i : Fin k) => pencil (E i) t
  have pair (P Q : Body (k+2)) (hP : Tendsto (pencil P) (𝓝[>] 0) (𝓝 P))
      (hQ : Tendsto (pencil Q) (𝓝[>] 0) (𝓝 Q)) :
      Tendsto (fun t => afVolume (pencil P t) (pencil Q t) (F t)) (𝓝[>] 0) (𝓝 (afVolume P Q E)) := by
    apply (continuous_mixedVolume (k+2)).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.2
    intro j
    exact Fin.cases hP (fun i => Fin.cases hQ (fun z => lim z.succ.succ) i) j
  have hA' : Tendsto (pencil A) (𝓝[>] 0) (𝓝 A) := lim 0
  have hB' : Tendsto (pencil B) (𝓝[>] 0) (𝓝 B) := lim (0 : Fin (k+1)).succ
  apply le_of_tendsto_of_tendsto ((pair A A hA' hA').mul (pair B B hB' hB')) ((pair A B hA' hB').pow 2)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  apply common R hR h0
  rintro _ ⟨i,rfl⟩
  induction i using Fin.cases with
  | zero => exact member 0 t ht
  | succ j =>
    induction j using Fin.cases with
    | zero => exact member (0 : Fin (k+1)).succ t ht
    | succ j => exact member j.succ.succ t ht

private theorem support_subadd_normal {n : ℕ} (K : Body n) (u v : Space n) :
    AFEquality.h K (u+v) ≤ AFEquality.h K u + AFEquality.h K v := by
  apply (support_le _ _).2
  intro x hx
  change ⟪u+v,x⟫ ≤ _
  rw [inner_add_left]
  exact add_le_add (le_support K (innerSL ℝ u) hx) (le_support K (innerSL ℝ v) hx)

theorem exposedFaces_meet_iff {n : ℕ} (K : Body n) (u v : Space n) :
    (exposedFace K u ∩ exposedFace K v).Nonempty ↔
      AFEquality.h K (u+v) = AFEquality.h K u + AFEquality.h K v := by
  constructor
  · rintro ⟨x,hu,hv⟩
    refine le_antisymm (support_subadd_normal K u v) ?_
    have h := le_support K (innerSL ℝ (u+v)) hu.1
    change ⟪u+v,x⟫ ≤ _ at h
    rwa [inner_add_left, hu.2, hv.2] at h
  · intro h
    obtain ⟨x,hx⟩ := exposedFace_nonempty K (u+v)
    have he := hx.2
    rw [inner_add_left, h] at he
    have hu : ⟪u,x⟫ ≤ AFEquality.h K u := le_support K (innerSL ℝ u) hx.1
    have hv : ⟪v,x⟫ ≤ AFEquality.h K v := le_support K (innerSL ℝ v) hx.1
    exact ⟨x,⟨hx.1,by linarith⟩,⟨hx.1,by linarith⟩⟩

theorem exposedFaces_meet_add_iff {n : ℕ} (K L : Body n) (u v : Space n) :
    (exposedFace (K+L) u ∩ exposedFace (K+L) v).Nonempty ↔
      (exposedFace K u ∩ exposedFace K v).Nonempty ∧ (exposedFace L u ∩ exposedFace L v).Nonempty := by
  simp only [exposedFaces_meet_iff, h_add]
  constructor
  · intro h
    have hK := support_subadd_normal K u v
    have hL := support_subadd_normal L u v
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hK,hL⟩
    rw [hK,hL]
    ring

theorem projectedFace_support_at_meeting_normal {n : ℕ} (K : Body (n+1)) (u : Sphere (n+1))
    (v : Space (n+1))
    (hinter : (exposedFace K u.val ∩ exposedFace K v).Nonempty) :
    AFEquality.h (projectedFace K u) (tangentCoordinates u v) = AFEquality.h K v - ⟪u.val,v⟫ * AFEquality.h K u.val := by
  let π := tangentCoordinates u
  have himage := coe_projectedFace_eq_image_tangentCoordinates K u
  have hπ := tangentCoordinates_inner u
  apply le_antisymm
  · apply (support_le _ _).2
    intro z hz
    change z ∈ ((projectedFace K u : Body n) : Set (Space n)) at hz
    rw [himage] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    change ⟪tangentCoordinates u v, tangentCoordinates u x⟫ ≤ _
    rw [hπ, hx.2]
    exact sub_le_sub_right (le_support K (innerSL ℝ v) hx.1) _
  · obtain ⟨x,hu,hv⟩ := hinter
    have hx : π x ∈ projectedFace K u := by rw [← SetLike.mem_coe, himage]; exact ⟨x,hu,rfl⟩
    have ht := le_support (projectedFace K u) (innerSL ℝ (π v)) hx
    change ⟪tangentCoordinates u v,tangentCoordinates u x⟫ ≤ _ at ht
    rwa [hπ, hu.2, hv.2] at ht

theorem projectedFace_support_unit_tangent {n : ℕ} (K : Body (n+1)) (u v : Sphere (n+1))
    (hinter : (exposedFace K u.val ∩ exposedFace K v.val).Nonempty) :
    AFEquality.h (projectedFace K u) (‖tangentCoordinates u v.val‖⁻¹ • tangentCoordinates u v.val) =
      (AFEquality.h K v.val - ⟪u.val,v.val⟫ * AFEquality.h K u.val) / ‖tangentCoordinates u v.val‖ := by
  rw [h_smul_normal _ _ (inv_nonneg.mpr (norm_nonneg _)), projectedFace_support_at_meeting_normal K u v.val hinter]
  ring

theorem norm_tangentCoordinates_sq {n : ℕ} (u v : Sphere (n+1)) :
    ‖tangentCoordinates u v.val‖^2 = 1 - ⟪u.val,v.val⟫^2 := by
  have hv := mem_sphere_zero_iff_norm.mp v.property
  rw [← real_inner_self_eq_norm_sq, tangentCoordinates_inner, real_inner_self_eq_norm_sq, hv]
  ring

theorem norm_tangentCoordinates_swap {n : ℕ} (u v : Sphere (n+1)) :
    ‖tangentCoordinates u v.val‖ = ‖tangentCoordinates v u.val‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_tangentCoordinates_sq, norm_tangentCoordinates_sq, real_inner_comm u.val v.val]

theorem ridgeMatrix_support_row {n : ℕ} (K : Body (n+1)) (u : ι → Sphere (n+1))
    (ridgeMass : Matrix ι ι ℝ) (i : ι)
    (meet : ∀ j, ridgeMass i j ≠ 0 → (exposedFace K (u i).val ∩ exposedFace K (u j).val).Nonempty) :
    (ridgeMatrix (fun i j => ridgeMass i j / ‖tangentCoordinates (u i) (u j).val‖)
      (fun i j => ⟪(u i).val,(u j).val⟫) *ᵥ (fun j => sphereSupport K (u j))) i =
      ∑ j, ridgeMass i j * AFEquality.h (projectedFace K (u i))
        (‖tangentCoordinates (u i) (u j).val‖⁻¹ • tangentCoordinates (u i) (u j).val) := by
  erw [ridgeMatrix_mulVec]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : ridgeMass i j = 0
  · simp [hj]
  · rw [projectedFace_support_unit_tangent K (u i) (u j) (meet j hj)]
    change _ * (AFEquality.h K _ - _ * AFEquality.h K _) = _
    ring

theorem ridgeWeight_isSymm {n : ℕ} (u : ι → Sphere (n+1)) (ridgeMass : Matrix ι ι ℝ)
    (hs : ridgeMass.IsSymm) :
    Matrix.IsSymm (fun i j => ridgeMass i j / ‖tangentCoordinates (u i) (u j).val‖) := by
  apply IsSymm.ext
  intro i j
  rw [hs.apply i j, norm_tangentCoordinates_swap (u j) (u i)]

theorem signed_facet_inequality (P H : Body (m+2)) (D : Fin m → Body (m+2)) (t : ℝ)
    (h : afVolume P P D * afVolume H H D ≤ afVolume P H D ^ 2) :
    (afVolume P P D - 2*t*afVolume P H D + t^2*afVolume H H D) * afVolume H H D ≤
      (afVolume P H D - t * afVolume H H D)^2 := by
  nlinarith only [h]

theorem alexandrov_fenchel_of_projected_facets
    (u : ι → Sphere (m+3)) (H : Body (m+3)) (D : Fin m → Body (m+3))
    (hP : IsPolytope H) (hD : ∀ j, IsPolytope (D j))
    (lower : ∀ (S T : Body (m+2)) (F : Fin m → Body (m+2)), IsPolytope S → IsPolytope T →
      (∀ j, IsPolytope (F j)) → afVolume S S F * afVolume T T F ≤ afVolume S T F ^ 2)
    (h : ι → ℝ) (hh : ∀ i, h i = sphereSupport H (u i))
    (hzero : (0 : Space (m+3)) ∈ interior (H : Set (Space (m+3))))
    (M : Matrix ι ι ℝ) (hs : M.IsSymm) (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < M i j) i j)
    (P : (ι → ℝ) → Body (m+3)) (hpoly : ∀ v, IsPolytope (P v)) (t : (ι → ℝ) → ℝ)
    (F : ι → Fin m → Body (m+2)) (hF : ∀ i j, F i j = projectedFace (D j) (u i))
    (facetPositive : ∀ i, 0 < afVolume (projectedFace H (u i)) (projectedFace H (u i)) (F i))
    (mass : ∀ i, (M *ᵥ h) i = afVolume (projectedFace H (u i)) (projectedFace H (u i)) (F i) / (m+3 : ℝ))
    (row : ∀ v i, (M *ᵥ v) i = (afVolume (projectedFace (P v) (u i)) (projectedFace H (u i)) (F i) -
      t v * afVolume (projectedFace H (u i)) (projectedFace H (u i)) (F i)) / (m+3 : ℝ))
    (decomp : ∀ v, v ⬝ᵥ (M *ᵥ v) = ∑ i, h i *
      ((afVolume (projectedFace (P v) (u i)) (projectedFace (P v) (u i)) (F i) -
        2*t v*afVolume (projectedFace (P v) (u i)) (projectedFace H (u i)) (F i) +
        (t v)^2*afVolume (projectedFace H (u i)) (projectedFace H (u i)) (F i)) / (m+3 : ℝ)))
    (x y : ι → ℝ) (hy : 0 ≤ y ⬝ᵥ (M *ᵥ y)) :
    (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) ≤ (x ⬝ᵥ (M *ᵥ y))^2 := by
  have hn : 0 < (m+3 : ℝ) := by positivity
  have hpos (i) : 0 < h i := by
    rw [hh i]
    apply support_pos_of_zero_mem_interior hzero
    intro hi
    have hnorm := mem_sphere_zero_iff_norm.mp (u i).property
    simp [hi] at hnorm
  apply alexandrov_fenchel_of_facet_induction hs hoff hconn h hpos
    (fun i => mass i ▸ div_pos (facetPositive i) hn) _ decomp _ x y hy
  intro v i
  rw [mass, row, div_pow]
  rw [div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply signed_facet_inequality
  apply lower _ _ _ (projectedFace_isPolytope (hpoly _) _) (projectedFace_isPolytope hP _)
  intro j
  rw [hF]
  exact projectedFace_isPolytope (hD j) _

end FacetMatrix
end AFEquality
end
end

/- AFFacetVariation -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/FacetVariation.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace Pointwise
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contact_of_refines_simple (K P : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (hp : faceRefines K P) {v w : Space n} (hit : (exposedFace K v ∩ exposedFace K w).Nonempty) :
    (exposedFace P v ∩ exposedFace P w).Nonempty := by
  have hF := isExposed_exposedFace K (v+w)
  obtain ⟨x,hx⟩ := (hF.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K (v+w))
  have xext := hF.isExtreme.extremePoints_subset_extremePoints hx
  have eq := hx.1.2
  rw [inner_add_left, (exposedFaces_meet_iff K v w).mp hit] at eq
  have h1 : ⟪v,x⟫ ≤ h K v := le_support K (innerSL ℝ v) hx.1.1
  have h2 : ⟪w,x⟫ ≤ h K w := le_support K (innerSL ℝ w) hx.1.1
  have xv : x ∈ exposedFace K v := ⟨hx.1.1,by linarith⟩
  have xw : x ∈ exposedFace K w := ⟨hx.1.1,by linarith⟩
  have hw := sum_active_exposes_vertex K u b he hx.1.1 (simple x xext)
  obtain ⟨z,hz⟩ := exposedFace_nonempty P (∑ i ∈ activeSet u b x, u i)
  exact ⟨z,coarse_face_contains_vertex_normal_cone K P hp hw hz xv,
    coarse_face_contains_vertex_normal_cone K P hp hw hz xw⟩

theorem basis_facet_variation (K X : Body (n+1)) (u : ι → Sphere (n+1))
    (b : ι → ℝ) (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (simple : ∀ x ∈ (K : Set (Space (n+1))).extremePoints ℝ,
      Function.Injective (fun y : Space (n+1) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (href : faceRefines K X) {a : ℝ} (ha : 0 < a) (j : ι)
    (coord : ∀ i, h X (u i).val = (if i=j then 1 else 0) + a*h K (u i).val)
    (i : ι) (hij : i ≠ j) :
    ((a • projectedFace K (u i) : Body n) : Set _) ⊆ (projectedFace X (u i) : Set (Space n)) ∧
    ((exposedFace K (u i).val ∩ exposedFace K (u j).val).Nonempty →
      h (projectedFace X (u i)) (tangentCoordinates (u i) (u j).val) =
      1 + h (a • projectedFace K (u i)) (tangentCoordinates (u i) (u j).val)) := by
  have hX := supportRegion_of_coarser_fan K X _ _ he simple href
  have expand : ((a • K : Body (n+1)) : Set _) ⊆ (X : Set (Space (n+1))) := by
    rintro _ ⟨z,hz,rfl⟩
    apply hX.symm.subset
    intro k
    change ⟪(u k).val,a • z⟫ ≤ h X (u k).val
    rw [real_inner_smul_right,coord]
    have bound := mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ (u k).val) hz) ha.le
    change a*⟪(u k).val,z⟫ ≤ a*h K (u k).val at bound
    split <;> linarith
  have hei : h X (u i).val = h (a • K) (u i).val := by simp [coord,hij,h_smul ha.le]
  constructor
  · rw [← projectedFace_smul _ _ ha, coe_projectedFace_eq_image_tangentCoordinates]
    intro z hz
    rw [coe_projectedFace_eq_image_tangentCoordinates]
    apply image_mono _ hz
    intro y hy
    exact ⟨expand hy.1,hy.2.trans hei.symm⟩
  · intro meet
    have meet' := contact_of_refines_simple K X _ _ he simple href meet
    rw [projectedFace_support_at_meeting_normal X _ _ meet', h_smul ha.le,
      projectedFace_support_at_meeting_normal K _ _ meet, coord, coord]
    simp [hij]
    ring

end AFEquality.FacetMatrix
end
end

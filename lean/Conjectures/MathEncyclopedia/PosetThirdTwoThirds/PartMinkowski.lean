import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartAFSupport
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Maps.Proper.Basic

/- AFMeasureUniqueness -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/MeasureUniqueness.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open Set MeasureTheory
open scoped RealInnerProductSpace

variable {n : ℕ}

def hullPair (K L : Body n) : Body n where
  carrier := closure (convexHull ℝ ((K : Set (Space n)) ∪ L))
  convex' := (convex_convexHull _ _).closure
  isCompact' := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_convexHull.mpr (K.isCompact.union L.isCompact).totallyBounded).closure,
      isClosed_closure.isComplete⟩
  nonempty' := (K.nonempty.mono subset_union_left).convexHull.closure

theorem h_hullPair (K L : Body n) (u : Space n) :
    h (hullPair K L) u = max (h K u) (h L u) := by
  let l := innerSL ℝ u
  let t := max (h K u) (h L u)
  have hsub : (K : Set (Space n)) ∪ L ⊆ {x | l x ≤ t} := by
    rintro x (hx | hx)
    · exact (le_support K l hx).trans (le_max_left ..)
    · exact (le_support L l hx).trans (le_max_right ..)
  apply le_antisymm
  · apply (support_le _ _).2
    exact closure_minimal (convexHull_min hsub (convex_halfSpace_le l.toLinearMap.isLinear _))
      (isClosed_le l.continuous continuous_const)
  · have hinc : (K : Set (Space n)) ∪ L ⊆ hullPair K L :=
      (subset_convexHull ℝ _).trans subset_closure
    exact max_le ((support_le _ _).2 fun x hx => le_support _ l (hinc (Or.inl hx)))
      ((support_le _ _).2 fun x hx => le_support _ l (hinc (Or.inr hx)))

def supportDifferences (n : ℕ) : Set C(Sphere n, ℝ) :=
  {f | ∃ K L : Body n, f = sphereSupport K - sphereSupport L}

private theorem neg_mem_diff {f : C(Sphere n, ℝ)} (hf : f ∈ supportDifferences n) :
    -f ∈ supportDifferences n := by
  obtain ⟨K,L,rfl⟩ := hf
  exact ⟨L, K, neg_sub ..⟩

private theorem sphereSupport_hullPair (K L : Body n) :
    sphereSupport (hullPair K L) = sphereSupport K ⊔ sphereSupport L :=
  ContinuousMap.ext fun u => h_hullPair K L u

private theorem sphereSupport_add (K L : Body n) :
    sphereSupport (K + L) = sphereSupport K + sphereSupport L :=
  ContinuousMap.ext fun u => h_add K L u

private theorem max_diff (a b c d : ℝ) : max (a-b) (c-d) = max (a+d) (c+b) - (b+d) := by
  by_cases e : a-b ≤ c-d
  · rw [max_eq_right e, max_eq_right (by linarith : a+d ≤ c+b)]
    ring
  · rw [max_eq_left (le_of_not_ge e), max_eq_left (by linarith : c+b ≤ a+d)]
    ring

private theorem sup_mem_diff {f g : C(Sphere n, ℝ)}
    (hf : f ∈ supportDifferences n) (hg : g ∈ supportDifferences n) :
    f ⊔ g ∈ supportDifferences n := by
  obtain ⟨A,B,rfl⟩ := hf
  obtain ⟨C,D,rfl⟩ := hg
  refine ⟨hullPair (A+D) (C+B), B+D, ?_⟩
  rw [sphereSupport_hullPair, sphereSupport_add, sphereSupport_add, sphereSupport_add]
  exact ContinuousMap.ext fun u =>
    max_diff (sphereSupport A u) (sphereSupport B u) (sphereSupport C u) (sphereSupport D u)

private theorem affine_mem_diff (w : Space n) (c : ℝ) :
    ∃ f ∈ supportDifferences n, ∀ u, f u = ⟪(u : Space n), w⟫ + c := by
  let K := pointBody w + max c 0 • ballBody n
  let L := max (-c) 0 • ballBody n
  refine ⟨sphereSupport K - sphereSupport L, ⟨K,L,rfl⟩, ?_⟩
  intro u
  change h K u - h L u = _
  simp only [K, L, h_add, h_point, h_smul (le_max_right _ _), h_unitBall, mul_one]
  grind

private theorem supportDifferences_separate : (supportDifferences n).SeparatesPointsStrongly := by
  intro v x y
  by_cases e : x = y
  · subst y
    obtain ⟨f,hf,hval⟩ := affine_mem_diff (0 : Space n) (v x)
    exact ⟨f, hf, by simp [hval], by simp [hval]⟩
  let w : Space n := x.val - y.val
  have hw : w ≠ 0 := sub_ne_zero.mpr (fun hxy => e (Subtype.ext hxy))
  have d : ⟪x.val, w⟫ - ⟪y.val, w⟫ ≠ 0 := by
    rw [← inner_sub_left]
    exact (real_inner_self_pos.mpr hw).ne'
  let a := (v x - v y) / (⟪x.val, w⟫ - ⟪y.val, w⟫)
  obtain ⟨f,hf,hval⟩ := affine_mem_diff (a • w) (v x - a * ⟪x.val, w⟫)
  refine ⟨f, hf, ?_, ?_⟩
  · simp only [hval, real_inner_smul_right]
    ring
  · simp only [hval, real_inner_smul_right, a]
    field_simp
    ring

theorem dense_supportDifferences (n : ℕ) : Dense (supportDifferences n) := by
  apply dense_iff_closure_eq.mpr
  apply ContinuousMap.sublattice_closure_eq_top
  · exact ⟨_, 0, 0, rfl⟩
  · intro f hf g hg
    simpa only [neg_sup, neg_neg] using neg_mem_diff (sup_mem_diff (neg_mem_diff hf) (neg_mem_diff hg))
  · exact fun _ hf _ hg => sup_mem_diff hf hg
  · exact supportDifferences_separate

theorem continuous_sphere_integral (μ : Measure (Sphere n)) [IsFiniteMeasure μ] :
    Continuous (fun f : C(Sphere n, ℝ) => ∫ u, f u ∂μ) := by
  have h := (MeasureTheory.continuous_integral (μ := μ) (G := ℝ)).comp
    (ContinuousMap.toLp (E := ℝ) 1 μ ℝ).continuous
  exact h.congr fun f => integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ f)

theorem measure_ext_support {μ ν : Measure (Sphere n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (heq : ∀ K : Body n, ∫ u, sphereSupport K u ∂μ = ∫ u, sphereSupport K u ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hd : EqOn (fun g : C(Sphere n, ℝ) => ∫ u, g u ∂μ)
      (fun g : C(Sphere n, ℝ) => ∫ u, g u ∂ν) (supportDifferences n) := by
    rintro _ ⟨K, L, rfl⟩
    simp only [ContinuousMap.sub_apply]
    rw [integral_sub, integral_sub, heq, heq] <;>
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  exact hd.closure (continuous_sphere_integral μ) (continuous_sphere_integral ν)
    ((dense_supportDifferences n) f.toContinuousMap)

theorem IsMixedAreaMeasure.unique {m : ℕ} {C : Fin m → Body (m+1)} {μ ν : Measure (Sphere (m+1))}
    (hμ : IsMixedAreaMeasure C μ) (hν : IsMixedAreaMeasure C ν) : μ = ν := by
  letI := hμ.1
  letI := hν.1
  exact measure_ext_support fun K => (hμ.2 K).trans (hν.2 K).symm

end AFEquality
end
end

/- AFContinuity -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/Continuity.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open Set Filter Metric MeasureTheory
open scoped Topology Pointwise

variable {n : ℕ}

private def radiusBall (r : ℝ) (hr : 0 ≤ r) : Body n :=
  ⟨closedBall 0 r, convex_closedBall _ _, isCompact_closedBall _ _,
    ⟨0, mem_closedBall_self hr⟩⟩

private theorem nearby_point {K L : Body n} {r : ℝ} (hd : dist K L < r)
    {x : Space n} (hx : x ∈ K) : ∃ y ∈ L, dist x y < r :=
  exists_dist_lt_of_hausdorffDist_lt hx hd ConvexBody.hausdorffEDist_ne_top

private theorem le_add_ball_of_dist_lt {K L : Body n} {r : ℝ} (hd : dist K L < r) :
    K ≤ L + radiusBall r (dist_nonneg.trans hd.le) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := nearby_point hd hx
  exact ⟨y, hy, x-y, mem_closedBall_zero_iff.mpr (by simpa [dist_eq_norm] using hxy.le),
    by abel_nf⟩

private theorem cancel_common_body {K L Q : Body n} (hinc : K + Q ≤ L + Q) : K ≤ L := by
  intro x hx
  apply (mem_iff_le_support L x).mpr
  intro l
  have he : support (K+Q) l ≤ support (L+Q) l :=
    (support_le _ _).mpr fun y hy => le_support _ l (hinc hy)
  simp only [support_add, add_le_add_iff_right] at he
  exact (le_support _ l hx).trans he

theorem eventually_mem_of_interior {K : Body n} {x : Space n} (hx : x ∈ interior (K : Set _)) :
    ∀ᶠ L in 𝓝 K, x ∈ L := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [ball_mem_nhds K hr] with L hL
  have hd : dist K L < r := (dist_comm L K) ▸ hL
  let Q : Body n := radiusBall r hr.le
  have hsub : pointBody x + Q ≤ K := by
    rintro _ ⟨_, ha, b, hb, rfl⟩
    change _ ∈ ({x} : Set (Space n)) at ha
    obtain rfl := mem_singleton_iff.mp ha
    apply hball
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using
      (mem_closedBall_zero_iff.mp hb)
  exact cancel_common_body (hsub.trans (le_add_ball_of_dist_lt hd))
    (show x ∈ pointBody x from rfl)

private theorem eventually_notMem {K : Body n} {x : Space n} (hx : x ∉ K) :
    ∀ᶠ L in 𝓝 K, x ∉ L := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp K.isClosed.isOpen_compl x hx
  filter_upwards [ball_mem_nhds K hr] with L hL hxL
  obtain ⟨y, hy, hxy⟩ := nearby_point hL hxL
  exact hball (by simpa [dist_comm] using hxy : y ∈ ball x r) hy

theorem continuous_bodyVolume (n : ℕ) : Continuous (bodyVolume (n := n)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro K
  let Q : Body n := radiusBall 1 zero_le_one
  let B := (↑(K + Q) : Set (Space n))
  let ind (L : Body n) := (↑L : Set (Space n)).indicator (1 : Space n → ℝ)
  have hvol (L : Body n) : (∫ x, ind L x) = bodyVolume L := integral_indicator_one L.isClosed.measurableSet
  change Tendsto (fun L => bodyVolume L) (𝓝 K) (𝓝 (bodyVolume K))
  simp_rw [← hvol]
  apply tendsto_integral_filter_of_dominated_convergence (B.indicator (1 : Space n → ℝ))
  · exact .of_forall fun L => (measurable_one.indicator L.isClosed.measurableSet).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds K zero_lt_one] with L hL
    have hs : L ≤ K + Q := le_add_ball_of_dist_lt hL
    exact .of_forall fun x => by
      by_cases hx : x ∈ L
      · simp [ind, hx, show x ∈ B from hs hx]
      · by_cases hB : x ∈ B <;> simp [ind, hx, hB]
  · exact (integrableOn_const (K + Q).isCompact.measure_ne_top).integrable_indicator (K+Q).isClosed.measurableSet
  · have hfr : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ frontier (K : Set _) :=
      compl_mem_ae_iff.mpr (K.convex.addHaar_frontier volume)
    filter_upwards [hfr] with x hx
    apply tendsto_const_nhds.congr'
    by_cases hm : x ∈ K
    · have hi : x ∈ interior (K : Set _) := by
        by_contra hc
        exact hx ⟨subset_closure hm, hc⟩
      filter_upwards [eventually_mem_of_interior hi] with L hL
      simp [ind, hm, hL]
    · filter_upwards [eventually_notMem hm] with L hL
      simp [ind, hm, hL]

private theorem nearby_sum {K L K' L' : Body n} {r : ℝ} (hK : dist K K' < r)
    (hL : dist L L' < r) {x : Space n} (hx : x ∈ K + L) :
    ∃ y ∈ K' + L', dist x y ≤ r+r := by
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  obtain ⟨a', ha', haa⟩ := nearby_point hK ha
  obtain ⟨b', hb', hbb⟩ := nearby_point hL hb
  exact ⟨a'+b', Set.add_mem_add ha' hb', (dist_add_add_le ..).trans (add_le_add haa.le hbb.le)⟩

theorem continuous_body_add (n : ℕ) :
    Continuous fun p : Body n × Body n => p.1 + p.2 := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε/3, by positivity, fun q hq => ?_⟩
  have h := max_lt_iff.mp (show max (dist q.1 p.1) (dist q.2 p.2) < ε/3 from hq)
  apply lt_of_le_of_lt (b := ε/3+ε/3) _ (by linarith)
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · exact fun _ hx => nearby_sum h.1 h.2 hx
  · exact fun _ hx => nearby_sum (by simpa only [dist_comm p.1 q.1] using h.1) (by simpa only [dist_comm p.2 q.2] using h.2) hx

private theorem continuous_differences {X : Type*} [TopologicalSpace X]
    (k : ℕ) (C : Fin k → X → Body n) (hc : ∀ i, Continuous (C i))
    (K : X → Body n) (hK : Continuous K) :
    Continuous fun x => volumeDifferences (List.ofFn (fun i => C i x)) (K x) := by
  induction k generalizing K with
  | zero => simpa [volumeDifferences, Function.comp_def] using (continuous_bodyVolume n).comp hK
  | succ k ih =>
    simp only [List.ofFn_succ, volumeDifferences, List.foldr_cons, fwdDiff]
    exact (ih (fun i => C i.succ) (fun i => hc i.succ) _
      ((continuous_body_add n).comp (hK.prodMk (hc 0)))).sub
      (ih (fun i => C i.succ) (fun i => hc i.succ) K hK)

theorem continuous_mixedVolume (n : ℕ) : Continuous (mixedVolume (n := n)) :=
  (continuous_differences (X := Fin n → Body n) n (fun i C => C i) continuous_apply (fun _ => 0) continuous_const).div_const _

end AFEquality
end
end

/- AFApproximation -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/Approximation.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality

open Set Metric MeasureTheory
open scoped Topology RealInnerProductSpace NNReal

variable {n m : ℕ}

def IsPolytope (P : Body n) : Prop :=
  ∃ t : Set (Space n), t.Finite ∧ (P : Set (Space n)) = convexHull ℝ t

theorem dense_polytopes (n : ℕ) : Dense {P : Body n | IsPolytope P} := by
  rw [Metric.dense_iff]
  intro K ε hε
  obtain ⟨t, htK, ht, hnet⟩ := finite_approx_of_totallyBounded K.isCompact.totallyBounded
    (ε/2) (by positivity)
  have cover (x : Space n) (hx : x ∈ K) : ∃ y ∈ t, dist x y < ε/2 := by
    simpa only [mem_iUnion, exists_prop, mem_ball] using hnet hx
  obtain ⟨x,hx⟩ := K.nonempty
  obtain ⟨y,hy,-⟩ := cover x hx
  let P : Body n := ⟨convexHull ℝ t, convex_convexHull _ _, ht.isCompact_convexHull ℝ,
    ⟨y, subset_convexHull ℝ t hy⟩⟩
  refine ⟨P, ?_, ⟨t, ht, rfl⟩⟩
  change dist P K < ε
  rw [dist_comm]
  apply lt_of_le_of_lt (b := ε/2) _ (by linarith)
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    obtain ⟨y, hy, hdist⟩ := cover x hx
    exact ⟨y, subset_convexHull ℝ t hy, hdist.le⟩
  · intro y hy
    exact ⟨y, convexHull_min htK K.convex hy, by rw [dist_self]; positivity⟩

private theorem support_sub_le_dist (K L : Body n) (u : Sphere n) :
    h K u - h L u ≤ dist K L := by
  obtain ⟨x,hx,hmax⟩ := support_attained K (innerSL ℝ u.val)
  obtain ⟨y,hy,hnear⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  have hd := infDist_le_hausdorffDist_of_mem hx (ConvexBody.hausdorffEDist_ne_top (K := K) (L := L))
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hinner := real_inner_le_norm u.val (x-y)
  rw [hu, one_mul, inner_sub_right] at hinner
  change ⟪u.val, x⟫ = h K u at hmax
  have hle : ⟪u.val, y⟫ ≤ h L u := le_support L (innerSL ℝ u.val) hy
  rw [hnear, dist_eq_norm, ConvexBody.hausdorffDist_coe] at hd
  linarith

theorem lipschitz_sphereSupport (n : ℕ) : LipschitzWith 1 (sphereSupport (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro K L
  rw [NNReal.coe_one, one_mul, ContinuousMap.dist_le dist_nonneg]
  intro u
  rw [Real.dist_eq, abs_le]
  have h₁ := support_sub_le_dist K L u
  have h₂ := support_sub_le_dist L K u
  rw [dist_comm L K] at h₂
  change -(dist K L) ≤ h K u - h L u ∧ h K u - h L u ≤ dist K L
  constructor <;> linarith

def areaValue (K : Body (m+1)) (C : Fin m → Body (m+1)) :=
  ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons K C)

theorem continuous_areaValue (K : Body (m+1)) : Continuous (areaValue K) := by
  apply continuous_const.mul
  apply (continuous_mixedVolume _).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_apply j

theorem continuous_areaValue_body (C : Fin m → Body (m+1)) :
    Continuous (fun K => areaValue K C) := by
  apply continuous_const.mul
  apply (continuous_mixedVolume _).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_id
  · exact continuous_const

theorem isMixedAreaMeasure_of_polytope_tests {C : Fin m → Body (m+1)}
    (μ : FiniteMeasure (Sphere (m+1))) (hpoly : ∀ P : Body (m+1), IsPolytope P →
      ∫ u, sphereSupport P u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C)) :
    IsMixedAreaMeasure C μ := by
  refine ⟨inferInstance, fun K => ?_⟩
  have he : EqOn (fun P : Body (m+1) => ∫ u, sphereSupport P u ∂μ) (fun P => areaValue P C)
      {P | IsPolytope P} := fun _ hp => hpoly _ hp
  exact he.closure ((continuous_sphere_integral (μ : Measure (Sphere (m+1)))).comp (lipschitz_sphereSupport (m+1)).continuous)
    (continuous_areaValue_body C) ((dense_polytopes _) K)

theorem closed_represented_bounded_in (R : ℝ≥0) (F : Set (FiniteMeasure (Sphere (m+1))))
    (hF : IsClosed F) :
    IsClosed {C : Fin m → Body (m+1) | ∃ μ : FiniteMeasure (Sphere (m+1)),
      μ.mass ≤ R ∧ μ ∈ F ∧ IsMixedAreaMeasure C μ} := by
  let S := {μ : FiniteMeasure (Sphere (m+1)) | μ.mass ≤ R}
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_setOf_finiteMeasure_le_of_compactSpace _ R)
  let T := {p : (Fin m → Body (m+1)) × S | ∀ K : Body (m+1),
    ∫ u, sphereSupport K u ∂(p.2.val) = areaValue K p.1}
  have hT : IsClosed T := by
    change IsClosed {p : (Fin m → Body (m+1)) × S | ∀ K, _}
    simp only [setOf_forall]
    exact isClosed_iInter fun K => isClosed_eq
      ((FiniteMeasure.continuous_integral_continuousMap (sphereSupport K)).comp
        (continuous_subtype_val.comp continuous_snd))
      ((continuous_areaValue K).comp continuous_fst)
  have hImage := isClosedMap_fst_of_compactSpace _ (hT.inter
    (hF.preimage (continuous_subtype_val.comp continuous_snd)))
  convert hImage using 1
  ext C
  constructor
  · rintro ⟨μ,hR,hμF,hμ⟩
    exact ⟨(C,⟨μ,hR⟩), ⟨hμ.2,hμF⟩, rfl⟩
  · rintro ⟨⟨C,μ⟩,⟨hp,hF⟩,rfl⟩
    exact ⟨μ.val,μ.property,hF,inferInstance,hp⟩

private theorem closed_represented_bounded (R : ℝ≥0) :
    IsClosed {C : Fin m → Body (m+1) | ∃ μ : FiniteMeasure (Sphere (m+1)),
      μ.mass ≤ R ∧ IsMixedAreaMeasure C μ} := by
  simpa using closed_represented_bounded_in (m := m) R univ isClosed_univ

theorem mass_eq_ball_area {D : Fin m → Body (m+1)} {μ : FiniteMeasure (Sphere (m+1))}
    (hμ : IsMixedAreaMeasure D μ) : (μ.mass : ℝ) = areaValue (ballBody _) D := by
  have mass := hμ.2 (ballBody _)
  have hb : sphereSupport (ballBody (m+1)) = (1 : C(Sphere (m+1), ℝ)) :=
    ContinuousMap.ext fun u => h_unitBall u
  simp only [hb,ContinuousMap.one_apply,integral_const,smul_eq_mul,mul_one] at mass
  rw [← ENNReal.coe_toReal,FiniteMeasure.ennreal_mass]
  exact mass

theorem existsUnique_area_of_dense_references (P : Set (Fin m → Body (m+1))) (denseP : Dense P)
    (hp : ∀ D ∈ P, ∃ μ : FiniteMeasure (Sphere (m+1)), IsMixedAreaMeasure D μ)
    (C : Fin m → Body (m+1)) : ∃! μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ := by
  let R : ℝ≥0 := ⟨|areaValue (ballBody _) C|+1, by positivity⟩
  let U := {D : Fin m → Body (m+1) | areaValue (ballBody _) D < R}
  have hU : IsOpen U := isOpen_lt (continuous_areaValue _) continuous_const
  have hC : C ∈ U := by
    change areaValue _ C < |areaValue _ C|+1
    linarith [le_abs_self (areaValue (ballBody _) C)]
  have hin : P ∩ U ⊆ {D : Fin m → Body (m+1) | ∃ μ : FiniteMeasure (Sphere (m+1)),
      μ.mass ≤ R ∧ IsMixedAreaMeasure D μ} := by
    rintro D ⟨hD, hDU⟩
    obtain ⟨μ,H⟩ := hp D hD
    refine ⟨μ, ?_, H⟩
    exact_mod_cast ((mass_eq_ball_area H).trans_le (le_of_lt hDU) : (μ.mass : ℝ) ≤ (R : ℝ))
  obtain ⟨μ, -, hμ⟩ := closure_minimal hin (closed_represented_bounded R)
    (hU.closure_inter ⟨denseP C, hC⟩)
  exact ⟨μ,hμ,fun _ hν => hν.unique hμ⟩

theorem existsUnique_area_of_polytope_formula
    (hp : ∀ C : Fin m → Body (m+1), (∀ i, IsPolytope (C i)) →
      ∃ μ : FiniteMeasure (Sphere (m+1)), ∀ P : Body (m+1), IsPolytope P →
        ∫ u, sphereSupport P u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C))
    (C : Fin m → Body (m+1)) : ∃! μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ := by
  let P := Set.univ.pi (fun _ : Fin m => {K : Body (m+1) | IsPolytope K})
  apply existsUnique_area_of_dense_references P (dense_pi _ (fun _ _ => dense_polytopes _)) _ C
  intro D hD
  obtain ⟨μ,hμ⟩ := hp D fun i => hD i trivial
  exact ⟨μ,isMixedAreaMeasure_of_polytope_tests μ hμ⟩

end AFEquality
end
end

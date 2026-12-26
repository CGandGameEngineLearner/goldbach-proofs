import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part045
import Conjectures.Erdos.P99.Part061
import Conjectures.Erdos.P99.Part065
import Conjectures.Erdos.P99.Part066
import Conjectures.Erdos.P99.Part067

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- Erdos99Lean.Z4Count
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def RattlerFaceSeven : Prop :=
  ∀ (n : ℕ) (A : Finset R2d), IsLexMinimalOptimum n A → ∀ F ∈ coreFaces A, Bornology.IsBounded F →
    ∀ x ∈ rattlers A, Erdos99.toC x ∈ F → 7 ≤ unitSideLen (core A) F
theorem dist_lt_of_mem_voronoiCell {X : Finset R2d} {p z : R2d} (hz : z ∈ E99.DensityBound.voronoiCell X p) :
    dist z p < Real.sqrt 3 / 3 := by
  have h1 : dist z p ^ 2 < 1 / 3 := hz.1
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith [Real.sqrt_nonneg 3, dist_nonneg (x := z) (y := p)]
theorem core_graphConnected {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) :
    EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) := by
  refine ⟨(core_nonempty A h.1.1.2.1).image _, ?_⟩
  intro z hz w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
  refine Relation.ReflTransGen.lift Erdos99.toC (fun a b hab => ?_) _ _ (core_unit_chain h x y hx hy)
  exact (mk_mem_cUnitEdges (core A) a b).2 hab
theorem core_numComps {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) :
    numComps (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) = 1 :=
  numComps_eq_one_of_connected (core_graphConnected h)
theorem cVerts_diam (A : Finset R2d) :
    Metric.diam (Erdos99.cVerts A : Set ℂ) = Metric.diam (A : Set R2d) := by
  unfold Erdos99.cVerts
  rw [Finset.coe_image]
  exact Erdos99.toC.diam_image _
theorem convexHull_cornersR_hullCorners (A : Finset R2d) :
    convexHull ℝ (cornersR (hullCorners (Erdos99.cVerts A)) : Set R2d) = convexHull ℝ (A : Set R2d) := by
  ext q
  rw [← toC_mem_convexHull_cornersR (hullCorners (Erdos99.cVerts A)) q, convexHull_hullCorners,
    toC_mem_convexHull_iff A q]
theorem exists_segment_of_collinear {S : Finset ℂ} (hS : S.Nonempty) (hc : Collinear ℝ (S : Set ℂ)) :
    ∃ a ∈ S, ∃ b ∈ S, convexHull ℝ (S : Set ℂ) ⊆ segment ℝ a b := by
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_max_image (S ×ˢ S) (fun x => dist x.1 x.2) (hS.product hS)
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
  refine ⟨a, ha, b, hb, convexHull_min (fun c hc' => ?_) (convex_segment a b)⟩
  have hcS : c ∈ S := Finset.mem_coe.1 hc'
  have hcol : Collinear ℝ ({a, c, b} : Set ℂ) := by
    refine hc.subset ?_
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_coe.2 ha
    · exact Finset.mem_coe.2 hcS
    · exact Finset.mem_coe.2 hb
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact mem_segment_iff_wbtw.2 h
  · have h1 := h.dist_add_dist
    have h2 : dist c a ≤ dist a b := hmax (c, a) (Finset.mem_product.2 ⟨hcS, ha⟩)
    have h3 : dist c b = 0 := by linarith [dist_comm b a, dist_nonneg (x := c) (y := b)]
    rw [dist_eq_zero.1 h3]
    exact right_mem_segment ℝ a b
  · have h1 := h.dist_add_dist
    have h2 : dist b c ≤ dist a b := hmax (b, c) (Finset.mem_product.2 ⟨hb, hcS⟩)
    have h3 : dist a c = 0 := by linarith [dist_comm b a, dist_nonneg (x := a) (y := c)]
    rw [← dist_eq_zero.1 h3]
    exact left_mem_segment ℝ a b
noncomputable def twoWalk (a b : R2d) : ℕ → R2d := fun i => if i = 0 then a else b
theorem twoWalk_zero (a b : R2d) : twoWalk a b 0 = a := by simp [twoWalk]
theorem twoWalk_one (a b : R2d) : twoWalk a b 1 = b := by simp [twoWalk]
theorem volume_hullCollar_le {A : Finset R2d} (hA : A.Nonempty) {w : ℝ} (hw : 0 ≤ w) :
    MeasureTheory.volume {p | ∃ q ∈ frontier (convexHull ℝ (A : Set R2d)), dist p q ≤ w} ≤
      ENNReal.ofReal (2 * w * (Real.pi * Metric.diam (A : Set R2d)) + Real.pi * w ^ 2) := by
  have hD0 : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg
  have hpi := Real.pi_pos
  by_cases hint : (interior (convexHull ℝ (Erdos99.cVerts A : Set ℂ))).Nonempty
  · have hX := inConvexPosition_cornersR_hullCorners (Erdos99.cVerts A)
    have h3 := three_le_card_cornersR_hullCorners hint
    have hhull := convexHull_cornersR_hullCorners A
    obtain ⟨x₀, hx₀⟩ : (cornersR (hullCorners (Erdos99.cVerts A))).Nonempty := Finset.card_pos.1 (by omega)
    have hsub : {p | ∃ q ∈ frontier (convexHull ℝ (A : Set R2d)), dist p q ≤ w} ⊆
        walkTube (hullWalk (cornersR (hullCorners (Erdos99.cVerts A))) x₀)
          (cornersR (hullCorners (Erdos99.cVerts A))).card w := by
      rintro p ⟨q, hq, hpq⟩
      rw [← hhull] at hq
      obtain ⟨a, ha, hqa⟩ := frontier_subset_sides hX h3 hq
      obtain ⟨i, hi, h1, h2⟩ := sides_subset_walk hX h3 hx₀ ha
      exact ⟨i, hi, q, by rw [h1, h2]; exact hqa, hpq⟩
    have h := (MeasureTheory.measure_mono hsub).trans
      (volume_walkTube_le (hullWalk (cornersR (hullCorners (Erdos99.cVerts A))) x₀) hw
        (cornersR (hullCorners (Erdos99.cVerts A))).card)
    rw [walkLength_hullWalk hX h3 hx₀] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hper := cornerPerimeter_le_pi_mul_diam hX h3
    have hdX : Metric.diam (cornersR (hullCorners (Erdos99.cVerts A)) : Set R2d) ≤ Metric.diam (A : Set R2d) := by
      rw [diam_cornersR, ← cVerts_diam A]
      exact Metric.diam_mono (Finset.coe_subset.2 (hullCorners_subset _)) (Erdos99.cVerts A).finite_toSet.isBounded
    have hle : cornerPerimeter (cornersR (hullCorners (Erdos99.cVerts A))) ≤ Real.pi * Metric.diam (A : Set R2d) :=
      hper.trans (mul_le_mul_of_nonneg_left hdX hpi.le)
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 2 * w)
    linarith
  · have hcol : Collinear ℝ (Erdos99.cVerts A : Set ℂ) := by
      by_contra hc
      exact hint (interior_convexHull_nonempty_of_not_collinear hc)
    obtain ⟨a, ha, b, hb, hsub⟩ := exists_segment_of_collinear (hA.image _) hcol
    have hcl : IsClosed (convexHull ℝ (A : Set R2d)) := (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hsub2 : {p | ∃ q ∈ frontier (convexHull ℝ (A : Set R2d)), dist p q ≤ w} ⊆
        walkTube (twoWalk (Erdos99.toC.symm a) (Erdos99.toC.symm b)) 1 w := by
      rintro p ⟨q, hq, hpq⟩
      have hqK : q ∈ convexHull ℝ (A : Set R2d) := hcl.frontier_subset hq
      have h1 : Erdos99.toC q ∈ segment ℝ a b := hsub ((toC_mem_convexHull_iff A q).2 hqK)
      have h2 := toC_symm_mem_segment h1
      rw [LinearIsometryEquiv.symm_apply_apply] at h2
      refine ⟨0, Nat.zero_lt_one, q, ?_, hpq⟩
      rw [twoWalk_zero, zero_add, twoWalk_one]
      exact h2
    have h := (MeasureTheory.measure_mono hsub2).trans
      (volume_walkTube_le (twoWalk (Erdos99.toC.symm a) (Erdos99.toC.symm b)) hw 1)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hL : walkLength (twoWalk (Erdos99.toC.symm a) (Erdos99.toC.symm b)) 1 ≤ Metric.diam (A : Set R2d) := by
      unfold walkLength
      rw [Finset.sum_range_one, twoWalk_zero, zero_add, twoWalk_one, LinearIsometryEquiv.dist_map, ← cVerts_diam A]
      exact Metric.dist_le_diam_of_mem (Erdos99.cVerts A).finite_toSet.isBounded ha hb
    have hle : walkLength (twoWalk (Erdos99.toC.symm a) (Erdos99.toC.symm b)) 1 ≤
        Real.pi * Metric.diam (A : Set R2d) := hL.trans (by nlinarith [Real.pi_gt_three])
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 2 * w)
    linarith
noncomputable def polyOf (A : Finset R2d) (F : Set ℂ) : Finset ℂ :=
  if h : ∃ P, IsFacePolygon A F P then h.choose else ∅
theorem polyOf_spec {A : Finset R2d} {F : Set ℂ} (h : ∃ P, IsFacePolygon A F P) :
    IsFacePolygon A F (polyOf A F) := by
  unfold polyOf
  rw [dif_pos h]
  exact h.choose_spec
theorem cornerPerimeter_facePolygon {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ} (hP : IsFacePolygon A F P)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (hF : F ∈ coreFaces A)
    (hb : Bornology.IsBounded F) :
    cornerPerimeter (cornersR P) = (unitSideLen (core A) F : ℝ) := by
  have hX := hP.inConvexPosition
  have h3 := hP.three_le_card hsep htf hF hb
  have h1 : ∀ a ∈ cornersR P, ‖polySucc (cornersR P) a - a‖ = 1 := by
    intro a ha
    rw [← dist_eq_norm, dist_comm]
    exact hP.isSide_unit a _ (isSide_polySucc hX h3 ha)
  unfold cornerPerimeter
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_cornersR]
  have h2 := hP.sideLen_eq hsep hF
  unfold unitSideLen
  rw [h2]
noncomputable def rattlerFaces (A : Finset R2d) : Finset (Set ℂ) :=
  (boundedFaces (core A)).filter (fun F => ∃ y ∈ rattlers A, Erdos99.toC y ∈ F)
noncomputable def z4Region (A : Finset R2d) (w : ℝ) : Set R2d :=
  ({p | ∃ q ∈ frontier (convexHull ℝ (A : Set R2d)), dist p q ≤ w} ∪
    ⋃ F ∈ rattlerFaces A, innerCollar (cornersR (polyOf A F)) w) ∪
  {p | ∃ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) (outerFace (core A)),
    ∃ c ∈ EstablishedExternalResults.edgeSeg e, dist (Erdos99.toC p) c ≤ w}
theorem mem_rattlerFaces {A : Finset R2d} {F : Set ℂ} :
    F ∈ rattlerFaces A ↔ F ∈ boundedFaces (core A) ∧ ∃ y ∈ rattlers A, Erdos99.toC y ∈ F :=
  Finset.mem_filter
theorem sum_rattlerFaces_le {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (h7 : ∀ F ∈ rattlerFaces A, 7 ≤ unitSideLen (core A) F) :
    ∑ F ∈ rattlerFaces A, (unitSideLen (core A) F : ℝ) ≤ (7 / 3) * (excessB (core A) : ℝ) := by
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have hnn : ∀ F ∈ boundedFaces (core A), (4 : ℝ) ≤ (unitSideLen (core A) F : ℝ) := by
    intro F hF
    obtain ⟨hFu, hFb⟩ := (mem_boundedFaces (core A) hS F).1 hF
    have hne : F ≠ outerFace (core A) := fun he => (outerFace_spec (core A) hS).2 (he ▸ hFb)
    have := four_le_unitSideLen hsep htf (core_subset A) (outerFace_spec (core A) hS).1 hFu hne
    exact_mod_cast this
  calc ∑ F ∈ rattlerFaces A, (unitSideLen (core A) F : ℝ)
      ≤ ∑ F ∈ rattlerFaces A, (7 / 3) * ((unitSideLen (core A) F : ℝ) - 4) := by
        refine Finset.sum_le_sum fun F hF => ?_
        have h1 : (7 : ℝ) ≤ (unitSideLen (core A) F : ℝ) := by exact_mod_cast h7 F hF
        linarith
    _ = (7 / 3) * ∑ F ∈ rattlerFaces A, ((unitSideLen (core A) F : ℝ) - 4) := by rw [Finset.mul_sum]
    _ ≤ (7 / 3) * ∑ F ∈ boundedFaces (core A), ((unitSideLen (core A) F : ℝ) - 4) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun F hF => (mem_rattlerFaces.1 hF).1) fun F hF _ => ?_) (by norm_num)
        linarith [hnn F hF]
    _ = (7 / 3) * (excessB (core A) : ℝ) := by
        rw [excessB]
        push_cast
        try ring
theorem excessB_le_pi {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) :
    (excessB (core A) : ℝ) ≤ 4 * Real.pi * Metric.diam (A : Set R2d) - 4 - (ellOut (core A) : ℝ) := by
  have hsep := h.1.1.sep
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have h1 := totalFaceExcess_eq (core A) hS
  have h2 := h.totalFaceExcess_le_pi
  have h3 := congrArg (fun t : ℤ => (t : ℝ)) h1
  push_cast at h3
  linarith
theorem voronoiCell_subset_z4Region {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {x : R2d}
    (hx : x ∈ rattlers A) (hxo : x ∉ omegaStar A) :
    E99.DensityBound.voronoiCell A x ⊆
      z4Region A (2 * Real.sqrt ((core A).card : ℝ) + Real.sqrt 3 / 3) := by
  have hsep := h.1.1.sep
  have htf : TriangleFree A := h.1.triangleFree
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have hPl := Erdos99.cUnitEdges_isPlaneGraph hS
  have hxA : x ∈ A := (Finset.mem_sdiff.1 hx).1
  intro p hp
  rw [z4Region, Set.mem_union, Set.mem_union]
  have hpx : dist p x < Real.sqrt 3 / 3 := dist_lt_of_mem_voronoiCell hp
  have hxo' : ¬ (Metric.ball x (2 * Real.sqrt ((core A).card : ℝ)) ⊆ convexHull ℝ (A : Set R2d) ∧
      ∀ y ∈ Metric.ball x (2 * Real.sqrt ((core A).card : ℝ)), y ∉ coreDrawingR A) :=
    fun hh => hxo ((mem_freeCentres A _ x).2 hh)
  have hclose : ∀ z q : R2d, z ∈ Metric.ball x (2 * Real.sqrt ((core A).card : ℝ)) → q ∈ segment ℝ x z →
      dist p q < 2 * Real.sqrt ((core A).card : ℝ) + Real.sqrt 3 / 3 := by
    intro z q hz hq
    have h1 := dist_add_dist_of_mem_segment hq
    rw [Metric.mem_ball, dist_comm] at hz
    have h2 := dist_triangle p x q
    linarith [dist_nonneg (x := q) (y := z)]
  by_cases hconv : Metric.ball x (2 * Real.sqrt ((core A).card : ℝ)) ⊆ convexHull ℝ (A : Set R2d)
  · have hex : ∃ z ∈ Metric.ball x (2 * Real.sqrt ((core A).card : ℝ)), z ∈ coreDrawingR A := by
      by_contra hno
      push Not at hno
      exact hxo' ⟨hconv, hno⟩
    obtain ⟨z, hz, hzD⟩ := hex
    have hxD : Erdos99.toC x ∈
        (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ :=
      ball_subset_compl_drawing hsep hx ⟨x, Metric.mem_ball_self (by positivity), rfl⟩
    have hF : connectedComponentIn
        (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ
        (Erdos99.toC x) ∈ coreFaces A :=
      EstablishedExternalResults.mem_faces_iff.2 ⟨Erdos99.toC x, hxD, rfl⟩
    have hxF := mem_connectedComponentIn hxD
    have hFD := connectedComponentIn_subset
      (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ
      (Erdos99.toC x)
    have hseg : IsPreconnected (Erdos99.toC '' segment ℝ x z) :=
      (convex_segment x z).isPreconnected.image _ Erdos99.toC.continuous.continuousOn
    obtain ⟨_, ⟨q, hqseg, rfl⟩, hqF⟩ := meets_frontier_of_isPreconnected hseg
      ⟨x, left_mem_segment ℝ x z, rfl⟩ hxF ⟨z, right_mem_segment ℝ x z, rfl⟩ (fun hzF => hFD hzF hzD)
    have hpq := hclose z q hz hqseg
    by_cases hb : Bornology.IsBounded (connectedComponentIn
        (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ
        (Erdos99.toC x))
    · have hP := polyOf_spec (h.isNormalForm.exists_facePolygon hsep hF hb)
      have hX := hP.inConvexPosition
      have h3 := hP.three_le_card hsep htf hF hb
      obtain ⟨a, b, hab, hqab⟩ := hP.onSide_of_mem_frontier hF hqF
      have hb' := IsSide.succ_unique hX hab (isSide_polySucc hX h3 hab.1)
      have hpF := voronoiCell_subset_face hsep hx hF hxF ⟨p, hp, rfl⟩
      have hFi := hP.2.2.1
      rw [hFi] at hpF
      have hpK := (toC_mem_convexHull_cornersR _ p).1 (interior_subset hpF)
      have hBF : connectedComponentIn
          (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ
          (Erdos99.toC x) ∈ rattlerFaces A :=
        mem_rattlerFaces.2 ⟨(mem_boundedFaces (core A) hS _).2 ⟨hF, hb⟩, x, hx, hxF⟩
      refine Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨_, hBF, hpK, a, hab.1, q, ?_, hpq.le⟩))
      rw [← hb']
      exact hqab
    · have hFO := eq_outerFace (core A) hS hF hb
      obtain ⟨e, he, hqe⟩ := exists_bdryEdge_of_mem_frontier hPl hF (core_hasEdge A) hqF
      refine Or.inr ⟨e, ?_, Erdos99.toC q, hqe, ?_⟩
      · rw [← hFO]
        exact he
      · rw [Erdos99.dist_toC]
        exact hpq.le
  · obtain ⟨z, hz, hzK⟩ := Set.not_subset.1 hconv
    have hxK : x ∈ convexHull ℝ (A : Set R2d) := subset_convexHull ℝ _ (Finset.mem_coe.2 hxA)
    obtain ⟨q, hqseg, hqfr⟩ := meets_frontier_of_isPreconnected (convex_segment x z).isPreconnected
      (left_mem_segment ℝ x z) hxK (right_mem_segment ℝ x z) hzK
    exact Or.inl (Or.inl ⟨q, hqfr, (hclose z q hz hqseg).le⟩)
theorem volume_z4Region_le (hR7 : RattlerFaceSeven) {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {w : ℝ} (hw : 0 ≤ w) :
    MeasureTheory.volume (z4Region A w) ≤
      ENNReal.ofReal ((34 / 3) * Real.pi * Metric.diam (A : Set R2d) * w + 2 * Real.pi * w ^ 2) := by
  have hsep := h.1.1.sep
  have htf : TriangleFree A := h.1.triangleFree
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have hPl := Erdos99.cUnitEdges_isPlaneGraph hS
  have hA : A.Nonempty := (core_nonempty A h.1.1.2.1).mono (core_subset A)
  have hpi := Real.pi_pos
  have hD0 : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg
  have hH := volume_hullCollar_le hA hw
  have hU : MeasureTheory.volume (⋃ F ∈ rattlerFaces A, innerCollar (cornersR (polyOf A F)) w) ≤
      ENNReal.ofReal (∑ F ∈ rattlerFaces A, w * (unitSideLen (core A) F : ℝ)) := by
    refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun F _ => mul_nonneg hw (Nat.cast_nonneg _))]
    refine Finset.sum_le_sum fun F hF => ?_
    obtain ⟨hFu, hFb⟩ := (mem_boundedFaces (core A) hS F).1 (mem_rattlerFaces.1 hF).1
    have hP := polyOf_spec (h.isNormalForm.exists_facePolygon hsep hFu hFb)
    have hv := volume_innerCollar_le hP.inConvexPosition (hP.three_le_card hsep htf hFu hFb) hw
    rwa [cornerPerimeter_facePolygon hP hsep htf hFu hFb] at hv
  have hO := volume_faceCollar_le hPl (core_numComps h) (cUnitEdges_dist (core A))
    (outerFace_spec (core A) hS).1 hw
  have hOeq : (sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) (outerFace (core A)) : ℝ) =
      (ellOut (core A) : ℝ) := rfl
  rw [hOeq] at hO
  have h7 : ∀ F ∈ rattlerFaces A, 7 ≤ unitSideLen (core A) F := by
    intro F hF
    obtain ⟨hFb, y, hy, hyF⟩ := mem_rattlerFaces.1 hF
    obtain ⟨hFu, hFb'⟩ := (mem_boundedFaces (core A) hS F).1 hFb
    exact hR7 n A h F hFu hFb' y hy hyF
  have hsum := sum_rattlerFaces_le hsep htf h7
  have hex := excessB_le_pi h
  have hlO : (0 : ℝ) ≤ (ellOut (core A) : ℝ) := Nat.cast_nonneg _
  have hUsum : ∑ F ∈ rattlerFaces A, w * (unitSideLen (core A) F : ℝ) =
      w * ∑ F ∈ rattlerFaces A, (unitSideLen (core A) F : ℝ) := by rw [Finset.mul_sum]
  have hS0 : 0 ≤ ∑ F ∈ rattlerFaces A, w * (unitSideLen (core A) F : ℝ) :=
    Finset.sum_nonneg fun F _ => mul_nonneg hw (Nat.cast_nonneg _)
  have hH0 : 0 ≤ 2 * w * (Real.pi * Metric.diam (A : Set R2d)) + Real.pi * w ^ 2 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw) (mul_nonneg hpi.le hD0)) (mul_nonneg hpi.le (sq_nonneg w))
  have hO0 : 0 ≤ 2 * w * (ellOut (core A) : ℝ) + Real.pi * w ^ 2 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw) hlO) (mul_nonneg hpi.le (sq_nonneg w))
  have hwsum := mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hex (by norm_num)))  hw
  have hwl : 0 ≤ w * (ellOut (core A) : ℝ) := mul_nonneg hw hlO
  have hreal : 2 * w * (Real.pi * Metric.diam (A : Set R2d)) + Real.pi * w ^ 2 +
      ∑ F ∈ rattlerFaces A, w * (unitSideLen (core A) F : ℝ) +
      (2 * w * (ellOut (core A) : ℝ) + Real.pi * w ^ 2) ≤
      (34 / 3) * Real.pi * Metric.diam (A : Set R2d) * w + 2 * Real.pi * w ^ 2 := by
    rw [hUsum]
    nlinarith
  calc MeasureTheory.volume (z4Region A w)
      ≤ MeasureTheory.volume {p | ∃ q ∈ frontier (convexHull ℝ (A : Set R2d)), dist p q ≤ w} +
          MeasureTheory.volume (⋃ F ∈ rattlerFaces A, innerCollar (cornersR (polyOf A F)) w) +
          MeasureTheory.volume {p : R2d | ∃ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A))
            (outerFace (core A)), ∃ c ∈ EstablishedExternalResults.edgeSeg e, dist (Erdos99.toC p) c ≤ w} := by
        unfold z4Region
        exact (MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (2 * w * (Real.pi * Metric.diam (A : Set R2d)) + Real.pi * w ^ 2) +
          ENNReal.ofReal (∑ F ∈ rattlerFaces A, w * (unitSideLen (core A) F : ℝ)) +
          ENNReal.ofReal (2 * w * (ellOut (core A) : ℝ) + Real.pi * w ^ 2) := add_le_add (add_le_add hH hU) hO
    _ = ENNReal.ofReal (2 * w * (Real.pi * Metric.diam (A : Set R2d)) + Real.pi * w ^ 2 +
          ∑ F ∈ rattlerFaces A, w * (unitSideLen (core A) F : ℝ) +
          (2 * w * (ellOut (core A) : ℝ) + Real.pi * w ^ 2)) := by
        rw [ENNReal.ofReal_add (add_nonneg hH0 hS0) hO0, ENNReal.ofReal_add hH0 hS0]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
theorem z4aAt_of_rattlerFaceSeven (hR7 : RattlerFaceSeven) {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) : Z4aAt A := by
  have hsep := h.1.1.sep
  unfold Z4aAt
  suffices hmain : ∀ Y : Finset R2d, Y ⊆ rattlers A → (∀ y ∈ Y, y ∉ omegaStar A) →
      (Y.card : ℝ) < nThinBound A from
    hmain _ (Finset.filter_subset _ _) (fun y hy => (Finset.mem_filter.1 hy).2)
  intro Y hYr hYo
  unfold nThinBound
  set c : ℝ := ((core A).card : ℝ) with hc
  set s : ℝ := Real.sqrt c with hs
  set q : ℝ := Real.sqrt 3 with hq
  set D : ℝ := Metric.diam (A : Set R2d) with hD
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hs2 : s ^ 2 = c := Real.sq_sqrt hc0
  have hq2 : q ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq17 : 1.7 < q := by nlinarith [hq2, hq0]
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hw : 0 ≤ 2 * s + q / 3 := add_nonneg (mul_nonneg (by norm_num) hs0) (div_nonneg hq0 (by norm_num))
  have hYA : Y ⊆ A := fun y hy => (Finset.mem_sdiff.1 (hYr hy)).1
  have hcells : ∀ y ∈ Y, E99.DensityBound.voronoiCell A y ⊆ z4Region A (2 * s + q / 3) :=
    fun y hy => voronoiCell_subset_z4Region h (hYr hy) (hYo y hy)
  have h1 := (card_mul_le_volume hsep hYA hcells).trans (volume_z4Region_le hR7 h hw)
  have hB : 0 ≤ (34 / 3) * Real.pi * D * (2 * s + q / 3) + 2 * Real.pi * (2 * s + q / 3) ^ 2 := add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpi.le) hD0) hw)
      (mul_nonneg (mul_nonneg (by norm_num) hpi.le) (sq_nonneg _))
  have hK := (ENNReal.ofReal_le_ofReal_iff hB).1 h1
  have hexp : 2 * ((34 / 3) * Real.pi * D * (2 * s + q / 3) + 2 * Real.pi * (2 * s + q / 3) ^ 2) =
      (136 / 3) * Real.pi * (D * s) + (68 / 9) * Real.pi * (D * q) + 16 * Real.pi * c +
        (16 / 3) * Real.pi * (q * s) + (4 / 3) * Real.pi := by
    linear_combination (16 * Real.pi) * hs2 + (4 * Real.pi / 9) * hq2
  have hDs : 0 ≤ D * s := mul_nonneg hD0 hs0
  have hDq : 0 ≤ D * q := mul_nonneg hD0 hq0
  have hqs : 0 ≤ q * s := mul_nonneg hq0 hs0
  have f1 : (136 / 3) * Real.pi * (D * s) ≤ 150 * q * (D * s) :=
    mul_le_mul_of_nonneg_right (by linarith) hDs
  have f2 : (68 / 9) * Real.pi * (D * q) ≤ 44 * (D * q) :=
    mul_le_mul_of_nonneg_right (by linarith) hDq
  have f3 : 16 * Real.pi * c ≤ 30 * q * c :=
    mul_le_mul_of_nonneg_right (by linarith) hc0
  have f4 : (16 / 3) * Real.pi * (q * s) ≤ 17 * (q * s) :=
    mul_le_mul_of_nonneg_right (by linarith) hqs
  have f5 : (4 / 3) * Real.pi < 3 * q := by linarith
  have key : q * (Y.card : ℝ) < q * (150 * D * s + 30 * c + 44 * D + 17 * s + 3) := by
    linarith
  exact lt_of_mul_lt_mul_left key hq0
theorem z4aCount_of_rattlerFaceSeven (hR7 : RattlerFaceSeven) : Z4aCount :=
  fun _ _ h => z4aAt_of_rattlerFaceSeven hR7 h
theorem isCaseH_of_lexMin_seq_LC10 (hR7 : RattlerFaceSeven) (hZ5 : Z5Rim) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric)
    {ν : ℕ → ℕ} {A : ℕ → Finset R2d} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq_LC8 (z4aCount_of_rattlerFaceSeven hR7) hZ5 hK5 hRF hIso hν hA hδ
theorem caseH_of_not_G3oLex_LC10 (hR7 : RattlerFaceSeven) (hZ5 : Z5Rim) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LC8 (z4aCount_of_rattlerFaceSeven hR7) hZ5 hK5 hRF hIso hG
end Erdos99Lean
end

section -- E99Hoop.Slim.W4.ConvH
namespace E99Hoop.Slim.W4.H
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0 part kwOf wd waveAt2)
open E99Hoop.Slim.S02.Lev
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem conv_data {P : Par} {groups : List (List PairCert.Wave)} {l : LP} {Z : ℕ} {z : ℕ → ℕ → ℕ → ℤ × ℤ} (hF : P.F = 64) (h16 : 16 ∣ P.n) (h0 : 0 < P.n)
    (hbw : l.bw = 22) (h5 : groups.length = 5) (hk : kwOf groups = 15) (hZ : ZHolds P l groups Z z) :
    ∃ (u : ℕ → ℤ) (z' : ℕ → ℕ → ℕ → ℤ × ℤ), IsPack 32 (32 * P.n) (convG P.n Z) u ∧ (∀ i, 0 ≤ u i ∧ u i < 2 ^ 23) ∧
      (∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, u (32 * j + 2 * (slot0 groups p + i)) - 2 ^ 22 = (z' p i j).1 ∧ u (32 * j + (2 * (slot0 groups p + i) + 1)) - 2 ^ 22 = (z' p i j).2) ∧
      ∀ j < P.n, ∃ j' < P.n, ∀ p i, z' p i j' = z p i j := by
  obtain ⟨m, hm⟩ := h16
  obtain ⟨hP, hb⟩ := hZ
  rw [hF, hk, hm, hbw] at hP
  rw [hbw, hm] at hb
  rw [hm] at h0 ⊢
  have hm0 : 0 < m := by omega
  clear hm hF hbw l P
  have hn : 0 < 16 * m := h0
  obtain ⟨sl1, sl2, -⟩ := S03.slotStmt groups
  rw [hk] at sl1 sl2
  set f : ℕ → ℤ := wd groups (16 * m) fun im p i j => part im (z p i j) + 2 ^ 22 with hf
  have hP' : IsPack 64 (15 * (16 * m) + 15 * (16 * m)) Z f := by
    rw [show 15 * (16 * m) + 15 * (16 * m) = 2 * 15 * (16 * m) by ring]; exact hP
  have hfD : ∀ D, f D = part (decide (15 ≤ D / (16 * m))) (z (waveAt2 groups (D / (16 * m) % 15)).1 (waveAt2 groups (D / (16 * m) % 15)).2 (D % (16 * m))) + 2 ^ 22 := fun D => by
    rw [hf]; unfold wd; rw [hk]
  have hfb : ∀ D, 0 ≤ f D ∧ f D < 2 ^ 23 := fun D => by
    obtain ⟨c1, c2, -⟩ := sl2 (D / (16 * m) % 15) (Nat.mod_lt _ (by norm_num))
    have h1 := hb _ (h5 ▸ c1) _ c2 (D % (16 * m)) (Nat.mod_lt _ hn) (decide (15 ≤ D / (16 * m)))
    rw [hfD]
    constructor <;> linarith [h1.1, h1.2]
  have hfv : ∀ p < 5, ∀ i < waveNum groups p, ∀ t < 16 * m, f ((slot0 groups p + i) * (16 * m) + t) = (z p i t).1 + 2 ^ 22 ∧
      f (15 * (16 * m) + ((slot0 groups p + i) * (16 * m) + t)) = (z p i t).2 + 2 ^ 22 := fun p hp i hi t ht => by
    obtain ⟨c1, c2⟩ := sl1 p (by omega) i hi
    have d1 : ∀ s, (s * (16 * m) + t) / (16 * m) = s := fun s => by rw [mul_comm s, Nat.mul_add_div hn, Nat.div_eq_of_lt ht, add_zero]
    have d2 : ∀ s, (s * (16 * m) + t) % (16 * m) = t := fun s => by rw [mul_comm s, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have e1 : (slot0 groups p + i) % 15 = slot0 groups p + i := Nat.mod_eq_of_lt c1
    have e2 : (15 + (slot0 groups p + i)) % 15 = slot0 groups p + i := by rw [Nat.add_mod_left]; exact e1
    constructor
    · rw [hfD, d1, d2, e1, c2, decide_eq_false (by omega)]; rfl
    · rw [show 15 * (16 * m) + ((slot0 groups p + i) * (16 * m) + t) = (15 + (slot0 groups p + i)) * (16 * m) + t by ring, hfD, d1, d2, e2, c2, decide_eq_true (by omega)]; rfl
  have hc := convG_pack hm0 hP' (fun D _ => (hfb D).1) (fun D _ => (hfb D).2)
  set S : ℕ → ℕ := fun D => srcB (16 * m) 1 (srcB (16 * m) 2 (srcB (16 * m) 4 (srcB (16 * m) 8 D))) with hS
  have hc2 := split2 (N := 16 * (16 * m)) (lo := fun D => if S D < 15 * (16 * m) then f (S D) else 0) (hi := fun D => if S D < 15 * (16 * m) then f (15 * (16 * m) + S D) else 0)
    (hc.congr fun D _ => by
      show g0F (15 * (16 * m)) f (S D) = _
      unfold g0F
      split_ifs
      · rfl
      · norm_num)
  rw [show 2 * (16 * (16 * m)) = 32 * (16 * m) by ring] at hc2
  refine ⟨fun i => if i % 2 = 0 then (fun D => if S D < 15 * (16 * m) then f (S D) else 0) (i / 2) else (fun D => if S D < 15 * (16 * m) then f (15 * (16 * m) + S D) else 0) (i / 2),
    fun p i j => z p i (16 * (j % m) + j / m), hc2, fun i => ?_, ?_, fun j hj => ⟨m * (j % 16) + j / 16, ?_, fun p i => ?_⟩⟩
  · beta_reduce
    split_ifs
    · exact hfb _
    · norm_num
    · exact hfb _
    · norm_num
  · intro p hp i hi j hj
    obtain ⟨c1, -⟩ := sl1 p (by omega) i hi
    have q1 : j / m < 16 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
    have q2 : j % m < m := Nat.mod_lt _ hm0
    have hπj : 16 * (j % m) + j / m < 16 * m := by omega
    have q3 : 16 * j + (slot0 groups p + i) = j / m * (16 * m) + 16 * (j % m) + (slot0 groups p + i) := by
      have := Nat.div_add_mod j m
      calc 16 * j + (slot0 groups p + i) = 16 * (m * (j / m) + j % m) + (slot0 groups p + i) := by rw [this]
        _ = _ := by ring
    have hSj : S (16 * j + (slot0 groups p + i)) = (slot0 groups p + i) * (16 * m) + (16 * (j % m) + j / m) := by
      simp only [hS]
      rw [q3, srcA hm0 q1 q2 (by omega)]
      ring
    have hlt : (slot0 groups p + i) * (16 * m) + (16 * (j % m) + j / m) < 15 * (16 * m) := by
      have : (slot0 groups p + i) * (16 * m) ≤ 14 * (16 * m) := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨v1, v2⟩ := hfv p hp i hi _ hπj
    beta_reduce
    constructor
    · rw [if_pos (by omega : (32 * j + 2 * (slot0 groups p + i)) % 2 = 0), show (32 * j + 2 * (slot0 groups p + i)) / 2 = 16 * j + (slot0 groups p + i) by omega, hSj, if_pos hlt, v1]
      ring
    · rw [if_neg (by omega : ¬ (32 * j + (2 * (slot0 groups p + i) + 1)) % 2 = 0),
        show (32 * j + (2 * (slot0 groups p + i) + 1)) / 2 = 16 * j + (slot0 groups p + i) by omega, hSj, if_pos hlt, v2]
      ring
  · have h1 : j % 16 ≤ 15 := by omega
    have h2 : m * (j % 16) ≤ m * 15 := Nat.mul_le_mul_left _ h1
    omega
  · have h1 : j / 16 < m := by omega
    beta_reduce
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mul_add_div hm0, Nat.div_eq_of_lt h1, show 16 * (j / 16) + (j % 16 + 0) = j by omega]
set_option maxRecDepth 100000 in
theorem posGD_sound (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (hF : P.F = 64) (h16 : 16 ∣ P.n) (h0 : 0 < P.n)
    (hl : l.H = 12 ∧ l.tt = 32312 ∧ l.bw = 22) (hg : rowsN groups = true) (hk : kwOf groups = 15) (hZ : ZHolds P l groups Z z) (h : posGD P.n groups Z a θ = true) :
    ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ := by
  obtain ⟨hH, htt, hbw⟩ := hl
  have e24 : 2 * l.H = 24 := by rw [hH]
  obtain ⟨g0, g1, g2, g3, hgs, -, -⟩ := rowsN_iff hg
  obtain ⟨u, z', hu, hub, hz, hon⟩ := conv_data hF h16 h0 hbw (by rw [hgs]; rfl) hk hZ
  intro x y j hx hy hj
  unfold Vz
  rw [e24] at hx hy ⊢
  rw [htt]
  obtain ⟨j', hj', e⟩ := hon j hj
  have h' : posD P.n groups (convG P.n Z) a θ = true := by rw [← convD_eq h0]; exact h
  have fin := posD_sound (d := fun k j => u (32 * j + k) - 2 ^ 22) (z := z') h0 hg hu (fun i _ => (hub i).1) (fun i _ => (hub i).2) (fun k _ j _ => by ring) hz h' x y j' hx hy hj'
  have e2 : Vint groups (ctN 32312 24) (snN 32312 24) z' 1 x y j' = Vint groups (ctN 32312 24) (snN 32312 24) z 1 x y j := by
    simp only [Vint, Yint, e]
  rw [e2] at fin
  exact fin
end E99Hoop.Slim.W4.H
end

section -- E99Hoop.Slim.W4.RowE
namespace E99Hoop.Slim.W4.E
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H
set_option maxRecDepth 100000 in
theorem SI_pos (v : ℕ) : (SI.mk false v).z = (v : ℤ) := by simp [SI.z]
set_option maxRecDepth 100000 in
theorem SI_neg (v : ℕ) : (SI.mk true v).z = -(v : ℤ) := by simp [SI.z]
set_option maxRecDepth 100000 in
theorem stepX_int {t : Tx} {acc : ℕ} (h : t.x * t.c.v ≤ acc) : ((stepX acc t : ℕ) : ℤ) = acc + (t.x : ℤ) * t.c.z := by
  obtain ⟨x, ⟨ng, v⟩⟩ := t
  cases ng
  · show ((acc + x * v : ℕ) : ℤ) = acc + (x : ℤ) * (SI.mk false v).z
    rw [SI_pos, Nat.cast_add, Nat.cast_mul]
  · show ((acc - x * v : ℕ) : ℤ) = acc + (x : ℤ) * (SI.mk true v).z
    rw [SI_neg, Nat.cast_sub h, Nat.cast_mul]; ring
set_option maxRecDepth 100000 in
theorem accX_int {B : ℕ} : ∀ (T : List Tx) (acc : ℕ), (∀ t ∈ T, t.x * t.c.v ≤ B) → T.length * B ≤ acc →
    ((accX T acc : ℕ) : ℤ) = acc + (T.map fun t : Tx => (t.x : ℤ) * t.c.z).sum ∧ acc ≤ accX T acc + T.length * B
  | [], acc, _, _ => by simp [accX]
  | t :: T, acc, h, hl => by
    have ht := h t List.mem_cons_self
    simp only [List.length_cons, Nat.succ_mul] at hl
    have hs := stepX_int (t := t) (acc := acc) (ht.trans (by omega))
    have hz : |(t.x : ℤ) * t.c.z| ≤ (B : ℤ) := by
      rw [abs_mul, SIabs, abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast ht
    have hz' := abs_le.1 hz
    have h1 : T.length * B ≤ stepX acc t := by
      have h5 : ((T.length * B : ℕ) : ℤ) ≤ ((stepX acc t : ℕ) : ℤ) := by
        rw [hs]
        have h6 : ((T.length * B + B : ℕ) : ℤ) ≤ acc := by exact_mod_cast hl
        rw [Nat.cast_add] at h6; linarith
      exact_mod_cast h5
    have ih := accX_int T (stepX acc t) (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) h1
    have e : accX (t :: T) acc = accX T (stepX acc t) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [ih.1, hs, List.map_cons, List.sum_cons]; ring
    · have h2 := ih.2
      have h3 : (acc : ℤ) ≤ ((stepX acc t : ℕ) : ℤ) + B := by rw [hs]; linarith [hz'.1]
      have h4 : acc ≤ stepX acc t + B := by exact_mod_cast h3
      simp only [List.length_cons, Nat.succ_mul]
      omega
variable {n Z : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ}
set_option maxRecDepth 100000 in
theorem digE_val (hn : 0 < n) (hx : IsPack 32 (32 * n) Z u) (h0 : ∀ i < 32 * n, 0 ≤ u i) (h1 : ∀ i < 32 * n, u i < 2 ^ 32) {k : ℕ} (hk : k < 32) :
    ((digE (ceOf n).m0 Z k : ℕ) : ℤ) = pz 1024 n (fun j => u (32 * j + k)) := by
  have e : digE (ceOf n).m0 Z k = (Z >>> (32 * k)) &&& ((2 ^ 32 - 1) * rep (32 * 32) n) := by
    show (Z >>> (32 * k)) &&& (4294967295 * repR n n) = _
    rw [repR_eq]
    norm_num
  have h2 := hx.drop h0 h1 k
  have h3 := h2.pick (k := 32) (s := 0) (m := 32) (c := n) (by norm_num) (by norm_num) (fun i hi => h0 _ (by omega)) (fun i hi => h1 _ (by omega)) (by omega) (by norm_num)
    (fun i hi => by simpa using h1 (k + 32 * i) (by omega))
  rw [Nat.shiftRight_zero] at h3
  unfold IsPack at h3
  rw [e, h3, pz]
  refine Finset.sum_congr rfl fun i _ => ?_
  show u (k + 32 * i) / 2 ^ 0 * _ = _
  rw [pow_zero, Int.ediv_one, add_comm k (32 * i)]
set_option maxRecDepth 100000 in
def clE (w : PairCert.Wave) (l : ℕ) : ℤ := if l ≤ 12 then ctv (w.q * l) else if w.up = true then snv (w.q * (l - 12)) else -snv (w.q * (l - 12))
set_option maxRecDepth 100000 in
theorem cE_z {w : PairCert.Wave} (hq : w.q < 4) : (cE w).z = pz 42 24 (clE w) := by
  obtain ⟨q, up⟩ := w
  have h : ∀ q < 4, (cE ⟨q, true⟩).z = pz 42 24 (clE ⟨q, true⟩) ∧ (cE ⟨q, false⟩).z = pz 42 24 (clE ⟨q, false⟩) := by decide +kernel
  cases up
  · exact (h q hq).2
  · exact (h q hq).1
set_option maxRecDepth 100000 in
theorem clE_le (w : PairCert.Wave) (l : ℕ) : |clE w l| ≤ 2 ^ 15 := by
  unfold clE
  split_ifs
  · exact (ctv_le _).trans (by norm_num)
  · exact (ctv_le _).trans (by norm_num)
  · rw [abs_neg]; exact (ctv_le _).trans (by norm_num)
set_option maxRecDepth 100000 in
theorem dig_mul {D : ℕ} {v : ℕ → ℤ} (hD : (D : ℤ) = pz 1024 n v) {c : SI} {f : ℕ → ℤ} (hc : c.z = pz 42 24 f) : (D : ℤ) * c.z = pn n fun j l => v j * f l := by
  have h : pn n (fun j l => v j * f l) = pz 42 24 f * pz 1024 n v := by
    rw [← pz_smul]
    exact pz_congr fun j _ => by rw [pz_smul, mul_comm]
  rw [hD, hc, h, mul_comm]
set_option maxRecDepth 100000 in
theorem dig_le {D : ℕ} {v : ℕ → ℤ} (hD : (D : ℤ) = pz 1024 n v) (h0 : ∀ j < n, 0 ≤ v j ∧ v j < 2 ^ 23) {c : SI} {f : ℕ → ℤ} (hc : c.z = pz 42 24 f) (hf : ∀ l, |f l| ≤ 2 ^ 15) :
    D * c.v ≤ 2 ^ 1005 * rep 1024 n := by
  have h := dig_mul hD hc
  have h2 : ((D * c.v : ℕ) : ℤ) = |(D : ℤ) * c.z| := by rw [abs_mul, SIabs, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul]
  have hr : 2 ^ 38 * rep 42 24 ≤ 2 ^ 1005 := by decide +kernel
  have hr' : (2 : ℤ) ^ 38 * (rep 42 24 : ℕ) ≤ 2 ^ 1005 := by exact_mod_cast hr
  have h3 : |pn n (fun j l => v j * f l)| ≤ 2 ^ 1005 * (rep 1024 n : ℕ) := by
    refine abs_pz_le (w := 1024) (by norm_num) fun j hj => ?_
    refine (abs_pz_le (w := 42) (by norm_num) (M := 2 ^ 38) fun y _ => ?_).trans hr'
    rw [abs_mul, abs_of_nonneg (h0 j hj).1]
    calc v j * |f y| ≤ 2 ^ 23 * 2 ^ 15 := mul_le_mul (h0 j hj).2.le (hf _) (abs_nonneg _) (by positivity)
      _ = 2 ^ 38 := by norm_num
  have h4 : ((D * c.v : ℕ) : ℤ) ≤ ((2 ^ 1005 * rep 1024 n : ℕ) : ℤ) := by rw [h2, h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact h3
  exact_mod_cast h4
set_option maxRecDepth 100000 in
theorem gsum_congr {F G : ℕ → PairCert.Wave → ℤ} : ∀ (g : List PairCert.Wave) (s : ℕ), (∀ i w, w ∈ g → s ≤ i → i < s + g.length → F i w = G i w) → gsum F g s = gsum G g s
  | [], _, _ => rfl
  | w :: g, s, h => by
    rw [gsum, gsum, h s w List.mem_cons_self le_rfl (by simp only [List.length_cons]; omega),
      gsum_congr g (s + 1) fun i w' hw h1 h2 => h i w' (List.mem_cons_of_mem _ hw) (by omega) (by simp only [List.length_cons]; omega)]
set_option maxRecDepth 100000 in
theorem gsum_add (F G : ℕ → PairCert.Wave → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), gsum (fun i w => F i w + G i w) g s = gsum F g s + gsum G g s
  | [], _ => by simp [gsum]
  | w :: g, s => by rw [gsum, gsum, gsum, gsum_add F G g (s + 1)]; ring
set_option maxRecDepth 100000 in
theorem gsum_sub (F G : ℕ → PairCert.Wave → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), gsum (fun i w => F i w - G i w) g s = gsum F g s - gsum G g s
  | [], _ => by simp [gsum]
  | w :: g, s => by rw [gsum, gsum, gsum, gsum_sub F G g (s + 1)]; ring
set_option maxRecDepth 100000 in
theorem pn_gsum (n : ℕ) (h : ℕ → PairCert.Wave → ℕ → ℕ → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), gsum (fun i w => pn n (h i w)) g s = pn n fun j l => gsum (fun i w => h i w j l) g s
  | [], _ => by simp [gsum, pn, pz]
  | w :: g, s => by
    rw [gsum, pn_gsum n h g (s + 1), ← pn_add]; rfl
set_option maxRecDepth 100000 in
theorem map_gsum (φ : PairCert.Wave → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), (g.map φ).sum = gsum (fun _ w => φ w) g s
  | [], _ => rfl
  | w :: g, s => by rw [List.map_cons, List.sum_cons, gsum, map_gsum φ g (s + 1)]
set_option maxRecDepth 100000 in
theorem txG_cons (m0 Z e : ℕ) (w : PairCert.Wave) (g : List PairCert.Wave) (s : ℕ) : txG m0 Z e (w :: g) s = Tx.mk (digE m0 Z (2 * s + e)) (cE w) :: txG m0 Z e g (s + 1) := rfl
set_option maxRecDepth 100000 in
theorem txG_sum (m0 Z e : ℕ) (φ : Tx → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), ((txG m0 Z e g s).map φ).sum = gsum (fun i w => φ ⟨digE m0 Z (2 * i + e), cE w⟩) g s
  | [], _ => rfl
  | w :: g, s => by rw [txG_cons, List.map_cons, List.sum_cons, gsum, txG_sum m0 Z e φ g (s + 1)]
set_option maxRecDepth 100000 in
theorem txG_len (m0 Z e : ℕ) : ∀ (g : List PairCert.Wave) (s : ℕ), (txG m0 Z e g s).length = g.length
  | [], _ => rfl
  | w :: g, s => by rw [txG_cons, List.length_cons, List.length_cons, txG_len m0 Z e g (s + 1)]
set_option maxRecDepth 100000 in
theorem txG_mem (m0 Z e : ℕ) : ∀ (g : List PairCert.Wave) (s : ℕ), ∀ t ∈ txG m0 Z e g s, ∃ i, ∃ w ∈ g, i < s + g.length ∧ t = ⟨digE m0 Z (2 * i + e), cE w⟩
  | [], _, t, ht => by simp [txG] at ht
  | w :: g, s, t, ht => by
    rw [txG_cons] at ht
    rcases List.mem_cons.1 ht with h | h
    · exact ⟨s, w, List.mem_cons_self, by simp only [List.length_cons]; omega, h⟩
    · obtain ⟨i, w', h1, h2, h3⟩ := txG_mem m0 Z e g (s + 1) t h
      exact ⟨i, w', List.mem_cons_of_mem _ h1, by simp only [List.length_cons]; omega, h3⟩
set_option maxRecDepth 100000 in
theorem a0E_val (n : ℕ) : ((ceOf n).a0 : ℤ) = 64 * 2 ^ (1024 * n) + 2 ^ 41 * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) := by
  have e : (ceOf n).a0 = 64 * 2 ^ (1024 * n) + 2199023255552 * rep 42 24 * rep 1024 n := by
    show Nat.add (Nat.mul 64 (Nat.shiftLeft 1 (Nat.mul 1024 n))) (Nat.mul (Nat.mul 2199023255552 (repS 42 24)) (repR n n)) = _
    rw [repR_eq, repS_eq]
    show 64 * (1 <<< (1024 * n)) + 2199023255552 * rep 42 24 * rep 1024 n = _
    rw [Nat.shiftLeft_eq, one_mul]
  rw [e]
  generalize rep 42 24 = o
  generalize rep 1024 n = R
  generalize 1024 * n = m
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat]
  ring
set_option maxRecDepth 100000 in
theorem a0E_ge (n : ℕ) : 32 * (2 ^ 1005 * rep 1024 n) ≤ (ceOf n).a0 := by
  have h1 := rep1024 n
  have hRp : (0 : ℤ) ≤ (rep 1024 n : ℕ) := Int.natCast_nonneg _
  have hop : (0 : ℤ) ≤ (rep 42 24 : ℕ) := Int.natCast_nonneg _
  have h2 := a0E_val n
  have key : ((32 * (2 ^ 1005 * rep 1024 n) : ℕ) : ℤ) ≤ ((ceOf n).a0 : ℤ) := by
    rw [h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    clear h2
    generalize ((rep 1024 n : ℕ) : ℤ) = R at *
    generalize ((rep 42 24 : ℕ) : ℤ) = o at *
    generalize (2 : ℤ) ^ (1024 * n) = U at *
    have h3 : (0 : ℤ) ≤ 2 ^ 41 * (o * R) := mul_nonneg (by norm_num) (mul_nonneg hop hRp)
    have h4 : (32 * 2 ^ 1005 : ℤ) ≤ 64 * (2 ^ 1024 - 1) := by
      have hp : (2 : ℤ) ^ 1005 * 2 ≤ 2 ^ 1024 := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      have hpos : (1 : ℤ) ≤ 2 ^ 1005 := one_le_pow₀ (by norm_num)
      have hsub : (2 : ℤ) ^ 1005 ≤ 2 ^ 1024 - 1 :=
        le_sub_iff_add_le.2 (((add_le_add (le_refl _) hpos).trans_eq (mul_two _).symm).trans hp)
      have h0 : (0 : ℤ) ≤ 2 ^ 1024 - 1 := (zero_le_one.trans hpos).trans hsub
      exact (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℤ) ≤ 32)).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (32 : ℤ) ≤ 64) h0)
    have h5 : (32 * 2 ^ 1005 : ℤ) * R ≤ 64 * (2 ^ 1024 - 1) * R := mul_le_mul_of_nonneg_right h4 hRp
    have h6 : 64 * ((2 : ℤ) ^ 1024 - 1) * R = 64 * (U - 1) := by rw [← h1]; ring
    have h7 : (32 : ℤ) * (2 ^ 1005 * R) = 32 * 2 ^ 1005 * R := by ring
    rw [h7]
    exact (h5.trans_eq h6).trans (by linarith only [h3])
  exact_mod_cast key
set_option maxRecDepth 100000 in
def rowX (d : ℕ → ℕ → ℤ) (e : ℕ) (g : List PairCert.Wave) (st j l : ℕ) : ℤ := gsum (fun i w => d (2 * i + e) j * clE w l) g st
set_option maxRecDepth 100000 in
theorem rowE_val (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) {e st : ℕ} {g : List PairCert.Wave} (he : e < 2) (hl : g.length ≤ 8) (hs : st + g.length ≤ 15) (hq : ∀ w ∈ g, w.q < 4) :
    ((rowE (ceOf n) Z e g st : ℕ) : ℤ) = 64 * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + rowX d e g st j l) := by
  have hbz : (((ceOf n).bz : ℕ) : ℤ) = pz 1024 n (fun _ => 2 ^ 22) := by
    have h : (ceOf n).bz = 4194304 * rep 1024 n := by
      show Nat.mul 4194304 (repR n n) = _
      rw [repR_eq]; rfl
    rw [h, pz_const (by norm_num), Nat.cast_mul]; norm_num
  have hdig : ∀ k < 30, ((digE (ceOf n).m0 Z k : ℕ) : ℤ) = pz 1024 n (fun j => u (32 * j + k)) := fun k hk =>
    digE_val hn hZ hu0 (fun i hi => (hu1 i hi).trans (by norm_num)) (by omega)
  have hng : ∀ w ∈ g, (negS (cE w)).z = pz 42 24 (fun l => -clE w l) := fun w hw => by rw [negS_z, cE_z (hq w hw), pz_neg]
  have e1 : stE (ceOf n) g = accX (g.map fun w : PairCert.Wave => Tx.mk (ceOf n).bz (negS (cE w))) (ceOf n).a0 := by unfold stE; rw [mapL_eq]
  have l1 : ∀ t ∈ g.map (fun w : PairCert.Wave => Tx.mk (ceOf n).bz (negS (cE w))), t.x * t.c.v ≤ 2 ^ 1005 * rep 1024 n := fun t ht => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ht
    exact dig_le hbz (fun _ _ => ⟨by norm_num, by norm_num⟩) (hng w hw) (fun l => by rw [abs_neg]; exact clE_le w l)
  have l2 : ∀ t ∈ txG (ceOf n).m0 Z e g st, t.x * t.c.v ≤ 2 ^ 1005 * rep 1024 n := fun t ht => by
    obtain ⟨i, w, hw, hi, rfl⟩ := txG_mem _ _ _ g st t ht
    exact dig_le (hdig _ (by omega)) (fun j hj => ⟨hu0 _ (by omega), hu1 _ (by omega)⟩) (cE_z (hq w hw)) (clE_le w)
  have n1 : (g.map fun w : PairCert.Wave => Tx.mk (ceOf n).bz (negS (cE w))).length = g.length := List.length_map _
  have n2 := txG_len (ceOf n).m0 Z e g st
  have ha := a0E_ge n
  have hsum : ((rowE (ceOf n) Z e g st : ℕ) : ℤ) = ((ceOf n).a0 : ℤ) + ((g.map fun w : PairCert.Wave => Tx.mk (ceOf n).bz (negS (cE w))).map fun t : Tx => (t.x : ℤ) * t.c.z).sum +
      ((txG (ceOf n).m0 Z e g st).map fun t : Tx => (t.x : ℤ) * t.c.z).sum := by
    show ((accX (txG (ceOf n).m0 Z e g st) (stE (ceOf n) g) : ℕ) : ℤ) = _
    rw [e1]
    generalize 2 ^ 1005 * rep 1024 n = B at l1 l2 ha
    generalize (g.map fun w : PairCert.Wave => Tx.mk (ceOf n).bz (negS (cE w))) = L1 at l1 n1 ⊢
    generalize txG (ceOf n).m0 Z e g st = L2 at l2 n2 ⊢
    generalize (ceOf n).a0 = a0 at ha ⊢
    have h8 : g.length * B ≤ 8 * B := Nat.mul_le_mul_right _ hl
    have h1 := accX_int (B := B) L1 a0 l1 (by rw [n1]; omega)
    have h1' := h1.2
    rw [n1] at h1'
    have h2 := accX_int (B := B) L2 (accX L1 a0) l2 (by
      rw [n2]
      generalize accX L1 a0 = acc1 at h1' ⊢
      generalize g.length * B = TB at h1' h8 ⊢
      omega)
    rw [h2.1, h1.1]
  have s1 : ((g.map fun w : PairCert.Wave => Tx.mk (ceOf n).bz (negS (cE w))).map fun t : Tx => (t.x : ℤ) * t.c.z).sum = pn n fun _ l => gsum (fun _ w => 2 ^ 22 * -clE w l) g st := by
    rw [List.map_map, map_gsum _ g st, ← pn_gsum]
    exact gsum_congr g st fun i w hw _ _ => dig_mul hbz (hng w hw)
  have s2 : ((txG (ceOf n).m0 Z e g st).map fun t : Tx => (t.x : ℤ) * t.c.z).sum = pn n fun j l => gsum (fun i w => u (32 * j + (2 * i + e)) * clE w l) g st := by
    rw [txG_sum, ← pn_gsum]
    exact gsum_congr g st fun i w hw _ hi => dig_mul (hdig _ (by omega)) (cE_z (hq w hw))
  have hc := pn_const n (2 ^ 41)
  rw [hsum, s1, s2, a0E_val, pn_add, hc, add_assoc, add_assoc, ← pn_add]
  refine congrArg (fun t : ℤ => 64 * 2 ^ (1024 * n) + (2 ^ 41 * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) + t)) ?_
  refine pn_congr fun j hj l _ => ?_
  rw [← gsum_add]
  refine gsum_congr g st fun i w _ _ hi => ?_
  rw [hd _ (by omega) j hj]; ring
end E99Hoop.Slim.W4.E
end

section -- E99Hoop.Slim.S02.KA32_m7_384
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
set_option maxRecDepth 1000000 in
def p256 : Nat := Nat.pow 2 256
set_option maxRecDepth 1000000 in
def p65536 : Nat := Nat.pow p256 256
set_option maxRecDepth 1000000 in
def pow2F (n : Nat) : Nat := @Bool.rec (fun _ => Nat) (@Bool.rec (fun _ => Nat) (Nat.mul (Nat.pow p65536 (Nat.div n 65536)) (Nat.mul (Nat.pow p256 (Nat.mod (Nat.div n 256) 256)) (Nat.pow 2 (Nat.mod n 256)))) (Nat.mul (Nat.pow p256 (Nat.div n 256)) (Nat.pow 2 (Nat.mod n 256))) (Nat.blt n 65536)) (Nat.pow 2 n) (Nat.blt n 256)
set_option maxRecDepth 1000000 in
def catLF (w : Nat) (l : List Nat) : Nat := @List.rec Nat (fun _ => Nat) 0 (fun a _ ih => Nat.add a (Nat.mul ih (pow2F w))) l
set_option maxRecDepth 1000000 in
def repF (w k : Nat) : Nat := Nat.div (Nat.sub (pow2F (Nat.mul w k)) 1) (Nat.sub (pow2F w) 1)
set_option maxRecDepth 1000000 in
def conF (P : Par) : Con :=
  let B : Nat → Nat := fun k => pow2F (Nat.mul P.F k)
  let n : Nat := Nat.mul P.c P.nc
  let b0 : Nat := pow2F (Nat.add P.su 1)
  let bE : Nat := pow2F (Nat.add P.se 1)
  let gb : Nat := pow2F (Nat.add P.sm 2)
  let sX : Nat := Nat.sub (Nat.add P.sm (Nat.add P.se 1)) P.sx
  let tau : Nat := Nat.sub (Nat.add 20 P.ff) P.L
  { nn := Nat.mul 12 (pow2F P.L), mm := Nat.div (Nat.mul 12 (pow2F P.L)) n, tau := tau, st := Nat.div (Nat.mul 12 (pow2F 20)) n, ff := P.ff, FF := P.F, w6 := Nat.mul 6 (pow2F (Nat.sub (Nat.mul 3 tau) P.sw)), w2 := Nat.mul 2 (pow2F (Nat.sub (Nat.mul 3 tau) P.sw)), c := P.c, nc := P.nc, nc3 := Nat.div P.nc 3, fc := Nat.mul P.F P.c, mc := Nat.sub (B P.c) 1, r1 := repF P.F P.c, rn := repF P.F n, su := P.su, b1 := Nat.mul b0 (repF P.F P.c), topD := Nat.sub (B P.c) (Nat.mul b0 (repF P.F P.c)), r46 := repF (Nat.mul 46 P.F) P.c, m47 := Nat.mul (Nat.sub (B 1) 1) (repF (Nat.mul 47 P.F) P.c), topS := Nat.sub (B (Nat.mul 47 P.c)) (Nat.mul b0 (repF (Nat.mul 47 P.F) P.c)), kpD := Nat.mul (Nat.add (Nat.mul b0 (pow2F P.su)) (pow2F (Nat.sub P.su 1))) (repF P.F (Nat.add (Nat.mul 48 P.c) 1)), m48D := Nat.mul (Nat.sub (pow2F (Nat.add P.su 2)) 1) (repF (Nat.mul 48 P.F) P.c), q47 := Nat.sub (B 47) 1, mU := Nat.mul (Nat.sub (pow2F (Nat.add P.su 2)) 1) (repF P.F n), kU := Nat.mul (Nat.add (Nat.mul (pow2F (Nat.add P.su 1)) b0) (pow2F P.su)) (repF P.F n), r45 := repF (Nat.mul 45 P.F) P.c, m46 := Nat.mul (Nat.sub (B 1) 1) (repF (Nat.mul 46 P.F) P.c), topQ := Nat.sub (B (Nat.mul 46 P.c)) (Nat.mul b0 (repF (Nat.mul 46 P.F) P.c)), kpE := Nat.mul (Nat.add (pow2F (Nat.add (Nat.mul 2 P.su) 1)) (pow2F (Nat.sub (Nat.sub (Nat.mul 2 P.su) P.se) 1))) (repF P.F (Nat.add (Nat.mul 47 P.c) 1)), shE := Nat.sub (Nat.mul 2 P.su) P.se, m47E := Nat.mul (Nat.sub (pow2F (Nat.add P.se 2)) 1) (repF (Nat.mul 47 P.F) P.c), topE := Nat.sub (B (Nat.mul 47 P.c)) (Nat.mul bE (repF (Nat.mul 47 P.F) P.c)), s47 := Nat.mul 47 P.F, fn := Nat.mul P.F n, gk := 0, sw := P.sw, mG := 0, topG := Nat.sub (B P.c) (Nat.mul gb (repF P.F P.c)), kpX := Nat.mul (Nat.add (pow2F (Nat.sub P.F 2)) (pow2F (Nat.sub sX 1))) (repF P.F (Nat.add (Nat.mul 48 P.c) 1)), shX := sX, m48X := Nat.mul (Nat.sub (pow2F (Nat.sub P.F sX)) 1) (repF (Nat.mul 48 P.F) P.c), bX := pow2F (Nat.sub (Nat.sub P.F 2) sX), tt := P.tt, t48 := 0, r48 := 0, rc := 0, kY := 0, k0 := 0, w48 := Nat.mul (Nat.mul 48 P.F) P.c, s48 := Nat.mul 48 P.F, m3 := 0, rA := 0, topA := 0, top := 0 }
set_option maxRecDepth 1000000 in
def blockQF (F S J b z : Nat) : Pr := (fun l : List Cs => Pr.mk (catLF F (mapL (fun w : Cs => rnd S w.c) l)) (catLF F (mapL (fun w : Cs => rnd S w.s) l))) (turnsL (stepC J) b (csGo (tabAt J) (Nat.mul b z)))
set_option maxRecDepth 1000000 in
def quarterF (F S J b m : Nat) : Pr := (fun l : List Pr => Pr.mk (catLF (Nat.mul F b) (mapL Pr.re l)) (catLF (Nat.mul F b) (mapL Pr.im l))) (mapL (blockQF F S J b) (iota 0 m))
set_option maxRecDepth 1000000 in
def rowCF (F S q u v : Nat) : Nat := Nat.sub (Nat.add (Nat.add (Nat.mul S (repF F (Nat.mul 4 q))) u) (Nat.mul v (pow2F (Nat.mul F (Nat.mul 3 q))))) (Nat.add (Nat.mul v (pow2F (Nat.mul F q))) (Nat.mul u (pow2F (Nat.mul F (Nat.mul 2 q)))))
set_option maxRecDepth 1000000 in
def rowSnF (F S q u v : Nat) : Nat := Nat.sub (Nat.add (Nat.add (Nat.mul S (repF F (Nat.mul 4 q))) v) (Nat.mul u (pow2F (Nat.mul F q)))) (Nat.add (Nat.mul v (pow2F (Nat.mul F (Nat.mul 2 q)))) (Nat.mul u (pow2F (Nat.mul F (Nat.mul 3 q)))))
set_option maxRecDepth 1000000 in
def baseRF (Q : Par) (k : CP) (co si N mm h r : Nat) : List Pr := (fun l : List (List Nat) => zipL (fun (i β : Nat) => (fun x : Nat => Pr.mk x (Nat.sub (Nat.mul (Nat.mul 2 β) (repF Q.F h)) x)) (catLF Q.F (mapL (fun b : List Nat => nthL 0 b i) l))) (iota 0 7) (biases k)) (mapL (fun i : Nat => baseD k co si N (Nat.add r (Nat.mul mm i))) (iota 0 h))
set_option maxRecDepth 1000000 in
def sgEOff (Q : Par) : Pr := (fun (p2_47 r47 : Nat) => Pr.mk (Nat.sub p2_47 (Nat.mul (Nat.mul 3 (pow2F Q.se)) r47)) (Nat.sub p2_47 (Nat.mul (pow2F (Nat.add Q.se 1)) r47))) (pow2F (Nat.mul (Nat.mul 47 Q.F) Q.c)) (repF (Nat.mul 47 Q.F) Q.c)
set_option maxRecDepth 1000000 in
def sgEF (eOff e : Pr) : Pr := Pr.mk (Nat.add e.re eOff.re) (Nat.add e.im eOff.im)
set_option maxRecDepth 1000000 in
def cutsF (KQ : Con) (eOff G : Pr) (e : List Pr) : List Pr := mapL (cutX KQ) (prodC KQ G (mapL (sgEF eOff) e))
set_option maxRecDepth 1000000 in
def joinF (pJ mJ : Nat) (l : List Nat) : Nat := @List.rec Nat (fun _ => Nat) 0 (fun a _ ih => Nat.add (Nat.mod a mJ) (Nat.mul ih pJ)) l
set_option maxRecDepth 1000000 in
def offFF (Q : Par) (f : Nat) : Off := (fun w : Cs => (fun g : Nat → Nat => Off.mk f (g w.c) (g w.s)) (fun v : Nat => Nat.div (Nat.add (Nat.mul (Nat.mul (pow2F (Nat.add Q.su 1)) 7952612221854180428156873215033002147388781540663) v) (Nat.mul 3 (pow2F 320))) (Nat.mul 6 (pow2F 320)))) (csU f)
set_option maxRecDepth 1000000 in
def poleRF (K : List ℕ) (k : CP) (h : Nat) (w : IntWave) (x : ℤ) : Nat := catLF (Nat.mul k.F h) (mapL (fun j : ℤ => (fun z : ℤ => Nat.sub (Nat.add (pow2F k.sm) (poleN K k w (Int.toNat z))) (poleN K k w (Int.toNat (Int.neg z)))) (Int.mul x j)) (jas w))
set_option maxRecDepth 1000000 in
def rowOF (K : List ℕ) (k : CP) (pJ mJ bJ bP h r : Nat) (w : IntWave) (x : ℤ) (l : List Nat) : Nat := @Nat.rec (fun _ => Nat) (Nat.sub (Nat.add (joinF pJ mJ l) (poleRF K k h w x)) (Nat.add bJ bP)) (fun _ _ => Nat.sub (joinF pJ mJ l) bJ) r
set_option maxRecDepth 1000000 in
def waveFF (K : List ℕ) (Q : Par) (k : CP) (KQ : Con) (eOff : Pr) (pJ mJ bJ bP rG1 rG2 mG h r : Nat) (R : List Pr) (w : IntWave) (e : List Pr) : Pr := (fun l : List Pr => Pr.mk (rowOF K k pJ mJ bJ bP h r w w.c.1 (mapL Pr.re l)) (rowOF K k pJ mJ bJ bP h r w w.c.2 (mapL Pr.im l))) (cutsF KQ eOff (Pr.mk (Nat.mul rG1 (Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul (mu K k w) (comb (coefs (fun z : ℤ × ℤ => z.2) w) R)) rG2) (Nat.mul (Nat.mul (mu K k w) (biasS (coefs (fun z : ℤ × ℤ => z.2) w) (biases k))) (repF Q.F h))) k.t) mG)) (Nat.mul rG1 (Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul (mu K k w) (comb (coefs (fun z : ℤ × ℤ => Int.neg z.1) w) R)) rG2) (Nat.mul (Nat.mul (mu K k w) (biasS (coefs (fun z : ℤ × ℤ => Int.neg z.1) w) (biases k))) (repF Q.F h))) k.t) mG))) e)
set_option maxRecDepth 1000000 in
def classFF (K : List ℕ) (Q : Par) (k : CP) (KQ : Con) (eOff : Pr) (pJ mJ bJ bP rG1 rG2 mG : Nat) (G : Glob) (gs : List (List IntWave)) (co si N mm h r : Nat) : List (List Pr) := (fun (R : List Pr) (o : Off) => zipL (fun (g : List IntWave) (e : List (List Pr)) => zipL (waveFF K Q k KQ eOff pJ mJ bJ bP rG1 rG2 mG h r R) g e) gs (eTable KQ G.groups (mapL (powers KQ G.cs G.sn G.cl G.sl G.one G.zero) (wChunks KQ G.sinT G.cosT o.x1 o.x2)))) (baseRF Q k co si N mm h r) (offFF Q (Nat.mul r (pow2F (Nat.sub 20 Q.L))))
set_option maxRecDepth 1000000 in
def circKF (K : List ℕ) (Q : Par) (k : CP) (G : Glob) (gs : List (List IntWave)) : Circ := (fun (KQ : Con) (eOff : Pr) (q : Pr) (N n : Nat) => (fun (h pJ mJ bJ bP : Nat) => (fun (rG1 rG2 mG co si : Nat) => mapL (classFF K Q k KQ eOff pJ mJ bJ bP rG1 rG2 mG G gs co si N (Nat.div N n) h) (iota 0 (Nat.div N n))) (repF (Nat.mul h Q.F) 6) (Nat.mul (Nat.add (pow2F (Nat.add (Nat.add Q.sm 2) k.t)) (pow2F (Nat.sub k.t 1))) (repF Q.F h)) (Nat.mul (Nat.sub (pow2F (Nat.add Q.sm 3)) 1) (repF Q.F h)) (rowCF k.F0 (pow2F k.s) (Nat.mul k.b0 k.m0) q.re q.im) (rowSnF k.F0 (pow2F k.s) (Nat.mul k.b0 k.m0) q.re q.im)) (Nat.div n 6) (pow2F (Nat.mul k.F Q.c)) (Nat.sub (pow2F (Nat.sub (Nat.mul 48 Q.F) k.F)) 1) (Nat.mul (Nat.sub (pow2F (Nat.sub (Nat.sub Q.F 2) (Nat.sub (Nat.add Q.sm (Nat.add Q.se 1)) Q.sx))) (pow2F k.sm)) (repF k.F n)) (Nat.mul (pow2F k.sm) (repF (Nat.mul k.F (Nat.div n 6)) 6))) (conF Q) (sgEOff Q) (quarterF k.F0 (pow2F k.s) Q.L k.b0 k.m0) (Nat.mul 12 (pow2F Q.L)) (Nat.mul Q.c Q.nc)
set_option maxRecDepth 1000000 in
def globFF (P : Par) (J b m M : Nat) (tr : Trig) (groups : List (List PairCert.Wave)) : Glob := (fun (q : Pr) (r : Nat) (c s : List Nat) => Glob.mk (rowSnF P.F (pow2F P.su) (Nat.mul b m) q.re q.im) (rowCF P.F (pow2F P.su) (Nat.mul b m) q.re q.im) (takeL c M) (takeL s M) (Nat.mul (Nat.add (nthL 0 c M) (pow2F (Nat.add P.su 1))) r) (Nat.mul (Nat.add (nthL 0 s M) (pow2F (Nat.add P.su 1))) r) (Nat.mul (Nat.mul 3 (pow2F P.su)) r) (Nat.mul (pow2F (Nat.add P.su 1)) r) tr groups) (quarterF P.F (pow2F P.su) J b m) (repF P.F P.c) (mapL (coefF P.su) (facsF 0 (Nat.succ M) 1)) (mapL (coefF P.su) (facsF 1 (Nat.succ M) 1))
set_option maxRecDepth 1000000 in
def gPF (l : Lay) (gs : List (List PairCert.Wave)) : Glob := globFF l.P l.J l.b l.m l.M (Trig.mk List.nil List.nil List.nil) gs
set_option maxRecDepth 1000000 in
def hPF (l : Lay) (gs : List (List PairCert.Wave)) : Glob := globFF l.Q l.J l.b l.m l.M' (Trig.mk List.nil List.nil List.nil) gs
set_option maxRecDepth 1000000 in
def encKF (l : Lay) (K : List Nat) (gs : List (List PairCert.Wave)) (T : List IntWave) : Nat := (fun G : Glob => catLF (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) (List.cons G.sinT (List.cons G.cosT (fT (circKF K l.Q l.k (hPF l gs) (groupsI T)))))) (gPF l gs)
set_option maxRecDepth 1000000 in
def encClassF (l : Lay) (K : List Nat) (T : List IntWave) (H : Glob) (co si r : Nat) : Nat := (fun (Q : Par) (k : CP) => (fun (KQ : Con) (eOff : Pr) (N n : Nat) => (fun (h pJ mJ bJ bP : Nat) => (fun (rG1 rG2 mG : Nat) => catLF (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) (fC (classFF K Q k KQ eOff pJ mJ bJ bP rG1 rG2 mG H (groupsI T) co si N (Nat.div N n) h r))) (repF (Nat.mul h Q.F) 6) (Nat.mul (Nat.add (pow2F (Nat.add (Nat.add Q.sm 2) k.t)) (pow2F (Nat.sub k.t 1))) (repF Q.F h)) (Nat.mul (Nat.sub (pow2F (Nat.add Q.sm 3)) 1) (repF Q.F h))) (Nat.div n 6) (pow2F (Nat.mul k.F Q.c)) (Nat.sub (pow2F (Nat.sub (Nat.mul 48 Q.F) k.F)) 1) (Nat.mul (Nat.sub (pow2F (Nat.sub (Nat.sub Q.F 2) (Nat.sub (Nat.add Q.sm (Nat.add Q.se 1)) Q.sx))) (pow2F k.sm)) (repF k.F n)) (Nat.mul (pow2F k.sm) (repF (Nat.mul k.F (Nat.div n 6)) 6))) (conF Q) (sgEOff Q) (Nat.mul 12 (pow2F Q.L)) (Nat.mul Q.c Q.nc)) l.Q l.k
set_option maxRecDepth 1000000 in
def qSinF (F S J b m : Nat) : Nat := (fun q : Pr => rowSnF F (pow2F S) (Nat.mul b m) q.re q.im) (quarterF F (pow2F S) J b m)
set_option maxRecDepth 1000000 in
def qCosF (F S J b m : Nat) : Nat := (fun q : Pr => rowCF F (pow2F S) (Nat.mul b m) q.re q.im) (quarterF F (pow2F S) J b m)
set_option maxRecDepth 1000000 in
theorem dC_of_catL {w y : ℕ} {z : List ℕ} {c : List (List Pr)} (hz : c.map List.length = z) (hb : ∀ g ∈ c, ∀ v ∈ g, v.re < 2 ^ w ∧ v.im < 2 ^ w) (hy : catL w (fC c) = y) : dC w y z 0 = c := by
  have h0' : y >>> (w * 0) = catL w (fC c ++ [0]) := by
    rw [mul_zero, Nat.shiftRight_zero, ← hy, catL_append]
    simp [catL_cons, catL_nil]
  have hs := (st_cat (fC c) 0 h0' fun a ha => by
    simp only [fC_eq, fG_eq, List.mem_flatMap] at ha
    obtain ⟨g, hg, v, hv, ha⟩ := ha
    obtain ⟨k1, k2⟩ := hb g hg v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption).1
  rw [← hz]
  exact dC_eq c 0 hs
set_option maxRecDepth 1000000 in
theorem tabL_split {l : Lay} {K : List ℕ} {gs : List (List PairCert.Wave)} {s : List ℤ} {T : List IntWave} {g : ℝ} {z : List ℕ} (hT : ∀ p < 5, ∀ w ∈ (groupsI T).getD p [], WOK K s w) (hWs : WavesOK (groupsC s T)) (hg0 : 0 ≤ g) (hg : g ≤ 3 / 10) (hS : ∀ β : ℝ, ((groupsC s T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ g) (hgs : wavesOf (groupsC s T) = gs) (hG : Lev.GrpOK gs) (hz : gs.map List.length = z) (h : OKK l gs) {gSin gCos : ℕ} (hSin : (gP l gs).sinT = gSin) (hCos : (gP l gs).cosT = gCos) {ys : List ℕ} (hys : (circK K l.Q l.k (l.H gs) (groupsI T)).map (fun c => catL (l.P.F * l.P.n) (fC c)) = ys) : Lev.TabL (groupsC s T) l.P (Glob.mk gSin gCos (gP l gs).cs (gP l gs).sn (gP l gs).cl (gP l gs).sl (gP l gs).one (gP l gs).zero (gP l gs).tr (gP l gs).groups) (ys.map fun y => dC (l.P.F * l.P.n) y z 0) g := by
  obtain ⟨h0, h1, h2, h3, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10', a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩, c1, c2⟩, _, _, b4⟩ := h
  have hQ := good_of h3
  have hP := good_of h0
  obtain ⟨td, d1, d2, d3⟩ := circK_sound hT hWs (fun β => (hS β).trans hg) ⟨hQ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10', a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩ c1 (pow_of hQ h2) (show (l.H gs).groups = wavesOf (groupsC s T) from hgs.symm) c2
  rw [hgs] at d1 d2
  have hs := circ_small hP hG.len d1 d2
  rw [hz] at hs
  have eG : Glob.mk gSin gCos (gP l gs).cs (gP l gs).sn (gP l gs).cl (gP l gs).sl (gP l gs).one (gP l gs).zero (gP l gs).tr (gP l gs).groups = gP l gs := by rw [← hSin, ← hCos]
  have eT : ys.map (fun y => dC (l.P.F * l.P.n) y z 0) = circK K l.Q l.k (l.H gs) (groupsI T) := by
    rw [← hys, List.map_map]
    conv_rhs => rw [← List.map_id (circK K l.Q l.k (l.H gs) (groupsI T))]
    refine List.map_congr_left fun c hc => dC_of_catL (hs c hc).1 (hs c hc).2 rfl
  rw [eG, eT]
  refine ⟨hP, hWs, hgs.symm, (by rw [hgs]; exact hG), ⟨l.M, pow_of hP h1⟩, ⟨td, d1, d2, d3⟩, fun i => hS _, ⟨hg0, hg.trans (by norm_num)⟩, ?_⟩
  rw [le_div_iff₀ (by norm_num)]
  have b5 : ((2560000 : ℕ) : ℝ) ≤ ((2 ^ l.P.su : ℕ) : ℝ) := Nat.cast_le.2 b4
  push_cast at b5
  linarith
set_option maxRecDepth 1000000 in
theorem tabL32_A_split {l : Lay} (h : OKK l wA) {gSin gCos : ℕ} (hSin : (gP l wA).sinT = gSin) (hCos : (gP l wA).cosT = gCos) {ys : List ℕ} (hys : (circK K32 l.Q l.k (l.H wA) (groupsI W15b198.tableA)).map (fun c => catL (l.P.F * l.P.n) (fC c)) = ys) : Lev.TabL (groupsC s32 W15b198.tableA) l.P (Glob.mk gSin gCos (gP l wA).cs (gP l wA).sn (gP l wA).cl (gP l wA).sl (gP l wA).one (gP l wA).zero (gP l wA).tr (gP l wA).groups) (ys.map fun y => dC (l.P.F * l.P.n) y [2, 6, 5, 2, 0] 0) (29 / 100) :=
  tabL_split (by decide +kernel) (wavesOK_of (by decide +kernel)) (by norm_num) (by norm_num) gsum32_A wavesOf32_A grp_A rfl h hSin hCos hys
set_option maxRecDepth 1000000 in
theorem tabL_R_split {l : Lay} (h : OKK l wR) {gSin gCos : ℕ} (hSin : (gP l wR).sinT = gSin) (hCos : (gP l wR).cosT = gCos) {ys : List ℕ} (hys : (circK K24 l.Q l.k (l.H wR) (groupsI W15b198.tableR)).map (fun c => catL (l.P.F * l.P.n) (fC c)) = ys) : Lev.TabL (groupsC s24 W15b198.tableR) l.P (Glob.mk gSin gCos (gP l wR).cs (gP l wR).sn (gP l wR).cl (gP l wR).sl (gP l wR).one (gP l wR).zero (gP l wR).tr (gP l wR).groups) (ys.map fun y => dC (l.P.F * l.P.n) y [2, 6, 5, 2, 0] 0) (29 / 100) :=
  tabL_split (by decide +kernel) (wavesOK_of (by decide +kernel)) (by norm_num) (by norm_num) KBnd.gsum24_R wavesOf_R grp_R rfl h hSin hCos hys
end E99Hoop.Slim.S02.Kn
namespace E99Hoop.Slim.S02.KA32_m7_384
open PairCert S04 S05 Kn
noncomputable section
set_option maxRecDepth 1000000 in
def l : Lay := layM 5
set_option maxRecDepth 1000000 in
noncomputable def litF : {y : Nat // encKF l K32 wA W15b198.tableA = y} := by
  refine ⟨?_, ?_⟩
  rotate_left
  · conv_lhs => whnf
set_option maxRecDepth 1000000 in
theorem lit_eq : encK l K32 wA W15b198.tableA = litF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
noncomputable def lit : {y : Nat // encK l K32 wA W15b198.tableA = y} := ⟨litF.1, lit_eq⟩
set_option maxRecDepth 1000000 in
def glob : Glob := decK l wA lit.1
set_option maxRecDepth 1000000 in
def circ : Circ := decC l [2, 6, 5, 2, 0] lit.1
set_option maxRecDepth 1000000 in
theorem tab_ok : Lev.TabL (groupsC s32 W15b198.tableA) l.P glob circ (29 / 100) := tabL32_A (by decide +kernel) lit.2
end
end E99Hoop.Slim.S02.KA32_m7_384
end

section -- E99Hoop.Slim.S02.KA32_m7_768
namespace E99Hoop.Slim.S02.KA32_m7_768
open PairCert S04 S05 Kn
noncomputable section
set_option maxRecDepth 1000000 in
def l : Lay := layM 6
set_option maxRecDepth 1000000 in
noncomputable def litF : {y : Nat // encKF l K32 wA W15b198.tableA = y} := by
  refine ⟨?_, ?_⟩
  rotate_left
  · conv_lhs => whnf
set_option maxRecDepth 1000000 in
theorem lit_eq : encK l K32 wA W15b198.tableA = litF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
noncomputable def lit : {y : Nat // encK l K32 wA W15b198.tableA = y} := ⟨litF.1, lit_eq⟩
set_option maxRecDepth 1000000 in
def glob : Glob := decK l wA lit.1
set_option maxRecDepth 1000000 in
def circ : Circ := decC l [2, 6, 5, 2, 0] lit.1
set_option maxRecDepth 1000000 in
theorem tab_ok : Lev.TabL (groupsC s32 W15b198.tableA) l.P glob circ (29 / 100) := tabL32_A (by decide +kernel) lit.2
end
end E99Hoop.Slim.S02.KA32_m7_768
end

section -- E99Hoop.Slim.S02.KRoom32
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
noncomputable section
def lpL32 : Lev.LP :=
  { H := 16, ld := 5, m1 := 13, bw := 22, kR := 70368744177664, Wm := 6400, tt := 32421, e1 := 28100000000000, er := 2111062325329920, ext := 40, m2 := 27 }
theorem trig_lpL32 : Lev.TrigN 32421 32 (Lev.ctN 32421 32) (Lev.snN 32421 32) (143 / 1000) :=
  Lev.trigN_of (e := 208994734138319117303126931078428471810781754093) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
theorem eside32_le (J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) : Lev.ESide (layL J).P C (233 / 100) (143 / 1000) (29 / 100) 32421 15 ≤ 14595 / 1000000000 := by
  have hp := Real.pi_pos
  have h4 := Real.pi_lt_d4
  norm_num at h4
  have e : Lev.ESide (layL J).P C (233 / 100) (143 / 1000) (29 / 100) 32421 15 =
      40 * 15 / 2 ^ 30 + 40 * (29 / 100) / 2 ^ 24 + 4 * (29 / 100) * (1 / 2 ^ 28 + 2560 / 2 ^ 30) + 3 / 4 * 15 / 2 ^ 26 + 8 * (29 / 100) * (143 / 1000) / 32421 +
        2 * (3 / 128 * (2 * π / 1536) ^ 4 * C.d4 (1 / 2)) + 2 * (233 / 100) * (π / 6 * (1 / 2 ^ 31)) := by
    have hn : (((layL J).P.nn : ℕ) : ℝ) = 1536 := by
      show ((12 * 2 ^ 7 : ℕ) : ℝ) = 1536
      norm_num
    rw [Lev.ESide, hn, fine]
    simp only [layL, Nat.cast_one, Nat.cast_ofNat]
  have h5 : (2 * π / 1536) ^ 4 ≤ (4091 / 1000000) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h6 : (2 * π / 1536) ^ 4 * C.d4 (1 / 2) ≤ (4091 / 1000000) ^ 4 * 13103 :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (mul_le_mul_of_nonneg_right h5 (by norm_num))
  rw [e, mul_assoc (3 / 128 : ℝ)]
  norm_num at h6 ⊢
  linarith
theorem levRoom32_of {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) {T : List IntWave} (hT : (groupsI T).flatten.length = 15) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103)
    (hC : ChBounds (groupsC s32 T).flatten C (233 / 100)) : Lev.LevRoom (groupsC s32 T) (layL J).P C (233 / 100) (29 / 100) lpL32 324 where
  pack := by
    have h : ∀ J ∈ [4, 5, 6], ((layL J).P.sx + 9 ≤ (layL J).P.F ∧ 96 * 2 ^ (layL J).P.sx * lpL32.Wm ≤ lpL32.kR ∧ 64 * lpL32.kR ≤ 2 ^ (layL J).P.F ∧ 324 ≤ lpL32.Wm) ∧ 1 ≤ lpL32.m1 ∧
        lpL32.m1 ≤ (layL J).P.sx ∧ 2 ^ lpL32.m1 ∣ Lev.bR (layL J).P lpL32 324 ∧ lpL32.bw + 3 ≤ (layL J).P.F := by decide +kernel
    obtain ⟨⟨a, b, c, d⟩, e, f, g, i⟩ := h J (by simpa using hJ)
    exact ⟨a, b, c, d, e, f, g, i⟩
  trans := by
    have h : ∀ J ∈ [4, 5, 6], (0 < lpL32.H ∧ 2 ∣ lpL32.H ∧ 2 * lpL32.H ∣ 12582912 ∧ 2 * lpL32.H ≤ 2 ^ lpL32.ld) ∧ 0 < lpL32.tt ∧ lpL32.tt ≤ 2 ^ 140 ∧ 2 ^ (lpL32.bw + 12) * lpL32.tt ^ 2 ≤ 2 ^ (layL J).P.F ∧
        16 ≤ (layL J).P.F ∧ lpL32.ext ≤ (layL J).P.n := by decide +kernel
    obtain ⟨⟨a, b, c, d⟩, e, f, g, i, j⟩ := h J (by simpa using hJ)
    exact ⟨a, b, c, d, e, f, g, i, j⟩
  tab := by
    have h : ∀ J ∈ [4, 5, 6], 2 ∣ (layL J).P.F ∧ 16 ≤ (layL J).P.F ∧ lpL32.m2 + (layL J).P.F / 2 ≤ (layL J).P.F + 2 := by decide +kernel
    obtain ⟨a, b, c⟩ := h J (by simpa using hJ)
    exact ⟨a, b, c⟩
  θ_le := by
    have h : ∀ J ∈ [4, 5, 6], 4 * (Lev.thMax (layL J).P lpL32 324 + 1) ≤ 2 ^ (layL J).P.F := by decide +kernel
    exact h J (by simpa using hJ)
  ch := hC
  ff_hi := show 11 ≤ 42 by norm_num
  tt_lo := show 1024 ≤ 32421 by norm_num
  err := by
    refine ⟨143 / 1000, by norm_num, by norm_num, trig_lpL32, ?_⟩
    rw [len_groupsC, hT]
    have h := eside32_le J hd
    have h1 : ((lpL32.e1 : ℕ) : ℝ) = 28100000000000 := by
      show ((28100000000000 : ℕ) : ℝ) = 28100000000000
      norm_num
    rw [h1]
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)) 3) (by norm_num)
  cut := by
    rw [len_groupsC, hT]
    show (2 : ℝ) ^ 60 * (((15 : ℕ) : ℝ) / 2 ^ (26 - 13)) ≤ ((2111062325329920 : ℕ) : ℝ)
    norm_num
theorem levRoomM32_of {J : ℕ} {T : List IntWave} (hT : (groupsI T).flatten.length = 15) {C : StepConst}
    (h : Lev.LevRoom (groupsC s32 T) (layL J).P C (233 / 100) (29 / 100) lpL32 324) : Lev.LevRoom (groupsC s32 T) (layM J).P C (233 / 100) (29 / 100) lpL32 324 where
  pack := ⟨h.pack.sx, h.pack.kR_lo, h.pack.kR_hi, h.pack.Dc_le, h.pack.m1_lo, h.pack.m1_hi, h.pack.dvd, h.pack.bw⟩
  trans := ⟨h.trans.H_pos, h.trans.H_even, h.trans.H_dvd, h.trans.ld, h.trans.tt_pos, h.trans.tt_hi, h.trans.room, h.trans.F_lo, h.trans.ext⟩
  tab := ⟨h.tab.F_even, h.tab.F_lo, h.tab.m2⟩
  θ_le := h.θ_le
  ch := h.ch
  ff_hi := h.ff_hi
  tt_lo := h.tt_lo
  err := by
    obtain ⟨eT, a, b, c, d⟩ := h.err
    refine ⟨eT, a, b, c, le_trans ?_ d⟩
    rw [len_groupsC, hT]
    linarith [esideM_le J lpL32.tt C (233 / 100) eT]
  cut := h.cut
theorem levRoom32_A {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) : Lev.LevRoom (groupsC s32 W15b198.tableA) (layL J).P constA15N32 (233 / 100) (29 / 100) lpL32 324 :=
  levRoom32_of hJ (by decide +kernel) d4_A32 ch32_A
theorem levRoom32_AM {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) : Lev.LevRoom (groupsC s32 W15b198.tableA) (layM J).P constA15N32 (233 / 100) (29 / 100) lpL32 324 :=
  levRoomM32_of (by decide +kernel) (levRoom32_A hJ)
end
end E99Hoop.Slim.S02.Kn
end

section -- E99Hoop.Slim.S02.K_A_m7_192
namespace E99Hoop.Slim.S02.KA_m7_192
open PairCert S04 S05 Kn
noncomputable section
set_option maxRecDepth 1000000 in
def l : Lay := layM 4
set_option maxRecDepth 1000000 in
noncomputable def litF : {y : Nat // encKF l K24 wA W15b198.tableA = y} := by
  refine ⟨?_, ?_⟩
  rotate_left
  · conv_lhs => whnf
set_option maxRecDepth 1000000 in
theorem lit_eq : encK l K24 wA W15b198.tableA = litF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
noncomputable def lit : {y : Nat // encK l K24 wA W15b198.tableA = y} := ⟨litF.1, lit_eq⟩
set_option maxRecDepth 1000000 in
def glob : Glob := decK l wA lit.1
set_option maxRecDepth 1000000 in
def circ : Circ := decC l [2, 6, 5, 2, 0] lit.1
set_option maxRecDepth 1000000 in
theorem tab_ok : Lev.TabL (groupsC s24 W15b198.tableA) l.P glob circ (29 / 100) := tabL_A (by decide +kernel) lit.2
end
end E99Hoop.Slim.S02.KA_m7_192
end

section -- E99Hoop.Slim.S02.K_A_m7_384
namespace E99Hoop.Slim.S02.KA_m7_384
open PairCert S04 S05 Kn
noncomputable section
set_option maxRecDepth 1000000 in
def l : Lay := layM 5
set_option maxRecDepth 1000000 in
noncomputable def litF : {y : Nat // encKF l K24 wA W15b198.tableA = y} := by
  refine ⟨?_, ?_⟩
  rotate_left
  · conv_lhs => whnf
set_option maxRecDepth 1000000 in
theorem lit_eq : encK l K24 wA W15b198.tableA = litF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
noncomputable def lit : {y : Nat // encK l K24 wA W15b198.tableA = y} := ⟨litF.1, lit_eq⟩
set_option maxRecDepth 1000000 in
def glob : Glob := decK l wA lit.1
set_option maxRecDepth 1000000 in
def circ : Circ := decC l [2, 6, 5, 2, 0] lit.1
set_option maxRecDepth 1000000 in
theorem tab_ok : Lev.TabL (groupsC s24 W15b198.tableA) l.P glob circ (29 / 100) := tabL_A (by decide +kernel) lit.2
end
end E99Hoop.Slim.S02.KA_m7_384
end

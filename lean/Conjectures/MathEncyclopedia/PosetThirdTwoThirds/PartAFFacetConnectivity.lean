import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Connected
import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartAFUpperAreaComparison
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/- AFFacetConnectivity -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/FacetConnectivity.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter
open scoped Topology RealInnerProductSpace

private theorem closed_cover_chain {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (B : Set X) (hB : IsPreconnected B) (F : ι → Set X) (closed : ∀ i, IsClosed (F i))
    (cover : ∀ x ∈ B, ∃ i, x ∈ F i) (hit : ∀ i, (B ∩ F i).Nonempty) (i j : ι) :
    Relation.ReflTransGen (fun a b => a ≠ b ∧ (B ∩ (F a ∩ F b)).Nonempty) i j := by
  classical
  let R := fun a b => a ≠ b ∧ (B ∩ (F a ∩ F b)).Nonempty
  let S := {k : ι | Relation.ReflTransGen R i k}
  by_contra hj
  let A := ⋃ k ∈ S, F k
  let C := ⋃ k ∈ Sᶜ, F k
  have ha : IsClosed A := S.toFinite.isClosed_biUnion fun k _ => closed k
  have hc : IsClosed C := Sᶜ.toFinite.isClosed_biUnion fun k _ => closed k
  have hb : B ⊆ A ∪ C := by
    intro x hx
    obtain ⟨k,hk⟩ := cover x hx
    by_cases h : k ∈ S
    · exact Or.inl (mem_iUnion₂.mpr ⟨k,h,hk⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,h,hk⟩)
  obtain ⟨xi,hxi,hix⟩ := hit i
  obtain ⟨xj,hxj,hjx⟩ := hit j
  obtain ⟨x,hx,hA,hC⟩ := isPreconnected_closed_iff.mp hB A C ha hc hb
    ⟨xi,hxi,mem_iUnion₂.mpr ⟨i,Relation.ReflTransGen.refl,hix⟩⟩
    ⟨xj,hxj,mem_iUnion₂.mpr ⟨j,hj,hjx⟩⟩
  obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hA
  obtain ⟨l,hl,hxl⟩ := mem_iUnion₂.mp hC
  exact hl ((show Relation.ReflTransGen R i k from hk).tail
    ⟨fun e => hl (e ▸ hk),x,hx,hxk,hxl⟩)

theorem connected_facet_contacts {ι : Type*} [Fintype ι] {n : ℕ}
    (K : Body (n+2)) (u : ι → Space (n+2)) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (h0 : (0 : Space (n+2)) ∈ interior (K : Set _))
    (he : (K : Set _) = supportRegion u b) (tight : ∀ i, h K (u i) = b i) (i j : ι) :
    Relation.ReflTransGen (fun a c => a ≠ c ∧ (exposedFace K (u a) ∩ exposedFace K (u c)).Nonempty) i j := by
  classical
  let B := frontier (K : Set (Space (n+2)))
  obtain ⟨e,_,_,eq⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    K.convex ⟨0,h0⟩ K.isCompact.isBounded
  have rank : 1 < Module.rank ℝ (Space (n+2)) := by
    apply lt_of_not_ge
    intro hn
    have h := (FiniteDimensional.finrank_le_iff_rank_le (K := ℝ)
      (V := Space (n+2)) (n := 1)).mpr (by simpa using hn)
    simp only [finrank_euclideanSpace_fin] at h
    omega
  have hB : IsPreconnected B := e.isInducing.isPreconnected_image.mp
    (eq ▸ isPreconnected_sphere rank 0 1)
  let F := fun i => exposedFace K (u i)
  have hc (i) : IsClosed (F i) := ((isExposed_exposedFace K (u i)).isCompact K.isCompact).isClosed
  have cover (x) (hx : x ∈ B) : ∃ i, x ∈ F i := by
    have hxK := K.isCompact.isClosed.closure_subset_iff.mpr Subset.rfl hx.1
    by_contra! hnone
    have strict (i) : ⟪u i,x⟫ < b i :=
      lt_of_le_of_ne ((he ▸ hxK : x ∈ supportRegion u b) i)
        (fun h => hnone i ⟨hxK,h.trans (tight i).symm⟩)
    apply hx.2
    rw [he]
    apply mem_interior_iff_mem_nhds.mpr
    apply eventually_all.2
    intro i
    have hlt : ∀ᶠ y : Space (n+2) in 𝓝 x, ⟪u i,y⟫ < b i :=
      (isOpen_lt (show Continuous (fun y => ⟪u i,y⟫) by fun_prop) continuous_const).mem_nhds (strict i)
    exact hlt.mono fun _ hy => hy.le
  have hit (i) : (B ∩ F i).Nonempty := by
    obtain ⟨x,hx⟩ := exposedFace_nonempty K (u i)
    refine ⟨x,⟨subset_closure hx.1,?_⟩,hx⟩
    intro hi
    have nh := mem_interior_iff_mem_nhds.mp hi
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
      have H : Continuous (fun t : ℝ => t • x) := by fun_prop
      simpa using ((H.tendsto 1).mono_left
        (show 𝓝[>] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds))
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
    obtain ⟨t,ht1,htx⟩ := (ev.and (ht.eventually nh)).exists
    have hle := (he ▸ htx : t • x ∈ supportRegion u b) i
    rw [real_inner_smul_right,hx.2,tight] at hle
    linarith [mul_lt_mul_of_pos_right ht1 (hb i)]
  induction closed_cover_chain B hB F hc cover hit i j with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨hne,x,_,ha,hc'⟩ := edge
    exact ih.tail ⟨hne,x,ha,hc'⟩

end AFEquality.FacetMatrix
end
end

/- AFSimpleChartInequality -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/SimpleChartInequality.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Set Matrix
open scoped Matrix Pointwise RealInnerProductSpace NNReal

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem swap_first_third (P Q H : Body (m+3)) (D : Fin m → Body (m+3)) :
    afVolume P Q (Fin.cons H D) = afVolume H Q (Fin.cons P D) := by
  unfold afVolume mixedVolume
  simp only [List.ofFn_cons]
  apply congrArg (fun r : ℝ => r / _)
  apply congrArg (fun f : Body (m+3) → ℝ => f 0)
  apply volumeDifferences_perm
  exact ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)).trans (List.Perm.swap _ _ _)

theorem af_on_simple_chart (A : SimpleFacetChart (m+3) ι)
    (H B : Body (m+3)) (D : Fin m → Body (m+3)) {r : ℝ} (hr : 0 < r)
    (hpencil : H = B+r • A.body) (polyB : IsPolytope B) (refB : faceRefines A.body B)
    (centerH : (0 : Space (m+3)) ∈ interior (H : Set _))
    (polyD : ∀ j, IsPolytope (D j)) (refD : ∀ j, faceRefines A.body (D j))
    (Dpen : ∀ j, ∃ (t : ℝ) (J : Body (m+3)), 0 < t ∧ D j = J+t • A.body)
    (lower : ∀ (S T : Body (m+2)) (F : Fin m → Body (m+2)), IsPolytope S → IsPolytope T →
      (∀ i, IsPolytope (F i)) → afVolume S S F * afVolume T T F ≤ afVolume S T F^2)
    (P Q : Body (m+3)) (pP : IsPolytope P) (pQ : IsPolytope Q)
    (rP : faceRefines A.body P) (rQ : faceRefines A.body Q) :
    afVolume P P (Fin.cons H D) * afVolume Q Q (Fin.cons H D) ≤ afVolume P Q (Fin.cons H D)^2 := by
  classical
  let G := A.body
  let u := A.normal
  let b := fun i => h G (u i).val
  let V := {L : Body (m+3) // IsPolytope L ∧ faceRefines G L}
  let s := fun L : V => fun i => h L.val (u i).val
  have polyH : IsPolytope H := hpencil ▸ polyB.add (A.poly.smul r)
  have refH : faceRefines G H := hpencil ▸ refB.add ((faceRefines.refl G).smul hr.le)
  let hH : V := ⟨H,polyH,refH⟩
  let p : V := ⟨P,pP,rP⟩
  let q : V := ⟨Q,pQ,rQ⟩
  have pres : (G : Set _) = supportRegion (fun i => (u i).val) b := A.present
  obtain ⟨X,a,ha,polyX,refs,coord⟩ := exists_support_basis G (fun i => (u i).val) b
    A.height_pos pres A.poly A.simple
  let M := supportMatrix G H D u X a
  have row (L : V) (i : ι) : (M *ᵥ s L) i = facetRow H D (u i) L.val :=
    supportMatrix_mulVec G H D u b pres (fun x hx => (A.simple x hx).1) X a
      (fun j => (ha j).le) (fun j => (refs j).1) coord L.val L.property.2 i
  have calc_pair (L T : V) : s L ⬝ᵥ (M *ᵥ s T) = afVolume L.val T.val (Fin.cons H D) := by
    change (∑ i, h L.val (u i).val * (M *ᵥ s T) i) = _
    simp_rw [row]
    exact mixed_pairing_from_rows G H D u b pres A.centered A.injective (fun x hx => (A.simple x hx).1)
      polyH polyD refH refD L.val T.val T.property.1 T.property.2
  have sym (L T : V) : s L ⬝ᵥ (M *ᵥ s T) = s T ⬝ᵥ (M *ᵥ s L) := by
    rw [calc_pair,calc_pair,afVolume_comm]
  choose S t pS rS ht coordS using A.signed_pencil H B polyB refB hr hpencil
  let sv := fun v : ι → ℝ => (⟨S v,pS v,rS v⟩ : V)
  have signed (v : ι → ℝ) : v = s (sv v) - t v • s hH := funext fun i => (coordS v i).symm
  have symmetric := isSymm_of_signed_support M s hH (fun v => ⟨sv v,t v,signed v⟩) sym
  have pencil (k : Fin (m+1)) : ∃ (t : ℝ) (J : Body (m+3)), 0 < t ∧ (Fin.cons H D : Fin (m+1) → Body (m+3)) k = J+t • G :=
    Fin.cases ⟨r,B,hr,hpencil⟩ Dpen k
  have summand (k) (Y : Body (m+3)) (ref : faceRefines G Y) :=
    summand_of_positive_pencil G ((Fin.cons H D : Fin (m+1) → Body (m+3)) k) Y (fun i => (u i).val) b A.height_pos pres A.poly A.simple ref (pencil k)
  have weight (i j) (ne : i ≠ j) := supportMatrix_positive_on_contacts G H D u b pres A.simple
    (fun _ => rfl) X a ha (fun j => (refs j).1) (fun j i => coord j i rfl) summand i j ne
  have conn (i j : ι) : Relation.ReflTransGen (fun i j => 0 < M i j) i j := by
    induction connected_facet_contacts G (fun i => (u i).val) b A.height_pos A.centered pres (fun _ => rfl) i j with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail ((weight _ _ edge.1).2 edge.2)
  let F := fun i j => projectedFace (D j) (u i)
  have full (i : ι) : (interior (projectedFace H (u i) : Set (Space (m+2)))).Nonempty := by
    have fi := projectedFace_interior_of_simple G u b pres (fun x hx => (A.simple x hx).2) i rfl
    rw [hpencil,projectedFace_add,projectedFace_smul _ _ hr]
    obtain ⟨x,hx⟩ := (projectedFace B (u i)).nonempty
    obtain ⟨y,hy⟩ := fi
    apply Exists.intro (x+r • y)
    apply mem_interior_body_add _ _ hx
    rw [ConvexBody.coe_smul,interior_smul₀ hr.ne']
    exact smul_mem_smul_set hy
  have expd (P Q : V) : s P ⬝ᵥ (M *ᵥ s Q) =
      ∑ i, s hH i * (afVolume (projectedFace P.val (u i)) (projectedFace Q.val (u i)) (F i) / (m+3 : ℝ)) := by
    rw [calc_pair,swap_first_third]
    exact (mixed_pairing_from_rows G P.val D u b pres A.centered A.injective
      (fun x hx => (A.simple x hx).1) P.property.1 polyD P.property.2 refD H Q.val Q.property.1 Q.property.2).symm.trans
      (Finset.sum_congr rfl fun i _ => by
        change h H (u i).val * (afVolume _ _ _ / _) = _
        rw [afVolume_comm])
  have hi := alexandrov_fenchel_of_projected_facets u H D polyH polyD lower (s hH) (fun _ => rfl) centerH
    M symmetric (fun i j n => (weight i j n).1) conn S pS t F (fun _ _ => rfl)
    (fun i => facetRow_self_positive G H D (u i) (full i) refH summand) (row hH)
    (fun v i => by
      conv_lhs => rw [signed v,Matrix.mulVec_sub,Matrix.mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,row,row]
      dsimp only [facetRow,sv,hH,F]
      ring)
    (fun v => by
      have e := quadratic_of_signed_chart M s hH
        (fun i L T => afVolume (projectedFace L.val (u i)) (projectedFace T.val (u i)) (F i) / (m+3:ℝ)) (s hH)
        sym expd v (sv v) (t v) (signed v)
      apply e.trans
      exact Finset.sum_congr rfl (fun i _ => by dsimp only [sv,hH]; ring))
    (s p) (s q) (by rw [calc_pair]; exact afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) _)
  simpa only [calc_pair] using hi

end AFEquality.FacetMatrix
end
end

/- AFExtrusion -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/Extrusion.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality
namespace Extrusion

open Set MeasureTheory
open scoped Pointwise NNReal

variable {n : ℕ}

private def fiber {X : Type*} (T : Set (ℝ × X)) (y : X) : Set ℝ :=
  (fun t => (t,y)) ⁻¹' T

private theorem interval_add {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    Icc a b + Icc 0 r = Icc a (b+r) := by
  ext t
  constructor
  · rintro ⟨x, ⟨hx,hx'⟩, z, ⟨hz,hz'⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ht,ht'⟩
    by_cases h : t ≤ b
    · exact ⟨t,⟨ht,h⟩,0,⟨le_rfl,hr⟩,add_zero _⟩
    · exact ⟨b,⟨hab,le_rfl⟩,t-b,⟨by linarith,by linarith⟩,by ring⟩

private theorem fiber_add {X : Type*} [AddZeroClass X] (T : Set (ℝ × X)) (r : ℝ) (y : X) :
    fiber (T + Icc 0 r ×ˢ {0}) y = fiber T y + Icc 0 r := by
  ext t
  constructor
  · rintro ⟨⟨x,p⟩,hp,⟨z,q⟩,⟨hz,hq⟩,he⟩
    obtain rfl : q = 0 := hq
    obtain rfl : p = y := by simpa using congrArg Prod.snd he
    exact ⟨x,hp,z,hz,congrArg Prod.fst he⟩
  · rintro ⟨x,hx,z,hz,rfl⟩
    exact ⟨(x,y),hx,(z,0),⟨hz,rfl⟩,by simp⟩

theorem volume_extrude (T : Set (ℝ × (Fin n → ℝ))) (hc : IsCompact T) (hv : Convex ℝ T)
    {r : ℝ} (hr : 0 ≤ r) :
    volume (T + Icc 0 r ×ˢ {0}) = volume T + ENNReal.ofReal r * volume (Prod.snd '' T) := by
  classical
  let P := Prod.snd '' T
  have hP : MeasurableSet P := (hc.image continuous_snd).measurableSet
  have hT : MeasurableSet (T + Icc 0 r ×ˢ {0}) :=
    (hc.add (isCompact_Icc.prod isCompact_singleton)).measurableSet
  have per (y : Fin n → ℝ) :
      volume (fiber (T + Icc 0 r ×ˢ {0}) y) =
        volume (fiber T y) + P.indicator (fun _ => ENNReal.ofReal r) y := by
    rw [fiber_add]
    by_cases hy : y ∈ P
    · obtain ⟨⟨x,p⟩,hx,rfl⟩ := hy
      have hne : (fiber T p).Nonempty := ⟨x,hx⟩
      have hcompact : IsCompact (fiber T p) := by
        apply (hc.image continuous_fst).of_isClosed_subset
          (hc.isClosed.preimage (Continuous.prodMk_left p))
        exact fun t ht => ⟨(t,p),ht,rfl⟩
      have hconv : Convex ℝ (fiber T p) := by
        intro a ha b hb s t hs ht hst
        have hh := hv ha hb hs ht hst
        simpa [fiber, ← add_smul, hst] using hh
      have he := eq_Icc_of_connected_compact (hconv.isConnected hne) hcompact
      have hab := csInf_le_csSup hne hcompact.bddBelow hcompact.bddAbove
      have hp : p ∈ P := ⟨(x,p),hx,rfl⟩
      rw [indicator_of_mem hp, he, interval_add hab hr, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hab) hr]
      congr 1
      ring
    · have hempty : fiber T y = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hy ⟨(x,y),hx,rfl⟩
      simp [hempty, hy]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT, Measure.prod_apply_symm hc.measurableSet]
  change (∫⁻ y, volume (fiber (T + Icc 0 r ×ˢ {0}) y)) = _
  simp_rw [per]
  have hm : Measurable (fun y => volume (fiber T y)) := measurable_measure_prodMk_right hc.measurableSet
  rw [lintegral_add_left hm,
    lintegral_indicator hP, setLIntegral_const]
  simp [P, fiber]

private def split (i : Fin (n+1)) : Space (n+1) →ₗ[ℝ] ℝ × (Fin n → ℝ) where
  toFun x := (x i, fun j => x (i.succAbove j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def splitEquiv (i : Fin (n+1)) : Space (n+1) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)

private theorem split_volume (i : Fin (n+1)) (T : Set (Space (n+1))) :
    volume (split i '' T) = volume T := by
  have hp : MeasurePreserving (splitEquiv i) volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).comp
      (PiLp.volume_preserving_ofLp (Fin (n+1)))
  change volume (splitEquiv i '' T) = _
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact hp.symm.measure_preimage_equiv T

private def axis (i : Fin (n+1)) : ℝ →ₗ[ℝ] Space (n+1) :=
  LinearMap.toSpanSingleton ℝ _ (PiLp.single 2 i (1 : ℝ))

private theorem split_axis (i : Fin (n+1)) (t : ℝ) : split i (axis i t) = (t,0) := by
  apply Prod.ext
  · change (axis i t) i = t
    simp [axis]
  · funext j
    change (axis i t) (i.succAbove j) = 0
    simp [axis, Fin.succAbove_ne]

def axisSegment (i : Fin (n+1)) (r : ℝ≥0) : Body (n+1) :=
  ⟨axis i '' Icc 0 (r:ℝ), (convex_Icc _ _).linear_image _,
    isCompact_Icc.image (axis i).continuous_of_finiteDimensional,
    (nonempty_Icc.mpr r.2).image _⟩

def dropCoordinate (i : Fin (n+1)) : Space (n+1) →ₗ[ℝ] Space n where
  toFun x := WithLp.toLp 2 (fun j => x (i.succAbove j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def project (i : Fin (n+1)) (K : Body (n+1)) : Body n :=
  ⟨dropCoordinate i '' (K : Set _), K.convex.linear_image _,
    K.isCompact.image (dropCoordinate i).continuous_of_finiteDimensional, K.nonempty.image _⟩

theorem project_add (i : Fin (n+1)) (K L : Body (n+1)) :
    project i (K+L) = project i K + project i L :=
  SetLike.coe_injective (Set.image_add (dropCoordinate i))

@[simp] theorem project_zero (i : Fin (n+1)) : project i 0 = 0 := by
  apply SetLike.coe_injective
  change dropCoordinate i '' {0} = {0}
  simp

theorem bodyVolume_add_axisSegment (K : Body (n+1)) (i : Fin (n+1)) (r : ℝ≥0) :
    bodyVolume (K + axisSegment i r) = bodyVolume K + r * bodyVolume (project i K) := by
  let T := split i '' (K : Set _)
  have hseg : split i '' (axisSegment i r : Set (Space (n+1))) = Icc 0 (r:ℝ) ×ˢ {0} := by
    change split i '' (axis i '' Icc 0 (r:ℝ)) = _
    rw [image_image]
    simp only [split_axis]
    exact prod_singleton.symm
  have hproj : volume (Prod.snd '' T) = volume (project i K : Set (Space n)) := by
    let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
    have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
    have hp : (project i K : Set (Space n)) = e '' (Prod.snd '' T) := by
      dsimp only [T]
      rw [image_image, image_image]
      rfl
    rw [hp, e.image_eq_preimage_symm, he.symm.measure_preimage_equiv]
  have eq := volume_extrude T (K.isCompact.image (split i).continuous_of_finiteDimensional)
    (K.convex.linear_image (split i)) r.2
  rw [hproj] at eq
  dsimp only [T] at eq
  rw [split_volume] at eq
  have big : volume ((K + axisSegment i r : Body (n+1)) : Set (Space (n+1))) =
      volume (K : Set (Space (n+1))) + ENNReal.ofReal r * volume (project i K : Set (Space n)) := by
    rw [← split_volume i, ConvexBody.coe_add, Set.image_add, hseg]
    exact eq
  have realEq := congrArg ENNReal.toReal big
  rw [ENNReal.toReal_add K.isCompact.measure_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (project i K).isCompact.measure_ne_top),
    ENNReal.toReal_mul] at realEq
  simpa [bodyVolume, measureReal_def] using realEq

private theorem differences_axis (Ks : List (Body (n+1))) (K : Body (n+1))
    (i : Fin (n+1)) (r : ℝ≥0) :
    volumeDifferences (Ks ++ [axisSegment i r]) K =
      (r:ℝ) * volumeDifferences (Ks.map (project i)) (project i K) := by
  induction Ks generalizing K with
  | nil =>
    change bodyVolume (K + axisSegment i r) - bodyVolume K = _
    rw [bodyVolume_add_axisSegment]
    change bodyVolume K + (r:ℝ) * bodyVolume (project i K) - bodyVolume K =
      (r:ℝ) * bodyVolume (project i K)
    ring
  | cons a as ih =>
    change volumeDifferences (as ++ [axisSegment i r]) (K+a) -
      volumeDifferences (as ++ [axisSegment i r]) K =
      (r:ℝ) * (volumeDifferences (as.map (project i)) (project i K + project i a) -
        volumeDifferences (as.map (project i)) (project i K))
    rw [ih, ih, project_add, mul_sub]

theorem mixedVolume_axisSegment (i : Fin (n+1)) (r : ℝ≥0) (Ks : Fin n → Body (n+1)) :
    ((n+1 : ℕ) : ℝ) * mixedVolume (Fin.cons (axisSegment i r) Ks) =
      (r:ℝ) * mixedVolume (project i ∘ Ks) := by
  unfold mixedVolume
  rw [List.ofFn_cons, volumeDifferences_perm (List.perm_append_singleton _ _).symm, differences_axis, project_zero,
    List.map_ofFn, Nat.factorial_succ, Nat.cast_mul]
  field_simp

end Extrusion
end AFEquality
end
end

/- AFPlanarInequality -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/PlanarInequality.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section

namespace AFEquality
namespace Planar

open Set MeasureTheory
open scoped Pointwise

private def fiber (S : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := (fun y => (x,y)) ⁻¹' S
private def width (S : Set (ℝ × ℝ)) (x : ℝ) := volume.real (fiber S x)

private theorem fiber_compact {S : Set (ℝ × ℝ)} (hs : IsCompact S) (x : ℝ) : IsCompact (fiber S x) :=
  (hs.image continuous_snd).of_isClosed_subset (hs.isClosed.preimage (Continuous.prodMk_right x))
    (fun y hy => ⟨(x,y),hy,rfl⟩)

private theorem exists_interval {S : Set ℝ} (hs : IsCompact S) (hc : Convex ℝ S) (hn : S.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ S = Icc a b :=
  ⟨sInf S, sSup S, csInf_le_csSup hn hs.bddBelow hs.bddAbove, eq_Icc_of_connected_compact (hc.isConnected hn) hs⟩

private theorem fiber_interval {S : Set (ℝ × ℝ)} (hs : IsCompact S) (hc : Convex ℝ S) {x : ℝ}
    (hx : x ∈ Prod.fst '' S) : ∃ a b : ℝ, a ≤ b ∧ fiber S x = Icc a b := by
  obtain ⟨⟨u,y⟩,hy,rfl⟩ := hx
  apply exists_interval (fiber_compact hs u) _ ⟨y,hy⟩
  intro v hv w hw a b ha hb hab
  change (u, a • v + b • w) ∈ S
  convert hc hv hw ha hb hab using 1
  ext <;> simp
  rw [← add_mul, hab, one_mul]

private theorem integral_width {S : Set (ℝ × ℝ)} (hs : IsCompact S) :
    Integrable (width S) ∧ (∫ x, width S x) = volume.real S := by
  have hi : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hs.measurableSet]
    exact integrableOn_const hs.measure_lt_top.ne
  have he (x : ℝ) : (∫ y : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (x,y)) = width S x :=
    integral_indicator_one (hs.measurableSet.preimage (by fun_prop : Measurable (fun y : ℝ => (x,y))))
  constructor
  · simpa only [he] using hi.integral_prod_left
  · rw [← integral_indicator_one hs.measurableSet, Measure.volume_eq_prod, integral_prod _ hi]
    simp_rw [he]

private theorem width_add {S T : Set (ℝ × ℝ)} (hs : IsCompact S) (ht : IsCompact T)
    (hsc : Convex ℝ S) (htc : Convex ℝ T) {x y : ℝ}
    (hx : x ∈ Prod.fst '' S) (hy : y ∈ Prod.fst '' T) :
    width S x + width T y ≤ width (S+T) (x+y) := by
  obtain ⟨a,b,hab,he⟩ := fiber_interval hs hsc hx
  obtain ⟨c,d,hcd,hf⟩ := fiber_interval ht htc hy
  have inc : Icc (a+c) (b+d) ⊆ fiber (S+T) (x+y) := by
    rintro z ⟨hz,hz'⟩
    by_cases h : z ≤ b+c
    · have hu : z-c ∈ fiber S x := he ▸ ⟨by linarith, by linarith⟩
      have hv : c ∈ fiber T y := hf ▸ ⟨le_rfl,hcd⟩
      exact ⟨(x,z-c),hu,(y,c),hv,by ext <;> simp⟩
    · have hu : b ∈ fiber S x := he ▸ ⟨hab,le_rfl⟩
      have hv : z-b ∈ fiber T y := hf ▸ ⟨by linarith,by linarith⟩
      exact ⟨(x,b),hu,(y,z-b),hv,by ext <;> simp⟩
  have H := measureReal_mono (μ := volume) inc (fiber_compact (hs.add ht) _).measure_lt_top.ne
  simp only [width, he, hf, Real.volume_real_Icc_of_le hab, Real.volume_real_Icc_of_le hcd]
  rw [Real.volume_real_Icc_of_le (add_le_add hab hcd)] at H
  linarith

private theorem outside {S : Set (ℝ × ℝ)} {x : ℝ} (hx : x ∉ Prod.fst '' S) : width S x = 0 := by
  have he : fiber S x = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy => hx ⟨(x,y),hy,rfl⟩)
  simp [width, he]

private theorem affine_integral {S : Set (ℝ × ℝ)} (hs : IsCompact S) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Integrable (fun t : ℝ => width S (a + r*t)) ∧
    (∫ t : ℝ, width S (a + r*t)) = volume.real S / r := by
  have hi := (measurePreserving_add_left volume a).integrable_comp_of_integrable (integral_width hs).1
  constructor
  · exact (integrable_comp_mul_left_iff (fun z => width S (a+z)) hr.ne').2 hi
  · rw [Measure.integral_comp_mul_left (fun z => width S (a+z)), integral_add_left_eq_self,
      abs_of_pos (inv_pos.mpr hr), (integral_width hs).2]
    simp [div_eq_inv_mul]

private theorem shadow {S : Set (ℝ × ℝ)} (hs : IsCompact S) (hsc : Convex ℝ S) (hn : S.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ Prod.fst '' S = Icc a b :=
  exists_interval (hs.image continuous_fst) (hsc.linear_image (LinearMap.fst ℝ ℝ ℝ)) (hn.image _)

private theorem area_zero_of_shadow_point {S : Set (ℝ × ℝ)} {a : ℝ}
    (hs : Prod.fst '' S = Icc a a) : volume.real S = 0 := by
  have inc : S ⊆ ({a} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    intro p hp
    have hx : p.1 ∈ Icc a a := hs ▸ ⟨p,hp,rfl⟩
    exact ⟨le_antisymm hx.2 hx.1, mem_univ _⟩
  have hz := measure_mono_null inc (by simp [Measure.volume_eq_prod] : volume (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0)
  simp [measureReal_def, hz]

theorem bonnesen {S T : Set (ℝ × ℝ)} (hs : IsCompact S) (ht : IsCompact T)
    (hsc : Convex ℝ S) (htc : Convex ℝ T) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hS : Prod.fst '' S = Icc a b) (hT : Prod.fst '' T = Icc c d) :
    volume.real S / (b-a) + volume.real T / (d-c) ≤ volume.real (S+T) / ((b-a)+(d-c)) := by
  have hw := sub_pos.mpr hab
  have hv := sub_pos.mpr hcd
  have ha := affine_integral hs hw a
  have hb := affine_integral ht hv c
  have hc := affine_integral (hs.add ht) (add_pos hw hv) (a+c)
  rw [←ha.2, ←hb.2, ←hc.2, ←integral_add ha.1 hb.1]
  apply integral_mono (ha.1.add hb.1) hc.1
  intro t
  change width S (a+(b-a)*t) + width T (c+(d-c)*t) ≤ width (S+T) ((a+c)+((b-a)+(d-c))*t)
  have pos_iff (l w : ℝ) (hw : 0 < w) : l+w*t ∈ Icc l (l+w) ↔ t ∈ Icc 0 1 := by
    simp only [mem_Icc, le_add_iff_nonneg_right, add_le_add_iff_left, mul_nonneg_iff_of_pos_left hw]
    exact and_congr_right fun _ => by simpa only [mul_one] using (mul_le_mul_iff_right₀ hw : w*t ≤ w*1 ↔ t ≤ 1)
  have haend : a+(b-a) = b := by ring
  have hcend : c+(d-c) = d := by ring
  have eS : a+(b-a)*t ∈ Prod.fst '' S ↔ t ∈ Icc 0 1 := by simpa only [hS, haend] using pos_iff a (b-a) hw
  have eT : c+(d-c)*t ∈ Prod.fst '' T ↔ t ∈ Icc 0 1 := by simpa only [hT, hcend] using pos_iff c (d-c) hv
  by_cases h : t ∈ Icc (0 : ℝ) 1
  · rw [show (a+c)+((b-a)+(d-c))*t = (a+(b-a)*t)+(c+(d-c)*t) by ring]
    exact width_add hs ht hsc htc (eS.2 h) (eT.2 h)
  · rw [outside (fun hx => h (eS.1 hx)), outside (fun hy => h (eT.1 hy)), add_zero]
    exact ENNReal.toReal_nonneg

private theorem mixed_area_bound {S T : Set (ℝ × ℝ)} (hs : IsCompact S) (ht : IsCompact T)
    (hsc : Convex ℝ S) (htc : Convex ℝ T) (hne : S.Nonempty) (htne : T.Nonempty) :
    volume.real S * volume.real T ≤ ((volume.real (S+T) - volume.real S - volume.real T)/2)^2 := by
  obtain ⟨a,b,hab,hS⟩ := shadow hs hsc hne
  obtain ⟨c,d,hcd,hT⟩ := shadow ht htc htne
  rcases hab.eq_or_lt with rfl | hab
  · rw [area_zero_of_shadow_point hS, zero_mul]; positivity
  rcases hcd.eq_or_lt with rfl | hcd
  · rw [area_zero_of_shadow_point hT, mul_zero]; positivity
  let A := volume.real S
  let B := volume.real T
  let C := volume.real (S+T) - A - B
  let w := b-a
  let v := d-c
  have hw : 0 < w := sub_pos.mpr hab
  have hv : 0 < v := sub_pos.mpr hcd
  have H := (le_div_iff₀ (add_pos hw hv)).mp (bonnesen hs ht hsc htc hab hcd hS hT)
  let u := A*v/w
  let z := B*w/v
  have he : (A/w + B/v)*(w+v) = A + B + (u+z) := by dsimp [u,z]; field_simp; ring
  change (A/w+B/v)*(w+v) ≤ _ at H
  rw [he] at H
  have hC : u+z ≤ C := by dsimp [C]; linarith
  have hu : 0 ≤ u := div_nonneg (mul_nonneg ENNReal.toReal_nonneg hv.le) hw.le
  have hz : 0 ≤ z := div_nonneg (mul_nonneg ENNReal.toReal_nonneg hw.le) hv.le
  have hp : u*z = A*B := by dsimp [u,z]; field_simp
  change A*B ≤ (C/2)^2
  nlinarith only [mul_self_le_mul_self (add_nonneg hu hz) hC, sq_nonneg (u-z), hp]

private def coord : Space 2 →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x 0,x 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coord_volume (K : Body 2) : volume.real (coord '' (K : Set _)) = bodyVolume K := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  change (volume (e '' (K : Set _))).toReal = _
  rw [MeasurableEquiv.image_eq_preimage_symm, hp.symm.measure_preimage_equiv]
  rfl

private theorem afVolume_eq (K L : Body 2) (C : Fin 0 → Body 2) :
    afVolume K L C = (bodyVolume (K+L) - bodyVolume K - bodyVolume L)/2 := by
  have hz : bodyVolume (0 : Body 2) = 0 := by
    change (volume ({0} : Set (Space 2))).toReal = 0
    simp
  simp [afVolume, mixedVolume, volumeDifferences, fwdDiff, hz, Nat.factorial]

private theorem afVolume_self (K : Body 2) (C : Fin 0 → Body 2) : afVolume K K C = bodyVolume K := by
  rw [afVolume_eq, ← two_nsmul, bodyVolume_nsmul]
  norm_num; ring

theorem alexandrov_fenchel (K L : Body 2) (C : Fin 0 → Body 2) :
    afVolume K K C * afVolume L L C ≤ afVolume K L C ^ 2 := by
  rw [afVolume_self, afVolume_self, afVolume_eq]
  have h := mixed_area_bound (K.isCompact.image coord.continuous_of_finiteDimensional)
    (L.isCompact.image coord.continuous_of_finiteDimensional) (K.convex.linear_image coord)
    (L.convex.linear_image coord) (K.nonempty.image coord) (L.nonempty.image coord)
  rw [← Set.image_add coord] at h
  rw [← ConvexBody.coe_add, coord_volume, coord_volume, coord_volume] at h
  exact h

end Planar

namespace Extrusion

open scoped NNReal

theorem afVolume_axisSegment_reference {m : ℕ} (i : Fin (m+3)) (r : ℝ≥0)
    (K L : Body (m+3)) (D : Fin m → Body (m+3)) :
    ((m+3 : ℕ) : ℝ) * afVolume K L (Fin.cons (axisSegment i r) D) =
      (r : ℝ) * afVolume (project i K) (project i L) (project i ∘ D) := by
  have swap : afVolume K L (Fin.cons (axisSegment i r) D) =
      mixedVolume (Fin.cons (axisSegment i r) (Fin.cons K (Fin.cons L D))) := by
    unfold afVolume mixedVolume
    simp only [List.ofFn_cons]
    rw [volumeDifferences_perm (((List.Perm.swap _ _ _).cons K).trans (List.Perm.swap _ _ _))]
  rw [swap, mixedVolume_axisSegment]
  simp only [Fin.comp_cons, afVolume]

theorem alexandrov_fenchel_axisSegment_reference {m : ℕ} (i : Fin (m+3)) (r : ℝ≥0)
    (K L : Body (m+3)) (D : Fin m → Body (m+3))
    (h : afVolume (project i K) (project i K) (project i ∘ D) *
      afVolume (project i L) (project i L) (project i ∘ D) ≤
      afVolume (project i K) (project i L) (project i ∘ D)^2) :
    afVolume K K (Fin.cons (axisSegment i r) D) * afVolume L L (Fin.cons (axisSegment i r) D) ≤
      afVolume K L (Fin.cons (axisSegment i r) D)^2 := by
  have hd : 0 < ((m+3 : ℕ) : ℝ)^2 := by positivity
  apply (mul_le_mul_iff_right₀ hd).mp
  have ht := mul_le_mul_of_nonneg_left h (sq_nonneg (r : ℝ))
  linear_combination (norm := (ring_nf; exact le_rfl)) ht +
    (((m+3 : ℕ) : ℝ) * afVolume L L (Fin.cons (axisSegment i r) D)) * afVolume_axisSegment_reference i r K K D +
    ((r : ℝ) * afVolume (project i K) (project i K) (project i ∘ D)) * afVolume_axisSegment_reference i r L L D -
    (((m+3 : ℕ) : ℝ) * afVolume K L (Fin.cons (axisSegment i r) D) +
      (r : ℝ) * afVolume (project i K) (project i L) (project i ∘ D)) * afVolume_axisSegment_reference i r K L D

theorem alexandrov_fenchel_segment_three (i : Fin 3) (r : ℝ≥0) (K L : Body 3) :
    afVolume K K (fun _ : Fin 1 => axisSegment i r) * afVolume L L (fun _ : Fin 1 => axisSegment i r) ≤
      afVolume K L (fun _ : Fin 1 => axisSegment i r)^2 := by
  let D : Fin 0 → Body 3 := Fin.elim0
  have he : (fun _ : Fin 1 => axisSegment i r) = Fin.cons (axisSegment i r) D :=
    funext fun j => Fin.cases rfl (fun t => t.elim0) j
  rw [he]
  exact alexandrov_fenchel_axisSegment_reference i r K L D (Planar.alexandrov_fenchel ..)

end Extrusion
end AFEquality
end
end

/- AFOrdinaryInequality -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/OrdinaryInequality.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality
open Set Filter
open scoped Topology Pointwise
open FacetMatrix

theorem alexandrov_fenchel (m : ℕ) (K L : Body (m+2)) (C : Fin m → Body (m+2)) :
    afVolume K K C * afVolume L L C ≤ afVolume K L C ^ 2 := by
  induction m with
  | zero => exact Planar.alexandrov_fenchel K L C
  | succ m ih =>
    apply af_of_common_fan_polytopes _ K L C
    intro R polyR centerR P Q E common
    obtain ⟨ι,ft,de,ne,A,ref⟩ := exists_simple_facet_chart R polyR centerR
    letI := ft
    letI := de
    letI := ne
    let all : Fin (m+3) → Body (m+3) := Fin.cons P (Fin.cons Q E)
    have data (i) : IsPolytope (all i) ∧ faceRefines A.body (all i) := by
      obtain ⟨poly,_,hr,_⟩ := common (all i) ⟨i,rfl⟩
      exact ⟨poly,ref.trans hr⟩
    have pol (i) : IsPolytope (E i) := (data i.succ.succ).1
    have rf (i) : faceRefines A.body (E i) := (data i.succ.succ).2
    obtain ⟨x,hx⟩ := (E 0).nonempty
    let B := E 0 + pointBody (-x)
    have origin : (0 : Space (m+3)) ∈ B := ⟨x,hx,-x,rfl,add_neg_cancel _⟩
    have pB := (pol 0).add (isPolytope_pointBody (-x))
    let H := fun t : ℝ => B + t • A.body
    let D := fun (t : ℝ) (i : Fin m) => E i.succ + t • A.body
    let F : ℝ → Fin (m+1) → Body (m+3) := fun t => Fin.cons (H t) (D t)
    let C' : Fin (m+1) → Body (m+3) := Fin.cons B (Fin.tail E)
    have lim (B : Body (m+3)) : Tendsto (fun t : ℝ => B+t • A.body) (𝓝[>] 0) (𝓝 B) := by
      have H : Tendsto (fun t : ℝ => B+t • A.body) (𝓝 0) (𝓝 (B+0)) :=
        ((continuous_body_add _).tendsto (B,0)).comp
          (tendsto_const_nhds.prodMk_nhds (tendsto_smul_body_zero A.body))
      simpa using H.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have limit (Y Z : Body (m+3)) : Tendsto (fun t : ℝ => afVolume Y Z (F t))
        (𝓝[>] 0) (𝓝 (afVolume Y Z C')) := by
      apply (continuous_mixedVolume (m+3)).continuousAt.tendsto.comp
      apply tendsto_pi_nhds.2
      intro i
      exact Fin.cases tendsto_const_nhds (fun j => Fin.cases tendsto_const_nhds
        (fun k => Fin.cases (lim B) (fun l => lim (E l.succ)) k) j) i
    have remove_translation (Y Z : Body (m+3)) : afVolume Y Z C' = afVolume Y Z E := by
      change afVolume Y Z (Fin.cons (E 0 + pointBody (-x)) (Fin.tail E)) = _
      rw [swap_first_third,afVolume_translate,swap_first_third,Fin.cons_self_tail]
    have approx : afVolume P P C' * afVolume Q Q C' ≤ afVolume P Q C'^2 := by
      apply le_of_tendsto_of_tendsto ((limit P P).mul (limit Q Q)) ((limit P Q).pow 2)
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
      have cen : (0 : Space (m+3)) ∈ interior (H t : Set _) := by
        simpa [H] using mem_interior_body_add B (t • A.body) origin (smul_body_centered _ A.centered ht)
      exact af_on_simple_chart A (H t) B (D t) ht rfl pB ((rf 0).add (faceRefines_pointBody A.body (-x))) cen
        (fun j => (pol j.succ).add (A.poly.smul t)) (fun j => (rf j.succ).add ((faceRefines.refl A.body).smul ht.le))
        (fun j => ⟨t,E j.succ,ht,rfl⟩) (fun Y Z F _ _ _ => ih Y Z F)
        P Q (data 0).1 (data (0 : Fin (m+2)).succ).1 (data 0).2 (data (0 : Fin (m+2)).succ).2
    simpa only [remove_translation] using approx

end AFEquality
end
end

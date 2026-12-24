import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantRefinement
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.FiniteStarApproximation
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.WordQuotient

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### RefinementGeometry -/
section PortRefinementGeometry
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
section Average
variable {V A : Type*} [Fintype A]

/-- Finite centroids stay in the ordinary original-label simplex. -/
def simplexAverage (s : Finset V) (hs : s.Nonempty) (x : V → RealSimplex A) : RealSimplex A :=
  ⟨fun a => (s.card : ℝ)⁻¹ * ∑ v ∈ s, (x v).val a, by
    constructor
    · intro a
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg (fun v _ => (x v).property.1 a))
    · rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [fun v => (x v).property.2]
      have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
      simp [nsmul_eq_mul, hn]⟩

/-- The geometric averaging operation is exactly the normed-space average
used in the mesh contraction estimate. -/
theorem simplexAverage_eq_faceAverage (s : Finset V) (hs : s.Nonempty)
    (x : V → RealSimplex A) :
    (simplexAverage s hs x).val = faceAverage s (fun v => (x v).val) := by
  funext a
  simp [simplexAverage, faceAverage, Finset.sum_apply]

theorem simplexAverage_outside (s : Finset V) (hs : s.Nonempty) (x : V → RealSimplex A)
    (t : Finset A) (h : ∀ v ∈ s, ∀ a ∉ t, (x v).val a = 0) (a : A) (ha : a ∉ t) :
    (simplexAverage s hs x).val a = 0 := by
  change (s.card : ℝ)⁻¹ * ∑ v ∈ s, (x v).val a = 0
  rw [Finset.sum_eq_zero (fun v hv => h v hv a ha), mul_zero]
end Average

section Support
variable (I C : Type*) [Fintype I] [Fintype C]

/-- A simplex point supported on a deleted-join face is an actual point of
the deleted join. -/
def simplexOnDeletedJoinFace (x : RealSimplex (I × C)) (s : Finset (I × C))
    (hs : IsDeletedJoinFace I C s) (hx : ∀ ic ∉ s, x.val ic = 0) : DeletedJoin I C :=
  ⟨x, by
    intro i c d hcd
    by_cases hc : (i,c) ∈ s
    · by_cases hd : (i,d) ∈ s
      · exact (hcd (hs.2 i c d hc hd)).elim
      · rw [hx _ hd, mul_zero]
    · rw [hx _ hc, zero_mul]⟩

variable {V D : Type*} [Nonempty I]

/-- A centroid of finitely many points in one closed zero-free face remains
in that same actual zero-free face. This is the support invariant for all
iterated barycentric refinements. -/
def zeroFreeFaceAverage (f : RealSimplex I → D → ℝ) (s : Finset V) (hs : s.Nonempty)
    (x : V → {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (t : Finset (I × C)) (ht : t ∈ zeroFreeComplex I C f)
    (hx : ∀ v ∈ s, OnDeletedJoinFace I C t (x v).val) :
    {z : DeletedJoin I C // InZeroFreeRealization I C f z} := by
  let a := simplexAverage s hs (fun v => (x v).val.val)
  have ha : ∀ ic ∉ t, a.val ic = 0 := by
    intro ic hic
    exact simplexAverage_outside s hs _ t hx ic hic
  exact ⟨simplexOnDeletedJoinFace I C a t ht.1 ha, ⟨t,ht,ha⟩⟩

/-- The support-preserving centroid has the exact coordinates used by the
analytic barycentric contraction lemma. -/
theorem zeroFreeFaceAverage_eq_faceAverage (f : RealSimplex I → D → ℝ)
    (s : Finset V) (hs : s.Nonempty)
    (x : V → {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (t : Finset (I × C)) (ht : t ∈ zeroFreeComplex I C f)
    (hx : ∀ v ∈ s, OnDeletedJoinFace I C t (x v).val) :
    (zeroFreeFaceAverage I C f s hs x t ht hx).val.val.val =
      faceAverage s (fun v => (x v).val.val.val) :=
  simplexAverage_eq_faceAverage s hs _

/-- Closed-face support survives the actual centroid operation. -/
theorem zeroFreeFaceAverage_onFace (f : RealSimplex I → D → ℝ)
    (s : Finset V) (hs : s.Nonempty)
    (x : V → {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (t : Finset (I × C)) (ht : t ∈ zeroFreeComplex I C f)
    (hx : ∀ v ∈ s, OnDeletedJoinFace I C t (x v).val) :
    OnDeletedJoinFace I C t (zeroFreeFaceAverage I C f s hs x t ht hx).val :=
  fun ic hic => simplexAverage_outside s hs _ t hx ic hic

end Support
end AsymptoticSierksma
end
end PortRefinementGeometry

/-! ### ZeroFreeVertices -/
section PortZeroFreeVertices
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable (I C D : Type*) [Fintype I] [Fintype C] [Nonempty I] [Nontrivial C]

/-- Every original vertex belongs to the closed zero-free subcomplex whenever
there is more than one color. -/
theorem singleton_mem_zeroFreeComplex (f : RealSimplex I → D → ℝ) (v : I × C) :
    {v} ∈ zeroFreeComplex I C f := by
  classical
  refine ⟨(deletedJoinComplex I C).singleton_mem v, ?_⟩
  intro z hz hzero
  obtain ⟨c,hc⟩ := exists_ne v.2
  have hm : colorMass I C z c = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact hz (i,c) (by simp only [Finset.mem_singleton]; intro h; exact hc (congrArg Prod.snd h))
  have hw := (geometricTestMap_zero_iff I C D f z).mp hzero |>.1 c
  rw [hm] at hw
  exact (one_div_ne_zero (by exact_mod_cast Fintype.card_ne_zero (α := C))) hw.symm

/-- Actual original vertices, as points of the deleted join. -/
def originalJoinVertex (v : I × C) : DeletedJoin I C := by
  classical
  exact simplexOnDeletedJoinFace I C
    ⟨Pi.single v 1, single_mem_stdSimplex ℝ v⟩ {v}
    ((deletedJoinComplex I C).singleton_mem v)
    (fun ic hic => by simp only [Finset.mem_singleton] at hic; exact Pi.single_eq_of_ne hic 1)

/-- The same vertices in the compact zero-free realization. -/
def originalZeroFreeVertex (f : RealSimplex I → D → ℝ) (v : I × C) :
    {z : DeletedJoin I C // InZeroFreeRealization I C f z} := by
  classical
  refine ⟨originalJoinVertex I C v, {v}, singleton_mem_zeroFreeComplex I C D f v, ?_⟩
  intro ic hic
  simp only [Finset.mem_singleton] at hic
  exact Pi.single_eq_of_ne hic 1

theorem originalZeroFreeVertex_onFace (f : RealSimplex I → D → ℝ)
    (s : Finset (I × C)) (v : I × C) (hv : v ∈ s) :
    OnDeletedJoinFace I C s (originalZeroFreeVertex I C D f v).val := by
  classical
  intro ic hic
  change (Pi.single v (1 : ℝ) : I × C → ℝ) ic = 0
  have hne : ic ≠ v := fun he => hic (he.symm ▸ hv)
  simp only [Pi.single_apply, if_neg hne]

/-- Original deleted-join faces have at most one vertex per original label. -/
theorem deletedJoinFace_card_le (s : Finset (I × C)) (hs : IsDeletedJoinFace I C s) :
    s.card ≤ Fintype.card I := by
  classical
  have hi : Set.InjOn Prod.fst (s : Set (I × C)) := by
    intro x hx y hy hxy
    rcases x with ⟨i,c⟩
    rcases y with ⟨j,d⟩
    change i = j at hxy
    subst j
    exact Prod.ext rfl (hs.2 i c d hx hy)
  have h := Finset.card_le_card (Finset.subset_univ (s.image Prod.fst))
  rw [Finset.card_image_of_injOn hi, Finset.card_univ] at h
  exact h

/-- The ordinary real simplex has diameter at most one in the coordinate
sup metric, hence supplies the initial mesh estimate. -/
theorem realSimplex_dist_le_one {A : Type*} [Fintype A] (x y : RealSimplex A) :
    dist x y ≤ 1 := by
  change dist x.val y.val ≤ 1
  rw [dist_pi_le_iff zero_le_one]
  intro a
  have hx := mem_Icc_of_mem_stdSimplex x.property a
  have hy := mem_Icc_of_mem_stdSimplex y.property a
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem zeroFreeRealization_dist_le_one (f : RealSimplex I → D → ℝ)
    (x y : {z : DeletedJoin I C // InZeroFreeRealization I C f z}) : dist x y ≤ 1 :=
  realSimplex_dist_le_one x.val.val y.val.val

end AsymptoticSierksma
end
end PortZeroFreeVertices

/-! ### ZeroFreeRefinement -/
section PortZeroFreeRefinement
/-!
# Actual centroid refinements inside the zero-free realization

Every vertex at every subdivision stage is an actual barycentric point of
an original zero-free face. Every refined simplex is carried by one such
original face; the point maps are exactly the centroid maps used in the
mesh estimate.
-/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable (I C D : Type*) [Fintype I] [Fintype C] [Nonempty I] [Nontrivial C]

/-- The original zero-free complex with its genuine simplex vertex positions. -/
def zeroFreeGeometricComplex (f : RealSimplex I → D → ℝ) :
    FiniteGeometricComplex ((I × C) → ℝ) where
  Vertex := I × C
  finiteVertex := inferInstance
  complex := zeroFreeComplex I C f
  point := fun v => (originalZeroFreeVertex I C D f v).val.val.val

/-- A geometric complex lies in the original zero-free realization, and each
of its simplices is carried by one original closed zero-free face. -/
def IsZeroFreeRefinement (f : RealSimplex I → D → ℝ)
    (K : FiniteGeometricComplex ((I × C) → ℝ)) : Prop :=
  (∀ v, ∃ z : {z : DeletedJoin I C // InZeroFreeRealization I C f z},
    z.val.val.val = K.point v) ∧
  (∀ s ∈ K.complex, ∃ t ∈ zeroFreeComplex I C f,
    ∀ v ∈ s, ∀ a ∉ t, K.point v a = 0)

/-- The actual points underlying a carried complex, with no change to their
ambient coordinates. -/
def refinementVertex (f : RealSimplex I → D → ℝ)
    (K : FiniteGeometricComplex ((I × C) → ℝ))
    (hK : IsZeroFreeRefinement I C D f K) (v : K.Vertex) :
    {z : DeletedJoin I C // InZeroFreeRealization I C f z} :=
  Classical.choose (hK.1 v)

theorem refinementVertex_coordinates (f : RealSimplex I → D → ℝ)
    (K : FiniteGeometricComplex ((I × C) → ℝ))
    (hK : IsZeroFreeRefinement I C D f K) (v : K.Vertex) :
    (refinementVertex I C D f K hK v).val.val.val = K.point v :=
  Classical.choose_spec (hK.1 v)

theorem isZeroFreeRefinement_original (f : RealSimplex I → D → ℝ) :
    IsZeroFreeRefinement I C D f (zeroFreeGeometricComplex I C D f) := by
  constructor
  · intro v
    exact ⟨originalZeroFreeVertex I C D f v,rfl⟩
  · intro s hs
    exact ⟨s,hs,fun v hv => originalZeroFreeVertex_onFace I C D f s v hv⟩

/-- Actual barycentric subdivision preserves the original zero-free carrier. -/
theorem IsZeroFreeRefinement.subdivide (f : RealSimplex I → D → ℝ)
    (K : FiniteGeometricComplex ((I × C) → ℝ))
    (hK : IsZeroFreeRefinement I C D f K) :
    IsZeroFreeRefinement I C D f K.subdivide := by
  classical
  let x := refinementVertex I C D f K hK
  have hx : ∀ v, (x v).val.val.val = K.point v :=
    refinementVertex_coordinates I C D f K hK
  have hxeq : (fun v => (x v).val.val.val) = K.point := funext hx
  constructor
  · intro s
    obtain ⟨t,ht,hcarry⟩ := hK.2 s.val s.property
    have hsupport : ∀ v ∈ s.val, OnDeletedJoinFace I C t (x v).val := by
      intro v hv a ha
      change (x v).val.val.val a = 0
      rw [hx]
      exact hcarry v hv a ha
    refine ⟨zeroFreeFaceAverage I C f s.val
      ((K.complex.isRelLowerSet_faces s.property).1) x t ht hsupport, ?_⟩
    rw [zeroFreeFaceAverage_eq_faceAverage, hxeq]
    rfl
  · intro s hs
    obtain ⟨u,hu,hmax⟩ := barycentric_chain_has_max K.complex s hs
    obtain ⟨t,ht,hcarry⟩ := hK.2 u.val u.property
    refine ⟨t,ht,?_⟩
    intro v hv a ha
    change faceAverage v.val K.point a = 0
    rw [← hxeq, ← simplexAverage_eq_faceAverage v.val
      ((K.complex.isRelLowerSet_faces v.property).1)]
    exact simplexAverage_outside v.val _ (fun v => (x v).val.val) t
      (fun w hw b hb => by rw [hx]; exact hcarry w (hmax v hv hw) b hb) a ha

/-- All actual iterated subdivisions retain their original closed-face carriers. -/
theorem isZeroFreeRefinement_iterate (f : RealSimplex I → D → ℝ) (r : ℕ) :
    IsZeroFreeRefinement I C D f ((zeroFreeGeometricComplex I C D f).iterate r) := by
  induction r with
  | zero => exact isZeroFreeRefinement_original I C D f
  | succ r ih => exact ih.subdivide I C D f _

/-- Every geometric vertex remains a vertex of its complex. -/
theorem zeroFreeRefinement_singleton (f : RealSimplex I → D → ℝ) (r : ℕ)
    (v : ((zeroFreeGeometricComplex I C D f).iterate r).Vertex) :
    {v} ∈ ((zeroFreeGeometricComplex I C D f).iterate r).complex := by
  cases r with
  | zero => exact singleton_mem_zeroFreeComplex I C D f v
  | succ r => exact (barycentricSubdivision _).singleton_mem v

/-- An actual centroid refinement with mesh below any prescribed radius exists. -/
theorem exists_zeroFree_refinement_mesh_lt (f : RealSimplex I → D → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r, ∀ s ∈ ((zeroFreeGeometricComplex I C D f).iterate r).complex,
      Metric.diam (((zeroFreeGeometricComplex I C D f).iterate r).point ''
        (s : Set ((zeroFreeGeometricComplex I C D f).iterate r).Vertex)) < ε := by
  apply (zeroFreeGeometricComplex I C D f).exists_iterate_mesh_lt
    (Fintype.card I) 1 zero_le_one
  · intro s hs
    exact (deletedJoinFace_card_le I C s hs.1).trans (Nat.le_succ _)
  · intro s hs
    apply Metric.diam_le_of_forall_dist_le zero_le_one
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    exact realSimplex_dist_le_one (originalZeroFreeVertex I C D f v).val.val
      (originalZeroFreeVertex I C D f w).val.val
  · exact hε

end AsymptoticSierksma
end
end PortZeroFreeRefinement

/-! ### DiscreteVertexStars -/
section PortDiscreteVertexStars
/-!
# Fine discrete vertex stars and genuine simplicial star selection

Only the embedded vertices of a star are needed: any simplex supplies a
common embedded vertex to all its vertex stars. Their diameters are at most
twice the mesh. Combined with actual centroid refinement, this produces a
finite simplicial approximation on a genuine subdivision of the zero-free
complex, without assuming the existence of a refinement.
-/


noncomputable section
namespace AsymptoticSierksma
section Metric
variable {V X : Type*} [PseudoMetricSpace X]

/-- Embedded vertices that share a simplex with the given vertex. -/
def discreteVertexStar (K : PreAbstractSimplicialComplex V) (x : V → X) (v : V) : Set X :=
  {z | ∃ s ∈ K, v ∈ s ∧ ∃ u ∈ s, z = x u}

theorem discreteVertexStar_nonempty (K : PreAbstractSimplicialComplex V) (x : V → X)
    (hv : ∀ v, {v} ∈ K) (v : V) : (discreteVertexStar K x v).Nonempty := by
  classical
  exact ⟨x v,{v},hv v,Finset.mem_singleton_self v,v,Finset.mem_singleton_self v,rfl⟩

theorem discreteVertexStars_common (K : PreAbstractSimplicialComplex V) (x : V → X)
    (s : Finset V) (hs : s ∈ K) : ∃ z, ∀ v ∈ s, z ∈ discreteVertexStar K x v := by
  obtain ⟨u,hu⟩ := (K.isRelLowerSet_faces hs).1
  exact ⟨x u,fun v hv => ⟨s,hs,hv,u,hu,rfl⟩⟩

/-- Each point of a discrete vertex star lies within one mesh of its center. -/
theorem discreteVertexStar_dist_le (K : PreAbstractSimplicialComplex V) (x : V → X)
    (D : ℝ) (hmesh : ∀ s ∈ K, Metric.diam (x '' (s : Set V)) ≤ D)
    (v : V) (z : X) (hz : z ∈ discreteVertexStar K x v) : dist z (x v) ≤ D := by
  obtain ⟨s,hs,hv,u,hu,rfl⟩ := hz
  exact (Metric.dist_le_diam_of_mem ((s.finite_toSet.image x).isBounded)
    ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩).trans (hmesh s hs)

/-- The diameter of a discrete vertex star is at most twice the simplex mesh. -/
theorem discreteVertexStar_diam_le (K : PreAbstractSimplicialComplex V) (x : V → X)
    (D : ℝ) (hD : 0 ≤ D) (hmesh : ∀ s ∈ K, Metric.diam (x '' (s : Set V)) ≤ D)
    (v : V) : Metric.diam (discreteVertexStar K x v) ≤ 2 * D := by
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro z hz w hw
  have hz' := discreteVertexStar_dist_le K x D hmesh v z hz
  have hw' := discreteVertexStar_dist_le K x D hmesh v w hw
  have ht := dist_triangle z (x v) w
  rw [dist_comm (x v) w] at ht
  linarith

end Metric

section Actual
variable (I C D : Type*) [Fintype I] [Fintype C] [Fintype D]
  [Nonempty I] [Nontrivial C]
local instance : DecidableEq (Option D × C) := Classical.decEq _

/-- The actual map from the vertices of an iterated centroid refinement into
the compact original zero-free realization. -/
def zeroFreeRefinementVertex (f : RealSimplex I → D → ℝ) (r : ℕ) :=
  refinementVertex I C D f ((zeroFreeGeometricComplex I C D f).iterate r)
    (isZeroFreeRefinement_iterate I C D f r)

/-- Passing from ambient coordinates to their subtype changes no distances. -/
theorem zeroFreeRefinementVertex_dist (f : RealSimplex I → D → ℝ) (r : ℕ)
    (v w : ((zeroFreeGeometricComplex I C D f).iterate r).Vertex) :
    dist (zeroFreeRefinementVertex I C D f r v) (zeroFreeRefinementVertex I C D f r w) =
      dist (((zeroFreeGeometricComplex I C D f).iterate r).point v)
        (((zeroFreeGeometricComplex I C D f).iterate r).point w) := by
  change dist ((zeroFreeRefinementVertex I C D f r v).val.val.val)
    ((zeroFreeRefinementVertex I C D f r w).val.val.val) = _
  rw [show (zeroFreeRefinementVertex I C D f r v).val.val.val = _ from
    refinementVertex_coordinates I C D f _ _ v,
    show (zeroFreeRefinementVertex I C D f r w).val.val.val = _ from
    refinementVertex_coordinates I C D f _ _ w]

/-- Uniformly fine actual refinements have a genuine finite simplicial
selector into the explicit join-of-boundaries target. -/
theorem exists_zeroFree_simplicial_approximation (f : RealSimplex I → D → ℝ)
    (hf : Continuous f) :
    ∃ r, ∃ a : ((zeroFreeGeometricComplex I C D f).iterate r).Vertex → Option D × C,
      (∀ v, discreteVertexStar ((zeroFreeGeometricComplex I C D f).iterate r).complex
        (zeroFreeRefinementVertex I C D f r) v ⊆ zeroFreeVertexStar C I D f (a v)) ∧
      ∀ s ∈ ((zeroFreeGeometricComplex I C D f).iterate r).complex,
        s.image a ∈ boundaryJoinComplex (Option D) C := by
  classical
  obtain ⟨ε,hε,hsmall⟩ := exists_zeroFree_star_mesh C I D f hf
  obtain ⟨r,hr⟩ := exists_zeroFree_refinement_mesh_lt I C D f (ε / 2) (by positivity)
  let K := (zeroFreeGeometricComplex I C D f).iterate r
  let x := zeroFreeRefinementVertex I C D f r
  have hmesh : ∀ s ∈ K.complex, Metric.diam (x '' (s : Set K.Vertex)) ≤ ε / 2 := by
    intro s hs
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [zeroFreeRefinementVertex_dist]
    exact (Metric.dist_le_diam_of_mem ((s.finite_toSet.image K.point).isBounded)
      ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩).trans (hr s hs).le
  have hne : ∀ v, (discreteVertexStar K.complex x v).Nonempty :=
    discreteVertexStar_nonempty _ _ (zeroFreeRefinement_singleton I C D f r)
  have hd : ∀ v, Metric.diam (discreteVertexStar K.complex x v) ≤ ε := by
    intro v
    convert discreteVertexStar_diam_le K.complex x (ε/2) (by positivity) hmesh v using 1
    ring
  choose a ha using fun v => hsmall (discreteVertexStar K.complex x v) (hne v) (hd v)
  refine ⟨r,a,ha,?_⟩
  intro s hs
  obtain ⟨z,hz⟩ := discreteVertexStars_common K.complex x s hs
  exact boundary_face_of_common_star C I D f s (K.complex.isRelLowerSet_faces hs).1 a z
    (fun v hv => ha v (hz v hv))

end Actual
end AsymptoticSierksma
end
end PortDiscreteVertexStars

/-! ### TestMapEquivariance -/
section PortTestMapEquivariance
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable (I C : Type*) [Fintype I] [Fintype C]

/-- The genuine action of a color permutation on barycentric deleted-join points. -/
def permuteDeletedJoin (e : Equiv.Perm C) (z : DeletedJoin I C) : DeletedJoin I C :=
  ⟨⟨fun ic => z.val.val (ic.1,e.symm ic.2), by
    constructor
    · intro ic; exact z.val.property.1 _
    · rw [Fintype.sum_prod_type]
      calc
        _ = ∑ i : I, ∑ c : C, z.val.val (i,c) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact e.symm.sum_comp (fun c => z.val.val (i,c))
        _ = 1 := by rw [← Fintype.sum_prod_type]; exact z.val.property.2⟩, by
    intro i c d hcd
    exact z.property i (e.symm c) (e.symm d) (fun h => hcd (e.symm.injective h))⟩

@[simp]
theorem permuteDeletedJoin_symm (e : Equiv.Perm C) (z : DeletedJoin I C) :
    permuteDeletedJoin I C e.symm (permuteDeletedJoin I C e z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  funext ic
  simp [permuteDeletedJoin]

theorem continuous_permuteDeletedJoin (e : Equiv.Perm C) :
    Continuous (permuteDeletedJoin I C e) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro ic
  exact (continuous_simplex_coordinate (I × C) (ic.1,e.symm ic.2)).comp continuous_subtype_val

@[simp]
theorem colorMass_permuteDeletedJoin (e : Equiv.Perm C) (z : DeletedJoin I C) (c : C) :
    colorMass I C (permuteDeletedJoin I C e z) c = colorMass I C z (e.symm c) := rfl

variable [Nonempty I]

@[simp]
theorem colorPoint_permuteDeletedJoin (e : Equiv.Perm C) (z : DeletedJoin I C) (c : C) :
    colorPoint I C (permuteDeletedJoin I C e z) c = colorPoint I C z (e.symm c) := by
  by_cases hc : colorMass I C z (e.symm c) = 0
  · simp [colorPoint, colorMass_permuteDeletedJoin, hc]
  · apply Subtype.ext
    funext i
    apply mul_left_cancel₀ hc
    have h := colorMass_mul_colorPoint I C (permuteDeletedJoin I C e z) c i
    rw [colorMass_permuteDeletedJoin] at h
    exact h.trans (colorMass_mul_colorPoint I C z (e.symm c) i).symm

variable (D : Type*)

/-- Weighted values are natural under arbitrary color permutations. -/
theorem deletedJoinTestValues_permute (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    (z : DeletedJoin I C) :
    deletedJoinTestValues I C D f (permuteDeletedJoin I C e z) =
      fun c => deletedJoinTestValues I C D f z (e.symm c) := by
  funext c j
  change colorMass I C (permuteDeletedJoin I C e z) c *
      augmentedValue I D f (colorPoint I C (permuteDeletedJoin I C e z) c) j = _
  rw [colorMass_permuteDeletedJoin, colorPoint_permuteDeletedJoin]
  rfl

/-- The actual geometric test map is equivariant, before any approximation. -/
theorem geometricTestMap_permute (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    (z : DeletedJoin I C) :
    geometricTestMap I C D f (permuteDeletedJoin I C e z) =
      fun c => geometricTestMap I C D f z (e.symm c) := by
  rw [geometricTestMap, deletedJoinTestValues_permute]
  funext c j
  simp only [centerValues, geometricTestMap]
  rw [e.symm.sum_comp (fun c => deletedJoinTestValues I C D f z c j)]

end AsymptoticSierksma
end
end PortTestMapEquivariance

/-! ### ZeroFreeEquivariance -/
section PortZeroFreeEquivariance
noncomputable section
namespace AsymptoticSierksma
variable (I C : Type*) [Fintype I] [Fintype C]

def permuteDeletedJoinFace (e : Equiv.Perm C) (s : Finset (I × C)) : Finset (I × C) := by
  classical
  exact s.image (fun ic => (ic.1,e ic.2))

@[simp]
theorem mem_permuteDeletedJoinFace (e : Equiv.Perm C) (s : Finset (I × C)) (i : I) (c : C) :
    (i,c) ∈ permuteDeletedJoinFace I C e s ↔ (i,e.symm c) ∈ s := by
  classical
  constructor
  · intro h
    obtain ⟨⟨j,d⟩,hd,he⟩ := Finset.mem_image.mp h
    have hpair := Prod.mk.inj he
    rcases hpair with ⟨rfl,hc⟩
    have hd' : d = e.symm c := by simpa only [Equiv.symm_apply_apply] using congrArg e.symm hc
    simpa only [hd'] using hd
  · intro h
    exact Finset.mem_image.mpr ⟨(i,e.symm c),h,by simp⟩

theorem isDeletedJoinFace_permute (e : Equiv.Perm C) {s : Finset (I × C)}
    (hs : IsDeletedJoinFace I C s) : IsDeletedJoinFace I C (permuteDeletedJoinFace I C e s) := by
  classical
  refine ⟨Finset.image_nonempty.mpr hs.1, ?_⟩
  intro i c d hc hd
  apply e.symm.injective
  exact hs.2 i _ _ ((mem_permuteDeletedJoinFace I C e s i c).mp hc)
    ((mem_permuteDeletedJoinFace I C e s i d).mp hd)

theorem onDeletedJoinFace_permute (e : Equiv.Perm C) {s : Finset (I × C)}
    {z : DeletedJoin I C} (hz : OnDeletedJoinFace I C s z) :
    OnDeletedJoinFace I C (permuteDeletedJoinFace I C e s) (permuteDeletedJoin I C e z) := by
  intro ic hic
  exact hz (ic.1,e.symm ic.2) (fun h => hic ((mem_permuteDeletedJoinFace I C e s _ _).mpr h))

theorem onDeletedJoinFace_inverse (e : Equiv.Perm C) {s : Finset (I × C)}
    {z : DeletedJoin I C} (hz : OnDeletedJoinFace I C (permuteDeletedJoinFace I C e s) z) :
    OnDeletedJoinFace I C s (permuteDeletedJoin I C e.symm z) := by
  intro ic hic
  apply hz (ic.1,e ic.2)
  intro h
  exact hic (by simpa only [Equiv.symm_apply_apply] using
    (mem_permuteDeletedJoinFace I C e s ic.1 (e ic.2)).mp h)

variable (D : Type*) [Nonempty I]

theorem isZeroFreeFace_permute (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    {s : Finset (I × C)} (hs : IsZeroFreeFace I C f s) :
    IsZeroFreeFace I C f (permuteDeletedJoinFace I C e s) := by
  intro z hz hzero
  apply hs (permuteDeletedJoin I C e.symm z) (onDeletedJoinFace_inverse I C e hz)
  rw [geometricTestMap_permute, hzero]
  rfl

theorem zeroFreeComplex_permute (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    {s : Finset (I × C)} (hs : s ∈ zeroFreeComplex I C f) :
    permuteDeletedJoinFace I C e s ∈ zeroFreeComplex I C f :=
  ⟨isDeletedJoinFace_permute I C e hs.1, isZeroFreeFace_permute I C D f e hs.2⟩

theorem inZeroFreeRealization_permute (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    {z : DeletedJoin I C} (hz : InZeroFreeRealization I C f z) :
    InZeroFreeRealization I C f (permuteDeletedJoin I C e z) := by
  obtain ⟨s,hs,hzs⟩ := hz
  exact ⟨permuteDeletedJoinFace I C e s, zeroFreeComplex_permute I C D f e hs,
    onDeletedJoinFace_permute I C e hzs⟩

/-- The actual color action restricts to the closed zero-free realization. -/
def permuteZeroFreePoint (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z}) :
    {z : DeletedJoin I C // InZeroFreeRealization I C f z} :=
  ⟨permuteDeletedJoin I C e z.val, inZeroFreeRealization_permute I C D f e z.property⟩

variable [Nonempty C] [Fintype D]

/-- Equivariance of the genuine map to the finite free target, in barycentric
coordinates. This holds for every color permutation, hence for cyclic translations. -/
theorem zeroFreeTargetMap_permute (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z}) (bc : Option D × C) :
    (zeroFreeTargetMap C I D f (permuteZeroFreePoint I C D f e z)).val.val bc =
      (zeroFreeTargetMap C I D f z).val.val (bc.1,e.symm bc.2) := by
  change boundaryOffset (Option D) C
      (deletedJoinTestValues I C D f (permuteDeletedJoin I C e z.val)) bc /
      boundaryTotal (Option D) C (deletedJoinTestValues I C D f (permuteDeletedJoin I C e z.val)) = _
  rw [deletedJoinTestValues_permute, boundaryOffset_colorPermutation, boundaryTotal_colorPermutation]
  rfl

end AsymptoticSierksma
end
end PortZeroFreeEquivariance

/-! ### PrimeSourceAction -/
section PortPrimeSourceAction
/-!
# The genuine translation action on the deleted join

The group is written multiplicatively only to use the library's action interface.
Its action on colors is ordinary addition, and its action on barycentric
coordinates is inverse translation. All point actions and star transport
are proved from the actual test map.
-/


noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable (I C : Type*) [AddCommGroup C]

/-- Ordinary addition by a color, as a permutation. -/
def colorTranslationPerm (t : C) : Equiv.Perm C where
  toFun c := t+c
  invFun c := -t+c
  left_inv c := by simp [add_assoc]
  right_inv c := by simp [add_assoc]

/-- The actual regular translation action on colored original labels. -/
instance colorVertexAction : MulAction (Multiplicative C) (I × C) where
  smul g v := (v.1,g.toAdd+v.2)
  one_smul v := by
    change (v.1, (0:C)+v.2) = v
    simp
  mul_smul g h v := by
    change (v.1,(g.toAdd+h.toAdd)+v.2) = (v.1,g.toAdd+(h.toAdd+v.2))
    simp [add_assoc]

@[simp]
theorem colorVertex_smul (g : Multiplicative C) (v : I × C) :
    g • v = (v.1,g.toAdd+v.2) := rfl

/-- The corresponding linear coordinate-permutation action. -/
instance colorCoordinateAction : DistribMulAction (Multiplicative C) ((I × C) → ℝ) where
  smul g x v := x (v.1,-g.toAdd+v.2)
  one_smul x := by
    funext v
    change x (v.1,-(0:C)+v.2) = x v
    simp
  mul_smul g h x := by
    funext v
    change x (v.1,-(g.toAdd+h.toAdd)+v.2) = x (v.1,-h.toAdd+(-g.toAdd+v.2))
    simp [add_assoc, add_left_comm, add_comm]
  smul_zero g := rfl
  smul_add g x y := rfl

instance colorCoordinate_smulComm :
    SMulCommClass (Multiplicative C) ℝ ((I × C) → ℝ) where
  smul_comm g r x := rfl

@[simp]
theorem colorCoordinate_smul (g : Multiplicative C) (x : (I × C) → ℝ) (v : I × C) :
    (g • x) v = x (v.1,-g.toAdd+v.2) := rfl

variable [Fintype I] [Fintype C]
local instance : DecidableEq (I × C) := Classical.decEq _

instance deletedJoinTranslationAction : MulAction (Multiplicative C) (DeletedJoin I C) where
  smul g z := permuteDeletedJoin I C (colorTranslationPerm C g.toAdd) z
  one_smul z := by
    apply Subtype.ext; apply Subtype.ext; funext v
    change z.val.val (v.1,-(0:C)+v.2) = z.val.val v
    simp
  mul_smul g h z := by
    apply Subtype.ext; apply Subtype.ext; funext v
    change z.val.val (v.1,-(g.toAdd+h.toAdd)+v.2) =
      z.val.val (v.1,-h.toAdd+(-g.toAdd+v.2))
    simp [add_assoc, add_left_comm, add_comm]

@[simp]
theorem deletedJoin_smul_coordinates (g : Multiplicative C) (z : DeletedJoin I C) :
    (g • z).val.val = g • z.val.val := rfl

/-- The regular color action is free on every point of the actual deleted join. -/
theorem deletedJoin_translation_free (g : Multiplicative C) (z : DeletedJoin I C)
    (h : g • z = z) : g = 1 := by
  have hne : ∃ v, z.val.val v ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hz := z.val.property.2
    simp only [hn, Finset.sum_const_zero] at hz
    norm_num at hz
  obtain ⟨⟨i,c⟩,hc⟩ := hne
  have he : z.val.val (i,-g.toAdd+c) = z.val.val (i,c) :=
    congrArg (fun w : DeletedJoin I C => w.val.val (i,c)) h
  have hcolor : -g.toAdd+c = c := by
    by_contra hcolor
    have hz := z.property i (-g.toAdd+c) c hcolor
    rw [he] at hz
    exact hc (mul_self_eq_zero.mp hz)
  have hg : g.toAdd = 0 := by
    have hn := add_right_cancel (show -g.toAdd+c = 0+c by simpa using hcolor)
    simpa using congrArg Neg.neg hn
  exact Multiplicative.toAdd.injective hg

variable (D : Type*) [Nonempty I]

instance zeroFreeTranslationAction (f : RealSimplex I → D → ℝ) :
    MulAction (Multiplicative C)
      {z : DeletedJoin I C // InZeroFreeRealization I C f z} where
  smul g z := permuteZeroFreePoint I C D f (colorTranslationPerm C g.toAdd) z
  one_smul z := Subtype.ext (one_smul (Multiplicative C) z.val)
  mul_smul g h z := Subtype.ext (mul_smul g h z.val)

@[simp]
theorem zeroFree_smul_coordinates (f : RealSimplex I → D → ℝ)
    (g : Multiplicative C) (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z}) :
    (g • z).val.val.val = g • z.val.val.val := rfl

theorem zeroFree_translation_free (f : RealSimplex I → D → ℝ)
    (g : Multiplicative C) (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (h : g • z = z) : g = 1 :=
  deletedJoin_translation_free I C g z.val (congrArg Subtype.val h)

/-- Translation preserves the actual zero-free face complex. -/
theorem zeroFreeComplex_smul (f : RealSimplex I → D → ℝ)
    (g : Multiplicative C) {s : Finset (I × C)} (hs : s ∈ zeroFreeComplex I C f) :
    g • s ∈ zeroFreeComplex I C f := by
  classical
  have he : g • s = permuteDeletedJoinFace I C (colorTranslationPerm C g.toAdd) s := by
    ext v
    simp only [Finset.mem_smul_finset, permuteDeletedJoinFace, Finset.mem_image]
    rfl
  rw [he]
  exact zeroFreeComplex_permute I C D f (colorTranslationPerm C g.toAdd) hs

variable [Fintype D]

/-- The actual normalized test map transports positive target-coordinate stars. -/
theorem zeroFreeVertexStar_smul (f : RealSimplex I → D → ℝ)
    (g : Multiplicative C) (w : Option D × C)
    (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (hz : z ∈ zeroFreeVertexStar C I D f w) :
    g • z ∈ zeroFreeVertexStar C I D f (g • w) := by
  change 0 < (zeroFreeTargetMap C I D f
    (permuteZeroFreePoint I C D f (colorTranslationPerm C g.toAdd) z)).val.val
      (w.1,g.toAdd+w.2)
  rw [zeroFreeTargetMap_permute]
  change 0 < (zeroFreeTargetMap C I D f z).val.val w at hz
  simpa [colorTranslationPerm, add_assoc] using hz

end AsymptoticSierksma
end
end PortPrimeSourceAction

/-! ### PrimeTargetFree -/
section PortPrimeTargetFree
/-! Freeness of the explicit cyclic target: the join of boundaries of
p-vertex simplices. A simplex is a nonempty set of block/color vertices,
with a proper color subset in each block. -/


namespace AsymptoticSierksma
open scoped BigOperators

/-- A nonempty proper color subset cannot be invariant under a nonzero
translation when the number of colors is prime. -/
theorem prime_proper_subset_translation_free (p : ℕ) [Fact p.Prime]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hproper : S ≠ Finset.univ)
    (t : ZMod p) (h : ∀ x ∈ S, x+t ∈ S) : t = 0 := by
  classical
  by_contra ht
  obtain ⟨x,hx⟩ := hS
  have horbit (n : ℕ) : x+(n : ZMod p)*t ∈ S := by
    induction n with
    | zero => simpa using hx
    | succ n ih => convert h _ ih using 1 <;> push_cast <;> ring
  apply hproper
  apply Finset.eq_univ_of_forall
  intro y
  have he : x+(((y-x)/t).val : ZMod p)*t=y := by
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ht]
    ring
  exact he ▸ horbit ((y-x)/t).val

/-- Explicit simplices of a finite join of p-simplex boundaries. -/
def PrimeTargetFace (p : ℕ) (B : Type*) [Fintype B] :=
  {s : Finset (B × ZMod p) // s.Nonempty ∧
    ∀ b, ∃ c : ZMod p, (b,c) ∉ s}

/-- Every nonempty target simplex has trivial cyclic stabilizer. This
proves the freeness required in the prime carry-support construction. -/
theorem prime_target_face_free (p : ℕ) [Fact p.Prime]
    (B : Type*) [Fintype B] [DecidableEq B]
    (s : PrimeTargetFace p B) (t : ZMod p)
    (h : ∀ bc ∈ s.val, (bc.1,bc.2+t) ∈ s.val) : t = 0 := by
  classical
  obtain ⟨⟨b,c⟩,hc⟩ := s.property.1
  let S : Finset (ZMod p) := Finset.univ.filter (fun x => (b,x) ∈ s.val)
  apply prime_proper_subset_translation_free p S
  · exact ⟨c, by simp [S,hc]⟩
  · intro he
    obtain ⟨d,hd⟩ := s.property.2 b
    have hm : d ∈ S := he ▸ Finset.mem_univ d
    exact hd ((Finset.mem_filter.mp hm).2)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (b,x) (Finset.mem_filter.mp hx).2⟩

end AsymptoticSierksma
end PortPrimeTargetFree

/-! ### Carry -/
section PortCarry
/-!
# The least-residue carry cocycle

The integer definition is the boundary of the least-residue edge lift divided
by the modulus. Its indicator formula is proved, rather than used as a definition.
-/


namespace AsymptoticSierksma

/-- Integral boundary of the least-residue edge lift. -/
def carryNumerator (p : ℕ) (u x y : ZMod p) : ℤ :=
  ((u-x).val : ℤ) + ((x-y).val : ℤ) - ((u-y).val : ℤ)

/-- The actual integral carry, with the manuscript's orientation. -/
def carryInt (p : ℕ) (u x y : ZMod p) : ℤ :=
  carryNumerator p u x y / (p : ℤ)

/-- The carry cochain with coefficients in the prime residue field. -/
def carry (p : ℕ) (u x y : ZMod p) : ZMod p :=
  carryInt p u x y

/-- The boundary is zero or exactly one modulus, according to the residue order. -/
theorem carryNumerator_eq (p : ℕ) [NeZero p] (u x y : ZMod p) :
    carryNumerator p u x y = if (u-y).val < (u-x).val then (p : ℤ) else 0 := by
  have hab : (u-x)+(x-y)=u-y := by ring
  have hb := ZMod.val_lt (x-y)
  by_cases h : (u-x).val + (x-y).val < p
  · have hc := ZMod.val_add_of_lt h
    rw [hab] at hc
    have hn : ¬ (u-y).val < (u-x).val := by omega
    rw [ite_eq_right hn]
    dsimp [carryNumerator]
    omega
  · have hc := ZMod.val_add_val_of_le (a:=u-x) (b:=x-y) (by omega)
    rw [hab] at hc
    have hy : (u-y).val < (u-x).val := by omega
    rw [ite_eq_left hy]
    dsimp [carryNumerator]
    omega

/-- The least-lift quotient is the winding indicator, including repeated colors. -/
theorem carryInt_eq_indicator (p : ℕ) [NeZero p] (u x y : ZMod p) :
    carryInt p u x y = if (u-y).val < (u-x).val then 1 else 0 := by
  rw [carryInt, carryNumerator_eq]
  split_ifs <;> simp [NeZero.ne p]

theorem carry_eq_indicator (p : ℕ) [NeZero p] (u x y : ZMod p) :
    carry p u x y = if (u-y).val < (u-x).val then 1 else 0 := by
  simp only [carry, carryInt_eq_indicator, Int.cast_ite, Int.cast_one, Int.cast_zero]

/-- Exact divisibility of the lifted boundary. -/
theorem modulus_mul_carryInt (p : ℕ) [NeZero p] (u x y : ZMod p) :
    (p : ℤ) * carryInt p u x y = carryNumerator p u x y := by
  rw [carryInt_eq_indicator, carryNumerator_eq]
  split_ifs <;> simp

@[simp]
theorem carryInt_translate (p : ℕ) (u x y t : ZMod p) :
    carryInt p (u+t) (x+t) (y+t) = carryInt p u x y := by
  simp only [carryInt, carryNumerator, add_sub_add_right_eq_sub]

@[simp]
theorem carry_translate (p : ℕ) (u x y t : ZMod p) :
    carry p (u+t) (x+t) (y+t) = carry p u x y := by
  simp only [carry, carryInt_translate]

@[simp]
theorem carryInt_repeat_left (p : ℕ) (u y : ZMod p) : carryInt p u u y = 0 := by
  simp [carryInt, carryNumerator]

@[simp]
theorem carryInt_repeat_right (p : ℕ) (u x : ZMod p) : carryInt p u x x = 0 := by
  simp [carryInt, carryNumerator]

@[simp]
theorem carry_repeat_left (p : ℕ) (u y : ZMod p) : carry p u u y = 0 := by
  simp [carry]

@[simp]
theorem carry_repeat_right (p : ℕ) (u x : ZMod p) : carry p u x x = 0 := by
  simp [carry]

/-- The integer carry satisfies the actual ordered degree-two cocycle equation. -/
theorem carryInt_cocycle (p : ℕ) [NeZero p] (u x y z : ZMod p) :
    carryInt p x y z - carryInt p u y z + carryInt p u x z - carryInt p u x y = 0 := by
  have h : (p : ℤ) *
      (carryInt p x y z - carryInt p u y z + carryInt p u x z - carryInt p u x y) = 0 := by
    simp only [mul_sub, mul_add, modulus_mul_carryInt, carryNumerator]
    ring
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast NeZero.ne p)

/-- The finite-field carry is an invariant normalized degree-two cocycle. -/
theorem carry_cocycle (p : ℕ) [NeZero p] (u x y z : ZMod p) :
    carry p x y z - carry p u y z + carry p u x z - carry p u x y = 0 := by
  have h := congrArg (fun n : ℤ => (n : ZMod p)) (carryInt_cocycle p u x y z)
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_zero, carry] using h

/-- Reversal relative to the cut at minus one reverses ordinary residue order. -/
theorem val_neg_one_sub (p : ℕ) [NeZero p] (x : ZMod p) :
    (-1-x).val = p-1-x.val := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [ZMod.val_sub (by simpa only [ZMod.val_neg_one] using Nat.le_of_lt_succ (ZMod.val_lt x))]
    simp only [ZMod.val_neg_one, Nat.add_sub_cancel]

/-- At the cut preceding zero the carry is precisely the increasing-pair indicator. -/
theorem carry_neg_one (p : ℕ) [NeZero p] (x y : ZMod p) :
    carry p (-1) x y = if x.val < y.val then 1 else 0 := by
  rw [carry_eq_indicator, val_neg_one_sub, val_neg_one_sub]
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have he : p-1-y.val < p-1-x.val ↔ x.val < y.val := by omega
  simp only [he]

end AsymptoticSierksma
end PortCarry

/-! ### WordTensor -/
section PortWordTensor
noncomputable section
open scoped BigOperators TensorProduct

namespace AsymptoticSierksma

section MultilinearDescent
variable {F I M N : Type*} [Field F] [Fintype I] [DecidableEq I]
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

/-- Multilinear maps which kill a submodule in every coordinate depend only
on the coordinate classes. -/
theorem multilinear_eq_of_sub_mem (U : Submodule F M)
    (f : MultilinearMap (RingHom.id F) (fun _ : I => M) N)
    (hkill : ∀ v i x, x ∈ U → f (Function.update v i x) = 0)
    (v w : I → M) (h : ∀ i, v i - w i ∈ U) : f v = f w := by
  classical
  have hfin : ∀ s : Finset I, f (s.piecewise v w) = f w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.piecewise_insert, f.map_update]
        have hm : s.piecewise v w i - v i ∈ U := by
          rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
          simpa only [neg_sub] using U.neg_mem (h i)
        rw [hkill _ i _ hm, sub_zero, ih]
  simpa using hfin Finset.univ

/-- A linear section of a vector-space quotient. -/
def quotientLinearSection (U : Submodule F M) : (M ⧸ U) →ₗ[F] M :=
  Classical.choose (U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective))

@[simp]
theorem quotientLinearSection_mkQ (U : Submodule F M) (z : M ⧸ U) :
    U.mkQ (quotientLinearSection U z) = z :=
  LinearMap.congr_fun (Classical.choose_spec (U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective))) z

/-- A multilinear map on a quotient, constructed with a linear section;
the following theorem proves that it has the required quotient values. -/
def multilinearQuotientLift (U : Submodule F M)
    (f : MultilinearMap (RingHom.id F) (fun _ : I => M) N) :
    MultilinearMap (RingHom.id F) (fun _ : I => M ⧸ U) N :=
  f.compLinearMap (fun _ => quotientLinearSection U)

theorem multilinearQuotientLift_mkQ (U : Submodule F M)
    (f : MultilinearMap (RingHom.id F) (fun _ : I => M) N)
    (hkill : ∀ v i x, x ∈ U → f (Function.update v i x) = 0) (v : I → M) :
    multilinearQuotientLift U f (fun i => U.mkQ (v i)) = f v := by
  apply multilinear_eq_of_sub_mem U f hkill
  intro i
  apply (Submodule.Quotient.eq U).mp
  exact quotientLinearSection_mkQ U (U.mkQ (v i))

end MultilinearDescent

section TensorPresentation
variable (F I J : Type*) [Field F] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J]

/-- The all-colors vector in the one-factor free module. -/
def allColors : J →₀ F := ∑ j : J, Finsupp.single j 1

/-- The one-factor color space from the manuscript. -/
abbrev ColorQuotient := (J →₀ F) ⧸ Submodule.span F {allColors F J}

/-- The image of a color in the one-factor quotient. -/
def colorClass (j : J) : ColorQuotient F J :=
  (Submodule.span F {allColors F J}).mkQ (Finsupp.single j 1)

/-- The literal tensor product of the manuscript's one-factor spaces. -/
abbrev ColorTensor := ⨂[F] (_ : I), ColorQuotient F J

/-- The elementary tensor corresponding to a word. -/
def wordTensor (w : I → J) : ColorTensor F I J :=
  PiTensorProduct.tprod F (fun i => colorClass F J (w i))

/-- The multilinear word expansion, already reduced modulo color relations. -/
def freeWordMultilinear : MultilinearMap (RingHom.id F) (fun _ : I => J →₀ F) (WordQuotient F I J) := by
  classical
  exact ((wordColorRelations F I J).mkQ.comp
    (PiTensorProduct.ofFinsuppEquiv' (R := F) (κ := fun _ : I => J)).toLinearMap).compMultilinearMap
      (PiTensorProduct.tprod F)

@[simp]
theorem freeWordMultilinear_single (w : I → J) :
    freeWordMultilinear F I J (fun i => Finsupp.single (w i) 1) = wordClass F I J w := by
  classical
  simp [freeWordMultilinear, wordClass]

/-- The expanded word map kills the all-colors vector even with arbitrary
vectors in all the other tensor factors. -/
theorem freeWordMultilinear_allColors (v : I → J →₀ F) (i : I) :
    freeWordMultilinear F I J (Function.update v i (allColors F J)) = 0 := by
  classical
  let f := freeWordMultilinear F I J
  let g := f.domDomRestrict (fun j => j ≠ i) (fun _ => allColors F J)
  have hg : g = 0 := by
    apply MultilinearMap.ext_of_span_eq_top
      (g := fun (_ : {j : I // j ≠ i}) (x : J) => Finsupp.single x (1 : F))
      (fun _ => (Finsupp.basisSingleOne : Module.Basis J F (J →₀ F)).span_eq)
    intro w
    let w' : I → J := fun j => if h : j = i then Classical.choice ‹Nonempty J› else w ⟨j,h⟩
    have he : g (fun j => Finsupp.single (w j) 1) =
        f (Function.update (fun j => Finsupp.single (w' j) 1) i (allColors F J)) := by
      change f (fun j => if h : j ≠ i then Finsupp.single (w ⟨j,h⟩) 1
        else allColors F J) = _
      apply congrArg f
      funext j
      by_cases hj : j = i
      · subst j; simp [g, MultilinearMap.domDomRestrict_apply]
      · simp [g, MultilinearMap.domDomRestrict_apply, Function.update_of_ne hj, w', hj]
    rw [he]
    change f (Function.update (fun j => Finsupp.single (w' j) 1) i
      (∑ x : J, Finsupp.single x 1)) = 0
    rw [f.map_update_sum]
    have hu (x : J) : Function.update (fun j => Finsupp.single (w' j) (1 : F)) i
        (Finsupp.single x 1) = fun j => Finsupp.single (Function.update w' i x j) 1 := by
      funext j
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
    calc
      _ = ∑ x : J, wordClass F I J (Function.update w' i x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hu x]
        exact freeWordMultilinear_single F I J _
      _ = 0 := wordClass_sum_update w' i
  have he : g (fun j => v j) = f (Function.update v i (allColors F J)) := by
    change f (fun j => if h : j ≠ i then v j else allColors F J) = _
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j; simp [g, MultilinearMap.domDomRestrict_apply]
    · simp [g, MultilinearMap.domDomRestrict_apply, Function.update_of_ne hj, hj]
  rw [← he, hg]
  rfl

/-- The entire one-factor relation span lies in the kernel in every coordinate. -/
theorem freeWordMultilinear_kills_span (v : I → J →₀ F) (i : I) (x : J →₀ F)
    (hx : x ∈ Submodule.span F {allColors F J}) :
    freeWordMultilinear F I J (Function.update v i x) = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [MultilinearMap.map_update_smul, freeWordMultilinear_allColors, smul_zero]

/-- The literal tensor space maps to the presentation by multilinear quotient descent. -/
def colorTensorToWordQuotient : ColorTensor F I J →ₗ[F] WordQuotient F I J :=
  PiTensorProduct.lift (multilinearQuotientLift (Submodule.span F {allColors F J})
    (freeWordMultilinear F I J))

@[simp]
theorem colorTensorToWordQuotient_wordTensor (w : I → J) :
    colorTensorToWordQuotient F I J (wordTensor F I J w) = wordClass F I J w := by
  rw [colorTensorToWordQuotient, wordTensor, PiTensorProduct.lift.tprod]
  exact (multilinearQuotientLift_mkQ _ _ (freeWordMultilinear_kills_span F I J)
    (fun i => Finsupp.single (w i) 1)).trans (freeWordMultilinear_single F I J w)

local instance : AddCommGroup (ColorTensor F I J) := Module.addCommMonoidToAddCommGroup F

theorem colorClass_sum : (∑ j : J, colorClass F J j) = 0 := by
  classical
  rw [show (∑ j : J, colorClass F J j) =
      (Submodule.span F {allColors F J}).mkQ (allColors F J) by
        exact (map_sum (Submodule.span F {allColors F J}).mkQ (fun j => Finsupp.single j (1 : F)) Finset.univ).symm]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Set.mem_singleton _)

theorem wordTensor_sum_update (w : I → J) (i : I) :
    (∑ x : J, wordTensor F I J (Function.update w i x)) = 0 := by
  classical
  have hu (x : J) : (fun j => colorClass F J (Function.update w i x j)) =
      Function.update (fun j => colorClass F J (w j)) i (colorClass F J x) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
  simp_rw [wordTensor, hu]
  rw [← MultilinearMap.map_update_sum, colorClass_sum, MultilinearMap.map_update_zero]

def wordQuotientToColorTensor : WordQuotient F I J →ₗ[F] ColorTensor F I J :=
  wordQuotientLift (wordTensor F I J) (wordTensor_sum_update F I J)

@[simp]
theorem wordQuotientToColorTensor_wordClass (w : I → J) :
    wordQuotientToColorTensor F I J (wordClass F I J w) = wordTensor F I J w :=
  wordQuotientLift_wordClass _ _ _

theorem colorClass_span_eq_top : Submodule.span F (Set.range (colorClass F J)) = ⊤ := by
  classical
  have hbase : Submodule.span F (Set.range (fun j : J => Finsupp.single j (1 : F))) = ⊤ :=
    (Finsupp.basisSingleOne : Module.Basis J F (J →₀ F)).span_eq
  have h := congrArg (Submodule.map (Submodule.span F {allColors F J}).mkQ) hbase
  rw [Submodule.map_span, ← Set.range_comp] at h
  have hr : LinearMap.range (Submodule.span F {allColors F J}).mkQ = ⊤ :=
    LinearMap.range_eq_top.mpr (Submodule.span F {allColors F J}).mkQ_surjective
  change Submodule.span F (Set.range (fun j : J => (Submodule.span F {allColors F J}).mkQ (Finsupp.single j 1))) = ⊤
  simpa only [Function.comp_def, Submodule.map_top, hr] using h

theorem wordTensor_span_eq_top : Submodule.span F (Set.range (wordTensor F I J)) = ⊤ := by
  exact PiTensorProduct.submodule_span_eq_top
    (g := fun (_ : I) (j : J) => colorClass F J j) (fun _ => colorClass_span_eq_top F J)

theorem colorTensorToWordQuotient_leftInverse :
    (colorTensorToWordQuotient F I J).comp (wordQuotientToColorTensor F I J) = LinearMap.id := by
  apply wordQuotient_ext
  intro w
  simp

theorem colorTensorToWordQuotient_rightInverse :
    (wordQuotientToColorTensor F I J).comp (colorTensorToWordQuotient F I J) = LinearMap.id := by
  apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _ (wordTensor_span_eq_top F I J)).mpr
  rintro ⟨_, ⟨w, rfl⟩⟩
  simp

/-- The presentation by coordinate color sums is canonically the literal
tensor product of the one-factor color quotient spaces. -/
def wordQuotientTensorEquiv : WordQuotient F I J ≃ₗ[F] ColorTensor F I J :=
  LinearEquiv.ofLinearMap (wordQuotientToColorTensor F I J) (colorTensorToWordQuotient F I J)
    (colorTensorToWordQuotient_rightInverse F I J) (colorTensorToWordQuotient_leftInverse F I J)

@[simp]
theorem wordQuotientTensorEquiv_wordClass (w : I → J) :
    wordQuotientTensorEquiv F I J (wordClass F I J w) = wordTensor F I J w :=
  wordQuotientToColorTensor_wordClass F I J w

@[simp]
theorem wordQuotientTensorEquiv_symm_wordTensor (w : I → J) :
    (wordQuotientTensorEquiv F I J).symm (wordTensor F I J w) = wordClass F I J w :=
  colorTensorToWordQuotient_wordTensor F I J w


end TensorPresentation
end AsymptoticSierksma
end
end PortWordTensor

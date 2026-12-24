import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskColorTransport
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskGrid
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskGridCellSlant
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskGridFine
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.SingleSupportedPrime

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

/-! ### AffineDiskCritical -/
section PortAffineDiskCritical
noncomputable section
namespace AsymptoticSierksma

/-- Number of moving character planes in the critical cyclic restriction. -/
def affineDiskMovingFactors (a d : ℕ) : ℕ := (d+1)*a

/-- Literal fixed-space dimension, in the cube coordinate order. -/
def affineDiskFixedFactors (a r d : ℕ) : ℕ := (r-(2*a+1))*(d+1)

theorem affineDiskMovingFactors_pos (a d : ℕ) (ha : 0< a) :
    0< affineDiskMovingFactors a d := Nat.mul_pos (by omega) ha

theorem affineDiskFixedFactors_pos (a r d : ℕ) (hr : 2*a+1< r) :
    0< affineDiskFixedFactors a r d := Nat.mul_pos (by omega) (by omega)

theorem affineDisk_moving_dimension (a d : ℕ) :
    ((2*a+1)-1)*(d+1)=2*affineDiskMovingFactors a d := by
  simp [affineDiskMovingFactors]
  ring

theorem affineDisk_critical_dimension (a r d : ℕ) (hr : 2*a+1≤ r) :
    2*affineDiskMovingFactors a d+affineDiskFixedFactors a r d=(r-1)*(d+1) := by
  have h : 2*a+(r-(2*a+1))=r-1 := by omega
  unfold affineDiskMovingFactors affineDiskFixedFactors
  calc
    2*((d+1)*a)+(r-(2*a+1))*(d+1)=(2*a+(r-(2*a+1)))*(d+1) := by ring
    _=(r-1)*(d+1) := by rw [h]

/-- The predecessor parameters expected by the positive-factor mixed cup API
have exactly the critical total degree. -/
theorem affineDisk_mixed_dimension (a r d : ℕ) (ha : 0< a) (hr : 2*a+1< r) :
    (2*(affineDiskMovingFactors a d-1)+2)+(affineDiskFixedFactors a r d-1+1)=
      (r-1)*(d+1) := by
  have hM := affineDiskMovingFactors_pos a d ha
  have hq := affineDiskFixedFactors_pos a r d hr
  have h := affineDisk_critical_dimension a r d (le_of_lt hr)
  omega

/-- The one fixed order of moving chart factors used both by geometry and
by the scalar normalization of the raw carry cup. -/
def affineDiskMovingOrder (a d : ℕ) [Fact (2*a+1).Prime] :
    Fin (affineDiskMovingFactors a d) ≃ Option (Fin d) × CharacterIndex (2*a+1) 1 a :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_congr (cyclicCharacterIndexEquiv (2*a+1) a)]
    simp [affineDiskMovingFactors])).symm

/-- Fixed chart factors use exactly the existing literal fixed-entry order. -/
def affineDiskFixedOrder (a r d : ℕ) :
    Fin (affineDiskFixedFactors a r d) ≃ Option (Fin d) × Fin (r-(2*a+1)) :=
  (affineDiskFixedIndex (2*a+1) r d).symm.trans (Equiv.prodComm _ _)

@[simp] theorem affineDiskFixedOrder_entry (a r d : ℕ) [Fact (2*a+1).Prime]
    (v : Fin (affineDiskFixedFactors a r d) → ℝ) (i : Fin (affineDiskFixedFactors a r d)) :
    (affineDiskFixedCoordinates (2*a+1) r d v).val
      (Sum.inr (affineDiskFixedOrder a r d i).2,(affineDiskFixedOrder a r d i).1)=v i := by
  change v (affineDiskFixedIndex (2*a+1) r d ((affineDiskFixedIndex (2*a+1) r d).symm i))=v i
  exact congrArg v ((affineDiskFixedIndex (2*a+1) r d).apply_symm_apply i)

/-- Exact relative primitive interface in the natural grid dimension. -/
def AffineDiskGridBadPrimitive (r p d M q : ℕ) [Fact p.Prime]
    (x : Fin (2*M+q+1) → Fin d → ℝ) : Prop :=
  ∀t : Fin (2*M+q+1) → ZMod p,
    ∃φ : List (Fin (2*M+1) × ZMod p) → ZMod p,
      (∀σ : OrderedJoinFace (2*M) (2*M-1) (ZMod p),∀g,
        φ (σ.translate g).vertexWord=φ σ.vertexWord) ∧
      ∀σ : OrderedJoinFace (2*M) (2*M) (ZMod p),
        affineDiskBadFace (r:=r) d (affineSimplexMap x) t (2*M) σ →
        carryCupCochain p M σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)

/-- The natural grid-dimensional interface specializes to the exact critical
count. The zero-dimensional disk uses the certified prime theorem; generic
proper-skeleton hypotheses are discharged by the dense perturbation wrapper. -/
theorem affineDisk_count_of_grid_bad_primitives (a r d : ℕ)
    [Fact (2*a+1).Prime] [NeZero r] (ha : 0< a) (hpr : 2*a+1≤ r)
    (hrelative : 2*a+1< r →
      ∀x : Fin (2*affineDiskMovingFactors a d+affineDiskFixedFactors a r d+1)→ Fin d→ℝ,
        (∀w,SuccessfulColoring _ (Fin r) (affineSimplexMap x) w→ ColoringBlocksBounded (d+1) w)→
        (∀z : DeletedJoin _ (Fin r),(∃i,∀c,z.val.val (i,c)=0)→
          geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z≠0)→
        AffineDiskGridBadPrimitive r (2*a+1) d (affineDiskMovingFactors a d)
          (affineDiskFixedFactors a r d) x)
    (x : Fin ((r-1)*(d+1)+1)→ Fin d→ℝ) :
    (2*a+1)^(((2*a+1)-1)*(d+1))≤4^(((2*a+1)-1)*(d+1))*((2*a+1)-1).factorial*
      r.choose (2*a+1)*((r-1)*(d+1)).choose (((2*a+1)-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  apply affineDisk_count_of_generic_bad_primitives r (2*a+1) d (affineDiskMovingFactors a d)
    (by omega) hpr (affineDiskMovingFactors_pos a d ha) (affineDisk_moving_dimension a d)
  intro hr
  have hdim := affineDisk_critical_dimension a r d hpr
  have h := hrelative hr
  unfold AffineDiskGridBadPrimitive at h
  rw [hdim] at h
  exact h

end AsymptoticSierksma
end
end PortAffineDiskCritical

/-! ### AffineDiskCriticalSection -/
section PortAffineDiskCriticalSection
noncomputable section
namespace AsymptoticSierksma

/-- A simultaneous choice of the moving character order, fixed coordinate
order, and fixed space coordinates in the positive successor dimensions. -/
theorem affineDisk_critical_aligned_orders (a r d M Q : ℕ) [Fact (2*a+1).Prime]
    (hM : affineDiskMovingFactors a d = M) (hQ : affineDiskFixedFactors a r d = Q) :
    ∃ (eM : Fin M ≃ Option (Fin d) × CharacterIndex (2*a+1) 1 a)
      (eQ : Fin Q ≃ Option (Fin d) × Fin (r-(2*a+1)))
      (e : (Fin Q → ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod (2*a+1)) (Fin (r-(2*a+1))) (Option (Fin d))),
      ∀ v i,(e v).val (Sum.inr (eQ i).2,(eQ i).1)=v i := by
  subst M Q
  exact ⟨affineDiskMovingOrder a d, affineDiskFixedOrder a r d, affineDiskFixedCoordinates _ _ _,
    affineDiskFixedOrder_entry a r d⟩

/-- Each point of a closed face lies in the reduced representation since
all vertex values do. The same face excludes zero by the shell calculation. -/
theorem affineGridSection_carrier_conditions {L m q r p d : ℕ} [NeZero p]
    {D F : Type*} [Fintype F] [Fintype D] (x : Fin (m+q+1) → D → ℝ)
    (e : (Fin q → ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1) → ZMod p)
    (hface : ∀s∈affineGridBadComplex (r:=r) (d:=d) (affineSimplexMap x) t m (L+4) q,
      0∉convexHull ℝ (affineGridSectionVertex (L:=L) x e t '' (s : Set _))) :
    letI := affineDiskTargetAction (ZMod p) F (Option D)
    letI := affineDiskTargetComm (ZMod p) F (Option D)
    let K := affineBadGridEquivariant (r:=r) (d:=d) (affineSimplexMap x) t m (L+4) q
      (affineGridSectionVertex (L:=L) x e t) (affineGridSectionVertex_equivariant x e t)
    ∀ y∈finiteGeometricCarrier K.geometry,
      y∈affineEuclideanReducedSpace (ZMod p⊕F) (Option D) ∧ y≠0 := by
  intro K y hy
  obtain ⟨⟨s,hs⟩,hc⟩ := Set.mem_iUnion.mp hy
  refine ⟨?_,fun hz => hface s hs (hz ▸ hc)⟩
  apply convexHull_min _ (affineEuclideanReducedSpace (ZMod p⊕F) (Option D)).convex hc
  rintro _ ⟨v,_,rfl⟩
  exact affineGridSectionVertex_reduced x e t v

/-- Critical generic configurations provide a single concrete grid whose
entire closed bad carrier avoids zero for every independent shift. -/
theorem exists_affineDisk_critical_grid {m q p r d : ℕ} [NeZero p] [NeZero r] (hp : p≤ r)
    (x : Fin (m+q+1) → Fin d → ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) (Fin (r-p)) (Option (Fin d)))
    (hbounded : ∀w,SuccessfulColoring _ (Fin r) (affineSimplexMap x) w → ColoringBlocksBounded (d+1) w)
    (hskeleton : ∀z : DeletedJoin _ (Fin r),(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z≠0) :
    letI := affineDiskTargetAction (ZMod p) (Fin (r-p)) (Option (Fin d))
    letI := affineDiskTargetComm (ZMod p) (Fin (r-p)) (Option (Fin d))
    ∃ L : ℕ,0< L ∧ ∀ t : Fin (m+q+1)→ ZMod p,
      let K := affineBadGridEquivariant (r:=r) (d:=d) (affineSimplexMap x) t m (L+4) q
        (affineGridSectionVertex (L:=L) x e t) (affineGridSectionVertex_equivariant x e t)
      ∀y∈finiteGeometricCarrier K.geometry,
        y∈affineEuclideanReducedSpace (ZMod p⊕Fin (r-p)) (Option (Fin d)) ∧ y≠0 := by
  let colors := affineDiskColorEquivFin p r hp
  obtain ⟨L,hL,h⟩ := exists_affineGridSection_zeroFree x hbounded
    (affine_properSkeleton_zeroFree_colorEquiv x colors hskeleton) colors e
  exact ⟨L,hL,fun t => affineGridSection_carrier_conditions x e t (h L le_rfl t)⟩

end AsymptoticSierksma
end
end PortAffineDiskCriticalSection

/-! ### AffineDiskAlignedSides -/
section PortAffineDiskAlignedSides
noncomputable section
open scoped Classical
namespace AsymptoticSierksma

/-- A literal side has an inward fixed coordinate of strictly positive
magnitude, for any aligned fixed-space coordinates and any dimension indexing. -/
theorem affineGridSection_aligned_side {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D] (hL : 0< L)
    (x : Fin (m+q+1)→ D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (iF : Fin q≃Option D×F)
    (halign : ∀z i,(e z).val (Sum.inr (iF i).2,(iF i).1)=z i)
    (t : Fin (m+q+1)→ ZMod p)
    (v : affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q)
    (i : Fin q) (b : Bool) (hside : v∈affineGridSideSet (V:=Fin (m+1)×ZMod p) (L+4) q (i,b)) :
    ∃κ:ℝ,0<κ ∧ affineGridSectionVertex x e t v (Sum.inr (iF i).2,(iF i).1)=
      if b then -κ else κ := by
  let z := gridCubeCoordinates (L+4) q v
  have hs : (z i).val=if b then L+4 else 0 := by
    have h := congrArg Fin.val hside
    cases b <;> simpa [z] using h
  have hz : ¬GridInnerVertex z := by
    intro h
    have hi := h i
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hs <;> omega
  have hLp : (L:ℝ)≠0 := by exact_mod_cast (Nat.ne_zero_of_lt hL)
  have hpoint : gridPoint (gridEvenClamp z) i=if b then 1 else -1 := by
    cases b
    · simp only [Bool.false_eq_true,ite_false] at hs ⊢
      simp [gridPoint,gridEvenClamp,hs]
    · simp only [ite_true] at hs ⊢
      have hclamp : (gridEvenClamp z i).val=L := by
        change min L ((z i).val-2)=L
        omega
      simp only [gridPoint,hclamp]
      field_simp
      norm_num
  have hne : e (gridPoint (gridEvenClamp z))≠0 := by
    intro he
    have he' := congrArg (fun y : affineEuclideanFixedSpace (ZMod p) F (Option D) =>
      y.val (Sum.inr (iF i).2,(iF i).1)) he
    rw [halign] at he'
    cases b <;> simp [hpoint] at he'
  refine ⟨‖e (gridPoint (gridEvenClamp z))‖⁻¹,inv_pos.mpr (norm_pos_iff.mpr hne),?_⟩
  change (if GridInnerVertex z then _ else -(affineGridVertexDirection e z).val)
    (Sum.inr (iF i).2,(iF i).1)=_
  rw [ite_eq_right_iff.mpr (fun h => (hz h).elim)]
  change -(‖e (gridPoint (gridEvenClamp z))‖⁻¹ *
    (e (gridPoint (gridEvenClamp z))).val (Sum.inr (iF i).2,(iF i).1))=_
  rw [halign,hpoint]
  cases b <;> simp

/-- The sign form of the aligned side identity. -/
theorem affineGridSection_aligned_side_sign {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D] (hL : 0< L)
    (x : Fin (m+q+1)→ D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (iF : Fin q≃Option D×F)
    (halign : ∀z i,(e z).val (Sum.inr (iF i).2,(iF i).1)=z i)
    (t : Fin (m+q+1)→ ZMod p)
    (v : affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q)
    (i : Fin q) (b : Bool) (hside : v∈affineGridSideSet (V:=Fin (m+1)×ZMod p) (L+4) q (i,b)) :
    if b then affineGridSectionVertex x e t v (Sum.inr (iF i).2,(iF i).1)<0
      else 0< affineGridSectionVertex x e t v (Sum.inr (iF i).2,(iF i).1) := by
  obtain ⟨κ,hκ,hv⟩ := affineGridSection_aligned_side hL x e iF halign t v i b hside
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hv ⊢ <;> rw [hv] <;> linarith

/-- Strict coordinate-side signs persist on the actual convex hull of every
side face, for arbitrary aligned coordinates. -/
theorem affineGridSection_aligned_side_hull_sign {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D] (hL : 0< L)
    (x : Fin (m+q+1)→ D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (iF : Fin q≃Option D×F)
    (halign : ∀z i,(e z).val (Sum.inr (iF i).2,(iF i).1)=z i)
    (t : Fin (m+q+1)→ ZMod p)
    (s : Set (affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q))
    (i : Fin q) (b : Bool) (hside : s⊆affineGridSideSet (V:=Fin (m+1)×ZMod p) (L+4) q (i,b))
    (y : EuclideanSpace ℝ ((ZMod p⊕F)×Option D))
    (hy : y∈convexHull ℝ (affineGridSectionVertex x e t '' s)) :
    if b then y (Sum.inr (iF i).2,(iF i).1)<0 else 0< y (Sum.inr (iF i).2,(iF i).1) := by
  have hlinear : IsLinearMap ℝ (fun y : EuclideanSpace ℝ ((ZMod p⊕F)×Option D) =>
      y (Sum.inr (iF i).2,(iF i).1)) := ⟨fun _ _=>rfl,fun _ _=>rfl⟩
  cases b
  · apply convexHull_min (t:={y : EuclideanSpace ℝ ((ZMod p⊕F)×Option D) |
        0< y (Sum.inr (iF i).2,(iF i).1)}) ?_ (convex_halfSpace_gt hlinear 0) hy
    rintro _ ⟨v,hv,rfl⟩
    exact affineGridSection_aligned_side_sign hL x e iF halign t v i false (hside hv)
  · apply convexHull_min (t:={y : EuclideanSpace ℝ ((ZMod p⊕F)×Option D) |
        y (Sum.inr (iF i).2,(iF i).1)<0}) ?_ (convex_halfSpace_lt hlinear 0) hy
    rintro _ ⟨v,hv,rfl⟩
    exact affineGridSection_aligned_side_sign hL x e iF halign t v i true (hside hv)

/-- Positive magnitude form for direct use by the fixed sign-chart adapter. -/
theorem affineGridSection_aligned_side_hull {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D] (hL : 0< L)
    (x : Fin (m+q+1)→ D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (iF : Fin q≃Option D×F)
    (halign : ∀z i,(e z).val (Sum.inr (iF i).2,(iF i).1)=z i)
    (t : Fin (m+q+1)→ ZMod p)
    (s : Set (affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q))
    (i : Fin q) (b : Bool) (hside : s⊆affineGridSideSet (V:=Fin (m+1)×ZMod p) (L+4) q (i,b))
    (y : EuclideanSpace ℝ ((ZMod p⊕F)×Option D))
    (hy : y∈convexHull ℝ (affineGridSectionVertex x e t '' s)) :
    ∃κ:ℝ,0<κ ∧ y (Sum.inr (iF i).2,(iF i).1)=if b then -κ else κ := by
  have h := affineGridSection_aligned_side_hull_sign hL x e iF halign t s i b hside y hy
  cases b
  · exact ⟨_,h,rfl⟩
  · exact ⟨-y (Sum.inr (iF i).2,(iF i).1),neg_pos.mpr h,by simp⟩

end AsymptoticSierksma
end
end PortAffineDiskAlignedSides

/-! ### AffineDiskPositiveCritical -/
section PortAffineDiskPositiveCritical
noncomputable section
namespace AsymptoticSierksma

/-- Both positive factor counts can be exposed as successors, with the
moving and fixed geometry using precisely these predecessor parameters. -/
theorem affineDisk_positive_parameters (a r d : ℕ) (ha : 0< a) (hr : 2*a+1< r) :
    ∃n q,affineDiskMovingFactors a d=n+1 ∧ affineDiskFixedFactors a r d=q+1 ∧
      2*(n+1)+(q+1)=(r-1)*(d+1) := by
  have hM := affineDiskMovingFactors_pos a d ha
  have hQ := affineDiskFixedFactors_pos a r d hr
  refine ⟨affineDiskMovingFactors a d-1,affineDiskFixedFactors a r d-1,by omega,by omega,?_⟩
  have h := affineDisk_critical_dimension a r d (le_of_lt hr)
  omega

/-- The final counting wrapper consumes the geometric primitive exactly in
the positive-factor dimensions `2*(n+1)` and `q+1` used by the mixed chart
argument. All critical-dimension transports are discharged here. -/
theorem affineDisk_count_of_positive_grid_primitives (a r d : ℕ)
    [Fact (2*a+1).Prime] [NeZero r] (ha : 0< a) (hpr : 2*a+1≤ r)
    (hrelative : ∀n q,2*a+1< r → affineDiskMovingFactors a d=n+1 →
      affineDiskFixedFactors a r d=q+1 →
      ∀x : Fin (2*(n+1)+(q+1)+1)→ Fin d→ℝ,
        (∀w,SuccessfulColoring _ (Fin r) (affineSimplexMap x) w→ ColoringBlocksBounded (d+1) w)→
        (∀z : DeletedJoin _ (Fin r),(∃i,∀c,z.val.val (i,c)=0)→
          geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z≠0)→
        AffineDiskGridBadPrimitive r (2*a+1) d (n+1) (q+1) x)
    (x : Fin ((r-1)*(d+1)+1)→ Fin d→ℝ) :
    (2*a+1)^(((2*a+1)-1)*(d+1))≤4^(((2*a+1)-1)*(d+1))*((2*a+1)-1).factorial*
      r.choose (2*a+1)*((r-1)*(d+1)).choose (((2*a+1)-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  apply affineDisk_count_of_grid_bad_primitives a r d ha hpr
  intro hr
  obtain ⟨n,q,hM,hQ,_⟩ := affineDisk_positive_parameters a r d ha hr
  have h := hrelative n q hr hM hQ
  rw [←hM,←hQ] at h
  exact h

/-- Conversion from the odd-prime parametrization used by the moving charts
to the literal arbitrary-prime statement in the independent challenge. -/
theorem affine_all_r_of_odd_parameters
    (hbound : ∀a r d,[Fact (2*a+1).Prime] → [NeZero r] → 0< a →2*a+1≤ r →
      ∀x : Fin ((r-1)*(d+1)+1)→ Fin d→ℝ,
      (2*a+1)^(((2*a+1)-1)*(d+1))≤4^(((2*a+1)-1)*(d+1))*((2*a+1)-1).factorial*
        r.choose (2*a+1)*((r-1)*(d+1)).choose (((2*a+1)-1)*(d+1))*
          tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x))
    (r p d : ℕ) [Fact p.Prime] [NeZero r] (hp : 2< p) (hpr : p≤ r)
    (x : Fin ((r-1)*(d+1)+1)→ Fin d→ℝ) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  obtain ⟨a,ha⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have he : p=2*a+1 := by omega
  subst p
  exact hbound a r d (by omega) hpr x

end AsymptoticSierksma
end
end PortAffineDiskPositiveCritical

/-! ### AffineAllR -/
section PortAffineAllR
/-! The finite fixed-direction affine estimate for every number of parts
and every comparison odd prime. All partitions retain the original labels.
The relative primitive used in the count comes from the actual collared
section on a finite grid. -/

noncomputable section
namespace AsymptoticSierksma

/-- On a generic critical configuration the concrete fixed-direction section
constructs a primitive for the winding cup on every shifted bad complex. -/
theorem affineDisk_critical_bad_primitive (a r d n q : ℕ) [Fact (2*a+1).Prime] [NeZero r]
    (ha : 0< a) (hp : 2*a+1< r) (hM : affineDiskMovingFactors a d=n+1)
    (hQ : affineDiskFixedFactors a r d=q+1)
    (x : Fin (2*(n+1)+(q+1)+1)→ Fin d→ℝ)
    (hbound : ∀w,SuccessfulColoring _ (Fin r) (affineSimplexMap x) w → ColoringBlocksBounded (d+1) w)
    (hskel : ∀z:DeletedJoin _ (Fin r),(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z≠0) :
    AffineDiskGridBadPrimitive r (2*a+1) d (n+1) (q+1) x := by
  classical
  let F := Fin (r-(2*a+1))
  let J := Option (Fin d)
  letI := affineDiskTargetAction (ZMod (2*a+1)) F J
  letI := affineDiskTargetComm (ZMod (2*a+1)) F J
  obtain ⟨eM,eQ,e,halign⟩ := affineDisk_critical_aligned_orders a r d _ _ hM hQ
  obtain ⟨L,hL,hgeom⟩ := exists_affineDisk_critical_grid hp.le x e hbound hskel
  intro t
  let P := affineGridSectionVertex (L:=L) x e t
  obtain ⟨φ,hφ,hδ⟩ := grid_bad_primitive_of_geometric_data (R:=r) (d:=d) a F J ha n q (L+4)
    (by omega) (affineSimplexMap x) t eM eQ P (affineGridSectionVertex_equivariant x e t)
    (affineGridSectionVertex_reduced x e t)
    (fun y hy => (hgeom t y hy).2)
    (fun i b v hv => affineGridSection_aligned_side_sign hL x e eQ halign t v i b hv)
  refine ⟨φ,?_,?_⟩
  · intro σ g
    rw [OrderedJoinFace.vertexWord_translate]
    exact hφ g _
  · intro σ hbad
    exact (listCarryCochain_vertexWord (2*a+1) (n+1) σ).symm.trans (hδ σ hbad)

/-- End-to-end finite affine Sierksma estimate for every comparison odd
prime and every critical labeled affine configuration, including repeats. -/
theorem affine_all_r_sierksma (r p d : ℕ) [Fact p.Prime] [NeZero r]
    (hp : 2< p) (hpr : p≤ r) (x : Fin ((r-1)*(d+1)+1) → Fin d → ℝ) :
    p^((p-1)*(d+1)) ≤ 4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  apply affine_all_r_of_odd_parameters _ r p d hp hpr x
  intro a R D _ _ ha hR y
  apply affineDisk_count_of_positive_grid_primitives a R D ha hR _ y
  intro n q hlt hM hQ z hb hs
  exact affineDisk_critical_bad_primitive a R D n q ha hlt hM hQ z hb hs
end AsymptoticSierksma
end
end PortAffineAllR

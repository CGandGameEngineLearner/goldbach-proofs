import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskSpaces
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantRefinement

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

/-! ### AffineDiskRanks -/
section PortAffineDiskRanks
noncomputable section
namespace AsymptoticSierksma

/-- The actual cone on the barycentric subdivision of a boundary complex.
`none` is the apex; the other vertices are nonempty original faces. -/
def rankedBarycentricCone {V : Type*} (K : PreAbstractSimplicialComplex V) :
    AbstractSimplicialComplex (Option (BarycentricVertex K)) where
  faces := {s | s.Nonempty ∧ ∀u v, some u∈s → some v∈s → u.val⊆v.val ∨ v.val⊆u.val}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1,fun t hts ht => ⟨ht,fun u v hu hv => hs.2 u v (hts hu) (hts hv)⟩⟩
  singleton_mem := by
    intro v
    classical
    refine ⟨Finset.singleton_nonempty _,?_⟩
    intro a b ha hb
    have hab : a=b := Option.some.inj ((Finset.mem_singleton.mp ha).trans
      (Finset.mem_singleton.mp hb).symm)
    exact Or.inl (hab ▸ Finset.Subset.refl _)

/-- The manuscript's disk rank: zero at the cone apex and the original
face cardinality at each barycentric boundary vertex. -/
def barycentricConeRank {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : ℕ) (hcard : ∀s∈K,s.card≤q) : Option (BarycentricVertex K) → Fin (q+1)
  | none => ⟨0,by omega⟩
  | some s => ⟨s.val.card,Nat.lt_succ_of_le (hcard s.val s.property)⟩

@[simp] theorem barycentricConeRank_apex {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : ℕ) (hcard : ∀s∈K,s.card≤q) : (barycentricConeRank K q hcard none).val=0 := rfl

@[simp] theorem barycentricConeRank_boundary {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : ℕ) (hcard : ∀s∈K,s.card≤q) (v : BarycentricVertex K) :
    (barycentricConeRank K q hcard (some v)).val=v.val.card := rfl

/-- Distinct vertices of every actual cone face have distinct ranks. -/
theorem barycentricConeRank_injOn {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : ℕ) (hcard : ∀s∈K,s.card≤q)
    (t : Finset (Option (BarycentricVertex K))) (ht : t∈rankedBarycentricCone K) :
    Set.InjOn (barycentricConeRank K q hcard) (t : Set (Option (BarycentricVertex K))) := by
  intro u hu v hv he
  have he' := congrArg Fin.val he
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v =>
      have hp := (K.isRelLowerSet_faces v.property).1.card_pos
      simp only [barycentricConeRank] at he'
      omega
  | some u =>
    cases v with
    | none =>
      have hp := (K.isRelLowerSet_faces u.property).1.card_pos
      simp only [barycentricConeRank] at he'
      omega
    | some v =>
      apply congrArg some
      apply Subtype.ext
      change u.val.card=v.val.card at he'
      rcases ht.2 u v hu hv with h | h
      · exact Finset.eq_of_subset_of_card_le h he'.ge
      · exact (Finset.eq_of_subset_of_card_le h he'.le).symm

/-- The actual coned subdivision has dimension at most the disk dimension. -/
theorem rankedBarycentricCone_card_le {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : ℕ) (hcard : ∀s∈K,s.card≤q)
    (t : Finset (Option (BarycentricVertex K))) (ht : t∈rankedBarycentricCone K) :
    t.card≤q+1 := by
  classical
  have h := Finset.card_image_of_injOn (barycentricConeRank_injOn K q hcard t ht)
  have hle := Finset.card_le_univ (t.image (barycentricConeRank K q hcard))
  rw [h,Fintype.card_fin] at hle
  exact hle

/-- Every top disk face is ordered by its ranks `0,...,q`; this is an
actual enumeration of its original vertices and is compatible with subfaces. -/
theorem rankedBarycentricCone_top_order {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : ℕ) (hcard : ∀s∈K,s.card≤q)
    (t : Finset (Option (BarycentricVertex K))) (ht : t∈rankedBarycentricCone K)
    (hsize : t.card=q+1) :
    ∃ e : Fin (q+1) ≃ t, ∀i,barycentricConeRank K q hcard (e i).val=i := by
  classical
  let f : t → Fin (q+1) := fun v => barycentricConeRank K q hcard v.val
  have hf : Function.Injective f := by
    intro u v h
    exact Subtype.ext (barycentricConeRank_injOn K q hcard t ht u.property v.property h)
  have hc : Fintype.card t=Fintype.card (Fin (q+1)) := by simpa using hsize
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩)
  exact ⟨e.symm,fun i => e.apply_symm_apply i⟩

end AsymptoticSierksma
end
end PortAffineDiskRanks

/-! ### AffineDiskRefinement -/
section PortAffineDiskRefinement
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual closed realization of a finite point complex. -/
def finiteGeometricCarrier (K : FiniteGeometricComplex E) : Set E :=
  ⋃s : {s : Finset K.Vertex //s∈K.complex}, convexHull ℝ (K.point '' (s.val : Set K.Vertex))

theorem finiteGeometricCarrier_compact (K : FiniteGeometricComplex E) :
    IsCompact (finiteGeometricCarrier K) := by
  classical
  exact isCompact_iUnion (fun s => (s.val.finite_toSet.image K.point).isCompact_convexHull ℝ)

theorem faceAverage_mem_hull {V : Type*} (s : Finset V) (hs : s.Nonempty) (x : V→E) :
    faceAverage s x∈convexHull ℝ (x '' (s : Set V)) := by
  have h := s.centerMass_mem_convexHull (w := fun _ => (1:ℝ)) (fun _ _ => by norm_num)
    (by simpa using (show (0:ℝ)<s.card from by exact_mod_cast hs.card_pos))
    (fun i hi => Set.mem_image_of_mem x hi)
  simpa only [faceAverage,Finset.centerMass,Finset.sum_const,smul_eq_mul,one_smul,nsmul_eq_mul,mul_one]
    using h

/-- Every refined closed simplex lies in one original closed simplex.
This is proved for the actual centroid coordinates through every iteration. -/
theorem iterate_closedFace_carrier (K : FiniteGeometricComplex E) :
    ∀r,∀s∈(K.iterate r).complex, ∃t∈K.complex,
      convexHull ℝ ((K.iterate r).point '' (s : Set (K.iterate r).Vertex)) ⊆
        convexHull ℝ (K.point '' (t : Set K.Vertex)) := by
  intro r
  induction r with
  | zero => intro s hs;exact ⟨s,hs,Set.Subset.refl _⟩
  | succ r ih =>
    intro s hs
    obtain ⟨u,hu,hmax⟩ := barycentric_chain_has_max (K.iterate r).complex s hs
    obtain ⟨t,ht,hcarry⟩ := ih u.val u.property
    refine ⟨t,ht,Set.Subset.trans ?_ hcarry⟩
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro z ⟨v,hv,rfl⟩
    exact (convexHull_mono (Set.image_mono (hmax v hv)))
      (faceAverage_mem_hull v.val (((K.iterate r).complex.isRelLowerSet_faces v.property).1)
        (K.iterate r).point)

/-- Radial projection is continuous on any set avoiding the origin. -/
theorem continuousOn_radial {S : Set E} (hzero : ∀z∈S,z≠0) :
    ContinuousOn (NormedSpace.normalize : E→E) S := by
  apply ContinuousOn.smul
  · exact continuous_norm.continuousOn.inv₀ (fun z hz => norm_ne_zero_iff.mpr (hzero z hz))
  · exact continuousOn_id

/-- Actual finite refinements make all active radial boundary vertices close
to the radial direction of every point of their whole closed simplex. -/
theorem exists_iterate_radial_fine (K : FiniteGeometricComplex E)
    (N : ℕ) (D : ℝ) (hD : 0≤D)
    (hcard : ∀s∈K.complex,s.card≤N+1)
    (hmesh : ∀s∈K.complex,Metric.diam (K.point '' (s : Set K.Vertex))≤D)
    (hzero : ∀z∈finiteGeometricCarrier K,z≠0)
    (ε : ℝ) (hε : 0<ε) :
    ∃r,∀s∈(K.iterate r).complex,∀y∈convexHull ℝ
      ((K.iterate r).point '' (s : Set (K.iterate r).Vertex)),∀v∈s,
      dist (NormedSpace.normalize y) (NormedSpace.normalize ((K.iterate r).point v))<ε := by
  have huc := (finiteGeometricCarrier_compact K).uniformContinuousOn_of_continuous
    (continuousOn_radial hzero)
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨r,hr⟩ := K.exists_iterate_mesh_lt N D hD hcard hmesh δ hδ
  refine ⟨r,?_⟩
  intro s hs y hy v hv
  obtain ⟨t,ht,hcarry⟩ := iterate_closedFace_carrier K r s hs
  have hmem (z : E) (hz : z∈convexHull ℝ
      ((K.iterate r).point '' (s : Set (K.iterate r).Vertex))) : z∈finiteGeometricCarrier K :=
    Set.mem_iUnion.mpr ⟨⟨t,ht⟩,hcarry hz⟩
  have hvh := subset_convexHull ℝ ((K.iterate r).point '' (s : Set (K.iterate r).Vertex))
    (Set.mem_image_of_mem (K.iterate r).point hv)
  apply hclose y (hmem y hy) ((K.iterate r).point v) (hmem _ hvh)
  have hdist := Metric.dist_le_diam_of_mem
    (isBounded_convexHull.mpr ((s.finite_toSet.image (K.iterate r).point).isBounded)) hy hvh
  rw [convexHull_diam] at hdist
  exact hdist.trans_lt (hr s hs)

end AsymptoticSierksma
end
end PortAffineDiskRefinement

/-! ### AffineDiskCube -/
section PortAffineDiskCube
noncomputable section
namespace AsymptoticSierksma

/-- Boolean-cube boundary simplices are inclusion chains of corners contained
in one actual coordinate side. The zero-dimensional cube has empty boundary. -/
def cubeBoundaryComplex (q : ℕ) : PreAbstractSimplicialComplex (Finset (Fin q)) where
  faces := {t | t.Nonempty ∧
    (∀u∈t,∀v∈t,u⊆v ∨ v⊆u) ∧
    ((∃i:Fin q,∀v∈t,i∈v) ∨ (∃i:Fin q,∀v∈t,i∉v))}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1,?_⟩
    intro s hst hs
    refine ⟨hs,fun u hu v hv => ht.2.1 u (hst hu) v (hst hv),?_⟩
    rcases ht.2.2 with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Or.inl ⟨i,fun v hv=>hi v (hst hv)⟩
    · exact Or.inr ⟨i,fun v hv=>hi v (hst hv)⟩

/-- The centered cube corners are literal vectors with coordinates ±1. -/
def cubeCorner (q : ℕ) (s : Finset (Fin q)) (i : Fin q) : ℝ :=
  if i∈s then 1 else -1

theorem cubeBoundary_rank_injOn (q : ℕ) (t : Finset (Finset (Fin q)))
    (ht : t∈cubeBoundaryComplex q) : Set.InjOn Finset.card (t : Set (Finset (Fin q))) := by
  intro u hu v hv h
  rcases ht.2.1 u hu v hv with huv | hvu
  · exact Finset.eq_of_subset_of_card_le huv h.ge
  · exact (Finset.eq_of_subset_of_card_le hvu h.le).symm

/-- The boundary triangulation has the correct dimension q−1. -/
theorem cubeBoundary_card_le (q : ℕ) (t : Finset (Finset (Fin q)))
    (ht : t∈cubeBoundaryComplex q) : t.card≤q := by
  classical
  have hinj := cubeBoundary_rank_injOn q t ht
  rcases ht.2.2 with ⟨i,hi⟩ | ⟨i,hi⟩
  · have hsub : t.image Finset.card⊆Finset.Icc 1 q := by
      intro n hn
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨i,hi v hv⟩,by simpa using Finset.card_le_univ v⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at h
    simpa using h
  · have hsub : t.image Finset.card⊆Finset.range q := by
      intro n hn
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
      apply Finset.mem_range.mpr
      have hlt : v.card<(Finset.univ : Finset (Fin q)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,by
          intro h;exact hi v hv (h ▸ Finset.mem_univ i)⟩)
      simpa using hlt
    have h := Finset.card_le_card hsub
    simpa only [Finset.card_image_of_injOn hinj,Finset.card_range] using h

theorem cubeCorner_norm_le (q : ℕ) (s : Finset (Fin q)) : ‖cubeCorner q s‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  simp [cubeCorner]
  split <;> norm_num

/-- Every boundary closed simplex lies in one side of the centered cube. -/
theorem cubeBoundary_hull_side (q : ℕ) (t : Finset (Finset (Fin q)))
    (ht : t∈cubeBoundaryComplex q) :
    ∃i:Fin q,∃a:ℝ,(a=1 ∨ a=-1) ∧
      ∀y∈convexHull ℝ (cubeCorner q '' (t : Set (Finset (Fin q)))),y i=a := by
  classical
  have hconv (i : Fin q) (a : ℝ) : Convex ℝ {y : Fin q→ℝ | y i=a} := by
    intro u hu v hv a' b' ha hb hab
    change a' * u i + b' * v i = a
    rw [hu,hv,←add_mul,hab,one_mul]
  rcases ht.2.2 with ⟨i,hi⟩ | ⟨i,hi⟩
  · refine ⟨i,1,Or.inl rfl,fun y hy => ?_⟩
    apply convexHull_min ?_ (hconv i 1) hy
    rintro _ ⟨v,hv,rfl⟩
    simp [cubeCorner,hi v hv]
  · refine ⟨i,-1,Or.inr rfl,fun y hy => ?_⟩
    apply convexHull_min ?_ (hconv i (-1)) hy
    rintro _ ⟨v,hv,rfl⟩
    simp [cubeCorner,hi v hv]

/-- The finite geometric boundary model with its actual coordinate positions. -/
def cubeBoundaryGeometry (q : ℕ) : FiniteGeometricComplex (Fin q→ℝ) where
  Vertex := Finset (Fin q)
  finiteVertex := inferInstance
  complex := cubeBoundaryComplex q
  point := cubeCorner q

theorem cubeBoundaryGeometry_avoids_zero (q : ℕ) :
    ∀y∈finiteGeometricCarrier (cubeBoundaryGeometry q),y≠0 := by
  intro y hy hzero
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hy
  obtain ⟨i,a,ha,hside⟩ := cubeBoundary_hull_side q t.val t.property
  have h := hside y ht
  rw [hzero] at h
  change 0=a at h
  rcases ha with rfl | rfl <;> norm_num at h

theorem cubeBoundaryGeometry_mesh (q : ℕ) :
    ∀t∈(cubeBoundaryGeometry q).complex,
      Metric.diam ((cubeBoundaryGeometry q).point '' (t : Set _))≤2 := by
  intro t ht
  apply Metric.diam_le_of_forall_dist_le (by norm_num)
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
  have h := dist_le_norm_add_norm (cubeCorner q v) (cubeCorner q w)
  exact h.trans (by linarith [cubeCorner_norm_le q v,cubeCorner_norm_le q w])

/-- A concrete finite radial boundary mesh at every positive precision.
Every active vertex is close to every direction in the whole closed simplex. -/
theorem exists_cubeBoundary_radial_fine (q : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃r,∀s∈((cubeBoundaryGeometry q).iterate r).complex,∀y∈convexHull ℝ
      (((cubeBoundaryGeometry q).iterate r).point ''
        (s : Set ((cubeBoundaryGeometry q).iterate r).Vertex)),∀v∈s,
      dist (NormedSpace.normalize y)
        (NormedSpace.normalize (((cubeBoundaryGeometry q).iterate r).point v))<ε :=
  exists_iterate_radial_fine (cubeBoundaryGeometry q) q 2 (by norm_num)
    (fun s hs => (cubeBoundary_card_le q s hs).trans (by omega))
    (cubeBoundaryGeometry_mesh q) (cubeBoundaryGeometry_avoids_zero q) ε hε

end AsymptoticSierksma
end
end PortAffineDiskCube

/-! ### AffineDiskDimensions -/
section PortAffineDiskDimensions
/-! Explicit moving/fixed decomposition and dimensions of the reduced affine target. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Sum the color coordinates in each block. -/
def affineColorSum (C J : Type*) [Fintype C] : (C→J→ℝ)→ₗ[ℝ](J→ℝ) where
  toFun v j := ∑c,v c j
  map_add' := by intro v w;funext j;simp [Finset.sum_add_distrib]
  map_smul' := by intro a v;funext j;simp [← Finset.mul_sum]

/-- Reduced arrays of colors, before the Euclidean coordinate identification. -/
abbrev affineReducedSpace (C J : Type*) [Fintype C] := (affineColorSum C J).ker

@[simp] theorem mem_affineReducedSpace {C J : Type*} [Fintype C] (v:C→J→ℝ) :
    v∈affineReducedSpace C J ↔ ∀j,∑c,v c j=0 := by
  simp [affineReducedSpace,LinearMap.mem_ker,affineColorSum,funext_iff]

theorem affineColorSum_surjective (C J : Type*) [Fintype C] [Nonempty C] :
    Function.Surjective (affineColorSum C J) := by
  classical
  let c₀:C := Classical.choice inferInstance
  intro v
  refine ⟨Pi.single c₀ v,?_⟩
  ext j
  simp [affineColorSum,Pi.single_apply,ite_apply]

theorem finrank_affineReducedSpace (C J : Type*) [Fintype C] [Fintype J] [Nonempty C] :
    Module.finrank ℝ (affineReducedSpace C J)=(Fintype.card C-1)*Fintype.card J := by
  have h := (affineColorSum C J).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (affineColorSum_surjective C J),finrank_top] at h
  simp only [Module.finrank_pi,Module.finrank_pi_fintype,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at h
  rw [Nat.sub_mul,Nat.one_mul]
  exact Nat.eq_sub_of_add_eq (by simpa [add_comm] using h)

/-- Mean of the moving color coordinates. -/
def affineMovingMean (C F J : Type*) [Fintype C] (v:(C⊕F)→J→ℝ) (j:J) : ℝ :=
  (∑c,v (Sum.inl c) j)/(Fintype.card C:ℝ)

/-- Subtract the moving mean and retain the fixed coordinates. -/
def affineReducedSplit (C F J : Type*) [Fintype C] [Fintype F] [Nonempty C] :
    affineReducedSpace (C⊕F) J ≃ₗ[ℝ] (affineReducedSpace C J) × (F→J→ℝ) := by
  classical
  have hc : (Fintype.card C:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  refine {
    toFun := fun v=>
      (⟨fun c j=>v.val (Sum.inl c) j-affineMovingMean C F J v.val j,?_⟩,
        fun f j=>v.val (Sum.inr f) j)
    invFun := fun v=>⟨Sum.elim
      (fun c j=>v.1.val c j-(∑f,v.2 f j)/(Fintype.card C:ℝ)) v.2,?_⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
    map_smul' := ?_ }
  · apply (mem_affineReducedSpace _).mpr
    intro j
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,affineMovingMean]
    rw [mul_div_cancel₀ _ hc,sub_self]
  · intro v w
    apply Prod.ext
    · apply Subtype.ext
      funext c j
      simp only [Prod.fst_add,Submodule.coe_add,Pi.add_apply,affineMovingMean,Finset.sum_add_distrib]
      ring
    · rfl
  · intro a v
    apply Prod.ext
    · apply Subtype.ext
      funext c j
      simp only [Prod.smul_fst,RingHom.id_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,affineMovingMean,← Finset.mul_sum]
      ring
    · rfl

  · apply (mem_affineReducedSpace _).mpr
    intro j
    have hv := (mem_affineReducedSpace _).mp v.1.property j
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hv]
    rw [mul_div_cancel₀ _ hc]
    ring
  · intro v
    apply Subtype.ext
    funext c j
    have hv := (mem_affineReducedSpace _).mp v.property j
    simp only [Fintype.sum_sum_type] at hv
    cases c with
    | inl c =>
      simp only [Sum.elim_inl,affineMovingMean]
      rw [sub_sub,← add_div,hv,zero_div,sub_zero]
    | inr f => rfl
  · intro v
    apply Prod.ext
    · apply Subtype.ext
      funext c j
      have hv := (mem_affineReducedSpace _).mp v.1.property j
      simp only [Sum.elim_inl,affineMovingMean,Finset.sum_sub_distrib,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hv]
      rw [mul_div_cancel₀ _ hc]
      ring
    · rfl

/-- Fixed Euclidean arrays are freely parameterized by their fixed-color entries. -/
def affineEuclideanFixedEquiv (C F J : Type*) [Fintype C] [Fintype F] [Fintype J]
    [Nonempty C] : affineEuclideanFixedSpace C F J ≃ₗ[ℝ] (F→J→ℝ) := by
  classical
  have hc : (Fintype.card C:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  refine {
    toFun := fun v f j=>v.val (Sum.inr f,j)
    invFun := fun h=>⟨WithLp.toLp 2 (fun cj=>(Sum.elim
      (fun (_:C)=>-(∑f,h f cj.2)/(Fintype.card C:ℝ)) (fun f=>h f cj.2)) cj.1),?_⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
    map_smul' := ?_ }
  · intro v w
    rfl
  · intro a v
    rfl
  · constructor
    · intro j
      change (∑c:C⊕F,Sum.elim (fun _ : C=>-(∑f,h f j)/(Fintype.card C:ℝ))
        (fun f=>h f j) c)=0
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hc]
      ring
    · intro a b j
      rfl
  · intro v
    apply Subtype.ext
    ext ⟨c,j⟩
    cases c with
    | inr f => rfl
    | inl c =>
      change -(∑f,v.val (Sum.inr f,j))/(Fintype.card C:ℝ)=v.val (Sum.inl c,j)
      have hv := v.property.1 j
      rw [Fintype.sum_sum_type] at hv
      have hs : (∑a:C,v.val (Sum.inl a,j))=(Fintype.card C:ℝ)*v.val (Sum.inl c,j) := by
        calc
          _ = ∑a:C,v.val (Sum.inl c,j) := Finset.sum_congr rfl (fun a _=>v.property.2 a c j)
          _ = _ := by simp
      rw [hs] at hv
      apply (div_eq_iff hc).mpr
      linarith
  · intro h
    rfl

theorem finrank_affineEuclideanFixedSpace (C F J : Type*)
    [Fintype C] [Fintype F] [Fintype J] [Nonempty C] :
    Module.finrank ℝ (affineEuclideanFixedSpace C F J)=Fintype.card F*Fintype.card J := by
  rw [(affineEuclideanFixedEquiv C F J).finrank_eq]
  simp [Module.finrank_pi_fintype,Module.finrank_pi]

/-- Flattening the displayed color/block indices identifies the actual
Euclidean reduced subspace with the raw zero-sum coordinate kernel. -/
def affineEuclideanReducedEquiv (C J : Type*) [Fintype C] [Fintype J] :
    affineEuclideanReducedSpace C J ≃ₗ[ℝ] affineReducedSpace C J where
  toFun v := ⟨fun c j=>v.val (c,j),(mem_affineReducedSpace _).mpr v.property⟩
  invFun v := ⟨WithLp.toLp 2 (fun cj=>v.val cj.1 cj.2),(mem_affineReducedSpace _).mp v.property⟩
  left_inv v := by apply Subtype.ext;ext; rfl
  right_inv v := rfl
  map_add' v w := rfl
  map_smul' a v := rfl

theorem finrank_affineEuclideanReducedSpace (C J : Type*)
    [Fintype C] [Fintype J] [Nonempty C] :
    Module.finrank ℝ (affineEuclideanReducedSpace C J)=(Fintype.card C-1)*Fintype.card J := by
  rw [(affineEuclideanReducedEquiv C J).finrank_eq]
  exact finrank_affineReducedSpace C J

@[simp] theorem affineReducedSplit_moving_apply (C F J : Type*)
    [Fintype C] [Fintype F] [Nonempty C] (v:affineReducedSpace (C⊕F) J) (c:C) (j:J) :
    ((affineReducedSplit C F J v).1: C→J→ℝ) c j=
      v.val (Sum.inl c) j-affineMovingMean C F J v.val j := rfl

@[simp] theorem affineReducedSplit_fixed_apply (C F J : Type*)
    [Fintype C] [Fintype F] [Nonempty C] (v:affineReducedSpace (C⊕F) J) (f:F) (j:J) :
    (affineReducedSplit C F J v).2 f j=v.val (Sum.inr f) j := rfl

/-- Explicit decomposition of the actual Euclidean reduced target into its
moving reduced-regular block and fixed block. -/
def affineEuclideanSplit (C F J : Type*) [Fintype C] [Fintype F] [Fintype J]
    [Nonempty C] : affineEuclideanReducedSpace (C⊕F) J ≃ₗ[ℝ]
      (affineEuclideanReducedSpace C J) × (affineEuclideanFixedSpace C F J) :=
  (affineEuclideanReducedEquiv (C⊕F) J).trans
    ((affineReducedSplit C F J).trans
      ((affineEuclideanReducedEquiv C J).symm.prodCongr
        (affineEuclideanFixedEquiv C F J).symm))

/-- Moving dimension for p cyclic colors, repeated in d+1 coordinate blocks. -/
theorem finrank_affineDiskMoving (p d : ℕ) [NeZero p] :
    Module.finrank ℝ (affineEuclideanReducedSpace (ZMod p) (Option (Fin d)))=
      (p-1)*(d+1) := by
  rw [finrank_affineEuclideanReducedSpace]
  simp [ZMod.card]

/-- Fixed dimension for the r−p fixed colors, repeated in d+1 blocks. -/
theorem finrank_affineDiskFixed (p r d : ℕ) [NeZero p] :
    Module.finrank ℝ (affineEuclideanFixedSpace (ZMod p) (Fin (r-p)) (Option (Fin d)))=
      (r-p)*(d+1) := by
  rw [finrank_affineEuclideanFixedSpace]
  simp

/-- The full target has exactly the critical affine dimension. -/
theorem finrank_affineDiskTotal (p r d : ℕ) [NeZero p] (hpr:p≤r) :
    Module.finrank ℝ (affineEuclideanReducedSpace (ZMod p⊕Fin (r-p)) (Option (Fin d)))=
      (r-1)*(d+1) := by
  rw [finrank_affineEuclideanReducedSpace]
  simp only [Fintype.card_sum,Fintype.card_fin,ZMod.card,Fintype.card_option]
  rw [Nat.add_sub_of_le hpr]

/-- The fixed dimension is n−m, including the point-disk case r=p. -/
theorem finrank_affineDiskFixed_eq_difference (p r d : ℕ) [NeZero p] (hpr:p≤r) :
    Module.finrank ℝ (affineEuclideanFixedSpace (ZMod p) (Fin (r-p)) (Option (Fin d)))=
      (r-1)*(d+1)-(p-1)*(d+1) := by
  rw [finrank_affineDiskFixed]
  have hp := NeZero.pos p
  have he : r-1=(p-1)+(r-p) := by omega
  rw [he,Nat.add_mul,Nat.add_sub_cancel_left]

end AsymptoticSierksma
end
end PortAffineDiskDimensions

/-! ### AffineDiskFixedGeometry -/
section PortAffineDiskFixedGeometry
noncomputable section
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same concrete cube boundary placed in any linearly identified fixed space. -/
def embeddedCubeBoundaryGeometry {q : ℕ} (e : (Fin q→ℝ) ≃ₗ[ℝ] E) :
    FiniteGeometricComplex E where
  Vertex := Finset (Fin q)
  finiteVertex := inferInstance
  complex := cubeBoundaryComplex q
  point := fun v => e (cubeCorner q v)

/-- Linear embedding sends the entire closed boundary realization to its actual image. -/
theorem embeddedCubeBoundary_carrier {q : ℕ} (e : (Fin q→ℝ) ≃ₗ[ℝ] E) :
    finiteGeometricCarrier (embeddedCubeBoundaryGeometry e) =
      e '' finiteGeometricCarrier (cubeBoundaryGeometry q) := by
  change (⋃t : {t : Finset (Finset (Fin q)) //t∈cubeBoundaryComplex q},
    convexHull ℝ ((fun v=>e (cubeCorner q v)) '' (t.val : Set (Finset (Fin q))))) =
      e.toLinearMap '' (⋃t : {t : Finset (Finset (Fin q)) //t∈cubeBoundaryComplex q},
        convexHull ℝ (cubeCorner q '' (t.val : Set (Finset (Fin q)))))
  rw [Set.image_iUnion]
  congr 1
  funext t
  rw [e.toLinearMap.image_convexHull,Set.image_image]
  rfl

theorem embeddedCubeBoundary_avoids_zero {q : ℕ} (e : (Fin q→ℝ) ≃ₗ[ℝ] E) :
    ∀y∈finiteGeometricCarrier (embeddedCubeBoundaryGeometry e),y≠0 := by
  intro y hy
  rw [embeddedCubeBoundary_carrier] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact fun h => cubeBoundaryGeometry_avoids_zero q z hz (e.injective (by simpa using h))

/-- A genuine finite centroid mesh in the actual Euclidean fixed subspace,
measured after radial normalization in that subspace's inherited norm. -/
theorem exists_embeddedCubeBoundary_radial_fine {q : ℕ}
    (e : (Fin q→ℝ) ≃ₗ[ℝ] E) (ε : ℝ) (hε : 0<ε) :
    ∃r,∀s∈((embeddedCubeBoundaryGeometry e).iterate r).complex,∀y∈convexHull ℝ
      (((embeddedCubeBoundaryGeometry e).iterate r).point ''
        (s : Set ((embeddedCubeBoundaryGeometry e).iterate r).Vertex)),∀v∈s,
      dist (NormedSpace.normalize y)
        (NormedSpace.normalize (((embeddedCubeBoundaryGeometry e).iterate r).point v))<ε := by
  let K := embeddedCubeBoundaryGeometry e
  let D := Metric.diam (Set.range K.point)
  apply exists_iterate_radial_fine K q D Metric.diam_nonneg
    (fun s hs => (cubeBoundary_card_le q s hs).trans (by omega))
  · intro s hs
    exact Metric.diam_mono (Set.image_subset_range _ _) (Set.finite_range K.point).isBounded
  · exact embeddedCubeBoundary_avoids_zero e
  · exact hε

/-- The cube coordinates enumerate actual fixed-color/block entries. -/
def affineDiskFixedIndex (p r d : ℕ) :
    (Fin (r-p) × Option (Fin d)) ≃ Fin ((r-p)*(d+1)) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Reindex ordinary cube coordinates as literal fixed-color entries. -/
def affineDiskFixedEntryCoordinates (p r d : ℕ) :
    (Fin ((r-p)*(d+1)) → ℝ) ≃ₗ[ℝ] (Fin (r-p) → Option (Fin d) → ℝ) where
  toFun h f j := h (affineDiskFixedIndex p r d (f,j))
  invFun h i := h ((affineDiskFixedIndex p r d).symm i).1
    ((affineDiskFixedIndex p r d).symm i).2
  left_inv h := by funext i; simp
  right_inv h := by funext f j; simp
  map_add' h g := rfl
  map_smul' a h := rfl

/-- Coordinates on the actual fixed subspace, aligned with its fixed-color
entries. This alignment makes cube-side labels agree with inward sign charts. -/
def affineDiskFixedCoordinates (p r d : ℕ) [NeZero p] :
    (Fin ((r-p)*(d+1))→ℝ) ≃ₗ[ℝ]
      affineEuclideanFixedSpace (ZMod p) (Fin (r-p)) (Option (Fin d)) :=
  (affineDiskFixedEntryCoordinates p r d).trans
    (affineEuclideanFixedEquiv (ZMod p) (Fin (r-p)) (Option (Fin d))).symm

@[simp] theorem affineDiskFixedCoordinates_entry (p r d : ℕ) [NeZero p]
    (x : Fin ((r-p)*(d+1)) → ℝ) (f : Fin (r-p)) (j : Option (Fin d)) :
    (affineDiskFixedCoordinates p r d x).val (Sum.inr f,j) =
      x (affineDiskFixedIndex p r d (f,j)) := rfl

/-- The finite cube boundary used in the actual affine fixed space. -/
def affineDiskFixedBoundary (p r d : ℕ) [NeZero p] :=
  embeddedCubeBoundaryGeometry (affineDiskFixedCoordinates p r d)

theorem exists_affineDiskFixedBoundary_radial_fine (p r d : ℕ) [NeZero p]
    (ε : ℝ) (hε : 0<ε) :
    ∃a,∀s∈((affineDiskFixedBoundary p r d).iterate a).complex,∀y∈convexHull ℝ
      (((affineDiskFixedBoundary p r d).iterate a).point ''
        (s : Set ((affineDiskFixedBoundary p r d).iterate a).Vertex)),∀v∈s,
      dist (NormedSpace.normalize y)
        (NormedSpace.normalize (((affineDiskFixedBoundary p r d).iterate a).point v))<ε :=
  exists_embeddedCubeBoundary_radial_fine (affineDiskFixedCoordinates p r d) ε hε

end AsymptoticSierksma
end
end PortAffineDiskFixedGeometry

/-! ### AffineDiskGrid -/
section PortAffineDiskGrid
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The even endpoint of an actual adjacent grid edge. -/
def gridEvenEndpoint {L : ℕ} (a : Fin L) : Fin (L+1) :=
  ⟨if a.val % 2=0 then a.val else a.val+1,by split <;> omega⟩

/-- The odd endpoint of that same edge. -/
def gridOddEndpoint {L : ℕ} (a : Fin L) : Fin (L+1) :=
  ⟨if a.val % 2=0 then a.val+1 else a.val,by split <;> omega⟩

@[simp] theorem gridEvenEndpoint_parity {L : ℕ} (a : Fin L) :
    (gridEvenEndpoint a).val % 2=0 := by
  simp only [gridEvenEndpoint]
  split <;> omega

@[simp] theorem gridOddEndpoint_parity {L : ℕ} (a : Fin L) :
    (gridOddEndpoint a).val % 2=1 := by
  simp only [gridOddEndpoint]
  split <;> omega

theorem gridEndpoint_bounds {L : ℕ} (a : Fin L) :
    a.val≤(gridEvenEndpoint a).val ∧ (gridEvenEndpoint a).val≤a.val+1 ∧
    a.val≤(gridOddEndpoint a).val ∧ (gridOddEndpoint a).val≤a.val+1 := by
  simp only [gridEvenEndpoint,gridOddEndpoint]
  split <;> omega

/-- A corner of one fine cube; membership chooses the odd endpoint. -/
def gridCorner {L q : ℕ} (a : Fin q→Fin L) (s : Finset (Fin q)) :
    Fin q→Fin (L+1) := fun i => if i∈s then gridOddEndpoint (a i) else gridEvenEndpoint (a i)

/-- A single rank on the whole grid, independent of the incident fine cube. -/
def gridRank {L q : ℕ} (v : Fin q→Fin (L+1)) : ℕ := ∑i,(v i).val % 2

theorem gridRank_le {L q : ℕ} (v : Fin q→Fin (L+1)) : gridRank v≤q := by
  calc
    _ ≤ ∑_i:Fin q,1 := Finset.sum_le_sum (fun i _=>by omega)
    _ = q := by simp

@[simp] theorem gridCorner_rank {L q : ℕ} (a : Fin q→Fin L) (s : Finset (Fin q)) :
    gridRank (gridCorner a s)=s.card := by
  classical
  have h (i : Fin q) : (gridCorner a s i).val % 2 = if i∈s then 1 else 0 := by
    by_cases hi : i∈s <;> simp [gridCorner,hi]
  simp only [gridRank,h]
  simp

/-- The initial segment of a coordinate permutation. -/
def gridPathSubset {q : ℕ} (σ : Equiv.Perm (Fin q)) (t : Fin (q+1)) : Finset (Fin q) :=
  Finset.univ.filter (fun i => (σ.symm i).val<t.val)

@[simp] theorem gridPathSubset_card {q : ℕ} (σ : Equiv.Perm (Fin q)) (t : Fin (q+1)) :
    (gridPathSubset σ t).card=t.val := by
  classical
  have h := Fintype.card_congr (σ.symm.subtypeEquiv (fun i => Iff.rfl) :
    {i:Fin q //(σ.symm i).val<t.val} ≃ {i:Fin q //i.val<t.val})
  rw [Fintype.card_subtype,Fintype.card_subtype] at h
  change (gridPathSubset σ t).card=_ at h
  rw [h]
  have he : {i:Fin q //i.val<t.val} ≃ Fin t.val := {
    toFun := fun i=>⟨i.val.val,i.property⟩
    invFun := fun i=>⟨⟨i.val,by omega⟩,i.isLt⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  simpa only [Fintype.card_subtype,Fintype.card_fin] using Fintype.card_congr he

/-- Actual staircase vertices in a fine grid cube, with alternating edge directions. -/
def gridPathVertex {L q : ℕ} (a : Fin q→Fin L) (σ : Equiv.Perm (Fin q))
    (t : Fin (q+1)) : Fin q→Fin (L+1) := gridCorner a (gridPathSubset σ t)

@[simp] theorem gridPathVertex_rank {L q : ℕ} (a : Fin q→Fin L)
    (σ : Equiv.Perm (Fin q)) (t : Fin (q+1)) : gridRank (gridPathVertex a σ t)=t.val := by
  simp [gridPathVertex]

theorem gridPathVertex_injective {L q : ℕ} (a : Fin q→Fin L)
    (σ : Equiv.Perm (Fin q)) : Function.Injective (gridPathVertex a σ) := by
  intro s t h
  apply Fin.ext
  simpa only [gridPathVertex_rank] using congrArg gridRank h

/-- Centered physical coordinates of the whole fine grid. -/
def gridPoint {L q : ℕ} (v : Fin q→Fin (L+1)) (i : Fin q) : ℝ :=
  2*(v i).val/L-1

theorem gridPoint_coordinate_bounds {L q : ℕ} (hL : 0<L)
    (v : Fin q→Fin (L+1)) (i : Fin q) : -1≤gridPoint v i ∧ gridPoint v i≤1 := by
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  have hv0 : (0:ℝ)≤(v i).val := Nat.cast_nonneg _
  have hvL : ((v i).val:ℝ)≤L := by exact_mod_cast (Nat.le_of_lt_succ (v i).isLt)
  unfold gridPoint
  constructor
  · linarith [div_nonneg (by positivity : (0:ℝ)≤2*(v i).val) hLp.le]
  · have h := (div_le_iff₀ hLp).mpr (show (2:ℝ)*(v i).val≤2*L by linarith)
    linarith

/-- Fine-cube vertices are at most one mesh step apart in every coordinate. -/
theorem gridCorner_coordinate_dist {L q : ℕ} (hL : 0<L) (a : Fin q→Fin L)
    (s t : Finset (Fin q)) (i : Fin q) :
    dist (gridPoint (gridCorner a s) i) (gridPoint (gridCorner a t) i)≤2/L := by
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  have hs : (a i).val≤(gridCorner a s i).val ∧ (gridCorner a s i).val≤(a i).val+1 := by
    unfold gridCorner
    split
    · exact ⟨(gridEndpoint_bounds (a i)).2.2.1,(gridEndpoint_bounds (a i)).2.2.2⟩
    · exact ⟨(gridEndpoint_bounds (a i)).1,(gridEndpoint_bounds (a i)).2.1⟩
  have ht : (a i).val≤(gridCorner a t i).val ∧ (gridCorner a t i).val≤(a i).val+1 := by
    unfold gridCorner
    split
    · exact ⟨(gridEndpoint_bounds (a i)).2.2.1,(gridEndpoint_bounds (a i)).2.2.2⟩
    · exact ⟨(gridEndpoint_bounds (a i)).1,(gridEndpoint_bounds (a i)).2.1⟩
  have hst : ((gridCorner a s i).val:ℝ)≤(gridCorner a t i).val+1 := by
    exact_mod_cast (show (gridCorner a s i).val≤(gridCorner a t i).val+1 by omega)
  have hts : ((gridCorner a t i).val:ℝ)≤(gridCorner a s i).val+1 := by
    exact_mod_cast (show (gridCorner a t i).val≤(gridCorner a s i).val+1 by omega)
  have habs : |((gridCorner a s i).val:ℝ)-(gridCorner a t i).val|≤1 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  rw [Real.dist_eq,show gridPoint (gridCorner a s) i-gridPoint (gridCorner a t) i =
    (2/(L:ℝ))*((gridCorner a s i).val-(gridCorner a t i).val) by unfold gridPoint;ring,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤2/(L:ℝ))]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left habs (by positivity : (0:ℝ)≤2/(L:ℝ))

end AsymptoticSierksma
end
end PortAffineDiskGrid

import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskGrid
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskSpaces
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineMixedNaturality
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantRefinement
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantStarApproximation
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.WordTensor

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

/-! ### EquivariantSimplexStarCovers -/
section PortEquivariantSimplexStarCovers
noncomputable section
namespace AsymptoticSierksma
variable (I C D : Type*) [Fintype I] [Fintype C] [Fintype D]
  [AddCommGroup C] [Nonempty I] [Nontrivial C]

/-- The actual equivariant centroid sequence is subordinate to any open
cover, simultaneously on all discrete stars of each simplex. -/
theorem exists_zeroFree_equivariant_refinement_simplexStars {J : Type*}
    (f : RealSimplex I → D → ℝ)
    (U : J → Set {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (hopen : ∀ j, IsOpen (U j)) (hcover : (⋃j,U j)=Set.univ) :
    ∃ r, ∀ s∈((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex,
      ∃ j, ∀ v∈s, discreteVertexStar
        ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex
        (zeroFreeEquivariantVertex I C D f r) v ⊆ U j := by
  obtain ⟨ε,hε,hsmall⟩ := CompactSpace.lebesgue_number_lemma U hopen hcover
  obtain ⟨r,hr⟩ := exists_zeroFree_refinement_mesh_lt I C D f (ε/4) (by positivity)
  let K := (zeroFreeEquivariantComplex I C D f).iterate r
  let x := zeroFreeEquivariantVertex I C D f r
  have hKr : K.geometry = (zeroFreeGeometricComplex I C D f).iterate r :=
    EquivariantGeometricComplex.iterate_geometry _ r
  have hmesh0 : ∀ s∈K.geometry.complex,
      Metric.diam (K.geometry.point '' (s : Set K.geometry.Vertex)) < ε/4 := by
    rw [hKr]
    exact hr
  have hx : ∀ v, (x v).val.val.val = K.geometry.point v :=
    zeroFreeEquivariantVertex_coordinates I C D f r
  have hmesh : ∀ s∈K.geometry.complex,Metric.diam (x '' (s : Set K.geometry.Vertex)) ≤ ε/4 := by
    intro s hs
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    change dist (x v).val.val.val (x w).val.val.val ≤ ε/4
    rw [hx,hx]
    exact (Metric.dist_le_diam_of_mem ((s.finite_toSet.image K.geometry.point).isBounded)
      ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩).trans (hmesh0 s hs).le
  refine ⟨r,?_⟩
  intro s hs
  have hd : Metric.diam (simplexVertexStar K.geometry.complex x s)≤ε := by
    convert simplexVertexStar_diam_le K.geometry.complex x (ε/4) (by positivity) hmesh s hs using 1
    ring
  obtain ⟨j,hj⟩ := hsmall _ (simplexVertexStar_nonempty K.geometry.complex x s hs) hd
  exact ⟨j,fun v hv z hz => hj (Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,hz⟩⟩)⟩

end AsymptoticSierksma
end
end PortEquivariantSimplexStarCovers

/-! ### GeometricChartSelectors -/
section PortGeometricChartSelectors
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable (I C D : Type*) [Fintype I] [Fintype C] [Fintype D]
  [AddCommGroup C] [Nonempty I] [Nontrivial C]

/-- The actual discrete star carrier at a genuine equivariant refinement stage. -/
def zeroFreeStageCarrier (f : RealSimplex I → D → ℝ) (r : ℕ) :=
  discreteVertexStar ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex
    (zeroFreeEquivariantVertex I C D f r)

/-- The invariant chart subcomplex on the unchanged refined vertex type. -/
def zeroFreeChartComplex {J T : Type*} (f : RealSimplex I → D → ℝ)
    (U : J → T → Set {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (r : ℕ) (j : J) :=
  coverSubcomplex ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex
    (zeroFreeStageCarrier I C D f r) U j

/-- A combined finite target-star cover yields actual invariant chart
subcomplexes covering every refined simplex, with equivariant simplicial maps
into the specified finite targets. No chart is assumed nonempty. -/
theorem exists_zeroFree_chart_simplicial_cover {J T : Type*}
    [Nonempty T] [DecidableEq T]
    (f : RealSimplex I → D → ℝ)
    (actions : J → MulAction (Multiplicative C) T)
    (U : J → T → Set {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (hopen : ∀ j t, IsOpen (U j t))
    (hcover : (⋃jt : J × T,U jt.1 jt.2)=Set.univ)
    (hUtransport : ∀ j (g : Multiplicative C) t z,z∈U j t →
      g • z∈U j ((actions j).smul g t))
    (N : J → PreAbstractSimplicialComplex T)
    (hnerve : ∀ j (s : Finset T),s.Nonempty → ∀ z,
      (∀ t∈s,z∈U j t) → s∈N j) :
    ∃ r, ∃ a : J → ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.Vertex → T,
      (∀ s∈((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex,
        ∃ j,s∈zeroFreeChartComplex I C D f U r j) ∧
      (∀ j (g : Multiplicative C) s,s∈zeroFreeChartComplex I C D f U r j →
        s.image (g • ·)∈zeroFreeChartComplex I C D f U r j) ∧
      (∀ j (g : Multiplicative C) v,a j (g • v)=(actions j).smul g (a j v)) ∧
      ∀ j s,s∈zeroFreeChartComplex I C D f U r j → s.image (a j)∈N j := by
  classical
  obtain ⟨r,hr⟩ := exists_zeroFree_equivariant_refinement_simplexStars I C D f
    (fun jt : J × T => U jt.1 jt.2) (fun jt => hopen jt.1 jt.2) hcover
  let K := (zeroFreeEquivariantComplex I C D f).iterate r
  let x := zeroFreeEquivariantVertex I C D f r
  let carrier := zeroFreeStageCarrier I C D f r
  have htransport : ∀ j (g : Multiplicative C) v t,carrier v⊆U j t →
      carrier (g • v)⊆U j ((actions j).smul g t) := by
    intro j g v t hv z hz
    have hz' := discreteVertexStar_smul K.geometry.complex x K.face_stable
      (zeroFreeEquivariantVertex_smul I C D f r) g⁻¹ (g • v) z hz
    rw [inv_smul_smul] at hz'
    have h := hUtransport j g t (g⁻¹ • z) (hv hz')
    simpa only [smul_inv_smul] using h
  have hK : ∀ (g : Multiplicative C) s,s∈K.geometry.complex →
      s.image (g • ·)∈K.geometry.complex := by
    intro g s hs
    convert K.face_stable g s hs using 1
  obtain ⟨a,ha,heq,hsimp⟩ := exists_equivariant_chart_simplicial_maps actions carrier U
    htransport (zeroFreeEquivariant_vertex_free I C D f r) K.geometry.complex N
    (discreteVertexStars_common K.geometry.complex x) hnerve
  refine ⟨r,a,?_,?_,heq,hsimp⟩
  · apply coverSubcomplex_covers K.geometry.complex carrier U
    intro s hs
    obtain ⟨⟨j,t⟩,h⟩ := hr s hs
    exact ⟨j,t,h⟩
  · exact coverSubcomplex_stable_actions actions carrier U htransport K.geometry.complex hK

end AsymptoticSierksma
end
end PortGeometricChartSelectors

/-! ### OddCharacterChartSelectors -/
section PortOddCharacterChartSelectors
noncomputable section
namespace AsymptoticSierksma

/-- Translation on target labels through a genuine additive character. -/
def characterTranslationAction {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (χ : G →+ A) : MulAction (Multiplicative G) A where
  smul g c := c+χ g.toAdd
  one_smul c := by change c+χ 0=c; simp
  mul_smul g h c := by
    change c+χ (g.toAdd+h.toAdd) = (c+χ h.toAdd)+χ g.toAdd
    simp [map_add,add_assoc,add_comm,add_left_comm]

variable (a m : ℕ) [Fact (2*a+1).Prime] [NeZero m] (I D : Type*)
  [Fintype I] [Fintype D] [Nonempty I]

/-- The actual chart subcomplex selected by inverse polygon-star carriers. -/
def oddPolygonChartComplex (f : RealSimplex I → D → ℝ) (r : ℕ)
    (j : Option D × CharacterIndex (2*a+1) m a) :=
  zeroFreeChartComplex I (Fin m → ZMod (2*a+1)) D f
    (oddCharacterPolygonOpen a m I D f) r j

/-- A common point in the combined inverse-star opens gives one actual
polygon face; local chart membership is derived from that common point. -/
theorem oddCharacterPolygonOpen_nerve (f : RealSimplex I → D → ℝ)
    (j : Option D × CharacterIndex (2*a+1) m a)
    (s : Finset (ZMod (2*a+1))) (hs : s.Nonempty)
    (z : {z : DeletedJoin I (Fin m → ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin m → ZMod (2*a+1)) f z})
    (hz : ∀ c∈s,z∈oddCharacterPolygonOpen a m I D f j c) :
    s∈polygonComplex (2*a+1) := by
  obtain ⟨c,hc⟩ := hs
  obtain ⟨w,hw,he⟩ := hz c hc
  have hchart : z∈oddCharacterOpen a m I D f j := he ▸ w.property
  apply polygonComplex_face_of_common_neg_star (2*a+1) s ⟨c,hc⟩
    (oddLocalCharacterCircleMap a m I D f j ⟨z,hchart⟩)
  intro t ht
  obtain ⟨y,hy,hey⟩ := hz t ht
  have heq : y=⟨z,hchart⟩ := Subtype.ext hey
  change oddLocalCharacterCircleMap a m I D f j y ∈ polygonStar (2*a+1) (-t) at hy
  simpa only [heq] using hy

/-- Every continuous original simplex map produces one actual finite
refinement covered by invariant character-chart subcomplexes, each with a
simplicial map to its finite character polygon. -/
theorem exists_odd_character_chart_selectors (f : RealSimplex I → D → ℝ)
    (hf : Continuous f) :
    ∃ r, ∃ q : (Option D × CharacterIndex (2*a+1) m a) →
        ((zeroFreeEquivariantComplex I (Fin m → ZMod (2*a+1)) D f).iterate r).geometry.Vertex →
          ZMod (2*a+1),
      (∀ s∈((zeroFreeEquivariantComplex I (Fin m → ZMod (2*a+1)) D f).iterate r).geometry.complex,
        ∃ j,s∈oddPolygonChartComplex a m I D f r j) ∧
      (∀ j (g : Multiplicative (Fin m → ZMod (2*a+1))) s,
        s∈oddPolygonChartComplex a m I D f r j →
          s.image (g • ·)∈oddPolygonChartComplex a m I D f r j) ∧
      (∀ j (g : Multiplicative (Fin m → ZMod (2*a+1))) v,
        q j (g • v)=q j v+oddPolygonCharacter a m D j g.toAdd) ∧
      ∀ j s,s∈oddPolygonChartComplex a m I D f r j →
        s.image (q j)∈polygonComplex (2*a+1) := by
  exact exists_zeroFree_chart_simplicial_cover I (Fin m → ZMod (2*a+1)) D f
    (fun j => characterTranslationAction (oddPolygonCharacter a m D j))
    (oddCharacterPolygonOpen a m I D f)
    (isOpen_oddCharacterPolygonOpen a m I D f hf)
    (oddCharacterPolygonOpens_cover a m I D f)
    (fun j g c z hz => oddCharacterPolygonOpen_smul a m I D f j c g z hz)
    (fun _ => polygonComplex (2*a+1))
    (oddCharacterPolygonOpen_nerve a m I D f)

end AsymptoticSierksma
end
end PortOddCharacterChartSelectors

/-! ### AffineDiskChartSelectors -/
section PortAffineDiskChartSelectors
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable (a k : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F] [Fintype J]
variable {C V : Type*} [AddCommGroup C] [MulAction (Multiplicative C) V] [DecidableEq V]

/-- Whole target stars transport under the actual single-factor action, using the
given additive source action on the moving colors. -/
theorem affineMovingTargetStar_transport
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀(g:Multiplicative C) s,s∈K→ g • s∈K)
    (σ : C→+(Fin k→ ZMod (2*a+1)))
    (A : V→ AffinePartialTarget (2*a+1) k F J)
    (hA : ∀(g:Multiplicative C) v,A (g • v)=
      affinePartialTranslate (2*a+1) k F J (σ g.toAdd) (A v))
    (j : J×CharacterIndex (2*a+1) k a) (g : Multiplicative C) (v : V) (c : ZMod (2*a+1))
    (hc : discreteVertexStar K A v⊆affineMovingPolygonOpen a k F J j c) :
    discreteVertexStar K A (g • v)⊆affineMovingPolygonOpen a k F J j
      (c+affineMovingCharacter a k J j (σ g.toAdd)) := by
  rintro z ⟨s,hs,hv,w,hw,rfl⟩
  have hv' : v∈g⁻¹ • s := by simpa using Finset.smul_mem_smul_finset (a:=g⁻¹) hv
  have hw' : g⁻¹ • w∈g⁻¹ • s := Finset.smul_mem_smul_finset hw
  have hz := hc ⟨g⁻¹ • s,hK g⁻¹ s hs,hv',g⁻¹ • w,hw',rfl⟩
  have ht := affineMovingPolygonOpen_translate a k F J j c (σ g.toAdd) (A (g⁻¹ • w)) hz
  have he := hA g (g⁻¹ • w)
  rw [smul_inv_smul] at he
  rwa [←he] at ht

/-- Genuine source freeness and the actual target stars construct total
equivariant polygon selectors. Their local simplicial property follows from
the checked common-star polygon nerve. -/
theorem exists_affine_stage_chart_selectors
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀(g:Multiplicative C) s,s∈K→ g • s∈K)
    (hfree : ∀(g:Multiplicative C) (v:V),g • v=v→ g=1)
    (σ : C→+(Fin k→ ZMod (2*a+1)))
    (A : V→ AffinePartialTarget (2*a+1) k F J)
    (hA : ∀(g:Multiplicative C) v,A (g • v)=
      affinePartialTranslate (2*a+1) k F J (σ g.toAdd) (A v)) :
    ∃sel : (J×CharacterIndex (2*a+1) k a)→ V→ ZMod (2*a+1),
      (∀j (g:Multiplicative C) s,
        s∈coverSubcomplex K (discreteVertexStar K A) (affineMovingPolygonOpen a k F J) j→
        g • s∈coverSubcomplex K (discreteVertexStar K A) (affineMovingPolygonOpen a k F J) j) ∧
      (∀j (g:Multiplicative C) v,sel j (g • v)=
        sel j v+affineMovingCharacter a k J j (σ g.toAdd)) ∧
      ∀j s,s∈coverSubcomplex K (discreteVertexStar K A) (affineMovingPolygonOpen a k F J) j→
        s.image (sel j)∈polygonComplex (2*a+1) := by
  let actions := fun j=>characterTranslationAction ((affineMovingCharacter a k J j).comp σ)
  have htransport := affineMovingTargetStar_transport a k F J K hK σ A hA
  obtain ⟨sel,_,heq,hsimp⟩ := exists_equivariant_chart_simplicial_maps actions
    (discreteVertexStar K A) (affineMovingPolygonOpen a k F J) htransport hfree K
    (fun _=>polygonComplex (2*a+1)) (discreteVertexStars_common K A)
    (affineMovingPolygonOpen_common_face a k F J)
  refine ⟨sel,?_,heq,hsimp⟩
  intro j g s hs
  have h := coverSubcomplex_stable_actions actions (discreteVertexStar K A)
    (affineMovingPolygonOpen a k F J) htransport K
    (fun g s hs=>by simpa only [Finset.smul_finset_def] using hK g s hs) j g s hs
  simpa only [Finset.smul_finset_def] using h

/-- The fixed branch of the simultaneous target-star cover belongs to the
concrete fixed-chart complex of the actual coordinate-sign labels. -/
theorem affine_stage_fixed_cover (K : PreAbstractSimplicialComplex V)
    (A : V→ AffinePartialTarget (2*a+1) k F J) (q : ℕ) (index : Fin (q+1)≃J×F)
    (s : Finset V) (hs : s∈K) (j : J×F) (b : Bool)
    (hstar : ∀v∈s,discreteVertexStar K A v⊆affineFixedSignOpen a k F J j b) :
    s∈affineFixedChartComplex a k F J q index
      (fun i v=>affineFixedTargetLabel a k F J (index i) (A v)) := by
  obtain ⟨w,hw⟩ := (K.isRelLowerSet_faces hs).1
  have hvalue (v : V) (hv : v∈s) : A v∈affineFixedSignOpen a k F J j b :=
    hstar v hv ⟨s,hs,hv,v,hv,rfl⟩
  refine ⟨(K.isRelLowerSet_faces hs).1,index.symm j,A w,?_⟩
  intro v hv
  dsimp only
  rw [index.apply_symm_apply,
    affineFixedTargetLabel_of_mem a k F J j (A v) b (hvalue v hv)]
  exact hvalue w hw

end AsymptoticSierksma
end
end PortAffineDiskChartSelectors

/-! ### AffineDiskRefinedVertices -/
section PortAffineDiskRefinedVertices
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- Starting with the first subdivision removes all unused original
vertices; every later vertex has a literal point in the original carrier. -/
theorem equivariant_iterate_vertex_mem_carrier (K : EquivariantGeometricComplex G E)
    (r : ℕ) (v : (K.iterate (r+1)).geometry.Vertex) :
    (K.iterate (r+1)).geometry.point v∈finiteGeometricCarrier K.geometry := by
  have h := iterate_closedFace_carrier K.geometry r
  rw [←K.iterate_geometry r] at h
  obtain ⟨t,ht,hcarry⟩ := h v.val v.property
  apply Set.mem_iUnion.mpr
  refine ⟨⟨t,ht⟩,hcarry ?_⟩
  exact faceAverage_mem_hull v.val
    (((K.iterate r).geometry.complex.isRelLowerSet_faces v.property).1)
    (K.iterate r).geometry.point

/-- Original face freeness gives freeness of all vertices after the first
actual subdivision, including vertices unused by later top-dimensional cells. -/
theorem equivariant_iterate_vertex_free (K : EquivariantGeometricComplex G E)
    (hfree : ∀(g:G) s,s∈K.geometry.complex→ g • s=s→ g=1)
    (r : ℕ) (g : G) (v : (K.iterate (r+1)).geometry.Vertex) (hv : g • v=v) : g=1 := by
  apply K.iterate_face_free hfree r g v.val v.property
  exact congrArg Subtype.val hv

theorem equivariant_subdivide_iterate (K : EquivariantGeometricComplex G E) (r : ℕ) :
    K.subdivide.iterate r=K.iterate (r+1) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg EquivariantGeometricComplex.subdivide ih

theorem finiteGeometricCarrier_subdivide_subset (K : FiniteGeometricComplex E) :
    finiteGeometricCarrier K.subdivide⊆finiteGeometricCarrier K := by
  intro x hx
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hx
  obtain ⟨t,ht,hcarry⟩ := iterate_closedFace_carrier K 1 s.val s.property
  exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,hcarry hs⟩

end AsymptoticSierksma
end
end PortAffineDiskRefinedVertices


/-! ### PartitionCount -/
section PortPartitionCount
/-! Exact rooted-coloring multiplicities for unordered partitions of labeled vertices. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A full coloring uses every color and fixes the distinguished root color. -/
abbrev RootedFullColoring {I C : Type*} (i₀ : I) (c₀ : C) :=
  {c : I → C // Function.Surjective c ∧ c i₀ = c₀}

/-- The actual unordered partition of the original labels into color fibers. -/
def coloringPartition {I C : Type*} (c : I → C) : Setoid I := Setoid.ker c

/-- Two surjective colorings have exactly the same blocks iff they differ
by a permutation of the colors. -/
theorem exists_relabel_of_partition_eq {I C : Type*} (c d : I → C)
    (hc : Function.Surjective c) (hd : Function.Surjective d)
    (hpart : coloringPartition c = coloringPartition d) :
    ∃ e : Equiv.Perm C, ∀ i, e (c i) = d i := by
  classical
  let g := Function.surjInv hc
  have hg : ∀ x, c (g x) = x := Function.rightInverse_surjInv hc
  have hrel (i j : I) : c i = c j ↔ d i = d j := by
    change (coloringPartition c).r i j ↔ (coloringPartition d).r i j
    rw [hpart]
  let f : C → C := fun x => d (g x)
  have hf (i : I) : f (c i) = d i := (hrel _ _).mp (hg (c i))
  have hinj : Function.Injective f := by
    intro x y h
    have h' := (hrel (g x) (g y)).mpr h
    simpa only [hg] using h'
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨i, rfl⟩ := hd y
    exact ⟨c i, hf i⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

/-- On a finite color set, equality of the fiber partitions transfers fullness. -/
theorem surjective_of_partition_eq {I C : Type*} [Finite C] (c d : I → C)
    (hc : Function.Surjective c) (hpart : coloringPartition c = coloringPartition d) :
    Function.Surjective d := by
  let g := Function.surjInv hc
  have hg : ∀ x, c (g x) = x := Function.rightInverse_surjInv hc
  have hrel (i j : I) : c i = c j ↔ d i = d j := by
    change (coloringPartition c).r i j ↔ (coloringPartition d).r i j
    rw [hpart]
  have hinj : Function.Injective (fun x => d (g x)) := by
    intro x y h
    have h' := (hrel (g x) (g y)).mpr h
    simpa only [hg] using h'
  have hsurj := Finite.surjective_of_injective hinj
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨g x, hx⟩

/-- A fixed point removes exactly one factor from the permutation factorial. -/
theorem card_root_fixing_permutations {C : Type*} [Fintype C] (c₀ : C) :
    Nat.card {e : Equiv.Perm C // e c₀ = c₀} = Nat.factorial (Fintype.card C - 1) := by
  classical
  let : Nonempty C := ⟨c₀⟩
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm C) c₀
  have horbit : Fintype.card (MulAction.orbit (Equiv.Perm C) c₀) = Fintype.card C := by
    rw [MulAction.orbit_eq_univ]
    simp
  rw [horbit, Fintype.card_perm] at h
  have hcard : 0 < Fintype.card C := Fintype.card_pos
  have he : Fintype.card C = (Fintype.card C - 1) + 1 := by omega
  rw [he, Nat.factorial_succ] at h
  have hc := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card C - 1 + 1) h
  have heq : ↥(MulAction.stabilizer (Equiv.Perm C) c₀) ≃ {e : Equiv.Perm C // e c₀ = c₀} :=
    Equiv.subtypeEquivRight (fun e => Iff.rfl)
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr heq]
  exact hc

/-- The rooted colorings with the same unordered partition as a fixed full
rooted coloring are exactly its relabelings by root-fixing permutations. -/
def rootedColoringFiberEquiv {I C : Type*} (i₀ : I) (c₀ : C)
    (c : RootedFullColoring i₀ c₀) :
    {e : Equiv.Perm C // e c₀ = c₀} ≃
      {d : RootedFullColoring i₀ c₀ // coloringPartition d.val = coloringPartition c.val} := by
  classical
  let f : {e : Equiv.Perm C // e c₀ = c₀} →
      {d : RootedFullColoring i₀ c₀ // coloringPartition d.val = coloringPartition c.val} :=
    fun e => ⟨⟨fun i => e.val (c.val i), e.val.surjective.comp c.property.1,
      by
        change e.val (c.val i₀) = c₀
        rw [c.property.2]
        exact e.property⟩, by
        apply Setoid.ext
        intro i j
        exact e.val.injective.eq_iff⟩
  apply Equiv.ofBijective f
  constructor
  · intro e e' h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨i, rfl⟩ := c.property.1 x
    exact congrFun (congrArg (fun z => z.val.val) h) i
  · intro d
    obtain ⟨e, he⟩ := exists_relabel_of_partition_eq c.val d.val.val
      c.property.1 d.val.property.1 d.property.symm
    have he0 : e c₀ = c₀ := by simpa only [c.property.2, d.val.property.2] using he i₀
    refine ⟨⟨e,he0⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact funext he

/-- Each genuine unordered partition represented by a full rooted coloring
has exactly `(number of colors - 1)!` rooted full colorings. -/
theorem rootedColoring_fiber_card {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (c : RootedFullColoring i₀ c₀) :
    Nat.card {d : RootedFullColoring i₀ c₀ // coloringPartition d.val = coloringPartition c.val} =
      Nat.factorial (Fintype.card C - 1) := by
  rw [← Nat.card_congr (rootedColoringFiberEquiv i₀ c₀ c)]
  exact card_root_fixing_permutations c₀

/-- Exact counting over any collection closed under relabeling of blocks. -/
theorem rootedColoring_count_of_partition_invariant {I C : Type*} [Fintype I] [Fintype C]
    [DecidableEq (Setoid I)]
    (i₀ : I) (c₀ : C) (S : Finset (RootedFullColoring i₀ c₀))
    (hS : ∀ c ∈ S, ∀ d, coloringPartition d.val = coloringPartition c.val → d ∈ S) :
    S.card = Nat.factorial (Fintype.card C - 1) *
      (S.image (fun c : RootedFullColoring i₀ c₀ => coloringPartition c.val)).card := by
  classical
  rw [Finset.card_eq_sum_card_image (fun c : RootedFullColoring i₀ c₀ => coloringPartition c.val) S]
  have hf : ∀ P ∈ S.image (fun c : RootedFullColoring i₀ c₀ => coloringPartition c.val),
      (S.filter (fun d => coloringPartition d.val = P)).card =
        Nat.factorial (Fintype.card C - 1) := by
    intro P hP
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hP
    have he : S.filter (fun d => coloringPartition d.val = coloringPartition c.val) =
        Finset.univ.filter (fun d => coloringPartition d.val = coloringPartition c.val) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨hS c hc d h, h⟩⟩
    rw [he]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
      rootedColoring_fiber_card i₀ c₀ c
  rw [Finset.sum_congr rfl hf]
  simp [mul_comm]

/-- The finite set of actual unordered partitions of the labels into exactly
`card C` nonempty blocks, specified by any full rooted coloring. -/
def unorderedColorPartitions {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) : Finset (Setoid I) := by
  classical
  exact Finset.univ.image (fun c : RootedFullColoring i₀ c₀ => coloringPartition c.val)

/-- Membership in the unordered-partition set says exactly that the quotient
has the required number of blocks, with no enumeration of those blocks. -/
theorem mem_unorderedColorPartitions_iff {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (P : Setoid I) :
    P ∈ unorderedColorPartitions i₀ c₀ ↔ Nat.card (Quotient P) = Fintype.card C := by
  classical
  constructor
  · intro h
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h
    exact (Nat.card_congr (Setoid.quotientKerEquivOfSurjective c.val c.property.1)).trans
      (Nat.card_eq_fintype_card (α := C))
  · intro h
    have hcard : Fintype.card (Quotient P) = Fintype.card C := by
      simpa only [Nat.card_eq_fintype_card] using h
    let e : Quotient P ≃ C := Fintype.equivOfCardEq hcard
    let q : I → Quotient P := Quotient.mk''
    let e' : Quotient P ≃ C := e.trans (Equiv.swap (e (q i₀)) c₀)
    have he0 : e' (q i₀) = c₀ := by simp [e']
    have hsurj : Function.Surjective (fun i => e' (q i)) :=
      e'.surjective.comp Quotient.mk''_surjective
    have hp : coloringPartition (fun i => e' (q i)) = P := by
      apply Setoid.ext
      intro i j
      change e' (q i) = e' (q j) ↔ P i j
      rw [e'.injective.eq_iff]
      exact Quotient.eq
    exact Finset.mem_image.mpr ⟨⟨_, hsurj, he0⟩, Finset.mem_univ _, hp⟩

/-- Exact factorial multiplicity for any property of actual unordered
partitions. The right-hand factor counts distinct equivalence relations
on the original label set, not ordered block lists. -/
theorem successful_rootedColorings_card {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (Good : Setoid I → Prop) [DecidablePred Good] :
    Nat.card {c : RootedFullColoring i₀ c₀ // Good (coloringPartition c.val)} =
      Nat.factorial (Fintype.card C - 1) *
        ((unorderedColorPartitions i₀ c₀).filter Good).card := by
  classical
  let S : Finset (RootedFullColoring i₀ c₀) :=
    Finset.univ.filter (fun c => Good (coloringPartition c.val))
  have hS : ∀ c ∈ S, ∀ d, coloringPartition d.val = coloringPartition c.val → d ∈ S := by
    intro c hc d hd
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, hd] using hc
  have himage : S.image (fun c : RootedFullColoring i₀ c₀ => coloringPartition c.val) =
      (unorderedColorPartitions i₀ c₀).filter Good := by
    ext P
    simp only [S, unorderedColorPartitions, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, rfl⟩, hc⟩
    · rintro ⟨⟨c, rfl⟩, hc⟩
      exact ⟨c, hc, rfl⟩
  have h := rootedColoring_count_of_partition_invariant i₀ c₀ S hS
  rw [himage] at h
  simpa only [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

/-- The manuscript's factor `(r-1)!`, for the original labeled vertices
`Fin (N+1)` and an arbitrary property of their unordered `r`-block partitions. -/
theorem labeled_partition_rootedColorings_card (N r : ℕ) [NeZero r]
    (Good : Setoid (Fin (N+1)) → Prop) [DecidablePred Good] :
    Nat.card {c : RootedFullColoring (0 : Fin (N+1)) (0 : Fin r) //
      Good (coloringPartition c.val)} =
      Nat.factorial (r-1) *
        ((unorderedColorPartitions (0 : Fin (N+1)) (0 : Fin r)).filter Good).card := by
  simpa only [Fintype.card_fin] using
    successful_rootedColorings_card (0 : Fin (N+1)) (0 : Fin r) Good

/-- All successful rooted colorings, as an explicit finite set of functions
on the original labeled vertices. -/
def rootedSuccessfulColorings {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (Success : (I → C) → Prop) : Finset (I → C) := by
  classical
  exact Finset.univ.filter (fun c => c i₀ = c₀ ∧ Success c)

/-- Actual unordered successful partitions, obtained by forgetting names
of colors but retaining every original vertex label. -/
def successfulColoringPartitions {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (Success : (I → C) → Prop) : Finset (Setoid I) := by
  classical
  exact (rootedSuccessfulColorings i₀ c₀ Success).image coloringPartition

/-- The factorial count directly for a property of colorings. The two
hypotheses have their literal geometric meanings: success uses every color,
and success depends only on the unordered partition of the original labels. -/
theorem rootedSuccessfulColorings_card {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (Success : (I → C) → Prop)
    (hfull : ∀ c, Success c → Function.Surjective c)
    (hpart : ∀ c d, coloringPartition c = coloringPartition d → Success c → Success d) :
    (rootedSuccessfulColorings i₀ c₀ Success).card =
      Nat.factorial (Fintype.card C - 1) *
        (successfulColoringPartitions i₀ c₀ Success).card := by
  classical
  let S : Finset (RootedFullColoring i₀ c₀) := Finset.univ.filter (fun c => Success c.val)
  have hS : ∀ c ∈ S, ∀ d, coloringPartition d.val = coloringPartition c.val → d ∈ S := by
    intro c hc d hd
    have hc' : Success c.val := (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpart c.val d.val hd.symm hc'⟩
  have hcount := rootedColoring_count_of_partition_invariant i₀ c₀ S hS
  have hraw : S.card = (rootedSuccessfulColorings i₀ c₀ Success).card := by
    apply Finset.card_bij (fun c _ => c.val)
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property.2,
        (Finset.mem_filter.mp hc).2⟩
    · intro c hc d hd h
      exact Subtype.ext h
    · intro c hc
      have hc' := (Finset.mem_filter.mp hc).2
      exact ⟨⟨c, hfull c hc'.2, hc'.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'.2⟩, rfl⟩
  have himage : S.image (fun c : RootedFullColoring i₀ c₀ => coloringPartition c.val) =
      successfulColoringPartitions i₀ c₀ Success := by
    ext P
    constructor
    · intro h
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
      apply Finset.mem_image.mpr
      exact ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property.2,
        (Finset.mem_filter.mp hc).2⟩, rfl⟩
    · intro h
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
      have hc' := (Finset.mem_filter.mp hc).2
      exact Finset.mem_image.mpr ⟨⟨c, hfull c hc'.2, hc'.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'.2⟩, rfl⟩
  rw [hraw, himage] at hcount
  exact hcount

/-- Every successful partition in the preceding count has exactly the
specified number of nonempty blocks. -/
theorem successfulColoringPartitions_card_blocks {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (Success : (I → C) → Prop)
    (hfull : ∀ c, Success c → Function.Surjective c)
    (P : Setoid I) (hP : P ∈ successfulColoringPartitions i₀ c₀ Success) :
    Nat.card (Quotient P) = Fintype.card C := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hP
  have hc' := (Finset.mem_filter.mp hc).2
  exact (Nat.card_congr (Setoid.quotientKerEquivOfSurjective c (hfull c hc'.2))).trans
    Nat.card_eq_fintype_card

end AsymptoticSierksma
end
end PortPartitionCount

/-! ### GeometricPartitionCount -/
section PortGeometricPartitionCount
/-! Exact factorial count for geometric Tverberg partitions of the original labeled simplex. -/


noncomputable section
namespace AsymptoticSierksma

variable (I C : Type*) [Fintype I] [Fintype C] [Nonempty I]

/-- The common-image condition depends only on the unordered partition of
original labels, including configurations with unused barycentric coordinates. -/
theorem SuccessfulColoring.partition_invariant {D : Type*} {f : RealSimplex I → D}
    (c d : I → C) (hpart : coloringPartition c = coloringPartition d)
    (hc : SuccessfulColoring I C f c) : SuccessfulColoring I C f d := by
  have hcs := SuccessfulColoring.surjective I C hc
  have hds := surjective_of_partition_eq c d hcs hpart
  obtain ⟨e, he⟩ := exists_relabel_of_partition_eq c d hcs hds hpart
  have hd := SuccessfulColoring.relabel I C hc e
  simpa only [show (fun i => e (c i)) = d from funext he] using hd

/-- Every unordered successful partition has exactly `(card C-1)!` rooted
full colorings. Both sides refer to the actual common-image condition for f. -/
theorem geometric_rootedColorings_card {D : Type*} (f : RealSimplex I → D)
    (i₀ : I) (c₀ : C) :
    (rootedSuccessfulColorings i₀ c₀ (SuccessfulColoring I C f)).card =
      Nat.factorial (Fintype.card C - 1) *
        (successfulColoringPartitions i₀ c₀ (SuccessfulColoring I C f)).card := by
  apply rootedSuccessfulColorings_card
  · intro c hc
    exact SuccessfulColoring.surjective I C hc
  · exact fun c d hpart hc => SuccessfulColoring.partition_invariant I C c d hpart hc

/-- Concrete original vertex labels and exactly r nonempty unordered blocks.
No topology or general-position assumption is needed for this counting identity. -/
theorem labeled_geometric_rootedColorings_card (N r : ℕ) [NeZero r]
    {D : Type*} (f : RealSimplex (Fin (N+1)) → D) :
    (rootedSuccessfulColorings (0 : Fin (N+1)) (0 : Fin r)
      (SuccessfulColoring (Fin (N+1)) (Fin r) f)).card =
      Nat.factorial (r-1) *
        (successfulColoringPartitions (0 : Fin (N+1)) (0 : Fin r)
          (SuccessfulColoring (Fin (N+1)) (Fin r) f)).card := by
  simpa only [Fintype.card_fin] using
    geometric_rootedColorings_card (Fin (N+1)) (Fin r) f 0 0

end AsymptoticSierksma
end
end PortGeometricPartitionCount

/-! ### AffineBoundedDefinitions -/
section PortAffineBoundedDefinitions
/-! Affine configurations and the actual bounded-block partition count. -/


noncomputable section
namespace AsymptoticSierksma

/-- The affine map on the standard simplex prescribed by its labeled vertices. -/
def affineSimplexMap {I E : Type*} [Fintype I] [AddCommMonoid E] [Module ℝ E]
    (x : I → E) (u : RealSimplex I) : E :=
  ∑ i, u.val i • x i

theorem continuous_affineSimplexMap {I E : Type*} [Fintype I]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (x : I → E) :
    Continuous (affineSimplexMap x) := by
  exact continuous_finsetSum _ fun i _ =>
    (continuous_simplex_coordinate I i).smul continuous_const

/-- Every color class uses at most `s` of the original labels. -/
def ColoringBlocksBounded {I C : Type*} [Fintype I]
    (s : ℕ) (w : I → C) : Prop := by
  classical
  exact ∀ c, (Finset.univ.filter (fun i => w i = c)).card ≤ s

/-- The actual successful unordered partitions with bounded nonempty blocks. -/
def boundedTverbergPartitionCount (n r s : ℕ) [NeZero r]
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : Fin (n+1) → E) : ℕ :=
  (successfulColoringPartitions (0 : Fin (n+1)) (0 : Fin r)
    (fun w => SuccessfulColoring (Fin (n+1)) (Fin r) (affineSimplexMap x) w ∧
      ColoringBlocksBounded s w)).card

theorem ColoringBlocksBounded.relabel {I C : Type*} [Fintype I]
    {s : ℕ} {w : I → C} (hw : ColoringBlocksBounded s w) (e : Equiv.Perm C) :
    ColoringBlocksBounded s (fun i => e (w i)) := by
  classical
  intro c
  simpa only [Equiv.apply_eq_iff_eq_symm_apply] using hw (e.symm c)

theorem ColoringBlocksBounded.partition_invariant {I C : Type*}
    [Fintype I] [Fintype C] {s : ℕ} {w v : I → C}
    (hw : Function.Surjective w) (hpart : coloringPartition w = coloringPartition v)
    (hb : ColoringBlocksBounded s w) : ColoringBlocksBounded s v := by
  obtain ⟨e, he⟩ := exists_relabel_of_partition_eq w v hw
    (surjective_of_partition_eq w v hw hpart) hpart
  simpa only [show (fun i => e (w i)) = v from funext he] using hb.relabel e

end AsymptoticSierksma
end
end PortAffineBoundedDefinitions

/-! ### AffineDiskModel -/
section PortAffineDiskModel
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace AsymptoticSierksma

/-- The actual augmented affine vertex `(x_i,1)`. -/
def affineAugmentedVertex {I D : Type*} (x : I → D → ℝ) (i : I) : Option D → ℝ
  | none => 1
  | some j => x i j

/-- Sarkaria's affine tensor vertex in ordinary coordinates:
`(x_i,1) ⊗ (e_c − 1/card C)`. -/
def affineSarkariaVertex {I C D : Type*} [Fintype C]
    (x : I → D → ℝ) (i : I) (c : C) : C → Option D → ℝ :=
  fun c' j => affineAugmentedVertex x i j * ((if c'=c then 1 else 0) - 1/(Fintype.card C : ℝ))

/-- Affine extension of the actual tensor vertices to join barycentric coordinates. -/
def affineSarkariaMap {I C D : Type*} [Fintype I] [Fintype C]
    (x : I → D → ℝ) (z : DeletedJoin I C) : C → Option D → ℝ :=
  ∑ ic : I × C,z.val.val ic • affineSarkariaVertex x ic.1 ic.2

/-- The affine tensor formula is exactly the continuous test map already used
for successful original-label faces, including vanishing color weights. -/
theorem affineSarkariaMap_eq_geometricTestMap {I C D : Type*}
    [Fintype I] [Fintype C] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ) (z : DeletedJoin I C) :
    affineSarkariaMap x z=geometricTestMap I C D (affineSimplexMap x) z := by
  have hv : deletedJoinTestValues I C D (affineSimplexMap x) z =
      fun c j => ∑i,z.val.val (i,c)*affineAugmentedVertex x i j := by
    funext c j
    cases j with
    | none => simp [deletedJoinTestValues,parameterTestValues,deletedJoinToParameters,
        augmentedValue,affineAugmentedVertex,colorMass]
    | some j =>
      change colorMass I C z c * (affineSimplexMap x (colorPoint I C z c)) j = _
      simp only [affineSimplexMap,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        affineAugmentedVertex,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [←mul_assoc,colorMass_mul_colorPoint]
  funext c j
  simp only [affineSarkariaMap,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    affineSarkariaVertex,geometricTestMap,hv,centerValues]
  rw [Fintype.sum_prod_type]
  simp only [mul_sub,mul_assoc,Finset.sum_sub_distrib]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  congr 1
  simp only [div_eq_mul_inv,one_mul,←mul_assoc,←Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- Every zero gives a successful partition in its actual closed face. -/
theorem affineSarkariaMap_zero_successful {I C D : Type*}
    [Fintype I] [Fintype C] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ) (w : I → C) (z : DeletedJoin I C)
    (hz : InColoringFacet I C w z) (hzero : affineSarkariaMap x z=0) :
    SuccessfulColoring I C (affineSimplexMap x) w := by
  rw [affineSarkariaMap_eq_geometricTestMap] at hzero
  exact successfulColoring_of_facet_zero I C D _ w z hz hzero

/-- Scores sum to zero over all colors at each original vertex. -/
theorem affineSarkariaVertex_sum_colors {I C D : Type*} [Fintype C] [Nonempty C]
    (x : I → D → ℝ) (i : I) : (∑c: C,affineSarkariaVertex x i c)=0 := by
  have hcard : (Fintype.card C : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero (α:=C)
  funext c' j
  simp only [Finset.sum_apply,affineSarkariaVertex,Pi.zero_apply]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib]
  simp [hcard]

/-- Relabeling the color index acts on the actual tensor vertex. -/
theorem affineSarkariaVertex_relabel {I C D : Type*} [Fintype C]
    (x : I → D → ℝ) (i : I) (e : Equiv.Perm C) (c c' : C) (j : Option D) :
    affineSarkariaVertex x i (e c) (e c') j=affineSarkariaVertex x i c c' j := by
  simp [affineSarkariaVertex]

/-- The same tensor coordinates in their genuine Euclidean inner-product space. -/
def affineSarkariaEuclideanVertex {I C D : Type*} [Fintype C] [Fintype D]
    (x : I → D → ℝ) (i : I) (c : C) : EuclideanSpace ℝ (C × Option D) :=
  WithLp.toLp 2 (fun cj => affineSarkariaVertex x i c cj.1 cj.2)

/-- The orbitwise score is the actual Euclidean scalar product. -/
def affineSarkariaScore {I C D : Type*} [Fintype C] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : EuclideanSpace ℝ (C × Option D)) (c : C) : ℝ :=
  ⟪affineSarkariaEuclideanVertex x i c,v⟫_ℝ

theorem affineSarkariaScore_sum {I C D : Type*}
    [Fintype C] [Nonempty C] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : EuclideanSpace ℝ (C × Option D)) :
    (∑c,affineSarkariaScore x i v c)=0 := by
  unfold affineSarkariaScore
  rw [←sum_inner]
  have hz : (∑c : C,affineSarkariaEuclideanVertex x i c)=0 := by
    ext cj
    change (WithLp.linearEquiv 2 ℝ ((C × Option D) → ℝ)
      (∑c : C,affineSarkariaEuclideanVertex x i c)) cj=0
    rw [map_sum]
    simpa only [Finset.sum_apply,Pi.zero_apply,affineSarkariaEuclideanVertex,
      WithLp.coe_linearEquiv,WithLp.ofLp_toLp] using
      congrFun (congrFun (affineSarkariaVertex_sum_colors x i) cj.1) cj.2
  rw [hz,inner_zero_left]

end AsymptoticSierksma
end
end PortAffineDiskModel

/-! ### AffineDiskScores -/
section PortAffineDiskScores
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace AsymptoticSierksma

/-- Scores are unchanged by a color permutation that fixes the direction. -/
theorem affineSarkariaScore_relabel {I C D : Type*} [Fintype C] [Fintype D]
    (x : I → D → ℝ) (i : I) (e : Equiv.Perm C)
    (v : EuclideanSpace ℝ (C × Option D))
    (hv : ∀c j,v (e c,j)=v (c,j)) (c : C) :
    affineSarkariaScore x i v (e c)=affineSarkariaScore x i v c := by
  unfold affineSarkariaScore
  rw [PiLp.inner_apply,PiLp.inner_apply]
  let ee : C × Option D ≃ C × Option D := Equiv.prodCongr e (Equiv.refl _)
  rw [←Equiv.sum_comp ee (fun cj =>
    ⟪affineSarkariaEuclideanVertex x i (e c) cj,v cj⟫_ℝ)]
  apply Finset.sum_congr rfl
  rintro ⟨c',j⟩ _
  change ⟪affineSarkariaVertex x i (e c) (e c') j,v (e c',j)⟫_ℝ =
    ⟪affineSarkariaVertex x i c c' j,v (c',j)⟫_ℝ
  rw [affineSarkariaVertex_relabel,hv]

/-- In the fixed subspace the score is constant on the moving orbit. -/
theorem affineSarkariaScore_moving_eq {I C F D : Type*}
    [Fintype C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I)
    (v : affineEuclideanFixedSpace C F (Option D)) (a b : C) :
    affineSarkariaScore x i v.val (Sum.inl a)=
      affineSarkariaScore x i v.val (Sum.inl b) := by
  let e : Equiv.Perm (C ⊕ F) := Equiv.sumCongr (Equiv.swap a b) (Equiv.refl _)
  have h := affineSarkariaScore_relabel x i e v.val (by
    intro c j
    cases c with
    | inl c => exact v.property.2 _ _ j
    | inr c => rfl) (Sum.inl a)
  simpa [e] using h.symm

/-- Some color orbit has nonpositive score at every original position and
fixed direction, since all color scores sum to zero. -/
theorem exists_affineSarkariaScore_nonpos {I C D : Type*}
    [Fintype C] [Nonempty C] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : EuclideanSpace ℝ (C × Option D)) :
    ∃c,affineSarkariaScore x i v c≤0 := by
  by_contra! h
  have hp : 0 < ∑c,affineSarkariaScore x i v c :=
    Finset.sum_pos (fun c _ => h c) Finset.univ_nonempty
  rw [affineSarkariaScore_sum] at hp
  exact lt_irrefl _ hp

/-- Translation on the moving colors and identity on every fixed color. -/
def affineDiskColorShift (C F : Type*) [AddGroup C] (t : C) : Equiv.Perm (C ⊕ F) :=
  Equiv.sumCongr (Equiv.addRight t) (Equiv.refl _)

/-- Choose one nonpositive color and retain its orbit; the input moving color
is used precisely when that chosen orbit is moving. -/
def affineDiskBoundaryColor {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : affineEuclideanFixedSpace C F (Option D)) (a : C) : C ⊕ F :=
  match Classical.choose (exists_affineSarkariaScore_nonpos x i v.val) with
  | Sum.inl _ => Sum.inl a
  | Sum.inr c => Sum.inr c

theorem affineDiskBoundaryColor_nonpos {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : affineEuclideanFixedSpace C F (Option D)) (a : C) :
    affineSarkariaScore x i v.val (affineDiskBoundaryColor x i v a)≤0 := by
  have h := Classical.choose_spec (exists_affineSarkariaScore_nonpos x i v.val)
  unfold affineDiskBoundaryColor
  split
  · rename_i b hb
    rw [hb] at h
    exact (affineSarkariaScore_moving_eq x i v a b).trans_le h
  · rename_i b hb
    simpa only [hb] using h

/-- The boundary color choice is a genuine equivariant map from the moving
orbit, not merely a choice of representatives. -/
theorem affineDiskBoundaryColor_equivariant {I C F D : Type*}
    [Fintype C] [AddGroup C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : affineEuclideanFixedSpace C F (Option D))
    (a t : C) :
    affineDiskBoundaryColor x i v (a+t)=
      affineDiskColorShift C F t (affineDiskBoundaryColor x i v a) := by
  unfold affineDiskBoundaryColor
  split <;> rfl

/-- Independent shifts at output positions preserve every nonpositive score. -/
theorem affineDiskBoundaryColor_shift_nonpos {I C F D : Type*}
    [Fintype C] [AddGroup C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : affineEuclideanFixedSpace C F (Option D))
    (a t : C) :
    affineSarkariaScore x i v.val
      (affineDiskColorShift C F t (affineDiskBoundaryColor x i v a))≤0 := by
  rw [←affineDiskBoundaryColor_equivariant]
  exact affineDiskBoundaryColor_nonpos x i v (a+t)

end AsymptoticSierksma
end
end PortAffineDiskScores

/-! ### AffineDiskBoundary -/
section PortAffineDiskBoundary
/-! The quantitative boundary separation used by the fixed-direction disk.
The estimates are independent of the number of disk simplices and remain
valid under any color shift preserving the orbitwise separation scores. -/


noncomputable section
open scoped BigOperators InnerProductSpace
namespace AsymptoticSierksma

/-- A nonpositive score against a nearby disk vertex bounds the score
against the actual boundary direction by mesh times the test-map norm. -/
theorem affineDisk_boundary_vertex_estimate {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a v y : E) (M ε : ℝ) (hM : ‖a‖≤M) (hε : ‖y-v‖≤ε)
    (hscore : ⟪a,v⟫_ℝ ≤ 0) : ⟪a,y⟫_ℝ ≤ M*ε := by
  have hM0 : 0≤M := (norm_nonneg a).trans hM
  have hε0 : 0≤ε := (norm_nonneg (y-v)).trans hε
  have hCS := real_inner_le_norm a (y-v)
  rw [inner_sub_right] at hCS
  have hmul := mul_le_mul hM hε (norm_nonneg (y-v)) hM0
  linarith

/-- The same separation bound holds on every simplex, including boundary
points on several simplices, by its actual nonnegative barycentric weights. -/
theorem affineDisk_boundary_section_estimate {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset I) (a v : I→ E) (weight : I→ℝ) (y : E) (M ε : ℝ)
    (hweight : ∀i∈s,0≤weight i) (hsum : ∑i∈s,weight i=1)
    (hM : ∀i∈s,‖a i‖≤M) (hε : ∀i∈s,‖y-v i‖≤ε)
    (hscore : ∀i∈s,⟪a i,v i⟫_ℝ ≤ 0) :
    ⟪∑i∈s,weight i • a i,y⟫_ℝ ≤ M*ε := by
  rw [sum_inner]
  simp only [real_inner_smul_left]
  calc
    _ ≤ ∑i∈s,weight i*(M*ε) := Finset.sum_le_sum (fun i hi=>
      mul_le_mul_of_nonneg_left
        (affineDisk_boundary_vertex_estimate (a i) (v i) y M ε
          (hM i hi) (hε i hi) (hscore i hi)) (hweight i hi))
    _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]

/-- Strict boundary separation makes the straight homotopy from the test
section to the inward unit direction nonzero at every time, including both endpoints. -/
theorem affineDisk_inward_homotopy_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a y : E) (hy : ‖y‖=1) (hsep : ⟪a,y⟫_ℝ < ‖a‖)
    (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    (1-t) • a + t • (-y)≠0 := by
  intro hz
  have heq : (1-t) • a=t • y := by
    simpa only [smul_neg,← sub_eq_add_neg,sub_eq_zero] using hz
  have hn := congrArg norm heq
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),
    abs_of_nonneg ht.1,hy,mul_one] at hn
  have hi := congrArg (fun z=>⟪z,y⟫_ℝ) heq
  simp only [real_inner_smul_left,real_inner_self_eq_norm_sq,hy,one_pow,mul_one] at hi
  have hlt : t<1 := by
    by_contra h
    have he : t=1 := le_antisymm ht.2 (le_of_not_gt h)
    subst t
    norm_num at hn
  nlinarith

/-- The mesh-size condition in the manuscript supplies strict separation. -/
theorem affineDisk_boundary_homotopy_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a y : E) (δ M ε : ℝ) (hy : ‖y‖=1)
    (hmin : δ≤‖a‖) (hmesh : M*ε<δ) (hscore : ⟪a,y⟫_ℝ ≤ M*ε)
    (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    (1-t) • a+t • (-y)≠0 :=
  affineDisk_inward_homotopy_ne_zero a y hy (lt_of_le_of_lt hscore (hmesh.trans_le hmin)) t ht

end AsymptoticSierksma
end
end PortAffineDiskBoundary

/-! ### AffineDiskModelGeometry -/
section PortAffineDiskModelGeometry
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace AsymptoticSierksma

/-- The affine tensor section in its actual Euclidean target. -/
def affineSarkariaEuclideanMap {I C D : Type*} [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) (z : DeletedJoin I C) : EuclideanSpace ℝ (C × Option D) :=
  ∑ic : I × C,z.val.val ic • affineSarkariaEuclideanVertex x ic.1 ic.2

theorem affineSarkariaEuclideanMap_apply {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) (z : DeletedJoin I C) (c : C) (j : Option D) :
    affineSarkariaEuclideanMap x z (c,j)=affineSarkariaMap x z c j := by
  change (WithLp.linearEquiv 2 ℝ ((C × Option D) → ℝ)
    (∑ic : I × C,z.val.val ic • affineSarkariaEuclideanVertex x ic.1 ic.2)) (c,j)=_
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    WithLp.coe_linearEquiv,affineSarkariaEuclideanVertex,WithLp.ofLp_toLp,affineSarkariaMap]

theorem affineSarkariaEuclideanMap_eq_zero_iff {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) (z : DeletedJoin I C) :
    affineSarkariaEuclideanMap x z=0 ↔ affineSarkariaMap x z=0 := by
  constructor
  · intro h
    funext c j
    rw [←affineSarkariaEuclideanMap_apply,h]
    rfl
  · intro h
    ext cj
    rw [affineSarkariaEuclideanMap_apply,h]
    rfl

/-- The Euclidean tensor section is equivariant under arbitrary color
permutations, hence under the moving cyclic subgroup. -/
theorem affineSarkariaEuclideanMap_permute {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ) (e : Equiv.Perm C) (z : DeletedJoin I C) (c : C) (j : Option D) :
    affineSarkariaEuclideanMap x (permuteDeletedJoin I C e z) (c,j)=
      affineSarkariaEuclideanMap x z (e.symm c,j) := by
  simp only [affineSarkariaEuclideanMap_apply,affineSarkariaMap_eq_geometricTestMap,
    geometricTestMap_permute]

theorem affineSarkariaEuclideanVertex_mem_reduced {I C D : Type*}
    [Fintype C] [Nonempty C] [Fintype D]
    (x : I → D → ℝ) (i : I) (c : C) :
    affineSarkariaEuclideanVertex x i c ∈ affineEuclideanReducedSpace C (Option D) := by
  have hcard : (Fintype.card C : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero (α:=C)
  intro j
  change ∑c',affineSarkariaVertex x i c c' j=0
  simp only [affineSarkariaVertex,←Finset.mul_sum,Finset.sum_sub_distrib]
  simp [hcard]

theorem affineSarkariaEuclideanMap_mem_reduced {I C D : Type*}
    [Fintype I] [Fintype C] [Nonempty C] [Fintype D]
    (x : I → D → ℝ) (z : DeletedJoin I C) :
    affineSarkariaEuclideanMap x z ∈ affineEuclideanReducedSpace C (Option D) := by
  apply Submodule.sum_mem
  intro ic _
  exact Submodule.smul_mem _ _ (affineSarkariaEuclideanVertex_mem_reduced x ic.1 ic.2)

/-- The selected boundary section satisfies the geometric separation estimate
for every independent shift, using actual scores rather than a score premise. -/
theorem affineDisk_selected_boundary_estimate {I C F D J : Type*}
    [Fintype C] [AddGroup C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (s : Finset J) (pos : J → I)
    (v : J → affineEuclideanFixedSpace C F (Option D)) (a : J → C) (t : I → C)
    (weight : J → ℝ) (y : EuclideanSpace ℝ ((C ⊕ F) × Option D)) (M ε : ℝ)
    (hweight : ∀j∈s,0≤weight j) (hsum : ∑j∈s,weight j=1)
    (hM : ∀j∈s,∀c : C ⊕ F,‖affineSarkariaEuclideanVertex x (pos j) c‖≤M)
    (hmesh : ∀j∈s,‖y-(v j).val‖≤ε) :
    ⟪∑j∈s,weight j • affineSarkariaEuclideanVertex x (pos j)
      (affineDiskBoundaryColor x (pos j) (v j) (a j+t (pos j))),y⟫_ℝ≤M*ε := by
  exact affineDisk_boundary_section_estimate s
    (fun j => affineSarkariaEuclideanVertex x (pos j)
      (affineDiskBoundaryColor x (pos j) (v j) (a j+t (pos j))))
    (fun j => (v j).val) weight y M ε hweight hsum
    (fun j hj => hM j hj _) hmesh
    (fun j _ => affineDiskBoundaryColor_nonpos x (pos j) (v j) (a j+t (pos j)))

end AsymptoticSierksma
end
end PortAffineDiskModelGeometry

/-! ### AffineDiskAction -/
section PortAffineDiskAction
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

/-- Genuine orthogonal relabeling of the Euclidean color coordinates. -/
def affineEuclideanRelabel {C J : Type*} [Fintype C] [Fintype J]
    (e : Equiv.Perm C) : EuclideanSpace ℝ (C × J) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (C × J) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodCongr e (Equiv.refl _))

@[simp] theorem affineEuclideanRelabel_apply {C J : Type*} [Fintype C] [Fintype J]
    (e : Equiv.Perm C) (v : EuclideanSpace ℝ (C × J)) (c : C) (j : J) :
    affineEuclideanRelabel e v (c,j)=v (e.symm c,j) := rfl

theorem affineEuclideanRelabel_mem_reduced {C J : Type*} [Fintype C] [Fintype J]
    (e : Equiv.Perm C) (v : affineEuclideanReducedSpace C J) :
    affineEuclideanRelabel e v.val∈affineEuclideanReducedSpace C J := by
  intro j
  change (∑c,v.val (e.symm c,j))=0
  rw [Equiv.sum_comp e.symm (fun c=>v.val (c,j))]
  exact v.property j

def affineReducedRelabel {C J : Type*} [Fintype C] [Fintype J] (e : Equiv.Perm C) :
    affineEuclideanReducedSpace C J ≃ₗ[ℝ] affineEuclideanReducedSpace C J where
  toFun v := ⟨affineEuclideanRelabel e v.val,affineEuclideanRelabel_mem_reduced e v⟩
  invFun v := ⟨affineEuclideanRelabel e.symm v.val,affineEuclideanRelabel_mem_reduced e.symm v⟩
  left_inv v := by apply Subtype.ext; ext ⟨c,j⟩; simp
  right_inv v := by apply Subtype.ext; ext ⟨c,j⟩; simp
  map_add' v w := by apply Subtype.ext; exact (affineEuclideanRelabel e).map_add _ _
  map_smul' a v := by apply Subtype.ext; exact (affineEuclideanRelabel e).map_smul _ _

/-- The displayed fixed subspace is exactly the invariant part of the actual
reduced target under translation of the moving colors. -/
theorem affineEuclideanFixedSpace_iff {C F J : Type*}
    [Fintype C] [AddCommGroup C] [Fintype F] [Fintype J]
    (v : EuclideanSpace ℝ ((C ⊕ F) × J)) :
    v∈affineEuclideanFixedSpace C F J ↔
      v∈affineEuclideanReducedSpace (C ⊕ F) J ∧
        ∀t:C,affineEuclideanRelabel (affineDiskColorShift C F t) v=v := by
  constructor
  · rintro ⟨hsum,hfixed⟩
    refine ⟨hsum,?_⟩
    intro t
    ext ⟨c,j⟩
    cases c with
    | inl a => exact hfixed _ _ j
    | inr f => rfl
  · rintro ⟨hsum,hinv⟩
    refine ⟨hsum,?_⟩
    intro a b j
    have h := congrArg (fun w : EuclideanSpace ℝ ((C ⊕ F) × J) => w (Sum.inl b,j)) (hinv (b-a))
    simpa [affineEuclideanRelabel_apply,affineDiskColorShift] using h

/-- The decomposition intertwines the cyclic action with the reduced regular
action on the moving factor and the identity on the fixed factor. -/
theorem affineEuclideanSplit_equivariant {C F J : Type*}
    [Fintype C] [AddCommGroup C] [Fintype F] [Fintype J]
    (v : affineEuclideanReducedSpace (C ⊕ F) J) (t : C) :
    affineEuclideanSplit C F J (affineReducedRelabel (affineDiskColorShift C F t) v) =
      (affineReducedRelabel (Equiv.addRight t) (affineEuclideanSplit C F J v).1,
        (affineEuclideanSplit C F J v).2) := by
  apply Prod.ext
  · apply Subtype.ext
    ext ⟨c,j⟩
    change v.val (Sum.inl ((Equiv.addRight t).symm c),j) - (∑a:C,v.val (Sum.inl ((Equiv.addRight t).symm a),j))/(Fintype.card C:ℝ)=
      v.val (Sum.inl ((Equiv.addRight t).symm c),j) - (∑a:C,v.val (Sum.inl a,j))/(Fintype.card C:ℝ)
    rw [show (∑a:C,v.val (Sum.inl ((Equiv.addRight t).symm a),j))=(∑a:C,v.val (Sum.inl a,j)) from
      Equiv.sum_comp (Equiv.addRight t).symm (fun a=>v.val (Sum.inl a,j))]
  · apply Subtype.ext
    ext ⟨c,j⟩
    cases c <;> rfl

/-- Actual affine sections respect the same orthogonal color action. -/
theorem affineSarkariaEuclideanMap_equivariant {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ) (e : Equiv.Perm C) (z : DeletedJoin I C) :
    affineSarkariaEuclideanMap x (permuteDeletedJoin I C e z)=
      affineEuclideanRelabel e (affineSarkariaEuclideanMap x z) := by
  ext ⟨c,j⟩
  exact affineSarkariaEuclideanMap_permute x e z c j

end AsymptoticSierksma
end
end PortAffineDiskAction

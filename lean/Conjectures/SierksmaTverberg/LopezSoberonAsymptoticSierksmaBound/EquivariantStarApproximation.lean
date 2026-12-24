import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskGrid
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskGridSuspension
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineMixedNaturality
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantRefinement
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.SmallTargetCochains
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

/-! ### AffineDiskGridCube -/
section PortAffineDiskGridCube
noncomputable section
namespace AsymptoticSierksma

abbrev affineGridCubeSlots (L : ℕ) (V : Type*) : ℕ → Type _
  | 0 => V
  | q+1 => affineGridCubeSlots L V q × Fin (L+1)

def affineGridCubeMap (L : ℕ) {V W : Type*} (f : V → W) :
    (q : ℕ) → affineGridCubeSlots L V q → affineGridCubeSlots L W q
  | 0 => f
  | q+1 => Prod.map (affineGridCubeMap L f q) id

def affineGridCubePrism (L : ℕ) {V : Type*} : (q : ℕ) →
    OrderedListChain V →ₗ[ℤ] OrderedListChain (affineGridCubeSlots L V q)
  | 0 => LinearMap.id
  | q+1 => (affineGridIntervalPrism L _).comp (affineGridCubePrism L q)

theorem affineGridCubePrism_natural {V W : Type*} (L q : ℕ) (f : V → W) (c : OrderedListChain V) :
    orderedListChainMap (affineGridCubeMap L f q) (affineGridCubePrism L q c) =
      affineGridCubePrism L q (orderedListChainMap f c) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [affineGridCubePrism,LinearMap.comp_apply,affineGridCubeMap,affineGridIntervalPrism_natural,ih]

inductive AffineGridCubeSide (L : ℕ) (V : Type*) : (q : ℕ) →
    (affineGridCubeSlots L V q → affineGridCubeSlots L V (q+1)) → Prop
  | lo (q : ℕ) : AffineGridCubeSide L V q (gridEnd 0)
  | hi (q : ℕ) : AffineGridCubeSide L V q (gridEnd (Fin.last L))
  | lift {q : ℕ} (f : affineGridCubeSlots L V q → affineGridCubeSlots L V (q+1)) :
      AffineGridCubeSide L V q f → AffineGridCubeSide L V (q+1) (Prod.map f id)

def AffineGridCubeRelative (L : ℕ) {V M : Type*} [AddCommGroup M] : (q : ℕ) →
    (OrderedListChain (affineGridCubeSlots L V q) →ₗ[ℤ] M) → Prop
  | 0,_ => True
  | q+1,P => ∀ f, AffineGridCubeSide L V q f → ∀ c, P (orderedListChainMap f c) = 0

theorem affineGridCube_relative_slant {V M : Type*} [AddCommGroup M] (L q : ℕ)
    (P : OrderedListChain (affineGridCubeSlots L V q) →ₗ[ℤ] M) (hP : AffineGridCubeRelative L q P)
    (c : OrderedListChain V) :
    P (orderedListBoundary _ (affineGridCubePrism L q c)) =
      (-1:ℤ)^q • P (affineGridCubePrism L q (orderedListBoundary V c)) := by
  induction q with
  | zero => simp [affineGridCubePrism]
  | succ q ih =>
    let c' := affineGridCubePrism L q c
    have h := congrArg P (affineGridIntervalPrism_boundary L c')
    simp only [map_add,map_sub,hP _ (.lo q) c',hP _ (.hi q) c',sub_self,add_eq_zero_iff_eq_neg] at h
    have hside : AffineGridCubeRelative (V:=V) L q (P.comp (affineGridIntervalPrism L _)) := by
      cases q with
      | zero => trivial
      | succ q =>
        intro f hf d
        change P (affineGridIntervalPrism L _ (orderedListChainMap f d)) = 0
        rw [←affineGridIntervalPrism_natural]
        exact hP _ (.lift f hf) _
    change P (orderedListBoundary _ (affineGridIntervalPrism L _ c')) = _
    rw [h]
    have hs := ih (P.comp (affineGridIntervalPrism L _)) hside
    simp only [LinearMap.comp_apply] at hs
    dsimp [c']
    rw [hs]
    simp [affineGridCubePrism,pow_succ]

def affineGridCubeSuspension {V F : Type*} [Field F] {L m : ℕ} (b : Fin (L+1) → F)
    (u : TupleCochain F V m) : (q : ℕ) → TupleCochain F (affineGridCubeSlots L V q) (m+q)
  | 0 => u
  | q+1 => affineGridSuspension b (affineGridCubeSuspension b u q)

theorem affineGridCubePrism_homogeneous {V : Type*} {m : ℕ} (L q : ℕ) {c : OrderedListChain V}
    (hc : c ∈ homogeneousListChains V m) :
    affineGridCubePrism L q c ∈ homogeneousListChains (affineGridCubeSlots L V q) (m+q) := by
  induction q with
  | zero => exact hc
  | succ q ih => exact affineGridIntervalPrism_homogeneous ih

theorem affineGridCube_integrate_suspension {V F : Type*} [Field F] (L m q : ℕ)
    (b : Fin (L+1) → F) (hb : b (Fin.last L) - b 0 = 1) (u : TupleCochain F V m)
    (c : OrderedListChain V) (hc : c∈homogeneousListChains V m) :
    evalListCochain (tupleListCochain (m+q+1) (affineGridCubeSuspension b u q)) (affineGridCubePrism L q c) =
      affineCubeOrientationSign m q • evalListCochain (tupleListCochain (m+1) u) c := by
  induction q with
  | zero => simp [affineGridCubePrism,affineGridCubeSuspension,affineCubeOrientationSign]
  | succ q ih =>
    change evalListCochain (tupleListCochain _ (affineGridSuspension b (affineGridCubeSuspension b u q)))
      (affineGridIntervalPrism L _ (affineGridCubePrism L q c)) = _
    rw [affineGridInterval_integrate_suspension _ _ hb _ _ (affineGridCubePrism_homogeneous L q hc),ih,
      affineCubeOrientationSign,mul_smul]

/-- Slant the relative primitive along the actual signed chain of a grid of arbitrary fineness. -/
theorem affineGridCube_descend_relative_primitive {V F : Type*} [Field F] (L m q : ℕ)
    (b : Fin (L+1) → F) (hb : b (Fin.last L) - b 0 = 1) (u : TupleCochain F V m)
    (P : OrderedListChain (affineGridCubeSlots L V q) →ₗ[ℤ] F)
    (hside : AffineGridCubeRelative L q P) (c : OrderedListChain V) (hc : c∈homogeneousListChains V m)
    (hexact : evalListCochain (tupleListCochain (m+q+1) (affineGridCubeSuspension b u q))
      (affineGridCubePrism L q c) = P (orderedListBoundary _ (affineGridCubePrism L q c))) :
    evalListCochain (tupleListCochain (m+1) u) c =
      (affineCubeOrientationSign m q * (-1:ℤ)^q) • P (affineGridCubePrism L q (orderedListBoundary V c)) := by
  rw [affineGridCube_integrate_suspension _ _ _ _ hb _ _ hc,affineGridCube_relative_slant _ _ _ hside] at hexact
  rw [mul_smul,←hexact,←mul_smul,←sq,affineCubeOrientationSign_sq,one_smul]
end AsymptoticSierksma
end
end PortAffineDiskGridCube

/-! ### AffineDiskGridGeometry -/
section PortAffineDiskGridGeometry
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Faces of the actual grid triangulation are subfaces of the alternating
coordinate staircase simplices in adjacent grid cubes. -/
def gridComplex (L q : ℕ) : PreAbstractSimplicialComplex (Fin q→ Fin (L+1)) where
  faces := {t | t.Nonempty ∧ ∃a:Fin q→ Fin L,∃σ:Equiv.Perm (Fin q),
    t⊆Finset.univ.image (gridPathVertex a σ)}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1,?_⟩
    intro s hst hs
    obtain ⟨a,σ,h⟩ := ht.2
    exact ⟨hs,a,σ,hst.trans h⟩

/-- Literal boundary condition: one physical coordinate is constantly an
endpoint of the full grid. It is inherited by every nonempty subface. -/
def GridBoundaryFace {L q : ℕ} (t : Finset (Fin q→ Fin (L+1))) : Prop :=
  ∃i:Fin q,(∀v∈t,(v i).val=0) ∨ (∀v∈t,(v i).val=L)

def gridBoundaryComplex (L q : ℕ) : PreAbstractSimplicialComplex (Fin q→ Fin (L+1)) where
  faces := {t | t∈gridComplex L q ∧ GridBoundaryFace t}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1.1,?_⟩
    intro s hst hs
    refine ⟨((gridComplex L q).isRelLowerSet_faces ht.1).2 hst hs,?_⟩
    obtain ⟨i,hi⟩ := ht.2
    refine ⟨i,?_⟩
    rcases hi with h | h
    · exact Or.inl (fun v hv=>h v (hst hv))
    · exact Or.inr (fun v hv=>h v (hst hv))

/-- Parity rank is injective on every actual grid simplex. -/
theorem gridRank_injOn {L q : ℕ} (t : Finset (Fin q→ Fin (L+1)))
    (ht : t∈gridComplex L q) : Set.InjOn gridRank (t : Set (Fin q→ Fin (L+1))) := by
  classical
  obtain ⟨a,σ,hsub⟩ := ht.2
  intro u hu v hv he
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp (hsub hu)
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (hsub hv)
  simp only [gridPathVertex_rank] at he
  exact congrArg (gridPathVertex a σ) (Fin.ext he)

theorem gridComplex_card_le {L q : ℕ} (t : Finset (Fin q→ Fin (L+1)))
    (ht : t∈gridComplex L q) : t.card≤q+1 := by
  classical
  have hsub : t.image gridRank⊆Finset.range (q+1) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (gridRank_le v))
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_image_of_injOn (gridRank_injOn t ht),Finset.card_range] using hc

/-- Every fine staircase has the manuscript's exact positions0,...,q. -/
theorem gridComplex_top_order {L q : ℕ} (t : Finset (Fin q→ Fin (L+1)))
    (ht : t∈gridComplex L q) (hc : t.card=q+1) :
    ∃e:Fin (q+1)≃t,∀j,gridRank (e j).val=j.val := by
  classical
  let f : t→ Fin (q+1) := fun v=>⟨gridRank v.val,Nat.lt_succ_of_le (gridRank_le v.val)⟩
  have hf : Function.Injective f := by
    intro u v h
    exact Subtype.ext (gridRank_injOn t ht u.property v.property (congrArg Fin.val h))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simpa using hc⟩)
  exact ⟨e.symm,fun j=>congrArg Fin.val (e.apply_symm_apply j)⟩

/-- Sup-norm mesh bound for actual fine staircase simplices. -/
theorem gridComplex_mesh {L q : ℕ} (hL : 0<L) (t : Finset (Fin q→ Fin (L+1)))
    (ht : t∈gridComplex L q) : Metric.diam (gridPoint '' (t : Set (Fin q→ Fin (L+1))))≤2/L := by
  classical
  obtain ⟨a,σ,hsub⟩ := ht.2
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp (hsub hv)
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (hsub hw)
  exact (dist_pi_le_iff (by positivity)).mpr
    (fun i=>gridCorner_coordinate_dist hL a (gridPathSubset σ s) (gridPathSubset σ t) i)

theorem gridPoint_norm_le {L q : ℕ} (hL : 0<L) (v : Fin q→ Fin (L+1)) :
    ‖gridPoint v‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  exact abs_le.mpr (gridPoint_coordinate_bounds hL v i)

/-- The entire physical realization of a boundary face lies on the sup-norm
unit sphere, including points with zero barycentric coefficients. -/
theorem gridBoundary_hull_norm {L q : ℕ} (hL : 0<L)
    (t : Finset (Fin q→ Fin (L+1))) (ht : GridBoundaryFace t)
    (y : Fin q→ℝ) (hy : y∈convexHull ℝ (gridPoint '' (t : Set (Fin q→ Fin (L+1))))) : ‖y‖=1 := by
  have hy_le : ‖y‖≤1 := by
    have hsub : gridPoint '' (t : Set (Fin q→ Fin (L+1))) ⊆ Metric.closedBall (0 : Fin q→ℝ) 1 := by
      rintro _ ⟨v,hv,rfl⟩
      simpa using gridPoint_norm_le hL v
    have hh := convexHull_min hsub (convex_closedBall (0 : Fin q→ℝ) 1) hy
    simpa using hh
  obtain ⟨i,hi⟩ := ht
  have hLp : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
  have hconv (a : ℝ) : Convex ℝ {y : Fin q→ℝ | y i = a} := by
    intro u hu v hv a' b' ha hb hab
    change a'*u i+b'*v i=a
    rw [hu,hv,←add_mul,hab,one_mul]
  have hcoord : y i=1 ∨ y i = -1 := by
    rcases hi with h | h
    · right
      apply convexHull_min ?_ (hconv (-1)) hy
      rintro _ ⟨v,hv,rfl⟩
      simp [gridPoint,h v hv]
    · left
      apply convexHull_min ?_ (hconv 1) hy
      rintro _ ⟨v,hv,rfl⟩
      norm_num [gridPoint,h v hv,hLp]
  have hnorm := norm_le_pi_norm y i
  have hy_ge : 1≤‖y‖ := by rcases hcoord with h | h <;> simpa [h] using hnorm
  exact le_antisymm hy_le hy_ge

/-- A boundary face omits at least one extreme rank, so every product with
it maps into a proper output skeleton. -/
theorem gridBoundary_rank_extreme {L q : ℕ}
    (t : Finset (Fin q→ Fin (L+1))) (ht : GridBoundaryFace t) :
    (∀v∈t,gridRank v<q) ∨ (∀v∈t,0<gridRank v) := by
  classical
  obtain ⟨i,hi⟩ := ht
  have hzero (v : Fin q→ Fin (L+1)) (h : (v i).val % 2=0) : gridRank v<q := by
    have hsum := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun j:Fin q=>(v j).val % 2) (g := fun _=>1)
      (fun j _=>by omega) ⟨i,Finset.mem_univ i,by omega⟩
    simpa [gridRank] using hsum
  have hone (v : Fin q→ Fin (L+1)) (h : (v i).val % 2=1) : 0<gridRank v := by
    have hh := Finset.single_le_sum (f := fun j:Fin q=>(v j).val % 2)
      (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    change (v i).val % 2≤gridRank v at hh
    omega
  rcases hi with h | h
  · exact Or.inl (fun v hv=>hzero v (by simp [h v hv]))
  · by_cases hL : L % 2=0
    · exact Or.inl (fun v hv=>hzero v (by simp [h v hv,hL]))
    · exact Or.inr (fun v hv=>hone v (by rw [h v hv];omega))

end AsymptoticSierksma
end
end PortAffineDiskGridGeometry

/-! ### AffineDiskGridSupport -/
section PortAffineDiskGridSupport
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The base vertex in the literal nested product used by the signed prism. -/
def gridCubeBase (L : ℕ) {V : Type*} : (q : ℕ) → affineGridCubeSlots L V q → V
  | 0 => id
  | q+1 => fun v=>gridCubeBase L q v.1

/-- Flatten the disk coordinates in their order of interval insertion. -/
def gridCubeCoordinates (L : ℕ) {V : Type*} :
    (q : ℕ) → affineGridCubeSlots L V q → Fin q→ Fin (L+1)
  | 0 => fun _=>Fin.elim0
  | q+1 => fun v=>Fin.snoc (gridCubeCoordinates L q v.1) v.2

@[simp] theorem gridCubeCoordinates_rank_succ {L q : ℕ} {V : Type*}
    (v : affineGridCubeSlots L V (q+1)) :
    gridRank (gridCubeCoordinates L (q+1) v)=
      gridRank (gridCubeCoordinates L q v.1)+v.2.val % 2 := by
  simp [gridCubeCoordinates,gridRank,Fin.sum_univ_castSucc]

/-- An explicit recursive staircase tuple. This records only which real
adjacent grid edge and which ordinary prism insertion generated the tuple. -/
def GridPrismTuple {V : Type*} {m : ℕ} (L : ℕ) (x : Fin (m+1)→ V) :
    (q : ℕ) → (Fin (m+q+1)→ affineGridCubeSlots L V q) → Prop
  | 0,w => w=x
  | q+1,w => ∃u:Fin (m+q+1)→ affineGridCubeSlots L V q,
      GridPrismTuple L x q u ∧ ∃a:Fin L,∃j:Fin (m+q+1),
        w=Prod.map id (gridEdgeMap a) ∘ affineIntervalPrismVertex u j

/-- Every nonzero word in the actual signed grid prism has an explicit
staircase construction. Cancellation can only remove words from this set. -/
theorem affineGridCubePrism_supported {V : Type*} {m : ℕ}
    (L q : ℕ) (x : Fin (m+1)→ V) :
    affineGridCubePrism L q (Finsupp.single (List.ofFn x) 1) ∈
      Finsupp.supported ℤ ℤ {l | ∃w:Fin (m+q+1)→ affineGridCubeSlots L V q,
        GridPrismTuple L x q w ∧ l=List.ofFn w} := by
  classical
  induction q with
  | zero => exact Finsupp.single_mem_supported ℤ _ ⟨x,rfl,rfl⟩
  | succ q ih =>
    change affineGridIntervalPrism L _ (affineGridCubePrism L q _)∈_
    apply orderedListMap_mem_of_supported _ _ _ _ ih
    rintro l ⟨u,hu,rfl⟩
    simp only [affineGridIntervalPrism_apply,affinePrismOperator_single,one_smul,
      affinePrismWord_eq_staircase,map_sum,map_smul,orderedListChainMap_single,List.map_ofFn]
    apply Submodule.sum_mem
    intro a _
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Finsupp.single_mem_supported ℤ _ ⟨_,⟨u,hu,a,j,rfl⟩,rfl⟩

/-- Extracting a simplex from a nonzero coefficient uses actual support,
not a formal symbol for a possible geometric cell. -/
theorem affineGridCubePrism_support_word {V : Type*} {m : ℕ}
    (L q : ℕ) (x : Fin (m+1)→ V) (l : List (affineGridCubeSlots L V q))
    (hl : l∈(affineGridCubePrism L q (Finsupp.single (List.ofFn x) 1)).support) :
    ∃w:Fin (m+q+1)→ affineGridCubeSlots L V q,GridPrismTuple L x q w ∧ l=List.ofFn w :=
  (Finsupp.mem_supported ℤ _).mp (affineGridCubePrism_supported L q x) hl

/-- At each vertex of every actually generated staircase, base position
plus the global parity rank is exactly its output position. -/
theorem GridPrismTuple_position_rank {V : Type*} {L m q : ℕ}
    {x : Fin (m+1)→ V} {w : Fin (m+q+1)→ affineGridCubeSlots L V q}
    (hw : GridPrismTuple L x q w) (pos : V→ℕ) (hx : ∀i,pos (x i)=i.val) :
    ∀j,pos (gridCubeBase L q (w j))+gridRank (gridCubeCoordinates L q (w j))=j.val := by
  induction q with
  | zero =>
    subst w
    intro j
    simpa [gridCubeBase,gridCubeCoordinates,gridRank] using hx j
  | succ q ih =>
    obtain ⟨u,hu,a,j,rfl⟩ := hw
    have hu' := ih hu
    intro t
    by_cases ht : t.val≤j.val
    · simp only [Function.comp_apply,affineIntervalPrismVertex,dif_pos ht,Prod.map_apply,
        id_eq,gridCubeBase,gridCubeCoordinates_rank_succ,gridEdgeMap,ite_true,
        gridEvenEndpoint_parity,add_zero]
      exact hu' ⟨t.val,by omega⟩
    · simp only [Function.comp_apply,affineIntervalPrismVertex,dif_neg ht,Prod.map_apply,
        id_eq,gridCubeBase,gridCubeCoordinates_rank_succ,gridEdgeMap,one_ne_zero,ite_false,
        gridOddEndpoint_parity]
      have hh := hu' ⟨t.val-1,by omega⟩
      simp only [Fin.val_mk] at hh
      change pos (gridCubeBase L q (u _)) + (gridRank (gridCubeCoordinates L q (u _))+1)=t.val
      omega

/-- A staircase word based on distinct positions has distinct output vertices. -/
theorem GridPrismTuple_injective {V : Type*} {L m q : ℕ}
    {x : Fin (m+1)→ V} {w : Fin (m+q+1)→ affineGridCubeSlots L V q}
    (hw : GridPrismTuple L x q w) (pos : V→ℕ) (hx : ∀i,pos (x i)=i.val) :
    Function.Injective w := by
  intro i j h
  have hi := GridPrismTuple_position_rank hw pos hx i
  have hj := GridPrismTuple_position_rank hw pos hx j
  rw [h] at hi
  exact Fin.ext (hi.symm.trans hj)

end AsymptoticSierksma
end
end PortAffineDiskGridSupport

/-! ### AffineDiskGridCupBridge -/
section PortAffineDiskGridCupBridge
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {F V : Type*} [Field F] {L m : ℕ}

/-- Pull back the moving factor to the actual nested grid-product vertices. -/
def affineGridBaseCochain (q : ℕ) (u : TupleCochain F V m) :
    TupleCochain F (affineGridCubeSlots L V q) m :=
  fun c=>u (fun i=>gridCubeBase L q (c i))

/-- The fixed reference on the same vertices, with the insertion order of
the actual signed grid prism. -/
def affineGridCoordinateCochain (q : ℕ) (b : Fin (L+1)→ F) :
    TupleCochain F (affineGridCubeSlots L V q) q :=
  affineCoordinateCup q (fun i v=>b (gridCubeCoordinates L q v i))

/-- An exact pointwise formula for every tuple, including all degenerate
tuples, for the iterated interval suspension. -/
theorem affineGridCubeSuspension_eq_prod (b : Fin (L+1)→ F) (u : TupleCochain F V m)
    (q : ℕ) (c : Fin (m+q+1)→ affineGridCubeSlots L V q) :
    affineGridCubeSuspension b u q c=
      u (fun i=>gridCubeBase L q (c ⟨i.val,by omega⟩)) *
      ∏j:Fin q,
        (b (gridCubeCoordinates L q (c ⟨m+j.val+1,by omega⟩) j)-
         b (gridCubeCoordinates L q (c ⟨m+j.val,by omega⟩) j)) := by
  induction q with
  | zero => simp [affineGridCubeSuspension,gridCubeBase]
  | succ q ih =>
    rw [affineGridCubeSuspension,affineGridSuspension,ih,Fin.prod_univ_castSucc]
    simp only [gridCubeBase,gridCubeCoordinates,Fin.snoc_castSucc,Fin.snoc_last,
      Fin.val_castSucc,Fin.val_last,Fin.val_castSucc,mul_assoc]
    rfl

/-- The actual iterated suspension is precisely the single mixed AW cup
used in the geometric relative primitive, in every dimension including q=0. -/
theorem affineGridCubeSuspension_eq_cup (b : Fin (L+1)→ F) (u : TupleCochain F V m)
    (q : ℕ) :
    affineGridCubeSuspension b u q=
      tupleCup (affineGridBaseCochain (L:=L) q u) (affineGridCoordinateCochain (V:=V) q b) := by
  funext c
  rw [affineGridCubeSuspension_eq_prod]
  unfold tupleCup affineGridBaseCochain affineGridCoordinateCochain affineCoordinateCup
  apply congrArg₂ (·*·)
  · congr 1
    funext i
    apply congrArg (gridCubeBase L q)
    apply congrArg c
    apply Fin.ext
    simp
  · apply Finset.prod_congr rfl
    intro j hj
    congr 2

/-- Equality of actual list cochains, with the same degree filter on every
word. This can be substituted directly into the signed-grid slant formula. -/
theorem affineGridCubeSuspension_list_eq_cup (b : Fin (L+1)→ F)
    (u : TupleCochain F V m) (q : ℕ) (l : List (affineGridCubeSlots L V q)) :
    tupleListCochain (m+q+1) (affineGridCubeSuspension b u q) l=
      tupleListCochain (m+q+1)
        (tupleCup (affineGridBaseCochain (L:=L) q u) (affineGridCoordinateCochain (V:=V) q b)) l := by
  rw [affineGridCubeSuspension_eq_cup]

end AsymptoticSierksma
end
end PortAffineDiskGridCupBridge

/-! ### AffineDiskMixedGridReference -/
section PortAffineDiskMixedGridReference
noncomputable section
namespace AsymptoticSierksma

/-- The simplified-degree moving tuple is the exact actual uniform list
family, in every degree and on lists with repeated vertices as well. -/
theorem affineMovingTupleProduct_list {V:Type*} (p n:ℕ) [Fact p.Prime]
    (label:Fin (n+1)→ V→ ZMod p) (l:List V) :
    tupleListCochain (2*n+2+1) (affineMovingTupleProduct p n label) l=
      uniformListCup 1 (n+1) (fun j=>carryTupleFactor p (label j)) l := by
  by_cases hl:l.length=2*n+3
  · obtain ⟨c,rfl⟩:=exists_ofFn_of_length l hl
    rw [tupleListCochain_ofFn]
    exact (affineMovingTupleProduct_ofFn p n label c).symm
  · have hl':l.length≠(1+1)*(n+1)+1:=by omega
    simp [tupleListCochain,uniformListCup,hl,hl']

/-- The reference used by the geometric chart construction is literally
the iterated signed-grid suspension used in the disk integration. -/
theorem affineMixedListReference_grid {V:Type*} (p n q L:ℕ) [Fact p.Prime]
    (label:Fin (n+1)→ V→ ZMod p) (b:Fin (L+1)→ ZMod p)
    (w:List (affineGridCubeSlots L V (q+1))) :
    affineMixedListReference p n q
      (fun j v=>label j (gridCubeBase L (q+1) v))
      (fun i v=>b (gridCubeCoordinates L (q+1) v i)) w=
      tupleListCochain ((2*n+2)+(q+1)+1)
        (affineGridCubeSuspension b (affineMovingTupleProduct p n label) (q+1)) w := by
  rw [affineGridCubeSuspension_eq_cup]
  unfold affineMixedListReference
  congr 1
  funext c
  unfold tupleCup affineGridBaseCochain affineGridCoordinateCochain
  apply congrArg₂ (·*·)
  · exact (affineMovingTupleProduct_map p n label (gridCubeBase L (q+1))
      (tupleSegment c 0 (2*n+2) (by omega))).symm
  · rfl

end AsymptoticSierksma
end
end PortAffineDiskMixedGridReference

/-! ### SimplexStarCovers -/
section PortSimplexStarCovers
/-! A single finite refinement adapted simultaneously to all local charts. -/

noncomputable section
namespace AsymptoticSierksma
section Metric
variable {V X : Type*} [PseudoMetricSpace X]

/-- Union of the discrete stars of all vertices of one simplex. -/
def simplexVertexStar (K : PreAbstractSimplicialComplex V) (x : V→ X) (s : Finset V) : Set X :=
  ⋃v∈s,discreteVertexStar K x v

theorem simplexVertexStar_nonempty (K : PreAbstractSimplicialComplex V) (x : V→ X)
    (s : Finset V) (hs : s∈K) : (simplexVertexStar K x s).Nonempty := by
  obtain ⟨v,hv⟩ := (K.isRelLowerSet_faces hs).1
  exact ⟨x v,Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,⟨s,hs,hv,v,hv,rfl⟩⟩⟩⟩

/-- Each point of the union is within twice the mesh of any fixed face vertex. -/
theorem simplexVertexStar_dist_le (K : PreAbstractSimplicialComplex V) (x : V→ X)
    (D : ℝ) (hmesh : ∀s∈K,Metric.diam (x '' (s : Set V))≤D)
    (s : Finset V) (hs : s∈K) (v : V) (hv : v∈s)
    (z : X) (hz : z∈simplexVertexStar K x s) : dist z (x v)≤2*D := by
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hu,hz⟩ := Set.mem_iUnion.mp hu
  have hzu := discreteVertexStar_dist_le K x D hmesh u z hz
  have huv := (Metric.dist_le_diam_of_mem ((s.finite_toSet.image x).isBounded)
    (Set.mem_image_of_mem x hu) (Set.mem_image_of_mem x hv)).trans (hmesh s hs)
  have ht := dist_triangle z (x u) (x v)
  linarith

/-- The union has diameter at most four times the mesh. -/
theorem simplexVertexStar_diam_le (K : PreAbstractSimplicialComplex V) (x : V→ X)
    (D : ℝ) (hD : 0≤D) (hmesh : ∀s∈K,Metric.diam (x '' (s : Set V))≤D)
    (s : Finset V) (hs : s∈K) : Metric.diam (simplexVertexStar K x s)≤4*D := by
  obtain ⟨v,hv⟩ := (K.isRelLowerSet_faces hs).1
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro z hz w hw
  have hz' := simplexVertexStar_dist_le K x D hmesh s hs v hv z hz
  have hw' := simplexVertexStar_dist_le K x D hmesh s hs v hv w hw
  have ht := dist_triangle z (x v) w
  rw [dist_comm (x v) w] at ht
  linarith
end Metric

section Actual
variable (I C D : Type*) [Fintype I] [Fintype C] [Fintype D]
  [Nonempty I] [Nontrivial C]

/-- Every face of one actual finite refinement has all its vertex stars in
one cover member. The cover can index both a character and a polygon star. -/
theorem exists_zeroFree_refinement_simplexStars {J : Type*}
    (f : RealSimplex I→ D→ℝ)
    (U : J→ Set {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (hopen : ∀j,IsOpen (U j)) (hcover : (⋃j,U j)=Set.univ) :
    ∃r,∀s∈((zeroFreeGeometricComplex I C D f).iterate r).complex,
      ∃j,∀v∈s,discreteVertexStar ((zeroFreeGeometricComplex I C D f).iterate r).complex
        (zeroFreeRefinementVertex I C D f r) v⊆U j := by
  obtain ⟨ε,hε,hsmall⟩ := CompactSpace.lebesgue_number_lemma U hopen hcover
  obtain ⟨r,hr⟩ := exists_zeroFree_refinement_mesh_lt I C D f (ε/4) (by positivity)
  let K := (zeroFreeGeometricComplex I C D f).iterate r
  let x := zeroFreeRefinementVertex I C D f r
  have hmesh : ∀s∈K.complex,Metric.diam (x '' (s : Set K.Vertex))≤ε/4 := by
    intro s hs
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [zeroFreeRefinementVertex_dist]
    exact (Metric.dist_le_diam_of_mem ((s.finite_toSet.image K.point).isBounded)
      ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩).trans (hr s hs).le
  refine ⟨r,?_⟩
  intro s hs
  have hdiam : Metric.diam (simplexVertexStar K.complex x s)≤ε := by
    convert simplexVertexStar_diam_le K.complex x (ε/4) (by positivity) hmesh s hs using 1
    ring
  obtain ⟨j,hj⟩ := hsmall _ (simplexVertexStar_nonempty K.complex x s hs) hdiam
  refine ⟨j,fun v hv z hz=>hj ?_⟩
  exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,hz⟩⟩
end Actual
end AsymptoticSierksma
end
end PortSimplexStarCovers

/-! ### AffineDiskRefinedCover -/
section PortAffineDiskRefinedCover
noncomputable section
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem FiniteGeometricComplex.exists_positive_iterate_mesh_lt (K : FiniteGeometricComplex E)
    (N : ℕ) (D : ℝ) (hD : 0≤D)
    (hcard : ∀ s ∈ K.complex, s.card≤N+1)
    (hmesh : ∀ s ∈ K.complex, Metric.diam (K.point '' (s : Set K.Vertex))≤D)
    (ε : ℝ) (hε : 0<ε) :
    ∃ r, 0<r ∧ ∀ s ∈ (K.iterate r).complex,
      Metric.diam ((K.iterate r).point '' (s : Set (K.iterate r).Vertex))<ε := by
  have hq0 : 0≤(N:ℝ)/(N+1) := by positivity
  have hq1 : (N:ℝ)/(N+1)<1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  have hlim : Filter.Tendsto (fun r : ℕ => ((N:ℝ)/(N+1))^r*D)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const D
  have hev : ∀ᶠ r : ℕ in Filter.atTop, ((N:ℝ)/(N+1))^r*D<ε :=
    (tendsto_order.mp hlim).2 ε hε
  obtain ⟨r,hr,hpos⟩ := (hev.and (Filter.eventually_gt_atTop 0)).exists
  exact ⟨r,hpos,fun s hs => ((K.iterate_card_mesh N D hD hcard hmesh r).2 s hs).trans_lt hr⟩
/-- A common actual centroid subdivision subordinate to any open cover of
the original finite union of closed simplices. Unused vertices are allowed. -/
theorem finiteGeometricCarrier_refine_stars_pos {J : Type*} (K : FiniteGeometricComplex E)
    (U : J → Set E) (hop : ∀ j, IsOpen (U j)) (hc : finiteGeometricCarrier K ⊆ ⋃ j, U j) :
    ∃ r, 0<r ∧ ∀ s∈(K.iterate r).complex, ∃ j, ∀ v∈s,
      discreteVertexStar (K.iterate r).complex (K.iterate r).point v ⊆ U j := by
  classical
  obtain ⟨ε,hε,hsmall⟩ := lebesgue_number_lemma_of_metric (finiteGeometricCarrier_compact K) hop hc
  let T := Set.range K.point
  have hT : Bornology.IsBounded T := (Set.finite_range K.point).isBounded
  obtain ⟨r,hpos,hr⟩ := K.exists_positive_iterate_mesh_lt (Fintype.card K.Vertex) (Metric.diam T)
    Metric.diam_nonneg (fun s _ => (Finset.card_le_univ s).trans (Nat.le_succ _))
    (fun s _ => Metric.diam_mono (Set.image_subset_range K.point _) hT) (ε/4) (by positivity)
  refine ⟨r,hpos,?_⟩
  intro s hs
  obtain ⟨w,hw⟩ := ((K.iterate r).complex.isRelLowerSet_faces hs).1
  obtain ⟨t,ht,hsub⟩ := iterate_closedFace_carrier K r s hs
  have hmem : (K.iterate r).point w ∈ finiteGeometricCarrier K :=
    Set.mem_iUnion.mpr ⟨⟨t,ht⟩,hsub (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hw))⟩
  obtain ⟨j,hj⟩ := hsmall _ hmem
  refine ⟨j,?_⟩
  intro v hv z hz
  apply hj
  have hdist := simplexVertexStar_dist_le (K.iterate r).complex (K.iterate r).point (ε/4)
    (fun a ha => (hr a ha).le) s hs w hw z (Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,hz⟩⟩)
  change dist z _ < ε
  linarith

/-- A common actual centroid subdivision subordinate to any open cover of
the original finite union of closed simplices. Unused vertices are allowed. -/
theorem finiteGeometricCarrier_refine_stars {J : Type*} (K : FiniteGeometricComplex E)
    (U : J → Set E) (hop : ∀ j, IsOpen (U j)) (hc : finiteGeometricCarrier K ⊆ ⋃ j, U j) :
    ∃ r, ∀ s∈(K.iterate r).complex, ∃ j, ∀ v∈s,
      discreteVertexStar (K.iterate r).complex (K.iterate r).point v ⊆ U j := by
  obtain ⟨r,_,hr⟩ := finiteGeometricCarrier_refine_stars_pos K U hop hc
  exact ⟨r,hr⟩

/-- Star containment for relatively open charts on an open part of a target.
Only the finite geometric carrier needs to map to that open part. -/
theorem finiteGeometricCarrier_refine_relative_stars {J : Type*} (K : FiniteGeometricComplex E)
    (S : Set E) (hS : IsOpen S) (hKS : finiteGeometricCarrier K ⊆ S)
    (U : J → Set S) (hop : ∀ j, IsOpen (U j)) (hc : (⋃ j, U j) = Set.univ) :
    ∃ r, ∀ s∈(K.iterate r).complex, ∃ j, ∀ v∈s,
      discreteVertexStar (K.iterate r).complex (K.iterate r).point v ⊆ Subtype.val '' U j := by
  apply finiteGeometricCarrier_refine_stars K _ (fun j => hS.isOpenMap_subtype_val _ (hop j))
  intro x hx
  have mem : (⟨x,hKS hx⟩ : S) ∈ ⋃ j, U j := by rw [hc];trivial
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem
  exact Set.mem_iUnion.mpr ⟨j,⟨⟨x,hKS hx⟩,hj,rfl⟩⟩
end AsymptoticSierksma
end
end PortAffineDiskRefinedCover

/-! ### CoverSubcomplexSelectors -/
section PortCoverSubcomplexSelectors
/-!
# Invariant subcomplexes and total chart selectors

A combined finite open cover is converted to subcomplexes on the unchanged
ambient vertex type. Whole-carrier containment supplies allowed labels at
good vertices; labels elsewhere are unrestricted. Equivariant choice on the
free source then gives actual simplicial maps on each chart subcomplex.
-/

noncomputable section
namespace AsymptoticSierksma

/-- A vertex is good for a chart when its entire carrier fits inside one
member of that chart's finite target-star cover. -/
def coverVertexGood {J C V X : Type*} (carrier : V→ Set X) (U : J→ C→ Set X)
    (j : J) (v : V) : Prop := ∃c,carrier v⊆U j c

/-- The chart subcomplex uses the same ambient vertices and exactly those
original faces all of whose vertices have a chart-star label. -/
def coverSubcomplex {J C V X : Type*} (K : PreAbstractSimplicialComplex V)
    (carrier : V→ Set X) (U : J→ C→ Set X) (j : J) : PreAbstractSimplicialComplex V where
  faces := {s | s∈K ∧ ∀v∈s,coverVertexGood carrier U j v}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨(K.isRelLowerSet_faces hs.1).1,?_⟩
    intro t hts ht
    exact ⟨(K.isRelLowerSet_faces hs.1).2 hts ht,fun v hv=>hs.2 v (hts hv)⟩

@[simp] theorem mem_coverSubcomplex {J C V X : Type*} (K : PreAbstractSimplicialComplex V)
    (carrier : V→ Set X) (U : J→ C→ Set X) (j : J) (s : Finset V) :
    s∈coverSubcomplex K carrier U j ↔ s∈K ∧ ∀v∈s,coverVertexGood carrier U j v := Iff.rfl

/-- A combined-cover carrier bound implies that these subcomplexes cover
all original faces, not only their vertices. -/
theorem coverSubcomplex_covers {J C V X : Type*} (K : PreAbstractSimplicialComplex V)
    (carrier : V→ Set X) (U : J→ C→ Set X)
    (hcover : ∀s∈K,∃j,∃c,∀v∈s,carrier v⊆U j c) :
    ∀s∈K,∃j,s∈coverSubcomplex K carrier U j := by
  intro s hs
  obtain ⟨j,c,hjc⟩ := hcover s hs
  exact ⟨j,hs,fun v hv=>⟨c,hjc v hv⟩⟩

section Action
variable {G J C V X : Type*} [Group G] [MulAction G V] [MulAction G C]
variable [DecidableEq V] [DecidableEq C]
variable (carrier : V→ Set X) (U : J→ C→ Set X)
variable (htransport : ∀(j:J)(g:G)(v:V)(c:C),
  carrier v⊆U j c → carrier (g•v)⊆U j (g•c))
include htransport

omit [DecidableEq V] [DecidableEq C] in
theorem coverVertexGood_smul_iff (j : J) (g : G) (v : V) :
    coverVertexGood carrier U j (g•v) ↔ coverVertexGood carrier U j v := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨g⁻¹•c,?_⟩
    simpa only [inv_smul_smul] using htransport j g⁻¹ (g•v) c hc
  · rintro ⟨c,hc⟩
    exact ⟨g•c,htransport j g v c hc⟩

omit [DecidableEq C] in
theorem coverSubcomplex_stable (K : PreAbstractSimplicialComplex V)
    (hK : ∀(g:G)(s:Finset V),s∈K→ s.image (g•·)∈K)
    (j : J) (g : G) (s : Finset V) (hs : s∈coverSubcomplex K carrier U j) :
    s.image (g•·)∈coverSubcomplex K carrier U j := by
  classical
  refine ⟨hK g s hs.1,?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  exact (coverVertexGood_smul_iff carrier U htransport j g w).mpr (hs.2 w hw)

/-- Total equivariant chart labels exist on a free source. Vertices outside
the chart subcomplex may carry arbitrary labels; labels on its vertices obey
the actual whole-carrier containment condition. -/
theorem exists_equivariant_cover_labels [Nonempty C]
    (hfree : ∀(g:G)(v:V),g•v=v→ g=1) :
    ∃a:J→ V→ C,
      (∀j v,coverVertexGood carrier U j v→ carrier v⊆U j (a j v)) ∧
      ∀j (g:G) v,a j (g•v)=g•a j v := by
  classical
  have hex (j:J) : ∃a:V→ C,
      (∀v,coverVertexGood carrier U j v→ carrier v⊆U j (a v)) ∧
      ∀(g:G) v,a (g•v)=g•a v := by
    apply exists_equivariant_choice hfree
      (fun v=>{c | coverVertexGood carrier U j v→ carrier v⊆U j c})
    · intro v
      by_cases hv:coverVertexGood carrier U j v
      · obtain ⟨c,hc⟩ := hv
        exact ⟨c,fun _=>hc⟩
      · exact ⟨Classical.choice ‹Nonempty C›,fun h=>(hv h).elim⟩
    · intro g v c hc hgv
      exact htransport j g v c (hc ((coverVertexGood_smul_iff carrier U htransport j g v).mp hgv))
  choose a ha hequiv using hex
  exact ⟨a,ha,hequiv⟩

/-- Whole-carrier labels give genuine simplicial maps on the chart
subcomplexes. The only target hypothesis is its common-star face criterion. -/
theorem exists_equivariant_cover_simplicial_maps [Nonempty C]
    (hfree : ∀(g:G)(v:V),g•v=v→ g=1)
    (K : PreAbstractSimplicialComplex V) (N : J→ PreAbstractSimplicialComplex C)
    (hcommon : ∀s∈K,∃x,∀v∈s,x∈carrier v)
    (hnerve : ∀j (s:Finset C),s.Nonempty→∀x,
      (∀c∈s,x∈U j c)→ s∈N j) :
    ∃a:J→ V→ C,
      (∀j v,coverVertexGood carrier U j v→ carrier v⊆U j (a j v)) ∧
      (∀j (g:G) v,a j (g•v)=g•a j v) ∧
      ∀j s,s∈coverSubcomplex K carrier U j→ s.image (a j)∈N j := by
  classical
  obtain ⟨a,ha,hequiv⟩ := exists_equivariant_cover_labels carrier U htransport hfree
  refine ⟨a,ha,hequiv,?_⟩
  intro j s hs
  obtain ⟨x,hx⟩ := hcommon s hs.1
  apply hnerve j (s.image (a j))
    (Finset.image_nonempty.mpr ((K.isRelLowerSet_faces hs.1).1)) x
  intro c hc
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
  exact ha j v (hs.2 v hv) (hx v hv)

end Action

/-- The selected chart may carry its own character action on target labels. -/
theorem exists_equivariant_chart_simplicial_maps
    {G J C V X : Type*} [Group G] [MulAction G V] [Nonempty C]
    [DecidableEq C] (actions : J→ MulAction G C)
    (carrier : V→ Set X) (U : J→ C→ Set X)
    (htransport : ∀(j:J)(g:G)(v:V)(c:C),carrier v⊆U j c →
      carrier (g•v)⊆U j ((actions j).smul g c))
    (hfree : ∀(g:G)(v:V),g•v=v→ g=1)
    (K : PreAbstractSimplicialComplex V) (N : J→ PreAbstractSimplicialComplex C)
    (hcommon : ∀s∈K,∃x,∀v∈s,x∈carrier v)
    (hnerve : ∀j (s:Finset C),s.Nonempty→∀x,
      (∀c∈s,x∈U j c)→ s∈N j) :
    ∃a:J→ V→ C,
      (∀j v,coverVertexGood carrier U j v→ carrier v⊆U j (a j v)) ∧
      (∀j (g:G) v,a j (g•v)=(actions j).smul g (a j v)) ∧
      ∀j s,s∈coverSubcomplex K carrier U j→ s.image (a j)∈N j := by
  classical
  have hex (j:J) : ∃a:V→ C,
      (∀v,coverVertexGood carrier U j v→ carrier v⊆U j (a v)) ∧
      (∀(g:G) v,a (g•v)=(actions j).smul g (a v)) ∧
      ∀s,s∈coverSubcomplex K carrier U j→ s.image a∈N j := by
    letI : MulAction G C := actions j
    obtain ⟨a,ha,hequiv,hsimp⟩ := exists_equivariant_cover_simplicial_maps
      carrier (fun (_:Unit)=>U j) (fun _ g v c hc=>htransport j g v c hc)
      hfree K (fun _=>N j) hcommon (fun _ s hs x hx=>hnerve j s hs x hx)
    exact ⟨a (),ha (),hequiv (),hsimp ()⟩
  choose a ha hequiv hsimp using hex
  exact ⟨a,ha,hequiv,hsimp⟩

theorem coverSubcomplex_stable_actions
    {G J C V X : Type*} [Group G] [MulAction G V] [DecidableEq V]
    (actions : J→ MulAction G C)
    (carrier : V→ Set X) (U : J→ C→ Set X)
    (htransport : ∀(j:J)(g:G)(v:V)(c:C),carrier v⊆U j c →
      carrier (g•v)⊆U j ((actions j).smul g c))
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀(g:G)(s:Finset V),s∈K→ s.image (g•·)∈K)
    (j : J) (g : G) (s : Finset V) (hs : s∈coverSubcomplex K carrier U j) :
    s.image (g•·)∈coverSubcomplex K carrier U j := by
  letI : MulAction G C := actions j
  exact coverSubcomplex_stable carrier (fun (_:Unit)=>U j)
    (fun _ g v c hc=>htransport j g v c hc) K hK () g s hs
end AsymptoticSierksma
end
end PortCoverSubcomplexSelectors

/-! ### AffineDiskChartStars -/
section PortAffineDiskChartStars
noncomputable section
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The target images on a refined vertex star use only original carrier points. -/
def finiteCarrierStarImage {T : Type*} (K : FiniteGeometricComplex E) (r : ℕ)
    (A : finiteGeometricCarrier K → T) (v : (K.iterate r).Vertex) : Set T :=
  A '' (Subtype.val ⁻¹' discreteVertexStar (K.iterate r).complex (K.iterate r).point v)

theorem finiteCarrierStarImage_common {T : Type*} (K : FiniteGeometricComplex E) (r : ℕ)
    (A : finiteGeometricCarrier K → T) (s : Finset (K.iterate r).Vertex)
    (hs : s∈(K.iterate r).complex) : ∃ x, ∀ v∈s, x∈finiteCarrierStarImage K r A v := by
  obtain ⟨w,hw⟩ := ((K.iterate r).complex.isRelLowerSet_faces hs).1
  obtain ⟨t,ht,hsub⟩ := iterate_closedFace_carrier K r s hs
  let x : finiteGeometricCarrier K := ⟨(K.iterate r).point w,Set.mem_iUnion.mpr
    ⟨⟨t,ht⟩,hsub (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hw))⟩⟩
  exact ⟨A x,fun v hv => ⟨x,⟨s,hs,hv,w,hw,rfl⟩,rfl⟩⟩

theorem finiteCarrierStarImage_refine_pos {T J : Type*} [TopologicalSpace T] (K : FiniteGeometricComplex E)
    (A : finiteGeometricCarrier K → T) (hA : Continuous A) (U : J → Set T)
    (hop : ∀ j, IsOpen (U j)) (hc : (⋃ j, U j) = Set.univ) :
    ∃ r, 0<r ∧ ∀ s∈(K.iterate r).complex, ∃ j, ∀ v∈s, finiteCarrierStarImage K r A v ⊆ U j := by
  classical
  have hrel (j : J) : ∃ W : Set E, IsOpen W ∧ Subtype.val ⁻¹' W = A ⁻¹' U j :=
    isOpen_induced_iff.mp ((hop j).preimage hA)
  choose W hW heq using hrel
  have hcov : finiteGeometricCarrier K ⊆ ⋃ j, W j := by
    intro x hx
    have h : A ⟨x,hx⟩ ∈ ⋃ j, U j := by rw [hc];trivial
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨j,show (⟨x,hx⟩ : finiteGeometricCarrier K)∈Subtype.val ⁻¹' W j from (heq j).symm ▸ hj⟩
  obtain ⟨r,hpos,hr⟩ := finiteGeometricCarrier_refine_stars_pos K W hW hcov
  refine ⟨r,hpos,?_⟩
  intro s hs
  obtain ⟨j,hj⟩ := hr s hs
  refine ⟨j,?_⟩
  rintro v hv _ ⟨x,hx,rfl⟩
  exact show x∈A ⁻¹' U j from heq j ▸ (show x∈Subtype.val ⁻¹' W j from hj v hv hx)

theorem finiteCarrierStarImage_refine {T J : Type*} [TopologicalSpace T] (K : FiniteGeometricComplex E)
    (A : finiteGeometricCarrier K → T) (hA : Continuous A) (U : J → Set T)
    (hop : ∀ j, IsOpen (U j)) (hc : (⋃ j, U j) = Set.univ) :
    ∃ r, ∀ s∈(K.iterate r).complex, ∃ j, ∀ v∈s, finiteCarrierStarImage K r A v ⊆ U j := by
  obtain ⟨r,_,hr⟩ := finiteCarrierStarImage_refine_pos K A hA U hop hc
  exact ⟨r,hr⟩

/-- The finite sign and Fourier charts simultaneously cover actual subcomplexes
of one genuine finite refinement of the disk carrier. -/
theorem affineDisk_refined_chart_cover_pos (a k : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F]
    (K : FiniteGeometricComplex E) (A : finiteGeometricCarrier K → AffinePartialTarget (2*a+1) k F J)
    (hA : Continuous A) :
    ∃ r, 0<r ∧ ∀ s∈(K.iterate r).complex,
      (∃ j, s∈coverSubcomplex (K.iterate r).complex (finiteCarrierStarImage K r A)
        (affineMovingPolygonOpen a k F J) j) ∨
      (∃ j, ∃ b, ∀ v∈s, finiteCarrierStarImage K r A v ⊆ affineFixedSignOpen a k F J j b) := by
  obtain ⟨r,hpos,hr⟩ := finiteCarrierStarImage_refine_pos K A hA (affinePartialChart a k F J)
    (isOpen_affinePartialChart a k F J) (affinePartialCharts_cover a k F J)
  refine ⟨r,hpos,?_⟩
  intro s hs
  obtain ⟨j,hj⟩ := hr s hs
  rcases j with ⟨j,c⟩ | ⟨j,b⟩
  · exact Or.inl ⟨j,hs,fun v hv => ⟨c,hj v hv⟩⟩
  · exact Or.inr ⟨j,b,hj⟩

/-- The finite sign and Fourier charts simultaneously cover actual subcomplexes
of one genuine finite refinement of the disk carrier. -/
theorem affineDisk_refined_chart_cover (a k : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F]
    (K : FiniteGeometricComplex E) (A : finiteGeometricCarrier K → AffinePartialTarget (2*a+1) k F J)
    (hA : Continuous A) :
    ∃ r, ∀ s∈(K.iterate r).complex,
      (∃ j, s∈coverSubcomplex (K.iterate r).complex (finiteCarrierStarImage K r A)
        (affineMovingPolygonOpen a k F J) j) ∨
      (∃ j, ∃ b, ∀ v∈s, finiteCarrierStarImage K r A v ⊆ affineFixedSignOpen a k F J j b) := by
  obtain ⟨r,_,hr⟩ := affineDisk_refined_chart_cover_pos a k F J K A hA
  exact ⟨r,hr⟩
end AsymptoticSierksma
end
end PortAffineDiskChartStars

/-! ### OddCharacterPolygonCover -/
section PortOddCharacterPolygonCover
/-!
# The actual combined character and polygon-star cover

The nonzero character charts cover the compact zero-free realization by
proved Fourier injectivity. Pulling back the finite polygon stars gives one
finite open cover suitable for a single global barycentric refinement.
The star indexed by c uses the inverse circle label −c, matching the inverse
character rotation and the manuscript's positive character cochain label.
-/


noncomputable section
namespace AsymptoticSierksma

/-- Our regular color action agrees with ordinary right translation. -/
theorem colorTranslationPerm_eq_addRight {C : Type*} [AddCommGroup C] (t : C) :
    colorTranslationPerm C t=Equiv.addRight t := by
  ext c
  exact add_comm t c

variable (a m : ℕ) [Fact (2*a+1).Prime] (I D : Type*)
  [Fintype I] [Nonempty I]

/-- The character of a selected block/plane factor. -/
def oddPolygonCharacter (j : Option D × CharacterIndex (2*a+1) m a) :
    (Fin m → ZMod (2*a+1)) →+ ZMod (2*a+1) :=
  vectorLinearCharacter (2*a+1) m (characterVector (2*a+1) m a j.2)

theorem oddCharacterOpen_smul_iff (f : RealSimplex I → D → ℝ)
    (j : Option D × CharacterIndex (2*a+1) m a)
    (g : Multiplicative (Fin m → ZMod (2*a+1)))
    (z : {z : DeletedJoin I (Fin m → ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin m → ZMod (2*a+1)) f z}) :
    g • z∈oddCharacterOpen a m I D f j ↔ z∈oddCharacterOpen a m I D f j := by
  change permuteZeroFreePoint I (Fin m → ZMod (2*a+1)) D f
    (colorTranslationPerm _ g.toAdd) z∈_ ↔ _
  rw [colorTranslationPerm_eq_addRight]
  exact oddCharacterOpen_translate_iff a m I D f j g.toAdd z

/-- The actual local circle map transforms by the inverse selected character. -/
theorem oddLocalCharacterCircleMap_smul (f : RealSimplex I → D → ℝ)
    (j : Option D × CharacterIndex (2*a+1) m a)
    (g : Multiplicative (Fin m → ZMod (2*a+1)))
    (z : oddCharacterOpen a m I D f j) :
    oddLocalCharacterCircleMap a m I D f j
      ⟨g • z.val,(oddCharacterOpen_smul_iff a m I D f j g z.val).mpr z.property⟩ =
    ZMod.toCircle (-(oddPolygonCharacter a m D j g.toAdd)) *
      oddLocalCharacterCircleMap a m I D f j z := by
  apply Circle.ext
  change geometricCharacterComponent (2*a+1) I (Fin m → ZMod (2*a+1)) D f
      (oddPolygonCharacter a m D j) j.1
      (permuteDeletedJoin I (Fin m → ZMod (2*a+1)) (colorTranslationPerm _ g.toAdd) z.val.val) /
    (‖geometricCharacterComponent (2*a+1) I (Fin m → ZMod (2*a+1)) D f
      (oddPolygonCharacter a m D j) j.1
      (permuteDeletedJoin I (Fin m → ZMod (2*a+1)) (colorTranslationPerm _ g.toAdd) z.val.val)‖ : ℂ) = _
  rw [colorTranslationPerm_eq_addRight]
  exact congrArg (fun w : Circle => (w : ℂ))
    (localCharacterCircleMap_translate (2*a+1) I (Fin m → ZMod (2*a+1)) D f
      (oddPolygonCharacter a m D j) j.1 g.toAdd ⟨z.val.val,z.property⟩)

/-- One member of the combined finite open cover, indexed by an actual
character factor and an inverse polygon-star label. -/
def oddCharacterPolygonOpen (f : RealSimplex I → D → ℝ)
    (j : Option D × CharacterIndex (2*a+1) m a) (c : ZMod (2*a+1)) :
    Set {z : DeletedJoin I (Fin m → ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin m → ZMod (2*a+1)) f z} :=
  Subtype.val '' ((oddLocalCharacterCircleMap a m I D f j) ⁻¹' polygonStar (2*a+1) (-c))

theorem isOpen_oddCharacterPolygonOpen (f : RealSimplex I → D → ℝ) (hf : Continuous f)
    (j : Option D × CharacterIndex (2*a+1) m a) (c : ZMod (2*a+1)) :
    IsOpen (oddCharacterPolygonOpen a m I D f j c) :=
  (isOpen_oddCharacterOpen a m I D f hf j).isOpenMap_subtype_val _
    ((isOpen_polygonStar (2*a+1) (-c)).preimage
      (continuous_oddLocalCharacterCircleMap a m I D f hf j))

/-- These explicit combined opens cover every actual zero-free point. -/
theorem oddCharacterPolygonOpens_cover (f : RealSimplex I → D → ℝ) :
    (⋃ jc : (Option D × CharacterIndex (2*a+1) m a) × ZMod (2*a+1),
      oddCharacterPolygonOpen a m I D f jc.1 jc.2)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  have hz : z∈⋃j,oddCharacterOpen a m I D f j := by rw [oddCharacterOpens_cover]; trivial
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
  obtain ⟨c,hc⟩ := polygonStar_covers (2*a+1) (oddLocalCharacterCircleMap a m I D f j ⟨z,hj⟩)
  refine Set.mem_iUnion.mpr ⟨(j,-c),?_⟩
  refine ⟨⟨z,hj⟩,?_,rfl⟩
  change oddLocalCharacterCircleMap a m I D f j ⟨z,hj⟩ ∈ polygonStar (2*a+1) (-(-c))
  simpa only [neg_neg] using hc

/-- Translation transports a combined star by the positive character label,
despite the inverse scalar rotation of the actual geometric target. -/
theorem oddCharacterPolygonOpen_smul (f : RealSimplex I → D → ℝ)
    (j : Option D × CharacterIndex (2*a+1) m a) (c : ZMod (2*a+1))
    (g : Multiplicative (Fin m → ZMod (2*a+1)))
    (z : {z : DeletedJoin I (Fin m → ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin m → ZMod (2*a+1)) f z})
    (hz : z∈oddCharacterPolygonOpen a m I D f j c) :
    g • z∈oddCharacterPolygonOpen a m I D f j (c+oddPolygonCharacter a m D j g.toAdd) := by
  obtain ⟨w,hw,rfl⟩ := hz
  refine ⟨⟨g • w.val,(oddCharacterOpen_smul_iff a m I D f j g w.val).mpr w.property⟩,?_,rfl⟩
  change oddLocalCharacterCircleMap a m I D f j
    ⟨g • w.val,(oddCharacterOpen_smul_iff a m I D f j g w.val).mpr w.property⟩ ∈
      polygonStar (2*a+1) (-(c+oddPolygonCharacter a m D j g.toAdd))
  rw [oddLocalCharacterCircleMap_smul]
  have h := polygonStar_rotate (2*a+1) (-(oddPolygonCharacter a m D j g.toAdd)) (-c)
    (oddLocalCharacterCircleMap a m I D f j w) hw
  simpa only [neg_add_rev] using h

end AsymptoticSierksma
end
end PortOddCharacterPolygonCover

/-! ### EquivariantStarApproximation -/
section PortEquivariantStarApproximation
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
section Transport
variable {G V X : Type*} [Group G] [DecidableEq V] [MulAction G V]
  [PseudoMetricSpace X] [MulAction G X]

/-- Discrete stars commute with a genuine simplicial group action. -/
theorem discreteVertexStar_smul (K : PreAbstractSimplicialComplex V) (x : V → X)
    (hK : ∀ (g : G) s, s ∈ K → g • s ∈ K)
    (hx : ∀ (g : G) v, x (g • v) = g • x v)
    (g : G) (v : V) (z : X) (hz : z ∈ discreteVertexStar K x v) :
    g • z ∈ discreteVertexStar K x (g • v) := by
  obtain ⟨s,hs,hv,u,hu,rfl⟩ := hz
  exact ⟨g • s,hK g s hs,Finset.smul_mem_smul_finset hv,
    g • u,Finset.smul_mem_smul_finset hu,(hx g u).symm⟩
end Transport

variable (I C D : Type*) [Fintype I] [Fintype C] [Fintype D]
  [AddCommGroup C] [Nonempty I] [Nontrivial C]
local instance : DecidableEq (I × C) := Classical.decEq _
local instance : DecidableEq (Option D × C) := Classical.decEq _

/-- Original simplex vertex coordinates commute with regular color translation. -/
theorem zeroFreeGeometric_point_smul (f : RealSimplex I → D → ℝ)
    (g : Multiplicative C) (v : I × C) :
    (zeroFreeGeometricComplex I C D f).point (g • v) =
      g • (zeroFreeGeometricComplex I C D f).point v := by
  funext w
  simp only [zeroFreeGeometricComplex, originalZeroFreeVertex, originalJoinVertex,
    simplexOnDeletedJoinFace, colorCoordinate_smul, Pi.single_apply]
  have he : w = g • v ↔ (w.1,-g.toAdd+w.2) = v := by
    rcases v with ⟨i,c⟩
    rcases w with ⟨j,d⟩
    simp only [colorVertex_smul,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      simp
    · rintro ⟨rfl,h⟩
      exact ⟨rfl,by simpa [add_assoc] using congrArg (fun a => g.toAdd+a) h⟩
  simp only [he]
  split_ifs <;> rfl

/-- The actual original zero-free geometric complex, equipped with regular
color translation. -/
def zeroFreeEquivariantComplex (f : RealSimplex I → D → ℝ) :
    EquivariantGeometricComplex (Multiplicative C) ((I × C) → ℝ) where
  geometry := zeroFreeGeometricComplex I C D f
  decidableVertex := Classical.decEq _
  vertexAction := colorVertexAction I C
  face_stable := by
    intro g s hs
    convert zeroFreeComplex_smul I C D f g hs using 1 <;> rfl
  point_smul := by
    intro g v
    convert zeroFreeGeometric_point_smul I C D f g v using 1 <;> rfl

/-- The underlying actual centroid iteration still lies in original zero-free faces. -/
theorem zeroFreeEquivariant_isRefinement (f : RealSimplex I → D → ℝ) (r : ℕ) :
    IsZeroFreeRefinement I C D f ((zeroFreeEquivariantComplex I C D f).iterate r).geometry := by
  rw [EquivariantGeometricComplex.iterate_geometry]
  exact isZeroFreeRefinement_iterate I C D f r

/-- Actual zero-free points at vertices of the equivariant centroid refinement. -/
def zeroFreeEquivariantVertex (f : RealSimplex I → D → ℝ) (r : ℕ) :=
  refinementVertex I C D f ((zeroFreeEquivariantComplex I C D f).iterate r).geometry
    (zeroFreeEquivariant_isRefinement I C D f r)

theorem zeroFreeEquivariantVertex_coordinates (f : RealSimplex I → D → ℝ) (r : ℕ)
    (v : ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.Vertex) :
    (zeroFreeEquivariantVertex I C D f r v).val.val.val =
      ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.point v :=
  refinementVertex_coordinates I C D f _ _ v

theorem zeroFreeEquivariantVertex_smul (f : RealSimplex I → D → ℝ) (r : ℕ)
    (g : Multiplicative C)
    (v : ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.Vertex) :
    zeroFreeEquivariantVertex I C D f r (g • v) = g • zeroFreeEquivariantVertex I C D f r v := by
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
  rw [zeroFree_smul_coordinates,zeroFreeEquivariantVertex_coordinates,
    zeroFreeEquivariantVertex_coordinates,EquivariantGeometricComplex.iterate_point_smul]

/-- The actual action on every refined vertex set is free. -/
theorem zeroFreeEquivariant_vertex_free (f : RealSimplex I → D → ℝ) (r : ℕ)
    (g : Multiplicative C)
    (v : ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.Vertex)
    (h : g • v = v) : g = 1 := by
  apply zeroFree_translation_free I C D f g (zeroFreeEquivariantVertex I C D f r v)
  rw [←zeroFreeEquivariantVertex_smul,h]

/-- The original deleted-join face action is already free. -/
theorem zeroFreeEquivariant_face_free (f : RealSimplex I → D → ℝ)
    (g : Multiplicative C) (s : Finset (I × C)) (hs : s ∈ zeroFreeComplex I C f)
    (he : g • s = s) : g = 1 := by
  obtain ⟨⟨i,c⟩,hc⟩ := hs.1.1
  have hg : (i,g.toAdd+c) ∈ s := by
    rw [←he]
    exact Finset.smul_mem_smul_finset hc
  have hcolor := hs.1.2 i (g.toAdd+c) c hg hc
  apply Multiplicative.toAdd.injective
  exact add_right_cancel (by simpa using hcolor : g.toAdd+c = 0+c)

/-- A continuous map gives an actual finite equivariant simplicial approximation
on some genuine centroid subdivision of its original zero-free complex. -/
theorem exists_zeroFree_equivariant_simplicial_approximation
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ r, ∃ a : ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.Vertex → Option D × C,
      (∀ v, discreteVertexStar ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex
        (zeroFreeEquivariantVertex I C D f r) v ⊆ zeroFreeVertexStar C I D f (a v)) ∧
      (∀ (g : Multiplicative C) v, a (g • v) = g • a v) ∧
      ∀ s ∈ ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex,
        s.image a ∈ boundaryJoinComplex (Option D) C := by
  classical
  obtain ⟨ε,hε,hsmall⟩ := exists_zeroFree_star_mesh C I D f hf
  obtain ⟨r,hr⟩ := exists_zeroFree_refinement_mesh_lt I C D f (ε/2) (by positivity)
  let K := (zeroFreeEquivariantComplex I C D f).iterate r
  let x := zeroFreeEquivariantVertex I C D f r
  have hKr : K.geometry = (zeroFreeGeometricComplex I C D f).iterate r :=
    EquivariantGeometricComplex.iterate_geometry _ r
  have hmesh0 : ∀ s ∈ K.geometry.complex,
      Metric.diam (K.geometry.point '' (s : Set K.geometry.Vertex)) < ε/2 := by
    rw [hKr]
    exact hr
  have hx : ∀ v, (x v).val.val.val = K.geometry.point v :=
    zeroFreeEquivariantVertex_coordinates I C D f r
  have hmesh : ∀ s ∈ K.geometry.complex,
      Metric.diam (x '' (s : Set K.geometry.Vertex)) ≤ ε/2 := by
    intro s hs
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    change dist (x v).val.val.val (x w).val.val.val ≤ ε/2
    rw [hx,hx]
    exact (Metric.dist_le_diam_of_mem ((s.finite_toSet.image K.geometry.point).isBounded)
      ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩).trans (hmesh0 s hs).le
  have hsingle : ∀ v : K.geometry.Vertex, {v} ∈ K.geometry.complex := by
    rw [hKr]
    exact zeroFreeRefinement_singleton I C D f r
  have hne : ∀ v, (discreteVertexStar K.geometry.complex x v).Nonempty :=
    discreteVertexStar_nonempty _ _ hsingle
  have hd : ∀ v, Metric.diam (discreteVertexStar K.geometry.complex x v) ≤ ε := by
    intro v
    convert discreteVertexStar_diam_le K.geometry.complex x (ε/2) (by positivity) hmesh v using 1
    ring
  have htransport : ∀ (g : Multiplicative C) v w,
      discreteVertexStar K.geometry.complex x v ⊆ zeroFreeVertexStar C I D f w →
      discreteVertexStar K.geometry.complex x (g • v) ⊆ zeroFreeVertexStar C I D f (g • w) := by
    intro g v w h z hz
    have hz' := discreteVertexStar_smul K.geometry.complex x K.face_stable
      (zeroFreeEquivariantVertex_smul I C D f r) g⁻¹ (g • v) z hz
    rw [inv_smul_smul] at hz'
    have ht := zeroFreeVertexStar_smul I C D f g w (g⁻¹ • z) (h hz')
    simpa only [smul_inv_smul] using ht
  obtain ⟨a,ha,hequiv⟩ := exists_equivariant_choice
    (zeroFreeEquivariant_vertex_free I C D f r)
    (fun v => {w | discreteVertexStar K.geometry.complex x v ⊆ zeroFreeVertexStar C I D f w})
    (fun v => hsmall _ (hne v) (hd v)) htransport
  refine ⟨r,a,ha,hequiv,?_⟩
  intro s hs
  obtain ⟨z,hz⟩ := discreteVertexStars_common K.geometry.complex x s hs
  exact boundary_face_of_common_star C I D f s (K.geometry.complex.isRelLowerSet_faces hs).1 a z
    (fun v hv => ha v (hz v hv))

end AsymptoticSierksma
end
end PortEquivariantStarApproximation

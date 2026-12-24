import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.UniformTupleCup
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.UniformTupleCupProduct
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

/-! ### AffineDiskCubeOrientation -/
section PortAffineDiskCubeOrientation
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A monotone cube simplex: the coordinate σ(j) changes from zero to one
at step j. Vertices and coordinate values are literal, not degree symbols. -/
def affineCubeVertex {F : Type*} [Field F] {q : ℕ} (σ : Equiv.Perm (Fin q))
    (t : Fin (q+1)) (i : Fin q) : F := if (σ.symm i).val<t.val then 1 else 0

/-- The ordered cup of the q ordinary coordinate coboundaries. -/
def affineCubeCoordinateCup {F : Type*} [Field F] (q : ℕ)
    (v : Fin (q+1) → Fin q → F) : F :=
  ∏i : Fin q,(v i.succ i-v i.castSucc i)

theorem affineCubeVertex_edge {F : Type*} [Field F] {q : ℕ}
    (σ : Equiv.Perm (Fin q)) (j i : Fin q) :
    affineCubeVertex (F:=F) σ j.succ i-affineCubeVertex σ j.castSucc i =
      if σ j=i then 1 else 0 := by
  classical
  by_cases h : σ j=i
  · have hinv : σ.symm i=j := by rw [←h];simp
    simp [affineCubeVertex,hinv,h]
  · have hn : (σ.symm i).val≠j.val := by
      intro he
      apply h
      have hj : σ.symm i=j := Fin.ext he
      simpa using congrArg σ hj.symm
    by_cases hlt : (σ.symm i).val<j.val
    · have hlt' : (σ.symm i).val<j.val+1 := by omega
      simp [affineCubeVertex,h,hlt,hlt']
    · have hge : j.val+1≤(σ.symm i).val := by omega
      simp [affineCubeVertex,h,hlt,not_lt.mpr hge]

/-- Only the identity staircase contributes to the ordered coordinate cup. -/
theorem affineCubeCoordinateCup_simplex {F : Type*} [Field F] {q : ℕ}
    (σ : Equiv.Perm (Fin q)) :
    affineCubeCoordinateCup q (affineCubeVertex (F:=F) σ)=if σ=1 then 1 else 0 := by
  classical
  unfold affineCubeCoordinateCup
  simp_rw [affineCubeVertex_edge]
  by_cases h : σ=1
  · subst σ;simp
  · rw [if_neg h]
    have hex : ∃i,σ i≠i := by
      by_contra hn
      apply h
      apply Equiv.ext
      intro i
      exact Classical.not_not.mp (not_exists.mp hn i)
    obtain ⟨i,hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The signed sum of all monotone q-cube simplices, as an actual integral
ordered-list chain. This includes the point disk when q=0. -/
def affineCubeFundamentalChain (F : Type*) [Field F] (q : ℕ) :
    OrderedListChain (Fin q→F) :=
  ∑σ : Equiv.Perm (Fin q),(σ.sign : ℤ) •
    Finsupp.single (List.ofFn (affineCubeVertex (F:=F) σ)) 1

/-- Concrete relative disk orientation evaluation: the coordinate cup on
the actual signed staircase chain is one in every field, in every dimension. -/
theorem affineCubeFundamentalChain_orientation (F : Type*) [Field F] (q : ℕ) :
    evalListCochain (tupleListCochain (q+1) (affineCubeCoordinateCup (F:=F) q))
      (affineCubeFundamentalChain F q)=1 := by
  classical
  simp only [affineCubeFundamentalChain,map_sum,map_smul,
    evalListCochain_single,one_smul,tupleListCochain_ofFn,affineCubeCoordinateCup_simplex]
  simp

end AsymptoticSierksma
end
end PortAffineDiskCubeOrientation

/-! ### AffineDiskRelativeCoordinates -/
section PortAffineDiskRelativeCoordinates
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- A single relative factor kills the entire finite transgression: the
correction at that factor is zero, and either side's cocycle is zero there.
No vanishing condition is imposed on any other factor. -/
theorem uniformTupleCupPrimitive_zero_of_factor (e n : ℕ)
    (u v : Fin (n+1)→TupleCochain F V (e+1))
    (a : Fin (n+1)→TupleCochain F V e) (j : Fin (n+1)) (S:Set V)
    (hu : ∀c,(∀i,c i∈S)→u j c=0)
    (hv : ∀c,(∀i,c i∈S)→v j c=0)
    (ha : ∀c,(∀i,c i∈S)→a j c=0)
    (c : Fin ((e+1)*n+e+1)→V) (hc : ∀i,c i∈S) :
    uniformTupleCupPrimitive e n u v a c=0 := by
  induction n with
  | zero =>
    have hj : j=0 := by apply Fin.ext;have := j.isLt;omega
    subst j
    exact ha (tupleSegment c 0 e (by simp)) (fun i=>hc _)
  | succ n ih =>
    rw [uniformTupleCupPrimitive]
    cases j using Fin.cases with
    | zero =>
      rw [ha (tupleSegment c 0 e (by simp only [Nat.mul_succ];omega)) (fun i=>hc _),
        hv (tupleSegment c 0 (e+1) (by simp only [Nat.mul_succ];omega)) (fun i=>hc _)]
      simp
    | succ j =>
      rw [uniformTupleCup_zero_of_factor e (n+1) (fun i=>u i.succ) j S hu
        (tupleSegment c e ((e+1)*(n+1)) (by simp only [Nat.mul_succ];omega)) (fun i=>hc _),
        ih (fun i=>u i.succ) (fun i=>v i.succ) (fun i=>a i.succ) j hu hv ha
          (tupleSegment c (e+1) ((e+1)*n+e) (by simp only [Nat.mul_succ];omega)) (fun i=>hc _)]
      simp

/-- The mixed-degree two-factor comparison remains relative whenever the
second factor and its correction both vanish on the boundary. This combines
arbitrary moving-character cocycles with the fixed-direction disk factor. -/
theorem tupleCupPrimitive_zero_on_right {r s : ℕ}
    (a : TupleCochain F V r) (u' : TupleCochain F V (r+1))
    (b : TupleCochain F V s) (v : TupleCochain F V (s+1)) (S:Set V)
    (hb : ∀c,(∀i,c i∈S)→b c=0) (hv : ∀c,(∀i,c i∈S)→v c=0)
    (c : Fin (r+s+2)→V) (hc : ∀i,c i∈S) : tupleCupPrimitive a u' b v c=0 := by
  rw [tupleCupPrimitive,hv (tupleSegment c r (s+1) (by omega)) (fun i=>hc _),
    hb (tupleSegment c (r+1) s (by omega)) (fun i=>hc _)]
  simp

/-- Ordinary field-valued coordinate zero-cochain. -/
def affineCoordinateVertex (b:V→F) : TupleCochain F V 0 := fun c=>b (c 0)

/-- Its actual oriented edge coboundary, valid in every characteristic. -/
def affineCoordinateEdge (b:V→F) : TupleCochain F V 1 := fun c=>b (c 1)-b (c 0)

theorem affineCoordinateVertex_boundary (b:V→F) :
    tupleCoboundary F V 0 (affineCoordinateVertex b)=affineCoordinateEdge b := by
  funext c
  simp [tupleCoboundary,affineCoordinateVertex,affineCoordinateEdge,Fin.sum_univ_succ,Fin.succAbove,sub_eq_add_neg]

theorem affineCoordinateEdge_closed (b:V→F) :
    tupleCoboundary F V 1 (affineCoordinateEdge b)=0 := by
  rw [←affineCoordinateVertex_boundary]
  exact tupleCoboundary_squared F V 0 _

/-- The coordinate correction compares the same coordinate at the two ends
of the homotopy, without introducing any division or orientation hypothesis. -/
def affineCoordinateCorrection (b b':V→F) : TupleCochain F V 0 :=
  affineCoordinateVertex b-affineCoordinateVertex b'

theorem affineCoordinateCorrection_boundary (b b':V→F) :
    tupleCoboundary F V 0 (affineCoordinateCorrection b b')=
      affineCoordinateEdge b-affineCoordinateEdge b' := by
  rw [affineCoordinateCorrection,map_sub,affineCoordinateVertex_boundary,affineCoordinateVertex_boundary]

/-- Literal ordered coordinate cup. -/
def affineCoordinateCup (q:ℕ) (b:Fin q→V→F) : TupleCochain F V q :=
  fun c=>∏i:Fin q,(b i (c i.succ)-b i (c i.castSucc))

theorem uniformTupleCup_affineCoordinates (q:ℕ) (b:Fin q→V→F)
    (c:Fin ((0+1)*q+1)→V) :
    uniformTupleCup 0 q (fun i=>affineCoordinateEdge (b i)) c=
      affineCoordinateCup q b (fun j=>c ⟨j.val,by simpa using j.isLt⟩) := by
  rw [uniformTupleCup_eq_prod]
  unfold affineCoordinateCup affineCoordinateEdge
  apply Finset.prod_congr rfl
  intro i hi
  congr 1 <;> apply congrArg (b i) <;> apply congrArg c <;> apply Fin.ext <;> simp [tupleSegment]

/-- The canonical cube coordinate cup is exactly the previously checked
signed fundamental-chain orientation cochain. -/
theorem affineCoordinateCup_cube (q:ℕ) :
    affineCoordinateCup (F:=F) q (fun i (v:Fin q→F)=>v i)=affineCubeCoordinateCup q := rfl

/-- Explicit finite ordered transgression for q=n+1 coordinate factors.
The displayed degree simplifies to n; the raw form retains the exact shared
uniform-tuple API and avoids any implicit dimension transport. -/
def affineCoordinateTransgression (n:ℕ) (b b':Fin (n+1)→V→F) :
    TupleCochain F V ((0+1)*n+0) :=
  uniformTupleCupPrimitive 0 n (fun i=>affineCoordinateEdge (b i))
    (fun i=>affineCoordinateEdge (b' i)) (fun i=>affineCoordinateCorrection (b i) (b' i))

/-- The genuine alternating boundary equals the two actual coordinate cups. -/
theorem affineCoordinateTransgression_boundary (n:ℕ) (b b':Fin (n+1)→V→F)
    (c:Fin ((0+1)*n+0+2)→V) :
    tupleCoboundary F V ((0+1)*n+0) (affineCoordinateTransgression n b b') c =
      uniformTupleCup 0 (n+1) (fun i=>affineCoordinateEdge (b i))
        (tupleSegment c 0 ((0+1)*(n+1)) (by omega)) -
      uniformTupleCup 0 (n+1) (fun i=>affineCoordinateEdge (b' i))
        (tupleSegment c 0 ((0+1)*(n+1)) (by omega)) :=
  uniformTupleCupPrimitive_coboundary 0 n _ _ _
    (fun i=>affineCoordinateCorrection_boundary (b i) (b' i))
    (fun i=>affineCoordinateEdge_closed (b i)) (fun i=>affineCoordinateEdge_closed (b' i)) c

/-- On a cube boundary face, one coordinate has the same constant endpoint
value under both coordinate systems. Its correction and both edges vanish,
forcing the complete transgression to vanish on that face. The other
coordinates are unrestricted. This works for endpoint value zero or one. -/
theorem affineCoordinateTransgression_relative_face (n:ℕ) (b b':Fin (n+1)→V→F)
    (j:Fin (n+1)) (S:Set V) (value:F)
    (hb : ∀v∈S,b j v=value) (hb' : ∀v∈S,b' j v=value)
    (c:Fin ((0+1)*n+0+1)→V) (hc:∀i,c i∈S) :
    affineCoordinateTransgression n b b' c=0 := by
  apply uniformTupleCupPrimitive_zero_of_factor 0 n _ _ _ j S _ _ _ c hc
  · intro t ht
    simp [affineCoordinateEdge,hb _ (ht 0),hb _ (ht 1)]
  · intro t ht
    simp [affineCoordinateEdge,hb' _ (ht 0),hb' _ (ht 1)]
  · intro t ht
    simp [affineCoordinateCorrection,affineCoordinateVertex,hb _ (ht 0),hb' _ (ht 0)]

/-- The reference coordinate cup itself vanishes on the same boundary face. -/
theorem affineCoordinateCup_relative_face (q:ℕ) (b:Fin q→V→F) (j:Fin q)
    (S:Set V) (value:F) (hb:∀v∈S,b j v=value) (c:Fin (q+1)→V) (hc:∀i,c i∈S) :
    affineCoordinateCup q b c=0 := by
  unfold affineCoordinateCup
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hb _ (hc _),hb _ (hc _),sub_self])

end AsymptoticSierksma
end
end PortAffineDiskRelativeCoordinates

/-! ### UniformListCupNaturality -/
section PortUniformListCupNaturality
noncomputable section
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- The explicit finite AW transgression as an actual homogeneous list cochain. -/
def uniformListCupPrimitive (e n : ℕ)
    (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e) : List V → F :=
  tupleListCochain ((e+1)*n+e+1) (uniformTupleCupPrimitive e n u v a)

/-- Finite family naturality on every relevant actual ordered list, with no
nondegeneracy requirement. -/
theorem uniformListCupPrimitive_coboundary (e n : ℕ)
    (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (ha : ∀ j,tupleCoboundary F V e (a j)=u j-v j)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (hv : ∀ j,tupleCoboundary F V (e+1) (v j)=0)
    (l : List V) (hl : l.length=(e+1)*n+e+2) :
    evalListCochain (uniformListCupPrimitive e n u v a) (orderedListBoundaryWord l)=
      uniformListCup e (n+1) u l-uniformListCup e (n+1) v l := by
  obtain ⟨c,rfl⟩ := exists_ofFn_of_length l hl
  rw [uniformListCupPrimitive,tupleListCochain_boundary_ofFn,
    uniformTupleCupPrimitive_coboundary e n u v a ha hu hv c]
  unfold uniformListCup
  rw [tupleListCochain_ofFn_full_segment _ _ _ (by simp only [Nat.mul_succ]; omega),
    tupleListCochain_ofFn_full_segment _ _ _ (by simp only [Nat.mul_succ]; omega)]

/-- Finite-family naturality is a cochain identity in every list degree. -/
theorem uniformListCupPrimitive_coboundary_all (e n : ℕ)
    (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (ha : ∀ j,tupleCoboundary F V e (a j)=u j-v j)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (hv : ∀ j,tupleCoboundary F V (e+1) (v j)=0) (l : List V) :
    evalListCochain (uniformListCupPrimitive e n u v a) (orderedListBoundaryWord l)=
      uniformListCup e (n+1) u l-uniformListCup e (n+1) v l := by
  by_cases hl : l.length=(e+1)*n+e+2
  · exact uniformListCupPrimitive_coboundary e n u v a ha hu hv l hl
  · have hz : evalListCochain (uniformListCupPrimitive e n u v a) (orderedListBoundaryWord l)=0 := by
      apply listChainMap_zero_of_supported _
        {m | m.length+1=l.length ∧ m.Sublist l} _ (orderedListBoundaryWord_sublist l)
      intro m hm
      have hn : m.length≠(e+1)*n+e+1 := by have := hm.1; omega
      simp [uniformListCupPrimitive,tupleListCochain,hn]
    have hn : l.length≠(e+1)*(n+1)+1 := by simp only [Nat.mul_succ]; omega
    simpa [uniformListCup,tupleListCochain,hn] using hz

/-- Exact naturality of an arbitrary positive-degree family, as an equality
of linear maps on the entire integral ordered-list chain module. -/
theorem uniformListCupPrimitive_comp_boundary (e n : ℕ)
    (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (ha : ∀ j,tupleCoboundary F V e (a j)=u j-v j)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (hv : ∀ j,tupleCoboundary F V (e+1) (v j)=0) :
    (evalListCochain (uniformListCupPrimitive e n u v a)).comp (orderedListBoundary V)=
      evalListCochain (uniformListCup e (n+1) u)-evalListCochain (uniformListCup e (n+1) v) := by
  ext l
  simp [Finsupp.lsingle_apply,uniformListCupPrimitive_coboundary_all e n u v a ha hu hv]

/-- The finite-family transgression is invariant under the actual common
group action whenever the individual factors and corrections are. -/
theorem uniformListCupPrimitive_invariant {G : Type*} [Group G] [MulAction G V]
    (e n : ℕ) (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,TupleInvariant G (u j)) (hv : ∀ j,TupleInvariant G (v j))
    (ha : ∀ j,TupleInvariant G (a j)) (g : G) (l : List V) :
    uniformListCupPrimitive e n u v a (l.map (fun v => g • v))=uniformListCupPrimitive e n u v a l :=
  tupleListCochain_map _ _ _ _ (uniformTupleCupPrimitive_invariant e n u v a hu hv ha g) l

end AsymptoticSierksma
end
end PortUniformListCupNaturality

/-! ### AffineDiskRelativeList -/
section PortAffineDiskRelativeList
noncomputable section
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- A homogeneous tuple cochain that vanishes on a vertex set vanishes on
every actual list supported there, including lists of other lengths. -/
theorem tupleListCochain_zero_on_set {q : ℕ} (u : TupleCochain F V q) (S : Set V)
    (hu : ∀ c,(∀ i,c i∈S)→u c=0) (l : List V) (hl : ∀ v∈l,v∈S) :
    tupleListCochain (q+1) u l=0 := by
  unfold tupleListCochain
  split_ifs with h
  · apply hu
    intro i
    exact hl _ (List.get_mem _ _)
  · rfl

/-- The concrete coordinate transgression on the actual ordered-list chain
complex, extended by zero in the other degrees. -/
def affineCoordinateListTransgression (n : ℕ) (b b' : Fin (n+1)→V→F) : List V→F :=
  tupleListCochain ((0+1)*n+0+1) (affineCoordinateTransgression n b b')

/-- Coordinate naturality against the genuine signed list boundary, in
every degree and with repeated vertices allowed. -/
theorem affineCoordinateListTransgression_boundary (n : ℕ)
    (b b' : Fin (n+1)→V→F) (l : List V) :
    evalListCochain (affineCoordinateListTransgression n b b') (orderedListBoundaryWord l)=
      uniformListCup 0 (n+1) (fun i=>affineCoordinateEdge (b i)) l-
      uniformListCup 0 (n+1) (fun i=>affineCoordinateEdge (b' i)) l :=
  uniformListCupPrimitive_coboundary_all 0 n _ _ _
    (fun i=>affineCoordinateCorrection_boundary (b i) (b' i))
    (fun i=>affineCoordinateEdge_closed (b i))
    (fun i=>affineCoordinateEdge_closed (b' i)) l

/-- The list transgression is relative on each cube face separately. Thus
it vanishes on the full boundary subcomplex, whose simplices may lie on
different faces; no common boundary face for the whole chain is required. -/
theorem affineCoordinateListTransgression_relative_face (n : ℕ)
    (b b' : Fin (n+1)→V→F) (j : Fin (n+1)) (S : Set V) (value : F)
    (hb : ∀ v∈S,b j v=value) (hb' : ∀ v∈S,b' j v=value)
    (l : List V) (hl : ∀ v∈l,v∈S) :
    affineCoordinateListTransgression n b b' l=0 :=
  tupleListCochain_zero_on_set _ S
    (affineCoordinateTransgression_relative_face n b b' j S value hb hb') l hl

/-- Boundary-relative transgression as a statement on an arbitrary integral
chain. Each supported simplex can use its own face and endpoint. -/
theorem affineCoordinateListTransgression_relative_chain (n : ℕ)
    (b b' : Fin (n+1)→V→F) (c : OrderedListChain V)
    (hc : ∀ l∈c.support,∃ j : Fin (n+1),∃ value : F,
      ∀ v∈l,b j v=value ∧ b' j v=value) :
    evalListCochain (affineCoordinateListTransgression n b b') c=0 := by
  classical
  apply listChainMap_zero_of_supported _
    {l | ∃ j : Fin (n+1),∃ value : F,∀ v∈l,b j v=value ∧ b' j v=value} c hc
  intro l hl
  obtain ⟨j,value,hl⟩ := hl
  simp only [evalListCochain,Finsupp.linearCombination_single,one_smul]
  apply affineCoordinateListTransgression_relative_face n b b' j
    {v | b j v=value ∧ b' j v=value} value
  · exact fun _ hv=>hv.1
  · exact fun _ hv=>hv.2
  · exact hl

/-- Mixed moving-character and fixed-coordinate comparisons vanish on the
actual boundary lists whenever the fixed primitive and reference do. -/
theorem tupleCupPrimitive_list_zero_on_right {r s : ℕ}
    (a : TupleCochain F V r) (u' : TupleCochain F V (r+1))
    (b : TupleCochain F V s) (v : TupleCochain F V (s+1)) (S : Set V)
    (hb : ∀ c,(∀ i,c i∈S)→b c=0) (hv : ∀ c,(∀ i,c i∈S)→v c=0)
    (l : List V) (hl : ∀ w∈l,w∈S) :
    tupleListCochain (r+s+2) (tupleCupPrimitive a u' b v) l=0 :=
  tupleListCochain_zero_on_set _ S
    (tupleCupPrimitive_zero_on_right a u' b v S hb hv) l hl

end AsymptoticSierksma
end
end PortAffineDiskRelativeList

/-! ### CharacterProjection -/
section PortCharacterProjection
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Concrete complex projection onto a character plane. The negative
exponent gives rotation through `−2πχ(t)/p` under color translation by `t`. -/
def characterProjection (p : ℕ) [NeZero p] {G : Type*} [Fintype G] [AddCommGroup G]
    (χ : G →+ ZMod p) (g : G → ℝ) : ℂ :=
  ∑ x, (g x : ℂ) * ZMod.stdAddChar (-(χ x))

theorem continuous_characterProjection (p : ℕ) [NeZero p]
    {G : Type*} [Fintype G] [AddCommGroup G] (χ : G →+ ZMod p) :
    Continuous (characterProjection p χ) := by
  unfold characterProjection
  fun_prop

/-- Exact character equivariance, derived by finite reindexing. -/
theorem characterProjection_translate (p : ℕ) [NeZero p]
    {G : Type*} [Fintype G] [AddCommGroup G]
    (χ : G →+ ZMod p) (g : G → ℝ) (t : G) :
    characterProjection p χ (fun x=>g (x-t)) =
      ZMod.stdAddChar (-(χ t)) * characterProjection p χ g := by
  unfold characterProjection
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun x=> (g (x-t) : ℂ) * ZMod.stdAddChar (-(χ x)))]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,map_add,neg_add,AddChar.map_add_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- Standard additive character values have exactly unit norm. -/
theorem norm_stdAddChar (p : ℕ) [NeZero p] (x : ZMod p) :
    ‖ZMod.stdAddChar x‖=1 := by
  rw [ZMod.stdAddChar_apply,Circle.norm_coe]

theorem stdAddChar_ne_zero (p : ℕ) [NeZero p] (x : ZMod p) :
    ZMod.stdAddChar x≠0 := by
  intro h
  have hn := norm_stdAddChar p x
  rw [h,norm_zero] at hn
  norm_num at hn

/-- Projection nonvanishing is invariant under the entire source group,
even when the character has a nontrivial kernel. -/
theorem characterProjection_translate_ne_zero_iff (p : ℕ) [NeZero p]
    {G : Type*} [Fintype G] [AddCommGroup G]
    (χ : G →+ ZMod p) (g : G → ℝ) (t : G) :
    characterProjection p χ (fun x=>g (x-t))≠0 ↔ characterProjection p χ g≠0 := by
  rw [characterProjection_translate,mul_ne_zero_iff]
  exact and_iff_right (stdAddChar_ne_zero p _)

/-- Radial normalization into the genuine complex unit circle. -/
def normalizeComplex (z : ℂ) (hz : z≠0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    simp [norm_ne_zero_iff.mpr hz]⟩

theorem continuous_normalizeComplex :
    Continuous (fun z : {z : ℂ // z≠0}=>normalizeComplex z.val z.property) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.div
    (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    (fun z=>Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property))

/-- Radial normalization intertwines the actual circle rotation action. -/
theorem normalizeComplex_mul (a : Circle) (z : ℂ) (hz : z≠0)
    (haz : (a : ℂ)*z≠0) :
    normalizeComplex ((a : ℂ)*z) haz = a * normalizeComplex z hz := by
  apply Circle.ext
  change (a : ℂ)*z / (‖(a : ℂ)*z‖ : ℂ) = (a : ℂ)*(z / (‖z‖ : ℂ))
  rw [norm_mul,Circle.norm_coe,one_mul]
  ring

section GeometricProjection
variable (p : ℕ) [NeZero p] (I G D : Type*)
    [Fintype I] [Fintype G] [AddCommGroup G] [Nonempty I]

/-- An actual character component of the actual continuous geometric test map. -/
def geometricCharacterComponent (f : RealSimplex I → D → ℝ)
    (χ : G →+ ZMod p) (j : Option D) (z : DeletedJoin I G) : ℂ :=
  characterProjection p χ (fun x=>geometricTestMap I G D f z x j)

theorem continuous_geometricCharacterComponent (f : RealSimplex I → D → ℝ)
    (hf : Continuous f) (χ : G →+ ZMod p) (j : Option D) :
    Continuous (geometricCharacterComponent p I G D f χ j) := by
  apply (continuous_characterProjection p χ).comp
  apply continuous_pi
  intro x
  exact (continuous_apply j).comp ((continuous_apply x).comp (continuous_geometricTestMap I G D f hf))

/-- A nonzero character component defines a genuine invariant open subset. -/
def characterComponentOpen (f : RealSimplex I → D → ℝ)
    (χ : G →+ ZMod p) (j : Option D) : Set (DeletedJoin I G) :=
  {z | geometricCharacterComponent p I G D f χ j z≠0}

theorem isOpen_characterComponentOpen (f : RealSimplex I → D → ℝ)
    (hf : Continuous f) (χ : G →+ ZMod p) (j : Option D) :
    IsOpen (characterComponentOpen p I G D f χ j) :=
  isOpen_ne_fun (continuous_geometricCharacterComponent p I G D f hf χ j) continuous_const

/-- The local map transforms through exactly the chosen character. -/
theorem geometricCharacterComponent_translate (f : RealSimplex I → D → ℝ)
    (χ : G →+ ZMod p) (j : Option D) (t : G) (z : DeletedJoin I G) :
    geometricCharacterComponent p I G D f χ j (permuteDeletedJoin I G (Equiv.addRight t) z) =
      ZMod.stdAddChar (-(χ t)) * geometricCharacterComponent p I G D f χ j z := by
  unfold geometricCharacterComponent
  rw [geometricTestMap_permute]
  simpa only [Equiv.addRight_symm_apply,← sub_eq_add_neg] using
    characterProjection_translate p χ (fun x=>geometricTestMap I G D f z x j) t

theorem characterComponentOpen_translate_iff (f : RealSimplex I → D → ℝ)
    (χ : G →+ ZMod p) (j : Option D) (t : G) (z : DeletedJoin I G) :
    permuteDeletedJoin I G (Equiv.addRight t) z∈characterComponentOpen p I G D f χ j ↔
      z∈characterComponentOpen p I G D f χ j := by
  change geometricCharacterComponent p I G D f χ j _≠0 ↔ _
  rw [geometricCharacterComponent_translate,mul_ne_zero_iff]
  exact and_iff_right (stdAddChar_ne_zero p _)

/-- Normalize only where this actual character component is nonzero. -/
def localCharacterCircleMap (f : RealSimplex I → D → ℝ)
    (χ : G →+ ZMod p) (j : Option D) :
    characterComponentOpen p I G D f χ j → Circle :=
  fun z=>normalizeComplex (geometricCharacterComponent p I G D f χ j z.val) z.property

theorem continuous_localCharacterCircleMap (f : RealSimplex I → D → ℝ)
    (hf : Continuous f) (χ : G →+ ZMod p) (j : Option D) :
    Continuous (localCharacterCircleMap p I G D f χ j) := by
  have hc : Continuous (fun z : characterComponentOpen p I G D f χ j =>
      (⟨geometricCharacterComponent p I G D f χ j z.val, z.property⟩ :
        {z : ℂ // z ≠ 0})) :=
    ((continuous_geometricCharacterComponent p I G D f hf χ j).comp continuous_subtype_val).subtype_mk _
  unfold localCharacterCircleMap
  simpa only [Function.comp_def] using continuous_normalizeComplex.comp hc

/-- Exact equivariance of the normalized local character target. -/
theorem localCharacterCircleMap_translate (f : RealSimplex I → D → ℝ)
    (χ : G →+ ZMod p) (j : Option D) (t : G)
    (z : characterComponentOpen p I G D f χ j) :
    localCharacterCircleMap p I G D f χ j
      ⟨permuteDeletedJoin I G (Equiv.addRight t) z.val,
        (characterComponentOpen_translate_iff p I G D f χ j t z.val).mpr z.property⟩ =
      ZMod.toCircle (-(χ t)) * localCharacterCircleMap p I G D f χ j z := by
  apply Circle.ext
  change geometricCharacterComponent p I G D f χ j _ /
    (‖geometricCharacterComponent p I G D f χ j _‖ : ℂ) =
      (ZMod.toCircle (-(χ t)) : ℂ) *
        (geometricCharacterComponent p I G D f χ j z.val /
          (‖geometricCharacterComponent p I G D f χ j z.val‖ : ℂ))
  rw [geometricCharacterComponent_translate,norm_mul,norm_stdAddChar,one_mul]
  rw [ZMod.stdAddChar_apply]
  ring
end GeometricProjection
end AsymptoticSierksma
end
end PortCharacterProjection

/-! ### TriangularProduct -/
section PortTriangularProduct
/-! The surviving monomial of a triangular product, directly in a ring
with coordinate dimension truncations. Algebraic independence is not used. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

def choiceMultiplicity {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (b : B) : ℕ := (Finset.univ.filter (fun a => f a=b)).card

theorem sum_choiceMultiplicity {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (f : A → B) :
    ∑ b, choiceMultiplicity f b = Fintype.card A := by
  unfold choiceMultiplicity
  exact (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := f) (fun _ _ => Finset.mem_univ _)).symm

theorem sum_choice_weight {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (f : A → B) (w : B → ℕ) :
    ∑ b, choiceMultiplicity f b * w b = ∑ a, w (f a) := by
  simpa [choiceMultiplicity] using Finset.sum_fiberwise' Finset.univ f w

/-- A downward choice in every factor cannot fit all the original
multiplicity caps unless every choice is the original leading coordinate. -/
theorem choice_eq_leading_of_caps {A : Type*} [Fintype A]
    {k : ℕ} (lead choice : A → Fin k)
    (hdown : ∀ a, choice a ≤ lead a)
    (hcap : ∀ j, choiceMultiplicity choice j ≤ choiceMultiplicity lead j) :
    choice = lead := by
  have hsum : ∑ j, choiceMultiplicity choice j = ∑ j, choiceMultiplicity lead j := by
    rw [sum_choiceMultiplicity, sum_choiceMultiplicity]
  have hcounts : ∀ j, choiceMultiplicity choice j = choiceMultiplicity lead j := by
    intro j
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hcap j)).mp hsum j (Finset.mem_univ j)
  have hweight : ∑ a, (choice a).val = ∑ a, (lead a).val := by
    rw [← sum_choice_weight choice Fin.val, ← sum_choice_weight lead Fin.val]
    simp_rw [hcounts]
  funext a
  apply Fin.ext
  exact (Finset.sum_eq_sum_iff_of_le (fun a _ => (show (choice a).val ≤ (lead a).val from hdown a))).mp hweight a (Finset.mem_univ a)

theorem prod_choice_eq_powers {R A B : Type*} [CommMonoid R]
    [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) (t : B → R) :
    ∏ a, t (f a) = ∏ b, t b ^ choiceMultiplicity f b := by
  simpa [choiceMultiplicity] using (Finset.prod_fiberwise' Finset.univ f t).symm

/-- The character-product calculation after the coordinate dimension
truncations. Every nonleading term exceeds a cap and vanishes. -/
theorem triangular_product_truncated {R A : Type*} [CommSemiring R]
    [Fintype A] [DecidableEq A] {k : ℕ}
    (lead : A → Fin k) (c : A → Fin k → R) (t : Fin k → R)
    (htri : ∀ a j, lead a < j → c a j = 0)
    (hnil : ∀ j, t j ^ (choiceMultiplicity lead j + 1) = 0) :
    (∏ a, ∑ j, c a j * t j) =
      (∏ a, c a (lead a)) * ∏ j, t j ^ choiceMultiplicity lead j := by
  classical
  rw [Fintype.prod_sum]
  have hv (choice : A → Fin k) (hne : choice ≠ lead) :
      (∏ a, c a (choice a) * t (choice a)) = 0 := by
    by_cases hdown : ∀ a, choice a ≤ lead a
    · have hncap : ¬ ∀ j, choiceMultiplicity choice j ≤ choiceMultiplicity lead j :=
        fun hc => hne (choice_eq_leading_of_caps lead choice hdown hc)
      push_neg at hncap
      obtain ⟨j,hj⟩ := hncap
      rw [Finset.prod_mul_distrib, prod_choice_eq_powers]
      have hz : t j ^ choiceMultiplicity choice j = 0 := by
        have he : choiceMultiplicity choice j =
            choiceMultiplicity lead j + 1 +
            (choiceMultiplicity choice j - (choiceMultiplicity lead j + 1)) := by omega
        rw [he, pow_add, hnil, zero_mul]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]
    · push_neg at hdown
      obtain ⟨a,ha⟩ := hdown
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [htri a (choice a) ha, zero_mul])
  rw [Finset.sum_eq_single lead]
  · rw [Finset.prod_mul_distrib, prod_choice_eq_powers]
  · intro choice _ hne
    exact hv choice hne
  · simp

end AsymptoticSierksma
end
end PortTriangularProduct

/-! ### CharacterProduct -/
section PortCharacterProduct
/-!
# The prime-power character product

The indices below are proved to enumerate actual nonzero binary characters,
or exactly one representative of each inverse pair at odd primes. Their
last-coordinate counts give the manuscript dimensions. The triangular
product is evaluated directly in a truncated coefficient algebra.
-/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Characters normalized by their last nonzero coordinate. The last coefficient
is one of `1,…,m`, while all preceding coefficients are arbitrary. -/
abbrev CharacterIndex (p k m : ℕ) :=
  Σ i : Fin k, (Fin i.val → ZMod p) × Fin m

/-- The actual character vector encoded by the index. -/
def characterVector (p k m : ℕ) (a : CharacterIndex p k m) : Fin k → ZMod p :=
  fun j => if h : j.val < a.1.val then a.2.1 ⟨j.val,h⟩
    else if j = a.1 then (a.2.2.val+1 : ℕ) else 0

@[simp] theorem characterVector_lead (p k m : ℕ) (a : CharacterIndex p k m) :
    characterVector p k m a a.1 = (a.2.2.val+1 : ℕ) := by
  simp [characterVector]

theorem characterVector_above (p k m : ℕ) (a : CharacterIndex p k m)
    (j : Fin k) (hj : a.1 < j) : characterVector p k m a j = 0 := by
  have hne : j ≠ a.1 := by omega
  simp [characterVector, show ¬j.val<a.1.val by omega, hne]

theorem characterVector_lead_ne_zero (p k m : ℕ) [Fact p.Prime]
    (hm : m < p) (a : CharacterIndex p k m) : characterVector p k m a a.1 ≠ 0 := by
  rw [characterVector_lead, ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := a.2.2.isLt; omega)

theorem characterVector_ne_zero (p k m : ℕ) [Fact p.Prime]
    (hm : m < p) (a : CharacterIndex p k m) : characterVector p k m a ≠ 0 := by
  intro h
  exact characterVector_lead_ne_zero p k m hm a (congrFun h a.1)

/-- Exactly `m*p^i` normalized characters have final coordinate `i`. -/
theorem character_lead_count (p k m : ℕ) [Fact p.Prime] (i : Fin k) :
    choiceMultiplicity (fun a : CharacterIndex p k m => a.1) i = m*p^i.val := by
  unfold choiceMultiplicity
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.sigmaSubtype (β := fun i : Fin k =>
    (Fin i.val → ZMod p) × Fin m) i)]
  simp [Fintype.card_prod, Nat.mul_comm]

/-- Repeating every character `q` times multiplies every coordinate count by `q`. -/
theorem repeated_character_lead_count (p k m q : ℕ) [Fact p.Prime] (i : Fin k) :
    choiceMultiplicity (fun a : Fin q × CharacterIndex p k m => a.2.1) i =
      q*(m*p^i.val) := by
  unfold choiceMultiplicity
  rw [← Fintype.card_subtype]
  let e : {a : Fin q × CharacterIndex p k m // a.2.1=i} ≃
      Fin q × {a : CharacterIndex p k m // a.1=i} :=
    { toFun := fun a => (a.1.1, ⟨a.1.2,a.2⟩)
      invFun := fun a => ⟨(a.1,a.2.1),a.2.2⟩
      left_inv := by intro a; rfl
      right_inv := by intro a; rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_subtype]
  exact congrArg (q * ·) (character_lead_count p k m i)

/-- The scalar leading coefficient of the repeated normalized character product. -/
def characterLeadingUnit (p k m q : ℕ) [Fact p.Prime] : ZMod p :=
  ∏ a : Fin q × CharacterIndex p k m, characterVector p k m a.2 a.2.1

theorem characterLeadingUnit_ne_zero (p k m q : ℕ) [Fact p.Prime] (hm : m<p) :
    characterLeadingUnit p k m q ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun a _ => characterVector_lead_ne_zero p k m hm a.2)

/-- The actual repeated character product collapses under precisely the
coordinate dimension truncations. No algebraic independence is assumed. -/
theorem character_product_truncated (p k m q : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] [Algebra (ZMod p) R] (t : Fin k → R)
    (hnil : ∀ i, t i ^ (q*(m*p^i.val)+1)=0) :
    (∏ a : Fin q × CharacterIndex p k m,
      ∑ j, algebraMap (ZMod p) R (characterVector p k m a.2 j)*t j) =
      algebraMap (ZMod p) R (characterLeadingUnit p k m q) *
        ∏ j, t j ^ (q*(m*p^j.val)) := by
  have h := triangular_product_truncated
    (fun a : Fin q × CharacterIndex p k m => a.2.1)
    (fun a j => algebraMap (ZMod p) R (characterVector p k m a.2 j)) t
    (fun a j hj => by rw [characterVector_above p k m a.2 j hj, map_zero])
    (fun j => by rw [repeated_character_lead_count]; exact hnil j)
  simpa only [repeated_character_lead_count, characterLeadingUnit, map_prod] using h


/-- The final nonzero coordinate is intrinsic to a character. -/
theorem last_nonzero_coordinate {p k : ℕ} (c : Fin k → ZMod p) (hc : c ≠ 0) :
    ∃ i : Fin k, c i ≠ 0 ∧ ∀ j, i < j → c j = 0 := by
  classical
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hc
    funext i
    have hi : i ∉ s := by simp [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa [s] using hi
  refine ⟨s.max' hs, (Finset.mem_filter.mp (Finset.max'_mem s hs)).2, ?_⟩
  intro j hj
  by_contra hcj
  have hjmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
  have := Finset.le_max' s j hjmem
  omega

/-- A character with final coefficient in `1,…,m` has the advertised index. -/
theorem exists_characterIndex_of_last {p k m : ℕ} [Fact p.Prime]
    (c : Fin k → ZMod p) (i : Fin k) (hi : c i ≠ 0)
    (habove : ∀ j, i < j → c j=0) (hm : (c i).val ≤ m) :
    ∃ a : CharacterIndex p k m, characterVector p k m a = c := by
  have hv : 0 < (c i).val := ZMod.val_pos.mpr hi
  refine ⟨⟨i, (fun j => c ⟨j.val, by omega⟩), ⟨(c i).val-1,by omega⟩⟩, ?_⟩
  funext j
  dsimp [characterVector]
  split_ifs with hji hje
  · rfl
  · subst j
    rw [Nat.sub_add_cancel hv, ZMod.natCast_zmod_val]
  · symm
    apply habove j
    have hne : j.val ≠ i.val := fun h => hje (Fin.ext h)
    omega

/-- All nonzero characters occur in the full final-coefficient range. -/
theorem characterVector_surjective_nonzero (p k : ℕ) [Fact p.Prime]
    (c : Fin k → ZMod p) (hc : c≠0) :
    ∃ a : CharacterIndex p k (p-1), characterVector p k (p-1) a=c := by
  obtain ⟨i,hi,habove⟩ := last_nonzero_coordinate c hc
  exact exists_characterIndex_of_last c i hi habove (by have := (c i).val_lt; omega)

/-- Equal character vectors have equal final coordinates. -/
theorem characterVector_lead_eq {p k m : ℕ} [Fact p.Prime] (hm : m<p)
    (a b : CharacterIndex p k m) (h : characterVector p k m a=characterVector p k m b) :
    a.1=b.1 := by
  rcases lt_trichotomy a.1 b.1 with hab | hab | hab
  · have he := congrFun h b.1
    rw [characterVector_above p k m a b.1 hab] at he
    exact False.elim (characterVector_lead_ne_zero p k m hm b he.symm)
  · exact hab
  · have he := congrFun h a.1
    rw [characterVector_above p k m b a.1 hab] at he
    exact False.elim (characterVector_lead_ne_zero p k m hm a he)

/-- The indexing has no duplicates. -/
theorem characterVector_injective (p k m : ℕ) [Fact p.Prime] (hm : m<p) :
    Function.Injective (characterVector p k m) := by
  intro a b h
  have hl := characterVector_lead_eq hm a b h
  rcases a with ⟨i, f, r⟩
  rcases b with ⟨j, g, s⟩
  dsimp at hl
  subst j
  have hrs : r=s := by
    have he := congrArg ZMod.val (congrFun h i)
    simp only [characterVector, lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at he
    exact Fin.ext (by omega)
  have hfg : f=g := by
    funext t
    have he := congrFun h ⟨t.val,by omega⟩
    simpa [characterVector,t.isLt] using he
  subst g
  subst s
  rfl

/-- In odd characteristic every nonzero character has a representative or
its negative with last coefficient in `1,…,a`, for `p=2a+1`. -/
theorem odd_character_representative (a k : ℕ) [Fact (2*a+1).Prime]
    (c : Fin k → ZMod (2*a+1)) (hc : c≠0) :
    ∃ u : CharacterIndex (2*a+1) k a,
      characterVector (2*a+1) k a u=c ∨ characterVector (2*a+1) k a u = -c := by
  obtain ⟨i,hi,habove⟩ := last_nonzero_coordinate c hc
  by_cases hsmall : (c i).val ≤ a
  · obtain ⟨u,hu⟩ := exists_characterIndex_of_last c i hi habove hsmall
    exact ⟨u,Or.inl hu⟩
  · have hneg : (-c i).val ≤ a := by
      let : NeZero (c i) := ⟨hi⟩
      rw [ZMod.val_neg_of_ne_zero]
      omega
    obtain ⟨u,hu⟩ := exists_characterIndex_of_last (-c) i (neg_ne_zero.mpr hi)
      (fun j hj => by change -c j=0; rw [habove j hj, neg_zero]) hneg
    exact ⟨u,Or.inr hu⟩


/-- The half-range contains no pair of opposite characters. -/
theorem odd_character_not_opposite (a k : ℕ) [Fact (2*a+1).Prime]
    (u v : CharacterIndex (2*a+1) k a) :
    characterVector (2*a+1) k a u ≠ -characterVector (2*a+1) k a v := by
  intro h
  have hl : u.1=v.1 := by
    rcases lt_trichotomy u.1 v.1 with huv | huv | huv
    · have he := congrFun h v.1
      rw [characterVector_above (2*a+1) k a u v.1 huv] at he
      exact False.elim (characterVector_lead_ne_zero (2*a+1) k a (by omega) v
        (neg_eq_zero.mp he.symm))
    · exact huv
    · have he := congrFun h u.1
      change characterVector (2*a+1) k a u u.1 =
        -characterVector (2*a+1) k a v u.1 at he
      rw [characterVector_above (2*a+1) k a v u.1 huv, neg_zero] at he
      exact False.elim (characterVector_lead_ne_zero (2*a+1) k a (by omega) u he)
  have hv : characterVector (2*a+1) k a v u.1 = (v.2.2.val+1:ℕ) := by
    rw [hl,characterVector_lead]
  have he := congrFun h u.1
  change characterVector (2*a+1) k a u u.1 = -characterVector (2*a+1) k a v u.1 at he
  rw [characterVector_lead,hv] at he
  have hz : (((u.2.2.val+1)+(v.2.2.val+1):ℕ) : ZMod (2*a+1))=0 := by
    push_cast at he ⊢
    linear_combination he
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact (Nat.not_dvd_of_pos_of_lt (by omega)
    (by have := u.2.2.isLt; have := v.2.2.isLt; omega)) hd

/-- Exactly one selected character lies in each inverse pair. -/
theorem odd_character_representative_unique (a k : ℕ) [Fact (2*a+1).Prime]
    (c : Fin k → ZMod (2*a+1)) (hc : c≠0) :
    ∃! u : CharacterIndex (2*a+1) k a,
      characterVector (2*a+1) k a u=c ∨ characterVector (2*a+1) k a u = -c := by
  obtain ⟨u,hu⟩ := odd_character_representative a k c hc
  refine ⟨u,hu,?_⟩
  intro v hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact characterVector_injective (2*a+1) k a (by omega) (hv.trans hu.symm)
  · exact False.elim (odd_character_not_opposite a k v u (by rw [hv,hu]))
  · exact False.elim (odd_character_not_opposite a k u v (by rw [hu,hv]))
  · exact characterVector_injective (2*a+1) k a (by omega) (hv.trans hu.symm)

/-- At two, the selected index lists all nonzero characters exactly once. -/
theorem binary_character_representative_unique (k : ℕ)
    (c : Fin k → ZMod 2) (hc : c≠0) :
    ∃! u : CharacterIndex 2 k 1, characterVector 2 k 1 u=c := by
  obtain ⟨u,hu⟩ := characterVector_surjective_nonzero 2 k c hc
  refine ⟨u,hu,?_⟩
  intro v hv
  exact characterVector_injective 2 k 1 (by decide) (hv.trans hu.symm)

/-- At odd `p=2a+1`, the character factor count in coordinate `i` is
half the manuscript's real degree `n_i=(d+1)(p-1)p^i`. -/
theorem odd_character_coordinate_degree (a k d : ℕ) [Fact (2*a+1).Prime]
    (i : Fin k) :
    2 * choiceMultiplicity
      (fun u : Fin (d+1) × CharacterIndex (2*a+1) k a => u.2.1) i =
      (d+1)*((2*a+1)-1)*(2*a+1)^i.val := by
  rw [repeated_character_lead_count]
  simp only [Nat.add_sub_cancel]
  ring

/-- At two each sign character has degree one. -/
theorem binary_character_coordinate_degree (k d : ℕ) (i : Fin k) :
    choiceMultiplicity (fun u : Fin (d+1) × CharacterIndex 2 k 1 => u.2.1) i =
      (d+1)*2^i.val := by
  rw [repeated_character_lead_count]
  simp

/-- The surviving coefficient is a unit in every coefficient algebra. -/
theorem characterLeadingUnit_isUnit (p k m q : ℕ) [Fact p.Prime] (hm : m<p)
    {R : Type*} [CommRing R] [Algebra (ZMod p) R] :
    IsUnit (algebraMap (ZMod p) R (characterLeadingUnit p k m q)) :=
  (isUnit_iff_ne_zero.mpr (characterLeadingUnit_ne_zero p k m q hm)).map
    (algebraMap (ZMod p) R)


/-- The odd-prime character product, one factor per inverse pair and `d+1`
copies, has precisely its unit-coefficient top monomial after truncation. -/
theorem odd_character_product_truncated (a k d : ℕ) [Fact (2*a+1).Prime]
    {R : Type*} [CommRing R] [Algebra (ZMod (2*a+1)) R] (t : Fin k → R)
    (hnil : ∀ i, t i ^ ((d+1)*(a*(2*a+1)^i.val)+1)=0) :
    ∃ η : ZMod (2*a+1), η≠0 ∧
      (∏ u : Fin (d+1) × CharacterIndex (2*a+1) k a,
        ∑ j, algebraMap (ZMod (2*a+1)) R (characterVector (2*a+1) k a u.2 j)*t j) =
      algebraMap (ZMod (2*a+1)) R η * ∏ j, t j ^ ((d+1)*(a*(2*a+1)^j.val)) := by
  exact ⟨characterLeadingUnit (2*a+1) k a (d+1),
    characterLeadingUnit_ne_zero (2*a+1) k a (d+1) (by omega),
    character_product_truncated (2*a+1) k a (d+1) t hnil⟩

/-- At two all nonzero characters are sign characters and the coefficient
of the surviving monomial is one. -/
theorem binary_character_product_truncated (k d : ℕ)
    {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (t : Fin k → R)
    (hnil : ∀ i, t i ^ ((d+1)*2^i.val+1)=0) :
    (∏ u : Fin (d+1) × CharacterIndex 2 k 1,
      ∑ j, algebraMap (ZMod 2) R (characterVector 2 k 1 u.2 j)*t j) =
      ∏ j, t j ^ ((d+1)*2^j.val) := by
  have h := character_product_truncated 2 k 1 (d+1) t (by simpa using hnil)
  have hunit : characterLeadingUnit 2 k 1 (d+1)=1 := by
    unfold characterLeadingUnit
    apply Finset.prod_eq_one
    intro u hu
    rw [characterVector_lead]
    simp
  simpa [hunit] using h

end AsymptoticSierksma
end
end PortCharacterProduct

/-! ### CharacterFourier -/
section PortCharacterFourier
/-!
# Actual Fourier coordinates of the color representation

The character values below are the standard complex roots of unity evaluated
on the dot product. Orthogonality gives exact finite Fourier inversion. Thus
the mean-zero regular representation is detected by the nontrivial characters;
for real vectors it suffices to choose one member of each inverse pair. At two
the same coordinates are the actual real sign sums.
-/

noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual standard character of an elementary abelian color group. -/
def vectorCharacter (p k : ℕ) [NeZero p] (c x : Fin k → ZMod p) : ℂ :=
  ZMod.stdAddChar (∑ i, c i*x i)

@[simp] theorem vectorCharacter_zero (p k : ℕ) [NeZero p] (x : Fin k → ZMod p) :
    vectorCharacter p k 0 x=1 := by simp [vectorCharacter]

@[simp] theorem vectorCharacter_at_zero (p k : ℕ) [NeZero p] (c : Fin k → ZMod p) :
    vectorCharacter p k c 0=1 := by simp [vectorCharacter]

theorem vectorCharacter_add (p k : ℕ) [NeZero p] (c x y : Fin k → ZMod p) :
    vectorCharacter p k c (x+y)=vectorCharacter p k c x*vectorCharacter p k c y := by
  simp [vectorCharacter,mul_add,Finset.sum_add_distrib,AddChar.map_add_eq_mul]

theorem vectorCharacter_symm (p k : ℕ) [NeZero p] (c x : Fin k → ZMod p) :
    vectorCharacter p k c x=vectorCharacter p k x c := by
  simp [vectorCharacter,mul_comm]

def vectorAddChar (p k : ℕ) [NeZero p] (c : Fin k → ZMod p) :
    AddChar (Fin k → ZMod p) ℂ where
  toFun := vectorCharacter p k c
  map_zero_eq_one' := vectorCharacter_at_zero p k c
  map_add_eq_mul' := vectorCharacter_add p k c

@[simp] theorem vectorAddChar_apply (p k : ℕ) [NeZero p] (c x : Fin k → ZMod p) :
    vectorAddChar p k c x=vectorCharacter p k c x := rfl

theorem vectorAddChar_ne_one (p k : ℕ) [NeZero p] (c : Fin k → ZMod p) (hc : c≠0) :
    vectorAddChar p k c≠1 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, c i≠0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  intro he
  have hx := congrArg (fun ψ : AddChar (Fin k → ZMod p) ℂ => ψ (Pi.single i 1)) he
  have hval : vectorAddChar p k c (Pi.single i 1)=ZMod.stdAddChar (c i) := by
    simp [vectorAddChar,vectorCharacter,Pi.single_apply]
  rw [hval] at hx
  change ZMod.stdAddChar (c i)=1 at hx
  have hz : ZMod.stdAddChar (0 : ZMod p)=1 := AddChar.map_zero_eq_one _
  exact hi (ZMod.injective_stdAddChar (hx.trans hz.symm))

/-- Orthogonality for the actual dot-product characters, over every positive modulus. -/
theorem sum_vectorCharacter (p k : ℕ) [NeZero p] (c : Fin k → ZMod p) :
    (∑ x : Fin k → ZMod p, vectorCharacter p k c x) =
      if c=0 then ((p^k:ℕ):ℂ) else 0 := by
  classical
  by_cases hc : c=0
  · simp [hc]
  · rw [ite_eq_right hc]
    simpa only [vectorAddChar_apply] using AddChar.sum_eq_zero_of_ne_one (vectorAddChar_ne_one p k c hc)

/-- Orthogonality in the dual variable uses the symmetry of the dot product. -/
theorem sum_vectorCharacter_dual (p k : ℕ) [NeZero p] (x : Fin k → ZMod p) :
    (∑ c : Fin k → ZMod p, vectorCharacter p k c x) =
      if x=0 then ((p^k:ℕ):ℂ) else 0 := by
  simp_rw [vectorCharacter_symm p k]
  exact sum_vectorCharacter p k x

/-- Fourier coefficients of a real color-coordinate vector, with positive exponent. -/
def characterFourier (p k : ℕ) [NeZero p] (c : Fin k → ZMod p)
    (g : (Fin k → ZMod p) → ℝ) : ℂ :=
  ∑ x, (g x:ℂ)*vectorCharacter p k c x

/-- Exact unnormalized inversion of the actual character coefficient family. -/
theorem characterFourier_inversion (p k : ℕ) [NeZero p]
    (g : (Fin k → ZMod p) → ℝ) (y : Fin k → ZMod p) :
    (∑ c, characterFourier p k c g*vectorCharacter p k c (-y)) =
      (p^k:ℕ)*(g y:ℂ) := by
  classical
  unfold characterFourier
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,←vectorCharacter_add,←Finset.mul_sum,sum_vectorCharacter_dual]
  have he (x : Fin k → ZMod p) : x + -y=0 ↔ x=y := add_neg_eq_zero
  simp only [he,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

/-- Vanishing of the mean and all nontrivial Fourier coordinates forces zero. -/
theorem characterFourier_zero_of_all_nontrivial (p k : ℕ) [NeZero p]
    (g : (Fin k → ZMod p) → ℝ) (hmean : ∑ x,g x=0)
    (hzero : ∀ c : Fin k → ZMod p, c≠0 → characterFourier p k c g=0) : g=0 := by
  have hall (c : Fin k → ZMod p) : characterFourier p k c g=0 := by
    by_cases hc : c=0
    · subst c
      simpa [characterFourier,←Complex.ofReal_sum] using congrArg Complex.ofReal hmean
    · exact hzero c hc
  funext y
  have he := characterFourier_inversion p k g y
  simp only [hall,zero_mul,Finset.sum_const_zero] at he
  have hcard : ((p^k:ℕ):ℂ)≠0 := by exact_mod_cast pow_ne_zero k (NeZero.ne p)
  have hy : (g y:ℂ)=0 := (mul_eq_zero.mp he.symm).resolve_left hcard
  exact_mod_cast hy

/-- Every nonzero augmentation vector has a nonzero nontrivial character coordinate. -/
theorem exists_characterFourier_ne_zero (p k : ℕ) [NeZero p]
    (g : (Fin k → ZMod p) → ℝ) (hmean : ∑ x,g x=0) (hg : g≠0) :
    ∃ c : Fin k → ZMod p, c≠0 ∧ characterFourier p k c g≠0 := by
  by_contra h
  push Not at h
  exact hg (characterFourier_zero_of_all_nontrivial p k g hmean h)

end AsymptoticSierksma

namespace AsymptoticSierksma

/-- Negating the character label conjugates its value. -/
theorem vectorCharacter_neg (p k : ℕ) [NeZero p] (c x : Fin k → ZMod p) :
    vectorCharacter p k (-c) x=star (vectorCharacter p k c x) := by
  unfold vectorCharacter
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  have hc : 0 < ringChar (ZMod p) := by simpa only [ZMod.ringChar_zmod_n] using NeZero.pos p
  exact (AddChar.starComp_apply (φ := ZMod.stdAddChar) hc (∑ i,c i*x i)).symm

/-- In a real color vector the two inverse-character Fourier coefficients
are conjugate, so either member of a pair detects the same nonvanishing. -/
theorem characterFourier_neg (p k : ℕ) [NeZero p] (c : Fin k → ZMod p)
    (g : (Fin k → ZMod p) → ℝ) :
    characterFourier p k (-c) g=star (characterFourier p k c g) := by
  simp [characterFourier,vectorCharacter_neg]

/-- The zero character is exactly the mean coordinate. -/
@[simp] theorem characterFourier_zero (p k : ℕ) [NeZero p]
    (g : (Fin k → ZMod p) → ℝ) : characterFourier p k 0 g=(∑ x,g x:ℝ) := by
  simp [characterFourier]

/-- The selected half-range of actual inverse-character pairs detects every
nonzero real augmentation vector. -/
theorem exists_half_characterFourier_ne_zero (a k : ℕ) [Fact (2*a+1).Prime]
    (g : (Fin k → ZMod (2*a+1)) → ℝ) (hmean : ∑ x,g x=0) (hg : g≠0) :
    ∃ u : CharacterIndex (2*a+1) k a,
      characterFourier (2*a+1) k (characterVector (2*a+1) k a u) g≠0 := by
  obtain ⟨c,hc,hfourier⟩ := exists_characterFourier_ne_zero (2*a+1) k g hmean hg
  obtain ⟨u,hu⟩ := odd_character_representative a k c hc
  refine ⟨u,?_⟩
  rcases hu with hu | hu
  · rwa [hu]
  · rw [hu,characterFourier_neg]
    exact star_ne_zero.mpr hfourier

/-- The standard character at two is the actual real sign. -/
theorem stdAddChar_two (x : ZMod 2) : ZMod.stdAddChar x=((-1:ℝ)^x.val:ℝ) := by
  have hone : ZMod.stdAddChar (1:ZMod 2)=(-1:ℂ) := by
    have hsq : ZMod.stdAddChar (1:ZMod 2)*ZMod.stdAddChar (1:ZMod 2)=1 := by
      rw [←AddChar.map_add_eq_mul]
      change ZMod.stdAddChar (0:ZMod 2)=1
      exact AddChar.map_zero_eq_one _
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · have hz : ZMod.stdAddChar (0:ZMod 2)=1 := AddChar.map_zero_eq_one _
      have hf := ZMod.injective_stdAddChar (h.trans hz.symm)
      norm_num at hf
    · exact h
  fin_cases x
  · change ZMod.stdAddChar (0:ZMod 2)=(((-1:ℝ)^0):ℂ)
    simp only [AddChar.map_zero_eq_one,pow_zero]
  · change ZMod.stdAddChar (1:ZMod 2)=Complex.ofReal ((-1:ℝ)^(1:ZMod 2).val)
    rw [hone]
    norm_num [ZMod.val_one]

/-- The real sign character of the binary color group. -/
def binaryCharacter (k : ℕ) (c x : Fin k → ZMod 2) : ℝ :=
  (-1)^(∑ i,c i*x i).val

/-- Binary Fourier coordinates are real sign sums. -/
def binaryFourier (k : ℕ) (c : Fin k → ZMod 2)
    (g : (Fin k → ZMod 2) → ℝ) : ℝ := ∑ x,g x*binaryCharacter k c x

@[simp] theorem vectorCharacter_two (k : ℕ) (c x : Fin k → ZMod 2) :
    vectorCharacter 2 k c x=(binaryCharacter k c x:ℂ) :=
  stdAddChar_two _

@[simp] theorem binaryFourier_coe (k : ℕ) (c : Fin k → ZMod 2)
    (g : (Fin k → ZMod 2) → ℝ) :
    (binaryFourier k c g:ℂ)=characterFourier 2 k c g := by
  simp [binaryFourier,characterFourier]

/-- Actual real sign coordinates detect nonzero binary augmentation vectors. -/
theorem exists_binaryFourier_ne_zero (k : ℕ) (g : (Fin k → ZMod 2) → ℝ)
    (hmean : ∑ x,g x=0) (hg : g≠0) :
    ∃ c : Fin k → ZMod 2, c≠0 ∧ binaryFourier k c g≠0 := by
  obtain ⟨c,hc,hfourier⟩ := exists_characterFourier_ne_zero 2 k g hmean hg
  refine ⟨c,hc,?_⟩
  intro hzero
  apply hfourier
  rw [←binaryFourier_coe,hzero,Complex.ofReal_zero]

/-- The actual enumeration of binary sign lines contains a detecting line. -/
theorem exists_binary_characterIndex_fourier_ne_zero (k : ℕ)
    (g : (Fin k → ZMod 2) → ℝ) (hmean : ∑ x,g x=0) (hg : g≠0) :
    ∃ u : CharacterIndex 2 k 1, binaryFourier k (characterVector 2 k 1 u) g≠0 := by
  obtain ⟨c,hc,hfourier⟩ := exists_binaryFourier_ne_zero k g hmean hg
  obtain ⟨u,hu⟩ := characterVector_surjective_nonzero 2 k c hc
  exact ⟨u,by simpa only [hu] using hfourier⟩

end AsymptoticSierksma
end
end PortCharacterFourier

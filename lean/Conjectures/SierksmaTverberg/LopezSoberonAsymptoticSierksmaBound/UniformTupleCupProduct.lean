import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantRefinement
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.FiniteStarApproximation
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.OrderedJoinComplex
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.SmallTargetCochains
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.UniformTupleCup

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

/-! ### PolygonFaceLabel -/
section PortPolygonFaceLabel
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- An explicit label on each polygon vertex or edge: the finite-field
average of its vertices. Odd characteristic makes both possible denominators units. -/
def polygonFaceLabel (p : ℕ) [Fact p.Prime] (s : BarycentricVertex (polygonComplex p)) : ZMod p :=
  (∑x∈s.val,x)/(s.val.card : ZMod p)

theorem polygonFace_card_ne_zero (p : ℕ) [Fact p.Prime] (hp : 2<p)
    (s : BarycentricVertex (polygonComplex p)) : (s.val.card : ZMod p)≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt s.property.1.card_pos
    (lt_of_le_of_lt (polygonComplex_card_le p s.val s.property) hp)

def polygonFaceTranslate (p : ℕ) [NeZero p] (j : ZMod p)
    (s : BarycentricVertex (polygonComplex p)) : BarycentricVertex (polygonComplex p) :=
  ⟨s.val.image (fun x=>j+x),polygonComplex_translate p s.val s.property j⟩

/-- This actual target label transforms by the standard additive character. -/
theorem polygonFaceLabel_translate (p : ℕ) [Fact p.Prime] (hp : 2<p)
    (j : ZMod p) (s : BarycentricVertex (polygonComplex p)) :
    polygonFaceLabel p (polygonFaceTranslate p j s)=polygonFaceLabel p s+j := by
  have hinj : Function.Injective (fun x : ZMod p=>j+x) := fun x y h=>add_left_cancel h
  unfold polygonFaceLabel polygonFaceTranslate
  simp only [Finset.card_image_of_injective _ hinj,Finset.sum_image (fun x _ y _ h=>hinj h)]
  change (s.val.sum (fun x=>j+x))/(s.val.card : ZMod p)=_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have hcard := polygonFace_card_ne_zero p hp s
  field_simp
  ring

/-- The pulled-back canonical polygon label is equivariant through an
arbitrary character whenever the actual image faces translate through it. -/
theorem polygonFaceLabel_comp_equivariant {G V : Type*} [Group G] [MulAction G V]
    (p : ℕ) [Fact p.Prime] (hp : 2<p) (χ : G→ZMod p)
    (a : V→BarycentricVertex (polygonComplex p))
    (ha : ∀(g:G) v,a (g • v)=polygonFaceTranslate p (χ g) (a v)) :
    ∀(g:G) v,polygonFaceLabel p (a (g • v))=polygonFaceLabel p (a v)+χ g := by
  intro g v
  rw [ha,polygonFaceLabel_translate p hp]

end AsymptoticSierksma
end
end PortPolygonFaceLabel

/-! ### EquivariantCellChains -/
section PortEquivariantCellChains
noncomputable section
open scoped BigOperators Pointwise
namespace AsymptoticSierksma

lemma barycentricWord_faces_valid_of_cell {V : Type*} [Fintype V]
    (K : PreAbstractSimplicialComplex V) (l : List V) (hl : IsOrderedComplexWord K l)
    (n : ℕ) (w : List (Finset V)) (hw : IsBarycentricWord (@List.toFinset V (Classical.decEq V) l) n w) :
    ∀ s∈w,s∈K := by
  classical
  intro s hs
  rcases hl.2 with he | hface
  · have hempty : l.toFinset=∅ := by simp [he]
    have hsub := (hw.2.2 s hs).2
    rw [hempty] at hsub
    exact False.elim ((hw.2.2 s hs).1.ne_empty (Finset.subset_empty.mp hsub))
  · exact barycentricWord_faces_valid K l.toFinset hface n w hw s hs

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- The actual signed cell subdivision is equivariant on all valid chains,
even though its irrelevant fallback choice need not be equivariant. -/
theorem cellBarycentricChainMap_equivariant (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) (n : ℕ)
    (z : OrderedListChain K.geometry.Vertex) (hz : z∈orderedComplexChains K.geometry.complex n)
    (g : G) :
    orderedListChainMap (fun x : K.subdivide.geometry.Vertex => g • x)
      (cellBarycentricChainMap K.geometry.complex fallback n z) =
    cellBarycentricChainMap K.geometry.complex fallback n
      (orderedListChainMap (fun x : K.geometry.Vertex => g • x) z) := by
  classical
  letI := barycentricVertexMulAction K.geometry.complex K.face_stable
  have haction (u : BarycentricVertex K.geometry.complex) : (g • u).val = g • u.val := rfl
  letI : DecidableEq K.geometry.Vertex := Classical.decEq _
  change orderedListChainMap (fun x : BarycentricVertex K.geometry.complex => g • x)
      (cellBarycentricChainMap K.geometry.complex fallback n z) = _
  apply orderedListMaps_eq_of_supported
    ((orderedListChainMap (fun x : BarycentricVertex K.geometry.complex => g • x)).comp
      (cellBarycentricChainMap K.geometry.complex fallback n))
    ((cellBarycentricChainMap K.geometry.complex fallback n).comp
      (orderedListChainMap (fun x : K.geometry.Vertex => g • x)))
    {l | l.length=n ∧ IsOrderedComplexWord K.geometry.complex l} z hz
  intro l hl
  dsimp only [LinearMap.comp_apply]
  change orderedListChainMap (fun x : BarycentricVertex K.geometry.complex => g • x)
      (orderedListChainMap (faceVertex K.geometry.complex fallback)
        (barycentricChainMap K.geometry.Vertex n (Finsupp.single l 1))) =
    orderedListChainMap (faceVertex K.geometry.complex fallback)
      (barycentricChainMap K.geometry.Vertex n
        (orderedListChainMap (fun x : K.geometry.Vertex => g • x) (Finsupp.single l 1)))
  simp only [orderedListChainMap_single,barycentricChainMap_single,one_smul]
  have hnat := barycentricChainMap_natural (fun x : K.geometry.Vertex => g • x) n
    (Finsupp.single l 1)
  simp only [orderedListChainMap_single,barycentricChainMap_single,one_smul] at hnat
  rw [←hnat]
  apply orderedListMaps_eq_of_supported
    ((orderedListChainMap (fun x : BarycentricVertex K.geometry.complex => g • x)).comp
      (orderedListChainMap (faceVertex K.geometry.complex fallback)))
    ((orderedListChainMap (faceVertex K.geometry.complex fallback)).comp
      (orderedListChainMap (Finset.image (fun x : K.geometry.Vertex => g • x))))
    {w | IsBarycentricWord l.toFinset n w} _ (barycentricChainWord_supported n l hl.1 hl.2.1)
  intro w hw
  simp only [LinearMap.comp_apply,orderedListChainMap_single,List.map_map]
  congr 1
  apply List.map_congr_left
  intro s hs
  have hvalid := barycentricWord_faces_valid_of_cell K.geometry.complex l hl.2 n w hw s hs
  have hvalidg : s.image (fun x => g • x)∈K.geometry.complex := by
    convert K.face_stable g s hvalid using 1 <;> ext x <;> simp [Finset.smul_finset_def]
  apply Subtype.ext
  dsimp only [Function.comp_apply]
  rw [haction]
  rw [faceVertex_val _ _ _ hvalid,faceVertex_val _ _ _ hvalidg]
  ext x
  simp [Finset.smul_finset_def]

end AsymptoticSierksma
end
end PortEquivariantCellChains

/-! ### IteratedCellChains -/
section PortIteratedCellChains
/-!
# Actual iterated signed cell subdivision

These maps use the genuine vertex types of each equivariant barycentric
refinement. They preserve augmentation, commute with signed boundary,
remain equivariant on valid cells, and are supported on actual refined cells.
-/


noncomputable section
namespace AsymptoticSierksma
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- A harmless fallback in each actual refinement; each later one is a singleton face. -/
def iteratedCellFallback (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) :
    (r : ℕ) → BarycentricVertex (K.iterate r).geometry.complex
  | 0 => fallback
  | r+1 => by
    classical
    exact ⟨{iteratedCellFallback K fallback r},
      (barycentricSubdivision (K.iterate r).geometry.complex).singleton_mem _⟩

/-- Composition of the actual signed subdivision maps along the genuine
iterated complexes, with no replacement of their vertex sets. -/
def iteratedCellBarycentricChainMap (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) (n : ℕ) :
    (r : ℕ) → OrderedListChain K.geometry.Vertex →ₗ[ℤ]
      OrderedListChain (K.iterate r).geometry.Vertex
  | 0 => LinearMap.id
  | r+1 => (cellBarycentricChainMap (K.iterate r).geometry.complex
      (iteratedCellFallback K fallback r) n).comp (iteratedCellBarycentricChainMap K fallback n r)

/-- Every genuine refined subdivision chain is supported on actual refined cells. -/
theorem iteratedCellBarycentricChainMap_supported (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) (n r : ℕ)
    (z : OrderedListChain K.geometry.Vertex) (hz : z∈orderedComplexChains K.geometry.complex n) :
    iteratedCellBarycentricChainMap K fallback n r z∈
      orderedComplexChains (K.iterate r).geometry.complex n := by
  induction r with
  | zero => exact hz
  | succ r ih =>
    exact cellBarycentricChainMap_supported (K.iterate r).geometry.complex
      (iteratedCellFallback K fallback r) n _ ih

/-- Signed boundary commutes with every actual iterate. -/
theorem iteratedCellBarycentricChainMap_boundary (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) (n r : ℕ)
    (z : OrderedListChain K.geometry.Vertex) :
    orderedListBoundary (K.iterate r).geometry.Vertex
      (iteratedCellBarycentricChainMap K fallback (n+1) r z) =
    iteratedCellBarycentricChainMap K fallback n r (orderedListBoundary K.geometry.Vertex z) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change orderedListBoundary (BarycentricVertex (K.iterate r).geometry.complex)
      (cellBarycentricChainMap (K.iterate r).geometry.complex (iteratedCellFallback K fallback r)
        (n+1) (iteratedCellBarycentricChainMap K fallback (n+1) r z)) = _
    rw [cellBarycentricChainMap_boundary,ih]
    rfl

/-- Every actual iterate is equivariant on valid source chains. -/
theorem iteratedCellBarycentricChainMap_equivariant (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) (n r : ℕ)
    (z : OrderedListChain K.geometry.Vertex) (hz : z∈orderedComplexChains K.geometry.complex n)
    (g : G) :
    orderedListChainMap (fun x : (K.iterate r).geometry.Vertex => g • x)
      (iteratedCellBarycentricChainMap K fallback n r z) =
    iteratedCellBarycentricChainMap K fallback n r
      (orderedListChainMap (fun x : K.geometry.Vertex => g • x) z) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change orderedListChainMap (fun x : (K.iterate r).subdivide.geometry.Vertex => g • x)
      (cellBarycentricChainMap (K.iterate r).geometry.complex (iteratedCellFallback K fallback r)
        n (iteratedCellBarycentricChainMap K fallback n r z)) = _
    rw [cellBarycentricChainMap_equivariant (K.iterate r) _ n _
      (iteratedCellBarycentricChainMap_supported K fallback n r z hz) g,ih]
    rfl

/-- The augmented empty generator is preserved by one subdivision. -/
theorem cellBarycentricChainMap_empty {V : Type*} [Fintype V]
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K) (a : ℤ) :
    cellBarycentricChainMap K fallback 0 (Finsupp.single [] a)=Finsupp.single [] a := by
  classical
  simp [cellBarycentricChainMap,barycentricChainWord]

/-- The actual iterated map preserves augmentation. -/
theorem iteratedCellBarycentricChainMap_empty (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) (r : ℕ) (a : ℤ) :
    iteratedCellBarycentricChainMap K fallback 0 r (Finsupp.single [] a)=Finsupp.single [] a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change cellBarycentricChainMap (K.iterate r).geometry.complex (iteratedCellFallback K fallback r)
      0 (iteratedCellBarycentricChainMap K fallback 0 r (Finsupp.single [] a)) = _
    rw [ih,cellBarycentricChainMap_empty]
    rfl

/-- The genuine iterated subdivision has no dependence on fallback choices
when applied to valid source chains. -/
theorem iteratedCellBarycentricChainMap_fallback_independent (K : EquivariantGeometricComplex G E)
    (f₁ f₂ : BarycentricVertex K.geometry.complex) (n r : ℕ)
    (z : OrderedListChain K.geometry.Vertex) (hz : z∈orderedComplexChains K.geometry.complex n) :
    iteratedCellBarycentricChainMap K f₁ n r z=iteratedCellBarycentricChainMap K f₂ n r z := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change cellBarycentricChainMap (K.iterate r).geometry.complex (iteratedCellFallback K f₁ r)
      n (iteratedCellBarycentricChainMap K f₁ n r z) =
      cellBarycentricChainMap (K.iterate r).geometry.complex (iteratedCellFallback K f₂ r)
      n (iteratedCellBarycentricChainMap K f₂ n r z)
    rw [ih]
    exact cellBarycentricChainMap_fallback_independent (K.iterate r).geometry.complex _ _ n _
      (iteratedCellBarycentricChainMap_supported K f₂ n r z hz)

end AsymptoticSierksma
end
end PortIteratedCellChains

/-! ### LocalCharacterPrimitive -/
section PortLocalCharacterPrimitive
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

theorem cellSubdivision_equivariant {G V : Type*} [Group G] [Fintype V]
    [DecidableEq V] [MulAction G V]
    (K : PreAbstractSimplicialComplex V) (hK : ∀g:G,∀s∈K,g • s∈K)
    (fallback : BarycentricVertex K) (n : ℕ)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K n)
    (g : G) :
    letI := barycentricVertexMulAction K hK
    orderedListChainMap (fun x : BarycentricVertex K => g • x)
      (cellBarycentricChainMap K fallback n z) =
    cellBarycentricChainMap K fallback n
      (orderedListChainMap (fun x : V => g • x) z) := by
  classical
  letI := barycentricVertexMulAction K hK
  have haction (u : BarycentricVertex K) : (g • u).val = g • u.val := rfl
  letI : DecidableEq V := Classical.decEq _
  change orderedListChainMap (fun x : BarycentricVertex K => g • x)
      (cellBarycentricChainMap K fallback n z) = _
  apply orderedListMaps_eq_of_supported
    ((orderedListChainMap (fun x : BarycentricVertex K => g • x)).comp
      (cellBarycentricChainMap K fallback n))
    ((cellBarycentricChainMap K fallback n).comp
      (orderedListChainMap (fun x : V => g • x)))
    {l | l.length=n ∧ IsOrderedComplexWord K l} z hz
  intro l hl
  dsimp only [LinearMap.comp_apply]
  change orderedListChainMap (fun x : BarycentricVertex K => g • x)
      (orderedListChainMap (faceVertex K fallback)
        (barycentricChainMap V n (Finsupp.single l 1))) =
    orderedListChainMap (faceVertex K fallback)
      (barycentricChainMap V n
        (orderedListChainMap (fun x : V => g • x) (Finsupp.single l 1)))
  simp only [orderedListChainMap_single,barycentricChainMap_single,one_smul]
  have hnat := barycentricChainMap_natural (fun x : V => g • x) n
    (Finsupp.single l 1)
  simp only [orderedListChainMap_single,barycentricChainMap_single,one_smul] at hnat
  rw [←hnat]
  apply orderedListMaps_eq_of_supported
    ((orderedListChainMap (fun x : BarycentricVertex K => g • x)).comp
      (orderedListChainMap (faceVertex K fallback)))
    ((orderedListChainMap (faceVertex K fallback)).comp
      (orderedListChainMap (Finset.image (fun x : V => g • x))))
    {w | IsBarycentricWord l.toFinset n w} _ (barycentricChainWord_supported n l hl.1 hl.2.1)
  intro w hw
  simp only [LinearMap.comp_apply,orderedListChainMap_single,List.map_map]
  congr 1
  apply List.map_congr_left
  intro s hs
  have hvalid := barycentricWord_faces_valid_of_cell K l hl.2 n w hw s hs
  have hvalidg : s.image (fun x => g • x)∈K := by
    convert hK g s hvalid using 1 <;> ext x <;> simp [Finset.smul_finset_def]
  apply Subtype.ext
  dsimp only [Function.comp_apply]
  rw [haction]
  rw [faceVertex_val _ _ _ hvalid,faceVertex_val _ _ _ hvalidg]
  ext x
  simp [Finset.smul_finset_def]

/-- An actual equivariant simplicial map into the polygon supplies a local
primitive of the degree-two character carry. The invariant subcomplex may be
empty. Only genuine cells enter the conclusion, and the primitive is obtained
by explicit subdivision, least-lift correction and chain homotopy. -/
theorem exists_local_polygon_list_primitive {G V : Type*} [Group G]
    [Fintype V] [Nonempty V] [DecidableEq V] [MulAction G V]
    (p : ℕ) [Fact p.Prime] (hp : 2<p) (χ : G→ZMod p)
    (K : PreAbstractSimplicialComplex V) (hK : ∀g:G,∀s∈K,g • s∈K)
    (hfree : ∀(g:G) (s:Finset V),s∈K → g • s=s → g=1)
    (sourceLabel : V→ZMod p) (hsource : ∀(g:G) v,sourceLabel (g • v)=sourceLabel v+χ g)
    (a : V→ZMod p) (ha : ∀s∈K,s.image a∈polygonComplex p)
    (haeq : ∀(g:G) v,a (g • v)=a v+χ g) :
    ∃φ : List V→ZMod p,
      (∀(g:G) l,l.length=2 → IsOrderedComplexWord K l → φ (l.map (g • ·))=φ l) ∧
      ∀l,l.length=3 → IsOrderedComplexWord K l →
        listCarryCochain p 1 sourceLabel l=evalListCochain φ (orderedListBoundaryWord l) := by
  classical
  letI : Inhabited V := Classical.inhabited_of_nonempty inferInstance
  by_cases hne : Nonempty (BarycentricVertex K)
  · let fallback : BarycentricVertex K := Classical.choice hne
    letI := barycentricVertexMulAction K hK
    let targetLabel : BarycentricVertex K→ZMod p :=
      fun s=>polygonFaceLabel p (simplicialFaceImage K (polygonComplex p) a ha s)
    have htarget : ∀(g:G) s,targetLabel (g • s)=targetLabel s+χ g := by
      intro g s
      have himage : simplicialFaceImage K (polygonComplex p) a ha (g • s)=
          polygonFaceTranslate p (χ g) (simplicialFaceImage K (polygonComplex p) a ha s) := by
        apply Subtype.ext
        change (g • s.val).image a=(s.val.image a).image (fun x=>χ g+x)
        simp only [Finset.smul_finset_def,Finset.image_image]
        congr 1
        funext v
        exact (haeq g v).trans (add_comm _ _)
      exact (congrArg (polygonFaceLabel p) himage).trans
        (polygonFaceLabel_translate p hp (χ g) _)
    obtain ⟨L,hLmem,hL⟩ := exists_equivariant_face_selector K hK hfree
    obtain ⟨Φ,hinv,hprimitive⟩ := character_carry_primitive_of_subdivision p 0 χ K
      (cellBarycentricChainMap K fallback)
      (cellBarycentricChainMap_boundary K fallback)
      (cellBarycentricChainMap_empty K fallback 1)
      (fun g n z hz=>cellSubdivision_equivariant K hK fallback n z hz g)
      L hL sourceLabel targetLabel hsource htarget (by
        intro z hz
        exact smallTargetCarry_cellBarycentricChainMap_zero p 1 (polygonComplex p)
          (polygonComplex_card_le p) K fallback a ha (polygonFaceLabel p) z hz)
    let φ := fun l=>Φ (Finsupp.single l 1)
    have heval : evalListCochain φ=Φ := by
      ext l
      simp [φ,Finsupp.lsingle_apply]
    refine ⟨φ,?_,?_⟩
    · intro g l hl hcell
      simpa only [orderedListChainMap_single] using hinv g (Finsupp.single l 1)
        (Finsupp.single_mem_supported ℤ 1 ⟨hl,hcell⟩)
    · intro l hl hcell
      have h := hprimitive (Finsupp.single l 1) (Finsupp.single_mem_supported ℤ 1 ⟨hl,hcell⟩)
      simpa only [evalListCochain_single,one_smul,orderedListBoundary_single,heval] using h
  · refine ⟨0,by simp,?_⟩
    intro l hl hcell
    rcases hcell.2 with he | hface
    · simp [he] at hl
    · exact False.elim (hne ⟨⟨@List.toFinset V (Classical.decEq V) l,hface⟩⟩)

/-- A local binary character chart has a constant sign label on each actual
simplex. Its vertex-label correction already gives the degree-one primitive;
no further subdivision or homotopy is needed for this zero-dimensional target. -/
theorem exists_local_binary_list_primitive {G V : Type*} [Group G] [MulAction G V]
    (χ : G→ZMod 2) (K : PreAbstractSimplicialComplex V)
    (sourceLabel : V→ZMod 2) (hsource : ∀(g:G) v,sourceLabel (g • v)=sourceLabel v+χ g)
    (a : V→ZMod 2) (ha : ∀s∈K,(s.image a).card≤1)
    (haeq : ∀(g:G) v,a (g • v)=a v+χ g) :
    ∃φ : List V→ZMod 2,
      (∀(g:G) l,l.length=1 → IsOrderedComplexWord K l → φ (l.map (g • ·))=φ l) ∧
      ∀l,l.length=2 → IsOrderedComplexWord K l →
        listSignCochain 1 sourceLabel l=evalListCochain φ (orderedListBoundaryWord l) := by
  classical
  refine ⟨listSignPrimitive 0 a sourceLabel,?_,?_⟩
  · intro g l _ _
    exact listSignPrimitive_map 0 a sourceLabel a sourceLabel (g • ·) (χ g) (haeq g) (hsource g) l
  · intro l hl hcell
    have hz : listSignCochain 1 a l=0 := by
      obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
      have hface : (@List.toFinset V (Classical.decEq V) (List.ofFn w))∈K := by
        rcases hcell.2 with he | hface
        · have he' := congrArg List.length he
          simp at he'
        · exact hface
      have heq : a (w 0)=a (w 1) := by
        apply Finset.card_le_one.mp (ha _ hface)
        · exact Finset.mem_image.mpr ⟨w 0,by simp,rfl⟩
        · exact Finset.mem_image.mpr ⟨w 1,by simp,rfl⟩
      unfold listSignCochain
      rw [tupleListCochain_ofFn]
      simp [signCupCoefficient,signEdge,heq]
    have h := listSignPrimitive_coboundary_all 0 a sourceLabel l
    rw [hz,sub_zero] at h
    exact h.symm

end AsymptoticSierksma
end
end PortLocalCharacterPrimitive

/-! ### RelativeCupProduct -/
section PortRelativeCupProduct
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- The actual finite vertex carrier of an ordered tuple. -/
def tupleCarrier {q : ℕ} (c : Fin (q+1) → V) : Finset V := by
  classical
  exact Finset.univ.image c

@[simp] theorem mem_tupleCarrier {q : ℕ} (c : Fin (q+1) → V) (v : V) :
    v∈tupleCarrier c ↔ ∃ i,c i=v := by
  classical
  simp [tupleCarrier]

theorem tupleCarrier_nonempty {q : ℕ} (c : Fin (q+1) → V) : (tupleCarrier c).Nonempty :=
  ⟨c 0,(mem_tupleCarrier c _).mpr ⟨0,rfl⟩⟩

theorem tupleCarrier_comp_subset {q r : ℕ} (c : Fin (q+1) → V) (f : Fin (r+1) → Fin (q+1)) :
    tupleCarrier (c ∘ f) ⊆ tupleCarrier c := by
  intro v hv
  obtain ⟨i,rfl⟩ := (mem_tupleCarrier _ _).mp hv
  exact (mem_tupleCarrier _ _).mpr ⟨f i,rfl⟩

theorem tupleCarrier_restriction_mem {q r : ℕ} (K : PreAbstractSimplicialComplex V)
    (c : Fin (q+1) → V) (hc : tupleCarrier c∈K) (f : Fin (r+1) → Fin (q+1)) :
    tupleCarrier (c ∘ f)∈K :=
  (K.isRelLowerSet_faces hc).2 (tupleCarrier_comp_subset c f) (tupleCarrier_nonempty _)

/-- Extension by zero uses membership of the entire face, not just vertices. -/
def extendTupleCochain {q : ℕ} (K : PreAbstractSimplicialComplex V)
    (a : TupleCochain F V q) : TupleCochain F V q := by
  classical
  exact fun c => if tupleCarrier c∈K then a c else 0

/-- Extension agrees with the original primitive on every local face. -/
theorem extendTupleCochain_apply {q : ℕ} (K : PreAbstractSimplicialComplex V)
    (a : TupleCochain F V q) (c : Fin (q+1) → V) (hc : tupleCarrier c∈K) :
    extendTupleCochain K a c=a c := by simp [extendTupleCochain,hc]

/-- The boundary of the zero extension agrees on the whole local subcomplex. -/
theorem extendTupleCochain_coboundary {q : ℕ} (K : PreAbstractSimplicialComplex V)
    (a : TupleCochain F V q) (c : Fin (q+2) → V) (hc : tupleCarrier c∈K) :
    tupleCoboundary F V q (extendTupleCochain K a) c=tupleCoboundary F V q a c := by
  simp only [tupleCoboundary,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg ((-1:F)^i.val * ·)
    (extendTupleCochain_apply K a _ (tupleCarrier_restriction_mem K c hc i.succAbove))

/-- Subtracting the extended local boundary makes an actual cocycle vanish
on its local subcomplex. -/
def relativeTupleCocycle {q : ℕ} (K : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (q+1)) (a : TupleCochain F V q) : TupleCochain F V (q+1) :=
  u-tupleCoboundary F V q (extendTupleCochain K a)

theorem relativeTupleCocycle_closed {q : ℕ} (K : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (q+1)) (a : TupleCochain F V q)
    (hu : tupleCoboundary F V (q+1) u=0) :
    tupleCoboundary F V (q+1) (relativeTupleCocycle K u a)=0 := by
  rw [relativeTupleCocycle,map_sub,hu,tupleCoboundary_squared,sub_zero]

theorem relativeTupleCocycle_vanishes {q : ℕ} (K : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (q+1)) (a : TupleCochain F V q)
    (ha : ∀ c, tupleCarrier c∈K → tupleCoboundary F V q a c=u c)
    (c : Fin (q+2) → V) (hc : tupleCarrier c∈K) :
    relativeTupleCocycle K u a c=0 := by
  change u c-tupleCoboundary F V q (extendTupleCochain K a) c=0
  rw [extendTupleCochain_coboundary K a c hc,ha c hc,sub_self]

/-- Any zero cup factor forces the ordered family product to vanish, provided
all of its vertex restrictions stay inside the chosen carrier. -/
theorem uniformTupleCup_zero_of_factor (e n : ℕ) (u : Fin n → TupleCochain F V (e+1))
    (j : Fin n) (S : Set V)
    (hj : ∀ c, (∀ i,c i∈S) → u j c=0)
    (c : Fin ((e+1)*n+1) → V) (hc : ∀ i,c i∈S) : uniformTupleCup e n u c=0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [uniformTupleCup]
    cases j using Fin.cases with
    | zero =>
      apply mul_eq_zero.mpr
      exact Or.inl (hj (tupleSegment c 0 (e+1) (by simp only [Nat.mul_succ]; omega)) (fun i => hc _))
    | succ j =>
      apply mul_eq_zero.mpr
      exact Or.inr (ih (fun i => u i.succ) j hj
        (tupleSegment c (e+1) ((e+1)*n) (by simp only [Nat.mul_succ]; omega)) (fun i => hc _))

/-- A cover by whole simplices annihilates the actual product of the
corrected cocycles: its j-th AW face stays in the j-th covering subcomplex. -/
theorem relativeTupleCup_vanishes (e n : ℕ)
    (K : Fin n → PreAbstractSimplicialComplex V)
    (u : Fin n → TupleCochain F V (e+1)) (a : Fin n → TupleCochain F V e)
    (ha : ∀ j c, tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (c : Fin ((e+1)*n+1) → V) (hcover : ∃ j,tupleCarrier c∈K j) :
    uniformTupleCup e n (fun j => relativeTupleCocycle (K j) (u j) (a j)) c=0 := by
  classical
  obtain ⟨j,hj⟩ := hcover
  refine uniformTupleCup_zero_of_factor e n _ j (tupleCarrier c : Set V)
    (fun d hd => ?_) c (fun i => (mem_tupleCarrier c _).mpr ⟨i,rfl⟩)
  apply relativeTupleCocycle_vanishes (K j) (u j) (a j) (ha j) d
  apply ((K j).isRelLowerSet_faces hj).2 _ (tupleCarrier_nonempty d)
  intro v hv
  obtain ⟨i,rfl⟩ := (mem_tupleCarrier d v).mp hv
  exact hd i

/-- Explicit finite relative cup-product primitive. Local primitives are
extended by zero and then inserted into the certified finite transgression. -/
def relativeTupleCupPrimitive (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e) :
    TupleCochain F V ((e+1)*n+e) :=
  uniformTupleCupPrimitive e n u (fun j => relativeTupleCocycle (K j) (u j) (a j))
    (fun j => extendTupleCochain (K j) (a j))

/-- The ordered product is a genuine coboundary on every simplex covered
by a local-character zero-free subcomplex. No other-factor invariance,
commutativity in cohomology, or Euler-class premise is used. -/
theorem relativeTupleCupPrimitive_coboundary (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (ha : ∀ j c,tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (c : Fin ((e+1)*n+e+2) → V) (hcover : ∃ j,tupleCarrier c∈K j) :
    tupleCoboundary F V ((e+1)*n+e) (relativeTupleCupPrimitive e n K u a) c=
      uniformTupleCup e (n+1) u
        (tupleSegment c 0 ((e+1)*(n+1)) (by simp only [Nat.mul_succ]; omega)) := by
  rw [relativeTupleCupPrimitive,uniformTupleCupPrimitive_coboundary e n u _ _]
  · rw [relativeTupleCup_vanishes e (n+1) K u a ha _ ?_,sub_zero]
    obtain ⟨j,hj⟩ := hcover
    exact ⟨j,tupleCarrier_restriction_mem (K j) c hj _⟩
  · intro j
    ext d
    simp [relativeTupleCocycle]
  · exact hu
  · intro j
    exact relativeTupleCocycle_closed (K j) (u j) (a j) (hu j)

end AsymptoticSierksma
end
end PortRelativeCupProduct

/-! ### RelativeCupInvariant -/
section PortRelativeCupInvariant
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {G F V : Type*} [Group G] [Field F] [MulAction G V]

/-- Ordinary invariance for the actual simultaneous action on a tuple. -/
def TupleInvariant (G : Type*) [Group G] {V F : Type*} [MulAction G V] {q : ℕ}
    (u : TupleCochain F V q) : Prop := ∀ (g : G) c,u (fun i => g • c i)=u c

theorem tupleCarrier_smul [DecidableEq V] {q : ℕ} (g : G) (c : Fin (q+1) → V) :
    tupleCarrier (fun i => g • c i)=g • tupleCarrier c := by
  simp only [tupleCarrier,Finset.smul_finset_def,Finset.image_image]
  ext v
  simp

/-- Membership of a whole local face is preserved in both directions. -/
theorem tupleCarrier_smul_mem_iff [DecidableEq V] {q : ℕ}
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀ (g : G) s,s∈K → g • s∈K) (g : G) (c : Fin (q+1) → V) :
    tupleCarrier (fun i => g • c i)∈K ↔ tupleCarrier c∈K := by
  rw [tupleCarrier_smul]
  constructor
  · intro h
    simpa using hK g⁻¹ (g • tupleCarrier c) h
  · exact hK g _

/-- A primitive need be invariant only on its own local subcomplex; extending
whole faces by zero gives a globally invariant cochain. -/
theorem extendTupleCochain_invariant [DecidableEq V] {q : ℕ}
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀ (g : G) s,s∈K → g • s∈K) (a : TupleCochain F V q)
    (ha : ∀ (g : G) c,tupleCarrier c∈K → a (fun i => g • c i)=a c) :
    TupleInvariant G (extendTupleCochain K a) := by
  intro g c
  by_cases hc : tupleCarrier c∈K
  · have hgc := (tupleCarrier_smul_mem_iff K hK g c).mpr hc
    simp only [extendTupleCochain,if_pos hc,if_pos hgc]
    exact ha g c hc
  · have hgc := mt (tupleCarrier_smul_mem_iff K hK g c).mp hc
    simp only [extendTupleCochain,if_neg hc,if_neg hgc]

/-- Actual alternating deletion preserves simultaneous invariance. -/
theorem tupleCoboundary_invariant {q : ℕ} (u : TupleCochain F V q)
    (hu : TupleInvariant G u) : TupleInvariant G (tupleCoboundary F V q u) := by
  intro g c
  simp only [tupleCoboundary,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg ((-1:F)^i.val * ·) (hu g (fun j => c (i.succAbove j)))

/-- Corrected relative cocycles require no separate invariance in unrelated
factors: the given simultaneous group action is enough. -/
theorem relativeTupleCocycle_invariant [DecidableEq V] {q : ℕ}
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀ (g : G) s,s∈K → g • s∈K)
    (u : TupleCochain F V (q+1)) (a : TupleCochain F V q)
    (hu : TupleInvariant G u)
    (ha : ∀ (g : G) c,tupleCarrier c∈K → a (fun i => g • c i)=a c) :
    TupleInvariant G (relativeTupleCocycle K u a) := by
  intro g c
  change u (fun i => g • c i)-tupleCoboundary F V q (extendTupleCochain K a) (fun i => g • c i)=_
  rw [hu,tupleCoboundary_invariant _ (extendTupleCochain_invariant K hK a ha)]
  rfl

/-- Finite ordered products preserve the actual simultaneous invariance. -/
theorem uniformTupleCup_invariant (e n : ℕ) (u : Fin n → TupleCochain F V (e+1))
    (hu : ∀ i,TupleInvariant G (u i)) : TupleInvariant G (uniformTupleCup e n u) := by
  intro g c
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [uniformTupleCup]
    exact congrArg₂ (·*·)
      (hu 0 g (tupleSegment c 0 (e+1) (by simp only [Nat.mul_succ]; omega)))
      (ih (fun i => u i.succ) (fun i => hu i.succ)
        (tupleSegment c (e+1) ((e+1)*n) (by simp only [Nat.mul_succ]; omega)))

/-- The explicit finite transgression itself is invariant. -/
theorem uniformTupleCupPrimitive_invariant (e n : ℕ)
    (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ i,TupleInvariant G (u i)) (hv : ∀ i,TupleInvariant G (v i))
    (ha : ∀ i,TupleInvariant G (a i)) : TupleInvariant G (uniformTupleCupPrimitive e n u v a) := by
  intro g c
  induction n with
  | zero => exact ha 0 g (tupleSegment c 0 e (by simp))
  | succ n ih =>
    simp only [uniformTupleCupPrimitive]
    apply congrArg₂ (·+·)
    · exact congrArg₂ (·*·)
        (ha 0 g (tupleSegment c 0 e (by simp only [Nat.mul_succ]; omega)))
        (uniformTupleCup_invariant e (n+1) (fun i => u i.succ) (fun i => hu i.succ) g
          (tupleSegment c e ((e+1)*(n+1)) (by simp only [Nat.mul_succ]; omega)))
    · apply congrArg₂ (·*·)
      · exact congrArg ((-1:F)^(e+1)*·)
          (hv 0 g (tupleSegment c 0 (e+1) (by simp only [Nat.mul_succ]; omega)))
      · exact ih (fun i => u i.succ) (fun i => v i.succ) (fun i => a i.succ)
          (fun i => hu i.succ) (fun i => hv i.succ) (fun i => ha i.succ)
          (tupleSegment c (e+1) ((e+1)*n+e) (by simp only [Nat.mul_succ]; omega))

/-- The finite relative primitive descends to the actual group orbit
cochains; each local primitive is tested only on its own subcomplex. -/
theorem relativeTupleCupPrimitive_invariant [DecidableEq V] (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (hK : ∀ j (g : G) s,s∈K j → g • s∈K j)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,TupleInvariant G (u j))
    (ha : ∀ j (g : G) c,tupleCarrier c∈K j → a j (fun i => g • c i)=a j c) :
    TupleInvariant G (relativeTupleCupPrimitive e n K u a) :=
  uniformTupleCupPrimitive_invariant e n u _ _ hu
    (fun j => relativeTupleCocycle_invariant (K j) (hK j) (u j) (a j) (hu j) (ha j))
    (fun j => extendTupleCochain_invariant (K j) (hK j) (a j) (ha j))

end AsymptoticSierksma
end
end PortRelativeCupInvariant

/-! ### TupleListCochains -/
section PortTupleListCochains
noncomputable section
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- The tuple alternating differential is literally evaluation against the
actual signed integral list boundary. -/
theorem tupleListCochain_boundary_ofFn (q : ℕ) (u : TupleCochain F V q)
    (c : Fin (q+2) → V) :
    evalListCochain (tupleListCochain (q+1) u) (orderedListBoundaryWord (List.ofFn c))=
      tupleCoboundary F V q u c := by
  rw [evalListCochain,eval_orderedListBoundaryWord_ofFn]
  simp only [tupleListCochain_ofFn]
  rfl

/-- Any homogeneous tuple cocycle is closed on the full ordered-list complex,
including arbitrary degenerate lists and all lengths. -/
theorem tupleListCochain_cocycle_all (q : ℕ) (u : TupleCochain F V q)
    (hu : tupleCoboundary F V q u=0) (l : List V) :
    evalListCochain (tupleListCochain (q+1) u) (orderedListBoundaryWord l)=0 := by
  by_cases hl : l.length=q+2
  · obtain ⟨c,rfl⟩ := exists_ofFn_of_length l hl
    rw [tupleListCochain_boundary_ofFn,hu]
    rfl
  · apply listChainMap_zero_of_supported _
      {m | m.length+1=l.length ∧ m.Sublist l} _ (orderedListBoundaryWord_sublist l)
    intro m hm
    have hn : m.length≠q+1 := by have := hm.1; omega
    simp [tupleListCochain,hn]

/-- The generic tuple closure theorem as an identity of actual chain maps. -/
theorem tupleListCochain_comp_boundary (q : ℕ) (u : TupleCochain F V q)
    (hu : tupleCoboundary F V q u=0) :
    (evalListCochain (tupleListCochain (q+1) u)).comp (orderedListBoundary V)=0 := by
  ext l
  simp [Finsupp.lsingle_apply,tupleListCochain_cocycle_all q u hu]

/-- Arbitrary whole-tuple equivariance gives actual list-cochain invariance. -/
theorem tupleListCochain_map {W : Type*} (q : ℕ) (u : TupleCochain F V q)
    (v : TupleCochain F W q) (f : V → W)
    (h : ∀ c,v (fun i => f (c i))=u c) (l : List V) :
    tupleListCochain (q+1) v (l.map f)=tupleListCochain (q+1) u l := by
  by_cases hl : l.length=q+1
  · obtain ⟨c,rfl⟩ := exists_ofFn_of_length l hl
    simp only [List.map_ofFn,tupleListCochain_ofFn,Function.comp_apply]
    exact h c
  · simp [tupleListCochain,hl]

/-- The carrier in the tuple and actual list descriptions is the same. -/
theorem toFinset_ofFn_eq_tupleCarrier [DecidableEq V] {q : ℕ} (c : Fin (q+1) → V) :
    (List.ofFn c).toFinset=tupleCarrier c := by
  ext v
  rw [List.mem_toFinset,List.mem_ofFn,mem_tupleCarrier]

/-- Evaluating a degree-filtered cochain on a tuple with the same length
expressed differently is its full consecutive restriction. -/
theorem tupleListCochain_ofFn_full_segment (q r : ℕ) (u : TupleCochain F V r)
    (h : q=r) (c : Fin (q+1) → V) :
    tupleListCochain (r+1) u (List.ofFn c)=u (tupleSegment c 0 r (by omega)) := by
  subst r
  rw [tupleListCochain_ofFn]
  congr 1
  funext i
  simp [tupleSegment]

end AsymptoticSierksma
end
end PortTupleListCochains

/-! ### RelativeListCup -/
section PortRelativeListCup
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- The genuine ordered finite cup product on arbitrary lists, extended by
zero outside its cohomological degree. -/
def uniformListCup (e n : ℕ) (u : Fin n → TupleCochain F V (e+1)) : List V → F :=
  tupleListCochain ((e+1)*n+1) (uniformTupleCup e n u)

/-- The explicit finite relative primitive, on actual lists. -/
def relativeListCupPrimitive (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e) : List V → F :=
  tupleListCochain ((e+1)*n+e+1) (relativeTupleCupPrimitive e n K u a)

/-- Any finite ordered family of actual closed factors is closed in the
full signed integral list complex. -/
theorem uniformListCup_comp_boundary (e n : ℕ) (u : Fin n → TupleCochain F V (e+1))
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0) :
    (evalListCochain (uniformListCup e n u)).comp (orderedListBoundary V)=0 :=
  tupleListCochain_comp_boundary _ _ (uniformTupleCup_closed e n u hu)

/-- The actual integral boundary of a covered simplex evaluates to the
original ordered product under the finite relative primitive. -/
theorem relativeListCupPrimitive_coboundary [DecidableEq V] (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (ha : ∀ j c,tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (l : List V) (hl : l.length=(e+1)*n+e+2) (hcover : ∃ j,l.toFinset∈K j) :
    evalListCochain (relativeListCupPrimitive e n K u a) (orderedListBoundaryWord l)=
      uniformListCup e (n+1) u l := by
  obtain ⟨c,rfl⟩ := exists_ofFn_of_length l hl
  rw [toFinset_ofFn_eq_tupleCarrier] at hcover
  rw [relativeListCupPrimitive,tupleListCochain_boundary_ofFn,
    relativeTupleCupPrimitive_coboundary e n K u a hu ha c hcover]
  exact (tupleListCochain_ofFn_full_segment _ _ _ (by simp only [Nat.mul_succ]; omega) c).symm

/-- The relative primitive descends to invariant orbit list cochains. Local
invariance is required only on the corresponding local subcomplex. -/
theorem relativeListCupPrimitive_invariant {G : Type*} [Group G] [MulAction G V]
    [DecidableEq V] (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (hK : ∀ j (g : G) s,s∈K j → g • s∈K j)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,TupleInvariant G (u j))
    (ha : ∀ j (g : G) c,tupleCarrier c∈K j → a j (fun i => g • c i)=a j c)
    (g : G) (l : List V) :
    relativeListCupPrimitive e n K u a (l.map (fun v => g • v))=
      relativeListCupPrimitive e n K u a l :=
  tupleListCochain_map _ _ _ _ (relativeTupleCupPrimitive_invariant e n K hK u a hu ha g) l

/-- A finite whole-simplex cover with actual local-character primitives
produces an actual invariant primitive for the full ordered cup product.
There is no Euler, bundle, or product-coboundary assumption. -/
theorem exists_invariant_relative_cup_primitive {G : Type*} [Group G] [MulAction G V]
    [DecidableEq V] (e n : ℕ) (L : PreAbstractSimplicialComplex V)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (hK : ∀ j (g : G) s,s∈K j → g • s∈K j)
    (hcover : ∀ s∈L,∃ j,s∈K j)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (huinv : ∀ j,TupleInvariant G (u j))
    (ha : ∀ j c,tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (hainv : ∀ j (g : G) c,tupleCarrier c∈K j → a j (fun i => g • c i)=a j c) :
    ∃ P : List V → F,
      (∀ (g : G) l,P (l.map (fun v => g • v))=P l) ∧
      ∀ l,l.length=(e+1)*n+e+2 → l.toFinset∈L →
        evalListCochain P (orderedListBoundaryWord l)=uniformListCup e (n+1) u l := by
  refine ⟨relativeListCupPrimitive e n K u a,?_,?_⟩
  · exact relativeListCupPrimitive_invariant e n K hK u a huinv hainv
  · intro l hl hL
    exact relativeListCupPrimitive_coboundary e n K u a hu ha l hl (hcover l.toFinset hL)

end AsymptoticSierksma
end
end PortRelativeListCup

/-! ### RelativeOrderedCup -/
section PortRelativeOrderedCup
noncomputable section
open scoped Pointwise BigOperators
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- Primitive values are needed only on genuine ordered simplices. Extend
arbitrary local primitive data by zero on tuples with repeated vertices. -/
def normalizeTuplePrimitive {q : ℕ} (a : TupleCochain F V q) : TupleCochain F V q := by
  classical
  exact fun c => if Function.Injective c then a c else 0

/-- Consecutive AW faces of an injective tuple remain injective. -/
theorem tupleSegment_injective {q : ℕ} (c : Fin (q+1) → V) (hc : Function.Injective c)
    (s r : ℕ) (h : s+r≤q) : Function.Injective (tupleSegment c s r h) := by
  intro i j hij
  have hh := congrArg Fin.val (hc hij)
  apply Fin.ext
  simpa only [tupleSegment,Fin.val_mk,Nat.add_left_cancel_iff] using hh

/-- No normalization value enters the boundary of a genuine ordered simplex. -/
theorem normalizeTuplePrimitive_coboundary {q : ℕ} (a : TupleCochain F V q)
    (c : Fin (q+2) → V) (hc : Function.Injective c) :
    tupleCoboundary F V q (normalizeTuplePrimitive a) c=tupleCoboundary F V q a c := by
  simp only [tupleCoboundary,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have hinj : Function.Injective (fun j => c (i.succAbove j)) := hc.comp Fin.succAbove_right_injective
  simp [normalizeTuplePrimitive,hinj]

/-- The ordered product needs a factor to vanish only on injective AW faces. -/
theorem uniformTupleCup_zero_of_injective_factor (e n : ℕ)
    (u : Fin n → TupleCochain F V (e+1)) (j : Fin n) (S : Set V)
    (hj : ∀ c,Function.Injective c → (∀ i,c i∈S) → u j c=0)
    (c : Fin ((e+1)*n+1) → V) (hci : Function.Injective c) (hc : ∀ i,c i∈S) :
    uniformTupleCup e n u c=0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [uniformTupleCup]
    cases j using Fin.cases with
    | zero =>
      apply mul_eq_zero.mpr
      exact Or.inl (hj _ (tupleSegment_injective c hci _ _ _) (fun i => hc _))
    | succ j =>
      apply mul_eq_zero.mpr
      exact Or.inr (ih (fun i => u i.succ) j hj _ (tupleSegment_injective c hci _ _ _) (fun i => hc _))

/-- Local primitive equations are required only on actual injective simplices. -/
theorem relativeOrderedTupleCup_vanishes (e n : ℕ)
    (K : Fin n → PreAbstractSimplicialComplex V)
    (u : Fin n → TupleCochain F V (e+1)) (a : Fin n → TupleCochain F V e)
    (ha : ∀ j c,Function.Injective c → tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (c : Fin ((e+1)*n+1) → V) (hci : Function.Injective c) (hcover : ∃ j,tupleCarrier c∈K j) :
    uniformTupleCup e n (fun j => relativeTupleCocycle (K j) (u j) (normalizeTuplePrimitive (a j))) c=0 := by
  classical
  obtain ⟨j,hj⟩ := hcover
  refine uniformTupleCup_zero_of_injective_factor e n _ j (tupleCarrier c : Set V)
    (fun d hdi hd => ?_) c hci (fun i => (mem_tupleCarrier c _).mpr ⟨i,rfl⟩)
  have hdK : tupleCarrier d∈K j := by
    apply ((K j).isRelLowerSet_faces hj).2 _ (tupleCarrier_nonempty d)
    intro v hv
    obtain ⟨i,rfl⟩ := (mem_tupleCarrier d v).mp hv
    exact hd i
  change u j d-tupleCoboundary F V e (extendTupleCochain (K j) (normalizeTuplePrimitive (a j))) d=0
  rw [extendTupleCochain_coboundary _ _ d hdK,normalizeTuplePrimitive_coboundary _ d hdi,
    ha j d hdi hdK,sub_self]

/-- The same explicit finite relative primitive works with only genuine
ordered-cell local data; repeated tuples are never assumed locally exact. -/
theorem relativeOrderedTupleCupPrimitive_coboundary (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (ha : ∀ j c,Function.Injective c → tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (c : Fin ((e+1)*n+e+2) → V) (hci : Function.Injective c) (hcover : ∃ j,tupleCarrier c∈K j) :
    tupleCoboundary F V ((e+1)*n+e)
      (relativeTupleCupPrimitive e n K u (fun j => normalizeTuplePrimitive (a j))) c=
      uniformTupleCup e (n+1) u
        (tupleSegment c 0 ((e+1)*(n+1)) (by simp only [Nat.mul_succ]; omega)) := by
  rw [relativeTupleCupPrimitive,uniformTupleCupPrimitive_coboundary e n u _ _]
  · rw [relativeOrderedTupleCup_vanishes e (n+1) K u a ha _
      (tupleSegment_injective c hci _ _ _) ?_,sub_zero]
    obtain ⟨j,hj⟩ := hcover
    exact ⟨j,tupleCarrier_restriction_mem (K j) c hj _⟩
  · intro j
    ext d
    simp [relativeTupleCocycle]
  · exact hu
  · intro j
    exact relativeTupleCocycle_closed _ _ _ (hu j)

/-- Simultaneous transport preserves injectivity, so normalized local
primitive data need be invariant only on genuine local simplices. -/
theorem normalizeTuplePrimitive_local_invariant {G : Type*} [Group G] [MulAction G V]
    {q : ℕ} (K : PreAbstractSimplicialComplex V) (a : TupleCochain F V q)
    (ha : ∀ (g : G) c,Function.Injective c → tupleCarrier c∈K → a (fun i => g • c i)=a c)
    (g : G) (c : Fin (q+1) → V) (hc : tupleCarrier c∈K) :
    normalizeTuplePrimitive a (fun i => g • c i)=normalizeTuplePrimitive a c := by
  have hinj : Function.Injective (fun i => g • c i) ↔ Function.Injective c :=
    (MulAction.injective g).of_comp_iff c
  unfold normalizeTuplePrimitive
  by_cases hi : Function.Injective c
  · simp only [ite_eq_left hi,ite_eq_left (hinj.mpr hi)]
    exact ha g c hi hc
  · simp only [ite_eq_right hi,ite_eq_right (mt hinj.mp hi)]

end AsymptoticSierksma
end
end PortRelativeOrderedCup

/-! ### RelativeOrderedListCup -/
section PortRelativeOrderedListCup
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- The finite relative primitive evaluated on genuine ordered cells. -/
theorem relativeOrderedListCupPrimitive_coboundary [DecidableEq V] (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (ha : ∀ j c,Function.Injective c → tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (l : List V) (hl : l.length=(e+1)*n+e+2) (hnd : l.Nodup) (hcover : ∃ j,l.toFinset∈K j) :
    evalListCochain (relativeListCupPrimitive e n K u (fun j => normalizeTuplePrimitive (a j)))
      (orderedListBoundaryWord l)=uniformListCup e (n+1) u l := by
  obtain ⟨c,rfl⟩ := exists_ofFn_of_length l hl
  rw [toFinset_ofFn_eq_tupleCarrier] at hcover
  rw [List.nodup_ofFn] at hnd
  rw [relativeListCupPrimitive,tupleListCochain_boundary_ofFn,
    relativeOrderedTupleCupPrimitive_coboundary e n K u a hu ha c hnd hcover]
  exact (tupleListCochain_ofFn_full_segment _ _ _ (by simp only [Nat.mul_succ]; omega) c).symm

/-- Arbitrary local list cochain data restrict to actual tuple cochains. -/
def tupleFromList (q : ℕ) (φ : List V → F) : TupleCochain F V q := fun c => φ (List.ofFn c)

/-- Restriction to tuples commutes with the actual signed differential. -/
theorem tupleFromList_coboundary (q : ℕ) (φ : List V → F) (c : Fin (q+2) → V) :
    tupleCoboundary F V q (tupleFromList q φ) c=
      evalListCochain φ (orderedListBoundaryWord (List.ofFn c)) := by
  rw [evalListCochain,eval_orderedListBoundaryWord_ofFn]
  rfl

/-- Finite local-character assembly with the exact geometric interface:
local primitives and invariance only on genuine ordered simplices. -/
theorem exists_invariant_ordered_relative_cup_primitive {G : Type*}
    [Group G] [MulAction G V] [DecidableEq V] [Fintype V]
    (e n : ℕ) (L : PreAbstractSimplicialComplex V)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (hK : ∀ j (g : G) s,s∈K j → g • s∈K j)
    (hcover : ∀ s∈L,∃ j,s∈K j)
    (u : Fin (n+1) → TupleCochain F V (e+1))
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (huinv : ∀ j,TupleInvariant G (u j))
    (φ : Fin (n+1) → List V → F)
    (hφ : ∀ j l,l.length=e+2 → IsOrderedComplexWord (K j) l →
      evalListCochain (φ j) (orderedListBoundaryWord l)=tupleListCochain (e+2) (u j) l)
    (hφinv : ∀ j (g : G) l,l.length=e+1 → IsOrderedComplexWord (K j) l →
      φ j (l.map (fun v => g • v))=φ j l) :
    ∃ P : List V → F,
      (∀ (g : G) l,P (l.map (fun v => g • v))=P l) ∧
      ∀ l,l.length=(e+1)*n+e+2 → IsOrderedComplexWord L l →
        evalListCochain P (orderedListBoundaryWord l)=uniformListCup e (n+1) u l := by
  let a : Fin (n+1) → TupleCochain F V e := fun j => tupleFromList e (φ j)
  have ha : ∀ j c,Function.Injective c → tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c := by
    intro j c hci hcK
    change tupleCoboundary F V e (tupleFromList e (φ j)) c=u j c
    rw [tupleFromList_coboundary,hφ j _ (by simp)]
    · exact tupleListCochain_ofFn _ _ _
    · refine ⟨List.nodup_ofFn.mpr hci,Or.inr ?_⟩
      convert hcK using 1
      ext v
      letI : DecidableEq V := Classical.decEq V
      rw [List.mem_toFinset,List.mem_ofFn,mem_tupleCarrier]
  have hai : ∀ j (g : G) c,tupleCarrier c∈K j →
      normalizeTuplePrimitive (a j) (fun i => g • c i)=normalizeTuplePrimitive (a j) c := by
    intro j
    apply normalizeTuplePrimitive_local_invariant (K j) (a j)
    intro g c hci hcK
    change φ j (List.ofFn (fun i => g • c i))=φ j (List.ofFn c)
    have h := hφinv j g (List.ofFn c) (by simp) (by
      refine ⟨List.nodup_ofFn.mpr hci,Or.inr ?_⟩
      convert hcK using 1
      ext v
      letI : DecidableEq V := Classical.decEq V
      rw [List.mem_toFinset,List.mem_ofFn,mem_tupleCarrier])
    simp only [List.map_ofFn] at h
    exact h
  refine ⟨relativeListCupPrimitive e n K u (fun j => normalizeTuplePrimitive (a j)),?_,?_⟩
  · exact relativeListCupPrimitive_invariant e n K hK u _ huinv hai
  · intro l hl hlK
    apply relativeOrderedListCupPrimitive_coboundary e n K u a hu ha l hl hlK.1
    rcases hlK.2 with he | hface
    · have hh := hl
      rw [he,List.length_nil] at hh
      omega
    · exact hcover _ (by convert hface using 1 <;> ext v <;> simp)

end AsymptoticSierksma
end
end PortRelativeOrderedListCup

/-! ### CarryTupleFactors -/
section PortCarryTupleFactors
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- The precise least-residue carry factor on arbitrary labeled vertices. -/
def carryTupleFactor {V : Type*} (p : ℕ) (a : V → ZMod p) : TupleCochain (ZMod p) V 2 :=
  fun c => carry p (a (c 0)) (a (c 1)) (a (c 2))

/-- Its actual least-lift naturality correction on an edge. -/
def carryTupleCorrection {V : Type*} (p : ℕ) (a b : V → ZMod p) : TupleCochain (ZMod p) V 1 :=
  fun c => carryCorrection p (a (c 0)) (a (c 1)) (b (c 0)) (b (c 1))

theorem carryTupleFactor_closed {V : Type*} (p : ℕ) [Fact p.Prime] (a : V → ZMod p) :
    tupleCoboundary (ZMod p) V 2 (carryTupleFactor p a)=0 := by
  funext c
  have h := carry_cocycle p (a (c 0)) (a (c 1)) (a (c 2)) (a (c 3))
  convert h using 1 <;>
    norm_num [tupleCoboundary,carryTupleFactor,Fin.sum_univ_succ,Fin.succAbove] <;> ring

theorem carryTupleCorrection_coboundary {V : Type*} (p : ℕ) [Fact p.Prime]
    (a b : V → ZMod p) :
    tupleCoboundary (ZMod p) V 1 (carryTupleCorrection p a b)=carryTupleFactor p b-carryTupleFactor p a := by
  funext c
  have h := carryCorrection_coboundary p (a (c 0)) (a (c 1)) (a (c 2))
    (b (c 0)) (b (c 1)) (b (c 2))
  convert h using 1 <;>
    norm_num [tupleCoboundary,carryTupleFactor,carryTupleCorrection,Fin.sum_univ_succ,Fin.succAbove] <;> ring

/-- A character-equivariant label gives the required simultaneous invariance;
no assumptions about the action of other character coordinates are needed. -/
theorem carryTupleFactor_invariant {G V : Type*} [Group G] [MulAction G V]
    (p : ℕ) (χ : G → ZMod p) (a : V → ZMod p)
    (ha : ∀ g v,a (g • v)=a v+χ g) : TupleInvariant G (carryTupleFactor p a) := by
  intro g c
  exact (show carry p (a (g • c 0)) (a (g • c 1)) (a (g • c 2))=_ by
    rw [ha,ha,ha,carry_translate]
    rfl)

/-- The least-lift correction is invariant under the same character. -/
theorem carryTupleCorrection_invariant {G V : Type*} [Group G] [MulAction G V]
    (p : ℕ) (χ : G → ZMod p) (a b : V → ZMod p)
    (ha : ∀ g v,a (g • v)=a v+χ g) (hb : ∀ g v,b (g • v)=b v+χ g) :
    TupleInvariant G (carryTupleCorrection p a b) := by
  intro g c
  change carryCorrection p (a (g • c 0)) (a (g • c 1)) (b (g • c 0)) (b (g • c 1))=_
  rw [ha,ha,hb,hb,carryCorrection_translate]
  rfl

/-- Degree-two list factors match the already certified geometric carry
cochain exactly, rather than merely representing the same class. -/
theorem carryTupleFactor_list {V : Type*} (p : ℕ) (a : V → ZMod p) :
    tupleListCochain 3 (carryTupleFactor p a)=listCarryCochain p 1 a := by
  funext l
  unfold listCarryCochain
  congr 1
  funext c
  simp [carryTupleFactor,carryCupCoefficient,Fin.prod_univ_succ]

/-- Actual local-character carry primitives assemble into a primitive for
 their ordered product on the whole covered complex. The only local
 geometric input is each single-character primitive on its own subcomplex. -/
theorem exists_relative_carry_product_primitive {G V : Type*}
    [Group G] [MulAction G V] [DecidableEq V] [Fintype V]
    (p n : ℕ) [Fact p.Prime] (L : PreAbstractSimplicialComplex V)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (hK : ∀ j (g : G) s,s∈K j → g • s∈K j)
    (hcover : ∀ s∈L,∃ j,s∈K j)
    (χ : Fin (n+1) → G → ZMod p) (label : Fin (n+1) → V → ZMod p)
    (hlabel : ∀ j g v,label j (g • v)=label j v+χ j g)
    (φ : Fin (n+1) → List V → ZMod p)
    (hφ : ∀ j l,l.length=3 → IsOrderedComplexWord (K j) l →
      evalListCochain (φ j) (orderedListBoundaryWord l)=listCarryCochain p 1 (label j) l)
    (hφinv : ∀ j (g : G) l,l.length=2 → IsOrderedComplexWord (K j) l →
      φ j (l.map (fun v => g • v))=φ j l) :
    ∃ P : List V → ZMod p,
      (∀ (g : G) l,P (l.map (fun v => g • v))=P l) ∧
      ∀ l,l.length=2*n+3 → IsOrderedComplexWord L l →
        evalListCochain P (orderedListBoundaryWord l)=
          uniformListCup 1 (n+1) (fun j => carryTupleFactor p (label j)) l := by
  apply exists_invariant_ordered_relative_cup_primitive 1 n L K hK hcover
    (fun j => carryTupleFactor p (label j)) (fun j => carryTupleFactor_closed p (label j))
    (fun j => carryTupleFactor_invariant p (χ j) (label j) (hlabel j)) φ _ hφinv
  intro j l hl hKj
  rw [carryTupleFactor_list]
  exact hφ j l hl hKj

end AsymptoticSierksma
end
end PortCarryTupleFactors

/-! ### UniformTupleCupProduct -/
section PortUniformTupleCupProduct
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The finite recursive AW product is exactly the consecutive-face product
in its stated order, with adjacent factors sharing one endpoint. -/
theorem uniformTupleCup_eq_prod {F V : Type*} [Field F] (e n : ℕ)
    (u : Fin n → TupleCochain F V (e+1)) (c : Fin ((e+1)*n+1) → V) :
    uniformTupleCup e n u c=
      ∏ i : Fin n,u i (tupleSegment c ((e+1)*i.val) (e+1)
        (by have := Nat.mul_le_mul_left (e+1) (Nat.succ_le_of_lt i.isLt); nlinarith)) := by
  induction n with
  | zero => simp [uniformTupleCup]
  | succ n ih =>
    rw [uniformTupleCup,ih,Fin.prod_univ_succ]
    apply congrArg₂ (·*·)
    · rfl
    · apply Finset.prod_congr rfl
      intro i hi
      congr 1
      funext j
      apply congrArg c
      apply Fin.ext
      simp only [tupleSegment,Fin.val_mk,Fin.val_succ]
      ring

end AsymptoticSierksma
end
end PortUniformTupleCupProduct

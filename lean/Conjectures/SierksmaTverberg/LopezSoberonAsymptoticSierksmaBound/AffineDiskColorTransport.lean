import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskAction
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskGridFine
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskPartitions
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantRefinement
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

/-! ### AffineDiskSimplexImage -/
section PortAffineDiskSimplexImage
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

/-- The actual affine image of one selected simplex. Distinct output positions
make it a deleted-join point, including every point of the simplex boundary. -/
def affineDiskSimplexImage {J I C : Type*} [Fintype J] [Fintype I] [Fintype C]
    (pos : J ↪ I) (color : J → C) (weight : RealSimplex J) : DeletedJoin I C :=
  ⟨⟨fun ic=>∑j,if (pos j,color j)=ic then weight.val j else 0,by
    constructor
    · intro ic
      exact Finset.sum_nonneg (fun j _=>by split <;> simp [weight.property.1])
    · rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      exact weight.property.2⟩,by
    intro i c d hcd
    change (∑j,if (pos j,color j)=(i,c) then weight.val j else 0) *
      (∑j,if (pos j,color j)=(i,d) then weight.val j else 0)=0
    by_cases hc : ∃j,(pos j,color j)=(i,c)
    · obtain ⟨j,hj⟩ := hc
      have hd : ∀j',(pos j',color j')≠(i,d) := by
        intro j' hj'
        have he : j'=j := pos.injective ((congrArg Prod.fst hj').trans (congrArg Prod.fst hj).symm)
        subst j'
        exact hcd ((congrArg Prod.snd hj).symm.trans (congrArg Prod.snd hj'))
      simp only [hd,ite_false,Finset.sum_const_zero,mul_zero]
    · have hc' : ∀j,(pos j,color j)≠(i,c) := by simpa only [not_exists] using hc
      simp only [hc',ite_false,Finset.sum_const_zero,zero_mul]⟩

/-- The selected simplex lies in its genuine prescribed original-color facet. -/
theorem affineDiskSimplexImage_in_facet {J I C : Type*}
    [Fintype J] [Fintype I] [Fintype C]
    (pos : J ↪ I) (color : J → C) (weight : RealSimplex J)
    (w : I → C) (hw : ∀j,w (pos j)=color j) :
    InColoringFacet I C w (affineDiskSimplexImage pos color weight) := by
  intro i c hic
  change (∑j,if (pos j,color j)=(i,c) then weight.val j else 0)=0
  apply Finset.sum_eq_zero
  intro j _
  split
  · rename_i hj
    exact False.elim (hic ((congrArg w (congrArg Prod.fst hj)).symm.trans
      ((hw j).trans (congrArg Prod.snd hj))))
  · rfl

/-- An omitted output position has zero weight in every color. -/
theorem affineDiskSimplexImage_unused {J I C : Type*}
    [Fintype J] [Fintype I] [Fintype C]
    (pos : J ↪ I) (color : J → C) (weight : RealSimplex J) (i : I)
    (hi : i∉Set.range pos) (c : C) :
    (affineDiskSimplexImage pos color weight).val.val (i,c)=0 := by
  change (∑j,if (pos j,color j)=(i,c) then weight.val j else 0)=0
  apply Finset.sum_eq_zero
  intro j _
  split
  · rename_i h
    exact False.elim (hi ⟨j,congrArg Prod.fst h⟩)
  · rfl

/-- Every lower-dimensional selected simplex maps to the actual proper skeleton. -/
theorem affineDiskSimplexImage_proper {J I C : Type*}
    [Fintype J] [Fintype I] [Fintype C]
    (pos : J ↪ I) (color : J → C) (weight : RealSimplex J)
    (hcard : Fintype.card J< Fintype.card I) :
    ∃i,∀c,(affineDiskSimplexImage pos color weight).val.val (i,c)=0 := by
  have hn : ¬Function.Surjective pos := by
    intro h
    exact (not_le_of_gt hcard) (Fintype.card_le_of_surjective pos h)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact ⟨i,fun c=>affineDiskSimplexImage_unused pos color weight i hi c⟩

/-- Applying the actual Sarkaria section to the selected barycentric image is
exactly the barycentric sum of its selected tensor vertices. -/
theorem affineDiskSimplexImage_section {J I C D : Type*}
    [Fintype J] [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) (pos : J ↪ I) (color : J → C) (weight : RealSimplex J) :
    affineSarkariaEuclideanMap x (affineDiskSimplexImage pos color weight)=
      ∑j,weight.val j • affineSarkariaEuclideanVertex x (pos j) (color j) := by
  unfold affineSarkariaEuclideanMap
  change (∑ic, (∑j,if (pos j,color j)=ic then weight.val j else 0) •
      affineSarkariaEuclideanVertex x ic.1 ic.2)=_
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- A zero on a selected simplex gives a genuine successful original coloring. -/
theorem affineDiskSimplexImage_zero_successful {J I C D : Type*}
    [Fintype J] [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ) (pos : J ↪ I) (color : J → C) (weight : RealSimplex J)
    (w : I → C) (hw : ∀j,w (pos j)=color j)
    (hz : (∑j,weight.val j • affineSarkariaEuclideanVertex x (pos j) (color j))=0) :
    SuccessfulColoring I C (affineSimplexMap x) w := by
  apply affineSarkariaMap_zero_successful x w (affineDiskSimplexImage pos color weight)
    (affineDiskSimplexImage_in_facet pos color weight w hw)
  apply (affineSarkariaEuclideanMap_eq_zero_iff x _).mp
  rw [affineDiskSimplexImage_section,hz]

/-- Under the actual proper-skeleton hypothesis, every selected proper simplex
is zero-free before any normalization or degree calculation. -/
theorem affineDiskSimplexImage_section_ne_zero {J I C D : Type*}
    [Fintype J] [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ)
    (hzero : ∀z : DeletedJoin I C,(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap I C D (affineSimplexMap x) z≠0)
    (pos : J ↪ I) (color : J → C) (weight : RealSimplex J)
    (hcard : Fintype.card J< Fintype.card I) :
    (∑j,weight.val j • affineSarkariaEuclideanVertex x (pos j) (color j))≠0 := by
  intro hz
  apply hzero (affineDiskSimplexImage pos color weight)
    (affineDiskSimplexImage_proper pos color weight hcard)
  rw [←affineSarkariaMap_eq_geometricTestMap]
  apply (affineSarkariaEuclideanMap_eq_zero_iff x _).mp
  rw [affineDiskSimplexImage_section,hz]

end AsymptoticSierksma
end
end PortAffineDiskSimplexImage

/-! ### AffineDiskSelectedWord -/
section PortAffineDiskSelectedWord
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

/-- The actual orbit chosen by the nonpositive-score rule. -/
def affineDiskBoundaryOrbit {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : affineEuclideanFixedSpace C F (Option D)) : Option F :=
  match Classical.choose (exists_affineSarkariaScore_nonpos x i v.val) with
  | Sum.inl _ => none
  | Sum.inr c => some c

/-- Apex states use the moving orbit; boundary states use their actual score
choice. The disk simplex never enters the resulting shift constraints. -/
def affineDiskSelectedOrbit {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) : Option (affineEuclideanFixedSpace C F (Option D)) → Option F
  | none => none
  | some v => affineDiskBoundaryOrbit x i v

def affineDiskSelectedColor {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (state : Option (affineEuclideanFixedSpace C F (Option D)))
    (a : C) : C ⊕ F :=
  match affineDiskSelectedOrbit x i state with
  | none => Sum.inl a
  | some f => Sum.inr f

@[simp] theorem affineDiskSelectedColor_apex {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (a : C) :
    affineDiskSelectedColor (F:=F) x i none a=Sum.inl a := rfl

@[simp] theorem affineDiskSelectedColor_boundary {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : affineEuclideanFixedSpace C F (Option D)) (a : C) :
    affineDiskSelectedColor x i (some v) a=affineDiskBoundaryColor x i v a := by
  cases h : Classical.choose (exists_affineSarkariaScore_nonpos x i v.val) <;>
    simp [affineDiskSelectedColor,affineDiskSelectedOrbit,affineDiskBoundaryOrbit,affineDiskBoundaryColor,h]

/-- Color equivalences preserve the genuine original-face success condition. -/
theorem successfulColoring_colorEquiv {I C C' E : Type*}
    [Fintype I] [Fintype C] [Fintype C']
    (f : RealSimplex I → E) (e : C ≃ C') (w : I → C)
    (h : SuccessfulColoring I C f w) :
    SuccessfulColoring I C' f (fun i=>e (w i)) := by
  obtain ⟨u,hs,he⟩ := h
  refine ⟨fun c=>u (e.symm c),?_,fun c d=>he _ _⟩
  intro c i hic
  exact hs _ i (fun hwi=>hic ((congrArg e hwi).trans (e.apply_symm_apply c)))

/-- The actual output word of a ranked selected staircase with arbitrary
independent moving shifts at all original output positions. -/
def affineDiskSelectedWord {n m r p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (n+1) → D → ℝ) (e : (ZMod p ⊕ F) ≃ Fin r)
    (state : Fin (n+1) → Option (affineEuclideanFixedSpace (ZMod p) F (Option D)))
    (u : Fin (m+1) → ZMod p) (o : AffineDiskStepOrder n m) (t : Fin (n+1) → ZMod p) :
    Fin (n+1) → Fin r := fun j=>e (affineDiskSelectedColor x j (state j)
      (u (affineDiskInputPosition o j)+t j))

def affineDiskMovingLabels {p r : ℕ} [NeZero p] {F : Type*}
    (e : (ZMod p ⊕ F) ≃ Fin r) : ZMod p ↪ Fin r :=
  Function.Embedding.inl.trans e.toEmbedding

theorem affineDiskSelectedWord_eq_outputColor {n m r p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (n+1) → D → ℝ) (e : (ZMod p ⊕ F) ≃ Fin r)
    (state : Fin (n+1) → Option (affineEuclideanFixedSpace (ZMod p) F (Option D)))
    (u : Fin (m+1) → ZMod p) (o : AffineDiskStepOrder n m) (t : Fin (n+1) → ZMod p) :
    affineDiskSelectedWord x e state u o t=affineDiskOutputColor (affineDiskMovingLabels e)
      (fun f=>e (Sum.inr f)) (fun j=>affineDiskSelectedOrbit x j (state j)) u o t := by
  funext j
  cases h : affineDiskSelectedOrbit x j (state j) <;>
    simp [affineDiskSelectedWord,affineDiskSelectedColor,affineDiskOutputColor,affineDiskMovingLabels,h]

/-- Every selected moving block forces the exact independent shift required by
the disk-independent partition-counting theorem. -/
theorem affineDiskSelectedWord_compatible {n m r p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (n+1) → D → ℝ) (e : (ZMod p ⊕ F) ≃ Fin r)
    (state : Fin (n+1) → Option (affineEuclideanFixedSpace (ZMod p) F (Option D)))
    (u : Fin (m+1) → ZMod p) (o : AffineDiskStepOrder n m) (t : Fin (n+1) → ZMod p) :
    AffineDiskShiftCompatible u o (affineDiskSelectedWord x e state u o t)
      (affineDiskMovingLabels e) t := by
  rw [affineDiskSelectedWord_eq_outputColor]
  apply affineDiskOutputColor_compatible
  intro f c he
  have h : Sum.inr f=Sum.inl c := e.injective he
  cases h

/-- A zero on the actual selected staircase supplies both a successful original
partition and the exact compatible moving-color assignment used in counting. -/
theorem affineDiskSelectedWord_zero_witness {n m r p : ℕ} [NeZero p] [NeZero r]
    {F D : Type*} [Fintype F] [Fintype D]
    (x : Fin (n+1) → D → ℝ) (e : (ZMod p ⊕ F) ≃ Fin r)
    (state : Fin (n+1) → Option (affineEuclideanFixedSpace (ZMod p) F (Option D)))
    (u : Fin (m+1) → ZMod p) (o : AffineDiskStepOrder n m) (t : Fin (n+1) → ZMod p)
    (weight : RealSimplex (Fin (n+1)))
    (hz : (∑j,weight.val j • affineSarkariaEuclideanVertex x j
      (affineDiskSelectedColor x j (state j) (u (affineDiskInputPosition o j)+t j)))=0) :
    SuccessfulColoring (Fin (n+1)) (Fin r) (affineSimplexMap x)
      (affineDiskSelectedWord x e state u o t) ∧
    AffineDiskShiftCompatible u o (affineDiskSelectedWord x e state u o t)
      (affineDiskMovingLabels e) t := by
  refine ⟨?_,affineDiskSelectedWord_compatible x e state u o t⟩
  let color := fun j=>affineDiskSelectedColor x j (state j) (u (affineDiskInputPosition o j)+t j)
  have hsuccess : SuccessfulColoring (Fin (n+1)) (ZMod p ⊕ F) (affineSimplexMap x) color :=
    affineDiskSimplexImage_zero_successful x (Function.Embedding.refl _) color weight color
      (fun _=>rfl) hz
  exact successfulColoring_colorEquiv (affineSimplexMap x) e color hsuccess

end AsymptoticSierksma
end
end PortAffineDiskSelectedWord

/-! ### AffineDiskSelectedSupport -/
section PortAffineDiskSelectedSupport
/-! The actual score-selected affine test section is nonzero on every bad
input facet, including all boundary points of its staircase simplices. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

theorem affineDiskGoodWord_of_selected_zero {n m r p d:ℕ} [NeZero p] [NeZero r]
    {F D:Type*} [Fintype F] [Fintype D]
    (x:Fin (n+1)→ D→ℝ)
    (hbounded:∀part,SuccessfulColoring (Fin (n+1)) (Fin r) (affineSimplexMap x) part→
      ColoringBlocksBounded (d+1) part)
    (e:(ZMod p⊕F)≃Fin r)
    (state:Fin (n+1)→ Option (affineEuclideanFixedSpace (ZMod p) F (Option D)))
    (u:Fin (m+1)→ ZMod p) (o:AffineDiskStepOrder n m) (t:Fin (n+1)→ ZMod p)
    (weight:RealSimplex (Fin (n+1)))
    (hz:(∑j,weight.val j • affineSarkariaEuclideanVertex x j
      (affineDiskSelectedColor x j (state j) (u (affineDiskInputPosition o j)+t j)))=0) :
    AffineDiskGoodWord (r:=r) d (affineSimplexMap x) t u := by
  obtain ⟨hs,hc⟩ := affineDiskSelectedWord_zero_witness x e state u o t weight hz
  exact ⟨o,affineDiskSelectedWord x e state u o t,affineDiskMovingLabels e,
    hs,hbounded _ hs,hc⟩

/-- The actual selected test section never vanishes above a bad word;
no generic replacement section or abstract support hypothesis is used. -/
theorem affineDiskSelectedSection_ne_zero_of_bad {n m r p d:ℕ} [NeZero p] [NeZero r]
    {F D:Type*} [Fintype F] [Fintype D]
    (x:Fin (n+1)→ D→ℝ)
    (hbounded:∀part,SuccessfulColoring (Fin (n+1)) (Fin r) (affineSimplexMap x) part→
      ColoringBlocksBounded (d+1) part)
    (e:(ZMod p⊕F)≃Fin r)
    (state:Fin (n+1)→ Option (affineEuclideanFixedSpace (ZMod p) F (Option D)))
    (u:Fin (m+1)→ ZMod p) (o:AffineDiskStepOrder n m) (t:Fin (n+1)→ ZMod p)
    (hb:¬AffineDiskGoodWord (r:=r) d (affineSimplexMap x) t u)
    (weight:RealSimplex (Fin (n+1))) :
    (∑j,weight.val j • affineSarkariaEuclideanVertex x j
      (affineDiskSelectedColor x j (state j) (u (affineDiskInputPosition o j)+t j)))≠0 := by
  intro hz
  exact hb (affineDiskGoodWord_of_selected_zero x hbounded e state u o t weight hz)

end AsymptoticSierksma
end
end PortAffineDiskSelectedSupport

/-! ### AffineDiskGridSection -/
section PortAffineDiskGridSection
noncomputable section
open scoped BigOperators Classical InnerProductSpace
namespace AsymptoticSierksma

/-- The actual original output label, defined on every product-grid vertex. -/
def affineGridOutputPosition {L m q : ℕ} {C : Type*}
    (v : affineGridCubeSlots L (Fin (m+1)×C) q) : Fin (m+q+1) :=
  ⟨(gridCubeBase L q v).1.val+gridRank (gridCubeCoordinates L q v),by
    have h := gridRank_le (gridCubeCoordinates L q v)
    have hi := (gridCubeBase L q v).1.isLt
    omega⟩

/-- A literal endpoint in at least one coordinate of the inner cube. -/
def GridBoundaryVertex {L q : ℕ} (v : Fin q→ Fin (L+1)) : Prop :=
  ∃i,(v i).val=0 ∨ (v i).val=L

/-- The actual fixed unit direction attached to a clamped grid vertex. -/
def affineGridVertexDirection {L q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (v : Fin q→ Fin (L+5)) : affineEuclideanFixedSpace (ZMod p) F (Option D) :=
  embeddedGridDirection e (gridPoint (gridEvenClamp v))

/-- Interior vertices use the moving orbit; a genuine inner-boundary vertex
uses its actual nonpositive-score direction. -/
def affineGridVertexState {L q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (v : Fin q→ Fin (L+5)) : Option (affineEuclideanFixedSpace (ZMod p) F (Option D)) :=
  if GridBoundaryVertex (gridEvenClamp v) then some (affineGridVertexDirection e v) else none

/-- The concrete extended-grid section. On the inner grid it is the selected
Sarkaria vertex at the actual output label. On the shell it is the inward
fixed unit direction. Both choices are made once on the global vertex set. -/
def affineGridSectionVertex {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (m+q+1)→ D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1)→ ZMod p)
    (v : affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q) :
    EuclideanSpace ℝ ((ZMod p⊕F)×Option D) :=
  if GridInnerVertex (gridCubeCoordinates (L+4) q v) then
    affineSarkariaEuclideanVertex x (affineGridOutputPosition v)
      (affineDiskSelectedColor x (affineGridOutputPosition v)
        (affineGridVertexState e (gridCubeCoordinates (L+4) q v))
        ((gridCubeBase (L+4) q v).2+t (affineGridOutputPosition v)))
  else -(affineGridVertexDirection e (gridCubeCoordinates (L+4) q v)).val

/-- The section values always belong to the genuine reduced representation. -/
theorem affineSarkariaEuclideanVertex_reduced {I C D : Type*}
    [Fintype C] [Nonempty C] [Fintype D] (x : I→ D→ℝ) (i : I) (c : C) :
    affineSarkariaEuclideanVertex x i c∈affineEuclideanReducedSpace C (Option D) := by
  classical
  have hc : (Fintype.card C:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  intro j
  change (∑a:C,affineAugmentedVertex x i j*((if a=c then 1 else 0)-1/(Fintype.card C:ℝ)))=0
  rw [←Finset.mul_sum,Finset.sum_sub_distrib]
  simp [hc]

theorem affineGridSectionVertex_reduced {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (m+q+1)→ D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1)→ ZMod p)
    (v : affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q) :
    affineGridSectionVertex x e t v∈affineEuclideanReducedSpace (ZMod p⊕F) (Option D) := by
  unfold affineGridSectionVertex
  split
  · exact affineSarkariaEuclideanVertex_reduced _ _ _
  · exact (affineEuclideanReducedSpace _ _).neg_mem (affineGridVertexDirection e _).property.1

/-- On every generated top staircase, the global output label is precisely
the tuple index, rather than a relabeling chosen separately for that simplex. -/
theorem GridPrismTuple_outputPosition {L m q p : ℕ} [NeZero p]
    (u : Fin (m+1)→ ZMod p)
    {w : Fin (m+q+1)→ affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q}
    (hw : GridPrismTuple (L+4) (fun i=>(i,u i)) q w) :
    ∀j,affineGridOutputPosition (w j)=j := by
  intro j
  apply Fin.ext
  exact GridPrismTuple_position_rank hw (fun v=>v.1.val) (fun _=>rfl) j

/-- Every inner-only actual grid simplex is exactly the previously verified
score-selected original word, with its real step order and independent shifts. -/
theorem GridPrismTuple_inner_section {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (m+q+1)→ D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1)→ ZMod p) (u : Fin (m+1)→ ZMod p)
    {w : Fin (m+q+1)→ affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q}
    (hw : GridPrismTuple (L+4) (fun i=>(i,u i)) q w)
    (hin : ∀j,GridInnerVertex (gridCubeCoordinates (L+4) q (w j))) :
    ∃o:AffineDiskStepOrder (m+q) m,∀j,
      affineGridSectionVertex x e t (w j)=affineSarkariaEuclideanVertex x j
        (affineDiskSelectedColor x j
          (affineGridVertexState e (gridCubeCoordinates (L+4) q (w j)))
          (u (affineDiskInputPosition o j)+t j)) := by
  obtain ⟨o,ho⟩ := GridPrismTuple_stepOrder hw
  refine ⟨o,?_⟩
  intro j
  simp only [affineGridSectionVertex,hin j,ite_true,GridPrismTuple_outputPosition u hw j,ho j]

/-- The actual affine extension of the global grid section has no zero on
any inner-only staircase over a bad input word, including its whole boundary. -/
theorem affineGridSection_inner_ne_zero_of_bad {L m q p r d : ℕ}
    [NeZero p] [NeZero r] {F D : Type*} [Fintype F] [Fintype D]
    (x : Fin (m+q+1)→ D→ℝ)
    (hbounded : ∀part,SuccessfulColoring (Fin (m+q+1)) (Fin r) (affineSimplexMap x) part→
      ColoringBlocksBounded (d+1) part)
    (labels : (ZMod p⊕F)≃Fin r)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1)→ ZMod p) (u : Fin (m+1)→ ZMod p)
    {w : Fin (m+q+1)→ affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q}
    (hw : GridPrismTuple (L+4) (fun i=>(i,u i)) q w)
    (hin : ∀j,GridInnerVertex (gridCubeCoordinates (L+4) q (w j)))
    (hbad : ¬AffineDiskGoodWord (r:=r) d (affineSimplexMap x) t u)
    (weight : RealSimplex (Fin (m+q+1))) :
    (∑j,weight.val j • affineGridSectionVertex x e t (w j))≠0 := by
  obtain ⟨o,ho⟩ := GridPrismTuple_inner_section x e t u hw hin
  simp_rw [ho]
  exact affineDiskSelectedSection_ne_zero_of_bad x hbounded labels _ u o t hbad weight

end AsymptoticSierksma
end
end PortAffineDiskGridSection

/-! ### AffineDiskGridShellFine -/
section PortAffineDiskGridShellFine
/-! Uniform radial control for the actual even-offset outer shell. Clamping
does not require a nondegenerate inner simplex or a matching realization. -/


noncomputable section
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_grid_shell_radial_threshold_of_bounds {q : ℕ}
    (e : (Fin q → ℝ) ≃ₗ[ℝ] E) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ L : ℕ, N ≤ L →
      ∀ t : Finset (Fin q → Fin (L+5)),
      (∃ a : Fin q → Fin (L+4), ∀ v ∈ t, ∀ i,
        (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1) →
      (∃ v ∈ t, ¬ GridInnerVertex v) →
      ∀ y ∈ convexHull ℝ (gridPoint '' ((t.image gridEvenClamp : Finset (Fin q → Fin (L+1))) :
        Set (Fin q → Fin (L+1)))), ∀ v ∈ t,
        dist (embeddedGridDirection e y) (embeddedGridDirection e (gridPoint (gridEvenClamp v))) < ε := by
  classical
  have hecont := e.toLinearMap.continuous_of_finiteDimensional
  let S : Set (Fin q → ℝ) := Metric.sphere 0 1
  have hnonzero (z : Fin q → ℝ) (hz : z ∈ S) : e z ≠ 0 := by
    intro h
    have hz0 : z = 0 := e.injective (by simpa using h)
    simpa [S,hz0] using hz
  have hcont : ContinuousOn (embeddedGridDirection e) S := by
    exact (hecont.norm.continuousOn.inv₀
      (fun z hz => norm_ne_zero_iff.mpr (hnonzero z hz))).smul hecont.continuousOn
  have huc := (isCompact_sphere (0 : Fin q → ℝ) 1).uniformContinuousOn_of_continuous hcont
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1:ℝ) (2/δ))
  have hN0 : 0 < N := by
    have hh := (le_max_left (1:ℝ) (2/δ)).trans_lt hN
    exact_mod_cast (show (0:ℝ) < N by linarith)
  refine ⟨N,hN0,?_⟩
  intro L hNL t ht hout y hy v hv
  have hL : 0 < L := hN0.trans_le hNL
  have hLp : (0:ℝ) < L := by exact_mod_cast hL
  have hNL' : (N:ℝ) ≤ L := by exact_mod_cast hNL
  have hstep : (2:ℝ)/L < δ := by
    apply (div_lt_iff₀ hLp).mpr
    have hNδ := (div_lt_iff₀ hδ).mp ((le_max_right (1:ℝ) (2/δ)).trans_lt hN)
    nlinarith
  have hboundary := gridEvenClamp_shell_boundary_of_bounds t ht hout
  have hyS : y ∈ S := by
    simpa [S] using gridBoundary_hull_norm hL (t.image gridEvenClamp) hboundary y hy
  have hvh := subset_convexHull ℝ _ (Set.mem_image_of_mem gridPoint
    (Finset.mem_image.mpr ⟨v,hv,rfl⟩ : gridEvenClamp v ∈ t.image gridEvenClamp))
  have hvS : gridPoint (gridEvenClamp v) ∈ S := by
    simpa [S] using gridBoundary_hull_norm hL (t.image gridEvenClamp) hboundary _ hvh
  apply hclose y hyS (gridPoint (gridEvenClamp v)) hvS
  have hdist := Metric.dist_le_diam_of_mem
    (isBounded_convexHull.mpr ((t.image gridEvenClamp).finite_toSet.image gridPoint).isBounded) hy hvh
  rw [convexHull_diam] at hdist
  exact hdist.trans_lt ((gridEvenClamp_mesh_of_bounds hL t ht).trans_lt hstep)

theorem exists_grid_shell_radial_threshold {q : ℕ}
    (e : (Fin q → ℝ) ≃ₗ[ℝ] E) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ L : ℕ, N ≤ L →
      ∀ t : Finset (Fin q → Fin (L+5)), t ∈ gridComplex (L+4) q →
      (∃ v ∈ t, ¬ GridInnerVertex v) →
      ∀ y ∈ convexHull ℝ (gridPoint '' ((t.image gridEvenClamp : Finset (Fin q → Fin (L+1))) :
        Set (Fin q → Fin (L+1)))), ∀ v ∈ t,
        dist (embeddedGridDirection e y) (embeddedGridDirection e (gridPoint (gridEvenClamp v))) < ε := by
  obtain ⟨N,hN,h⟩ := exists_grid_shell_radial_threshold_of_bounds e ε hε
  exact ⟨N,hN,fun L hL t ht => h L hL t (gridComplex_coordinate_bounds t ht)⟩

/-- Each actual clamped shell vertex supplies a unit vector in the fixed
space. This includes vertices in the two outer collar layers. -/
theorem embeddedGridShellDirection_unit {q L : ℕ} (e : (Fin q → ℝ) ≃ₗ[ℝ] E)
    (hL : 0 < L) (t : Finset (Fin q → Fin (L+5))) (ht : t ∈ gridComplex (L+4) q)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) (v : Fin q → Fin (L+5)) (hv : v ∈ t) :
    ‖embeddedGridDirection e (gridPoint (gridEvenClamp v))‖ = 1 :=
  embeddedGridDirection_unit e hL (t.image gridEvenClamp)
    (gridEvenClamp_shell_boundary t ht hout) _
    (subset_convexHull ℝ _ (Set.mem_image_of_mem gridPoint
      (Finset.mem_image.mpr ⟨v,hv,rfl⟩ : gridEvenClamp v ∈ t.image gridEvenClamp)))

end AsymptoticSierksma
end
end PortAffineDiskGridShellFine

/-! ### AffineDiskShell -/
section PortAffineDiskShell
/-! Quantitative nonvanishing for the actual affine outer shell. Inner
vertices stay in one proper face; outer vertices are nearby inward unit
directions. The argument applies to their literal barycentric combinations. -/


noncomputable section
open scoped BigOperators InnerProductSpace
namespace AsymptoticSierksma

theorem affineDisk_near_unit_inner_lower {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v y : E) (ε : ℝ) (hy : ‖y‖ = 1) (hv : ‖v-y‖ ≤ ε) :
    1-ε ≤ ⟪v,y⟫_ℝ := by
  have h := real_inner_le_norm (y-v) y
  rw [inner_sub_left,real_inner_self_eq_norm_sq,hy,one_pow,mul_one,norm_sub_rev] at h
  linarith

/-- Convex averages of outer unit vertices have norm at most one and retain
the common directional lower bound. -/
theorem affineDisk_outer_average_bounds {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset I) (v : I → E) (w : I → ℝ) (y : E) (ε : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hunit : ∀ i ∈ s, ‖v i‖ = 1) (hy : ‖y‖ = 1)
    (hnear : ∀ i ∈ s, ‖v i-y‖ ≤ ε) :
    ‖∑ i ∈ s, w i • v i‖ ≤ 1 ∧
      1-ε ≤ ⟪∑ i ∈ s, w i • v i,y⟫_ℝ := by
  constructor
  · calc
      ‖∑ i ∈ s, w i • v i‖ ≤ ∑ i ∈ s, ‖w i • v i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, w i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i hi),hunit i hi,mul_one]
      _ = 1 := hsum
  · rw [sum_inner]
    simp only [real_inner_smul_left]
    calc
      1-ε = ∑ i ∈ s, w i*(1-ε) := by rw [← Finset.sum_mul,hsum,one_mul]
      _ ≤ ∑ i ∈ s, w i*⟪v i,y⟫_ℝ := Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (affineDisk_near_unit_inner_lower (v i) y ε hy (hnear i hi))
          (hw i hi))

/-- Every convex mixture of the inner test section and the outer inward
section is nonzero. Only the mesh, proper-face lower bound and scores enter. -/
theorem affineDisk_shell_mix_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A Y y : E) (δ M ε θ : ℝ) (hδ : 0 < δ) (hε : ε < 1)
    (hmesh : M*ε < δ*(1-ε)) (hA : δ ≤ ‖A‖) (hY : ‖Y‖ ≤ 1)
    (hscoreA : ⟪A,y⟫_ℝ ≤ M*ε) (hscoreY : 1-ε ≤ ⟪Y,y⟫_ℝ)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    θ • A + (1-θ) • (-Y) ≠ 0 := by
  intro hz
  have heq : θ • A = (1-θ) • Y := by
    simpa only [smul_neg,← sub_eq_add_neg,sub_eq_zero] using hz
  have hn := congrArg norm heq
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1,
    abs_of_nonneg (sub_nonneg.mpr hθ.2)] at hn
  have hi := congrArg (fun z => ⟪z,y⟫_ℝ) heq
  simp only [real_inner_smul_left] at hi
  have hnorm : θ*δ ≤ 1-θ := by
    calc
      θ*δ ≤ θ*‖A‖ := mul_le_mul_of_nonneg_left hA hθ.1
      _ = (1-θ)*‖Y‖ := hn
      _ ≤ 1-θ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hθ.2)
  have hscore : (1-θ)*(1-ε) ≤ θ*(M*ε) := by
    calc
      (1-θ)*(1-ε) ≤ (1-θ)*⟪Y,y⟫_ℝ :=
        mul_le_mul_of_nonneg_left hscoreY (sub_nonneg.mpr hθ.2)
      _ = θ*⟪A,y⟫_ℝ := hi.symm
      _ ≤ θ*(M*ε) := mul_le_mul_of_nonneg_left hscoreA hθ.1
  have hθpos : 0 < θ := by
    by_contra h
    have hzθ : θ = 0 := le_antisymm (le_of_not_gt h) hθ.1
    rw [hzθ] at hscore
    nlinarith
  have hn' := mul_le_mul_of_nonneg_right hnorm (show 0 ≤ 1-ε by linarith)
  have hm' := mul_lt_mul_of_pos_left hmesh hθpos
  nlinarith

/-- The actual outer vertex average can be used directly, with no choice
of an averaged unit direction and no extra assumption on its normalization. -/
theorem affineDisk_shell_outer_average_ne_zero {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset I) (v : I → E) (w : I → ℝ) (A y : E) (δ M ε θ : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hunit : ∀ i ∈ s, ‖v i‖ = 1) (hy : ‖y‖ = 1)
    (hnear : ∀ i ∈ s, ‖v i-y‖ ≤ ε) (hδ : 0 < δ) (hε : ε < 1)
    (hmesh : M*ε < δ*(1-ε)) (hA : δ ≤ ‖A‖)
    (hscoreA : ⟪A,y⟫_ℝ ≤ M*ε) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    θ • A + (1-θ) • (-(∑ i ∈ s, w i • v i)) ≠ 0 := by
  obtain ⟨hn,hi⟩ := affineDisk_outer_average_bounds s v w y ε hw hsum hunit hy hnear
  exact affineDisk_shell_mix_ne_zero A _ y δ M ε θ hδ hε hmesh hA hn hscoreA hi hθ

end AsymptoticSierksma
end
end PortAffineDiskShell

/-! ### AffineDiskShellHull -/
section PortAffineDiskShellHull
/-! Nonvanishing on whole closed shell simplices, including the cases in
which all barycentric mass lies on just one side of the shell. -/


noncomputable section
open scoped InnerProductSpace
namespace AsymptoticSierksma

theorem affineDisk_convex_inner_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : E) (b : ℝ) :
    Convex ℝ {z : E | ⟪z,y⟫_ℝ ≤ b} := by
  intro u hu v hv a c ha hc hac
  change ⟪a • u+c • v,y⟫_ℝ ≤ b
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left hu ha
  have h2 := mul_le_mul_of_nonneg_left hv hc
  calc
    _ ≤ a*b+c*b := add_le_add h1 h2
    _ = (a+c)*b := by ring
    _ = b := by rw [hac,one_mul]

/-- The full convex hull of actual inner and outer vertex images avoids zero.
The inner norm condition is supplied by the proper-skeleton minimum. -/
theorem affineDisk_shell_convexHull_zero_notMem {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S T : Set E) (y : E) (δ M ε : ℝ) (hδ : 0 < δ) (hε : ε < 1)
    (hmesh : M*ε < δ*(1-ε))
    (hinner : ∀ A ∈ convexHull ℝ S, δ ≤ ‖A‖)
    (hscore : ∀ A ∈ S, ⟪A,y⟫_ℝ ≤ M*ε)
    (houter : ∀ B ∈ T, ‖B‖ ≤ 1)
    (houterScore : ∀ B ∈ T, ⟪B,y⟫_ℝ ≤ -(1-ε)) :
    (0:E) ∉ convexHull ℝ (S ∪ T) := by
  have hscoreHull : ∀ A ∈ convexHull ℝ S, ⟪A,y⟫_ℝ ≤ M*ε :=
    fun _ h => convexHull_min (fun _ ha => hscore _ ha) (affineDisk_convex_inner_le y (M*ε)) h
  have houterScoreHull : ∀ B ∈ convexHull ℝ T, ⟪B,y⟫_ℝ ≤ -(1-ε) :=
    fun _ h => convexHull_min (fun _ hb => houterScore _ hb) (affineDisk_convex_inner_le y (-(1-ε))) h
  have houterHull : ∀ B ∈ convexHull ℝ T, ‖B‖ ≤ 1 := by
    intro B hB
    have hsub : T ⊆ Metric.closedBall (0:E) 1 := by
      intro z hz
      simpa using houter z hz
    have h := convexHull_min hsub (convex_closedBall (0:E) 1) hB
    simpa using h
  intro hz
  by_cases hs : S.Nonempty
  · by_cases ht : T.Nonempty
    · rw [convexHull_union hs ht] at hz
      obtain ⟨A,hA,B,hB,hab⟩ := mem_convexJoin.mp hz
      obtain ⟨a,b,ha,hb,hsum,heq⟩ := hab
      have hb' : b = 1-a := by linarith
      have hbound : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha,by linarith⟩
      have hneg : 1-ε ≤ ⟪-B,y⟫_ℝ := by
        rw [inner_neg_left]
        have hh := houterScoreHull B hB
        linarith
      have h := affineDisk_shell_mix_ne_zero A (-B) y δ M ε a hδ hε hmesh
        (hinner A hA) (by simpa only [norm_neg] using houterHull B hB)
        (hscoreHull A hA) hneg hbound
      apply h
      simpa only [neg_neg,hb'] using heq
    · have ht' : T = ∅ := Set.not_nonempty_iff_eq_empty.mp ht
      rw [ht',Set.union_empty] at hz
      have h := hinner 0 hz
      simpa only [norm_zero,not_le.mpr hδ] using h
  · have hs' : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    rw [hs',Set.empty_union] at hz
    have h := houterScoreHull 0 hz
    simp only [inner_zero_left] at h
    linarith

end AsymptoticSierksma
end
end PortAffineDiskShellHull

/-! ### AffineDiskMinimum -/
section PortAffineDiskMinimum
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

/-- The genuine proper skeleton: at least one original position is unused. -/
def affineProperSkeleton (I C : Type*) [Fintype I] [Fintype C] : Set (DeletedJoin I C) :=
  {z | ∃i,∀c,z.val.val (i,c)=0}

theorem isClosed_affineProperSkeleton (I C : Type*) [Fintype I] [Fintype C] :
    IsClosed (affineProperSkeleton I C) := by
  simp only [affineProperSkeleton,Set.ofPred_exists,Set.ofPred_forall]
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iInter
  intro c
  exact isClosed_eq ((continuous_simplex_coordinate (I × C) (i,c)).comp continuous_subtype_val)
    continuous_const

theorem isCompact_affineProperSkeleton (I C : Type*)
    [Fintype I] [Fintype C] [Nonempty I] [Nonempty C] :
    IsCompact (affineProperSkeleton I C) := (isClosed_affineProperSkeleton I C).isCompact

theorem continuous_affineSarkariaEuclideanMap {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] (x : I → D → ℝ) :
    Continuous (affineSarkariaEuclideanMap (C:=C) x) := by
  unfold affineSarkariaEuclideanMap
  apply continuous_finsetSum
  intro ic _
  exact ((continuous_simplex_coordinate (I × C) ic).comp continuous_subtype_val).smul continuous_const

/-- A concrete finite bound, independent of every color shift and disk simplex. -/
def affineSarkariaVertexBound {I C D : Type*} [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) : ℝ := 1 + ∑ic : I × C,‖affineSarkariaEuclideanVertex x ic.1 ic.2‖

theorem affineSarkariaVertexBound_pos {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] (x : I → D → ℝ) :
    0< affineSarkariaVertexBound (C:=C) x := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun _ _=>norm_nonneg _))

theorem affineSarkariaVertex_le_bound {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] (x : I → D → ℝ) (i : I) (c : C) :
    ‖affineSarkariaEuclideanVertex x i c‖≤ affineSarkariaVertexBound (C:=C) x := by
  have h := Finset.single_le_sum (fun ic (_:ic∈(Finset.univ : Finset (I × C)))=>
    norm_nonneg (affineSarkariaEuclideanVertex x ic.1 ic.2)) (Finset.mem_univ (i,c))
  exact h.trans (le_add_of_nonneg_left zero_le_one)

/-- Compactness supplies a strictly positive minimum on the actual proper
skeleton whenever the original affine test map has no zero there. -/
theorem exists_affineSarkaria_skeleton_minimum {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ)
    (hzero : ∀z : DeletedJoin I C,(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap I C D (affineSimplexMap x) z≠0) :
    ∃δ : ℝ,0<δ ∧ ∀z∈affineProperSkeleton I C,δ≤‖affineSarkariaEuclideanMap x z‖ := by
  by_cases hne : (affineProperSkeleton I C).Nonempty
  · obtain ⟨z,hz,hmin⟩ := (isCompact_affineProperSkeleton I C).exists_isMinOn hne
      (continuous_affineSarkariaEuclideanMap x).norm.continuousOn
    refine ⟨‖affineSarkariaEuclideanMap x z‖,?_,hmin⟩
    apply norm_pos_iff.mpr
    intro h
    apply hzero z hz
    rw [←affineSarkariaMap_eq_geometricTestMap]
    exact (affineSarkariaEuclideanMap_eq_zero_iff x z).mp h
  · exact ⟨1,zero_lt_one,fun z hz=>(hne ⟨z,hz⟩).elim⟩

/-- Actual geometric constants for the boundary mesh argument. No lower
norm bound or vertex bound is left as an independent premise. -/
theorem exists_affineDisk_mesh_constants {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ)
    (hzero : ∀z : DeletedJoin I C,(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap I C D (affineSimplexMap x) z≠0) :
    ∃δ ε : ℝ,0<δ ∧ 0<ε ∧ affineSarkariaVertexBound (C:=C) x*ε<δ ∧
      (∀(i : I) (c : C),‖affineSarkariaEuclideanVertex x i c‖≤ affineSarkariaVertexBound (C:=C) x) ∧
      ∀z∈affineProperSkeleton I C,δ≤‖affineSarkariaEuclideanMap x z‖ := by
  obtain ⟨δ,hδ,hmin⟩ := exists_affineSarkaria_skeleton_minimum x hzero
  let M := affineSarkariaVertexBound (C:=C) x
  have hM : 0< M := affineSarkariaVertexBound_pos x
  refine ⟨δ,δ/(2*M),hδ,by positivity,?_,affineSarkariaVertex_le_bound x,hmin⟩
  change M*(δ/(2*M))<δ
  have he : M*(δ/(2*M))=δ/2 := by field_simp
  rw [he]
  linarith

end AsymptoticSierksma
end
end PortAffineDiskMinimum

/-! ### AffineDiskHullMinimum -/
section PortAffineDiskHullMinimum
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual proper-skeleton minimum controls the entire convex hull of
any selected set of tensor vertices that omits an original position. -/
theorem affineSarkaria_hull_minimum_of_missing {J I C D : Type*}
    [Fintype J] [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) (δ : ℝ)
    (hmin : ∀z∈affineProperSkeleton I C,δ≤‖affineSarkariaEuclideanMap x z‖)
    (pos : J ↪ I) (color : J → C) (i₀ : I) (hi₀ : i₀∉Set.range pos)
    (A : EuclideanSpace ℝ (C × Option D))
    (hA : A∈convexHull ℝ (Set.range (fun j=>affineSarkariaEuclideanVertex x (pos j) (color j)))) :
    δ≤‖A‖ := by
  rw [←Set.image_univ] at hA
  obtain ⟨weight,_,heq⟩ := (affine_face_hull_iff _ _ _).mp hA
  have hz : affineDiskSimplexImage pos color weight∈affineProperSkeleton I C :=
    ⟨i₀,fun c=>affineDiskSimplexImage_unused pos color weight i₀ hi₀ c⟩
  have h := hmin (affineDiskSimplexImage pos color weight) hz
  rw [affineDiskSimplexImage_section] at h
  exact heq ▸ h

/-- In particular the same minimum holds on every selected simplex of
strictly smaller dimension than the original deleted join. -/
theorem affineSarkaria_hull_minimum_of_card_lt {J I C D : Type*}
    [Fintype J] [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) (δ : ℝ)
    (hmin : ∀z∈affineProperSkeleton I C,δ≤‖affineSarkariaEuclideanMap x z‖)
    (pos : J ↪ I) (color : J → C) (hcard : Fintype.card J< Fintype.card I)
    (A : EuclideanSpace ℝ (C × Option D))
    (hA : A∈convexHull ℝ (Set.range (fun j=>affineSarkariaEuclideanVertex x (pos j) (color j)))) :
    δ≤‖A‖ := by
  have hn : ¬Function.Surjective pos := by
    intro h
    exact (not_le_of_gt hcard) (Fintype.card_le_of_surjective pos h)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact affineSarkaria_hull_minimum_of_missing x δ hmin pos color i hi A hA

end AsymptoticSierksma
end
end PortAffineDiskHullMinimum

/-! ### AffineDiskGridSectionZeroFree -/
section PortAffineDiskGridSectionZeroFree
/-! Zero-freeness of the actual globally defined grid section on whole
closed mixed shell simplices, uniformly in every independent color shift. -/


noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace AsymptoticSierksma

theorem affineGridSection_shell_hull_zero_notMem {L m q p : ℕ} [NeZero p]
    {F D : Type*} [Fintype F] [Fintype D]
    (x : Fin (m+q+1) → D → ℝ)
    (e : (Fin q → ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1) → ZMod p) (u : Fin (m+1) → ZMod p)
    (w : Fin (m+q+1) → affineGridCubeSlots (L+4) (Fin (m+1) × ZMod p) q)
    (hw : GridPrismTuple (L+4) (fun i => (i,u i)) q w)
    (hout : ∃ j, ¬ GridInnerVertex (gridCubeCoordinates (L+4) q (w j)))
    (δ ε : ℝ) (hδ : 0 < δ) (hε : ε < 1)
    (hmesh : affineSarkariaVertexBound (C:=ZMod p ⊕ F) x * ε < δ*(1-ε))
    (hmin : ∀ z ∈ affineProperSkeleton (Fin (m+q+1)) (ZMod p ⊕ F),
      δ ≤ ‖affineSarkariaEuclideanMap x z‖)
    (y : affineEuclideanFixedSpace (ZMod p) F (Option D)) (hy : ‖y‖ = 1)
    (hunit : ∀ j, ‖affineGridVertexDirection e (gridCubeCoordinates (L+4) q (w j))‖ = 1)
    (hnear : ∀ j, dist y (affineGridVertexDirection e (gridCubeCoordinates (L+4) q (w j))) ≤ ε) :
    (0 : EuclideanSpace ℝ ((ZMod p ⊕ F) × Option D)) ∉
      convexHull ℝ (Set.range (fun j => affineGridSectionVertex x e t (w j))) := by
  let v := fun j => gridCubeCoordinates (L+4) q (w j)
  let s := Finset.univ.image v
  have hvs (j) : v j ∈ s := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hcell : ∃ a : Fin q → Fin (L+4), ∀ z ∈ s, ∀ i,
      (a i).val ≤ (z i).val ∧ (z i).val ≤ (a i).val+1 := by
    obtain ⟨a,ha⟩ := GridPrismTuple_cell_bounds hw
    refine ⟨a,?_⟩
    intro z hz i
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact ha j i
  have hsout : ∃ z ∈ s, ¬ GridInnerVertex z := by
    obtain ⟨j,hj⟩ := hout
    exact ⟨v j,hvs j,hj⟩
  have hboundary := gridEvenClamp_shell_boundary_of_bounds s hcell hsout
  have hstate (j) : affineGridVertexState e (v j) = some (affineGridVertexDirection e (v j)) := by
    have hb : GridBoundaryVertex (gridEvenClamp (v j)) := by
      obtain ⟨i,hi⟩ := hboundary
      refine ⟨i,?_⟩
      rcases hi with hi | hi
      · exact Or.inl (hi _ (Finset.mem_image.mpr ⟨v j,hvs j,rfl⟩))
      · exact Or.inr (hi _ (Finset.mem_image.mpr ⟨v j,hvs j,rfl⟩))
    simp only [affineGridVertexState,hb,ite_true]
  let P := fun j => GridInnerVertex (v j)
  let A := fun j => affineGridSectionVertex x e t (w j)
  let S := Set.range (fun j : {j // P j} => A j.val)
  let T := Set.range (fun j : {j // ¬ P j} => A j.val)
  have hsplit : Set.range A = S ∪ T := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      by_cases hj : P j
      · exact Or.inl ⟨⟨j,hj⟩,rfl⟩
      · exact Or.inr ⟨⟨j,hj⟩,rfl⟩
    · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩) <;> exact ⟨j.val,rfl⟩
  change (0:EuclideanSpace ℝ ((ZMod p ⊕ F) × Option D)) ∉ convexHull ℝ (Set.range A)
  rw [hsplit]
  apply affineDisk_shell_convexHull_zero_notMem S T y.val δ
    (affineSarkariaVertexBound (C:=ZMod p ⊕ F) x) ε hδ hε hmesh
  · intro z hz
    let pos : {j // P j} ↪ Fin (m+q+1) := ⟨Subtype.val,Subtype.val_injective⟩
    let color : {j // P j} → ZMod p ⊕ F := fun j =>
      affineDiskSelectedColor x j.val (affineGridVertexState e (v j.val))
        ((gridCubeBase (L+4) q (w j.val)).2+t j.val)
    obtain ⟨i₀,hi₀⟩ := gridShell_inner_output_missing_of_bounds m s hcell hsout
    have hmiss : i₀ ∉ Set.range pos := by
      rintro ⟨j,hj⟩
      have hh := hi₀ (gridCubeBase (L+4) q (w j.val)).1 (v j.val) (hvs _) j.property
      have hp := GridPrismTuple_position_rank hw (fun z => z.1.val) (fun _ => rfl) j.val
      exact hh (hp.trans (congrArg Fin.val hj))
    have heq : S = Set.range (fun j => affineSarkariaEuclideanVertex x (pos j) (color j)) := by
      change Set.range (fun j : {j // P j} => A j.val) = _
      apply congrArg Set.range
      funext j
      have hj : GridInnerVertex (gridCubeCoordinates (L+4) q (w j.val)) := j.property
      simp only [A,affineGridSectionVertex,hj,ite_true,GridPrismTuple_outputPosition u hw]
      rfl
    exact affineSarkaria_hull_minimum_of_missing x δ hmin pos color i₀ hmiss z (heq ▸ hz)
  · rintro _ ⟨j,rfl⟩
    have hj : GridInnerVertex (v j.val) := j.property
    have heq : A j.val = affineSarkariaEuclideanVertex x j.val
        (affineDiskBoundaryColor x j.val (affineGridVertexDirection e (v j.val))
          ((gridCubeBase (L+4) q (w j.val)).2+t j.val)) := by
      simp only [A,affineGridSectionVertex,hj,ite_true,GridPrismTuple_outputPosition u hw,
        hstate,affineDiskSelectedColor_boundary,v]
    change ⟪A j.val,y.val⟫_ℝ ≤ _
    rw [heq]
    apply affineDisk_boundary_vertex_estimate _ (affineGridVertexDirection e (v j.val)).val y.val
      (affineSarkariaVertexBound (C:=ZMod p ⊕ F) x) ε
      (affineSarkariaVertex_le_bound x _ _)
    · exact hnear j.val
    · exact affineDiskBoundaryColor_nonpos x _ _ _
  · rintro _ ⟨j,rfl⟩
    have hj : ¬ GridInnerVertex (gridCubeCoordinates (L+4) q (w j.val)) := j.property
    change ‖affineGridSectionVertex x e t (w j.val)‖ ≤ 1
    simp only [affineGridSectionVertex,hj,ite_false,norm_neg]
    exact le_of_eq (hunit j.val)
  · rintro _ ⟨j,rfl⟩
    have hj : ¬ GridInnerVertex (gridCubeCoordinates (L+4) q (w j.val)) := j.property
    change ⟪affineGridSectionVertex x e t (w j.val),y.val⟫_ℝ ≤ -(1-ε)
    simp only [affineGridSectionVertex,hj,ite_false,inner_neg_left]
    have hn := hnear j.val
    change dist y.val (affineGridVertexDirection e (v j.val)).val ≤ ε at hn
    have hh := affineDisk_near_unit_inner_lower (affineGridVertexDirection e (v j.val)).val y.val ε hy
      (by simpa only [dist_eq_norm,norm_sub_rev] using hn)
    exact neg_le_neg hh

/-- A single sufficiently fine even-offset grid works for every shift and
all actual shell staircases. The constants are obtained from the genuine
proper-skeleton minimum, rather than supplied as independent hypotheses. -/
theorem exists_affineGridSection_shell_zeroFree {m q p : ℕ} [NeZero p]
    {F D : Type*} [Fintype F] [Fintype D]
    (x : Fin (m+q+1) → D → ℝ)
    (hzero : ∀z : DeletedJoin (Fin (m+q+1)) (ZMod p ⊕ F),
      (∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap (Fin (m+q+1)) (ZMod p ⊕ F) D (affineSimplexMap x) z≠0)
    (e : (Fin q → ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D)) :
    ∃N:ℕ,0< N ∧ ∀L:ℕ,N≤ L → ∀t : Fin (m+q+1) → ZMod p,
      ∀u : Fin (m+1) → ZMod p,
      ∀w : Fin (m+q+1) → affineGridCubeSlots (L+4) (Fin (m+1) × ZMod p) q,
      GridPrismTuple (L+4) (fun i => (i,u i)) q w →
      (∃j,¬GridInnerVertex (gridCubeCoordinates (L+4) q (w j))) →
      (0 : EuclideanSpace ℝ ((ZMod p ⊕ F) × Option D)) ∉
        convexHull ℝ (Set.range (fun j => affineGridSectionVertex x e t (w j))) := by
  obtain ⟨δ,hδ,hmin⟩ := exists_affineSarkaria_skeleton_minimum x hzero
  let M := affineSarkariaVertexBound (C:=ZMod p ⊕ F) x
  have hM : 0< M := affineSarkariaVertexBound_pos x
  let ε := δ/(2*(M+δ))
  have hε : 0<ε := by dsimp [ε]; positivity
  have he : (M+δ)*ε=δ/2 := by dsimp [ε]; field_simp
  have hε1 : ε<1 := by nlinarith
  have hmesh : M*ε<δ*(1-ε) := by nlinarith
  obtain ⟨N,hN,hclose⟩ := exists_grid_shell_radial_threshold_of_bounds e ε hε
  refine ⟨N,hN,?_⟩
  intro L hNL t u w hw hout
  let v := fun j => gridCubeCoordinates (L+4) q (w j)
  let s := Finset.univ.image v
  have hvs (j) : v j∈s := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hcell : ∃a:Fin q→ Fin (L+4),∀z∈s,∀i,
      (a i).val≤(z i).val ∧ (z i).val≤(a i).val+1 := by
    obtain ⟨a,ha⟩ := GridPrismTuple_cell_bounds hw
    refine ⟨a,?_⟩
    intro z hz i
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact ha j i
  have hsout : ∃z∈s,¬GridInnerVertex z := by
    obtain ⟨j,hj⟩ := hout
    exact ⟨v j,hvs j,hj⟩
  have hboundary := gridEvenClamp_shell_boundary_of_bounds s hcell hsout
  have hvh (j) : gridPoint (gridEvenClamp (v j)) ∈
      convexHull ℝ (gridPoint '' (↑(s.image gridEvenClamp) : Set (Fin q→ Fin (L+1)))) :=
    subset_convexHull ℝ _ (Set.mem_image_of_mem gridPoint
      (Finset.mem_image.mpr ⟨v j,hvs j,rfl⟩ : gridEvenClamp (v j)∈s.image gridEvenClamp))
  have hunit (j) : ‖affineGridVertexDirection e (v j)‖=1 :=
    embeddedGridDirection_unit e (hN.trans_le hNL) (s.image gridEvenClamp) hboundary _ (hvh j)
  apply affineGridSection_shell_hull_zero_notMem x e t u w hw hout δ ε hδ hε1 hmesh hmin
    (affineGridVertexDirection e (v 0)) (hunit 0) hunit
  intro j
  exact (hclose L hNL s hcell hsout _ (hvh 0) _ (hvs j)).le

/-- Every actual bad product cell has a zero-free closed hull for a single
uniform grid, simultaneously for all independent color shifts. This includes
inner cells, mixed collar cells, all-outer cells, and their subfaces. -/
theorem exists_affineGridSection_zeroFree {m q p r d : ℕ} [NeZero p] [NeZero r]
    {F D : Type*} [Fintype F] [Fintype D]
    (x : Fin (m+q+1) → D → ℝ)
    (hbounded : ∀part,SuccessfulColoring (Fin (m+q+1)) (Fin r) (affineSimplexMap x) part→
      ColoringBlocksBounded (d+1) part)
    (hzero : ∀z : DeletedJoin (Fin (m+q+1)) (ZMod p ⊕ F),
      (∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap (Fin (m+q+1)) (ZMod p ⊕ F) D (affineSimplexMap x) z≠0)
    (labels : (ZMod p⊕F)≃Fin r)
    (e : (Fin q → ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D)) :
    ∃N:ℕ,0< N ∧ ∀L:ℕ,N≤ L → ∀t : Fin (m+q+1) → ZMod p,
      ∀s∈affineGridBadComplex (r:=r) (d:=d) (affineSimplexMap x) t m (L+4) q,
      (0 : EuclideanSpace ℝ ((ZMod p⊕F)×Option D))∉
        convexHull ℝ (affineGridSectionVertex (L:=L) x e t '' (s : Set _)) := by
  obtain ⟨N,hN,hNzero⟩ := exists_affineGridSection_shell_zeroFree x hzero e
  refine ⟨N,hN,?_⟩
  intro L hNL t s hs hz
  obtain ⟨u,hu,w,hw,θ,hθ⟩ := affineGridBadComplex_carrier_cases (affineSimplexMap x) t
    m (L+4) q (affineGridSectionVertex x e t) s hs 0 hz
  by_cases hin : ∀j,GridInnerVertex (gridCubeCoordinates (L+4) q (w j))
  · exact affineGridSection_inner_ne_zero_of_bad x hbounded labels e t u hw hin hu θ hθ
  · apply hNzero L hNL t u w hw (not_forall.mp hin)
    rw [←Set.image_univ]
    exact (affine_face_hull_iff _ _ _).mpr ⟨θ,by simp, hθ⟩

end AsymptoticSierksma
end
end PortAffineDiskGridSectionZeroFree

/-! ### AffineDiskGridSectionAction -/
section PortAffineDiskGridSectionAction
noncomputable section
open scoped Classical
namespace AsymptoticSierksma

@[simp] theorem affineGridOutputPosition_smul {L m q : ℕ} {C : Type*}
    [AddCommGroup C] (g : Multiplicative C)
    (v : affineGridCubeSlots L (Fin (m+1)×C) q) :
    affineGridOutputPosition (g • v)=affineGridOutputPosition v := by
  apply Fin.ext
  simp [affineGridOutputPosition]

/-- The score selection respects translation even when its chosen orbit is fixed. -/
theorem affineDiskSelectedColor_equivariant {I C F D : Type*}
    [Fintype C] [AddGroup C] [Fintype F] [Fintype D]
    (x : I→ D→ℝ) (i : I) (state : Option (affineEuclideanFixedSpace C F (Option D)))
    (a t : C) :
    affineDiskSelectedColor x i state (a+t)=
      affineDiskColorShift C F t (affineDiskSelectedColor x i state a) := by
  cases state with
  | none => rfl
  | some v => simpa only [affineDiskSelectedColor_boundary] using
      affineDiskBoundaryColor_equivariant x i v a t

/-- Relabeling the actual color has exactly the Euclidean representation action. -/
theorem affineSarkariaEuclideanVertex_relabel {I C D : Type*}
    [Fintype C] [Fintype D] (x : I→ D→ℝ) (i : I) (c : C) (e : Equiv.Perm C) :
    affineSarkariaEuclideanVertex x i (e c)=
      affineEuclideanRelabel e (affineSarkariaEuclideanVertex x i c) := by
  ext ⟨a,j⟩
  change affineAugmentedVertex x i j*((if a=e c then 1 else 0)-1/(Fintype.card C:ℝ))=
    affineAugmentedVertex x i j*((if e.symm a=c then 1 else 0)-1/(Fintype.card C:ℝ))
  congr 3
  exact propext ⟨fun h => by rw [h]; simp, fun h => by rw [←h]; simp⟩

/-- The globally defined concrete grid section is genuinely equivariant for
all independent output shifts; no simplex-specific choices enter this identity. -/
theorem affineGridSectionVertex_equivariant {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (m+q+1)→ D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1)→ ZMod p) (g : Multiplicative (ZMod p))
    (v : affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q) :
    affineGridSectionVertex x e t (g • v)=
      affineEuclideanRelabel (affineDiskColorShift (ZMod p) F g.toAdd)
        (affineGridSectionVertex x e t v) := by
  simp only [affineGridSectionVertex,gridCubeCoordinates_smul,
    affineGridOutputPosition_smul,gridCubeBase_smul]
  split
  · rw [show g.toAdd+(gridCubeBase (L+4) q v).2+t (affineGridOutputPosition v)=
        ((gridCubeBase (L+4) q v).2+t (affineGridOutputPosition v))+g.toAdd by abel]
    rw [affineDiskSelectedColor_equivariant,affineSarkariaEuclideanVertex_relabel]
  · rw [map_neg]
    congr 1
    exact ((affineEuclideanFixedSpace_iff _).mp
      (affineGridVertexDirection e (gridCubeCoordinates (L+4) q v)).property).2 g.toAdd |>.symm

end AsymptoticSierksma
end
end PortAffineDiskGridSectionAction

/-! ### AffineDiskColorTransport -/
section PortAffineDiskColorTransport
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

/-- Change the color names of an actual barycentric deleted-join point. -/
def reindexDeletedJoin {I C C' : Type*} [Fintype I] [Fintype C] [Fintype C']
    (e : C ≃ C') (z : DeletedJoin I C) : DeletedJoin I C' :=
  ⟨⟨fun ic=>z.val.val (ic.1,e.symm ic.2),by
    constructor
    · intro ic; exact z.val.property.1 _
    · rw [Fintype.sum_prod_type]
      calc
        _ = ∑i:I,∑c:C,z.val.val (i,c) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Equiv.sum_comp e.symm (fun c=>z.val.val (i,c))
        _ = 1 := by rw [←Fintype.sum_prod_type];exact z.val.property.2⟩,by
    intro i c d hcd
    exact z.property i (e.symm c) (e.symm d) (fun h=>hcd (e.symm.injective h))⟩

@[simp] theorem colorMass_reindexDeletedJoin {I C C' : Type*}
    [Fintype I] [Fintype C] [Fintype C'] (e : C ≃ C') (z : DeletedJoin I C) (c : C') :
    colorMass I C' (reindexDeletedJoin e z) c=colorMass I C z (e.symm c) := rfl

@[simp] theorem colorPoint_reindexDeletedJoin {I C C' : Type*}
    [Fintype I] [Fintype C] [Fintype C'] [Nonempty I]
    (e : C ≃ C') (z : DeletedJoin I C) (c : C') :
    colorPoint I C' (reindexDeletedJoin e z) c=colorPoint I C z (e.symm c) := by
  by_cases hc : colorMass I C z (e.symm c)=0
  · simp [colorPoint,hc]
  · apply Subtype.ext
    funext i
    apply mul_left_cancel₀ hc
    have h := colorMass_mul_colorPoint I C' (reindexDeletedJoin e z) c i
    rw [colorMass_reindexDeletedJoin] at h
    exact h.trans (colorMass_mul_colorPoint I C z (e.symm c) i).symm

theorem geometricTestMap_reindex {I C C' D : Type*}
    [Fintype I] [Fintype C] [Fintype C'] [Nonempty I]
    (f : RealSimplex I → D → ℝ) (e : C ≃ C') (z : DeletedJoin I C) :
    geometricTestMap I C' D f (reindexDeletedJoin e z)=
      fun c=>geometricTestMap I C D f z (e.symm c) := by
  have hv : deletedJoinTestValues I C' D f (reindexDeletedJoin e z)=
      fun c=>deletedJoinTestValues I C D f z (e.symm c) := by
    funext c j
    change colorMass I C' (reindexDeletedJoin e z) c *
      augmentedValue I D f (colorPoint I C' (reindexDeletedJoin e z) c) j=_
    rw [colorMass_reindexDeletedJoin,colorPoint_reindexDeletedJoin]
    rfl
  funext c j
  simp only [geometricTestMap,hv,centerValues]
  rw [Equiv.sum_comp e.symm (fun c=>deletedJoinTestValues I C D f z c j)]
  rw [Fintype.card_congr e]

/-- Proper-skeleton zero-freeness transports without changing original positions. -/
theorem affine_properSkeleton_zeroFree_colorEquiv {I C C' D : Type*}
    [Fintype I] [Fintype C] [Fintype C'] [Nonempty I]
    (x : I → D → ℝ) (e : C ≃ C')
    (hzero : ∀z : DeletedJoin I C',(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap I C' D (affineSimplexMap x) z≠0) :
    ∀z : DeletedJoin I C,(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap I C D (affineSimplexMap x) z≠0 := by
  intro z hz hmap
  apply hzero (reindexDeletedJoin e z)
  · obtain ⟨i,hi⟩ := hz
    exact ⟨i,fun c=>hi (e.symm c)⟩
  · rw [geometricTestMap_reindex,hmap]
    rfl

/-- The moving cyclic orbit plus the fixed colors are exactly r labeled colors. -/
def affineDiskColorEquivFin (p r : ℕ) [NeZero p] (hpr : p≤ r) :
    (ZMod p ⊕ Fin (r-p)) ≃ Fin r :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sum,ZMod.card,Fintype.card_fin];omega)

end AsymptoticSierksma
end
end PortAffineDiskColorTransport

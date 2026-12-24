import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskGrid
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineMixedNaturality
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.CharacterFourier
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.FiniteStarApproximation
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.SmallTargetCochains
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.UniformTupleCup
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.UniformTupleCupProduct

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

/-! ### RelativeCarrierDescent -/
section PortRelativeCarrierDescent
noncomputable section
namespace AsymptoticSierksma

/-- The actual cone homotopy preserves a side carrier when its map does so
on genuine source cells. Its own repeated-vertex outputs cause no additional
hypothesis: recursion only uses boundaries of the original genuine cells. -/
theorem carrierHomotopy_supported_on_complex {V : Type*} [Fintype V]
    (K : PreAbstractSimplicialComplex V)
    (A : ℕ→ OrderedListChain V→ₗ[ℤ]OrderedListChain V) (anchor : List V→ V)
    (hanchor : ∀l,l≠[]→ anchor l∈l) (B : Set V)
    (hA : ∀n z,z∈orderedComplexChains K n → z∈orderedListSupported V n B →
      A n z∈orderedListSupported V n B)
    (n : ℕ) (z : OrderedListChain V)
    (hzK : z∈orderedComplexChains K n) (hzB : z∈orderedListSupported V n B) :
    carrierHomotopy A anchor n z∈orderedListSupported V (n+1) B := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hz : z∈Finsupp.supported ℤ ℤ
        {l : List V | l.length=n+1 ∧ IsOrderedComplexWord K l ∧ ∀v∈l,v∈B} := by
      rw [Finsupp.mem_supported] at *
      intro l hl
      exact ⟨(hzK hl).1,(hzK hl).2,(hzB hl).2⟩
    apply orderedListMap_mem_of_supported (carrierHomotopy A anchor (n+1)) _ _ z hz
    intro l hl
    rw [carrierHomotopy_succ_single]
    have hne : l≠[] := by intro he;simp [he] at hl
    have hlK : Finsupp.single l (1:ℤ)∈orderedComplexChains K (n+1) :=
      Finsupp.single_mem_supported ℤ 1 ⟨hl.1,hl.2.1⟩
    have hlB : Finsupp.single l (1:ℤ)∈orderedListSupported V (n+1) B :=
      Finsupp.single_mem_supported ℤ 1 ⟨hl.1,hl.2.2⟩
    apply orderedListCone_length_supported _ (n+1) B (hl.2.2 _ (hanchor l hne))
    apply Submodule.sub_mem
    · exact Submodule.sub_mem _ (hA _ _ hlK hlB) hlB
    · apply ih
      · simpa only [orderedListBoundary_single,one_smul] using
          orderedComplexChains_boundary K n (Finsupp.single l 1) hlK
      · simpa only [orderedListBoundary_single,one_smul] using
          orderedListBoundary_supported n B (Finsupp.single l 1) hlB

/-- Relative descent keeps a primitive zero on each chosen boundary side.
All maps here are the explicit carrier-homotopy maps, not inverse-subdivision
axioms. The same theorem applies separately to each coordinate side. -/
theorem carrierDescendedPrimitive_zero_on_side {V W M : Type*} [Fintype V]
    [AddCommGroup M] [Module ℤ M]
    (K : PreAbstractSimplicialComplex V)
    (A : ℕ→ OrderedListChain V→ₗ[ℤ]OrderedListChain V) (anchor : List V→ V)
    (hanchor : ∀l,l≠[]→ anchor l∈l)
    (S : ℕ→ OrderedListChain V→ₗ[ℤ]OrderedListChain W)
    (B : Set V) (B' : Set W)
    (hA : ∀n z,z∈orderedComplexChains K n → z∈orderedListSupported V n B →
      A n z∈orderedListSupported V n B)
    (hS : ∀n z,z∈orderedComplexChains K n → z∈orderedListSupported V n B →
      S n z∈orderedListSupported W n B')
    (u : OrderedListChain V→ₗ[ℤ]M) (ψ : OrderedListChain W→ₗ[ℤ]M) (n : ℕ)
    (hu : ∀z,z∈orderedListSupported V (n+1) B → u z=0)
    (hψ : ∀z,z∈orderedListSupported W n B' →ψ z=0)
    (z : OrderedListChain V) (hzK : z∈orderedComplexChains K n)
    (hzB : z∈orderedListSupported V n B) :
    carrierDescendedPrimitive A anchor S u ψ n z=0 := by
  simp only [carrierDescendedPrimitive,LinearMap.sub_apply,LinearMap.comp_apply]
  rw [hψ _ (hS n z hzK hzB),hu _
    (carrierHomotopy_supported_on_complex K A anchor hanchor B hA n z hzK hzB),sub_self]

/-- A barycentric vertex lies on a side exactly when every vertex of its
actual carrier face lies on that side. -/
def barycentricSideCarrier {V : Type*} (K : PreAbstractSimplicialComplex V)
    (B : Set V) : Set (BarycentricVertex K) := {s | ∀v∈s.val,v∈B}

/-- Genuine signed subdivision preserves each individual side carrier;
no unsupported assumption about the fallback vertex is needed. -/
theorem cellBarycentricChainMap_side_supported {V : Type*} [Fintype V]
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (B : Set V) (n : ℕ) (z : OrderedListChain V)
    (hzK : z∈orderedComplexChains K n) (hzB : z∈orderedListSupported V n B) :
    cellBarycentricChainMap K fallback n z∈orderedListSupported (BarycentricVertex K) n
      (barycentricSideCarrier K B) := by
  classical
  have hz : z∈Finsupp.supported ℤ ℤ
      {l : List V | l.length=n ∧ IsOrderedComplexWord K l ∧ ∀v∈l,v∈B} := by
    rw [Finsupp.mem_supported] at *
    intro l hl
    exact ⟨(hzK hl).1,(hzK hl).2,(hzB hl).2⟩
  apply orderedListMap_mem_of_supported (cellBarycentricChainMap K fallback n) _ _ z hz
  intro l hl
  simp only [cellBarycentricChainMap,LinearMap.comp_apply,barycentricChainMap_single,one_smul]
  apply orderedListMap_mem_of_supported (orderedListChainMap (faceVertex K fallback))
    {w | IsBarycentricWord l.toFinset n w} _ _
    (barycentricChainWord_supported n l hl.1 hl.2.1.1)
  intro w hw
  rw [orderedListChainMap_single]
  apply Finsupp.single_mem_supported
  refine ⟨by simpa using hw.1,?_⟩
  intro s hs v hv
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  have htK : t∈K := by
    rcases hl.2.1.2 with he | hf
    · exfalso
      obtain ⟨x,hx⟩ := (hw.2.2 t ht).1
      have hx' := (hw.2.2 t ht).2 hx
      simpa [he] using hx'
    · exact barycentricWord_faces_valid K l.toFinset hf n w hw t ht
  rw [faceVertex_val K fallback t htK] at hv
  exact hl.2.2 v (List.mem_toFinset.mp ((hw.2.2 t ht).2 hv))

/-- Any actual carrier vertex selector maps a refined side back into the
same original side, hence supports the relative carrier-homotopy correction. -/
theorem cellBarycentricLastVertex_side_supported {V : Type*} [Fintype V]
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (L : BarycentricVertex K→ V) (hL : ∀s,L s∈s.val)
    (B : Set V) (n : ℕ) (z : OrderedListChain V)
    (hzK : z∈orderedComplexChains K n) (hzB : z∈orderedListSupported V n B) :
    orderedListChainMap L (cellBarycentricChainMap K fallback n z)∈orderedListSupported V n B := by
  apply orderedListMap_mem_of_supported (orderedListChainMap L)
    {w : List (BarycentricVertex K) | w.length=n ∧ ∀s∈w,s∈barycentricSideCarrier K B} _ _
    (cellBarycentricChainMap_side_supported K fallback B n z hzK hzB)
  intro w hw
  rw [orderedListChainMap_single]
  apply Finsupp.single_mem_supported
  refine ⟨by simpa using hw.1,?_⟩
  intro v hv
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
  exact hw.2 s hs (L s) (hL s)

/-- The actual one-step barycentric descent preserves zero on any original
side, using a carrier selector. Iterating this statement keeps all cube sides
relative simultaneously, without an assumed inverse to subdivision. -/
theorem cellBarycentricDescendedPrimitive_zero_on_side {V M : Type*}
    [Fintype V] [Inhabited V] [AddCommGroup M] [Module ℤ M]
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (L : BarycentricVertex K→ V) (hL : ∀s,L s∈s.val)
    (B : Set V) (u : OrderedListChain V→ₗ[ℤ]M)
    (ψ : OrderedListChain (BarycentricVertex K)→ₗ[ℤ]M) (n : ℕ)
    (hu : ∀z,z∈orderedListSupported V (n+1) B → u z=0)
    (hψ : ∀z,z∈orderedListSupported (BarycentricVertex K) n (barycentricSideCarrier K B) →ψ z=0)
    (z : OrderedListChain V) (hzK : z∈orderedComplexChains K n)
    (hzB : z∈orderedListSupported V n B) :
    carrierDescendedPrimitive
      (fun q=>(orderedListChainMap L).comp (cellBarycentricChainMap K fallback q))
      firstListAnchor (cellBarycentricChainMap K fallback) u ψ n z=0 := by
  exact carrierDescendedPrimitive_zero_on_side K
    (fun q=>(orderedListChainMap L).comp (cellBarycentricChainMap K fallback q))
    firstListAnchor firstListAnchor_mem (cellBarycentricChainMap K fallback) B (barycentricSideCarrier K B)
    (fun q w hwK hwB=>cellBarycentricLastVertex_side_supported K fallback L hL B q w hwK hwB)
    (fun q w hwK hwB=>cellBarycentricChainMap_side_supported K fallback B q w hwK hwB)
    u ψ n hu hψ z hzK hzB

end AsymptoticSierksma
end
end PortRelativeCarrierDescent

/-! ### IteratedRelativeCarrier -/
section PortIteratedRelativeCarrier
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- The same actual side tracked through every centroid subdivision. -/
def iteratedSideCarrier (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex) :
    (r : ℕ)→ Set (K.iterate r).geometry.Vertex
  | 0 => B
  | r+1 => barycentricSideCarrier (K.iterate r).geometry.complex (iteratedSideCarrier K B r)

/-- Actual iterated signed subdivision preserves every original side. -/
theorem iteratedCellBarycentricChainMap_side_supported
    (K : EquivariantGeometricComplex G E) (fallback : BarycentricVertex K.geometry.complex)
    (B : Set K.geometry.Vertex) (r n : ℕ) (z : OrderedListChain K.geometry.Vertex)
    (hzK : z∈orderedComplexChains K.geometry.complex n)
    (hzB : z∈orderedListSupported K.geometry.Vertex n B) :
    iteratedCellBarycentricChainMap K fallback n r z∈
      orderedListSupported (K.iterate r).geometry.Vertex n (iteratedSideCarrier K B r) := by
  induction r with
  | zero => exact hzB
  | succ r ih =>
    exact cellBarycentricChainMap_side_supported (K.iterate r).geometry.complex
      (iteratedCellFallback K fallback r) (iteratedSideCarrier K B r) n _
      (iteratedCellBarycentricChainMap_supported K fallback n r z hzK) ih

/-- Compose actual face-carrier vertex selectors back to the original vertices. -/
def iteratedCarrierSelector (K : EquivariantGeometricComplex G E)
    (L : (r : ℕ)→ BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex) :
    (r : ℕ)→(K.iterate r).geometry.Vertex→ K.geometry.Vertex
  | 0 => id
  | r+1 => fun v=>iteratedCarrierSelector K L r (L r v)

theorem iteratedCarrierSelector_side (K : EquivariantGeometricComplex G E)
    (L : (r : ℕ)→ BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex)
    (hL : ∀r s,L r s∈s.val) (B : Set K.geometry.Vertex) (r : ℕ)
    (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    iteratedCarrierSelector K L r v∈B := by
  induction r with
  | zero => exact hv
  | succ r ih => exact ih (L r v) (hv (L r v) (hL r v))

/-- The composite selector remains equivariant when each actual selector is. -/
theorem iteratedCarrierSelector_equivariant (K : EquivariantGeometricComplex G E)
    (L : (r : ℕ)→ BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex)
    (hL : ∀r (g:G) s,L r ((K.iterate (r+1)).vertexAction.smul g s)=g • L r s) (r : ℕ) (g:G)
    (v : (K.iterate r).geometry.Vertex) :
    iteratedCarrierSelector K L r (g • v)=g • iteratedCarrierSelector K L r v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    exact (congrArg (iteratedCarrierSelector K L r) (hL r g v)).trans (ih (L r v))

/-- Freeness supplies the carrier-preserving equivariant selectors at every
actual refinement stage, so their existence is not an extra geometric premise. -/
theorem exists_iteratedCarrierSelectors (K : EquivariantGeometricComplex G E)
    (hfree : ∀(g:G)(s:Finset K.geometry.Vertex),s∈K.geometry.complex → g • s=s → g=1) :
    ∃L : (r:ℕ)→ BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex,
      (∀r s,L r s∈s.val) ∧
      ∀r (g:G) s,L r ((K.iterate (r+1)).vertexAction.smul g s)=g • L r s := by
  choose L hLm hLe using fun r=>K.iterate_face_selector hfree r
  exact ⟨L,hLm,hLe⟩

/-- The whole actual subdivision/selector composite preserves each side,
even though the homotopy correcting it may use repeated vertices. -/
theorem iteratedLastVertex_side_supported
    (K : EquivariantGeometricComplex G E) (fallback : BarycentricVertex K.geometry.complex)
    (L : (r : ℕ)→ BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex)
    (hL : ∀r s,L r s∈s.val) (B : Set K.geometry.Vertex) (r n : ℕ)
    (z : OrderedListChain K.geometry.Vertex)
    (hzK : z∈orderedComplexChains K.geometry.complex n)
    (hzB : z∈orderedListSupported K.geometry.Vertex n B) :
    orderedListChainMap (iteratedCarrierSelector K L r)
      (iteratedCellBarycentricChainMap K fallback n r z)∈orderedListSupported K.geometry.Vertex n B := by
  apply orderedListMap_mem_of_supported (orderedListChainMap (iteratedCarrierSelector K L r))
    {w : List (K.iterate r).geometry.Vertex | w.length=n ∧ ∀s∈w,s∈iteratedSideCarrier K B r} _ _
    (iteratedCellBarycentricChainMap_side_supported K fallback B r n z hzK hzB)
  intro w hw
  rw [orderedListChainMap_single]
  apply Finsupp.single_mem_supported
  refine ⟨by simpa using hw.1,?_⟩
  intro v hv
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
  exact iteratedCarrierSelector_side K L hL B r s (hw.2 s hs)

/-- Actual signed descent through any number of centroid subdivisions retains
zero on every original side separately. -/
theorem iteratedCellDescendedPrimitive_zero_on_side {M : Type*}
    [AddCommGroup M] [Module ℤ M]
    (K : EquivariantGeometricComplex G E) [Inhabited K.geometry.Vertex]
    (fallback : BarycentricVertex K.geometry.complex)
    (L : (r : ℕ)→ BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex)
    (hL : ∀r s,L r s∈s.val) (B : Set K.geometry.Vertex)
    (r n : ℕ) (u : OrderedListChain K.geometry.Vertex→ₗ[ℤ]M)
    (ψ : OrderedListChain (K.iterate r).geometry.Vertex→ₗ[ℤ]M)
    (hu : ∀z,z∈orderedListSupported K.geometry.Vertex (n+1) B → u z=0)
    (hψ : ∀z,z∈orderedListSupported (K.iterate r).geometry.Vertex n
      (iteratedSideCarrier K B r) →ψ z=0)
    (z : OrderedListChain K.geometry.Vertex)
    (hzK : z∈orderedComplexChains K.geometry.complex n)
    (hzB : z∈orderedListSupported K.geometry.Vertex n B) :
    carrierDescendedPrimitive
      (fun q=>(orderedListChainMap (iteratedCarrierSelector K L r)).comp
        (iteratedCellBarycentricChainMap K fallback q r))
      firstListAnchor (fun q=>iteratedCellBarycentricChainMap K fallback q r) u ψ n z=0 := by
  exact carrierDescendedPrimitive_zero_on_side K.geometry.complex
    (fun q=>(orderedListChainMap (iteratedCarrierSelector K L r)).comp
      (iteratedCellBarycentricChainMap K fallback q r))
    firstListAnchor firstListAnchor_mem (fun q=>iteratedCellBarycentricChainMap K fallback q r)
    B (iteratedSideCarrier K B r)
    (fun q w hwK hwB=>iteratedLastVertex_side_supported K fallback L hL B r q w hwK hwB)
    (fun q w hwK hwB=>iteratedCellBarycentricChainMap_side_supported K fallback B r q w hwK hwB)
    u ψ n hu hψ z hzK hzB

end AsymptoticSierksma
end
end PortIteratedRelativeCarrier

/-! ### UniformCupCarrierDescent -/
section PortUniformCupCarrierDescent
/-! A single equivariant carrier homotopy descends an actual primitive of
an entire finite cup family from a common subdivision. -/


noncomputable section
namespace AsymptoticSierksma

/-- An invariant primitive after an actual augmented equivariant subdivision
descends to the original complex for any globally closed invariant list cochain. -/
theorem equivariant_listCochain_primitive_of_subdivision
    {G V W F : Type*} [Group G] [Field F] [Fintype V] [Inhabited V]
    [MulAction G V] [MulAction G W]
    (K : PreAbstractSimplicialComplex V)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀n z,orderedListBoundary W (T (n+1) z)=T n (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀(g : G) n z,z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀(g : G) w,L (g • w)=g • L w)
    (n : ℕ) (u : List V → F)
    (huclosed : (evalListCochain u).comp (orderedListBoundary V)=0)
    (huinv : ∀(g : G) l,u (l.map (g • ·))=u l)
    (P : List W → F) (hPinv : ∀(g : G) l,P (l.map (g • ·))=P l)
    (hprimitive : ∀z,z∈orderedComplexChains K (n+1) →
      evalListCochain u (orderedListChainMap L (T (n+1) z)) =
        evalListCochain P (orderedListBoundary W (T (n+1) z))) :
    ∃ Φ : OrderedListChain V →ₗ[ℤ] F,
      (∀(g : G) z,z∈orderedComplexChains K n →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      ∀z,z∈orderedComplexChains K (n+1) →
        evalListCochain u z=Φ (orderedListBoundary V z) := by
  let A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
    fun q => (orderedListChainMap L).comp (T q)
  have hA : ∀q z,orderedListBoundary V (A (q+1) z)=A q (orderedListBoundary V z) := by
    intro q z
    change orderedListBoundary V (orderedListChainMap L (T (q+1) z)) = _
    rw [←orderedListChainMap_boundary,hT]
    rfl
  have hAaug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1 := by simp [A,hTaug]
  have hAeq : ∀(g : G) q z,z∈orderedComplexChains K q →
      orderedListChainMap (g • ·) (A q z)=A q (orderedListChainMap (g • ·) z) := by
    intro g q z hz
    change orderedListChainMap (g • ·) (orderedListChainMap L (T q z)) = _
    rw [orderedListChainMap_intertwine L hL,hTeq g q z hz]
    rfl
  have hueq : ∀(g : G) z,evalListCochain u (orderedListChainMap (g • ·) z)=evalListCochain u z := by
    intro g z
    rw [evalListCochain_vertexMap]
    congr 2
    funext l
    exact huinv g l
  have hPeq : ∀(g : G) z,evalListCochain P (orderedListChainMap (g • ·) z)=evalListCochain P z := by
    intro g z
    rw [evalListCochain_vertexMap]
    congr 2
    funext l
    exact hPinv g l
  refine ⟨carrierDescendedPrimitive A firstListAnchor T (evalListCochain u) (evalListCochain P) n,?_,?_⟩
  · intro g z hz
    exact carrierDescendedPrimitive_invariant_on_complex K A T (evalListCochain u)
      (evalListCochain P) (g • ·) (g • ·) (hAeq g) (hTeq g) (hueq g) (hPeq g) n z hz
  · intro z hz
    exact carrierHomotopy_primitive_descent_on_complex K A firstListAnchor hA hAaug T hT n
      (evalListCochain u) (evalListCochain P)
      (fun y => LinearMap.congr_fun huclosed y) z hz (hprimitive z hz)

/-- Uniform tuple cup products commute with any map of the vertices. -/
theorem uniformTupleCup_vertexMap {F V W : Type*} [Field F]
    (e M : ℕ) (u : Fin M → TupleCochain F V (e+1)) (L : W → V)
    (c : Fin ((e+1)*M+1) → W) :
    uniformTupleCup e M (fun j t => u j (fun i => L (t i))) c =
      uniformTupleCup e M u (fun i => L (c i)) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [uniformTupleCup,ih]
    rfl

/-- This equality is on the whole list chain module, including repeated
vertices produced by last-vertex maps. -/
theorem uniformListCup_vertexMap {F V W : Type*} [Field F]
    (e M : ℕ) (u : Fin M → TupleCochain F V (e+1)) (L : W → V) (l : List W) :
    uniformListCup e M u (l.map L) =
      uniformListCup e M (fun j t => u j (fun i => L (t i))) l := by
  exact tupleListCochain_map _ _ _ L (fun c => (uniformTupleCup_vertexMap e M u L c).symm) l

/-- One carrier homotopy descends a relative primitive for an arbitrary
finite ordered cup family. Its factors are pulled back by the same actual
last-vertex map, so no extra naturality primitive is assumed. -/
theorem equivariant_uniformCup_primitive_of_subdivision
    {G V W F : Type*} [Group G] [Field F] [Fintype V] [Inhabited V]
    [MulAction G V] [MulAction G W]
    (K : PreAbstractSimplicialComplex V)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀q z,orderedListBoundary W (T (q+1) z)=T q (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀(g : G) q z,z∈orderedComplexChains K q →
      orderedListChainMap (g • ·) (T q z)=T q (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀(g : G) w,L (g • w)=g • L w)
    (e M : ℕ) (u : Fin M → TupleCochain F V (e+1))
    (huclosed : ∀j,tupleCoboundary F V (e+1) (u j)=0)
    (huinv : ∀j,TupleInvariant G (u j))
    (P : List W → F) (hPinv : ∀(g : G) l,P (l.map (g • ·))=P l)
    (hprimitive : ∀z,z∈orderedComplexChains K ((e+1)*M+1) →
      evalListCochain (uniformListCup e M (fun j t => u j (fun i => L (t i)))) (T ((e+1)*M+1) z) =
        evalListCochain P (orderedListBoundary W (T ((e+1)*M+1) z))) :
    ∃ Φ : OrderedListChain V →ₗ[ℤ] F,
      (∀(g : G) z,z∈orderedComplexChains K ((e+1)*M) →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      ∀z,z∈orderedComplexChains K ((e+1)*M+1) →
        evalListCochain (uniformListCup e M u) z=Φ (orderedListBoundary V z) := by
  refine equivariant_listCochain_primitive_of_subdivision K T hT hTaug hTeq L hL
    ((e+1)*M) (uniformListCup e M u) (uniformListCup_comp_boundary e M u huclosed) ?_ P hPinv ?_
  · intro g l
    exact tupleListCochain_map _ _ _ _ (uniformTupleCup_invariant e M u huinv g) l
  · intro z hz
    rw [evalListCochain_vertexMap]
    have he : (fun l => uniformListCup e M u (l.map L)) =
        uniformListCup e M (fun j t => u j (fun i => L (t i))) := by
      funext l
      exact uniformListCup_vertexMap e M u L l
    rw [he]
    exact hprimitive z hz

/-- Cellwise version: a primitive valid on genuine cells of the refinement
suffices, because the actual subdivision map has its proved cell support.
The output is an original invariant list primitive ready for support extension. -/
theorem equivariant_uniformCup_list_primitive_of_subdivision
    {G V W F : Type*} [Group G] [Field F] [Fintype V] [Inhabited V]
    [MulAction G V] [MulAction G W]
    (K : PreAbstractSimplicialComplex V) (K' : PreAbstractSimplicialComplex W)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀q z,orderedListBoundary W (T (q+1) z)=T q (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀(g : G) q z,z∈orderedComplexChains K q →
      orderedListChainMap (g • ·) (T q z)=T q (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀(g : G) w,L (g • w)=g • L w)
    (e M : ℕ) (u : Fin M → TupleCochain F V (e+1))
    (huclosed : ∀j,tupleCoboundary F V (e+1) (u j)=0)
    (huinv : ∀j,TupleInvariant G (u j))
    (hTmem : ∀z,z∈orderedComplexChains K ((e+1)*M+1) →
      T ((e+1)*M+1) z ∈ orderedComplexChains K' ((e+1)*M+1))
    (P : List W → F) (hPinv : ∀(g : G) l,P (l.map (g • ·))=P l)
    (hprimitive : ∀l,l.length=(e+1)*M+1 → IsOrderedComplexWord K' l →
      evalListCochain P (orderedListBoundaryWord l) =
        uniformListCup e M (fun j t => u j (fun i => L (t i))) l) :
    ∃ φ : List V → F,
      (∀(g : G) l,l.length=(e+1)*M → IsOrderedComplexWord K l →
        φ (l.map (g • ·))=φ l) ∧
      ∀l,l.length=(e+1)*M+1 → IsOrderedComplexWord K l →
        evalListCochain φ (orderedListBoundaryWord l)=uniformListCup e M u l := by
  obtain ⟨Φ,hΦinv,hΦ⟩ := equivariant_uniformCup_primitive_of_subdivision K T hT hTaug hTeq
    L hL e M u huclosed huinv P hPinv (by
      intro z hz
      apply listChainMaps_eq_of_supported
        (evalListCochain (uniformListCup e M (fun j t => u j (fun i => L (t i)))))
        ((evalListCochain P).comp (orderedListBoundary W))
        {l | l.length=(e+1)*M+1 ∧ IsOrderedComplexWord K' l}
        (T ((e+1)*M+1) z) (hTmem z hz)
      intro l hl
      simpa only [evalListCochain_single,one_smul,LinearMap.comp_apply,
        orderedListBoundary_single] using (hprimitive l hl.1 hl.2).symm)
  let φ : List V → F := fun l => Φ (Finsupp.single l 1)
  have hφ : evalListCochain φ=Φ := by
    ext l
    simp [φ,Finsupp.lsingle_apply]
  refine ⟨φ,?_,?_⟩
  · intro g l hl hK
    have hz : Finsupp.single l (1:ℤ) ∈ orderedComplexChains K ((e+1)*M) :=
      Finsupp.single_mem_supported ℤ 1 ⟨hl,hK⟩
    have h := hΦinv g (Finsupp.single l 1) hz
    simpa only [orderedListChainMap_single,φ] using h
  · intro l hl hK
    have hz : Finsupp.single l (1:ℤ) ∈ orderedComplexChains K ((e+1)*M+1) :=
      Finsupp.single_mem_supported ℤ 1 ⟨hl,hK⟩
    have h := hΦ (Finsupp.single l 1) hz
    rw [hφ]
    simpa only [evalListCochain_single,one_smul,orderedListBoundary_single] using h.symm

end AsymptoticSierksma
end
end PortUniformCupCarrierDescent

/-! ### IteratedRelativePrimitive -/
section PortIteratedRelativePrimitive
noncomputable section
namespace AsymptoticSierksma
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- The explicit primitive after actual iterated subdivision and carrier
homotopy is invariant, solves the original equation on genuine cells, and
stays zero separately on every prescribed original side. -/
theorem exists_iterated_relative_list_primitive {F Q : Type*} [Field F]
    (K : EquivariantGeometricComplex G E) [Inhabited K.geometry.Vertex]
    (fallback : BarycentricVertex K.geometry.complex)
    (L : (r:ℕ)→ BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex)
    (hLm : ∀r s,L r s∈s.val)
    (hLe : ∀r (g:G) s,L r ((K.iterate (r+1)).vertexAction.smul g s)=g • L r s)
    (r n:ℕ) (u:List K.geometry.Vertex→ F)
    (huclosed : (evalListCochain u).comp (orderedListBoundary K.geometry.Vertex)=0)
    (huinv : ∀(g:G) l,u (l.map (g • ·))=u l)
    (P:List (K.iterate r).geometry.Vertex→ F)
    (hPinv : ∀(g:G) l,P (l.map (g • ·))=P l)
    (hP : ∀l,l.length=n+1 → IsOrderedComplexWord (K.iterate r).geometry.complex l →
      evalListCochain P (orderedListBoundaryWord l)=u (l.map (iteratedCarrierSelector K L r)))
    (B:Q→ Set K.geometry.Vertex)
    (huB : ∀j l,(∀v∈l,v∈B j) → u l=0)
    (hPB : ∀j l,(∀v∈l,v∈iteratedSideCarrier K (B j) r) → P l=0) :
    ∃Φ:OrderedListChain K.geometry.Vertex→ₗ[ℤ]F,
      (∀(g:G) z,z∈orderedComplexChains K.geometry.complex n →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      (∀z,z∈orderedComplexChains K.geometry.complex (n+1) →
        evalListCochain u z=Φ (orderedListBoundary K.geometry.Vertex z)) ∧
      ∀j z,z∈orderedComplexChains K.geometry.complex n →
        z∈orderedListSupported K.geometry.Vertex n (B j) →Φ z=0 := by
  let T:=fun q=>iteratedCellBarycentricChainMap K fallback q r
  let l:=iteratedCarrierSelector K L r
  let A:=fun q=>(orderedListChainMap l).comp (T q)
  have hl : ∀(g:G) w,l (g • w)=g • l w := iteratedCarrierSelector_equivariant K L hLe r
  have hT : ∀q z,orderedListBoundary (K.iterate r).geometry.Vertex (T (q+1) z)=
      T q (orderedListBoundary K.geometry.Vertex z) := fun q z=>
    iteratedCellBarycentricChainMap_boundary K fallback q r z
  have hTeq : ∀(g:G) q z,z∈orderedComplexChains K.geometry.complex q →
      orderedListChainMap (g • ·) (T q z)=T q (orderedListChainMap (g • ·) z) :=
    fun g q z hz=>iteratedCellBarycentricChainMap_equivariant K fallback q r z hz g
  have hA : ∀q z,orderedListBoundary K.geometry.Vertex (A (q+1) z)=
      A q (orderedListBoundary K.geometry.Vertex z) := by
    intro q z
    change orderedListBoundary K.geometry.Vertex (orderedListChainMap l (T (q+1) z))=_
    rw [←orderedListChainMap_boundary,hT]
    rfl
  have hAaug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1 := by
    simp [A,T,iteratedCellBarycentricChainMap_empty]
  have hAeq : ∀(g:G) q z,z∈orderedComplexChains K.geometry.complex q →
      orderedListChainMap (g • ·) (A q z)=A q (orderedListChainMap (g • ·) z) := by
    intro g q z hz
    change orderedListChainMap (g • ·) (orderedListChainMap l (T q z))=_
    rw [orderedListChainMap_intertwine l hl,hTeq g q z hz]
    rfl
  have hueq : ∀(g:G) z,evalListCochain u (orderedListChainMap (g • ·) z)=evalListCochain u z := by
    intro g z
    rw [evalListCochain_vertexMap]
    congr 2
    funext w
    exact huinv g w
  have hPeq : ∀(g:G) z,evalListCochain P (orderedListChainMap (g • ·) z)=evalListCochain P z := by
    intro g z
    rw [evalListCochain_vertexMap]
    congr 2
    funext w
    exact hPinv g w
  refine ⟨carrierDescendedPrimitive A firstListAnchor T (evalListCochain u) (evalListCochain P) n,?_,?_,?_⟩
  · intro g z hz
    exact carrierDescendedPrimitive_invariant_on_complex K.geometry.complex A T
      (evalListCochain u) (evalListCochain P) (g • ·) (g • ·)
      (hAeq g) (hTeq g) (hueq g) (hPeq g) n z hz
  · intro z hz
    apply carrierHomotopy_primitive_descent_on_complex K.geometry.complex A firstListAnchor
      hA hAaug T hT n (evalListCochain u) (evalListCochain P)
      (fun y=>LinearMap.congr_fun huclosed y) z hz
    change evalListCochain u (orderedListChainMap l (T (n+1) z))=_
    rw [evalListCochain_vertexMap]
    apply listChainMaps_eq_of_supported (evalListCochain (fun w=>u (w.map l)))
      ((evalListCochain P).comp (orderedListBoundary (K.iterate r).geometry.Vertex))
      {w | w.length=n+1 ∧ IsOrderedComplexWord (K.iterate r).geometry.complex w}
      (T (n+1) z) (iteratedCellBarycentricChainMap_supported K fallback (n+1) r z hz)
    intro w hw
    simpa only [evalListCochain_single,one_smul,LinearMap.comp_apply,orderedListBoundary_single]
      using (hP w hw.1 hw.2).symm
  · intro j z hzK hzB
    apply iteratedCellDescendedPrimitive_zero_on_side K fallback L hLm (B j) r n
      (evalListCochain u) (evalListCochain P) _ _ z hzK hzB
    · intro y hy
      apply listChainMap_zero_of_supported _ {w | w.length=n+1 ∧ ∀v∈w,v∈B j} y hy
      intro w hw
      simp only [evalListCochain_single,one_smul]
      exact huB j w hw.2
    · intro y hy
      apply listChainMap_zero_of_supported _
        {w | w.length=n ∧ ∀v∈w,v∈iteratedSideCarrier K (B j) r} y hy
      intro w hw
      simp only [evalListCochain_single,one_smul]
      exact hPB j w hw.2

end AsymptoticSierksma
end
end PortIteratedRelativePrimitive

/-! ### AffineDiskMixedDescent -/
section PortAffineDiskMixedDescent
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {G E:Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- The actual moving/fixed chart construction descends through an arbitrary
genuine centroid refinement, retaining each literal cube side. All local
primitives, signed subdivision maps, and homotopy corrections are constructed. -/
theorem exists_affine_mixed_descended_primitive
    (a k n q:ℕ) [Fact (2*a+1).Prime] (ha:0<a)
    (F J:Type*) [Fintype F]
    (K:EquivariantGeometricComplex G E) [Inhabited K.geometry.Vertex]
    (fallback:BarycentricVertex K.geometry.complex)
    (hfree:∀(g:G) s,s∈K.geometry.complex → g • s=s → g=1)
    (r:ℕ)
    (C:Fin (n+1)→ PreAbstractSimplicialComplex (K.iterate r).geometry.Vertex)
    (hCsub:∀j s,s∈C j → s∈(K.iterate r).geometry.complex)
    (hC:∀j (g:G) s,s∈C j → g • s∈C j)
    (χ:Fin (n+1)→ G→ ZMod (2*a+1))
    (label:Fin (n+1)→ K.geometry.Vertex→ ZMod (2*a+1))
    (hlabel:∀j g v,label j (g • v)=label j v+χ j g)
    (sel:Fin (n+1)→(K.iterate r).geometry.Vertex→ ZMod (2*a+1))
    (hsel:∀j s,s∈C j → s.image (sel j)∈polygonComplex (2*a+1))
    (hseleq:∀j g v,sel j (g • v)=sel j v+χ j g)
    (index:Fin (q+1)→ J×F) (b:Fin (q+1)→ K.geometry.Vertex→ ZMod (2*a+1))
    (hb:∀(g:G) i v,b i (g • v)=b i v)
    (A:(K.iterate r).geometry.Vertex→ AffinePartialTarget (2*a+1) k F J)
    (shift:G→ Fin k→ ZMod (2*a+1))
    (hA:∀(g:G) v,A (g • v)=affinePartialTranslate (2*a+1) k F J (shift g) (A v))
    (hcover:∀s∈(K.iterate r).geometry.complex,
      (∃j,s∈C j) ∨ s∈affineFixedChartComplex a k F J q index
        (fun i v=>affineFixedTargetLabel a k F J (index i) (A v)))
    (B:Fin (q+1)×Bool→ Set K.geometry.Vertex)
    (hbB:∀j s v,v∈B (j,s) → b j v=affineFixedSignValue s)
    (hAB:∀j s v,v∈iteratedSideCarrier K (B (j,s)) r →
      ∃κ:ℝ,0<κ ∧ (A v).val (Sum.inr (index j).2) (index j).1=if s then -κ else κ) :
    ∃Φ:OrderedListChain K.geometry.Vertex→ₗ[ℤ]ZMod (2*a+1),
      (∀(g:G) z,z∈orderedComplexChains K.geometry.complex ((2*n+2)+(q+1)) →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      (∀z,z∈orderedComplexChains K.geometry.complex ((2*n+2)+(q+1)+1) →
        evalListCochain (affineMixedListReference (2*a+1) n q label b) z=
          Φ (orderedListBoundary K.geometry.Vertex z)) ∧
      ∀j s z,z∈orderedComplexChains K.geometry.complex ((2*n+2)+(q+1)) →
        z∈orderedListSupported K.geometry.Vertex ((2*n+2)+(q+1)) (B (j,s)) →Φ z=0 := by
  classical
  obtain ⟨L,hLm,hLe⟩:=exists_iteratedCarrierSelectors K hfree
  let l:=iteratedCarrierSelector K L r
  have hl:∀(g:G) v,l (g • v)=g • l v:=iteratedCarrierSelector_equivariant K L hLe r
  have hne:=((K.iterate r).geometry.complex.isRelLowerSet_faces
    (iteratedCellFallback K fallback r).property).1
  letI:Nonempty (K.iterate r).geometry.Vertex:=⟨hne.choose⟩
  have hCfree:∀j (g:G) s,s∈C j → g • s=s → g=1:=fun j g s hs he=>
    K.iterate_face_free hfree r g s (hCsub j s hs) he
  have hlabel':∀j g v,label j (l (g • v))=label j (l v)+χ j g:=by
    intro j g v
    rw [hl,hlabel]
  have hb':∀(g:G) i v,b i (l (g • v))=b i (l v):=by
    intro g i v
    rw [hl,hb]
  obtain ⟨P,hPi,hP,hPB⟩:=exists_affine_mixed_chart_primitive a k n q ha F J C hC hCfree
    χ (fun j v=>label j (l v)) sel hlabel' hsel hseleq index
    (fun i v=>b i (l v)) A shift hb' hA
  obtain ⟨Φ,hΦi,hΦ,hΦB⟩:=exists_iterated_relative_list_primitive K fallback L hLm hLe r
    ((2*n+2)+(q+1)) (affineMixedListReference (2*a+1) n q label b)
    (affineMixedListReference_comp_boundary (2*a+1) n q label b)
    (affineMixedListReference_invariant (2*a+1) n q χ label b hlabel hb)
    P hPi (by
      intro w hw hcell
      rw [affineMixedListReference_map]
      apply hP w (by omega) hcell.1
      rcases hcell.2 with he | hface
      · have hn:=hw
        simp [he] at hn
      · exact hcover _ (by convert hface using 1 <;> ext v <;> simp))
    B (by
      rintro ⟨j,s⟩ w hw
      apply tupleListCochain_zero_on_set _ (B (j,s)) _ w hw
      intro c hc
      change _ * affineCoordinateCup (q+1) b (tupleSegment c (2*n+2) (q+1) (by omega))=0
      apply mul_eq_zero.mpr
      right
      exact affineCoordinateCup_zero_on_face q b j (B (j,s)) (affineFixedSignValue s)
        (hbB j s) (tupleSegment c (2*n+2) (q+1) (by omega)) (fun i=>hc _)) (by
      rintro ⟨j,s⟩ w hw
      apply hPB j (iteratedSideCarrier K (B (j,s)) r) s _ (hAB j s) w hw
      intro v hv
      exact hbB j s (l v) (iteratedCarrierSelector_side K L hLm (B (j,s)) r v hv))
  exact ⟨Φ,hΦi,hΦ,fun j s=>hΦB (j,s)⟩

end AsymptoticSierksma
end
end PortAffineDiskMixedDescent

/-! ### AffineDiskIntervalOrientation -/
section PortAffineDiskIntervalOrientation
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The j-th actual staircase simplex of a simplex times [0,1]. -/
def affineIntervalPrismVertex {V : Type*} {m : ℕ} (x : Fin (m+1)→ V)
    (j : Fin (m+1)) (t : Fin (m+2)) : V×Fin 2 :=
  if h : t.val≤j.val then (x ⟨t.val,by omega⟩,0)
  else (x ⟨t.val-1,by omega⟩,1)

/-- Cup with the coboundary of the literal interval coordinate. -/
def affineIntervalSuspension {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) : TupleCochain F (V×Fin 2) (m+1) :=
  fun v => u (fun i => (v i.castSucc).1) *
    ((v (Fin.last (m+1))).2.val-(v (Fin.last m).castSucc).2.val : F)

/-- The signed actual staircase chain of a simplex times the oriented unit interval. -/
def affineIntervalPrismChain {V : Type*} {m : ℕ} (x : Fin (m+1)→ V) :
    OrderedListChain (V×Fin 2) :=
  ∑j : Fin (m+1),(-1:ℤ)^(m-j.val) •
    Finsupp.single (List.ofFn (affineIntervalPrismVertex x j)) 1

theorem affineIntervalSuspension_simplex {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) (x : Fin (m+1)→ V) (j : Fin (m+1)) :
    affineIntervalSuspension u (affineIntervalPrismVertex x j)=
      if j=Fin.last m then u x else 0 := by
  classical
  by_cases h : j=Fin.last m
  · subst j
    have he : (fun i : Fin (m+1) => (affineIntervalPrismVertex x (Fin.last m) i.castSucc).1)=x := by
      funext i
      simp [affineIntervalPrismVertex,show i.val≤ m by omega]
    unfold affineIntervalSuspension
    rw [he]
    simp [affineIntervalPrismVertex]
  · have hj : j.val < m := by
      have hn : j.val≠m := by intro he;apply h;exact Fin.ext he
      omega
    simp [affineIntervalSuspension,affineIntervalPrismVertex,h,
      show ¬m≤j.val by omega,show ¬m+1≤j.val by omega]

/-- An exact suspension/slant identity: integrating the coordinate-coboundary
cup over the actual signed interval product recovers the original cochain. -/
theorem affineIntervalPrismChain_suspension {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) (x : Fin (m+1)→ V) :
    evalListCochain (tupleListCochain (m+2) (affineIntervalSuspension u))
      (affineIntervalPrismChain x)=u x := by
  classical
  simp only [affineIntervalPrismChain,map_sum,map_smul,evalListCochain_single,
    one_smul,tupleListCochain_ofFn,affineIntervalSuspension_simplex]
  simp

end AsymptoticSierksma
end
end PortAffineDiskIntervalOrientation

/-! ### AffineDiskPrismBoundary -/
section PortAffineDiskPrismBoundary
noncomputable section
namespace AsymptoticSierksma

def affineIntervalEnd {V : Type*} (a : Fin 2) (x : V) : V × Fin 2 := (x,a)

/-- The chain-homotopy orientation of the interval prism, with sign (−1)^j
when the vertical edge follows j horizontal edges. -/
def affinePrismWord {V : Type*} : List V → OrderedListChain (V × Fin 2)
  | [] => 0
  | v :: l => orderedListCone (v,0)
      (Finsupp.single ((v::l).map (affineIntervalEnd 1)) 1 - affinePrismWord l)

def affinePrismOperator (V : Type*) : OrderedListChain V →ₗ[ℤ] OrderedListChain (V × Fin 2) :=
  Finsupp.linearCombination ℤ affinePrismWord

@[simp] theorem affinePrismOperator_single {V : Type*} (l : List V) (a : ℤ) :
    affinePrismOperator V (Finsupp.single l a) = a • affinePrismWord l := by
  simp [affinePrismOperator]

theorem affinePrismOperator_cone {V : Type*} (v : V) (c : OrderedListChain V) :
    affinePrismOperator V (orderedListCone v c) = orderedListCone (v,0)
      (orderedListCone (v,1) (orderedListChainMap (affineIntervalEnd 1) c) -
        affinePrismOperator V c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,map_sub]; abel
  | single l a =>
    simp only [orderedListCone_single,affinePrismOperator_single,affinePrismWord,List.map_cons,
      smul_sub,←map_smul,orderedListChainMap_single,affineIntervalEnd,Finsupp.smul_single,
      smul_eq_mul,mul_one]

theorem affinePrismWord_boundary {V : Type*} (l : List V) :
    orderedListBoundary _ (affinePrismWord l) + affinePrismOperator V (orderedListBoundaryWord l) =
      Finsupp.single (l.map (affineIntervalEnd 1)) 1 - Finsupp.single (l.map (affineIntervalEnd 0)) 1 := by
  induction l with
  | nil => simp [affinePrismWord,orderedListBoundaryWord]
  | cons v l ih =>
    have hi := eq_sub_of_add_eq ih
    rw [affinePrismWord,orderedListBoundary_cone,orderedListBoundaryWord]
    simp only [map_sub,affinePrismOperator_cone,affinePrismOperator_single,one_smul]
    simp only [map_sub,orderedListBoundary_single,one_smul,List.map_cons,
      orderedListBoundaryWord,hi,← orderedListChainMap_boundaryWord,orderedListCone_single,
      affineIntervalEnd]
    abel

/-- The side boundary and the two end faces occur with their actual signs. -/
theorem affineInterval_prism_boundary {V : Type*} (c : OrderedListChain V) :
    orderedListBoundary _ (affinePrismOperator V c) + affinePrismOperator V (orderedListBoundary V c) =
      orderedListChainMap (affineIntervalEnd 1) c - orderedListChainMap (affineIntervalEnd 0) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,eq_sub_of_add_eq hx,eq_sub_of_add_eq hy]; abel
  | single l a =>
    simpa only [affinePrismOperator_single,map_smul,orderedListBoundary_single,
      orderedListChainMap_single,smul_add,smul_sub,Finsupp.smul_single,smul_eq_mul,mul_one] using
      congrArg (a • ·) (affinePrismWord_boundary l)

/-- If a cochain vanishes on both ends, integration of its coboundary along
the prism equals the negative coboundary of its prism integral. -/
theorem affineInterval_relative_slant {V M : Type*} [AddCommGroup M]
    (P : OrderedListChain (V × Fin 2) →ₗ[ℤ] M) (c : OrderedListChain V)
    (h₀ : P (orderedListChainMap (affineIntervalEnd 0) c)=0)
    (h₁ : P (orderedListChainMap (affineIntervalEnd 1) c)=0) :
    P (orderedListBoundary _ (affinePrismOperator V c)) =
      -P (affinePrismOperator V (orderedListBoundary V c)) := by
  have h := congrArg P (affineInterval_prism_boundary c)
  simpa only [map_add,map_sub,h₀,h₁,sub_self,add_eq_zero_iff_eq_neg] using h


private theorem intervalPrism_zero_list {V : Type*} {m : ℕ} (x : Fin (m+1) → V) :
    List.ofFn (affineIntervalPrismVertex x 0) =
      (x 0, 0) :: (List.ofFn x).map (affineIntervalEnd 1) := by
  rw [List.ofFn_succ, List.map_ofFn]
  congr 1

private theorem intervalPrism_succ_list {V : Type*} {m : ℕ} (x : Fin (m+2) → V)
    (j : Fin (m+1)) :
    List.ofFn (affineIntervalPrismVertex x j.succ) =
      (x 0,0) :: List.ofFn (affineIntervalPrismVertex (fun i => x i.succ) j) := by
  rw [List.ofFn_succ]
  congr 1
  · simp [affineIntervalPrismVertex]

/-- Explicit identification with the signed staircase simplices.
The sign convention here is the interval-first chain homotopy convention. -/
theorem affinePrismWord_eq_staircase {V : Type*} {m : ℕ} (x : Fin (m+1) → V) :
    affinePrismWord (List.ofFn x) =
      ∑ j : Fin (m+1), (-1:ℤ)^j.val • Finsupp.single (List.ofFn (affineIntervalPrismVertex x j)) 1 := by
  induction m with
  | zero => simp [Fin.sum_univ_one,intervalPrism_zero_list,List.ofFn_succ,affinePrismWord,affineIntervalEnd,affineIntervalPrismVertex]
  | succ m ih =>
    rw [Fin.sum_univ_succ,intervalPrism_zero_list]
    rw [List.ofFn_succ (f:=x),affinePrismWord, ih, map_sub, map_sum]
    simp only [List.map_cons,Fin.val_zero,pow_zero,one_smul,orderedListCone_single,
      map_smul,intervalPrism_succ_list,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,
      Finset.sum_neg_distrib,sub_eq_add_neg,affineIntervalEnd]

/-- Convert chain-homotopy signs to the oriented product convention. -/
theorem affinePrismWord_eq_signed_interval {V : Type*} {m : ℕ} (x : Fin (m+1) → V) :
    affinePrismWord (List.ofFn x) = (-1:ℤ)^m • affineIntervalPrismChain x := by
  rw [affinePrismWord_eq_staircase, affineIntervalPrismChain,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  have hj : j.val ≤ m := by omega
  have hs : (-1:ℤ)^m * (-1:ℤ)^(m-j.val) = (-1:ℤ)^j.val := by
    rw [←pow_add,show m+(m-j.val)=j.val+2*(m-j.val) from by omega,pow_add,pow_mul]
    norm_num
  rw [hs]

end AsymptoticSierksma
end
end PortAffineDiskPrismBoundary

/-! ### AffineDiskCubeSlant -/
section PortAffineDiskCubeSlant
noncomputable section
namespace AsymptoticSierksma

theorem affinePrismWord_natural {V W : Type*} (f : V → W) (l : List V) :
    orderedListChainMap (Prod.map f id) (affinePrismWord l) = affinePrismWord (l.map f) := by
  induction l with
  | nil => simp [affinePrismWord]
  | cons v l ih =>
    simp only [affinePrismWord, List.map_cons, orderedListChainMap_cone, map_sub,
      orderedListChainMap_single, ih, List.map_map, Prod.map_apply, id_eq]
    rfl

theorem affinePrismOperator_natural {V W : Type*} (f : V → W) (c : OrderedListChain V) :
    orderedListChainMap (Prod.map f id) (affinePrismOperator V c) =
      affinePrismOperator W (orderedListChainMap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l a => simp [affinePrismWord_natural]

/-- Vertex set of an iterated product of oriented intervals over V. -/
abbrev affineCubeSlots (V : Type*) : ℕ → Type _
  | 0 => V
  | q+1 => affineCubeSlots V q × Fin 2

/-- The actual 2(q+1) coordinate face insertions. -/
inductive AffineCubeSide (V : Type*) : (q : ℕ) →
    (affineCubeSlots V q → affineCubeSlots V (q+1)) → Prop
  | endpoint (q : ℕ) (a : Fin 2) : AffineCubeSide V q (affineIntervalEnd a)
  | lift {q : ℕ} (f : affineCubeSlots V q → affineCubeSlots V (q+1)) :
      AffineCubeSide V q f → AffineCubeSide V (q+1) (Prod.map f id)

def affineCubePrism {V : Type*} : (q : ℕ) →
    OrderedListChain V →ₗ[ℤ] OrderedListChain (affineCubeSlots V q)
  | 0 => LinearMap.id
  | q+1 => (affinePrismOperator _).comp (affineCubePrism q)

/-- A relative cochain vanishes on each coordinate face separately. -/
def AffineCubeRelative {V M : Type*} [AddCommGroup M] : (q : ℕ) →
    (OrderedListChain (affineCubeSlots V q) →ₗ[ℤ] M) → Prop
  | 0,_ => True
  | q+1,P => ∀ f, AffineCubeSide V q f → ∀ c, P (orderedListChainMap f c) = 0

theorem affineCubeRelative_integrate {V M : Type*} [AddCommGroup M] (q : ℕ)
    (P : OrderedListChain (affineCubeSlots V (q+1)) →ₗ[ℤ] M)
    (hP : AffineCubeRelative (V:=V) (q+1) P) :
    AffineCubeRelative (V:=V) q (P.comp (affinePrismOperator _)) := by
  cases q with
  | zero => trivial
  | succ q =>
    intro f hf c
    change P (affinePrismOperator _ (orderedListChainMap f c)) = 0
    rw [←affinePrismOperator_natural]
    exact hP _ (.lift f hf) _

/-- Exact relative Stokes formula on the full iterated prism.
The boundary condition is solely vanishing on the actual cubical faces. -/
theorem affineCube_relative_slant {V M : Type*} [AddCommGroup M] (q : ℕ)
    (P : OrderedListChain (affineCubeSlots V q) →ₗ[ℤ] M) (hP : AffineCubeRelative (V:=V) q P)
    (c : OrderedListChain V) :
    P (orderedListBoundary _ (affineCubePrism q c)) =
      (-1:ℤ)^q • P (affineCubePrism q (orderedListBoundary V c)) := by
  induction q with
  | zero => simp [affineCubePrism]
  | succ q ih =>
    change P (orderedListBoundary _ (affinePrismOperator _ (affineCubePrism q c))) = _
    rw [affineInterval_relative_slant P _ (hP _ (.endpoint q 0) _) (hP _ (.endpoint q 1) _)]
    have h := ih (P.comp (affinePrismOperator _)) (affineCubeRelative_integrate q P hP)
    simp only [LinearMap.comp_apply] at h
    rw [h]
    simp [affineCubePrism,pow_succ]
end AsymptoticSierksma
end
end PortAffineDiskCubeSlant

/-! ### AffineDiskSlantPrimitive -/
section PortAffineDiskSlantPrimitive
noncomputable section
namespace AsymptoticSierksma

abbrev homogeneousListChains (V : Type*) (m : ℕ) :=
  Finsupp.supported ℤ ℤ {l : List V | l.length=m+1}

theorem affinePrismOperator_homogeneous {V : Type*} {m : ℕ} {c : OrderedListChain V}
    (hc : c∈homogeneousListChains V m) :
    affinePrismOperator V c ∈ homogeneousListChains (V × Fin 2) (m+1) := by
  apply orderedListMap_mem_of_supported _ _ _ c hc
  intro l hl
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  rw [affinePrismOperator_single,one_smul,affinePrismWord_eq_staircase]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact Finsupp.single_mem_supported ℤ _ (List.length_ofFn)

theorem affineCubePrism_homogeneous {V : Type*} {m : ℕ} (q : ℕ) {c : OrderedListChain V}
    (hc : c ∈ homogeneousListChains V m) :
    affineCubePrism q c ∈ homogeneousListChains (affineCubeSlots V q) (m+q) := by
  induction q with
  | zero => exact hc
  | succ q ih => exact affinePrismOperator_homogeneous ih

theorem affinePrism_integrate_suspension {V F : Type*} [Field F] (m : ℕ)
    (u : TupleCochain F V m) (c : OrderedListChain V) (hc : c∈homogeneousListChains V m) :
    evalListCochain (tupleListCochain (m+2) (affineIntervalSuspension u))
      (affinePrismOperator V c) =
        (-1:ℤ)^m • evalListCochain (tupleListCochain (m+1) u) c := by
  apply listChainMaps_eq_of_supported
    ((evalListCochain (tupleListCochain (m+2) (affineIntervalSuspension u))).comp (affinePrismOperator V))
    ((-1:ℤ)^m • evalListCochain (tupleListCochain (m+1) u)) _ c hc
  intro l hl
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,affinePrismOperator_single,one_smul,
    affinePrismWord_eq_signed_interval,map_smul,affineIntervalPrismChain_suspension,
    evalListCochain_single,tupleListCochain_ofFn]

def affineCubeSuspension {V F : Type*} [Field F] {m : ℕ} (u : TupleCochain F V m) :
    (q : ℕ) → TupleCochain F (affineCubeSlots V q) (m+q)
  | 0 => u
  | q+1 => affineIntervalSuspension (affineCubeSuspension u q)

def affineCubeOrientationSign (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | q+1 => (-1:ℤ)^(m+q) * affineCubeOrientationSign m q

theorem affineCubeOrientationSign_sq (m q : ℕ) : (affineCubeOrientationSign m q)^2=1 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [affineCubeOrientationSign,mul_pow,ih,←pow_mul,Nat.mul_comm,pow_mul]; norm_num

/-- Pairing with the relative cubical orientation is multiplication by a
proved unit, on every chain in the indicated degree. -/
theorem affineCube_integrate_suspension {V F : Type*} [Field F] (m q : ℕ)
    (u : TupleCochain F V m) (c : OrderedListChain V) (hc : c∈homogeneousListChains V m) :
    evalListCochain (tupleListCochain (m+q+1) (affineCubeSuspension u q)) (affineCubePrism q c) =
      affineCubeOrientationSign m q • evalListCochain (tupleListCochain (m+1) u) c := by
  induction q with
  | zero => simp [affineCubePrism,affineCubeSuspension,affineCubeOrientationSign]
  | succ q ih =>
    change evalListCochain (tupleListCochain _ (affineIntervalSuspension (affineCubeSuspension u q)))
      (affinePrismOperator _ (affineCubePrism q c)) = _
    rw [affinePrism_integrate_suspension _ _ _ (affineCubePrism_homogeneous q hc),ih,
      affineCubeOrientationSign,mul_smul]

/-- Integrating an actual relative primitive on the product yields a primitive
on the base, with the cubical unit and the boundary sign made explicit. -/
theorem affineCube_descend_relative_primitive {V F : Type*} [Field F] (m q : ℕ)
    (u : TupleCochain F V m) (P : OrderedListChain (affineCubeSlots V q) →ₗ[ℤ] F)
    (hside : AffineCubeRelative q P) (c : OrderedListChain V) (hc : c∈homogeneousListChains V m)
    (hexact : evalListCochain (tupleListCochain (m+q+1) (affineCubeSuspension u q))
      (affineCubePrism q c) = P (orderedListBoundary _ (affineCubePrism q c))) :
    evalListCochain (tupleListCochain (m+1) u) c =
      (affineCubeOrientationSign m q * (-1:ℤ)^q) • P (affineCubePrism q (orderedListBoundary V c)) := by
  rw [affineCube_integrate_suspension _ _ _ _ hc, affineCube_relative_slant q P hside] at hexact
  rw [mul_smul,←hexact,←mul_smul,←sq,affineCubeOrientationSign_sq,one_smul]
end AsymptoticSierksma
end
end PortAffineDiskSlantPrimitive

/-! ### AffineDiskGridSlant -/
section PortAffineDiskGridSlant
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

def gridEdgeSign {L : ℕ} (i : Fin L) : ℤ := if i.val % 2=0 then 1 else -1

def gridEdgeMap {L : ℕ} (i : Fin L) (b : Fin 2) : Fin (L+1) :=
  if b=0 then gridEvenEndpoint i else gridOddEndpoint i

theorem gridEdge_telescope {M : Type*} [AddCommGroup M] {L : ℕ} (u : Fin (L+1) → M) :
    ∑ i : Fin L, gridEdgeSign i • (u (gridOddEndpoint i) - u (gridEvenEndpoint i)) =
      u (Fin.last L) - u 0 := by
  have h (i : Fin L) : gridEdgeSign i • (u (gridOddEndpoint i) - u (gridEvenEndpoint i)) =
      u i.succ - u i.castSucc := by
    by_cases hi : i.val % 2=0 <;> simp [gridEdgeSign,gridOddEndpoint,gridEvenEndpoint,hi,Fin.succ,Fin.castSucc] <;> rfl
  simp_rw [h]
  clear h
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    have h' := ih (fun i => u i.castSucc)
    simp only [Fin.succ_castSucc] at *
    rw [h']
    change u _ - u (0:Fin (L+2)) + (u (Fin.last (L+1)) - u _) = _
    abel

theorem affineListMap_twice {V W T : Type*} (f : V → W) (g : W → T) (c : OrderedListChain V) :
    orderedListChainMap g (orderedListChainMap f c) = orderedListChainMap (g ∘ f) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l a => simp [List.map_map]

def gridEnd {V : Type*} {L : ℕ} (i : Fin (L+1)) (v : V) := (v,i)

def affineGridIntervalPrism (L : ℕ) (V : Type*) :
    OrderedListChain V →ₗ[ℤ] OrderedListChain (V × Fin (L+1)) :=
  ∑ i : Fin L, gridEdgeSign i • (orderedListChainMap (Prod.map id (gridEdgeMap i))).comp (affinePrismOperator V)

@[simp] theorem affineGridIntervalPrism_apply {L : ℕ} {V : Type*} (c : OrderedListChain V) :
    affineGridIntervalPrism L V c = ∑ i : Fin L, gridEdgeSign i •
      orderedListChainMap (Prod.map id (gridEdgeMap i)) (affinePrismOperator V c) := by
  simp [affineGridIntervalPrism,LinearMap.sum_apply]

theorem affineGridIntervalPrism_boundary {V : Type*} (L : ℕ) (c : OrderedListChain V) :
    orderedListBoundary _ (affineGridIntervalPrism L V c) +
      affineGridIntervalPrism L V (orderedListBoundary _ c) =
    orderedListChainMap (gridEnd (Fin.last L)) c - orderedListChainMap (gridEnd (0:Fin (L+1))) c := by
  simp only [affineGridIntervalPrism_apply,map_sum,map_smul,←Finset.sum_add_distrib,←smul_add,
    ←orderedListChainMap_boundary,←map_add,affineInterval_prism_boundary,map_sub,affineListMap_twice]
  have he (i : Fin L) (b : Fin 2) : (Prod.map id (gridEdgeMap i)) ∘ (affineIntervalEnd b : V → _) =
      gridEnd (gridEdgeMap i b) := rfl
  simp only [he,gridEdgeMap,one_ne_zero,ite_false,ite_true]
  exact gridEdge_telescope (fun i : Fin (L+1) => orderedListChainMap (gridEnd i) c)

theorem affineGridIntervalPrism_natural {V W : Type*} (L : ℕ) (f : V → W) (c : OrderedListChain V) :
    orderedListChainMap (Prod.map f id) (affineGridIntervalPrism L V c) =
      affineGridIntervalPrism L W (orderedListChainMap f c) := by
  simp only [affineGridIntervalPrism_apply,map_sum,map_smul,←affinePrismOperator_natural,
    affineListMap_twice]
  rfl
end AsymptoticSierksma
end
end PortAffineDiskGridSlant

/-! ### AffineDiskGridSuspension -/
section PortAffineDiskGridSuspension
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Cup with the coboundary of a function on the actual interval vertices. -/
def affineGridSuspension {V F : Type*} [Field F] {L m : ℕ}
    (b : Fin (L+1) → F) (u : TupleCochain F V m) : TupleCochain F (V × Fin (L+1)) (m+1) :=
  fun v => u (fun i => (v i.castSucc).1) *
    (b (v (Fin.last (m+1))).2 - b (v (Fin.last m).castSucc).2)

theorem affineGridSuspension_simplex {F V : Type*} [Field F] {L m : ℕ} (b : Fin (L+1) → F)
    (u : TupleCochain F V m) (x : Fin (m+1) → V) (i : Fin L) (j : Fin (m+1)) :
    affineGridSuspension b u (Prod.map id (gridEdgeMap i) ∘ affineIntervalPrismVertex x j) =
      if j=Fin.last m then u x * (b (gridOddEndpoint i) - b (gridEvenEndpoint i)) else 0 := by
  classical
  by_cases h : j=Fin.last m
  · subst j
    have he : (fun t : Fin (m+1) => (affineIntervalPrismVertex x (Fin.last m) t.castSucc).1)=x := by
      funext t
      simp [affineIntervalPrismVertex,show t.val≤ m by omega]
    unfold affineGridSuspension
    change u (fun t => (affineIntervalPrismVertex x (Fin.last m) t.castSucc).1) * _ = _
    rw [he]
    simp [affineIntervalPrismVertex,gridEdgeMap]
  · have hj : j.val < m := by
      have hn : j.val≠m := fun he => h (Fin.ext he)
      omega
    simp [affineGridSuspension,affineIntervalPrismVertex,h,show ¬m≤j.val by omega,
      show ¬m+1≤j.val by omega]

theorem affineGridInterval_integrate_suspension {V F : Type*} [Field F] {L : ℕ} (m : ℕ)
    (b : Fin (L+1) → F) (hb : b (Fin.last L) - b 0 = 1)
    (u : TupleCochain F V m) (c : OrderedListChain V) (hc : c∈homogeneousListChains V m) :
    evalListCochain (tupleListCochain (m+2) (affineGridSuspension b u)) (affineGridIntervalPrism L V c) =
      (-1:ℤ)^m • evalListCochain (tupleListCochain (m+1) u) c := by
  classical
  apply listChainMaps_eq_of_supported
    ((evalListCochain (tupleListCochain (m+2) (affineGridSuspension b u))).comp (affineGridIntervalPrism L V))
    ((-1:ℤ)^m • evalListCochain (tupleListCochain (m+1) u)) _ c hc
  intro l hl
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,affineGridIntervalPrism_apply,
    affinePrismOperator_single,one_smul,affinePrismWord_eq_staircase,map_sum,map_smul,
    orderedListChainMap_single,List.map_ofFn,evalListCochain_single,tupleListCochain_ofFn,
    affineGridSuspension_simplex]
  simp only [smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Fin.val_last]
  simp_rw [zsmul_eq_mul]
  have re (i : Fin L) : (gridEdgeSign i : F) * (((-1:ℤ)^m : ℤ) * (u w * (b (gridOddEndpoint i) - b (gridEvenEndpoint i))) : F) =
      (((-1:ℤ)^m : ℤ) * u w : F) * ((gridEdgeSign i : F) * (b (gridOddEndpoint i) - b (gridEvenEndpoint i))) := by ring
  simp_rw [re]
  rw [←Finset.mul_sum]
  have ht := gridEdge_telescope b
  simp_rw [zsmul_eq_mul] at ht
  rw [ht,hb,mul_one]

theorem affineGridIntervalPrism_homogeneous {V : Type*} {m L : ℕ} {c : OrderedListChain V}
    (hc : c∈homogeneousListChains V m) :
    affineGridIntervalPrism L V c ∈ homogeneousListChains (V × Fin (L+1)) (m+1) := by
  rw [affineGridIntervalPrism_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply orderedListMap_mem_of_supported _ _ _ _ (affinePrismOperator_homogeneous hc)
  intro l hl
  rw [orderedListChainMap_single]
  apply Finsupp.single_mem_supported
  simpa using hl
end AsymptoticSierksma
end
end PortAffineDiskGridSuspension

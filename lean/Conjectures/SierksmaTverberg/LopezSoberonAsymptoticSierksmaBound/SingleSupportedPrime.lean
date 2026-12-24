import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskAction
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskPartitions
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantRefinement
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantStarApproximation
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.FiniteStarApproximation
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.OrderedJoinComplex
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.ShiftedCarryCup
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

/-! ### AffineDiskCochainCount -/
section PortAffineDiskCochainCount
/-! The exact affine all-r count from the genuine relative cyclic cochain.
The relative disk construction must supply the displayed cohomology identity
and zero witness; the rank and all counting steps are proved here. -/


noncomputable section
namespace AsymptoticSierksma
open scoped Classical

/-- The actual rooted support estimate is unchanged by a displayed degree equality. -/
theorem rooted_carry_support_lower_bound_cast (p k m : ℕ) [Fact p.Prime]
    (hp:2< p) (hk:0< k) (hm:m=2*k)
    (u:OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η:ZMod p) (hη:η≠0)
    (hcohomology:∃v:OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u=η • carryCupCochain p k+
        topCoboundary (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) v) :
    p^m≤4^m*(Finset.univ.filter (fun w:Fin m→ ZMod p=>
      u (OrderedJoinFace.top (Fin.cons 0 (fun j:Fin (2*k)=>w (j.cast hm.symm))))≠0)).card := by
  subst m
  simpa only [Fin.cast_refl,id_eq,rootedCoefficientSupport,coefficientSupport] using
    rooted_carry_support_lower_bound p k hp hk u η hη hcohomology

/-- All rank, staircase-order, moving-assignment and independent-shift
steps give the literal affine estimate for actual unordered partitions.
Only the relative disk cochain comparison and its actual zero witness remain inputs. -/
theorem affineDisk_partition_count_of_cohomologous_cochains (r p d k : ℕ)
    [Fact p.Prime] [NeZero r] (hp:2< p) (hpr:p≤ r) (hk:0< k)
    (hdim:(p-1)*(d+1)=2*k) {D:Type*}
    (f:RealSimplex (Fin ((r-1)*(d+1)+1))→ D)
    (u:(Fin ((r-1)*(d+1)+1)→ ZMod p)→
      OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η:(Fin ((r-1)*(d+1)+1)→ ZMod p)→ ZMod p) (hη:∀t,η t≠0)
    (hcohomology:∀t,∃v:OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u t=η t • carryCupCochain p k+
        topCoboundary (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) v)
    (hzero:∀t w,u t (OrderedJoinFace.top (Fin.cons 0 w))≠0→
      ∃(o:AffineDiskStepOrder ((r-1)*(d+1)) ((p-1)*(d+1)))
        (part:Fin ((r-1)*(d+1)+1)→ Fin r) (assignment:ZMod p ↪ Fin r),
        SuccessfulColoring (Fin ((r-1)*(d+1)+1)) (Fin r) f part ∧
          ColoringBlocksBounded (d+1) part ∧
          AffineDiskShiftCompatible (Fin.cons 0 (fun j=>w (j.cast hdim))) o part assignment t) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r f := by
  let good := fun t (w:Fin ((p-1)*(d+1))→ ZMod p)=>
    u t (OrderedJoinFace.top (Fin.cons 0 (fun j=>w (j.cast hdim.symm))))≠0
  apply affineDisk_partition_count_of_support r p d hpr f good
  · intro t
    have h := rooted_carry_support_lower_bound_cast p k _ hp hk hdim (u t) (η t) (hη t)
      (hcohomology t)
    convert h using 1
    congr 2
    ext w
    simp [good]
  · intro t w hw
    obtain ⟨o,part,assignment,hs,hb,hc⟩ := hzero t (fun j=>w (j.cast hdim.symm)) hw
    refine ⟨o,part,assignment,hs,hb,?_⟩
    convert hc using 1
    congr 2

end AsymptoticSierksma
end
end PortAffineDiskCochainCount

/-! ### OrderedJoinListBridge -/
section PortOrderedJoinListBridge
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual ordered list of original position/color vertices of a face. -/
def OrderedJoinFace.vertexWord {N q : ℕ} {H : Type*} (σ : OrderedJoinFace N q H) :
    List (Fin (N+1) × H) := List.ofFn (fun i => (σ.positions i,σ.colors i))

@[simp] theorem OrderedJoinFace.vertexWord_length {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N q H) : σ.vertexWord.length=q+1 := by
  simp [vertexWord]

theorem OrderedJoinFace.vertexWord_nodup {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N q H) : σ.vertexWord.Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j hij
  exact σ.positions.injective (congrArg Prod.fst hij)

def OrderedJoinFace.vertexSet {N q : ℕ} {H : Type*} (σ : OrderedJoinFace N q H) :
    Finset (Fin (N+1) × H) := by
  classical
  exact σ.vertexWord.toFinset

theorem OrderedJoinFace.vertexSet_isFace {N q : ℕ} {H : Type*} [Fintype H]
    (σ : OrderedJoinFace N q H) : IsDeletedJoinFace (Fin (N+1)) H σ.vertexSet := by
  classical
  refine ⟨?_,?_⟩
  · exact ⟨(σ.positions 0,σ.colors 0), by simp [vertexSet,vertexWord]⟩
  · intro i c d hc hd
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hc)
    obtain ⟨k,hk⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hd)
    have he : j=k := σ.positions.injective ((congrArg Prod.fst hj).trans (congrArg Prod.fst hk).symm)
    subst k
    exact (congrArg Prod.snd hj).symm.trans (congrArg Prod.snd hk)

theorem OrderedJoinFace.vertexWord_delete {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (q+1) H) (i : Fin (q+2)) :
    (σ.delete i).vertexWord =
      List.ofFn (fun j : Fin (q+1) => (σ.positions (i.succAbove j),σ.colors (i.succAbove j))) := rfl

theorem OrderedJoinFace.vertexWord_translate {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) (t : H) :
    (σ.translate t).vertexWord = σ.vertexWord.map (fun v => (v.1,v.2+t)) := by
  simp only [vertexWord,translate,List.map_ofFn]
  rfl

/-- The true face differential is exactly evaluation on the integral list boundary. -/
theorem joinCoboundaryRaw_eq_listBoundary {F H : Type*} [Field F] [AddCommGroup H]
    {N q : ℕ} (φ : List (Fin (N+1) × H) → F) (σ : OrderedJoinFace N (q+1) H) :
    joinCoboundaryRaw F H (fun τ => φ τ.vertexWord) σ =
      evalListCochain φ (orderedListBoundaryWord σ.vertexWord) := by
  rw [evalListCochain,OrderedJoinFace.vertexWord,eval_orderedListBoundaryWord_ofFn]
  rfl

/-- Invariant list cochains restrict to genuine ordered quotient cochains. -/
def orderedJoinCochainOfList {F H : Type*} [Field F] [AddCommGroup H]
    (N q : ℕ) (φ : List (Fin (N+1) × H) → F)
    (hinv : ∀ l t, φ (l.map (fun v => (v.1,v.2+t)))=φ l) : OrderedJoinCochain F H N q :=
  ⟨fun σ => φ σ.vertexWord, by
    intro σ t
    change φ (σ.translate t).vertexWord = φ σ.vertexWord
    rw [OrderedJoinFace.vertexWord_translate]
    exact hinv _ _⟩

/-- The list carry really restricts to the exact reference already evaluated. -/
theorem listCarryCochain_vertexWord (p k : ℕ) [Fact p.Prime]
    (σ : OrderedJoinFace (2*k) (2*k) (ZMod p)) :
    listCarryCochain p k (Prod.snd : Fin (2*k+1) × ZMod p → ZMod p) σ.vertexWord =
      carryCupCoefficient p k σ.colors := by
  simp only [listCarryCochain,OrderedJoinFace.vertexWord,tupleListCochain_ofFn]

end AsymptoticSierksma
end
end PortOrderedJoinListBridge

/-! ### AffineDiskBadFaces -/
section PortAffineDiskBadFaces
/-! The actual bad subcomplex on the cyclic input join. Its top cells have
no compatible successful original partition; its lower skeleton is retained. -/


noncomputable section
namespace AsymptoticSierksma

/-- A successful output partition along some staircase, with the exact
moving-color shift equations and bounded blocks of original labels. -/
def AffineDiskGoodWord {n m r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p) (w:Fin (m+1)→ ZMod p) : Prop :=
  ∃(o:AffineDiskStepOrder n m) (part:Fin (n+1)→ Fin r) (assignment:ZMod p ↪ Fin r),
    SuccessfulColoring (Fin (n+1)) (Fin r) f part ∧ ColoringBlocksBounded (d+1) part ∧
      AffineDiskShiftCompatible w o part assignment t

/-- Changing the root color only renames the chosen moving colors. -/
theorem affineDiskGoodWord_translate {n m r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p) (w:Fin (m+1)→ ZMod p) (g:ZMod p) :
    AffineDiskGoodWord (r:=r) d f t (fun i=>w i+g) ↔ AffineDiskGoodWord (r:=r) d f t w := by
  have forward (v:Fin (m+1)→ ZMod p) (g:ZMod p)
      (h:AffineDiskGoodWord (r:=r) d f t v) :
      AffineDiskGoodWord (r:=r) d f t (fun i=>v i+g) := by
    obtain ⟨o,part,assignment,hs,hb,hc⟩ := h
    refine ⟨o,part,(Equiv.addRight (-g)).toEmbedding.trans assignment,hs,hb,?_⟩
    intro j c hj
    change part j=assignment (c+ -g) at hj
    have he := hc j (c-g) (by simpa only [sub_eq_add_neg] using hj)
    rw [he]
    ring
  constructor
  · intro h
    simpa only [add_neg_cancel_right] using forward (fun i=>w i+g) (-g) h
  · exact forward w g

/-- Actual bad ordered cells: all lower cells, and precisely the top cells
without a compatible successful output partition. -/
def affineDiskBadFace {n m r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p)
    (q:ℕ) (σ:OrderedJoinFace m q (ZMod p)) : Prop :=
  ∀h:q=m,¬AffineDiskGoodWord (r:=r) d f t (σ.castDegree h).colors

@[simp] theorem affineDiskBadFace_top {n m r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p)
    (σ:OrderedJoinFace m m (ZMod p)) :
    affineDiskBadFace (r:=r) d f t m σ ↔ ¬AffineDiskGoodWord (r:=r) d f t σ.colors := by
  simp [affineDiskBadFace,OrderedJoinFace.castDegree]

theorem OrderedJoinFace.degree_le_ambient {N q:ℕ} {H:Type*} (σ:OrderedJoinFace N q H) : q≤ N := by
  have h := Fintype.card_le_of_injective σ.positions σ.positions.injective
  simp only [Fintype.card_fin] at h
  omega

theorem affineDiskBadFace_lower {n m r p q : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p)
    (σ:OrderedJoinFace m q (ZMod p)) (hq:q < m) : affineDiskBadFace (r:=r) d f t q σ := by
  intro h
  omega

/-- The bad faces are genuinely downward closed. -/
theorem affineDiskBadFace_delete {n m r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p)
    (q:ℕ) (σ:OrderedJoinFace m (q+1) (ZMod p)) (i:Fin (q+2))
    (_h:affineDiskBadFace (r:=r) d f t (q+1) σ) :
    affineDiskBadFace (r:=r) d f t q (σ.delete i) :=
  affineDiskBadFace_lower d f t _ (by have := σ.degree_le_ambient;omega)

/-- The bad faces are invariant under the genuine simultaneous cyclic action. -/
theorem affineDiskBadFace_translate {n m r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p)
    (q:ℕ) (σ:OrderedJoinFace m q (ZMod p)) (g:ZMod p) :
    affineDiskBadFace (r:=r) d f t q (σ.translate g) ↔ affineDiskBadFace (r:=r) d f t q σ := by
  by_cases h:q=m
  · subst q
    simp only [affineDiskBadFace_top,OrderedJoinFace.translate,affineDiskGoodWord_translate]
  · constructor <;> intro _ he <;> exact (h he).elim

/-- An actual invariant list primitive on the bad faces gives a genuine
quotient cochain supported only on successful compatible output partitions. -/
theorem affineDisk_supported_cochain_of_bad_primitive {n m r p : ℕ} [Fact p.Prime]
    (hm:0 < m) (d:ℕ) {D:Type*} (f:RealSimplex (Fin (n+1))→ D)
    (t:Fin (n+1)→ ZMod p) (reference:OrderedJoinCochain (ZMod p) (ZMod p) m m)
    (φ:List (Fin (m+1)×ZMod p)→ ZMod p)
    (hinv:∀σ:OrderedJoinFace m (m-1) (ZMod p),∀g,φ (σ.translate g).vertexWord=φ σ.vertexWord)
    (hprimitive:∀σ:OrderedJoinFace m m (ZMod p),affineDiskBadFace (r:=r) d f t m σ→
      reference σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    ∃(u:OrderedJoinCochain (ZMod p) (ZMod p) m m)
      (v:OrderedJoinCochain (ZMod p) (ZMod p) m (m-1)),
      u=reference-topCoboundary (ZMod p) (ZMod p) m hm v ∧
      ∀w:Fin (m+1)→ ZMod p,u (OrderedJoinFace.top w)≠0→ AffineDiskGoodWord (r:=r) d f t w := by
  let v:OrderedJoinCochain (ZMod p) (ZMod p) m (m-1) := ⟨fun σ=>φ σ.vertexWord,hinv⟩
  refine ⟨reference-topCoboundary (ZMod p) (ZMod p) m hm v,v,rfl,?_⟩
  intro w hw
  by_contra hb
  have hp := hprimitive (OrderedJoinFace.top w) (affineDiskBadFace_top d f t _ |>.mpr hb)
  have he : topCoboundary (ZMod p) (ZMod p) m hm v (OrderedJoinFace.top w)=
      evalListCochain φ (orderedListBoundaryWord (OrderedJoinFace.top w).vertexWord) := by
    cases m with
    | zero => omega
    | succ m =>
      change joinCoboundaryRaw (ZMod p) (ZMod p) (fun σ=>φ σ.vertexWord) (OrderedJoinFace.top w)=_
      exact joinCoboundaryRaw_eq_listBoundary φ _
  change reference (OrderedJoinFace.top w)-topCoboundary (ZMod p) (ZMod p) m hm v (OrderedJoinFace.top w)≠0 at hw
  exact hw (by rw [he,hp,sub_self])

/-- Equality of displayed input dimensions changes neither the actual
staircase nor any compatibility equation. -/
theorem affineDiskGoodWord_cast {n a b r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p) (h:a=b)
    (w:Fin (a+1)→ ZMod p) :
    AffineDiskGoodWord (r:=r) d f t w ↔ AffineDiskGoodWord (r:=r) d f t
      (fun i:Fin (b+1)=>w (i.cast (congrArg (fun j=>j+1) h.symm))) := by
  subst b
  rfl

theorem finCons_cast {a b:ℕ} {C:Type*} (h:a=b) (c:C) (w:Fin a→ C) :
    (fun i:Fin (b+1)=>Fin.cons (α:=fun _=>C) c w (i.cast (congrArg (fun j=>j+1) h.symm)))=
      Fin.cons (α:=fun _=>C) c (fun i:Fin b=>w (i.cast h.symm)) := by
  subst b
  rfl

end AsymptoticSierksma
end
end PortAffineDiskBadFaces

/-! ### SelectionAffineHulls -/
section PortSelectionAffineHulls
noncomputable section
namespace AsymptoticSierksma

/-- The image of a closed face under the barycentric affine map is precisely
the hull of its indexed vertex images. Equal images may have different labels. -/
theorem affine_face_hull_iff {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (x : I → E) (s : Set I) (z : E) :
    z ∈ convexHull ℝ (x '' s) ↔
      ∃ u : RealSimplex I, (∀ i, i ∉ s → u.val i = 0) ∧ affineSimplexMap x u = z := by
  classical
  constructor
  · intro h
    obtain ⟨J, inst, v, y, hv, hv1, hy, hz⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose g hg hgy using hy
    let u := fun i : I => ∑ j, if g j = i then v j else 0
    have hu1 : ∑ i, u i = 1 := by simp [u, Finset.sum_comm, hv1]
    refine ⟨⟨u, fun i => Finset.sum_nonneg (fun j _ => by split <;> simp [hv]), hu1⟩, ?_, ?_⟩
    · intro i hi
      apply Finset.sum_eq_zero
      intro j _
      simp [show g j ≠ i from fun eq => hi (eq ▸ hg j)]
    · change ∑ i, (∑ j, if g j = i then v j else 0) • x i = z
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      simpa [ite_smul,hgy] using hz
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨a,ha⟩ : s.Nonempty := by
      by_contra! hs
      have hz : ∀ i, u.val i = 0 := fun i => hu i (by simpa [hs])
      have := u.property.2
      simp [hz] at this
    let y := fun i => if i ∈ s then x i else x a
    apply mem_convexHull_of_exists_fintype (R := ℝ) u.val y u.property.1 u.property.2
    · intro i
      dsimp [y]
      split <;> exact Set.mem_image_of_mem _ (by assumption)
    · apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [y,h,hu i]

theorem successful_affine_iff_common_hulls {I C E : Type*} [Fintype I] [Fintype C]
    [Nonempty C] [AddCommGroup E] [Module ℝ E] (x : I → E) (w : I → C) :
    SuccessfulColoring I C (affineSimplexMap x) w ↔
      ∃ z, ∀ c, z ∈ convexHull ℝ (x '' {i | w i = c}) := by
  classical
  constructor
  · rintro ⟨u,hs,he⟩
    refine ⟨affineSimplexMap x (u (Classical.arbitrary C)), fun c => ?_⟩
    exact (affine_face_hull_iff _ _ _).2 ⟨u c, hs c, he _ _⟩
  · rintro ⟨z,h⟩
    choose u hs he using fun c => (affine_face_hull_iff _ _ _).1 (h c)
    exact ⟨u,hs,fun c c' => (he c).trans (he c').symm⟩
end AsymptoticSierksma
end
end PortSelectionAffineHulls

/-! ### AffineDiskGridBadComplex -/
section PortAffineDiskGridBadComplex
noncomputable section
namespace AsymptoticSierksma

/-- The grid has finitely many vertices at every dimension. -/
abbrev affineGridCubeFintype (L : ℕ) (V : Type*) [Fintype V] :
    (q : ℕ) → Fintype (affineGridCubeSlots L V q)
  | 0 => inferInstanceAs (Fintype V)
  | q+1 =>
    letI := affineGridCubeFintype L V q
    inferInstanceAs (Fintype (affineGridCubeSlots L V q × Fin (L+1)))

/-- The finite subcomplex generated by every staircase over a bad input word.
Faces, including faces which occur in several top staircases, are sets of
actual labeled product vertices. -/
def affineGridBadComplex {n r p d : ℕ} [NeZero p] {D : Type*}
    (f : RealSimplex (Fin (n+1)) → D) (t : Fin (n+1) → ZMod p) (m L q : ℕ) :
    PreAbstractSimplicialComplex (affineGridCubeSlots L (Fin (m+1) × ZMod p) q) where
  faces := {s | s.Nonempty ∧ ∃ u : Fin (m+1) → ZMod p, ¬AffineDiskGoodWord (r:=r) d f t u ∧
    ∃ w : Fin (m+q+1) → _, GridPrismTuple L (fun i => (i,u i)) q w ∧
      ∀ v∈s, ∃j,w j=v}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1,?_⟩
    intro a has ha
    obtain ⟨u,hu,w,hw,hsub⟩ := hs.2
    exact ⟨ha,u,hu,w,hw,fun v hv => hsub v (has hv)⟩

/-- Every bad signed grid prism belongs to the actual ordered chain group,
with its full top degree and without degenerate generating tuples. -/
theorem affineGridBadComplex_prism_mem {n r p d : ℕ} [NeZero p] {D : Type*}
    (f : RealSimplex (Fin (n+1)) → D) (t : Fin (n+1) → ZMod p) (m L q : ℕ)
    (σ : OrderedJoinFace m m (ZMod p)) (hbad : affineDiskBadFace (r:=r) d f t m σ) :
    letI := affineGridCubeFintype L (Fin (m+1) × ZMod p) q
    affineGridCubePrism L q (Finsupp.single σ.vertexWord 1) ∈
      orderedComplexChains (affineGridBadComplex (r:=r) (d:=d) f t m L q) (m+q+1) := by
  classical
  letI := affineGridCubeFintype L (Fin (m+1) × ZMod p) q
  have hpos (i : Fin (m+1)) : σ.positions i=i := σ.positions.strictMono.apply_eq
  rw [orderedComplexChains,Finsupp.mem_supported]
  intro l hl
  simp only [OrderedJoinFace.vertexWord,hpos] at hl
  obtain ⟨w,hw,rfl⟩ := affineGridCubePrism_support_word L q _ l hl
  refine ⟨List.length_ofFn, List.nodup_ofFn.mpr (GridPrismTuple_injective hw (fun v => v.1.val) (fun _=>rfl)), Or.inr ?_⟩
  refine ⟨⟨w 0,by simp⟩,σ.colors,(affineDiskBadFace_top d f t σ).mp hbad,w,hw,?_⟩
  intro v hv
  exact List.mem_ofFn.mp (List.mem_toFinset.mp hv)

/-- A point of the carrier is in the convex hull of a single explicit
bad staircase. This applies to boundary and mixed collar subfaces. -/
theorem affineGridBadComplex_carrier_cases {n r p d : ℕ} [NeZero p] {D : Type*}
    (f : RealSimplex (Fin (n+1)) → D) (t : Fin (n+1) → ZMod p) (m L q : ℕ)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (A : affineGridCubeSlots L (Fin (m+1)×ZMod p) q → E)
    (s : Finset _) (hs : s∈affineGridBadComplex (r:=r) (d:=d) f t m L q)
    (y : E) (hy : y∈convexHull ℝ (A '' (s : Set _))) :
    ∃ u : Fin (m+1) → ZMod p, ¬AffineDiskGoodWord (r:=r) d f t u ∧
    ∃ w : Fin (m+q+1) → _, GridPrismTuple L (fun i => (i,u i)) q w ∧
      ∃ θ : RealSimplex (Fin (m+q+1)), ∑ j, θ.val j • A (w j) = y := by
  obtain ⟨u,hu,w,hw,hsub⟩ := hs.2
  refine ⟨u,hu,w,hw,?_⟩
  have hm : y∈convexHull ℝ (Set.range (A ∘ w)) := by
    apply convexHull_mono _ hy
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨j,rfl⟩ := hsub v hv
    exact ⟨j,rfl⟩
  rw [←Set.image_univ] at hm
  obtain ⟨θ,_,heq⟩ := (affine_face_hull_iff _ _ _).mp hm
  exact ⟨θ,heq⟩
end AsymptoticSierksma
end
end PortAffineDiskGridBadComplex

/-! ### AffineDiskGridAction -/
section PortAffineDiskGridAction
/-! The concrete cyclic action on every fine-grid slot, and freeness of
faces whose projected base labels lie in one genuine deleted-join face. -/


noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

@[simp] theorem affineGridCubeMap_id {V:Type*} (L q:ℕ) :
    affineGridCubeMap L (id:V→ V) q=id := by
  induction q with
  | zero => rfl
  | succ q ih =>
    funext v
    rcases v with ⟨v,i⟩
    simp only [affineGridCubeMap,Prod.map_apply,ih,id_eq]

theorem affineGridCubeMap_comp {U V W:Type*} (L q:ℕ) (f:V→ W) (g:U→ V) :
    affineGridCubeMap L (f∘g) q=affineGridCubeMap L f q∘affineGridCubeMap L g q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    funext v
    rcases v with ⟨v,i⟩
    simp only [affineGridCubeMap,Prod.map_apply,ih,Function.comp_apply,id_eq]

/-- Translation acts on the original color and leaves every disk coordinate fixed. -/
instance affineGridCubeColorAction (L q:ℕ) (I H:Type*) [AddCommGroup H] :
    MulAction (Multiplicative H) (affineGridCubeSlots L (I×H) q) where
  smul g v := affineGridCubeMap L (fun x:I×H=>(x.1,g.toAdd+x.2)) q v
  one_smul v := by
    have he:(fun x:I×H=>(x.1,(1:Multiplicative H).toAdd+x.2))=id := by
      funext x
      simp
    change affineGridCubeMap L _ q v=v
    rw [he,affineGridCubeMap_id]
    rfl
  mul_smul g h v := by
    have he:(fun x:I×H=>(x.1,(g*h).toAdd+x.2))=
        (fun x:I×H=>(x.1,g.toAdd+x.2))∘(fun x:I×H=>(x.1,h.toAdd+x.2)) := by
      funext x
      change (x.1,(g.toAdd+h.toAdd)+x.2)=(x.1,g.toAdd+(h.toAdd+x.2))
      congr 1
      exact add_assoc _ _ _
    change affineGridCubeMap L _ q v=affineGridCubeMap L _ q (affineGridCubeMap L _ q v)
    rw [he,affineGridCubeMap_comp]
    rfl

theorem affineGridCube_smul_eq_map {I H:Type*} [AddCommGroup H] (L q:ℕ)
    (g:Multiplicative H) (v:affineGridCubeSlots L (I×H) q) :
    g • v=affineGridCubeMap L (fun x:I×H=>(x.1,x.2+g.toAdd)) q v := by
  change affineGridCubeMap L _ q v=_
  congr 2
  funext x
  rw [add_comm g.toAdd]

@[simp] theorem gridCubeBase_map {V W:Type*} (L q:ℕ) (f:V→ W)
    (v:affineGridCubeSlots L V q) :
    gridCubeBase L q (affineGridCubeMap L f q v)=f (gridCubeBase L q v) := by
  induction q with
  | zero => rfl
  | succ q ih => exact ih v.1

@[simp] theorem gridCubeBase_smul {I H:Type*} [AddCommGroup H] (L q:ℕ)
    (g:Multiplicative H) (v:affineGridCubeSlots L (I×H) q) :
    gridCubeBase L q (g • v)=((gridCubeBase L q v).1,g.toAdd+(gridCubeBase L q v).2) := by
  change gridCubeBase L q (affineGridCubeMap L _ q v)=_
  exact gridCubeBase_map L q _ v

@[simp] theorem gridCubeCoordinates_map {V W:Type*} (L q:ℕ) (f:V→ W)
    (v:affineGridCubeSlots L V q) :
    gridCubeCoordinates L q (affineGridCubeMap L f q v)=gridCubeCoordinates L q v := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change Fin.snoc (α:=fun _=>Fin (L+1)) (gridCubeCoordinates L q (affineGridCubeMap L f q v.1)) v.2=_
    rw [ih]
    rfl

@[simp] theorem gridCubeCoordinates_smul {I H:Type*} [AddCommGroup H] (L q:ℕ)
    (g:Multiplicative H) (v:affineGridCubeSlots L (I×H) q) :
    gridCubeCoordinates L q (g • v)=gridCubeCoordinates L q v := by
  change gridCubeCoordinates L q (affineGridCubeMap L _ q v)=_
  exact gridCubeCoordinates_map L q _ v

/-- Finite grid faces have trivial stabilizer whenever each horizontal
position carries at most one color. Repeated base vertices are allowed. -/
theorem affineGridCube_face_free_of_base_unique {I H:Type*} [AddCommGroup H]
    (L q:ℕ) [DecidableEq (affineGridCubeSlots L (I×H) q)]
    (s:Finset (affineGridCubeSlots L (I×H) q)) (hs:s.Nonempty)
    (hunique:∀v∈s,∀w∈s,(gridCubeBase L q v).1=(gridCubeBase L q w).1→
      (gridCubeBase L q v).2=(gridCubeBase L q w).2)
    (g:Multiplicative H) (hfix:g • s=s) : g=1 := by
  classical
  obtain ⟨v,hv⟩ := hs
  have hgv:g • v∈s := by
    rw [←hfix]
    exact Finset.smul_mem_smul_finset hv
  have he := hunique (g • v) hgv v hv (by simp)
  simp only [gridCubeBase_smul] at he
  change g.toAdd=0
  exact add_right_cancel (he.trans (zero_add _).symm)

/-- Containment of the projected base in one actual horizontal join face
is sufficient for freeness of every nonempty grid face. -/
theorem affineGridCube_face_free_of_base_face {I H:Type*} [Fintype I] [Fintype H]
    [AddCommGroup H] (L q:ℕ) [DecidableEq (affineGridCubeSlots L (I×H) q)]
    (s:Finset (affineGridCubeSlots L (I×H) q)) (hs:s.Nonempty)
    (B:Finset (I×H)) (hB:IsDeletedJoinFace I H B)
    (hbase:∀v∈s,gridCubeBase L q v∈B)
    (g:Multiplicative H) (hfix:g • s=s) : g=1 := by
  apply affineGridCube_face_free_of_base_unique L q s hs _ g hfix
  intro v hv w hw he
  exact hB.2 _ _ _ (hbase v hv) (by simpa only [he,Prod.mk.eta] using hbase w hw)

/-- Naturality for the actual group action on base and grid vertices. -/
theorem affineGridCubePrism_smul {I H:Type*} [AddCommGroup H] (L q:ℕ)
    (g:Multiplicative H) (c:OrderedListChain (I×H)) :
    orderedListChainMap (fun v:affineGridCubeSlots L (I×H) q=>g • v)
      (affineGridCubePrism L q c)=
      affineGridCubePrism L q (orderedListChainMap (fun v:I×H=>g • v) c) := by
  exact affineGridCubePrism_natural L q (fun v:I×H=>g • v) c

/-- Every actual prism vertex projects to one of the original base vertices. -/
theorem GridPrismTuple_base_mem {V:Type*} {L m q:ℕ} {x:Fin (m+1)→ V}
    {w:Fin (m+q+1)→ affineGridCubeSlots L V q} (hw:GridPrismTuple L x q w) :
    ∀j,∃i,gridCubeBase L q (w j)=x i := by
  induction q with
  | zero =>
    subst w
    intro j
    exact ⟨j,rfl⟩
  | succ q ih =>
    obtain ⟨u,hu,a,j,rfl⟩ := hw
    intro t
    by_cases ht:t.val≤ j.val
    · simp only [Function.comp_apply,affineIntervalPrismVertex,dite_eq_left ht,
        Prod.map_apply,id_eq,gridCubeBase]
      exact ih hu ⟨t.val,by omega⟩
    · simp only [Function.comp_apply,affineIntervalPrismVertex,dite_eq_right ht,
        Prod.map_apply,id_eq,gridCubeBase]
      exact ih hu ⟨t.val-1,by omega⟩

/-- Projection of the support of the actual signed prism stays in its actual
horizontal base face, even when base vertices repeat across disk coordinates. -/
theorem affineGridCubePrism_support_base_mem {V:Type*} {m:ℕ} (L q:ℕ)
    (x:Fin (m+1)→ V) (l:List (affineGridCubeSlots L V q))
    (hl:l∈(affineGridCubePrism L q (Finsupp.single (List.ofFn x) 1)).support)
    (v:affineGridCubeSlots L V q) (hv:v∈l) : gridCubeBase L q v∈List.ofFn x := by
  obtain ⟨w,hw,rfl⟩ := affineGridCubePrism_support_word L q x l hl
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  obtain ⟨i,hi⟩ := GridPrismTuple_base_mem hw j
  exact List.mem_ofFn.mpr ⟨i,hi.symm⟩

end AsymptoticSierksma
end
end PortAffineDiskGridAction

/-! ### AffineDiskGridEquivariant -/
section PortAffineDiskGridEquivariant
/-! The actual finite bad-grid complex with its cyclic action. Freeness is
proved even for unused stage-zero vertices, then for every refined face and
vertex. Empty bad complexes are characterized explicitly. -/


noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
open scoped Classical

/-- Applying a map to the horizontal vertices preserves actual grid staircases. -/
theorem GridPrismTuple_map {V W:Type*} {L m q:ℕ} {x:Fin (m+1)→ V}
    {w:Fin (m+q+1)→ affineGridCubeSlots L V q} (hw:GridPrismTuple L x q w) (f:V→ W) :
    GridPrismTuple L (f∘x) q (affineGridCubeMap L f q∘w) := by
  induction q with
  | zero => subst w;rfl
  | succ q ih =>
    obtain ⟨u,hu,a,j,rfl⟩ := hw
    refine ⟨affineGridCubeMap L f q∘u,ih hu,a,j,?_⟩
    funext i
    by_cases hi:i.val≤ j.val
    · simp only [Function.comp_apply,affineIntervalPrismVertex,dite_eq_left hi,
        affineGridCubeMap,Prod.map_apply,id_eq]
    · simp only [Function.comp_apply,affineIntervalPrismVertex,dite_eq_right hi,
        affineGridCubeMap,Prod.map_apply,id_eq]

/-- Every bad grid face remains bad after simultaneous color translation. -/
theorem affineGridBadComplex_smul {n r p d:ℕ} [NeZero p] {D:Type*}
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p) (m L q:ℕ)
    (g:Multiplicative (ZMod p)) (s:Finset (affineGridCubeSlots L (Fin (m+1)×ZMod p) q))
    (hs:s∈affineGridBadComplex (r:=r) (d:=d) f t m L q) :
    g • s∈affineGridBadComplex (r:=r) (d:=d) f t m L q := by
  classical
  obtain ⟨u,hu,w,hw,hsub⟩ := hs.2
  refine ⟨Finset.smul_finset_nonempty.mpr hs.1,fun i=>g.toAdd+u i,?_,
    affineGridCubeMap L (fun v:Fin (m+1)×ZMod p=>(v.1,g.toAdd+v.2)) q∘w,?_,?_⟩
  · simpa only [add_comm g.toAdd] using
      (not_congr (affineDiskGoodWord_translate (r:=r) d f t u g.toAdd)).mpr hu
  · exact GridPrismTuple_map hw (fun v:Fin (m+1)×ZMod p=>(v.1,g.toAdd+v.2))
  · intro v hv
    obtain ⟨v₀,hv₀,rfl⟩ := Finset.mem_smul_finset.mp hv
    obtain ⟨j,rfl⟩ := hsub v₀ hv₀
    exact ⟨j,rfl⟩

/-- Freeness on every actual bad-grid face. -/
theorem affineGridBadComplex_face_free {n r p d:ℕ} [NeZero p] {D:Type*}
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p) (m L q:ℕ)
    (g:Multiplicative (ZMod p)) (s:Finset (affineGridCubeSlots L (Fin (m+1)×ZMod p) q))
    (hs:s∈affineGridBadComplex (r:=r) (d:=d) f t m L q) (hfix:g • s=s) : g=1 := by
  classical
  obtain ⟨u,hu,w,hw,hsub⟩ := hs.2
  apply affineGridCube_face_free_of_base_unique L q s hs.1 _ g hfix
  intro v hv z hz he
  obtain ⟨i,rfl⟩ := hsub v hv
  obtain ⟨j,rfl⟩ := hsub z hz
  obtain ⟨a,ha⟩ := GridPrismTuple_base_mem hw i
  obtain ⟨b,hb⟩ := GridPrismTuple_base_mem hw j
  rw [ha,hb] at he ⊢
  simp only at he
  rw [he]

/-- The base color action is free at every grid vertex, including vertices
which happen not to occur in any bad face. -/
theorem affineGridCube_vertex_free {I H:Type*} [AddCommGroup H] (L q:ℕ)
    (g:Multiplicative H) (v:affineGridCubeSlots L (I×H) q) (hv:g • v=v) : g=1 := by
  have h := congrArg (fun z=>(gridCubeBase L q z).2) hv
  simp only [gridCubeBase_smul] at h
  change g.toAdd=0
  exact add_right_cancel (h.trans (zero_add _).symm)

/-- Concrete equivariant finite geometry on the actual bad product complex. -/
def affineBadGridEquivariant {n r p d:ℕ} [NeZero p] {D E:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction (Multiplicative (ZMod p)) E] [SMulCommClass (Multiplicative (ZMod p)) ℝ E]
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p) (m L q:ℕ)
    (A:affineGridCubeSlots L (Fin (m+1)×ZMod p) q→ E)
    (hA:∀(g:Multiplicative (ZMod p)) v,A (g • v)=g • A v) :
    EquivariantGeometricComplex (Multiplicative (ZMod p)) E where
  geometry := {
    Vertex := affineGridCubeSlots L (Fin (m+1)×ZMod p) q
    finiteVertex := affineGridCubeFintype L (Fin (m+1)×ZMod p) q
    complex := affineGridBadComplex (r:=r) (d:=d) f t m L q
    point := A }
  decidableVertex := Classical.decEq _
  vertexAction := affineGridCubeColorAction L q _ _
  face_stable := affineGridBadComplex_smul f t m L q
  point_smul := hA

/-- All iterated faces have trivial stabilizer. -/
theorem affineBadGrid_iterate_face_free {n r p d:ℕ} [NeZero p] {D E:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction (Multiplicative (ZMod p)) E] [SMulCommClass (Multiplicative (ZMod p)) ℝ E]
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p) (m L q:ℕ)
    (A:affineGridCubeSlots L (Fin (m+1)×ZMod p) q→ E)
    (hA:∀(g:Multiplicative (ZMod p)) v,A (g • v)=g • A v) (s:ℕ)
    (g:Multiplicative (ZMod p))
    (face:Finset ((affineBadGridEquivariant (r:=r) (d:=d) f t m L q A hA).iterate s).geometry.Vertex)
    (hface:face∈((affineBadGridEquivariant (r:=r) (d:=d) f t m L q A hA).iterate s).geometry.complex)
    (hfix:g • face=face) : g=1 :=
  (affineBadGridEquivariant (r:=r) (d:=d) f t m L q A hA).iterate_face_free
    (affineGridBadComplex_face_free f t m L q) s g face hface hfix

/-- All iterated vertices have trivial stabilizer; stage zero needs no
membership assumption, and later vertices are actual nonempty faces. -/
theorem affineBadGrid_iterate_vertex_free {n r p d:ℕ} [NeZero p] {D E:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction (Multiplicative (ZMod p)) E] [SMulCommClass (Multiplicative (ZMod p)) ℝ E]
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p) (m L q:ℕ)
    (A:affineGridCubeSlots L (Fin (m+1)×ZMod p) q→ E)
    (hA:∀(g:Multiplicative (ZMod p)) v,A (g • v)=g • A v) (s:ℕ)
    (g:Multiplicative (ZMod p))
    (v:((affineBadGridEquivariant (r:=r) (d:=d) f t m L q A hA).iterate s).geometry.Vertex)
    (hfix:g • v=v) : g=1 := by
  cases s with
  | zero => exact affineGridCube_vertex_free L q g v hfix
  | succ s =>
    exact affineBadGrid_iterate_face_free f t m L q A hA s g v.val v.property
      (congrArg Subtype.val hfix)

/-- A positive grid length supplies at least one actual staircase over
any horizontal word. This is not inferred from a possibly cancelling chain. -/
theorem exists_GridPrismTuple {V:Type*} {m:ℕ} (L:ℕ) (hL:0< L)
    (x:Fin (m+1)→ V) (q:ℕ) :
    ∃w:Fin (m+q+1)→ affineGridCubeSlots L V q,GridPrismTuple L x q w := by
  induction q with
  | zero => exact ⟨x,rfl⟩
  | succ q ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨_,u,hu,⟨0,hL⟩,0,rfl⟩

/-- The generated bad complex is nonempty exactly when there is a bad word.
This separates the empty case before selecting any refinement fallback. -/
theorem affineGridBadComplex_nonempty_iff {n r p d:ℕ} [NeZero p] {D:Type*}
    (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p) (m L q:ℕ) (hL:0< L) :
    Nonempty (BarycentricVertex (affineGridBadComplex (r:=r) (d:=d) f t m L q)) ↔
      ∃u:Fin (m+1)→ ZMod p,¬AffineDiskGoodWord (r:=r) d f t u := by
  constructor
  · rintro ⟨s⟩
    obtain ⟨u,hu,w,hw,hsub⟩ := s.property.2
    exact ⟨u,hu⟩
  · rintro ⟨u,hu⟩
    obtain ⟨w,hw⟩ := exists_GridPrismTuple L hL (fun i=>(i,u i)) q
    refine ⟨⟨{w 0},Finset.singleton_nonempty _,u,hu,w,hw,?_⟩⟩
    intro v hv
    have he:v=w 0 := Finset.mem_singleton.mp hv
    exact ⟨0,he.symm⟩

end AsymptoticSierksma
end
end PortAffineDiskGridEquivariant

/-! ### SelectionPersistence -/
section PortSelectionPersistence
noncomputable section
namespace AsymptoticSierksma
open Set Filter Topology
/-- Projecting the compact family of simplex witnesses gives a closed success
condition for every fixed coloring, including configurations with coincidences. -/
theorem isClosed_successfulColoring_family {X Y I C : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [Fintype I] [Fintype C]
    (f : X → RealSimplex I → Y) (hf : Continuous (Function.uncurry f)) (w : I → C) :
    IsClosed {x | SuccessfulColoring I C (f x) w} := by
  let T := X × (C → RealSimplex I)
  let S : Set T := {u | (∀ c i, w i ≠ c → (u.2 c).val i = 0) ∧
    ∀ c e, f u.1 (u.2 c) = f u.1 (u.2 e)}
  have hw (c : C) (i : I) : Continuous (fun u : T => (u.2 c).val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp ((continuous_apply c).comp continuous_snd))
  have he (c : C) : Continuous (fun u : T => f u.1 (u.2 c)) :=
    hf.comp (continuous_fst.prodMk ((continuous_apply c).comp continuous_snd))
  have hclosed : IsClosed S := by
    change IsClosed ({u : T | ∀ c i, w i ≠ c → (u.2 c).val i = 0} ∩
      {u : T | ∀ c e, f u.1 (u.2 c) = f u.1 (u.2 e)})
    apply IsClosed.inter
    · change IsClosed {u : T | ∀ c i, w i ≠ c → (u.2 c).val i = 0}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun c => isClosed_iInter (fun i =>
        isClosed_iInter (fun _ : w i ≠ c => isClosed_eq (hw c i) continuous_const)))
    · change IsClosed {u : T | ∀ c e, f u.1 (u.2 c) = f u.1 (u.2 e)}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun c => isClosed_iInter (fun e => isClosed_eq (he c) (he e)))
  have h := isClosedMap_fst_of_compactSpace S hclosed
  convert h using 1
  ext x
  constructor
  · rintro ⟨a,ha,hb⟩
    exact ⟨(x,a),⟨ha,hb⟩,rfl⟩
  · rintro ⟨⟨_,a⟩,h,rfl⟩
    exact ⟨a,h⟩

/-- Near a configuration every successful coloring is already successful at
the configuration. The simultaneous neighborhood uses finiteness of the colors. -/
theorem eventually_successfulColorings_subset {X Y I C : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [Fintype I] [Fintype C]
    (f : X → RealSimplex I → Y) (hf : Continuous (Function.uncurry f)) (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ w : I → C, SuccessfulColoring I C (f y) w → SuccessfulColoring I C (f x) w := by
  apply Filter.eventually_all.mpr
  intro w
  by_cases h : SuccessfulColoring I C (f x) w
  · exact Eventually.of_forall (fun _ _ => h)
  · have hm : ∀ᶠ y in 𝓝 x, ¬ SuccessfulColoring I C (f y) w :=
      (isClosed_successfulColoring_family f hf w).isOpen_compl.mem_nhds h
    exact hm.mono (fun _ hy hs => (hy hs).elim)

theorem continuous_uncurry_affineSimplexMap {I E : Type*} [Fintype I]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] :
    Continuous (Function.uncurry (@affineSimplexMap I E _ _ _)) := by
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_simplex_coordinate I i).comp continuous_snd).smul
      ((continuous_apply i).comp continuous_fst)

theorem isClosed_affine_successfulColoring {I C E : Type*} [Fintype I] [Fintype C]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (w : I → C) :
    IsClosed {x : I → E | SuccessfulColoring I C (affineSimplexMap x) w} :=
  isClosed_successfulColoring_family _ continuous_uncurry_affineSimplexMap w

theorem eventually_affine_successfulColorings_subset {I C E : Type*} [Fintype I] [Fintype C]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (x : I → E) :
    ∀ᶠ y in 𝓝 x, ∀ w : I → C, SuccessfulColoring I C (affineSimplexMap y) w →
      SuccessfulColoring I C (affineSimplexMap x) w :=
  eventually_successfulColorings_subset _ continuous_uncurry_affineSimplexMap x
end AsymptoticSierksma
end
end PortSelectionPersistence

/-! ### PrimeGeometricPrimitive -/
section PortPrimeGeometricPrimitive
/-!
# The actual geometric prime-case primitive

For every continuous map from the original labeled simplex, the carry cup
cochain restricts to an invariant coboundary on its actual zero-free complex.
The proof constructs the finite equivariant approximation, signed subdivision,
least-lift correction and cone homotopy; no supported-cochain or geometric
obstruction theorem is assumed.
-/


noncomputable section
namespace AsymptoticSierksma

variable (I D : Type*) [Fintype I] [Fintype D] [Nonempty I]

/-- A continuous simplex map supplies a genuine invariant primitive of the
carry cup class on all original zero-free cells. The degree is the exact
join-of-boundaries target dimension plus one. -/
theorem exists_zeroFree_carry_primitive (p k : ℕ) [Fact p.Prime]
    (hdim : 2*(k+1)=Fintype.card (Option D)*(p-1))
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ Φ : OrderedListChain (I × ZMod p) →ₗ[ℤ] ZMod p,
      (∀ (g : Multiplicative (ZMod p)) z,
        z∈orderedComplexChains (zeroFreeComplex I (ZMod p) f) (2*(k+1)) →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      ∀ z, z∈orderedComplexChains (zeroFreeComplex I (ZMod p) f) (2*(k+1)+1) →
        evalListCochain (listCarryCochain p (k+1) Prod.snd) z =
          Φ (orderedListBoundary (I × ZMod p) z) := by
  classical
  letI : Inhabited I := Classical.inhabited_of_nonempty inferInstance
  obtain ⟨r,a,hstar,haeq,ha⟩ :=
    exists_zeroFree_equivariant_simplicial_approximation I (ZMod p) D f hf
  let K := zeroFreeEquivariantComplex I (ZMod p) D f
  let fallback : BarycentricVertex K.geometry.complex :=
    ⟨{(default,0)},singleton_mem_zeroFreeComplex I (ZMod p) D f (default,0)⟩
  let T : ℕ → OrderedListChain (I × ZMod p) →ₗ[ℤ]
      OrderedListChain (K.iterate (r+1)).geometry.Vertex :=
    fun n => iteratedCellBarycentricChainMap K fallback n (r+1)
  have ha' : ∀ s ∈ (K.iterate r).geometry.complex,
      s.image a ∈ boundaryJoinComplex (Option D) (ZMod p) := by
    intro s hs
    convert ha s hs using 1
    congr 1
    ext v
    exact Subsingleton.elim _ _
  obtain ⟨label,hlabel⟩ := exists_prime_target_face_label p (Option D)
  let targetLabel : (K.iterate (r+1)).geometry.Vertex → ZMod p :=
    fun s => label (selectorFaceImage (K.iterate r).geometry.complex a ha' s)
  have htarget : ∀ (g : Multiplicative (ZMod p)) s,
      targetLabel (g • s)=targetLabel s+g.toAdd := by
    exact selectorFaceLabel_equivariant p (K.iterate r).geometry.complex
      (K.iterate r).face_stable a ha' haeq label hlabel
  obtain ⟨L,hLmem,hL⟩ := exists_equivariant_choice
    (zeroFreeEquivariant_vertex_free I (ZMod p) D f (r+1))
    (fun _ : (K.iterate (r+1)).geometry.Vertex => (Set.univ : Set (I × ZMod p)))
    (fun _ => Set.univ_nonempty) (fun _ _ _ _ => Set.mem_univ _)
  have hT : ∀ n z, orderedListBoundary (K.iterate (r+1)).geometry.Vertex (T (n+1) z)=
      T n (orderedListBoundary (I × ZMod p) z) := by
    intro n z
    exact iteratedCellBarycentricChainMap_boundary K fallback n (r+1) z
  have hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1 :=
    iteratedCellBarycentricChainMap_empty K fallback (r+1) 1
  have hTeq : ∀ (g : Multiplicative (ZMod p)) n z,
      z∈orderedComplexChains K.geometry.complex n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z) := by
    intro g n z hz
    exact iteratedCellBarycentricChainMap_equivariant K fallback n (r+1) z hz g
  have hzero : ∀ z, z∈orderedComplexChains K.geometry.complex (2*(k+1)+1) →
      evalListCochain (listCarryCochain p (k+1) targetLabel) (T (2*(k+1)+1) z)=0 := by
    intro z hz
    exact targetCarry_cellBarycentricChainMap_zero p (k+1) hdim
      (K.iterate r).geometry.complex (iteratedCellFallback K fallback r) a ha' label
      (iteratedCellBarycentricChainMap K fallback (2*(k+1)+1) r z)
      (iteratedCellBarycentricChainMap_supported K fallback (2*(k+1)+1) r z hz)
  have hsource : ∀ (g : Multiplicative (ZMod p)) (v : I × ZMod p),
      (g • v).2=v.2+g.toAdd := by
    intro g v
    exact add_comm _ _
  exact equivariant_carry_primitive_of_subdivision (V:=I × ZMod p) p k
    K.geometry.complex T hT hTaug hTeq L hL Prod.snd targetLabel hsource htarget hzero

/-- Turn the actual chain-linear primitive into an independently usable list
cochain without changing any of its boundary evaluations. -/
theorem exists_zeroFree_list_carry_primitive (p k : ℕ) [Fact p.Prime]
    (hdim : 2*(k+1)=Fintype.card (Option D)*(p-1))
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ φ : List (I × ZMod p) → ZMod p,
      (∀ (g : Multiplicative (ZMod p)) l,
        l.length=2*(k+1) → IsOrderedComplexWord (zeroFreeComplex I (ZMod p) f) l →
        φ (l.map (g • ·))=φ l) ∧
      ∀ l, l.length=2*(k+1)+1 → IsOrderedComplexWord (zeroFreeComplex I (ZMod p) f) l →
        listCarryCochain p (k+1) Prod.snd l =
          evalListCochain φ (orderedListBoundaryWord l) := by
  obtain ⟨Φ,hinv,hprimitive⟩ := exists_zeroFree_carry_primitive I D p k hdim f hf
  let φ := fun l => Φ (Finsupp.single l 1)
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

end AsymptoticSierksma
end
end PortPrimeGeometricPrimitive

/-! ### SupportedCochainExtension -/
section PortSupportedCochainExtension
/-! Extension from a genuine invariant subcomplex, followed by subtraction
of its primitive. The primitive is an explicit hypothesis in this finite
lemma; its geometric construction is a separate unfinished target. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable (F H : Type*) [Field F] [AddCommGroup H]
variable {N : ℕ} (P : (q : ℕ) → OrderedJoinFace N q H → Prop)
variable (htranslate : ∀ q σ t, P q (σ.translate t) ↔ P q σ)

/-- Extension by zero of a cochain on the actual invariant orbit faces of
a subcomplex. The only invariance condition is the genuine quotient action. -/
def extendOrbitCochain (q : ℕ) (v : {σ : OrderedJoinFace N q H // P q σ} → F)
    (hv : ∀ σ h t, v ⟨σ.translate t, (htranslate q σ t).mpr h⟩ = v ⟨σ,h⟩) :
    OrderedJoinCochain F H N q := by
  classical
  refine ⟨fun σ => if h : P q σ then v ⟨σ,h⟩ else 0, ?_⟩
  intro σ t
  by_cases h : P q σ
  · simp only [dif_pos h, dif_pos ((htranslate q σ t).mpr h)]
    exact hv σ h t
  · simp only [dif_neg h, dif_neg (fun ht => h ((htranslate q σ t).mp ht))]

theorem extendOrbitCochain_on (q : ℕ)
    (v : {σ : OrderedJoinFace N q H // P q σ} → F)
    (hv : ∀ σ h t, v ⟨σ.translate t, (htranslate q σ t).mpr h⟩ = v ⟨σ,h⟩)
    (σ : OrderedJoinFace N q H) (h : P q σ) :
    extendOrbitCochain F H P htranslate q v hv σ = v ⟨σ,h⟩ := by
  simp only [extendOrbitCochain, dif_pos h]

/-- A primitive on a downward-closed invariant subcomplex extends to an
actual global coboundary whose subtraction vanishes on that subcomplex. -/
theorem exists_supported_cochain_of_subcomplex_primitive
    (hdelete : ∀ q σ i, P (q+1) σ → P q (σ.delete i))
    (q : ℕ) (reference : OrderedJoinCochain F H N (q+1))
    (v : {σ : OrderedJoinFace N q H // P q σ} → F)
    (hv : ∀ σ h t, v ⟨σ.translate t, (htranslate q σ t).mpr h⟩ = v ⟨σ,h⟩)
    (hprimitive : ∀ σ (h : P (q+1) σ),
      reference σ = ∑ i : Fin (q+2), (-1 : F)^i.val * v ⟨σ.delete i,hdelete q σ i h⟩) :
    ∃ (u : OrderedJoinCochain F H N (q+1)) (w : OrderedJoinCochain F H N q),
      u = reference - joinCoboundary F H N q w ∧
      ∀ σ, P (q+1) σ → u σ = 0 := by
  let w := extendOrbitCochain F H P htranslate q v hv
  refine ⟨reference - joinCoboundary F H N q w, w, rfl, ?_⟩
  intro σ hσ
  change reference σ - joinCoboundaryRaw F H w σ = 0
  rw [hprimitive σ hσ]
  apply sub_eq_zero.mpr
  unfold joinCoboundaryRaw
  apply Finset.sum_congr rfl
  intro i hi
  rw [show w (σ.delete i) = v ⟨σ.delete i,hdelete q σ i hσ⟩ from
    extendOrbitCochain_on F H P htranslate q v hv _ (hdelete q σ i hσ)]

end AsymptoticSierksma
end
end PortSupportedCochainExtension

/-! ### OrderedJoinZeroFree -/
section PortOrderedJoinZeroFree
noncomputable section
namespace AsymptoticSierksma

theorem OrderedJoinFace.vertexSet_delete_subset {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (q+1) H) (i : Fin (q+2)) :
    (σ.delete i).vertexSet ⊆ σ.vertexSet := by
  classical
  intro v hv
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hv)
  apply List.mem_toFinset.mpr
  apply List.mem_ofFn.mpr
  exact ⟨i.succAbove j,hj⟩

theorem OrderedJoinFace.vertexSet_translate {N q : ℕ} {H : Type*}
    [AddCommGroup H] [Fintype H] (σ : OrderedJoinFace N q H) (t : H) :
    (σ.translate t).vertexSet =
      permuteDeletedJoinFace (Fin (N+1)) H (Equiv.addRight t) σ.vertexSet := by
  classical
  unfold OrderedJoinFace.vertexSet permuteDeletedJoinFace
  rw [vertexWord_translate]
  ext v
  simp

@[simp] theorem OrderedJoinFace.mem_vertexSet_top {N : ℕ} {H : Type*}
    (w : Fin (N+1) → H) (i : Fin (N+1)) (c : H) :
    (i,c) ∈ (OrderedJoinFace.top w).vertexSet ↔ w i=c := by
  classical
  change (i,c) ∈ (List.ofFn (fun j => (j,w j))).toFinset ↔ w i=c
  simp only [List.mem_toFinset,List.mem_ofFn,Prod.mk.injEq]
  exact ⟨fun ⟨j,hj,hc⟩ => hj ▸ hc, fun h => ⟨i,rfl,h⟩⟩

theorem onDeletedJoinFace_top_iff {N : ℕ} {H : Type*} [Fintype H]
    (w : Fin (N+1) → H) (z : DeletedJoin (Fin (N+1)) H) :
    OnDeletedJoinFace (Fin (N+1)) H (OrderedJoinFace.top w).vertexSet z ↔
      InColoringFacet (Fin (N+1)) H w z := by
  simp only [OnDeletedJoinFace,InColoringFacet,Prod.forall,OrderedJoinFace.mem_vertexSet_top]

/-- Zero-free top cells are exactly the unsuccessful full colorings. -/
theorem zeroFreeComplex_top_iff {N : ℕ} {H D : Type*} [Fintype H] [Nonempty H]
    (f : RealSimplex (Fin (N+1)) → D → ℝ) (w : Fin (N+1) → H) :
    (OrderedJoinFace.top w).vertexSet ∈ zeroFreeComplex (Fin (N+1)) H f ↔
      ¬ SuccessfulColoring (Fin (N+1)) H f w := by
  change (IsDeletedJoinFace _ _ _ ∧ IsZeroFreeFace _ _ _ _) ↔ _
  rw [and_iff_right (OrderedJoinFace.top w).vertexSet_isFace]
  rw [← facet_contains_zero_iff_successfulColoring]
  simp only [IsZeroFreeFace,not_exists,not_and,onDeletedJoinFace_top_iff]

/-- Actual ordered-face membership in the closed zero-free subcomplex. -/
def zeroFreeOrderedFace {H D : Type*} [Fintype H] [Nonempty H] (N : ℕ)
    (f : RealSimplex (Fin (N+1)) → D → ℝ) (q : ℕ) (σ : OrderedJoinFace N q H) : Prop :=
  σ.vertexSet ∈ zeroFreeComplex (Fin (N+1)) H f

theorem zeroFreeOrderedFace_delete {H D : Type*} [Fintype H] [Nonempty H]
    (N : ℕ) (f : RealSimplex (Fin (N+1)) → D → ℝ)
    (q : ℕ) (σ : OrderedJoinFace N (q+1) H) (i : Fin (q+2))
    (hσ : zeroFreeOrderedFace N f (q+1) σ) : zeroFreeOrderedFace N f q (σ.delete i) := by
  exact ((zeroFreeComplex (Fin (N+1)) H f).isRelLowerSet_faces hσ).2
    (σ.vertexSet_delete_subset i) (σ.delete i).vertexSet_isFace.1

theorem zeroFreeOrderedFace_translate {H D : Type*} [AddCommGroup H] [Fintype H]
    (N : ℕ) (f : RealSimplex (Fin (N+1)) → D → ℝ)
    (q : ℕ) (σ : OrderedJoinFace N q H) (t : H) :
    zeroFreeOrderedFace N f q (σ.translate t) ↔ zeroFreeOrderedFace N f q σ := by
  constructor
  · intro h
    have hh := zeroFreeComplex_permute (Fin (N+1)) H D f (Equiv.addRight (-t)) h
    rw [← OrderedJoinFace.vertexSet_translate] at hh
    have he : (σ.translate t).translate (-t) = σ := by
      apply OrderedJoinFace.ext
      · rfl
      · funext j; simp [OrderedJoinFace.translate]
    change σ.vertexSet ∈ zeroFreeComplex (Fin (N+1)) H f
    simpa only [he] using hh
  · intro h
    rw [zeroFreeOrderedFace, OrderedJoinFace.vertexSet_translate]
    exact zeroFreeComplex_permute (Fin (N+1)) H D f (Equiv.addRight t) h

/-- The geometric descent has a precise finite interface: an invariant list
primitive on zero-free cells produces a genuine supported quotient cochain. -/
theorem supported_cochain_of_zeroFree_list_primitive
    (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (b : ℕ) {D : Type*} (f : RealSimplex (Fin (b+2)) → D → ℝ)
    (reference : OrderedJoinCochain F H (b+1) (b+1))
    (φ : List (Fin (b+2) × H) → F)
    (hinv : ∀ (σ : OrderedJoinFace (b+1) b H), zeroFreeOrderedFace (b+1) f b σ →
      ∀ t : H, φ (σ.translate t).vertexWord = φ σ.vertexWord)
    (hprimitive : ∀ (σ : OrderedJoinFace (b+1) (b+1) H),
      zeroFreeOrderedFace (b+1) f (b+1) σ →
      reference σ = evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    ∃ (u : OrderedJoinCochain F H (b+1) (b+1))
      (v : OrderedJoinCochain F H (b+1) b),
      u = reference - joinCoboundary F H (b+1) b v ∧
      ∀ w : Fin (b+2) → H, u (OrderedJoinFace.top w) ≠ 0 →
        SuccessfulColoring (Fin (b+2)) H f w := by
  classical
  obtain ⟨u,v,hu,hs⟩ := exists_supported_cochain_of_subcomplex_primitive F H
    (zeroFreeOrderedFace (b+1) f) (zeroFreeOrderedFace_translate (b+1) f)
    (zeroFreeOrderedFace_delete (b+1) f) b reference
    (fun σ => φ σ.val.vertexWord) (fun σ h t => hinv σ h t) (by
      intro σ h
      rw [hprimitive σ h, ← joinCoboundaryRaw_eq_listBoundary]
      rfl)
  refine ⟨u,v,hu,?_⟩
  intro w hw
  by_contra hbad
  exact hw (hs (OrderedJoinFace.top w) ((zeroFreeComplex_top_iff f w).mpr hbad))

end AsymptoticSierksma
end
end PortOrderedJoinZeroFree

/-! ### SingleSupportedPrime -/
section PortSingleSupportedPrime
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The conventional top-degree differential agrees with any displayed
predecessor degree after the unique degree transport. -/
theorem topCoboundary_degreeEquiv (F H : Type*) [Field F] [AddCommGroup H]
    (b q : ℕ) (hb : 0< b) (h : q+1=b) (v : OrderedJoinCochain F H b q) :
    topCoboundary F H b hb (cochainDegreeEquiv F H b (by omega : q=b-1) v) =
      cochainDegreeEquiv F H b h (joinCoboundary F H b q v) := by
  subst b
  rfl

/-- Independent position shifts commute with the actual top coboundary. -/
theorem positionShiftCochain_topCoboundary (F H : Type*) [Field F] [AddCommGroup H]
    (b : ℕ) (hb : 0< b) (s : Fin (b+1) → H) (v : OrderedJoinCochain F H b (b-1)) :
    positionShiftCochain F H b b s (topCoboundary F H b hb v) =
      topCoboundary F H b hb (positionShiftCochain F H b (b-1) s v) := by
  unfold topCoboundary
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    positionShiftCochain_degreeEquiv,positionShiftCochain_coboundary]

/-- The shifted reference is cohomologous to the original by an actual
explicitly constructed top-degree primitive. -/
theorem positionShift_carryCup_exists_primitive (p k : ℕ) [Fact p.Prime] (hk : 0< k)
    (h : Fin (2*k+1) → ZMod p) :
    ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      positionShiftCochain (ZMod p) (ZMod p) (2*k) (2*k) h (carryCupCochain p k) =
        carryCupCochain p k + topCoboundary (ZMod p) (ZMod p) (2*k) (by omega) v := by
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨cochainDegreeEquiv (ZMod p) (ZMod p) (2*(k+1))
      (by omega : 2*k+1=2*(k+1)-1) (shiftedCarryCupPrimitive p k h), ?_⟩
    rw [topCoboundary_degreeEquiv (ZMod p) (ZMod p) (2*(k+1)) (2*k+1) (by omega)
      (by omega : 2*k+1+1=2*(k+1))]
    have hh := positionShift_carryCup_sub_eq_coboundary p k h
    simpa only [cochainDegreeEquiv_refl,LinearEquiv.refl_apply,add_comm] using (sub_eq_iff_eq_add.mp hh)

/-- One genuine supported representative suffices for the prime bound.
The entire independent-shift family and all its coboundary corrections are
derived here from actual position pullbacks and the least-lift carry primitive. -/
theorem prime_partition_count_of_supported_cochain (p k : ℕ) [Fact p.Prime]
    (hp : 2< p) (hk : 0< k) {D : Type*}
    (f : RealSimplex (Fin (2*k+1)) → D)
    (u : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η : ZMod p) (hη : η ≠ 0)
    (hcohomology : ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u = η • carryCupCochain p k +
        topCoboundary (ZMod p) (ZMod p) (2*k) (by omega) v)
    (hsupport : ∀ w : Fin (2*k) → ZMod p,
      u (OrderedJoinFace.top (Fin.cons 0 w)) ≠ 0 →
        SuccessfulColoring (Fin (2*k+1)) (ZMod p) f (Fin.cons 0 w)) :
    ((p : ℚ)/4)^(2*k) ≤ (Nat.factorial (p-1) : ℚ) *
      (successfulColoringPartitions (0 : Fin (2*k+1)) (0 : ZMod p)
        (SuccessfulColoring (Fin (2*k+1)) (ZMod p) f)).card := by
  obtain ⟨v,hv⟩ := hcohomology
  apply prime_partition_count_of_supported_cochains p k hp hk f
    (fun t => positionShiftCochain (ZMod p) (ZMod p) (2*k) (2*k) (Fin.cons 0 t) u)
    (fun _ => η) (fun _ => hη)
  · intro t
    obtain ⟨r,hr⟩ := positionShift_carryCup_exists_primitive p k hk (Fin.cons 0 t)
    refine ⟨η • r + positionShiftCochain (ZMod p) (ZMod p) (2*k) (2*k-1) (Fin.cons 0 t) v, ?_⟩
    rw [hv,map_add,map_smul,positionShiftCochain_topCoboundary,hr]
    rw [smul_add,map_add,map_smul]
    abel
  · intro t w hw
    rw [positionShiftCochain_rooted_top] at hw
    exact hsupport (w+t) hw

end AsymptoticSierksma
end
end PortSingleSupportedPrime

import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.BlockDecomposition
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantRefinement
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.FiniteStarApproximation
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.OrderedJoinComplex
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.ShiftedCarryCup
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

/-! ### TupleCarryCochains -/
section PortTupleCarryCochains
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Consecutive tuple restriction, including shared endpoints. -/
def tupleSegment {K : Type*} {q : ℕ} (c : Fin (q+1) → K) (s r : ℕ) (h : s+r≤q) :
    Fin (r+1) → K := fun i => c ⟨s+i.val,by omega⟩

/-- The scalar primitive on arbitrary vertex-label tuples. This is the
ordered AW telescoping formula with its actual least-lift edge correction. -/
def carryPowerCorrection (p : ℕ) : (k : ℕ) →
    (Fin (2*k+2) → ZMod p) → (Fin (2*k+2) → ZMod p) → ZMod p
  | 0,a,b => carryCorrection p (a 0) (a 1) (b 0) (b 1)
  | k+1,a,b =>
      carryCorrection p (a 0) (a 1) (b 0) (b 1) *
        carryCupCoefficient p (k+1) (tupleSegment b 1 (2*(k+1)) (by omega)) +
      carry p (a 0) (a 1) (a 2) * carryPowerCorrection p k
        (tupleSegment a 2 (2*k+1) (by omega)) (tupleSegment b 2 (2*k+1) (by omega))

/-- Evaluation of the checked cochain primitive depends only on its vertex
label tuple, hence works for arbitrary lists with repeated vertices. -/
theorem evenCupPowerPrimitive_vertexCarry_apply (p N : ℕ) [Fact p.Prime]
    (H : Type*) [AddCommGroup H] (χ : H →+ ZMod p)
    (a b : EquivariantVertexLabel p N H χ) (k : ℕ)
    (σ : OrderedJoinFace N (2*k+1) H) :
    evenCupPowerPrimitive (ZMod p) H N
      (vertexCarryCochain p N H χ b) (vertexCarryCochain p N H χ a)
      (vertexCarryPrimitive p N H χ a b) k σ =
    carryPowerCorrection p k (fun i => a.val (σ.positions i) (σ.colors i))
      (fun i => b.val (σ.positions i) (σ.colors i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [evenCupPowerPrimitive,cochainDegreeEquiv_apply]
    simp only [orderedCupPrimitive,map_add,map_smul]
    change orderedCup (ZMod p) H _ _ _ + (-1 : ZMod p)^2 *
      cochainDegreeEquiv (ZMod p) H N _ (orderedCup (ZMod p) H _ _) _ = _
    rw [orderedCup_apply,cochainDegreeEquiv_apply,orderedCup_apply,ih,
      evenCupPower_vertexCarry_apply]
    simp only [OrderedJoinFace.segment_castDegree,even_two.neg_one_pow,one_mul]
    rfl

/-- The carry cup coefficient is a cocycle on every tuple, with no
injectivity, distinctness, simplicial-face or nondegeneracy assumption. -/
theorem carryCupCoefficient_cocycle (p k : ℕ) [Fact p.Prime]
    (c : Fin (2*k+2) → ZMod p) :
    (∑ i : Fin (2*k+2), (-1 : ZMod p)^i.val *
      carryCupCoefficient p k (fun j => c (i.succAbove j))) = 0 := by
  let a := shiftVertexLabel p (2*k+1) c
  let u := vertexCarryCochain p (2*k+1) (ZMod p) (AddMonoidHom.id (ZMod p)) a
  let σ : OrderedJoinFace (2*k+1) (2*k+1) (ZMod p) := OrderedJoinFace.top (fun _ => 0)
  have hh := congrArg (fun z : OrderedJoinCochain (ZMod p) (ZMod p) (2*k+1) (2*k+1) => z σ)
    (evenCupPower_closed (ZMod p) (ZMod p) (2*k+1) u
      (vertexCarry_closed p _ _ _ a) k)
  rw [joinCoboundary_apply] at hh
  simp_rw [u,evenCupPower_vertexCarry_apply] at hh
  simpa only [a,σ,shiftVertexLabel,OrderedJoinFace.delete,OrderedJoinFace.top,
    RelEmbedding.trans_apply,OrderIso.coe_toOrderEmbedding,OrderIso.refl_apply,
    Fin.succAboveOrderEmb_apply,zero_add,Submodule.coe_zero,Pi.zero_apply] using hh

/-- The explicit tuple primitive has the actual signed carry-power difference
as its boundary, even on degenerate lists. -/
theorem carryPowerCorrection_coboundary (p k : ℕ) [Fact p.Prime]
    (a b : Fin (2*k+3) → ZMod p) :
    (∑ i : Fin (2*k+3), (-1 : ZMod p)^i.val * carryPowerCorrection p k
      (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j))) =
    carryCupCoefficient p (k+1) b - carryCupCoefficient p (k+1) a := by
  let A := shiftVertexLabel p (2*k+2) a
  let B := shiftVertexLabel p (2*k+2) b
  let σ : OrderedJoinFace (2*k+2) (2*k+2) (ZMod p) := OrderedJoinFace.top (fun _ => 0)
  have hh := congrArg (fun z : OrderedJoinCochain (ZMod p) (ZMod p) (2*k+2) (2*k+2) => z σ)
    (evenCupPowerPrimitive_coboundary (ZMod p) (ZMod p) (2*k+2)
      (vertexCarryCochain p _ _ _ B) (vertexCarryCochain p _ _ _ A)
      (vertexCarryPrimitive p _ _ _ A B)
      (vertexCarry_sub_eq_coboundary p _ _ _ A B).symm
      (vertexCarry_closed p _ _ _ B) (vertexCarry_closed p _ _ _ A) k)
  rw [joinCoboundary_apply] at hh
  simp_rw [evenCupPowerPrimitive_vertexCarry_apply] at hh
  simp only [cochainDegreeEquiv_apply,Submodule.coe_sub,Pi.sub_apply] at hh
  simp_rw [evenCupPower_vertexCarry_apply] at hh
  convert hh using 1 <;> simp [A,B,σ,shiftVertexLabel,OrderedJoinFace.delete,OrderedJoinFace.top,OrderedJoinFace.castDegree,OrderIso.refl,Equiv.refl]

end AsymptoticSierksma
end
end PortTupleCarryCochains

/-! ### OrderedListBoundaryFormula -/
section PortOrderedListBoundaryFormula
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The recursive integral list boundary is exactly the signed deletion sum. -/
theorem orderedListBoundaryWord_ofFn {V : Type*} (n : ℕ) (w : Fin (n+1) → V) :
    orderedListBoundaryWord (List.ofFn w) =
      ∑ i : Fin (n+1), (-1 : ℤ)^i.val •
        Finsupp.single (List.ofFn (fun j : Fin n => w (i.succAbove j))) 1 := by
  induction n with
  | zero => simp [List.ofFn_succ,orderedListBoundaryWord]
  | succ n ih =>
    rw [List.ofFn_succ,orderedListBoundaryWord,ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.zero_succAbove,
      map_sum,map_smul]
    have he (i : Fin (n+1)) :
        List.ofFn (fun j : Fin (n+1) => w (i.succ.succAbove j)) =
          w 0 :: List.ofFn (fun j : Fin n => w (i.succAbove j).succ) := by
      rw [List.ofFn_succ]
      simp only [Fin.succ_succAbove_zero,Fin.succ_succAbove_succ]
    simp_rw [he,orderedListCone_single,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
    rw [Finset.sum_neg_distrib]
    exact sub_eq_add_neg _ _

/-- Evaluation of an arbitrary scalar list cochain on the genuine integral
boundary agrees with the finite signed face formula. -/
theorem eval_orderedListBoundaryWord_ofFn {V F : Type*} [CommRing F]
    (φ : List V → F) (n : ℕ) (w : Fin (n+1) → V) :
    Finsupp.linearCombination ℤ φ (orderedListBoundaryWord (List.ofFn w)) =
      ∑ i : Fin (n+1), (-1 : F)^i.val * φ (List.ofFn (fun j : Fin n => w (i.succAbove j))) := by
  rw [orderedListBoundaryWord_ofFn,map_sum]
  simp only [map_smul,Finsupp.linearCombination_single,one_smul,zsmul_eq_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one]

end AsymptoticSierksma
end
end PortOrderedListBoundaryFormula

/-! ### ListCarryCochains -/
section PortListCarryCochains
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Extend a homogeneous tuple cochain to actual lists by zero in other lengths. -/
def tupleListCochain {V F : Type*} [Zero F] (n : ℕ) (φ : (Fin n → V) → F) (l : List V) : F :=
  if h : l.length=n then φ (fun i => l.get ⟨i.val,by omega⟩) else 0

@[simp]
theorem tupleListCochain_ofFn {V F : Type*} [Zero F] (n : ℕ)
    (φ : (Fin n → V) → F) (w : Fin n → V) :
    tupleListCochain n φ (List.ofFn w) = φ w := by
  simp [tupleListCochain]

/-- The actual carry cup cochain on arbitrary ordered vertex lists. -/
def listCarryCochain {V : Type*} (p k : ℕ) (label : V → ZMod p) : List V → ZMod p :=
  tupleListCochain (2*k+1) (fun w => carryCupCoefficient p k (fun i => label (w i)))

/-- The explicit least-lift/AW correction on arbitrary ordered vertex lists. -/
def listCarryPrimitive {V : Type*} (p k : ℕ) (a b : V → ZMod p) : List V → ZMod p :=
  tupleListCochain (2*k+2) (fun w => carryPowerCorrection p k
    (fun i => a (w i)) (fun i => b (w i)))

/-- Integer-chain evaluation of a scalar cochain. -/
def evalListCochain {V F : Type*} [AddCommGroup F] (φ : List V → F) : OrderedListChain V →ₗ[ℤ] F :=
  Finsupp.linearCombination ℤ φ

/-- The actual signed integral boundary pairs to zero with the carry cup
cochain on every vertex tuple, including all degenerate ones. -/
theorem listCarryCochain_cocycle_ofFn {V : Type*} (p k : ℕ) [Fact p.Prime]
    (label : V → ZMod p) (w : Fin (2*k+2) → V) :
    evalListCochain (listCarryCochain p k label)
      (orderedListBoundaryWord (List.ofFn w)) = 0 := by
  rw [evalListCochain,eval_orderedListBoundaryWord_ofFn]
  simp only [listCarryCochain,tupleListCochain_ofFn]
  exact carryCupCoefficient_cocycle p k (fun i => label (w i))

/-- Naturality is a genuine list-cochain coboundary equality, evaluated
against the actual integral alternating boundary, with an explicit primitive. -/
theorem listCarryPrimitive_coboundary_ofFn {V : Type*} (p k : ℕ) [Fact p.Prime]
    (a b : V → ZMod p) (w : Fin (2*k+3) → V) :
    evalListCochain (listCarryPrimitive p k a b)
      (orderedListBoundaryWord (List.ofFn w)) =
    listCarryCochain p (k+1) b (List.ofFn w) - listCarryCochain p (k+1) a (List.ofFn w) := by
  rw [evalListCochain,eval_orderedListBoundaryWord_ofFn]
  simp only [listCarryPrimitive,tupleListCochain_ofFn,listCarryCochain]
  convert carryPowerCorrection_coboundary p k (fun i => a (w i)) (fun i => b (w i)) using 1

/-- Homogeneous arbitrary lists can be recovered from their actual entries. -/
theorem exists_ofFn_of_length {V : Type*} {n : ℕ} (l : List V) (hl : l.length=n) :
    ∃ w : Fin n → V, List.ofFn w=l := by
  subst n
  exact ⟨l.get, List.ofFn_get l⟩

/-- Carry closure for arbitrary lists of the relevant degree; repeated
vertices and arbitrary order are allowed. -/
theorem listCarryCochain_cocycle {V : Type*} (p k : ℕ) [Fact p.Prime]
    (label : V → ZMod p) (l : List V) (hl : l.length=2*k+2) :
    evalListCochain (listCarryCochain p k label) (orderedListBoundaryWord l) = 0 := by
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  exact listCarryCochain_cocycle_ofFn p k label w

/-- Explicit carry naturality for arbitrary lists of the relevant degree. -/
theorem listCarryPrimitive_coboundary {V : Type*} (p k : ℕ) [Fact p.Prime]
    (a b : V → ZMod p) (l : List V) (hl : l.length=2*k+3) :
    evalListCochain (listCarryPrimitive p k a b) (orderedListBoundaryWord l) =
      listCarryCochain p (k+1) b l - listCarryCochain p (k+1) a l := by
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  exact listCarryPrimitive_coboundary_ofFn p k a b w

end AsymptoticSierksma
end
end PortListCarryCochains

/-! ### ListCarryEquivariance -/
section PortListCarryEquivariance
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

theorem carryCupCoefficient_translate (p k : ℕ) (c : Fin (2*k+1) → ZMod p) (t : ZMod p) :
    carryCupCoefficient p k (fun i => c i+t) = carryCupCoefficient p k c := by
  unfold carryCupCoefficient
  apply Finset.prod_congr rfl
  intro i hi
  exact carry_translate p _ _ _ t

/-- The explicit tuple primitive is invariant when both choices of labels
translate together. -/
theorem carryPowerCorrection_translate (p k : ℕ)
    (a b : Fin (2*k+2) → ZMod p) (t : ZMod p) :
    carryPowerCorrection p k (fun i => a i+t) (fun i => b i+t) = carryPowerCorrection p k a b := by
  induction k with
  | zero => exact carryCorrection_translate p _ _ _ _ t
  | succ k ih =>
    simp only [carryPowerCorrection,carryCorrection_translate,carry_translate]
    apply congrArg₂ (·+·)
    · congr 1
      exact carryCupCoefficient_translate p (k+1) (tupleSegment b 1 (2*(k+1)) (by omega)) t
    · congr 1
      exact ih (tupleSegment a 2 (2*k+1) (by omega)) (tupleSegment b 2 (2*k+1) (by omega))

/-- Pullback along a vertex map respects the carry list cochain whenever
its labels agree up to one common translation. -/
theorem listCarryCochain_map {V W : Type*} (p k : ℕ)
    (a : V → ZMod p) (b : W → ZMod p) (f : V → W) (t : ZMod p)
    (h : ∀ v, b (f v)=a v+t) (l : List V) :
    listCarryCochain p k b (l.map f) = listCarryCochain p k a l := by
  by_cases hl : l.length=2*k+1
  · obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
    simp only [List.map_ofFn,listCarryCochain,tupleListCochain_ofFn,Function.comp_apply,h]
    exact carryCupCoefficient_translate p k _ t
  · simp [listCarryCochain,tupleListCochain,hl]

/-- The actual least-lift primitive descends to invariant orbit cochains
under a simultaneous equivariant change of both label functions. -/
theorem listCarryPrimitive_map {V W : Type*} (p k : ℕ)
    (a a' : V → ZMod p) (b b' : W → ZMod p) (f : V → W) (t : ZMod p)
    (ha : ∀ v, b (f v)=a v+t) (hb : ∀ v, b' (f v)=a' v+t) (l : List V) :
    listCarryPrimitive p k b b' (l.map f) = listCarryPrimitive p k a a' l := by
  by_cases hl : l.length=2*k+2
  · obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
    simp only [List.map_ofFn,listCarryPrimitive,tupleListCochain_ofFn,Function.comp_apply,ha,hb]
    exact carryPowerCorrection_translate p k _ _ t
  · simp [listCarryPrimitive,tupleListCochain,hl]

/-- Arbitrary equivariant vertex labels define an invariant carry list cochain. -/
theorem listCarryCochain_equivariant {G V : Type*} [AddGroup G] [AddAction G V]
    (p k : ℕ) (χ : G →+ ZMod p) (a : V → ZMod p)
    (ha : ∀ g v, a (g +ᵥ v)=a v+χ g) (g : G) (l : List V) :
    listCarryCochain p k a (l.map (fun v => g +ᵥ v)) = listCarryCochain p k a l :=
  listCarryCochain_map p k a a _ (χ g) (ha g) l

/-- The naturality primitive is itself an actual invariant list cochain
for arbitrary equivariant vertex labels through the same character. -/
theorem listCarryPrimitive_equivariant {G V : Type*} [AddGroup G] [AddAction G V]
    (p k : ℕ) (χ : G →+ ZMod p) (a b : V → ZMod p)
    (ha : ∀ g v, a (g +ᵥ v)=a v+χ g) (hb : ∀ g v, b (g +ᵥ v)=b v+χ g)
    (g : G) (l : List V) :
    listCarryPrimitive p k a b (l.map (fun v => g +ᵥ v)) = listCarryPrimitive p k a b l :=
  listCarryPrimitive_map p k a b a b _ (χ g) (ha g) (hb g) l

end AsymptoticSierksma
end
end PortListCarryEquivariance

/-! ### TargetFaceLabels -/
section PortTargetFaceLabels
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- Every actual target simplex remains proper in each block after color translation. -/
theorem boundaryJoinComplex_smul (B C : Type*) [AddCommGroup C] [DecidableEq B]
    [DecidableEq C] (g : Multiplicative C) (s : Finset (B × C))
    (hs : s ∈ boundaryJoinComplex B C) : g • s ∈ boundaryJoinComplex B C := by
  refine ⟨Finset.smul_finset_nonempty.mpr hs.1, ?_⟩
  intro b
  obtain ⟨c,hc⟩ := hs.2 b
  refine ⟨g.toAdd+c, ?_⟩
  intro hm
  obtain ⟨v,hv,he⟩ := Finset.mem_smul_finset.mp hm
  apply hc
  have hvb : v=(b,c) := by
    apply MulAction.injective g
    simpa only [colorVertex_smul] using he
  simpa only [hvb] using hv

/-- The action on target face vertices is the genuine induced face action. -/
instance primeTargetFaceAction (p : ℕ) (B : Type*) [DecidableEq B] :
    MulAction (Multiplicative (ZMod p)) (BarycentricVertex (boundaryJoinComplex B (ZMod p))) :=
  barycentricVertexMulAction _ (boundaryJoinComplex_smul B (ZMod p))

/-- Actual prime target faces have trivial stabilizers for this action. -/
theorem boundaryJoinComplex_face_free (p : ℕ) [Fact p.Prime]
    (B : Type*) [Fintype B] [DecidableEq B]
    (g : Multiplicative (ZMod p)) (s : Finset (B × ZMod p))
    (hs : s ∈ boundaryJoinComplex B (ZMod p)) (hfix : g • s=s) : g=1 := by
  have hz := prime_target_face_free p B ⟨s,hs⟩ g.toAdd (by
    intro bc hbc
    have hm := Finset.smul_mem_smul_finset (a:=g) hbc
    rw [hfix] at hm
    simpa only [colorVertex_smul,add_comm] using hm)
  exact congrArg Multiplicative.ofAdd hz

/-- A color label on actual target faces, obtained by choosing a contained
vertex equivariantly. No root, cut, or cohomology hypothesis is imposed. -/
theorem exists_prime_target_face_label (p : ℕ) [Fact p.Prime]
    (B : Type*) [Fintype B] [DecidableEq B] :
    ∃ label : BarycentricVertex (boundaryJoinComplex B (ZMod p)) → ZMod p,
      ∀ (g : Multiplicative (ZMod p)) s, label (g • s)=label s+g.toAdd := by
  obtain ⟨L,hL,hLeq⟩ := exists_equivariant_face_selector
    (boundaryJoinComplex B (ZMod p)) (boundaryJoinComplex_smul B (ZMod p))
    (boundaryJoinComplex_face_free p B)
  refine ⟨fun s => (L s).2, ?_⟩
  intro g s
  simpa only [colorVertex_smul,add_comm] using congrArg Prod.snd (hLeq g s)

/-- The barycentric image of a simplicial vertex selector is an actual
nonempty target face, including when several source vertices have one image. -/
def selectorFaceImage {V B C : Type*} [DecidableEq B] [DecidableEq C]
    (K : PreAbstractSimplicialComplex V) (a : V → B × C)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B C) :
    BarycentricVertex K → BarycentricVertex (boundaryJoinComplex B C) :=
  fun s => ⟨s.val.image a,ha s.val s.property⟩

/-- Simplicial image preserves inclusion of faces. -/
theorem selectorFaceImage_mono {V B C : Type*} [DecidableEq B] [DecidableEq C]
    (K : PreAbstractSimplicialComplex V) (a : V → B × C)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B C)
    (s t : BarycentricVertex K) (hst : s.val ⊆ t.val) :
    (selectorFaceImage K a ha s).val ⊆ (selectorFaceImage K a ha t).val :=
  Finset.image_subset_image hst

/-- A full descending source face chain has zero target carry coefficient,
using only the proven target cardinal bound. -/
theorem selectorFaceImage_carry_zero {V B : Type*} [DecidableEq B] [Fintype B]
    (p k : ℕ) [NeZero p] (hdim : 2*k=Fintype.card B*(p-1))
    (K : PreAbstractSimplicialComplex V) (a : V → B × ZMod p)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod p))
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod p)) → ZMod p)
    (s : Fin (2*k+1) → BarycentricVertex K) (hs : Antitone (fun i => (s i).val)) :
    carryCupCoefficient p k (fun i => label (selectorFaceImage K a ha (s i))) = 0 := by
  exact prime_target_antitone_chain_carry_eq_zero p k B hdim label
    (fun i => selectorFaceImage K a ha (s i))
    (fun i j hij => selectorFaceImage_mono K a ha _ _ (hs hij))

/-- Equivariance of the actual barycentric image map. -/
theorem selectorFaceImage_equivariant {V B : Type*} [DecidableEq V] [DecidableEq B]
    (p : ℕ) [MulAction (Multiplicative (ZMod p)) V]
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀ g : Multiplicative (ZMod p), ∀ s ∈ K, g • s ∈ K)
    (a : V → B × ZMod p)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod p))
    (haeq : ∀ (g : Multiplicative (ZMod p)) v, a (g • v)=g • a v) :
    letI := barycentricVertexMulAction K hK
    ∀ (g : Multiplicative (ZMod p)) s,
      selectorFaceImage K a ha (g • s)=g • selectorFaceImage K a ha s := by
  letI := barycentricVertexMulAction K hK
  intro g s
  apply Subtype.ext
  change (g • s.val).image a = g • (s.val.image a)
  simp only [Finset.smul_finset_def,Finset.image_image]
  congr 1
  funext v
  exact haeq g v

/-- The pulled-back target label is an actual equivariant source face label. -/
theorem selectorFaceLabel_equivariant {V B : Type*} [DecidableEq V] [DecidableEq B]
    (p : ℕ) [MulAction (Multiplicative (ZMod p)) V]
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀ g : Multiplicative (ZMod p), ∀ s ∈ K, g • s ∈ K)
    (a : V → B × ZMod p)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod p))
    (haeq : ∀ (g : Multiplicative (ZMod p)) v, a (g • v)=g • a v)
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod p)) → ZMod p)
    (heq : ∀ (g : Multiplicative (ZMod p)) s, label (g • s)=label s+g.toAdd) :
    letI := barycentricVertexMulAction K hK
    ∀ (g : Multiplicative (ZMod p)) s,
      label (selectorFaceImage K a ha (g • s))=label (selectorFaceImage K a ha s)+g.toAdd := by
  letI := barycentricVertexMulAction K hK
  intro g s
  rw [selectorFaceImage_equivariant p K hK a ha haeq,heq]

end AsymptoticSierksma
end
end PortTargetFaceLabels

/-! ### ListCochainChains -/
section PortListCochainChains
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A scalar linear map vanishes on a supported chain once it vanishes on
every supported unit generator. -/
theorem listChainMap_zero_of_supported {V M : Type*} [AddCommGroup M]
    (L : OrderedListChain V →ₗ[ℤ] M) (P : Set (List V))
    (z : OrderedListChain V) (hz : z∈Finsupp.supported ℤ ℤ P)
    (h : ∀ l∈P, L (Finsupp.single l 1)=0) : L z=0 := by
  classical
  have he : z=∑ l∈z.support, z l • Finsupp.single l 1 := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single z).symm
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro l hl
  rw [map_smul,h l ((Finsupp.mem_supported ℤ z).mp hz hl),smul_zero]

/-- Equality of scalar maps on all generators in the actual support. -/
theorem listChainMaps_eq_of_supported {V M : Type*} [AddCommGroup M]
    (L R : OrderedListChain V →ₗ[ℤ] M) (P : Set (List V))
    (z : OrderedListChain V) (hz : z∈Finsupp.supported ℤ ℤ P)
    (h : ∀ l∈P, L (Finsupp.single l 1)=R (Finsupp.single l 1)) : L z=R z := by
  apply sub_eq_zero.mp
  exact listChainMap_zero_of_supported (L-R) P z hz (by intro l hl; simp [h l hl])

@[simp] theorem evalListCochain_single {V M : Type*} [AddCommGroup M]
    (φ : List V → M) (l : List V) (a : ℤ) :
    evalListCochain φ (Finsupp.single l a) = a • φ l := by
  simp [evalListCochain]

/-- Actual carry closure on every homogeneous integral list chain. -/
theorem listCarryCochain_chain_cocycle {V : Type*} (p k : ℕ) [Fact p.Prime]
    (label : V → ZMod p) (z : OrderedListChain V)
    (hz : z∈Finsupp.supported ℤ ℤ {l | l.length=2*k+2}) :
    evalListCochain (listCarryCochain p k label) (orderedListBoundary V z)=0 := by
  apply listChainMap_zero_of_supported
    ((evalListCochain (listCarryCochain p k label)).comp (orderedListBoundary V)) _ z hz
  intro l hl
  simpa using listCarryCochain_cocycle p k label l hl

/-- The explicit naturality primitive is a genuine scalar cochain identity
on every homogeneous integral list chain. -/
theorem listCarryPrimitive_chain_coboundary {V : Type*} (p k : ℕ) [Fact p.Prime]
    (a b : V → ZMod p) (z : OrderedListChain V)
    (hz : z∈Finsupp.supported ℤ ℤ {l | l.length=2*k+3}) :
    evalListCochain (listCarryPrimitive p k a b) (orderedListBoundary V z)=
      evalListCochain (listCarryCochain p (k+1) b) z -
      evalListCochain (listCarryCochain p (k+1) a) z := by
  apply listChainMaps_eq_of_supported
    ((evalListCochain (listCarryPrimitive p k a b)).comp (orderedListBoundary V))
    (evalListCochain (listCarryCochain p (k+1) b)-evalListCochain (listCarryCochain p (k+1) a))
    _ z hz
  intro l hl
  simpa using listCarryPrimitive_coboundary p k a b l hl

end AsymptoticSierksma
end
end PortListCochainChains

/-! ### TargetCellCarry -/
section PortTargetCellCarry
noncomputable section
namespace AsymptoticSierksma

/-- Actual descending subdivision words, converted to genuine face vertices,
have zero target carry cup value in the counted top degree. -/
theorem targetCarry_barycentricWord_zero {V B : Type*} [Fintype V] [DecidableEq B] [Fintype B]
    (p k : ℕ) [NeZero p] (hdim : 2*k=Fintype.card B*(p-1))
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → B × ZMod p)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod p))
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod p)) → ZMod p)
    (S : Finset V) (hS : S∈K) (w : List (Finset V))
    (hw : IsBarycentricWord S (2*k+1) w) :
    listCarryCochain p k (fun s => label (selectorFaceImage K a ha s))
      (w.map (faceVertex K fallback)) = 0 := by
  classical
  obtain ⟨v,rfl⟩ := exists_ofFn_of_length w hw.1
  have hv (i) : v i∈K := barycentricWord_faces_valid K S hS _ _ hw _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp only [List.map_ofFn,listCarryCochain,tupleListCochain_ofFn,Function.comp_apply]
  apply selectorFaceImage_carry_zero p k hdim K a ha label
  intro i j hij
  simp only [faceVertex_val K fallback _ (hv _)]
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact Finset.Subset.refl _
  · exact (List.pairwise_ofFn.mp hw.2.1 hij).le

/-- The actual signed barycentric subdivision map is annihilated by the
actual target carry cup cochain. All lists in its support are handled,
including selector images with repeated faces. -/
theorem targetCarry_cellBarycentricChainMap_zero {V B : Type*}
    [Fintype V] [DecidableEq B] [Fintype B]
    (p k : ℕ) [NeZero p] (hdim : 2*k=Fintype.card B*(p-1))
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → B × ZMod p)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod p))
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod p)) → ZMod p)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K (2*k+1)) :
    evalListCochain (listCarryCochain p k (fun s => label (selectorFaceImage K a ha s)))
      (cellBarycentricChainMap K fallback (2*k+1) z) = 0 := by
  classical
  let φ := listCarryCochain p k (fun s => label (selectorFaceImage K a ha s))
  apply listChainMap_zero_of_supported
    ((evalListCochain φ).comp (cellBarycentricChainMap K fallback (2*k+1)))
    {l | l.length=2*k+1 ∧ IsOrderedComplexWord K l} z hz
  intro l hl
  simp only [LinearMap.comp_apply,cellBarycentricChainMap,barycentricChainMap_single,one_smul]
  apply listChainMap_zero_of_supported
    ((evalListCochain φ).comp (orderedListChainMap (faceVertex K fallback)))
    {w | IsBarycentricWord l.toFinset (2*k+1) w} _
    (barycentricChainWord_supported (2*k+1) l hl.1 hl.2.1)
  intro w hw
  simp only [LinearMap.comp_apply,orderedListChainMap_single,evalListCochain_single,one_smul]
  apply targetCarry_barycentricWord_zero p k hdim K fallback a ha label l.toFinset _ w hw
  rcases hl.2.2 with he | hface
  · have hh := hl.1
    simp only [he,List.length_nil] at hh
    omega
  · exact hface

end AsymptoticSierksma
end
end PortTargetCellCarry

/-! ### FineStageCarryPrimitive -/
section PortFineStageCarryPrimitive
/-!
# The explicit primitive on a sufficiently fine subdivision

A genuine simplicial selector into the finite target makes its target carry
cochain vanish on the actual signed subdivision. The checked least-lift
naturality correction therefore supplies the required primitive there.
-/


noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- Evaluation of a pulled-back list cochain is evaluation after the actual
linear map on integral chains. -/
theorem evalListCochain_vertexMap {V W M : Type*} [AddCommGroup M]
    (φ : List W → M) (a : V → W) (z : OrderedListChain V) :
    evalListCochain φ (orderedListChainMap a z) =
      evalListCochain (fun l => φ (l.map a)) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l c => simp

/-- The carry cochain itself pulls back along vertex maps without any
injectivity or ordering assumption. -/
theorem evalListCarry_vertexMap {V W : Type*} (p k : ℕ)
    (label : W → ZMod p) (a : V → W) (z : OrderedListChain V) :
    evalListCochain (listCarryCochain p k label) (orderedListChainMap a z) =
      evalListCochain (listCarryCochain p k (fun v => label (a v))) z := by
  rw [evalListCochain_vertexMap]
  congr 2
  funext l
  exact listCarryCochain_map p k (fun v => label (a v)) label a 0
    (fun v => (add_zero _).symm) l

/-- The explicit correction evaluated on the boundary of the genuine
subdivision equals the original carry evaluated after its chosen vertex map.
The dimension hypothesis is the exact finite target dimension. -/
theorem fineStage_carry_primitive {V B : Type*} [Fintype V] [DecidableEq B] [Fintype B]
    (p k : ℕ) [Fact p.Prime] (hdim : 2*(k+1)=Fintype.card B*(p-1))
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → B × ZMod p)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod p))
    (targetLabel : BarycentricVertex (boundaryJoinComplex B (ZMod p)) → ZMod p)
    (sourceLabel : V → ZMod p) (L : BarycentricVertex K → V)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K (2*(k+1)+1)) :
    evalListCochain (listCarryCochain p (k+1) sourceLabel)
      (orderedListChainMap L (cellBarycentricChainMap K fallback (2*(k+1)+1) z)) =
    evalListCochain (listCarryPrimitive p k
      (fun s => targetLabel (selectorFaceImage K a ha s)) (fun s => sourceLabel (L s)))
      (orderedListBoundary (BarycentricVertex K)
        (cellBarycentricChainMap K fallback (2*(k+1)+1) z)) := by
  classical
  letI : Fintype (BarycentricVertex K) := Fintype.ofFinite _
  rw [evalListCarry_vertexMap]
  have hsupport := cellBarycentricChainMap_supported K fallback (2*(k+1)+1) z hz
  have hhom : cellBarycentricChainMap K fallback (2*(k+1)+1) z ∈
      Finsupp.supported ℤ ℤ {l | l.length=2*k+3} := by
    apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_) hsupport
    intro l hl
    have hh := hl.1
    change l.length=2*k+3
    change l.length=2*(k+1)+1 at hh
    omega
  have h := listCarryPrimitive_chain_coboundary p k
    (fun s => targetLabel (selectorFaceImage K a ha s)) (fun s => sourceLabel (L s)) _ hhom
  rw [targetCarry_cellBarycentricChainMap_zero p (k+1) hdim K fallback a ha targetLabel z hz,
    sub_zero] at h
  exact h.symm

/-- The explicit fine-stage correction is invariant when its two actual
face labels translate equivariantly. -/
theorem fineStage_carry_primitive_invariant {G V : Type*} [Group G] [MulAction G V]
    (p k : ℕ) (χ : G → ZMod p) (a b : V → ZMod p)
    (ha : ∀ g v, a (g • v)=a v+χ g) (hb : ∀ g v, b (g • v)=b v+χ g)
    (g : G) (z : OrderedListChain V) :
    evalListCochain (listCarryPrimitive p k a b) (orderedListChainMap (g • ·) z) =
      evalListCochain (listCarryPrimitive p k a b) z := by
  rw [evalListCochain_vertexMap]
  congr 2
  funext l
  exact listCarryPrimitive_map p k a b a b (g • ·) (χ g) (ha g) (hb g) l

end AsymptoticSierksma
end
end PortFineStageCarryPrimitive

/-! ### ListCarryGlobal -/
section PortListCarryGlobal
noncomputable section
namespace AsymptoticSierksma

/-- The homogeneous zero extension is closed on every list, in every length. -/
theorem listCarryCochain_cocycle_all {V : Type*} (p k : ℕ) [Fact p.Prime]
    (label : V → ZMod p) (l : List V) :
    evalListCochain (listCarryCochain p k label) (orderedListBoundaryWord l)=0 := by
  by_cases hl : l.length=2*k+2
  · exact listCarryCochain_cocycle p k label l hl
  · apply listChainMap_zero_of_supported _
      {m | m.length+1=l.length ∧ m.Sublist l} _ (orderedListBoundaryWord_sublist l)
    intro m hm
    have hn : m.length≠2*k+1 := by have := hm.1; omega
    simp [listCarryCochain,tupleListCochain,hn]

/-- The actual least-lift correction is a coboundary identity on every list,
with no length or nondegeneracy assumption. -/
theorem listCarryPrimitive_coboundary_all {V : Type*} (p k : ℕ) [Fact p.Prime]
    (a b : V → ZMod p) (l : List V) :
    evalListCochain (listCarryPrimitive p k a b) (orderedListBoundaryWord l)=
      listCarryCochain p (k+1) b l-listCarryCochain p (k+1) a l := by
  by_cases hl : l.length=2*k+3
  · exact listCarryPrimitive_coboundary p k a b l hl
  · have hz : evalListCochain (listCarryPrimitive p k a b) (orderedListBoundaryWord l)=0 := by
      apply listChainMap_zero_of_supported _
        {m | m.length+1=l.length ∧ m.Sublist l} _ (orderedListBoundaryWord_sublist l)
      intro m hm
      have hn : m.length≠2*k+2 := by have := hm.1; omega
      simp [listCarryPrimitive,tupleListCochain,hn]
    have hn : l.length≠2*(k+1)+1 := by omega
    simpa [listCarryCochain,tupleListCochain,hn] using hz

/-- Carry closure is equality of genuine linear maps on the full integral
ordered-list chain module. -/
theorem listCarryCochain_comp_boundary {V : Type*} (p k : ℕ) [Fact p.Prime]
    (label : V → ZMod p) :
    (evalListCochain (listCarryCochain p k label)).comp (orderedListBoundary V)=0 := by
  ext l
  simp [Finsupp.lsingle_apply,listCarryCochain_cocycle_all]

/-- Exact naturality in the full ordered-list cochain complex, including all
degenerate lists, with the explicit least-lift/AW primitive. -/
theorem listCarryPrimitive_comp_boundary {V : Type*} (p k : ℕ) [Fact p.Prime]
    (a b : V → ZMod p) :
    (evalListCochain (listCarryPrimitive p k a b)).comp (orderedListBoundary V)=
      evalListCochain (listCarryCochain p (k+1) b)-evalListCochain (listCarryCochain p (k+1) a) := by
  ext l
  simp [Finsupp.lsingle_apply,listCarryPrimitive_coboundary_all]

/-- Cochain evaluation commutes with the actual chain map of a vertex map. -/
theorem evalListCochain_comp_chainMap {V W M : Type*} [AddCommGroup M]
    (φ : List W → M) (f : V → W) :
    (evalListCochain φ).comp (orderedListChainMap f)=evalListCochain (fun l => φ (l.map f)) := by
  ext l
  simp

end AsymptoticSierksma
end
end PortListCarryGlobal

/-! ### EquivariantCarryDescent -/
section PortEquivariantCarryDescent
/-! An actual finite equivariant subdivision and target carry vanishing give
an invariant primitive on the original complex by one explicit cone homotopy. -/


noncomputable section
namespace AsymptoticSierksma

/-- Actual chain maps commute with an equivariant vertex map. -/
theorem orderedListChainMap_intertwine {G V W : Type*} [Group G]
    [MulAction G V] [MulAction G W] (L : W → V)
    (hL : ∀ (g : G) w, L (g • w)=g • L w) (g : G) (z : OrderedListChain W) :
    orderedListChainMap (g • ·) (orderedListChainMap L z) =
      orderedListChainMap L (orderedListChainMap (g • ·) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l c =>
    simp only [orderedListChainMap_single,List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    exact (hL g v).symm

/-- General algebraic descent for a genuine augmented equivariant chain map.
Every hypothesis concerns explicit maps, chains, or labels; the resulting
primitive is built from the checked least-lift correction and cone homotopy. -/
theorem equivariant_carry_primitive_of_subdivision
    {V W : Type*} [Fintype V] [Inhabited V]
    (p k : ℕ) [Fact p.Prime]
    [MulAction (Multiplicative (ZMod p)) V] [MulAction (Multiplicative (ZMod p)) W]
    (K : PreAbstractSimplicialComplex V)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀ n z, orderedListBoundary W (T (n+1) z)=T n (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀ (g : Multiplicative (ZMod p)) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀ (g : Multiplicative (ZMod p)) w,L (g • w)=g • L w)
    (sourceLabel : V → ZMod p) (targetLabel : W → ZMod p)
    (hsource : ∀ (g : Multiplicative (ZMod p)) v,sourceLabel (g • v)=sourceLabel v+g.toAdd)
    (htarget : ∀ (g : Multiplicative (ZMod p)) w,targetLabel (g • w)=targetLabel w+g.toAdd)
    (hzero : ∀ z, z∈orderedComplexChains K (2*(k+1)+1) →
      evalListCochain (listCarryCochain p (k+1) targetLabel) (T (2*(k+1)+1) z)=0) :
    ∃ Φ : OrderedListChain V →ₗ[ℤ] ZMod p,
      (∀ (g : Multiplicative (ZMod p)) z, z∈orderedComplexChains K (2*(k+1)) →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      ∀ z, z∈orderedComplexChains K (2*(k+1)+1) →
        evalListCochain (listCarryCochain p (k+1) sourceLabel) z =
          Φ (orderedListBoundary V z) := by
  let A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
    fun n => (orderedListChainMap L).comp (T n)
  let u := evalListCochain (listCarryCochain p (k+1) sourceLabel)
  let ψ := evalListCochain (listCarryPrimitive p k targetLabel (fun w => sourceLabel (L w)))
  have hA : ∀ n z, orderedListBoundary V (A (n+1) z)=A n (orderedListBoundary V z) := by
    intro n z
    change orderedListBoundary V (orderedListChainMap L (T (n+1) z)) = _
    rw [←orderedListChainMap_boundary,hT]
    rfl
  have hAaug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1 := by
    simp [A,hTaug]
  have hAeq : ∀ (g : Multiplicative (ZMod p)) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (A n z)=A n (orderedListChainMap (g • ·) z) := by
    intro g n z hz
    change orderedListChainMap (g • ·) (orderedListChainMap L (T n z)) = _
    rw [orderedListChainMap_intertwine L hL,hTeq g n z hz]
    rfl
  have huclosed : ∀ y,u (orderedListBoundary V y)=0 := by
    intro y
    exact LinearMap.congr_fun (listCarryCochain_comp_boundary p (k+1) sourceLabel) y
  have hueq : ∀ (g : Multiplicative (ZMod p)) z,u (orderedListChainMap (g • ·) z)=u z := by
    intro g z
    dsimp only [u]
    rw [evalListCochain_vertexMap]
    congr 2
    funext l
    exact listCarryCochain_map p (k+1) sourceLabel sourceLabel _ g.toAdd (hsource g) l
  have hψeq : ∀ (g : Multiplicative (ZMod p)) z,ψ (orderedListChainMap (g • ·) z)=ψ z := by
    intro g z
    exact fineStage_carry_primitive_invariant p k Multiplicative.toAdd targetLabel
      (fun w => sourceLabel (L w)) htarget
      (fun g w => by rw [hL,hsource]) g z
  refine ⟨carrierDescendedPrimitive A firstListAnchor T u ψ (2*(k+1)),?_,?_⟩
  · intro g z hz
    have hh := firstVertexHomotopy_natural_on_complex K A A (g • ·)
      (hAeq g) (2*(k+1)) z hz
    simp only [carrierDescendedPrimitive,LinearMap.sub_apply,LinearMap.comp_apply]
    rw [←hTeq g _ z hz,hψeq,←hh,hueq]
  · intro z hz
    apply carrierHomotopy_primitive_descent_on_complex K A firstListAnchor hA hAaug
      T hT (2*(k+1)) u ψ huclosed z hz
    have hnat := LinearMap.congr_fun (listCarryPrimitive_comp_boundary p k targetLabel
      (fun w => sourceLabel (L w))) (T (2*(k+1)+1) z)
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,hzero z hz,sub_zero] at hnat
    change u (orderedListChainMap L (T (2*(k+1)+1) z)) = _
    rw [show u = evalListCochain (listCarryCochain p (k+1) sourceLabel) from rfl,
      evalListCarry_vertexMap]
    exact hnat.symm

end AsymptoticSierksma
end
end PortEquivariantCarryDescent

/-! ### UniformCupFamily -/
section PortUniformCupFamily
noncomputable section
namespace AsymptoticSierksma
theorem OrderedJoinFace.segment_full {N q r : ℕ} {H : Type*}
    (σ : OrderedJoinFace N q H) (h : q=r) :
    σ.segment 0 r (by omega)=σ.castDegree h := by
  subst r
  exact OrderedJoinFace.segment_self σ _

variable (F H : Type*) [Field F] [AddCommGroup H] (N e : ℕ)

/-- An ordered finite family of positive-degree cup factors. The predecessor
degree e treats both sign factors (e=0) and carry factors (e=1). -/
def uniformCupFamily : (n : ℕ) → (Fin n → OrderedJoinCochain F H N (e+1)) →
    OrderedJoinCochain F H N ((e+1)*n)
  | 0, _ => ⟨fun _ => 1,by intro σ t; rfl⟩
  | n+1,u => cochainDegreeEquiv F H N (by simp only [Nat.mul_succ]; omega)
      (orderedCup F H (u 0) (uniformCupFamily n (fun i => u i.succ)))

set_option synthInstance.maxHeartbeats 180000 in
/-- A finite ordered product of actual cocycles is closed. -/
theorem uniformCupFamily_closed (n : ℕ) (u : Fin n → OrderedJoinCochain F H N (e+1))
    (hu : ∀ i, joinCoboundary F H N (e+1) (u i)=0) :
    joinCoboundary F H N ((e+1)*n) (uniformCupFamily F H N e n u)=0 := by
  induction n with
  | zero =>
    apply Subtype.ext
    funext σ
    simp [joinCoboundary_apply,uniformCupFamily,Fin.sum_univ_succ]
  | succ n ih =>
    rw [uniformCupFamily,joinCoboundary_degreeEquiv,
      orderedCup_cocycle F H _ _ (hu 0) (ih _ (fun i => hu i.succ)),map_zero]

/-- The explicit finite transgression replaces the first factor, then
continues in order; the full degree sign is retained. -/
def uniformCupFamilyPrimitive : (n : ℕ) →
    (Fin (n+1) → OrderedJoinCochain F H N (e+1)) →
    (Fin (n+1) → OrderedJoinCochain F H N (e+1)) →
    (Fin (n+1) → OrderedJoinCochain F H N e) →
    OrderedJoinCochain F H N ((e+1)*n+e)
  | 0,_,_,a => cochainDegreeEquiv F H N (by simp) (a 0)
  | n+1,u,v,a => cochainDegreeEquiv F H N (by simp only [Nat.mul_succ]; omega)
      (orderedCupPrimitive F H (a 0) (v 0)
        (uniformCupFamilyPrimitive n (fun i => u i.succ) (fun i => v i.succ) (fun i => a i.succ))
        (cochainDegreeEquiv F H N (by simp only [Nat.mul_succ]; omega)
          (uniformCupFamily F H N e (n+1) (fun i => u i.succ))))

set_option synthInstance.maxHeartbeats 180000 in
/-- Exact finite cup-product transgression, with independently chosen
primitives for the factors and no extra factorwise invariance premise. -/
theorem uniformCupFamilyPrimitive_coboundary (n : ℕ)
    (u v : Fin (n+1) → OrderedJoinCochain F H N (e+1))
    (a : Fin (n+1) → OrderedJoinCochain F H N e)
    (ha : ∀ i, joinCoboundary F H N e (a i)=u i-v i)
    (hu : ∀ i, joinCoboundary F H N (e+1) (u i)=0)
    (hv : ∀ i, joinCoboundary F H N (e+1) (v i)=0) :
    joinCoboundary F H N ((e+1)*n+e) (uniformCupFamilyPrimitive F H N e n u v a)=
      cochainDegreeEquiv F H N (by simp only [Nat.mul_succ]; omega)
        (uniformCupFamily F H N e (n+1) u-uniformCupFamily F H N e (n+1) v) := by
  induction n with
  | zero =>
    rw [uniformCupFamilyPrimitive,joinCoboundary_degreeEquiv,ha]
    apply Subtype.ext
    funext σ
    simp only [map_sub,Submodule.coe_sub,Pi.sub_apply,uniformCupFamily,
      cochainDegreeEquiv_apply,orderedCup_apply,OrderedJoinFace.segment_castDegree]
    have hs := OrderedJoinFace.segment_full σ (by simp : (e+1)*0+e+1=e+1)
    simpa only [hs,OrderedJoinFace.castDegree,mul_one]
  | succ n ih =>
    rw [uniformCupFamilyPrimitive,joinCoboundary_degreeEquiv]
    have h := orderedCupPrimitive_coboundary_eq F H (a 0) (u 0) (v 0)
      (uniformCupFamilyPrimitive F H N e n (fun i => u i.succ) (fun i => v i.succ) (fun i => a i.succ))
      (cochainDegreeEquiv F H N (by simp only [Nat.mul_succ]; omega)
        (uniformCupFamily F H N e (n+1) (fun i => u i.succ)))
      (cochainDegreeEquiv F H N (by simp only [Nat.mul_succ]; omega)
        (uniformCupFamily F H N e (n+1) (fun i => v i.succ)))
      (ha 0)
      (by rw [ih _ _ _ (fun i => ha i.succ) (fun i => hu i.succ) (fun i => hv i.succ),map_sub])
      (hv 0)
      (by rw [joinCoboundary_degreeEquiv,uniformCupFamily_closed F H N e _ _ (fun i => hu i.succ),map_zero])
    rw [h]
    apply Subtype.ext
    funext σ
    simp only [uniformCupFamily,cochainDegreeEquiv_apply,map_sub,Submodule.coe_sub,Pi.sub_apply,
      orderedCup_apply,OrderedJoinFace.segment_castDegree]
    rfl

end AsymptoticSierksma
end
end PortUniformCupFamily

/-! ### TupleCochains -/
section PortTupleCochains
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Cochains on arbitrary ordered vertex tuples, allowing repetitions. -/
abbrev TupleCochain (F V : Type*) (q : ℕ) := (Fin (q+1) → V) → F

/-- The genuine alternating deletion differential. -/
def tupleCoboundary (F V : Type*) [Field F] (q : ℕ) :
    TupleCochain F V q →ₗ[F] TupleCochain F V (q+1) where
  toFun u c := ∑ i : Fin (q+2), (-1:F)^i.val * u (fun j => c (i.succAbove j))
  map_add' u v := by funext c; simp [mul_add,Finset.sum_add_distrib]
  map_smul' t u := by funext c; simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring

/-- The actual Alexander--Whitney product of arbitrary tuple cochains. -/
def tupleCup {F V : Type*} [Field F] {r s : ℕ}
    (u : TupleCochain F V r) (v : TupleCochain F V s) : TupleCochain F V (r+s) :=
  fun c => u (tupleSegment c 0 r (by omega))*v (tupleSegment c r s le_rfl)

/-- Tuple differential squares to zero, without distinctness assumptions. -/
theorem tupleCoboundary_squared (F V : Type*) [Field F] (q : ℕ)
    (u : TupleCochain F V q) : tupleCoboundary F V (q+1) (tupleCoboundary F V q u)=0 := by
  funext c
  let lift (σ : OrderedJoinFace (q+2) q ℤ) : F := u (fun i => c (σ.positions i))
  have h := joinCoboundaryRaw_squared lift (OrderedJoinFace.top (fun _ => (0:ℤ)))
  simpa only [tupleCoboundary,LinearMap.coe_mk,AddHom.coe_mk,joinCoboundaryRaw,lift,
    OrderedJoinFace.delete,OrderedJoinFace.top,RelEmbedding.trans_apply,OrderIso.coe_toOrderEmbedding,
    OrderIso.refl_apply,Fin.succAboveOrderEmb_apply,Pi.zero_apply] using h

/-- The full signed AW Leibniz identity on arbitrary tuples. -/
theorem tupleCup_leibniz_apply {F V : Type*} [Field F] {r s : ℕ}
    (u : TupleCochain F V r) (v : TupleCochain F V s) (c : Fin (r+s+2) → V) :
    tupleCoboundary F V (r+s) (tupleCup u v) c =
      tupleCoboundary F V r u (tupleSegment c 0 (r+1) (by omega)) *
        v (tupleSegment c (r+1) s (by omega)) +
      (-1:F)^r * u (tupleSegment c 0 r (by omega)) *
        tupleCoboundary F V s v (tupleSegment c r (s+1) (by omega)) := by
  let ul (σ : OrderedJoinFace (r+s+1) r ℤ) : F := u (fun i => c (σ.positions i))
  let vl (σ : OrderedJoinFace (r+s+1) s ℤ) : F := v (fun i => c (σ.positions i))
  have h := orderedCupRaw_leibniz ul vl (OrderedJoinFace.top (fun _ => (0:ℤ)))
  exact h


/-- Products of tuple cocycles are actual cocycles. -/
theorem tupleCup_closed {F V : Type*} [Field F] {r s : ℕ}
    (u : TupleCochain F V r) (v : TupleCochain F V s)
    (hu : tupleCoboundary F V r u=0) (hv : tupleCoboundary F V s v=0) :
    tupleCoboundary F V (r+s) (tupleCup u v)=0 := by
  funext c
  rw [tupleCup_leibniz_apply,hu,hv]
  simp

end AsymptoticSierksma
end
end PortTupleCochains

/-! ### TupleCupPrimitive -/
section PortTupleCupPrimitive
noncomputable section
namespace AsymptoticSierksma

/-- Consecutive two-factor transgression on arbitrary vertex tuples. -/
def tupleCupPrimitive {F V : Type*} [Field F] {r s : ℕ}
    (a : TupleCochain F V r) (u' : TupleCochain F V (r+1))
    (b : TupleCochain F V s) (v : TupleCochain F V (s+1)) :
    TupleCochain F V (r+s+1) := fun c =>
  a (tupleSegment c 0 r (by omega))*v (tupleSegment c r (s+1) (by omega)) +
  (-1:F)^(r+1)*u' (tupleSegment c 0 (r+1) (by omega))*b (tupleSegment c (r+1) s (by omega))

/-- Evaluating a tuple cochain at ordinal slots creates an invariant cochain;
the auxiliary colors are ignored, so no structure on the vertices is needed. -/
def tupleLiftAt {F V : Type*} [Field F] {N q : ℕ}
    (c : Fin (N+1) → V) (u : TupleCochain F V q) : OrderedJoinCochain F ℤ N q :=
  ⟨fun σ => u (fun i => c (σ.positions i)), by intro σ t; rfl⟩

@[simp] theorem tupleLiftAt_coboundary {F V : Type*} [Field F] {N q : ℕ}
    (c : Fin (N+1) → V) (u : TupleCochain F V q) :
    joinCoboundary F ℤ N q (tupleLiftAt c u)=tupleLiftAt c (tupleCoboundary F V q u) := rfl

/-- The explicit transgression has exactly the two-factor cup difference
as its actual alternating boundary. -/
theorem tupleCupPrimitive_coboundary {F V : Type*} [Field F] {r s : ℕ}
    (a : TupleCochain F V r) (u u' : TupleCochain F V (r+1))
    (b : TupleCochain F V s) (v v' : TupleCochain F V (s+1))
    (ha : tupleCoboundary F V r a=u-u') (hb : tupleCoboundary F V s b=v-v')
    (hu' : tupleCoboundary F V (r+1) u'=0) (hv : tupleCoboundary F V (s+1) v=0)
    (c : Fin (r+s+3) → V) :
    tupleCoboundary F V (r+s+1) (tupleCupPrimitive a u' b v) c=
      u (tupleSegment c 0 (r+1) (by omega))*v (tupleSegment c (r+1) (s+1) (by omega)) -
      u' (tupleSegment c 0 (r+1) (by omega))*v' (tupleSegment c (r+1) (s+1) (by omega)) := by
  have h := orderedCupPrimitive_coboundary F ℤ
    (tupleLiftAt c a) (tupleLiftAt c u) (tupleLiftAt c u')
    (tupleLiftAt c b) (tupleLiftAt c v) (tupleLiftAt c v')
    (by rw [tupleLiftAt_coboundary,ha]; rfl)
    (by rw [tupleLiftAt_coboundary,hb]; rfl)
    (by rw [tupleLiftAt_coboundary,hu']; rfl)
    (by rw [tupleLiftAt_coboundary,hv]; rfl)
    (OrderedJoinFace.top (fun _ => (0:ℤ)))
  convert h using 1
  · unfold tupleCoboundary joinCoboundary joinCoboundaryRaw
    dsimp
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    simp only [orderedCupPrimitive,Submodule.coe_add,Pi.add_apply,Submodule.coe_smul,
      Pi.smul_apply,smul_eq_mul,cochainDegreeEquiv_apply,orderedCup_apply,
      OrderedJoinFace.segment_castDegree]
    dsimp [tupleCupPrimitive,tupleLiftAt,OrderedJoinFace.castDegree,
      OrderedJoinFace.segment,OrderedJoinFace.delete,OrderedJoinFace.top]
    unfold tupleSegment
    ring_nf <;> rfl
  · rfl

end AsymptoticSierksma
end
end PortTupleCupPrimitive

/-! ### UniformTupleCup -/
section PortUniformTupleCup
noncomputable section
namespace AsymptoticSierksma
@[simp] theorem OrderedJoinFace.castDegree_positions {N q r : ℕ} {H : Type*}
    (σ : OrderedJoinFace N q H) (h : q=r) (i : Fin (r+1)) :
    (σ.castDegree h).positions i=σ.positions (Fin.cast (congrArg (fun n=>n+1) h.symm) i) := by
  subst r
  rfl

variable {F V : Type*} [Field F]

/-- A fixed ordered family of AW factors on arbitrary vertex tuples. -/
def uniformTupleCup (e : ℕ) : (n : ℕ) → (Fin n → TupleCochain F V (e+1)) →
    TupleCochain F V ((e+1)*n)
  | 0,_,_ => 1
  | n+1,u,c => u 0 (tupleSegment c 0 (e+1) (by simp only [Nat.mul_succ]; omega))*
      uniformTupleCup e n (fun i => u i.succ)
        (tupleSegment c (e+1) ((e+1)*n) (by simp only [Nat.mul_succ]; omega))

/-- The explicit finite-family AW transgression on arbitrary tuples. -/
def uniformTupleCupPrimitive (e : ℕ) : (n : ℕ) →
    (Fin (n+1) → TupleCochain F V (e+1)) →
    (Fin (n+1) → TupleCochain F V (e+1)) →
    (Fin (n+1) → TupleCochain F V e) → TupleCochain F V ((e+1)*n+e)
  | 0,_,_,a,c => a 0 (tupleSegment c 0 e (by simp))
  | n+1,u,v,a,c =>
      a 0 (tupleSegment c 0 e (by simp only [Nat.mul_succ]; omega))*
        uniformTupleCup e (n+1) (fun i => u i.succ)
          (tupleSegment c e ((e+1)*(n+1)) (by simp only [Nat.mul_succ]; omega)) +
      (-1:F)^(e+1)*v 0 (tupleSegment c 0 (e+1) (by simp only [Nat.mul_succ]; omega))*
        uniformTupleCupPrimitive e n (fun i => u i.succ) (fun i => v i.succ) (fun i => a i.succ)
          (tupleSegment c (e+1) ((e+1)*n+e) (by simp only [Nat.mul_succ]; omega))

/-- The finite ordered quotient product has exactly the tuple AW formula. -/
theorem uniformCupFamily_tupleLiftAt_apply {N : ℕ} (e n : ℕ)
    (c : Fin (N+1) → V) (u : Fin n → TupleCochain F V (e+1))
    (σ : OrderedJoinFace N ((e+1)*n) ℤ) :
    uniformCupFamily F ℤ N e n (fun i => tupleLiftAt c (u i)) σ=
      uniformTupleCup e n u (fun i => c (σ.positions i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [uniformCupFamily,cochainDegreeEquiv_apply,orderedCup_apply,
      OrderedJoinFace.segment_castDegree,ih]
    rfl

/-- The finite quotient transgression evaluates to the explicit tuple one. -/
theorem uniformCupFamilyPrimitive_tupleLiftAt_apply {N : ℕ} (e n : ℕ)
    (c : Fin (N+1) → V) (u v : Fin (n+1) → TupleCochain F V (e+1))
    (a : Fin (n+1) → TupleCochain F V e)
    (σ : OrderedJoinFace N ((e+1)*n+e) ℤ) :
    uniformCupFamilyPrimitive F ℤ N e n
      (fun i => tupleLiftAt c (u i)) (fun i => tupleLiftAt c (v i)) (fun i => tupleLiftAt c (a i)) σ=
      uniformTupleCupPrimitive e n u v a (fun i => c (σ.positions i)) := by
  induction n with
  | zero =>
    simp only [uniformCupFamilyPrimitive,cochainDegreeEquiv_apply,uniformTupleCupPrimitive]
    simp only [tupleLiftAt,OrderedJoinFace.castDegree_positions]
    congr 1
    funext i
    apply congrArg c
    apply congrArg σ.positions
    apply Fin.ext
    simp [tupleSegment]
  | succ n ih =>
    simp only [uniformCupFamilyPrimitive,cochainDegreeEquiv_apply,orderedCupPrimitive,
      Submodule.coe_add,Pi.add_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,
      orderedCup_apply,OrderedJoinFace.segment_castDegree,ih,uniformCupFamily_tupleLiftAt_apply]
    simp only [tupleLiftAt,OrderedJoinFace.castDegree_positions]
    dsimp [uniformTupleCupPrimitive,tupleLiftAt,OrderedJoinFace.segment]
    unfold tupleSegment
    ring_nf <;> rfl

/-- The actual finite tuple cup product of closed factors is closed. -/
theorem uniformTupleCup_closed (e n : ℕ) (u : Fin n → TupleCochain F V (e+1))
    (hu : ∀ i, tupleCoboundary F V (e+1) (u i)=0) :
    tupleCoboundary F V ((e+1)*n) (uniformTupleCup e n u)=0 := by
  funext c
  have h := congrArg (fun z : OrderedJoinCochain F ℤ ((e+1)*n+1) ((e+1)*n+1) =>
    z (OrderedJoinFace.top (fun _ => (0:ℤ))))
    (uniformCupFamily_closed F ℤ ((e+1)*n+1) e n (fun i => tupleLiftAt c (u i))
      (by intro i; rw [tupleLiftAt_coboundary,hu]; rfl))
  rw [joinCoboundary_apply] at h
  simp_rw [uniformCupFamily_tupleLiftAt_apply] at h
  exact h

/-- The finite ordered product changes by the boundary of the explicit
primitive, with no assumptions on relations among the factors. -/
theorem uniformTupleCupPrimitive_coboundary (e n : ℕ)
    (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (ha : ∀ i, tupleCoboundary F V e (a i)=u i-v i)
    (hu : ∀ i, tupleCoboundary F V (e+1) (u i)=0)
    (hv : ∀ i, tupleCoboundary F V (e+1) (v i)=0)
    (c : Fin ((e+1)*n+e+2) → V) :
    tupleCoboundary F V ((e+1)*n+e) (uniformTupleCupPrimitive e n u v a) c=
      uniformTupleCup e (n+1) u (tupleSegment c 0 ((e+1)*(n+1)) (by simp only [Nat.mul_succ]; omega)) -
      uniformTupleCup e (n+1) v (tupleSegment c 0 ((e+1)*(n+1)) (by simp only [Nat.mul_succ]; omega)) := by
  have h := congrArg (fun z : OrderedJoinCochain F ℤ ((e+1)*n+e+1) ((e+1)*n+e+1) =>
    z (OrderedJoinFace.top (fun _ => (0:ℤ))))
    (uniformCupFamilyPrimitive_coboundary F ℤ ((e+1)*n+e+1) e n
      (fun i => tupleLiftAt c (u i)) (fun i => tupleLiftAt c (v i)) (fun i => tupleLiftAt c (a i))
      (by intro i; rw [tupleLiftAt_coboundary,ha]; rfl)
      (by intro i; rw [tupleLiftAt_coboundary,hu]; rfl)
      (by intro i; rw [tupleLiftAt_coboundary,hv]; rfl))
  rw [joinCoboundary_apply] at h
  simp_rw [uniformCupFamilyPrimitive_tupleLiftAt_apply] at h
  simp only [cochainDegreeEquiv_apply,Submodule.coe_sub,Pi.sub_apply] at h
  simp_rw [uniformCupFamily_tupleLiftAt_apply] at h
  convert h using 1
  · rfl
  · congr 1 <;> congr 1 <;> funext i <;>
      simp [tupleSegment,OrderedJoinFace.top,OrderIso.refl]

end AsymptoticSierksma
end
end PortUniformTupleCup

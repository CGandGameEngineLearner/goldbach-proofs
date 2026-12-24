import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.FiniteStarApproximation
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.UniformTupleCup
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

/-! ### SignRoot -/
section PortSignRoot
/-!
# The alternating sign root at two colors

The sign edge cochain detects different endpoint colors. Its ordered cup
power selects exactly one rooted alternating word, whose actual color tensor
is nonzero, detected by a linear functional on the tensor quotient.
-/


noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- The mod-two sign edge cochain. -/
def signEdge (u x : ZMod 2) : ZMod 2 := if u = x then 0 else 1

/-- The sign edge is precisely the mod-two color difference. -/
theorem signEdge_eq_sub (u x : ZMod 2) : signEdge u x = u-x := by
  fin_cases u <;> fin_cases x <;> decide

@[simp]
theorem signEdge_translate (u x t : ZMod 2) : signEdge (u+t) (x+t) = signEdge u x := by
  simp only [signEdge_eq_sub, add_sub_add_right_eq_sub]

theorem signEdge_cocycle (u x y : ZMod 2) :
    signEdge x y - signEdge u y + signEdge u x = 0 := by
  simp only [signEdge_eq_sub]
  ring

theorem signEdge_eq_flip (u x : ZMod 2) : signEdge u x = if x=u+1 then 1 else 0 := by
  fin_cases u <;> fin_cases x <;> decide

/-- The unique alternating nonroot word after a fixed initial color. -/
def alternatingWord : (b : ℕ) → ZMod 2 → Fin b → ZMod 2
  | 0, _ => Fin.elim0
  | b+1, u => Fin.cons (u+1) (alternatingWord b (u+1))

/-- The ordered cup coefficient of consecutive sign edges. -/
def rootedSignProduct : (b : ℕ) → ZMod 2 → (Fin b → ZMod 2) → ZMod 2
  | 0, _, _ => 1
  | b+1, u, w => signEdge u (w 0) * rootedSignProduct b (w 0) (fun i => w i.succ)

/-- The sign cup power has exactly one rooted supporting word. -/
theorem rootedSignProduct_eq_indicator (b : ℕ) (u : ZMod 2) (w : Fin b → ZMod 2) :
    rootedSignProduct b u w = if w=alternatingWord b u then 1 else 0 := by
  induction b generalizing u with
  | zero => simp [rootedSignProduct, alternatingWord, Subsingleton.elim w Fin.elim0]
  | succ b ih =>
    rw [rootedSignProduct, ih, signEdge_eq_flip]
    by_cases h : w 0 = u+1
    · rw [ite_eq_left h, one_mul, h]
      have he : (fun i => w i.succ) = alternatingWord b (u+1) ↔
          w = alternatingWord (b+1) u := by
        constructor
        · intro ht
          funext i
          cases i using Fin.cases with
          | zero => exact h
          | succ i => exact congrFun ht i
        · intro hw
          funext i
          exact congrFun hw i.succ
      simp only [he]
    · rw [ite_eq_right h, zero_mul, ite_eq_right]
      intro hw
      exact h (congrFun hw 0)

/-- The actual sign edge product on an ordered simplex. -/
def signCupCoefficient (b : ℕ) (c : Fin (b+1) → ZMod 2) : ZMod 2 :=
  ∏ i : Fin b, signEdge (c i.castSucc) (c i.succ)

theorem signCupCoefficient_eq_rooted (b : ℕ) (c : Fin (b+1) → ZMod 2) :
    signCupCoefficient b c = rootedSignProduct b (c 0) (fun i => c i.succ) := by
  induction b with
  | zero => simp [signCupCoefficient, rootedSignProduct]
  | succ b ih =>
    unfold signCupCoefficient
    rw [Fin.prod_univ_succ, rootedSignProduct]
    congr 1
    exact ih (fun i => c i.succ)

/-- The rooted sum of sign cup coefficients selects the alternating word
in any additive target with scalar multiplication. -/
theorem rootedSignProduct_sum {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (b : ℕ) (u : ZMod 2) (f : (Fin b → ZMod 2) → M) :
    (∑ w, rootedSignProduct b u w • f w) = f (alternatingWord b u) := by
  simp only [rootedSignProduct_eq_indicator, ite_smul, one_smul, zero_smul]
  simp

/-- Summing coefficients defines a functional on the one-factor quotient
because the sum of the two color values is zero in characteristic two. -/
def binaryColorTotal : ColorQuotient (ZMod 2) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  (Submodule.span (ZMod 2) {allColors (ZMod 2) (ZMod 2)}).liftQ
    (Finsupp.linearCombination (ZMod 2) (fun _ : ZMod 2 => (1 : ZMod 2))) (by
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      change Finsupp.linearCombination (ZMod 2) (fun _ : ZMod 2 => (1 : ZMod 2))
        (allColors (ZMod 2) (ZMod 2)) = 0
      simp [allColors]
      decide)

@[simp]
theorem binaryColorTotal_colorClass (x : ZMod 2) :
    binaryColorTotal (colorClass (ZMod 2) (ZMod 2) x) = 1 := by
  simp [binaryColorTotal, colorClass]

/-- A tensor functional sending every binary word to one. -/
def binaryTensorTotal (I : Type*) [Fintype I] : ColorTensor (ZMod 2) I (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra (ZMod 2) I (ZMod 2)).compLinearMap (fun _ => binaryColorTotal))

@[simp]
theorem binaryTensorTotal_wordTensor (I : Type*) [Fintype I] (w : I → ZMod 2) :
    binaryTensorTotal I (wordTensor (ZMod 2) I (ZMod 2) w) = 1 := by
  simp [binaryTensorTotal, wordTensor, MultilinearMap.mkPiAlgebra_apply]

/-- Every literal binary word tensor is nonzero. -/
theorem binary_wordTensor_ne_zero (I : Type*) [Fintype I] (w : I → ZMod 2) :
    wordTensor (ZMod 2) I (ZMod 2) w ≠ 0 := by
  intro h
  have hx := binaryTensorTotal_wordTensor I w
  rw [h, map_zero] at hx
  exact zero_ne_one hx

/-- The rooted sign cup power is the nonzero alternating tensor. -/
theorem signCupCoefficient_root_nonzero (b : ℕ) (u : ZMod 2) :
    (∑ w : Fin b → ZMod 2, signCupCoefficient b (Fin.cons u w) •
      wordTensor (ZMod 2) (Fin b) (ZMod 2) w) ≠ 0 := by
  letI : AddCommGroup (ColorTensor (ZMod 2) (Fin b) (ZMod 2)) :=
    Module.addCommMonoidToAddCommGroup (ZMod 2)
  simp_rw [signCupCoefficient_eq_rooted, Fin.cons_zero, Fin.cons_succ]
  rw [rootedSignProduct_sum]
  exact binary_wordTensor_ne_zero _ _

end AsymptoticSierksma
end
end PortSignRoot

/-! ### SignTupleCochains -/
section PortSignTupleCochains
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual sign edge on arbitrary labeled vertices. -/
def signTupleEdge {V : Type*} (a : V → ZMod 2) : TupleCochain (ZMod 2) V 1 :=
  fun c => signEdge (a (c 0)) (a (c 1))

/-- Its actual vertex correction under a change of equivariant labels. -/
def signTupleCorrection {V : Type*} (a b : V → ZMod 2) : TupleCochain (ZMod 2) V 0 :=
  fun c => a (c 0)-b (c 0)

theorem signTupleEdge_closed {V : Type*} (a : V → ZMod 2) :
    tupleCoboundary (ZMod 2) V 1 (signTupleEdge a)=0 := by
  funext c
  simp [tupleCoboundary,signTupleEdge,Fin.sum_univ_succ,signEdge_eq_sub,Fin.succAbove]
  ring_nf
  change -(a (c 2)*(0 : ZMod 2))+a (c 0)*0=0
  simp

theorem signTupleCorrection_coboundary {V : Type*} (a b : V → ZMod 2) :
    tupleCoboundary (ZMod 2) V 0 (signTupleCorrection a b)=signTupleEdge b-signTupleEdge a := by
  funext c
  simp [tupleCoboundary,signTupleCorrection,signTupleEdge,Fin.sum_univ_succ,signEdge_eq_sub,Fin.succAbove]
  simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
  abel

/-- The generic finite AW family is the literal consecutive sign product. -/
theorem uniformTupleCup_sign {V : Type*} (n : ℕ) (a : V → ZMod 2)
    (c : Fin ((0+1)*n+1) → V) :
    uniformTupleCup 0 n (fun _ => signTupleEdge a) c=
      signCupCoefficient n (fun i => a (c ⟨i.val,by simpa using i.isLt⟩)) := by
  induction n with
  | zero => simp [uniformTupleCup,signCupCoefficient]
  | succ n ih =>
    rw [uniformTupleCup,ih]
    unfold signCupCoefficient
    rw [Fin.prod_univ_succ]
    simp only [signTupleEdge]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    congr 1 <;> congr 1 <;> apply congrArg c <;> apply Fin.ext <;> simp [tupleSegment] <;> omega

/-- Explicit naturality primitive for the (n+1)-fold sign cup product. -/
def signTuplePrimitive {V : Type*} (n : ℕ) (a b : V → ZMod 2) : TupleCochain (ZMod 2) V n := fun c=>
    uniformTupleCupPrimitive 0 n (fun _ => signTupleEdge b) (fun _ => signTupleEdge a)
      (fun _ => signTupleCorrection a b)
      (fun i=>c ⟨i.val,by simpa only [Nat.zero_add,Nat.one_mul,Nat.add_zero] using i.isLt⟩)

/-- The sign cup power is a cocycle on all tuples, including degeneracies. -/
theorem signCupCoefficient_cocycle {V : Type*} (n : ℕ) (a : V → ZMod 2)
    (c : Fin (n+2) → V) :
    (∑ i : Fin (n+2), (-1:ZMod 2)^i.val *
      signCupCoefficient n (fun j => a (c (i.succAbove j))))=0 := by
  have h := congrFun (uniformTupleCup_closed 0 n (fun _ => signTupleEdge a)
    (fun _ => signTupleEdge_closed a))
    (fun i : Fin ((0+1)*n+2)=>c ⟨i.val,by omega⟩)
  simp only [tupleCoboundary,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply] at h
  simp_rw [uniformTupleCup_sign] at h
  convert h using 1
  apply Fintype.sum_equiv (finCongr (by omega : n+2=(0+1)*n+2))
  intro i
  congr 1
  congr 1
  funext j
  apply congrArg a
  apply congrArg c
  apply Fin.ext
  simp only [finCongr_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,Fin.val_cast,Fin.val_succ]
  split_ifs <;> rfl

/-- Genuine alternating boundary of the explicit finite sign transgression. -/
theorem signTuplePrimitive_coboundary {V : Type*} (n : ℕ) (a b : V → ZMod 2)
    (c : Fin (n+2) → V) :
    (∑ i : Fin (n+2), (-1:ZMod 2)^i.val *
      signTuplePrimitive n a b (fun j => c (i.succAbove j)))=
      signCupCoefficient (n+1) (fun i => b (c i))-
        signCupCoefficient (n+1) (fun i => a (c i)) := by
  have h := uniformTupleCupPrimitive_coboundary 0 n
    (fun _ => signTupleEdge b) (fun _ => signTupleEdge a) (fun _ => signTupleCorrection a b)
    (fun _ => signTupleCorrection_coboundary a b) (fun _ => signTupleEdge_closed b)
    (fun _ => signTupleEdge_closed a)
    (fun i => c ⟨i.val,by simpa using i.isLt⟩)
  simp only [tupleCoboundary,LinearMap.coe_mk,AddHom.coe_mk] at h
  simp_rw [uniformTupleCup_sign] at h
  convert h using 1
  · apply Fintype.sum_equiv (finCongr (by omega : n+2=(0+1)*n+0+2))
    intro i
    simp only [signTuplePrimitive]
    congr 1
    congr 1
    funext j
    apply congrArg c
    apply Fin.ext
    simp only [finCongr_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,Fin.val_cast,Fin.val_succ]
    split_ifs <;> rfl
  · congr 1 <;> congr 1 <;> funext i <;> apply congrArg _ <;>
      apply congrArg c <;> apply Fin.ext <;> simp [tupleSegment]

/-- Simultaneous translation of both label choices fixes the explicit sign primitive. -/
theorem signTuplePrimitive_translate {V : Type*} (n : ℕ) (a b : V→ZMod 2)
    (t : ZMod 2) (c : Fin (n+1)→V) :
    signTuplePrimitive n (fun v=>a v+t) (fun v=>b v+t) c=signTuplePrimitive n a b c := by
  have he (a : V→ZMod 2) : signTupleEdge (fun v=>a v+t)=signTupleEdge a := by
    funext c
    exact signEdge_translate _ _ t
  have hc : signTupleCorrection (fun v=>a v+t) (fun v=>b v+t)=signTupleCorrection a b := by
    funext c
    exact add_sub_add_right_eq_sub _ _ _
  simp only [signTuplePrimitive,he,hc]

theorem tupleSegment_comp {V W : Type*} {N : ℕ} (f : V→W) (c : Fin (N+1)→V)
    (s q : ℕ) (h : s+q≤N) :
    tupleSegment (fun i=>f (c i)) s q h=fun i=>f (tupleSegment c s q h i) := rfl

/-- Finite AW tuple products commute with every vertex map, allowing repeated images. -/
theorem uniformTupleCup_comp {F V W : Type*} [Field F] (e n : ℕ)
    (u : Fin n→TupleCochain F W (e+1)) (f : V→W) (c : Fin ((e+1)*n+1)→V) :
    uniformTupleCup e n u (fun i=>f (c i))=
      uniformTupleCup e n (fun j v=>u j (fun i=>f (v i))) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [uniformTupleCup,tupleSegment_comp,ih]

/-- The explicit finite AW transgression commutes with every vertex map. -/
theorem uniformTupleCupPrimitive_comp {F V W : Type*} [Field F] (e n : ℕ)
    (u v : Fin (n+1)→TupleCochain F W (e+1)) (a : Fin (n+1)→TupleCochain F W e)
    (f : V→W) (c : Fin ((e+1)*n+e+1)→V) :
    uniformTupleCupPrimitive e n u v a (fun i=>f (c i))=
      uniformTupleCupPrimitive e n (fun j x=>u j (fun i=>f (x i)))
        (fun j x=>v j (fun i=>f (x i))) (fun j x=>a j (fun i=>f (x i))) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [uniformTupleCupPrimitive,tupleSegment_comp,uniformTupleCup_comp,ih]

/-- The actual sign primitive is natural in the original vertex labels. -/
theorem signTuplePrimitive_comp {V W : Type*} (n : ℕ) (a b : W→ZMod 2)
    (f : V→W) (c : Fin (n+1)→V) :
    signTuplePrimitive n a b (fun i=>f (c i))=
      signTuplePrimitive n (fun v=>a (f v)) (fun v=>b (f v)) c := by
  unfold signTuplePrimitive
  rw [uniformTupleCupPrimitive_comp]
  rfl

end AsymptoticSierksma
end
end PortSignTupleCochains

/-! ### SignListCochains -/
section PortSignListCochains
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The literal sign cup power, extended by zero to lists of other lengths. -/
def listSignCochain {V : Type*} (n : ℕ) (a : V→ZMod 2) : List V→ZMod 2 :=
  tupleListCochain (n+1) (fun w=>signCupCoefficient n (fun i=>a (w i)))

/-- The explicit degree-n correction between (n+1)-fold sign powers. -/
def listSignPrimitive {V : Type*} (n : ℕ) (a b : V→ZMod 2) : List V→ZMod 2 :=
  tupleListCochain (n+1) (signTuplePrimitive n a b)

theorem listSignCochain_cocycle_ofFn {V : Type*} (n : ℕ) (a : V→ZMod 2)
    (w : Fin (n+2)→V) :
    evalListCochain (listSignCochain n a) (orderedListBoundaryWord (List.ofFn w))=0 := by
  rw [evalListCochain,eval_orderedListBoundaryWord_ofFn]
  simp only [listSignCochain,tupleListCochain_ofFn]
  exact signCupCoefficient_cocycle n a w

theorem listSignPrimitive_coboundary_ofFn {V : Type*} (n : ℕ) (a b : V→ZMod 2)
    (w : Fin (n+2)→V) :
    evalListCochain (listSignPrimitive n a b) (orderedListBoundaryWord (List.ofFn w))=
      listSignCochain (n+1) b (List.ofFn w)-listSignCochain (n+1) a (List.ofFn w) := by
  rw [evalListCochain,eval_orderedListBoundaryWord_ofFn]
  simp only [listSignPrimitive,tupleListCochain_ofFn,listSignCochain]
  exact signTuplePrimitive_coboundary n a b w

theorem listSignCochain_cocycle {V : Type*} (n : ℕ) (a : V→ZMod 2)
    (l : List V) (hl : l.length=n+2) :
    evalListCochain (listSignCochain n a) (orderedListBoundaryWord l)=0 := by
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  exact listSignCochain_cocycle_ofFn n a w

theorem listSignPrimitive_coboundary {V : Type*} (n : ℕ) (a b : V→ZMod 2)
    (l : List V) (hl : l.length=n+2) :
    evalListCochain (listSignPrimitive n a b) (orderedListBoundaryWord l)=
      listSignCochain (n+1) b l-listSignCochain (n+1) a l := by
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  exact listSignPrimitive_coboundary_ofFn n a b w

/-- Closure holds on every integral list chain, including repeated vertices. -/
theorem listSignCochain_cocycle_all {V : Type*} (n : ℕ) (a : V→ZMod 2) (l : List V) :
    evalListCochain (listSignCochain n a) (orderedListBoundaryWord l)=0 := by
  by_cases hl : l.length=n+2
  · exact listSignCochain_cocycle n a l hl
  · apply listChainMap_zero_of_supported _
      {m | m.length+1=l.length ∧ m.Sublist l} _ (orderedListBoundaryWord_sublist l)
    intro m hm
    have hn : m.length≠n+1 := by have := hm.1; omega
    simp [listSignCochain,tupleListCochain,hn]

/-- Naturality is a genuine coboundary identity on every integral list chain. -/
theorem listSignPrimitive_coboundary_all {V : Type*} (n : ℕ) (a b : V→ZMod 2) (l : List V) :
    evalListCochain (listSignPrimitive n a b) (orderedListBoundaryWord l)=
      listSignCochain (n+1) b l-listSignCochain (n+1) a l := by
  by_cases hl : l.length=n+2
  · exact listSignPrimitive_coboundary n a b l hl
  · have hz : evalListCochain (listSignPrimitive n a b) (orderedListBoundaryWord l)=0 := by
      apply listChainMap_zero_of_supported _
        {m | m.length+1=l.length ∧ m.Sublist l} _ (orderedListBoundaryWord_sublist l)
      intro m hm
      have hn : m.length≠n+1 := by have := hm.1; omega
      simp [listSignPrimitive,tupleListCochain,hn]
    simpa [listSignCochain,tupleListCochain,hl] using hz

theorem listSignCochain_comp_boundary {V : Type*} (n : ℕ) (a : V→ZMod 2) :
    (evalListCochain (listSignCochain n a)).comp (orderedListBoundary V)=0 := by
  ext l
  simp [Finsupp.lsingle_apply,listSignCochain_cocycle_all]

theorem listSignPrimitive_comp_boundary {V : Type*} (n : ℕ) (a b : V→ZMod 2) :
    (evalListCochain (listSignPrimitive n a b)).comp (orderedListBoundary V)=
      evalListCochain (listSignCochain (n+1) b)-evalListCochain (listSignCochain (n+1) a) := by
  ext l
  simp [Finsupp.lsingle_apply,listSignPrimitive_coboundary_all]

theorem signCupCoefficient_translate (n : ℕ) (c : Fin (n+1)→ZMod 2) (t : ZMod 2) :
    signCupCoefficient n (fun i=>c i+t)=signCupCoefficient n c := by
  simp only [signCupCoefficient,signEdge_translate]

theorem listSignCochain_map {V W : Type*} (n : ℕ) (a : V→ZMod 2) (b : W→ZMod 2)
    (f : V→W) (t : ZMod 2) (h : ∀v,b (f v)=a v+t) (l : List V) :
    listSignCochain n b (l.map f)=listSignCochain n a l := by
  by_cases hl : l.length=n+1
  · obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
    simp only [List.map_ofFn,listSignCochain,tupleListCochain_ofFn,Function.comp_apply,h]
    exact signCupCoefficient_translate n _ t
  · simp [listSignCochain,tupleListCochain,hl]

/-- The explicit correction is invariant under simultaneous equivariant
changes of both label functions, hence descends to genuine orbit cochains. -/
theorem listSignPrimitive_map {V W : Type*} (n : ℕ)
    (a a' : V→ZMod 2) (b b' : W→ZMod 2) (f : V→W) (t : ZMod 2)
    (ha : ∀v,b (f v)=a v+t) (hb : ∀v,b' (f v)=a' v+t) (l : List V) :
    listSignPrimitive n b b' (l.map f)=listSignPrimitive n a a' l := by
  by_cases hl : l.length=n+1
  · obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
    simp only [List.map_ofFn,listSignPrimitive,tupleListCochain_ofFn,Function.comp_apply]
    simp only [Function.comp_def]
    rw [signTuplePrimitive_comp n b b' f w]
    have ha' : (fun v=>b (f v))=fun v=>a v+t := funext ha
    have hb' : (fun v=>b' (f v))=fun v=>a' v+t := funext hb
    rw [ha',hb',signTuplePrimitive_translate]
  · simp [listSignPrimitive,tupleListCochain,hl]

end AsymptoticSierksma
end
end PortSignListCochains

/-! ### EquivariantSignDescent -/
section PortEquivariantSignDescent
/-! An actual finite equivariant subdivision and target sign vanishing give
an invariant primitive on the original complex by one explicit cone homotopy. -/


noncomputable section
namespace AsymptoticSierksma

/-- The actual sign cup cochain pulls back along any vertex map. -/
theorem evalListSign_vertexMap {V W : Type*} (n : ℕ)
    (label : W → ZMod 2) (a : V → W) (z : OrderedListChain V) :
    evalListCochain (listSignCochain n label) (orderedListChainMap a z) =
      evalListCochain (listSignCochain n (fun v => label (a v))) z := by
  rw [evalListCochain_vertexMap]
  congr 2
  funext l
  exact listSignCochain_map n (fun v => label (a v)) label a 0
    (fun v => (add_zero _).symm) l

/-- The explicit sign-power transgression is translation invariant. -/
theorem signPrimitive_invariant {G V : Type*} [Group G] [MulAction G V]
    (n : ℕ) (χ : G → ZMod 2) (a b : V → ZMod 2)
    (ha : ∀ g v, a (g • v)=a v+χ g) (hb : ∀ g v, b (g • v)=b v+χ g)
    (g : G) (z : OrderedListChain V) :
    evalListCochain (listSignPrimitive n a b) (orderedListChainMap (g • ·) z) =
      evalListCochain (listSignPrimitive n a b) z := by
  rw [evalListCochain_vertexMap]
  congr 2
  funext l
  exact listSignPrimitive_map n a b a b (g • ·) (χ g) (ha g) (hb g) l

/-- General algebraic descent for a genuine augmented equivariant chain map.
Every hypothesis concerns explicit maps, chains, or labels; the resulting
primitive is built from the checked sign-label correction and cone homotopy. -/
theorem equivariant_sign_primitive_of_subdivision
    {V W : Type*} [Fintype V] [Inhabited V]
    (k : ℕ)
    [MulAction (Multiplicative (ZMod 2)) V] [MulAction (Multiplicative (ZMod 2)) W]
    (K : PreAbstractSimplicialComplex V)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀ n z, orderedListBoundary W (T (n+1) z)=T n (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀ (g : Multiplicative (ZMod 2)) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀ (g : Multiplicative (ZMod 2)) w,L (g • w)=g • L w)
    (sourceLabel : V → ZMod 2) (targetLabel : W → ZMod 2)
    (hsource : ∀ (g : Multiplicative (ZMod 2)) v,sourceLabel (g • v)=sourceLabel v+g.toAdd)
    (htarget : ∀ (g : Multiplicative (ZMod 2)) w,targetLabel (g • w)=targetLabel w+g.toAdd)
    (hzero : ∀ z, z∈orderedComplexChains K (k+2) →
      evalListCochain (listSignCochain (k+1) targetLabel) (T (k+2) z)=0) :
    ∃ Φ : OrderedListChain V →ₗ[ℤ] ZMod 2,
      (∀ (g : Multiplicative (ZMod 2)) z, z∈orderedComplexChains K (k+1) →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      ∀ z, z∈orderedComplexChains K (k+2) →
        evalListCochain (listSignCochain (k+1) sourceLabel) z =
          Φ (orderedListBoundary V z) := by
  let A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
    fun n => (orderedListChainMap L).comp (T n)
  let u := evalListCochain (listSignCochain (k+1) sourceLabel)
  let ψ := evalListCochain (listSignPrimitive k targetLabel (fun w => sourceLabel (L w)))
  have hA : ∀ n z, orderedListBoundary V (A (n+1) z)=A n (orderedListBoundary V z) := by
    intro n z
    change orderedListBoundary V (orderedListChainMap L (T (n+1) z)) = _
    rw [←orderedListChainMap_boundary,hT]
    rfl
  have hAaug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1 := by
    simp [A,hTaug]
  have hAeq : ∀ (g : Multiplicative (ZMod 2)) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (A n z)=A n (orderedListChainMap (g • ·) z) := by
    intro g n z hz
    change orderedListChainMap (g • ·) (orderedListChainMap L (T n z)) = _
    rw [orderedListChainMap_intertwine L hL,hTeq g n z hz]
    rfl
  have huclosed : ∀ y,u (orderedListBoundary V y)=0 := by
    intro y
    exact LinearMap.congr_fun (listSignCochain_comp_boundary (k+1) sourceLabel) y
  have hueq : ∀ (g : Multiplicative (ZMod 2)) z,u (orderedListChainMap (g • ·) z)=u z := by
    intro g z
    dsimp only [u]
    rw [evalListCochain_vertexMap]
    congr 2
    funext l
    exact listSignCochain_map (k+1) sourceLabel sourceLabel _ g.toAdd (hsource g) l
  have hψeq : ∀ (g : Multiplicative (ZMod 2)) z,ψ (orderedListChainMap (g • ·) z)=ψ z := by
    intro g z
    exact signPrimitive_invariant k Multiplicative.toAdd targetLabel
      (fun w => sourceLabel (L w)) htarget
      (fun g w => by rw [hL,hsource]) g z
  refine ⟨carrierDescendedPrimitive A firstListAnchor T u ψ (k+1),?_,?_⟩
  · intro g z hz
    have hh := firstVertexHomotopy_natural_on_complex K A A (g • ·)
      (hAeq g) (k+1) z hz
    simp only [carrierDescendedPrimitive,LinearMap.sub_apply,LinearMap.comp_apply]
    rw [←hTeq g _ z hz,hψeq,←hh,hueq]
  · intro z hz
    apply carrierHomotopy_primitive_descent_on_complex K A firstListAnchor hA hAaug
      T hT (k+1) u ψ huclosed z hz
    have hnat := LinearMap.congr_fun (listSignPrimitive_comp_boundary k targetLabel
      (fun w => sourceLabel (L w))) (T (k+2) z)
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,hzero z hz,sub_zero] at hnat
    change u (orderedListChainMap L (T (k+2) z)) = _
    rw [show u = evalListCochain (listSignCochain (k+1) sourceLabel) from rfl,
      evalListSign_vertexMap]
    exact hnat.symm

end AsymptoticSierksma
end
end PortEquivariantSignDescent

/-! ### CharacterPrimitiveDescent -/
section PortCharacterPrimitiveDescent
noncomputable section
namespace AsymptoticSierksma

/-- Local carry descent for an arbitrary source group. Both actual label
functions transform through the same character; its kernel may be nontrivial.
The primitive is constructed from least-lift correction and the actual chain homotopy. -/
theorem character_carry_primitive_of_subdivision
    {G V W : Type*} [Group G] [Fintype V] [Inhabited V]
    (p k : ℕ) [Fact p.Prime] (χ : G→ZMod p)
    [MulAction (G) V] [MulAction (G) W]
    (K : PreAbstractSimplicialComplex V)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀ n z, orderedListBoundary W (T (n+1) z)=T n (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀ (g : G) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀ (g : G) w,L (g • w)=g • L w)
    (sourceLabel : V → ZMod p) (targetLabel : W → ZMod p)
    (hsource : ∀ (g : G) v,sourceLabel (g • v)=sourceLabel v+χ g)
    (htarget : ∀ (g : G) w,targetLabel (g • w)=targetLabel w+χ g)
    (hzero : ∀ z, z∈orderedComplexChains K (2*(k+1)+1) →
      evalListCochain (listCarryCochain p (k+1) targetLabel) (T (2*(k+1)+1) z)=0) :
    ∃ Φ : OrderedListChain V →ₗ[ℤ] ZMod p,
      (∀ (g : G) z, z∈orderedComplexChains K (2*(k+1)) →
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
  have hAeq : ∀ (g : G) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (A n z)=A n (orderedListChainMap (g • ·) z) := by
    intro g n z hz
    change orderedListChainMap (g • ·) (orderedListChainMap L (T n z)) = _
    rw [orderedListChainMap_intertwine L hL,hTeq g n z hz]
    rfl
  have huclosed : ∀ y,u (orderedListBoundary V y)=0 := by
    intro y
    exact LinearMap.congr_fun (listCarryCochain_comp_boundary p (k+1) sourceLabel) y
  have hueq : ∀ (g : G) z,u (orderedListChainMap (g • ·) z)=u z := by
    intro g z
    dsimp only [u]
    rw [evalListCochain_vertexMap]
    congr 2
    funext l
    exact listCarryCochain_map p (k+1) sourceLabel sourceLabel _ (χ g) (hsource g) l
  have hψeq : ∀ (g : G) z,ψ (orderedListChainMap (g • ·) z)=ψ z := by
    intro g z
    exact fineStage_carry_primitive_invariant p k χ targetLabel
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


/-- The degree-one sign analogue for an arbitrary source group acting
through a binary character. No free action on the entire character target
representation is required. -/
theorem character_sign_primitive_of_subdivision
    {G V W : Type*} [Group G] [Fintype V] [Inhabited V]
    (k : ℕ) (χ : G→ZMod 2)
    [MulAction (G) V] [MulAction (G) W]
    (K : PreAbstractSimplicialComplex V)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀ n z, orderedListBoundary W (T (n+1) z)=T n (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀ (g : G) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀ (g : G) w,L (g • w)=g • L w)
    (sourceLabel : V → ZMod 2) (targetLabel : W → ZMod 2)
    (hsource : ∀ (g : G) v,sourceLabel (g • v)=sourceLabel v+χ g)
    (htarget : ∀ (g : G) w,targetLabel (g • w)=targetLabel w+χ g)
    (hzero : ∀ z, z∈orderedComplexChains K (k+2) →
      evalListCochain (listSignCochain (k+1) targetLabel) (T (k+2) z)=0) :
    ∃ Φ : OrderedListChain V →ₗ[ℤ] ZMod 2,
      (∀ (g : G) z, z∈orderedComplexChains K (k+1) →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      ∀ z, z∈orderedComplexChains K (k+2) →
        evalListCochain (listSignCochain (k+1) sourceLabel) z =
          Φ (orderedListBoundary V z) := by
  let A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
    fun n => (orderedListChainMap L).comp (T n)
  let u := evalListCochain (listSignCochain (k+1) sourceLabel)
  let ψ := evalListCochain (listSignPrimitive k targetLabel (fun w => sourceLabel (L w)))
  have hA : ∀ n z, orderedListBoundary V (A (n+1) z)=A n (orderedListBoundary V z) := by
    intro n z
    change orderedListBoundary V (orderedListChainMap L (T (n+1) z)) = _
    rw [←orderedListChainMap_boundary,hT]
    rfl
  have hAaug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1 := by
    simp [A,hTaug]
  have hAeq : ∀ (g : G) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (A n z)=A n (orderedListChainMap (g • ·) z) := by
    intro g n z hz
    change orderedListChainMap (g • ·) (orderedListChainMap L (T n z)) = _
    rw [orderedListChainMap_intertwine L hL,hTeq g n z hz]
    rfl
  have huclosed : ∀ y,u (orderedListBoundary V y)=0 := by
    intro y
    exact LinearMap.congr_fun (listSignCochain_comp_boundary (k+1) sourceLabel) y
  have hueq : ∀ (g : G) z,u (orderedListChainMap (g • ·) z)=u z := by
    intro g z
    dsimp only [u]
    rw [evalListCochain_vertexMap]
    congr 2
    funext l
    exact listSignCochain_map (k+1) sourceLabel sourceLabel _ (χ g) (hsource g) l
  have hψeq : ∀ (g : G) z,ψ (orderedListChainMap (g • ·) z)=ψ z := by
    intro g z
    exact signPrimitive_invariant k χ targetLabel
      (fun w => sourceLabel (L w)) htarget
      (fun g w => by rw [hL,hsource]) g z
  refine ⟨carrierDescendedPrimitive A firstListAnchor T u ψ (k+1),?_,?_⟩
  · intro g z hz
    have hh := firstVertexHomotopy_natural_on_complex K A A (g • ·)
      (hAeq g) (k+1) z hz
    simp only [carrierDescendedPrimitive,LinearMap.sub_apply,LinearMap.comp_apply]
    rw [←hTeq g _ z hz,hψeq,←hh,hueq]
  · intro z hz
    apply carrierHomotopy_primitive_descent_on_complex K A firstListAnchor hA hAaug
      T hT (k+1) u ψ huclosed z hz
    have hnat := LinearMap.congr_fun (listSignPrimitive_comp_boundary k targetLabel
      (fun w => sourceLabel (L w))) (T (k+2) z)
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,hzero z hz,sub_zero] at hnat
    change u (orderedListChainMap L (T (k+2) z)) = _
    rw [show u = evalListCochain (listSignCochain (k+1) sourceLabel) from rfl,
      evalListSign_vertexMap]
    exact hnat.symm

end AsymptoticSierksma
end
end PortCharacterPrimitiveDescent

/-! ### BinaryTargetSign -/
section PortBinaryTargetSign
noncomputable section
namespace AsymptoticSierksma

/-- One repeated adjacent color kills the actual sign-edge cup product. -/
theorem binarySignCup_adjacent_zero (n : ℕ) (c : Fin (n+1) → ZMod 2)
    (j : Fin n) (hj : c j.castSucc=c j.succ) : signCupCoefficient n c=0 := by
  unfold signCupCoefficient
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [signEdge,hj]

/-- At two colors each target boundary block contributes at most one vertex.
A full descending face chain therefore has zero top sign cup value. -/
theorem binaryTargetFace_signCup_zero (B : Type*) [Fintype B]
    (n : ℕ) (hdim : n=Fintype.card B)
    (label : PrimeTargetFace 2 B → ZMod 2)
    (s : Fin (n+1) → PrimeTargetFace 2 B) (hs : Antitone (fun i => (s i).val)) :
    signCupCoefficient n (fun i => label (s i))=0 := by
  obtain ⟨j,hj⟩ := antitone_finset_chain_adjacent_eq n (fun i => (s i).val) hs
    (fun i => (s i).property.1) (fun i => by
      simpa only [hdim,show 2-1=1 from rfl,Nat.mul_one] using prime_target_face_card_le 2 B (s i))
  exact binarySignCup_adjacent_zero n _ j (congrArg label (Subtype.ext hj))

/-- The actual barycentric image of a finite simplicial selector has zero
sign cup in the counted top degree, with arbitrary repeated image faces. -/
theorem selectorFaceImage_sign_zero {V B : Type*} [Fintype B] [DecidableEq B]
    (n : ℕ) (hdim : n=Fintype.card B) (K : PreAbstractSimplicialComplex V)
    (a : V → B × ZMod 2)
    (ha : ∀ s∈K,s.image a∈boundaryJoinComplex B (ZMod 2))
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod 2)) → ZMod 2)
    (s : Fin (n+1) → BarycentricVertex K) (hs : Antitone (fun i => (s i).val)) :
    signCupCoefficient n (fun i => label (selectorFaceImage K a ha (s i)))=0 :=
  binaryTargetFace_signCup_zero B n hdim label (fun i => selectorFaceImage K a ha (s i))
    (fun i j hij => selectorFaceImage_mono K a ha _ _ (hs hij))

end AsymptoticSierksma
end
end PortBinaryTargetSign

/-! ### BinaryTargetCell -/
section PortBinaryTargetCell
noncomputable section
namespace AsymptoticSierksma

/-- Actual descending subdivision words, converted to genuine face vertices,
have zero target sign cup value in the counted top degree. -/
theorem targetSign_barycentricWord_zero {V B : Type*} [Fintype V] [DecidableEq B] [Fintype B]
    (n : ℕ) (hdim : n=Fintype.card B)
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → B × ZMod 2)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod 2))
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod 2)) → ZMod 2)
    (S : Finset V) (hS : S∈K) (w : List (Finset V))
    (hw : IsBarycentricWord S (n+1) w) :
    listSignCochain n (fun s => label (selectorFaceImage K a ha s))
      (w.map (faceVertex K fallback)) = 0 := by
  classical
  obtain ⟨v,rfl⟩ := exists_ofFn_of_length w hw.1
  have hv (i) : v i∈K := barycentricWord_faces_valid K S hS _ _ hw _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp only [List.map_ofFn,listSignCochain,tupleListCochain_ofFn,Function.comp_apply]
  apply selectorFaceImage_sign_zero n hdim K a ha label
  intro i j hij
  simp only [faceVertex_val K fallback _ (hv _)]
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact Finset.Subset.refl _
  · exact (List.pairwise_ofFn.mp hw.2.1 hij).le

/-- The actual signed barycentric subdivision map is annihilated by the
actual target sign cup cochain. All lists in its support are handled,
including selector images with repeated faces. -/
theorem targetSign_cellBarycentricChainMap_zero {V B : Type*}
    [Fintype V] [DecidableEq B] [Fintype B]
    (n : ℕ) (hdim : n=Fintype.card B)
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → B × ZMod 2)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod 2))
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod 2)) → ZMod 2)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K (n+1)) :
    evalListCochain (listSignCochain n (fun s => label (selectorFaceImage K a ha s)))
      (cellBarycentricChainMap K fallback (n+1) z) = 0 := by
  classical
  let φ := listSignCochain n (fun s => label (selectorFaceImage K a ha s))
  apply listChainMap_zero_of_supported
    ((evalListCochain φ).comp (cellBarycentricChainMap K fallback (n+1)))
    {l | l.length=n+1 ∧ IsOrderedComplexWord K l} z hz
  intro l hl
  simp only [LinearMap.comp_apply,cellBarycentricChainMap,barycentricChainMap_single,one_smul]
  apply listChainMap_zero_of_supported
    ((evalListCochain φ).comp (orderedListChainMap (faceVertex K fallback)))
    {w | IsBarycentricWord l.toFinset (n+1) w} _
    (barycentricChainWord_supported (n+1) l hl.1 hl.2.1)
  intro w hw
  simp only [LinearMap.comp_apply,orderedListChainMap_single,evalListCochain_single,one_smul]
  apply targetSign_barycentricWord_zero n hdim K fallback a ha label l.toFinset _ w hw
  rcases hl.2.2 with he | hface
  · have hh := hl.1
    simp only [he,List.length_nil] at hh
    omega
  · exact hface

end AsymptoticSierksma
end
end PortBinaryTargetCell

/-! ### PolygonCircle -/
section PortPolygonCircle
/-!
# A finite polygon target for the actual complex circle

The scaled exponential has period `p`. The open star at a residue consists
of real lifts at distance less than one from an integer lift of that residue.
These stars cover the circle and every common intersection involves at most
two consecutive vertices. Their nerve therefore maps to the explicit cycle
complex, with the standard character giving exactly label translation.
-/

noncomputable section
open scoped BigOperators
open Set
namespace AsymptoticSierksma

def polygonCoverMap (p : ℕ) (t : ℝ) : Circle :=
  AddCircle.toCircle (t : AddCircle (p:ℝ))

theorem polygonCoverMap_add (p : ℕ) (s t : ℝ) :
    polygonCoverMap p (s+t)=polygonCoverMap p s*polygonCoverMap p t :=
  AddCircle.toCircle_add (s:AddCircle (p:ℝ)) (t:AddCircle (p:ℝ))

theorem polygonCoverMap_eq_iff (p : ℕ) [NeZero p] (s t : ℝ) :
    polygonCoverMap p s=polygonCoverMap p t ↔ ∃ n:ℤ, t=s+n*p := by
  have hp : (p:ℝ)≠0 := by exact_mod_cast NeZero.ne p
  rw [polygonCoverMap,polygonCoverMap,(AddCircle.injective_toCircle hp).eq_iff,
    QuotientAddGroup.eq,AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,by linarith⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by linarith⟩

theorem isOpenMap_polygonCoverMap (p : ℕ) [NeZero p] : IsOpenMap (polygonCoverMap p) := by
  have hp : (p:ℝ)≠0 := by exact_mod_cast NeZero.ne p
  have he : polygonCoverMap p = (AddCircle.homeomorphCircle hp) ∘
      ((↑):ℝ→AddCircle (p:ℝ)) := by
    funext t
    exact (AddCircle.homeomorphCircle_apply hp _).symm
  rw [he]
  exact (AddCircle.homeomorphCircle hp).isOpenMap.comp QuotientAddGroup.isOpenMap_coe

theorem polygonCoverMap_surjective (p : ℕ) [NeZero p] :
    Function.Surjective (polygonCoverMap p) := by
  have hp : (p:ℝ)≠0 := by exact_mod_cast NeZero.ne p
  intro z
  obtain ⟨q,hq⟩ := (AddCircle.homeomorphCircle hp).surjective z
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨t,?_⟩
  rw [polygonCoverMap,ht,←AddCircle.homeomorphCircle_apply hp,hq]

def polygonStar (p : ℕ) [NeZero p] (i : ZMod p) : Set Circle :=
  ⋃ m : ℤ, ⋃ (_ : (m:ZMod p)=i),
    polygonCoverMap p '' Ioo ((m:ℝ)-1) ((m:ℝ)+1)

theorem mem_polygonStar_iff (p : ℕ) [NeZero p] (i : ZMod p) (z : Circle) :
    z∈polygonStar p i ↔ ∃ m:ℤ, ∃ t:ℝ,
      (m:ZMod p)=i ∧ |t-m|<1 ∧ polygonCoverMap p t=z := by
  simp only [polygonStar,Set.mem_iUnion,Set.mem_image,Set.mem_Ioo,abs_lt]
  constructor
  · rintro ⟨m,hm,t,ht,he⟩
    exact ⟨m,t,hm,by constructor <;> linarith [ht.1,ht.2],he⟩
  · rintro ⟨m,t,hm,ht,he⟩
    exact ⟨m,hm,t,by constructor <;> linarith [ht.1,ht.2],he⟩

theorem isOpen_polygonStar (p : ℕ) [NeZero p] (i : ZMod p) :
    IsOpen (polygonStar p i) :=
  isOpen_iUnion fun _=>isOpen_iUnion fun _=>(isOpenMap_polygonCoverMap p) _ isOpen_Ioo

/-- A fixed real lift identifies every containing star with a nearby integer. -/
theorem mem_polygonStar_coverMap_iff (p : ℕ) [NeZero p] (i : ZMod p) (t : ℝ) :
    polygonCoverMap p t∈polygonStar p i ↔
      ∃ m:ℤ, (m:ZMod p)=i ∧ |t-m|<1 := by
  rw [mem_polygonStar_iff]
  constructor
  · rintro ⟨m,s,hm,hs,he⟩
    obtain ⟨n,hn⟩ := (polygonCoverMap_eq_iff p s t).mp he
    refine ⟨m+n*p,?_,?_⟩
    · simpa using hm
    · convert hs using 1
      push_cast
      congr 1
      linarith
  · rintro ⟨m,hm,ht⟩
    exact ⟨m,t,hm,ht,rfl⟩

theorem polygonStar_covers (p : ℕ) [NeZero p] (z : Circle) :
    ∃ i:ZMod p, z∈polygonStar p i := by
  obtain ⟨t,rfl⟩ := polygonCoverMap_surjective p z
  refine ⟨(⌊t⌋:ℤ),(mem_polygonStar_coverMap_iff p _ t).mpr ⟨⌊t⌋,rfl,?_⟩⟩
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le t,Int.lt_floor_add_one t]

theorem polygonStars_cover (p : ℕ) [NeZero p] :
    (⋃ i:ZMod p,polygonStar p i)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨i,hi⟩ := polygonStar_covers p z
  exact Set.mem_iUnion.mpr ⟨i,hi⟩

/-- An open interval of length two contains at most the two consecutive integers
straddling its center. -/
theorem integer_near_real (t : ℝ) (m : ℤ) (hm : |t-m|<1) :
    m=⌊t⌋ ∨ m=⌊t⌋+1 := by
  rw [abs_lt] at hm
  have hlo : (⌊t⌋:ℝ)-1 < m := by linarith [Int.floor_le t]
  have hhi : (m:ℝ)<(⌊t⌋:ℝ)+2 := by linarith [Int.lt_floor_add_one t]
  have hlo' : ⌊t⌋-1 < m := by exact_mod_cast hlo
  have hhi' : m<⌊t⌋+2 := by exact_mod_cast hhi
  omega

theorem polygonStar_common_indices (p : ℕ) [NeZero p] (z : Circle) :
    ∃ i:ZMod p, ∀ j:ZMod p, z∈polygonStar p j → j=i ∨ j=i+1 := by
  obtain ⟨t,rfl⟩ := polygonCoverMap_surjective p z
  refine ⟨(⌊t⌋:ℤ),?_⟩
  intro j hj
  obtain ⟨m,hm,hnear⟩ := (mem_polygonStar_coverMap_iff p j t).mp hj
  rcases integer_near_real t m hnear with h|h
  · left; simpa only [h] using hm.symm
  · right; simpa only [h,Int.cast_add,Int.cast_one] using hm.symm

/-- The finite cycle complex has just vertices and consecutive edges. -/
def polygonComplex (p : ℕ) [NeZero p] : PreAbstractSimplicialComplex (ZMod p) where
  faces := {s | s.Nonempty ∧ ∃ i:ZMod p, s⊆{i,i+1}}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1,?_⟩
    intro t hts ht
    obtain ⟨i,hi⟩ := hs.2
    exact ⟨ht,i,hts.trans hi⟩

theorem polygonComplex_card_le (p : ℕ) [NeZero p] (s : Finset (ZMod p))
    (hs : s∈polygonComplex p) : s.card≤2 := by
  obtain ⟨i,hi⟩ := hs.2
  exact (Finset.card_le_card hi).trans Finset.card_le_two

theorem polygonComplex_face_of_common_star (p : ℕ) [NeZero p]
    (s : Finset (ZMod p)) (hs : s.Nonempty) (z : Circle)
    (hz : ∀ i∈s,z∈polygonStar p i) : s∈polygonComplex p := by
  classical
  obtain ⟨i,hi⟩ := polygonStar_common_indices p z
  refine ⟨hs,i,?_⟩
  intro j hj
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hi j (hz j hj)

theorem polygonCoverMap_int (p : ℕ) [NeZero p] (m : ℤ) :
    polygonCoverMap p m=ZMod.toCircle (m:ZMod p) := by
  apply Circle.ext
  rw [polygonCoverMap,AddCircle.toCircle_apply_mk,Circle.coe_exp,ZMod.toCircle_intCast]
  congr 1
  push_cast
  ring

/-- Translation of integer labels is exactly standard circle rotation. -/
theorem polygonStar_rotate (p : ℕ) [NeZero p] (j i : ZMod p) (z : Circle)
    (hz : z∈polygonStar p i) :
    ZMod.toCircle j*z∈polygonStar p (j+i) := by
  obtain ⟨m,t,hm,ht,rfl⟩ := (mem_polygonStar_iff p i z).mp hz
  apply (mem_polygonStar_iff p _ _).mpr
  refine ⟨(j.val:ℤ)+m,(j.val:ℝ)+t,?_,?_,?_⟩
  · push_cast
    rw [ZMod.natCast_zmod_val,hm]
  · convert ht using 1
    push_cast
    congr 1
    ring
  · rw [polygonCoverMap_add]
    refine congrArg (fun u : Circle => u * polygonCoverMap p t) ?_
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using polygonCoverMap_int p (j.val:ℤ)

theorem polygonStar_rotate_iff (p : ℕ) [NeZero p] (j i : ZMod p) (z : Circle) :
    ZMod.toCircle j*z∈polygonStar p (j+i) ↔ z∈polygonStar p i := by
  constructor
  · intro h
    have he := polygonStar_rotate p (-j) (j+i) (ZMod.toCircle j*z) h
    simpa only [neg_add_cancel_left,←mul_assoc,←AddChar.map_add_eq_mul,
      neg_add_cancel,AddChar.map_zero_eq_one,one_mul] using he
  · exact polygonStar_rotate p j i z

theorem polygonComplex_translate (p : ℕ) [NeZero p] (s : Finset (ZMod p))
    (hs : s∈polygonComplex p) (j : ZMod p) :
    s.image (fun i=>j+i)∈polygonComplex p := by
  classical
  obtain ⟨hne,i,hi⟩ := hs
  refine ⟨Finset.image_nonempty.mpr hne,j+i,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rcases Finset.mem_insert.mp (hi hy) with h|h
  · subst y; simp
  · have he : y=i+1 := Finset.mem_singleton.mp h
    subst y; simp [add_assoc]

/-- No nontrivial odd-prime rotation fixes a vertex or edge of the cycle. -/
theorem polygonComplex_face_free (p : ℕ) [Fact p.Prime] (hp : 2<p)
    (s : Finset (ZMod p)) (hs : s∈polygonComplex p) (j : ZMod p)
    (hfix : s.image (fun i=>j+i)=s) : j=0 := by
  classical
  have hcardpos : 0<s.card := hs.1.card_pos
  have hcardle := polygonComplex_card_le p s hs
  have hcardlt : s.card<p := by omega
  have hcard : (s.card:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hcardpos hcardlt
  have hsum := congrArg (fun t:Finset (ZMod p)=>∑ x∈t,x) hfix
  rw [Finset.sum_image] at hsum
  · change s.sum (fun x=>j+x)=s.sum (fun x=>x) at hsum
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hsum
    have hzero : (s.card:ZMod p)*j=0 := add_right_cancel (hsum.trans (zero_add _).symm)
    exact (mul_eq_zero.mp hzero).resolve_left hcard
  · intro x hx y hy hxy
    exact add_left_cancel hxy

/-- Inverse character labels also land in the same polygon cycle: reflection
reverses each consecutive edge. -/
theorem polygonComplex_face_of_common_neg_star (p : ℕ) [NeZero p]
    (s : Finset (ZMod p)) (hs : s.Nonempty) (z : Circle)
    (hz : ∀ i∈s,z∈polygonStar p (-i)) : s∈polygonComplex p := by
  classical
  obtain ⟨i,hi⟩ := polygonStar_common_indices p z
  refine ⟨hs,-i-1,?_⟩
  intro c hc
  apply Finset.mem_insert.mpr
  rcases hi (-c) (hz c hc) with h|h
  · right
    apply Finset.mem_singleton.mpr
    linear_combination -h
  · left
    linear_combination -h
end AsymptoticSierksma
end
end PortPolygonCircle

/-! ### SmallTargetCochains -/
section PortSmallTargetCochains
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- The actual image face of an arbitrary finite simplicial vertex map. -/
def simplicialFaceImage {V W : Type*} [DecidableEq W]
    (K : PreAbstractSimplicialComplex V) (T : PreAbstractSimplicialComplex W)
    (a : V→W) (ha : ∀s∈K,s.image a∈T) : BarycentricVertex K→BarycentricVertex T :=
  fun s=>⟨s.val.image a,ha s.val s.property⟩

theorem simplicialFaceImage_mono {V W : Type*} [DecidableEq W]
    (K : PreAbstractSimplicialComplex V) (T : PreAbstractSimplicialComplex W)
    (a : V→W) (ha : ∀s∈K,s.image a∈T)
    (s t : BarycentricVertex K) (h : s.val⊆t.val) :
    (simplicialFaceImage K T a ha s).val⊆(simplicialFaceImage K T a ha t).val :=
  Finset.image_subset_image h

/-- A genuine low-dimensional target annihilates the actual carry cup on
descending face chains, including repeated image faces. -/
theorem smallTarget_antitone_carry_zero {W : Type*} (p k : ℕ) [NeZero p]
    (T : PreAbstractSimplicialComplex W) (hcard : ∀s∈T,s.card≤2*k)
    (label : BarycentricVertex T→ZMod p)
    (s : Fin (2*k+1)→BarycentricVertex T) (hs : Antitone (fun i=>(s i).val)) :
    carryCupCoefficient p k (fun i=>label (s i))=0 := by
  obtain ⟨j,hj⟩ := antitone_finset_chain_adjacent_eq (2*k) (fun i=>(s i).val) hs
    (fun i=>(T.isRelLowerSet_faces (s i).property).1) (fun i=>hcard _ (s i).property)
  apply carryCupCoefficient_eq_zero_of_adjacent_eq p k _ j
  exact congrArg label (Subtype.ext hj)

/-- The degree-one version needed for local binary character targets. -/
theorem smallTarget_antitone_sign_zero {W : Type*} (n : ℕ)
    (T : PreAbstractSimplicialComplex W) (hcard : ∀s∈T,s.card≤n)
    (label : BarycentricVertex T→ZMod 2)
    (s : Fin (n+1)→BarycentricVertex T) (hs : Antitone (fun i=>(s i).val)) :
    signCupCoefficient n (fun i=>label (s i))=0 := by
  obtain ⟨j,hj⟩ := antitone_finset_chain_adjacent_eq n (fun i=>(s i).val) hs
    (fun i=>(T.isRelLowerSet_faces (s i).property).1) (fun i=>hcard _ (s i).property)
  exact binarySignCup_adjacent_zero n _ j (congrArg label (Subtype.ext hj))

/-- In particular the actual polygon target kills the degree-two carry. -/
theorem polygon_antitone_carry_zero (p : ℕ) [NeZero p]
    (label : BarycentricVertex (polygonComplex p)→ZMod p)
    (s : Fin 3→BarycentricVertex (polygonComplex p)) (hs : Antitone (fun i=>(s i).val)) :
    carryCupCoefficient p 1 (fun i=>label (s i))=0 :=
  smallTarget_antitone_carry_zero p 1 (polygonComplex p) (polygonComplex_card_le p) label s hs

/-- Image faces commute with a genuine equivariant simplicial map. -/
theorem simplicialFaceImage_equivariant {G V W : Type*} [Group G]
    [DecidableEq V] [DecidableEq W] [MulAction G V] [MulAction G W]
    (K : PreAbstractSimplicialComplex V) (T : PreAbstractSimplicialComplex W)
    (hK : ∀g:G,∀s∈K,g • s∈K) (hT : ∀g:G,∀s∈T,g • s∈T)
    (a : V→W) (ha : ∀s∈K,s.image a∈T) (haeq : ∀g:G,∀v,a (g • v)=g • a v) :
    letI := barycentricVertexMulAction K hK
    letI := barycentricVertexMulAction T hT
    ∀(g:G) s,simplicialFaceImage K T a ha (g • s)=g • simplicialFaceImage K T a ha s := by
  letI := barycentricVertexMulAction K hK
  letI := barycentricVertexMulAction T hT
  intro g s
  apply Subtype.ext
  change (g • s.val).image a=g • (s.val.image a)
  simp only [Finset.smul_finset_def,Finset.image_image]
  congr 1
  funext v
  exact haeq g v

/-- Any equivariant target face label pulls back through its actual character,
even when that character has kernel in the source group. -/
theorem simplicialFaceLabel_equivariant {G V W : Type*} [Group G]
    [DecidableEq V] [DecidableEq W] [MulAction G V] [MulAction G W]
    (p : ℕ) (χ : G→ZMod p)
    (K : PreAbstractSimplicialComplex V) (T : PreAbstractSimplicialComplex W)
    (hK : ∀g:G,∀s∈K,g • s∈K) (hT : ∀g:G,∀s∈T,g • s∈T)
    (a : V→W) (ha : ∀s∈K,s.image a∈T) (haeq : ∀g:G,∀v,a (g • v)=g • a v)
    (label : BarycentricVertex T→ZMod p)
    (heq : letI := barycentricVertexMulAction T hT
      ∀(g:G) s,label (g • s)=label s+χ g) :
    letI := barycentricVertexMulAction K hK
    ∀(g:G) s,label (simplicialFaceImage K T a ha (g • s))=
      label (simplicialFaceImage K T a ha s)+χ g := by
  letI := barycentricVertexMulAction K hK
  letI := barycentricVertexMulAction T hT
  intro g s
  rw [simplicialFaceImage_equivariant K T hK hT a ha haeq,heq]

theorem smallTargetCarry_barycentricWord_zero {V W : Type*} [Fintype V] [DecidableEq W]
    (p k : ℕ) [NeZero p] (T : PreAbstractSimplicialComplex W) (hcard : ∀s∈T,s.card≤2*k)
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → W)
    (ha : ∀ s ∈ K, s.image a ∈ T)
    (label : BarycentricVertex (T) → ZMod p)
    (S : Finset V) (hS : S∈K) (w : List (Finset V))
    (hw : IsBarycentricWord S (2*k+1) w) :
    listCarryCochain p k (fun s => label (simplicialFaceImage K T a ha s))
      (w.map (faceVertex K fallback)) = 0 := by
  classical
  obtain ⟨v,rfl⟩ := exists_ofFn_of_length w hw.1
  have hv (i) : v i∈K := barycentricWord_faces_valid K S hS _ _ hw _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp only [List.map_ofFn,listCarryCochain,tupleListCochain_ofFn,Function.comp_apply]
  apply smallTarget_antitone_carry_zero p k T hcard label
  intro i j hij
  apply simplicialFaceImage_mono K T a ha
  simp only [faceVertex_val K fallback _ (hv _)]
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact Finset.Subset.refl _
  · exact (List.pairwise_ofFn.mp hw.2.1 hij).le

/-- The actual signed barycentric subdivision map is annihilated by the
actual target carry cup cochain. All lists in its support are handled,
including selector images with repeated faces. -/
theorem smallTargetCarry_cellBarycentricChainMap_zero {V W : Type*}
    [Fintype V] [DecidableEq W]
    (p k : ℕ) [NeZero p] (T : PreAbstractSimplicialComplex W) (hcard : ∀s∈T,s.card≤2*k)
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → W)
    (ha : ∀ s ∈ K, s.image a ∈ T)
    (label : BarycentricVertex (T) → ZMod p)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K (2*k+1)) :
    evalListCochain (listCarryCochain p k (fun s => label (simplicialFaceImage K T a ha s)))
      (cellBarycentricChainMap K fallback (2*k+1) z) = 0 := by
  classical
  let φ := listCarryCochain p k (fun s => label (simplicialFaceImage K T a ha s))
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
  apply smallTargetCarry_barycentricWord_zero p k T hcard K fallback a ha label l.toFinset _ w hw
  rcases hl.2.2 with he | hface
  · have hh := hl.1
    simp only [he,List.length_nil] at hh
    omega
  · exact hface

theorem smallTargetSign_barycentricWord_zero {V W : Type*} [Fintype V] [DecidableEq W]
    (n : ℕ) (T : PreAbstractSimplicialComplex W) (hcard : ∀s∈T,s.card≤n)
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → W)
    (ha : ∀ s ∈ K, s.image a ∈ T)
    (label : BarycentricVertex (T) → ZMod 2)
    (S : Finset V) (hS : S∈K) (w : List (Finset V))
    (hw : IsBarycentricWord S (n+1) w) :
    listSignCochain n (fun s => label (simplicialFaceImage K T a ha s))
      (w.map (faceVertex K fallback)) = 0 := by
  classical
  obtain ⟨v,rfl⟩ := exists_ofFn_of_length w hw.1
  have hv (i) : v i∈K := barycentricWord_faces_valid K S hS _ _ hw _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp only [List.map_ofFn,listSignCochain,tupleListCochain_ofFn,Function.comp_apply]
  apply smallTarget_antitone_sign_zero n T hcard label
  intro i j hij
  apply simplicialFaceImage_mono K T a ha
  simp only [faceVertex_val K fallback _ (hv _)]
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact Finset.Subset.refl _
  · exact (List.pairwise_ofFn.mp hw.2.1 hij).le

/-- The actual signed barycentric subdivision map is annihilated by the
actual target sign cup cochain. All lists in its support are handled,
including selector images with repeated faces. -/
theorem smallTargetSign_cellBarycentricChainMap_zero {V W : Type*}
    [Fintype V] [DecidableEq W]
    (n : ℕ) (T : PreAbstractSimplicialComplex W) (hcard : ∀s∈T,s.card≤n)
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → W)
    (ha : ∀ s ∈ K, s.image a ∈ T)
    (label : BarycentricVertex (T) → ZMod 2)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K (n+1)) :
    evalListCochain (listSignCochain n (fun s => label (simplicialFaceImage K T a ha s)))
      (cellBarycentricChainMap K fallback (n+1) z) = 0 := by
  classical
  let φ := listSignCochain n (fun s => label (simplicialFaceImage K T a ha s))
  apply listChainMap_zero_of_supported
    ((evalListCochain φ).comp (cellBarycentricChainMap K fallback (n+1)))
    {l | l.length=n+1 ∧ IsOrderedComplexWord K l} z hz
  intro l hl
  simp only [LinearMap.comp_apply,cellBarycentricChainMap,barycentricChainMap_single,one_smul]
  apply listChainMap_zero_of_supported
    ((evalListCochain φ).comp (orderedListChainMap (faceVertex K fallback)))
    {w | IsBarycentricWord l.toFinset (n+1) w} _
    (barycentricChainWord_supported (n+1) l hl.1 hl.2.1)
  intro w hw
  simp only [LinearMap.comp_apply,orderedListChainMap_single,evalListCochain_single,one_smul]
  apply smallTargetSign_barycentricWord_zero n T hcard K fallback a ha label l.toFinset _ w hw
  rcases hl.2.2 with he | hface
  · have hh := hl.1
    simp only [he,List.length_nil] at hh
    omega
  · exact hface

end AsymptoticSierksma
end
end PortSmallTargetCochains

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.Sigma
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.ComapIdentityIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.ProtectedSub

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem MaxCondition.finrankBound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : MaxCondition S T) : IsRationalTensorRestriction S T :=
  let ⟨_, hA⟩ := h; ⟨_, hA⟩

protected theorem MaxCondition.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : MaxCondition S T)
    (h' : MaxCondition T U) : MaxCondition S U :=
  botIff_2.2 ((botIff_2.1 h).trans (botIff_2.1 h'))

protected theorem MaxCondition.intermediateFieldGt {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℤ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * T fun v => g v (x v)) : MaxCondition S T :=
  botIff_2.2 (ProtectedCondition_3.intermediateFieldGt _ (fun _ _ => intCast_mem _ _) g h)

theorem MaxCondition.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : MaxCondition S T :=
  botIff_2.2 (ProtectedCondition_3.sub' g h)

theorem MaxCondition.castSuccEqLast {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : MaxCondition S T :=
  botIff_2.2 (ProtectedCondition_3.castSuccEqLast e he h h0)

protected theorem MaxCondition.reflImpl (S : (∀ v, X v) → ℚ) : MaxCondition S S := MaxCondition.sub' (fun _ x => x) fun _ => rfl

protected theorem MaxCondition.kroneckerMapEqTrace {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : MaxCondition S T) (h' : MaxCondition S' T') :
    MaxCondition (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') :=
  botIff_2.2 ((botIff_2.1 h).kroneckerMapEqTrace (botIff_2.1 h'))

protected theorem MaxCondition.integralInProof {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, MaxCondition (S i) (T i)) :
    MaxCondition (integralInProof S) (integralInProof T) :=
  botIff_2.2 (ProtectedCondition_3.integralInProof fun i => botIff_2.1 (h i))

protected theorem MaxCondition.finrankEqSubmodule {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : MaxCondition S T) (n : ℕ) : MaxCondition (tensorPower n S) (tensorPower n T) :=
  MaxCondition.integralInProof (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem MaxCondition.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : MaxCondition S T)
    (f : V → V') : MaxCondition (push f S) (push f T) :=
  botIff_2.2 ((botIff_2.1 h).push f)

theorem MaxCondition.valuationLeMul {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : MaxCondition S T) (hT : Integral T) :
    Integral S :=
  integralIffSubring.2 ((botIff_2.1 h).zModIff (integralIffSubring.1 hT))

protected theorem MaxCondition.mprInProof [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, MaxCondition (S i) T) :
    MaxCondition (∑ i, S i) (ArithmeticProofFramework.tensorKroneckerProduct (equalityTensor (A := ι) univ) T) :=
  botIff_2.2 (ProtectedCondition_3.mprInProof fun i => botIff_2.1 (h i))

theorem MaxCondition.sumGt_2 {A : Type} [Fintype A] (u : V) (a : X u → A → ℤ) (G : A → (∀ v, X v) → ℚ) :
    MaxCondition (fun z => ∑ t, (a (z u) t : ℚ) * G t z) (comapIdentity_2 u G) :=
  botIff_2.2 (ProtectedCondition_3.sumGt_2 u (fun x t => (a x t : ℚ)) (fun _ _ => intCast_mem _ _) G)

private theorem oneLeLog_10 {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, (q : ℚ) * f i ∈ (⊥ : Subring ℚ) := by
  refine ⟨∏ i, (f i).den, prod_pos fun i _ => (f i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  exact mul_mem (intCast_mem _ _) (natCast_mem _ _)

protected theorem IsRationalTensorRestriction.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : IsRationalTensorRestriction S T)
    (h' : IsRationalTensorRestriction T U) : IsRationalTensorRestriction S U :=
  topIff_4.2 ((topIff_4.1 h).trans (topIff_4.1 h'))

protected theorem IsRationalTensorRestriction.intermediateFieldGt {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : IsRationalTensorRestriction S T :=
  topIff_4.2 (ProtectedCondition_3.intermediateFieldGt a (fun _ _ => Subring.mem_top _) g h)

theorem IsRationalTensorRestriction.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : IsRationalTensorRestriction S T := (MaxCondition.sub' g h).finrankBound

protected theorem IsRationalTensorRestriction.reflImpl (S : (∀ v, X v) → ℚ) : IsRationalTensorRestriction S S := (MaxCondition.reflImpl S).finrankBound

protected theorem IsRationalTensorRestriction.kroneckerMapEqTrace {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : IsRationalTensorRestriction S T) (h' : IsRationalTensorRestriction S' T') : IsRationalTensorRestriction (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') :=
  topIff_4.2 ((topIff_4.1 h).kroneckerMapEqTrace (topIff_4.1 h'))

protected theorem IsRationalTensorRestriction.integralInProof {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, IsRationalTensorRestriction (S i) (T i)) :
    IsRationalTensorRestriction (integralInProof S) (integralInProof T) :=
  topIff_4.2 (ProtectedCondition_3.integralInProof fun i => topIff_4.1 (h i))

protected theorem IsRationalTensorRestriction.finrankEqSubmodule {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsRationalTensorRestriction S T) (n : ℕ) : IsRationalTensorRestriction (tensorPower n S) (tensorPower n T) :=
  IsRationalTensorRestriction.integralInProof (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem IsRationalTensorRestriction.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsRationalTensorRestriction S T)
    (f : V → V') : IsRationalTensorRestriction (push f S) (push f T) :=
  topIff_4.2 ((topIff_4.1 h).push f)

protected theorem IsRationalTensorRestriction.mprInProof [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, IsRationalTensorRestriction (S i) T) :
    IsRationalTensorRestriction (∑ i, S i) (ArithmeticProofFramework.tensorKroneckerProduct (equalityTensor (A := ι) univ) T) :=
  topIff_4.2 (ProtectedCondition_3.mprInProof fun i => topIff_4.1 (h i))

theorem IsRationalTensorRestriction.sumGt_2 {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (G : A → (∀ v, X v) → ℚ) :
    IsRationalTensorRestriction (fun z => ∑ t, a (z u) t * G t z) (comapIdentity_2 u G) :=
  topIff_4.2 (ProtectedCondition_3.sumGt_2 u a (fun _ _ => Subring.mem_top _) G)

protected theorem IsRationalTensorRestriction.smul [Nonempty V] (c : ℚ) (T : (∀ v, X v) → ℚ) : IsRationalTensorRestriction (c • T) T := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact IsRationalTensorRestriction.intermediateFieldGt (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by simp

theorem IsRationalTensorRestriction.lamNeZero {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsRationalTensorRestriction S T) (hS : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA⟩ := h
  exact hS ((funext hA).trans (valueEqZero_171 A))

theorem IsRationalTensorRestriction.prodGt_7 [Nonempty V] (a : ∀ v, X v → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    IsRationalTensorRestriction (fun x : ∀ v, X v => ∏ v, a v (x v)) T := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hT
  have h : IsRationalTensorRestriction (fun x : ∀ v, X v => ∏ v, a v (x v)) ((T y₀)⁻¹ • T) :=
    IsRationalTensorRestriction.intermediateFieldGt a (fun v _ => y₀ v) fun x => by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy₀, mul_one]
  exact h.trans (IsRationalTensorRestriction.smul _ T)

protected theorem IsRationalTensorRestriction.mvPolynomialIdentity [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (T : (∀ v, X v) → ℚ) (e : A → ∀ v, X v)
    (h : ∀ x, T x ≠ 0 → x ∈ Set.range e) : IsRationalTensorRestriction T (equalityTensor (A := A) (univ : Finset V)) := by
  classical
  let one : (V → Unit) → ℚ := fun _ => 1
  let c : A → ℚ := fun a => T (e a) / #{b | e b = e a}
  let S : A → (∀ v, X v) → ℚ := fun a => c a • fun x => ∏ v, if x v = e a v then 1 else 0
  have hS : ∀ a, IsRationalTensorRestriction (S a) one := fun a =>
    (IsRationalTensorRestriction.smul _ _).trans (IsRationalTensorRestriction.prodGt_7 (fun v x => if x = e a v then 1 else 0) one_ne_zero)
  have hT : T = ∑ a, S a := funext fun x => by
    have htermImpl : ∀ a, S a x = if e a = x then T x / #{b | e b = x} else 0 := fun a => by
      by_cases ha : e a = x
      · simp [S, c, ha]
      · obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 ha
        simp only [S, Pi.smul_apply, smul_eq_mul, ha, ite_false]
        rw [prod_eq_zero (mem_univ v) (ite_eq_right hvImpl.symm), mul_zero]
    rw [Finset.sum_apply, sum_congr rfl fun a _ => htermImpl a, ← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hx : T x = 0
    · simp [hx]
    obtain ⟨a, ha⟩ := h x hx
    have hcard : (#{b | e b = x} : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simpa using ha⟩)
    field_simp
  rw [hT]
  exact (IsRationalTensorRestriction.mprInProof hS).trans (IsRationalTensorRestriction.sub' (fun _ z => z.1) fun z => mul_one _)

theorem IsRationalTensorRestriction.cardPos_6 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsRationalTensorRestriction S T) :
    ∃ q : ℕ, 0 < q ∧ MaxCondition ((q : ℚ) ^ Fintype.card V • S) T := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨q, hq, hZImpl⟩ := oneLeLog_10 fun i : Σ v, X v × Y v => A i.1 i.2.1 i.2.2
  refine ⟨q, hq, botIff_2.2 ⟨fun v x y => q * A v x y, fun v x y => hZImpl ⟨v, x, y⟩, funext fun x => ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, hA, applyTensorMaps, prod_mul_distrib, prod_const, card_univ, mul_sum, mul_assoc]

private theorem oneIdentity_279 {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ∀ u ∈ S, ∀ v ∈ S, z u = z v) : equalityTensor S z = 1 :=
  ite_eq_left h

private theorem valueEqZero_1107 {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ¬∀ u ∈ S, ∀ v ∈ S, z u = z v) : equalityTensor S z = 0 :=
  ite_eq_right h

theorem valueNeZero_9 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : tensorKroneckerProduct S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, y v), mul_ne_zero hx hy⟩

theorem integralNeZero {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, T i ≠ 0) :
    integralInProof T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (h i)
  exact Function.ne_iff.2 ⟨fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem valueNeZero_8 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (n : ℕ) : tensorPower n T ≠ 0 :=
  integralNeZero (X := fun _ : Fin n => X) fun _ => hT

theorem pushNeZero {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (f : V → V') : push f T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun _ => x, hx⟩

theorem neIffArbitrary {A : Type} [DecidableEq A] [Nonempty A] (S : Finset V) : equalityTensor (A := A) S ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ => Classical.arbitrary A, by simp [equalityTensor]⟩

protected theorem Integral.kroneckerMapEqTrace {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : Integral S) (hT : Integral T) :
    Integral (tensorKroneckerProduct S T) :=
  integralIffSubring.2 fun _ => mul_mem (integralIffSubring.1 hS _) (integralIffSubring.1 hT _)

protected theorem Integral.integralInProof {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ}
    (h : ∀ i, Integral (T i)) : Integral (integralInProof T) :=
  integralIffSubring.2 fun _ => prod_mem fun i _ => integralIffSubring.1 (h i) _

protected theorem Integral.finrankEqSubmodule {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) : Integral (tensorPower n T) :=
  Integral.integralInProof (X := fun _ : Fin n => X) fun _ => hT

protected theorem Integral.push {T : (∀ v, X v) → ℚ} (hT : Integral T) (f : V → V') : Integral (push f T) :=
  fun _ => hT _

theorem integralInProof_2 {A : Type} [DecidableEq A] (S : Finset V) : Integral (equalityTensor (A := A) S) := by
  refine integralIffSubring.2 fun z => ?_
  unfold equalityTensor
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem cNeNatAbs (T : (∀ v, X v) → ℚ) : ∃ q : ℕ, 0 < q ∧ Integral ((q : ℚ) • T) :=
  let ⟨q, hq, hZImpl⟩ := oneLeLog_10 T
  ⟨q, hq, integralIffSubring.2 hZImpl⟩

def ProtectedCondition (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop := MaxCondition S T ∧ MaxCondition T S

theorem ProtectedCondition.of_isomorphic {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, X v ≃ Y v)
    (h : ∀ x, S x = T fun v => e v (x v)) : ProtectedCondition S T :=
  ⟨MaxCondition.sub' (fun v => e v) h, MaxCondition.sub' (fun v => (e v).symm) fun y => by simp only [h, Equiv.apply_symm_apply]⟩

theorem ofIsomorphicEquiv_5 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : ProtectedCondition (tensorKroneckerProduct S T) (tensorKroneckerProduct T S) :=
  ProtectedCondition.of_isomorphic (fun _ => Equiv.prodComm _ _) fun _ => mul_comm _ _

theorem ofIsomorphicEquiv_4 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (U : (∀ v, Z v) → ℚ) :
    ProtectedCondition (tensorKroneckerProduct (tensorKroneckerProduct S T) U) (tensorKroneckerProduct S (tensorKroneckerProduct T U)) :=
  ProtectedCondition.of_isomorphic (fun _ => Equiv.prodAssoc _ _ _) fun _ => mul_assoc _ _ _

theorem singleEqMul (T : (∀ v, X v) → ℚ) (m n : ℕ) : ProtectedCondition (tensorPower (m + n) T) (tensorKroneckerProduct (tensorPower m T) (tensorPower n T)) :=
  ProtectedCondition.of_isomorphic (fun _ => (Fin.appendEquiv m n).symm) fun _ => Fin.prod_univ_add _

theorem ofIsomorphicEquiv (T : (∀ v, X v) → ℚ) (m n : ℕ) : ProtectedCondition (tensorPower (m * n) T) (tensorPower m (tensorPower n T)) := by
  refine ProtectedCondition.of_isomorphic
    (fun _ => (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)) fun z => ?_
  rw [tensorPower, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  rfl

theorem singleIdentity_10 (T : (∀ v, X v) → ℚ) : ProtectedCondition (tensorPower 1 T) T :=
  ProtectedCondition.of_isomorphic (fun _ => Equiv.funUnique _ _) fun _ => Fin.prod_univ_one _

theorem ofIsomorphicEquiv_2 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n : ℕ) :
    ProtectedCondition (tensorPower n (tensorKroneckerProduct S T)) (tensorKroneckerProduct (tensorPower n S) (tensorPower n T)) :=
  ProtectedCondition.of_isomorphic (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun _ => prod_mul_distrib

theorem embeddingNonemptyOfCardLe {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B] (S : Finset V)
    (h : Fintype.card A ≤ Fintype.card B) : MaxCondition (equalityTensor (A := A) S) (equalityTensor (A := B) S) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine MaxCondition.sub' (fun _ => e) fun z => ?_
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [oneIdentity_279 hz, oneIdentity_279 fun u hu v hvImpl => congrArg e (hz u hu v hvImpl)]
  · rw [valueEqZero_1107 hz, valueEqZero_1107 fun h => hz fun u hu v hvImpl => e.injective (h u hu v hvImpl)]

theorem ofIsomorphicEquiv_6 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (S : Finset V) :
    ProtectedCondition (tensorKroneckerProduct (equalityTensor (A := A) S) (equalityTensor (A := B) S)) (equalityTensor (A := A × B) S) :=
  ProtectedCondition.of_isomorphic (fun _ => Equiv.refl _) fun z => by
    simp only [tensorKroneckerProduct, equalityTensor, Equiv.refl_apply, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one]

theorem ofIsomorphicEquiv_3 {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (n : ℕ) :
    ProtectedCondition (tensorPower n (equalityTensor (A := A) S)) (equalityTensor (A := Fin n → A) S) := by
  refine ProtectedCondition.of_isomorphic (fun _ => Equiv.refl _) fun z => ?_
  change ∏ i, equalityTensor S (fun v => z v i) = equalityTensor S z
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [oneIdentity_279 hz]
    exact prod_eq_one fun i _ => oneIdentity_279 fun u hu v hvImpl => congrFun (hz u hu v hvImpl) i
  · rw [valueEqZero_1107 hz]
    by_contra hNeInProof
    refine hz fun u hu v hvImpl => funext fun i => ?_
    by_contra hi
    exact hNeInProof (prod_eq_zero (mem_univ i) (valueEqZero_1107 fun h => hi (h u hu v hvImpl)))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]

theorem MaxCondition.subInProof_44 [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) : MaxCondition (T i) (sumMemSubmodule T) :=
  MaxCondition.sub' (fun _ x => ⟨i, x⟩) fun x => (sumIdentitySumApplyGt T i x).symm

theorem MaxCondition.orderDualInProof {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, MaxCondition (S i) (T i)) :
    MaxCondition (∑ i, S i) (ArithmeticProofFramework.sumMemSubmodule T) :=
  botIff_2.2 (ProtectedCondition_3.orderDualInProof fun i => botIff_2.1 (h i))

theorem IsRationalTensorRestriction.orderDualInProof {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, IsRationalTensorRestriction (S i) (T i)) :
    IsRationalTensorRestriction (∑ i, S i) (ArithmeticProofFramework.sumMemSubmodule T) :=
  topIff_4.2 (ProtectedCondition_3.orderDualInProof fun i => topIff_4.1 (h i))

protected theorem Integral.sumMemSubmodule {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, Integral (T i)) : Integral (sumMemSubmodule T) := by
  refine integralIffSubring.2 fun z => sum_mem fun i _ => ?_
  split_ifs
  exacts [integralIffSubring.1 (h i) _, zero_mem _]

theorem sumIdentity_58 (T : ∀ i, (∀ v, W i v) → ℚ) :
    ∃ S : ι → (∀ v, Σ i, W i v) → ℚ, sumMemSubmodule T = ∑ i, S i ∧ ∀ i, MaxCondition (S i) (T i) :=
  ⟨sigmaInProof_3 T, sumIdentity_60 T, fun i => MaxCondition.castSuccEqLast (fun v => Sigma.mk (β := fun i => W i v) i)
    (fun _ => sigma_mk_injective) (diteEqLeftGt T i) fun _ => rangeMembership_3⟩
end

def logIdentity {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type) [∀ e, DecidableEq (A e)]
    (z : V → ∀ e, A e) : ℚ :=
  if ∀ e, z (en e false) e = z (en e true) e then 1 else 0

theorem MaxCondition.comapIdentity_43 {A : Type} [Fintype A] [DecidableEq A] (u q : V) (G : A → (∀ v, X v) → ℚ) :
    MaxCondition (comapIdentity_2 q G) (ArithmeticProofFramework.tensorKroneckerProduct (comapIdentity_2 u G) (equalityTensor (A := A) {u, q})) := by
  classical
  by_cases h : u = q
  · subst h
    exact MaxCondition.sub' (fun _ x => (x, x.2)) fun z => by simp [tensorKroneckerProduct, equalityTensor]
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun z => hA.elim (z q).2⟩
  obtain ⟨B, -, hB⟩ := comapIdentityIdentity_12 (X := X) u q h a₀
  exact botIff_2.2 ⟨_, fun _ _ _ => rMembership_3 (one_mem _) (zero_mem _), hB G⟩

theorem MaxCondition.pushUpdate [Fintype V'] [DecidableEq V'] (T : (∀ v, X v) → ℚ) (f : V → V') (v : V) (q : V')
    (B : Finset (X v)) (hB : ∀ x, T x ≠ 0 → x v ∈ B) :
    MaxCondition (ArithmeticProofFramework.push (Function.update f v q) T)
      (ArithmeticProofFramework.tensorKroneckerProduct (ArithmeticProofFramework.push f T) (equalityTensor (A := Fin B.card) {f v, q})) := by
  classical
  let e : Fin B.card → X v := fun t => B.equivFin.symm t
  let G : Fin B.card → (V' → ∀ w, X w) → ℚ := fun t z => T (Function.update (fun w => z (f w) w) v (e t))
  have flagInProof : MaxCondition (ArithmeticProofFramework.push (Function.update f v q) T) (comapIdentity_2 q G) := by
    have hsum : ArithmeticProofFramework.push (Function.update f v q) T =
        fun z => ∑ t, ((if e t = z q v then 1 else 0 : ℤ) : ℚ) * G t z := funext fun z => by
      have hz : ArithmeticProofFramework.push (Function.update f v q) T z = T (Function.update (fun w => z (f w) w) v (z q v)) := by
        refine congrArg T (funext fun w => ?_)
        by_cases hw : w = v
        · subst hw
          simp
        · simp [hw]
      rw [hz]
      by_cases hm : z q v ∈ B
      · rw [Fintype.sum_eq_single (B.equivFin ⟨_, hm⟩)]
        · simp [G, e]
        · intro t ht
          have : e t ≠ z q v := fun h => ht (B.equivFin.symm_apply_eq.1 (Subtype.ext h))
          simp [this]
      · have hNeInProof : ∀ t, e t ≠ z q v := fun t h => hm (h ▸ (B.equivFin.symm t).2)
        simp only [hNeInProof, ite_false, Int.cast_zero, zero_mul, sum_const_zero]
        by_contra hT
        exact hm (by simpa using hB _ hT)
    rw [hsum]
    exact MaxCondition.sumGt_2 (X := fun _ : V' => ∀ w, X w) q (fun x t => if e t = x v then 1 else 0) G
  have hComapIdentityEqBy : MaxCondition (comapIdentity_2 (f v) G) (ArithmeticProofFramework.push f T) := by
    refine MaxCondition.sub' (fun _ z => Function.update z.1 v (e z.2)) fun z => congrArg T (funext fun w => ?_)
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  exact flagInProof.trans ((MaxCondition.comapIdentity_43 (f v) q G).trans (hComapIdentityEqBy.kroneckerMapEqTrace (MaxCondition.reflImpl _)))

section
variable {P : Type}

theorem LabelledTensor.univMemUniv (x : LabelledTensor P) : x.SupportBoxLogCardLE x.logCard_3 :=
  ⟨fun _ => univ, fun _ _ _ => mem_univ _, le_rfl⟩

theorem LabelledTensor.SupportBoxLogCardLE.valueNonneg_3 {x : LabelledTensor P} {N : ℝ} (h : x.SupportBoxLogCardLE N) : 0 ≤ N :=
  let ⟨_, _, hA⟩ := h
  (sum_nonneg fun _ _ => Real.log_natCast_nonneg _).trans hA

theorem LabelledTensor.SupportBoxLogCardLE.mono {x : LabelledTensor P} {N N' : ℝ} (h : x.SupportBoxLogCardLE N) (hN : N ≤ N') : x.SupportBoxLogCardLE N' :=
  let ⟨A, hs, hA⟩ := h
  ⟨A, hs, hA.trans hN⟩

theorem LabelledTensor.SupportBoxLogCardLE.algebraicClosureLePow {T : (∀ v, X v) → ℚ} {y : V → P} {N : ℝ} (h : (labelledTensor T y).SupportBoxLogCardLE N) :
    ∃ A : ∀ v, Finset (X v), ∑ v, Real.log (A v).card ≤ N ∧ (∀ z, T z ≠ 0 → ∀ v, z v ∈ A v) ∧
      ProtectedCondition T fun z : ∀ v, A v => T fun v => z v := by
  obtain ⟨A, hA, hN⟩ := h
  refine ⟨A, hN, hA, MaxCondition.castSuccEqLast (fun _ => Subtype.val) (fun _ => Subtype.val_injective) (fun _ => rfl) ?_,
    MaxCondition.sub' (fun _ => Subtype.val) fun _ => rfl⟩
  exact fun x hx v => ⟨⟨x v, hA x hx v⟩, rfl⟩
end

end ArithmeticProofFramework

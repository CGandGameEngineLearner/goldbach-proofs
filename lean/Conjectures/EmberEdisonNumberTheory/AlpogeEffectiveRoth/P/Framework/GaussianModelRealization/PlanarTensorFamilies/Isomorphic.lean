module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.Loc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory
open Flat (Vleft)

structure PostCarrier_2 : Type 1 where
  L : Type
  X : L → Type
  [blankInProof_4 : Fintype L]
  [blankInProof_3 : DecidableEq L]
  [hFinitePlaceIdentity : ∀ l, Fintype (X l)]
  d : L → EuclideanPlane
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  hBlankEqZero : ∀ l, wt l (blank l) = 0

attribute [instance] PostCarrier_2.blankInProof_4 PostCarrier_2.blankInProof_3 PostCarrier_2.hFinitePlaceIdentity

inductive weierstrassCurveSubmodule (L : Type) : Type
  | o | z | t
  | hidImpl (l : L)
  deriving DecidableEq

namespace weierstrassCurveSubmodule
variable {L : Type}

def isomorphicImpl_2 (L : Type) : Option (Option (Option L)) ≃ weierstrassCurveSubmodule L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => hidImpl l
  invFun | o => none | z => some none | t => some (some none) | hidImpl l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance [Fintype L] : Fintype (weierstrassCurveSubmodule L) := Fintype.ofEquiv _ (isomorphicImpl_2 L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : weierstrassCurveSubmodule L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (hidImpl l) := by
  rw [← (isomorphicImpl_2 L).prod_comp]
  simp only [Fintype.prod_option, mul_assoc]
  rfl

@[reducible] def evalEqZero_3 (O Z K : Type) (X : L → Type) : weierstrassCurveSubmodule L → Type := weierstrassCurveSubmodule.rec O Z K X

def recInProof_4 {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) : ∀ v, evalEqZero_3 O Z K X v :=
  weierstrassCurveSubmodule.rec a b k x

def encodeBound (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, evalEqZero_3 O Z K X v where
  toFun p := recInProof_4 p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (hidImpl l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem pointsNeMvPolynomial {O Z K : Type} {X : L → Type} (x : ∀ v, evalEqZero_3 O Z K X v) : ∃ a b k y, x = recInProof_4 a b k y :=
  ⟨_, _, _, _, ((encodeBound O Z K X).right_inv x).symm⟩

end weierstrassCurveSubmodule

def PostCarrier_2.surjectiveIffValuation (H : PostCarrier_2) (h s : ℝ) : weierstrassCurveSubmodule H.L → EuclideanPlane := weierstrassCurveSubmodule.rec 0 !₂[0, h] !₂[0, s] H.d

structure subringInProof_5 (H : PostCarrier_2) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [blankInProof_5 : Fintype O]
  [zMod_35 : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] subringInProof_5.blankInProof_5 subringInProof_5.zMod_35

namespace subringInProof_5
variable {H : PostCarrier_2} {K : Type} [Fintype K]

@[reducible] def recZMod (A : subringInProof_5 H K) (h s : ℝ) : kroneckerMapTraceEnd where
  V := weierstrassCurveSubmodule H.L
  X := weierstrassCurveSubmodule.evalEqZero_3 A.O A.Z K H.X
  hFinitePlaceIdentity := weierstrassCurveSubmodule.rec A.blankInProof_5 A.zMod_35 inferInstance H.hFinitePlaceIdentity
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.hidImpl l)
  y := H.surjectiveIffValuation h s
  wt := weierstrassCurveSubmodule.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  finsuppStrictBound := 0

variable {A B C : subringInProof_5 H K} {h s G : ℝ}

theorem recZModEqSum (A : subringInProof_5 H K) (h s : ℝ) (a b k x) :
    (A.recZMod h s).supportLeUniv (weierstrassCurveSubmodule.recInProof_4 a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  have : (A.recZMod h s).supportLeUniv (weierstrassCurveSubmodule.recInProof_4 a b k x) = A.w a + 0 + 0 + ∑ l, H.wt l (x l) + 0 :=
    congrArg (· + (0 : ℝ)) (weierstrassCurveSubmodule.sum_eq _)
  simpa using this

theorem recZModIdentity (A : subringInProof_5 H K) (h s : ℝ) (a b k) : (A.recZMod h s).supportLeUniv (weierstrassCurveSubmodule.recInProof_4 a b k H.blank) = A.w a := by
  simp [recZModEqSum, H.hBlankEqZero]

def MeasureSubgroupEquivCondition (A B : subringInProof_5 H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧ ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem MeasureSubgroupEquivCondition.evalDistinct (hr : A.MeasureSubgroupEquivCondition B) (h s : ℝ) : (A.recZMod h s).ZXCondition (B.recZMod h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M : weierstrassCurveSubmodule H.L → (∀ v, (A.recZMod h s).X v) → (∀ v, (B.recZMod h s).X v) → ℚ := fun v x x' =>
    weierstrassCurveSubmodule.rec (P (x .o) (x' .o)) (Q (x .z) (x' .z)) (if x' .t = x .t then 1 else 0)
      (fun l => if x' (.hidImpl l) = x (.hidImpl l) then 1 else 0) v
  have key : ∀ a b k x a' b' k' x', ∏ v, M v (weierstrassCurveSubmodule.recInProof_4 a b k x) (weierstrassCurveSubmodule.recInProof_4 a' b' k' x') =
      if k' = k ∧ x' = x then P a a' * Q b b' else 0 := fun a b k x a' b' k' x' => by
    rw [weierstrassCurveSubmodule.prod_eq]
    change P a a' * Q b b' * (if k' = k then 1 else 0) * ∏ l, (if x' l = x l then (1 : ℚ) else 0) = _
    rw [prod_ite_zero]
    by_cases hk : k' = k <;> simp [hk, funext_iff]
  refine kroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases.evalDistinct (prodIdentityLoc (H.surjectiveIffValuation h s) M ?_ ?_ ?_)
  · rintro (_ | _ | _ | l) x₁ x₂ x₁' x₂' e e'
    · simp only [M, e .o rfl, e' .o rfl]
    · simp only [M, e .z rfl, e' .z rfl]
    · simp only [M, e .t rfl, e' .t rfl]
    · simp only [M, e (.hidImpl l) rfl, e' (.hidImpl l) rfl]
  · intro x
    obtain ⟨a, b, k, x, rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x
    refine (hT a b k x).trans (Eq.trans ?_ (@Equiv.sum_comp _ _ _ _ (_) _ (weierstrassCurveSubmodule.encodeBound B.O B.Z K H.X) _))
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
    change _ = ∑ k', ∑ x', (∏ v, M v (weierstrassCurveSubmodule.recInProof_4 a b k x) (weierstrassCurveSubmodule.recInProof_4 a' b' k' x')) * B.T a' b' k' x'
    simp [key, ite_and]
  · intro x x' _ h1
    obtain ⟨a, b, k, x, rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x
    obtain ⟨a', b', k', x', rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x'
    rw [key] at h1
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := ite_ne_right_iff.1 h1
    rw [recZModEqSum, recZModEqSum]
    exact add_le_add_left (hw _ _ (left_ne_zero_of_mul h2)) _

omit [Fintype K] in
theorem MeasureSubgroupEquivCondition.iteMulIteNeRightIff (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.MeasureSubgroupEquivCondition B := by
  classical
  refine ⟨fun a a' => if a' = f a then 1 else 0, fun b b' => if b' = g b then 1 else 0, fun a b k x => ?_,
    fun a a' h => ?_⟩
  · simp [hT, ite_mul]
  · rw [(ite_ne_right_iff.1 h).1]
    exact hw a

@[reducible] def add (A B : subringInProof_5 H K) : subringInProof_5 H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => subringInProof_5.add

omit [Fintype K] in
theorem MeasureSubgroupEquivCondition.elimSumSumType (hr : A.MeasureSubgroupEquivCondition B) (C : subringInProof_5 H K) : (A ⊞ C).MeasureSubgroupEquivCondition (B ⊞ C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0,
    Sum.elim (fun b => Sum.elim (Q b) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b <;> simp [hT]
  · rintro (a | a) (a' | a') h
    · exact hw a a' h
    · exact absurd rfl h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

omit [Fintype K] in
theorem swapLeRfl (A B : subringInProof_5 H K) : (A ⊞ B).MeasureSubgroupEquivCondition (B ⊞ A) :=
  .iteMulIteNeRightIff Sum.swap Sum.swap (by rintro (_ | _) (_ | _) <;> rfl) (by rintro (_ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem equivSumAssoc (A B C : subringInProof_5 H K) : ((A ⊞ B) ⊞ C).MeasureSubgroupEquivCondition (A ⊞ B ⊞ C) :=
  .iteMulIteNeRightIff (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> exact le_rfl)

omit [Fintype K] in
theorem equivSumAssoc_2 (A B C : subringInProof_5 H K) : (A ⊞ B ⊞ C).MeasureSubgroupEquivCondition ((A ⊞ B) ⊞ C) :=
  .iteMulIteNeRightIff (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm (by rintro (_ | _ | _) (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem inlLeRfl_2 (A B : subringInProof_5 H K) : A.MeasureSubgroupEquivCondition (A ⊞ B) := .iteMulIteNeRightIff .inl .inl (fun _ _ => rfl) fun _ => le_rfl

end subringInProof_5
end ArithmeticProofFramework.FlatRealization.BlankFlatTheory

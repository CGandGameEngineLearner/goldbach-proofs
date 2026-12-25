module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.SumAssocG
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.Submodule
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {I I' submoduleSubmonoidEnd Kv : Type} {n : ℕ}

def InrInlCondition (X : I → submoduleSubmonoidEnd ⊕ Option Kv → F) : Prop := ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 →
  (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k)

def InrInlCondition_2 [LT I] (T : submoduleSubmonoidEnd → Prop) (X : I → submoduleSubmonoidEnd ⊕ Option Kv → F) : Prop := ∀ p q u, p < q → q < u →
  X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

def algebraMapMemEval (X : Fin (n + 1) → submoduleSubmonoidEnd ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → submoduleSubmonoidEnd ⊕ Option Kv → F)

lemma valueEqZero_549 : algebraMapMemEval X 0 = 0 := rfl
lemma succIdentity_12 (p : Fin n) :
    algebraMapMemEval X p.succ = if X p.succ (.inr none) = 1 then p.succ else algebraMapMemEval X p.castSucc := rfl

lemma inrEqOne_3 (q : Fin (n + 1)) :
    algebraMapMemEval X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ algebraMapMemEval X q ∧ X (algebraMapMemEval X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [valueEqZero_549]
  | succ q ih =>
    rw [succIdentity_12]
    split_ifs with r
    · exact ⟨le_rfl, fun p l _ => ⟨l, r⟩⟩
    · exact ⟨ih.1.trans q.castSucc_lt_succ.le, fun p l a =>
        ih.2 p (Fin.le_castSucc_iff.2 (l.lt_of_ne fun j => r (j ▸ a))) a⟩

def CondSuccCondition : Prop := ∀ p : Fin n, InrInlCondition fun c : Bool => X (cond c p.succ (algebraMapMemEval X p.castSucc))

lemma genIff (c : InrInlCondition_2 (fun _ => True) X) : CondSuccCondition X ↔ InrInlCondition X := by
  refine ⟨fun H p q => ?_, fun H p _ _ => H _ _⟩
  wlog l : p ≤ q generalizing p q
  · exact fun a b t i => (this q p (le_of_not_ge l) b a (fun j => (t j).symm) i).symm
  induction q using WellFoundedLT.induction with | ind q ih => ?_
  obtain rfl | l := l.eq_or_lt
  · simp
  cases q using Fin.cases with | zero => simp at l | succ q => ?_
  intro a b t i
  obtain ⟨f1, f2⟩ := (inrEqOne_3 X _).2 p (Fin.le_castSucc_iff.2 l) a
  have f3Impl := (inrEqOne_3 X _).1.trans_lt q.castSucc_lt_succ
  have g : ∀ j, X p (.inl j) = X (algebraMapMemEval X q.castSucc) (.inl j) := fun j =>
    f1.eq_or_lt.elim (fun e => e ▸ rfl) fun e => c _ _ _ e f3Impl a f2 b (fun j _ => t j) j trivial
  exact (ih _ f3Impl f1 a f2 g i).trans (H q false true f2 b (fun j => (g j).symm.trans (t j)) i)

lemma succEqCastSucc (U : Fin (n + 1) → submoduleSubmonoidEnd ⊕ Option Kv → F) : (∀ p, U p = X (algebraMapMemEval X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun H => by simp +contextual [H, valueEqZero_549, succIdentity_12], fun ⟨a, b⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact a
  | succ p ih =>
    rw [succIdentity_12]
    split_ifs with r
    exacts [funext fun i => (b p i).1 r, (funext fun i => (b p i).2 r).trans ih]
end

variable [Fintype submoduleSubmonoidEnd] [Fintype Kv]

lemma cardGt_10 {ι : Type} (u : Bool → submoduleSubmonoidEnd ⊕ Option Kv → ι) :
    SubmoduleValCondition (10 ^ 6 * (card submoduleSubmonoidEnd + card Kv + 2)) fun x => adjoinEqTop (InrInlCondition fun c i => x (u c i)) :=
  submoduleInProof_40 (submoduleInProof_27 (actOutMatrix _ _ _ _ (.existsArithmeticAbelianHeights (u true (.inr none))) (actOutMatrix _ _ _ _ (.existsArithmeticAbelianHeights (u false (.inr none)))
    (submoduleGt_5 (submoduleCard_8 (σ := 1) (by simp)) fun y : Bool × _ => u y.1 y.2))) (by simp; omega))
    fun x => by split_ifs <;> simp [InrInlCondition, DeductionImpl, *]

lemma curryGt : SubmoduleValCondition (10 ^ 7 * ((n + 1) * (card submoduleSubmonoidEnd + card Kv + 1)))
    fun x : Fin (n + 1) × (submoduleSubmonoidEnd ⊕ Option Kv) → F => adjoinEqTop (CondSuccCondition x.curry) := by
  let V := Fin (n + 1) × (submoduleSubmonoidEnd ⊕ Option Kv)
  have x : ∀ p i, CompCondition fun z : V ⊕ V → F => z (.inl (p, i)) := fun _ _ => .existsArithmeticAbelianHeights _
  have u : ∀ p i, CompCondition fun z : V ⊕ V → F => z (.inr (p, i)) := fun _ _ => .existsArithmeticAbelianHeights _
  have start := submoduleGt_8 (u 0) (x 0)
  have step := submoduleGt fun p : Fin n => submoduleGt fun i => submoduleGt_3
    (submoduleGt_2 (x p.succ (.inr none)) (u p.succ i) (x p.succ i) fun r u v => r = 1 → u = v)
    (submoduleGt_2 (x p.succ (.inr none)) (u p.succ i) (u p.castSucc i) fun r u v => r ≠ 1 → u = v)
  have test := submoduleGt fun p : Fin n =>
    cardGt_10 (ι := V ⊕ V) fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGt_3 start step) test) (fun x y => x (algebraMapMemEval x.curry y.1, y.2)) fun x u => ?_)
    (by simp [V]; nlinarith)
  have e : (u = fun y => x (algebraMapMemEval x.curry y.1, y.2)) ↔ ∀ p, u.curry p = x.curry (algebraMapMemEval x.curry p) := by
    simp [funext_iff, V]
  refine (and_congr_left' (e.trans (succEqCastSucc ..)).symm).trans (and_congr_right fun a => ?_)
  refine forall_congr' fun p => iff_of_eq (congrArg _ ?_)
  subst a
  ext (_ | _) <;> rfl

lemma curryIdentity [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (submoduleSubmonoidEnd ⊕ Option Kv) → F) → submoduleInProof_3,
    SubmoduleValCondition (10 ^ 7 * (card I * (card submoduleSubmonoidEnd + card Kv + 1))) Φ ∧ (∀ x, SignTypeExactsCondition (Φ x)) ∧
    ∀ x, InrInlCondition_2 (fun _ => True) x.curry → Φ x = adjoinEqTop (InrInlCondition x.curry) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨_, submoduleInProof_27 (submoduleGt_5 (curryGt (n := n)) (Prod.map o id)) (by rw [e]), fun _ => SignTypeExactsCondition.adjoinEqTop _,
    fun x c => propextExactsEq ?_⟩
  refine (genIff _ fun p q u l1 l2Impl => c _ _ _ (o.strictMono l1) (o.strictMono l2Impl)).trans ?_
  exact (o.surjective.forall₂ (p := fun p q => x.curry p (.inr none) = 1 → x.curry q (.inr none) = 1 →
    (∀ t, x.curry p (.inl t) = x.curry q (.inl t)) → ∀ k, x.curry p (.inr k) = x.curry q (.inr k))).symm

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory

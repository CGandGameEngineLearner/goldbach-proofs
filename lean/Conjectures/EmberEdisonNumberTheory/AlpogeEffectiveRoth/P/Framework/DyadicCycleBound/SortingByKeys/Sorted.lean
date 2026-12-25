module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.ArithmeticAction
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.Submodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {J : Type} [Fintype J] {n : ℕ}

def SCondition {R : Type} (e : J ≃ Fin n) (k : J → R) : Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s

lemma existsSConditionSubmodule {C : Type} [Fintype C] [Nonempty C] (e : J ≃ Fin (n + 1)) {T : ℕ} (hn : n + 1 ≤ 2 ^ T)
    (hC : card C ≤ T + 1) : ∃ σ : (J → C → F) → J ≃ J, (∀ c : J → C → F, SCondition e fun s => c (σ c s)) ∧
      submoduleInProof_14 (10 ^ 5 * (n + 1) * (T + 1) ^ 3) fun x : Bool × J × C → F =>
        adjoinEqTop (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t)) := by
  let grpOverEqSpan := (Fintype.equivFin C).symm
  let f := fun (c : J → C → F) (p : Fin (n + 1)) => normedFieldEqNorm fun i => c (e.symm p) (grpOverEqSpan i)
  obtain ⟨L, r, h1, h2, h3⟩ := existsSubmodule_2 (n := n) grpOverEqSpan hn
  refine ⟨fun c => e.trans ((Tuple.sort (f c)).trans e.symm), fun c s s' s'' l l' k => ?_, ?_⟩
  · have m := Tuple.monotone_sort (f c)
    have k' : f c (Tuple.sort (f c) (e s)) = f c (Tuple.sort (f c) (e s'')) :=
      congrArg (fun r : C → F => normedFieldEqNorm fun i => r (grpOverEqSpan i)) k
    have := injectiveInProof (le_antisymm ((m l').trans k'.ge) (m l))
    exact funext (grpOverEqSpan.surjective.forall.2 (congrFun this))
  have h4 := submoduleInProof_126 (J := Bool × Fin (n + 1)) (submoduleSubmonoidEnd := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1) (b := 8 * (T + 1))
    (by simp) (by rw [pow_succ]; omega) (by simp; omega)
  have h5 : submoduleInProof_14 _ (submoduleInProof_134 (n := n + 1) grpOverEqSpan) := submoduleInProof_40 (submoduleCard (h2.mul (h4.comp h1))) h3
  refine (submoduleGt_5 h5 fun y => (y.1, e.symm y.2.1, y.2.2)).mono ?_ fun x => propextExactsEq ?_
  · have a1 : (T + 1 + 1) ^ 2 ≤ (2 * (T + 1)) ^ 2 := by gcongr; omega
    have a2 : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by simp) _
    have a3 : n * (5 * (card C + T) + 3) ≤ (n + 1) * (13 * (T + 1) ^ 3) := by gcongr <;> omega
    have a4Impl : (n + 1) * T ≤ (n + 1) * (T + 1) ^ 3 := by gcongr; omega
    have ackBound_2 := Nat.mul_le_mul_left (2 * (n + 1) * (8 * (T + 1))) a1
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((n + 1) * (T + 1) ^ 3)]
  · simp only [e.symm.surjective.forall, Equiv.trans_apply, Equiv.apply_symm_apply, f]

variable {J' Kv : Type} {b s s' : ℕ} {ValuationCondition : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma SubmoduleValuationConditionCondition_2.isLocalRingIdentity [Nonempty J] (h : SubmoduleValuationConditionCondition_2 Kv s ValuationCondition φ) (k : J → Option (Fin b) → F) :
    SubmoduleValuationConditionCondition Kv s (ValuationCondition k) (φ k) :=
  submoduleInProof_14.comp h (g := fun x => Sum.elim x fun p => k p.1 p.2) (by rintro (_ | _); exacts [CompCondition.existsArithmeticAbelianHeights _, CompCondition.const _])

lemma SubmoduleValuationConditionCondition_2.sorted (h : SubmoduleValuationConditionCondition_2 Kv s ValuationCondition φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : submoduleInProof_14 s' fun x : Bool × J × Option (Fin b) → F =>
      adjoinEqTop (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    SubmoduleValuationConditionCondition Kv (card J * (b + 1) + (s' + s)) (fun c => ValuationCondition (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  have n1 := h'.comp (g := fun (y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F) i =>
    y (cond i.1 (.inr i.2) (.inl (.inl i.2.1, .inl i.2.2)))) fun _ => CompCondition.existsArithmeticAbelianHeights _
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 n1 h) (fun x i => x (.inl (σ (fun a t => x (.inl a, .inl t)) i.1), .inl i.2))
    fun x u => ?_) (by simp)
  simp only [Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun H => funext fun i => H i.1 i.2, fun H _ _ => congrFun H _⟩).trans (and_congr_right ?_)
  rintro rfl
  rfl

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl

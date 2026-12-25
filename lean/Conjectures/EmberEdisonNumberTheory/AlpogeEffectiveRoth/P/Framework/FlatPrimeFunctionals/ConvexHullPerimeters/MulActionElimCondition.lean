module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.EquivPermRangeChainData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.TellSetoid

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (Vleft)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev ElimCondition (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def evalIdentity_2 (T : (∀ v, X v) → ℚ) (x : ElimCondition T) : ℚ := T x.1

def setoidInProof (T : (∀ v, X v) → ℚ) (v : V) : Setoid (ElimCondition T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem elimCondition_6 (hT : T ≠ 0) : Nonempty (ElimCondition T) :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; ⟨⟨x, hx⟩⟩

theorem evalIdentityNeZero (hT : T ≠ 0) : evalIdentity_2 T ≠ 0 :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; Function.ne_iff.2 ⟨⟨x, hx⟩, hx⟩

theorem xIdentity_59 {x x' : ElimCondition T} (h : ∀ v, setoidInProof T v x x') : x = x' := Subtype.ext (funext h)

private theorem elimPosIdentity {P : Type} [Fintype P] (π : P → V) :
    (elimPos (evalIdentity_2 T) fun p x => x.1 (π p)) = elimPos T fun p x => x (π p) := by
  classical
  funext z
  rw [elimPos, elimPos, ← sum_filter_of_ne (s := univ) (p := fun x => T x ≠ 0) fun x _ hx h0 => hx (by simp [h0])]
  rw [sum_subtype (p := fun x => T x ≠ 0) (F := inferInstance) _ fun x => by simp]
  rfl

variable (G : Flat)

theorem polynomialEqEvalIdentity [Nonempty V] (y : V → EuclideanPlane) : G.val (labelledTensor T y) = polynomialElimPos G (evalIdentity_2 T) y (setoidInProof T) := by
  have h : (elimPos T fun v x => x v) = T := funext fun z => by
    rw [elimPos, sum_eq_single z (fun x _ hx => ite_eq_right fun hz => hx (funext hz).symm) (by simp)]
    simp
  conv_lhs => rw [← h, ← elimPosIdentity fun v => v, polynomialEqSetoid]
  rfl

theorem polynomialEqEvalIdentity_2 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (y : V × A → EuclideanPlane) :
    G.val (labelledTensor (subalgebraInProof_23 T A) y) = polynomialElimPos G (evalIdentity_2 T) y fun p => setoidInProof T p.1 := by
  have h : subalgebraInProof_23 T A = elimPos T fun p x => x p.1 := funext fun z => sum_congr rfl fun x _ => hqEq Iff.rfl
  rw [h, ← elimPosIdentity Prod.fst, polynomialEqSetoid]
  rfl

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem logEqSubmoduleCard (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : logInProof_26 T v = submoduleCard_2 (setoidInProof T v) := by
  classical
  rw [logInProof_26, submoduleCard_2, setoidInProof, Nat.card_congr (Setoid.quotientKerEquivRange _), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)

@[reducible] def mulActionElimCondition (h : EquivPermRangeChainData T ξ Y Γ ρ) : MulAction Γ (ElimCondition T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x := Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem setoidBound_5 (h : EquivPermRangeChainData T ξ Y Γ ρ) (e : E) : setoidInProof T (.inl false) ≤ setoidInProof T (.inr e) :=
  fun x x' hx => h.zXConditionY x.1 x'.1 x.2 x'.2 hx e

theorem setoidBound_4 (h : EquivPermRangeChainData T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') : setoidInProof T (.inr e) ≤ setoidInProof T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem letIInProof_4 (h : EquivPermRangeChainData T ξ Y Γ ρ) (g : Γ) (x : ElimCondition T) :
    letI := mulActionElimCondition h; evalIdentity_2 T (g • x) = evalIdentity_2 T x := h.inv g x.1

theorem letIInProof_14 (h : EquivPermRangeChainData T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := mulActionElimCondition h; TellCondition Γ (setoidInProof T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem letIInProof_16 (h : EquivPermRangeChainData T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := mulActionElimCondition h; TellCondition_2 Γ (setoidInProof T v) := by
  let := mulActionElimCondition h
  have end' : ∀ s, TellCondition_2 Γ (setoidInProof T (.inl s)) := fun s x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [end' s, (end' false).mono (setoidBound_5 h e)]

end chain

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory

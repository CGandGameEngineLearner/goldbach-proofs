module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.ValuationConditionGt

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

variable {O P Q G J J' : Type}

abbrev valuationStrictBound [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := existsMatrixFull (fun _ => 1) φ v (some p)

def PlaceCondition_4 (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma sumIdentity_32 (φ : O → Option P) (v : O → F) (p : P) : valuationStrictBound φ v p = ∑ o, adjoinEqTop (φ o = some p) * v o := by
  simp [valuationStrictBound, existsMatrixFull]

lemma sumEqSingleZeroMulEq (h : PlaceCondition_4 φ) {o : O} (e : φ o = some p) : valuationStrictBound φ v p = v o := by
  rw [sumIdentity_32, Fintype.sum_eq_single o fun o' n => by rw [valueEqZero_9 fun e' => n (h _ _ _ e' e), zero_mul]]
  simp [e]

lemma valueEqZero_228 (e : ∀ o, φ o ≠ some p) : valuationStrictBound φ v p = 0 := by
  rw [sumIdentity_32]; exact sum_eq_zero fun o _ => by rw [valueEqZero_9 (e o), zero_mul]

lemma existsZeroNeOne (e : valuationStrictBound φ v p = 1) : ∃ o, φ o = some p := by
  by_contra h
  rw [valueEqZero_228 fun o e => h ⟨o, e⟩] at e
  exact zero_ne_one e

lemma sumIdentityEq_2 {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : valuationStrictBound φ v p = valuationStrictBound φ' v q := by
  simp only [sumIdentity_32, e]

lemma bindIdentity_7 [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    valuationStrictBound ψ (valuationStrictBound φ v) q = valuationStrictBound (fun o => (φ o).bind ψ) v q := by
  simp only [sumIdentity_32, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  cases h : φ o with
  | none => simp
  | some p => simp [indepInProof_5]
end

def mvPolynomialEqT (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma inlIff_2 {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : mvPolynomialEqT Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold mvPolynomialEqT
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma PlaceCondition_4.mvPolynomialEqT {Ψ : O → Option (G × (J ⊕ P))} (h : PlaceCondition_4 Ψ) : PlaceCondition_4 (mvPolynomialEqT Ψ) := fun a b p e e' =>
  h a b _ (inlIff_2.1 e) (inlIff_2.1 e')

def aevalIdentity_5 (Ψ : O → Option (G × (J ⊕ P))) (toAffinePoint_50 : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (toAffinePoint_50 (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {toAffinePoint_50 : G × J → Option (G × Q)} {o : O} {g : G}

lemma aevalIdentityIffBind {q : Q} : aevalIdentity_5 Ψ toAffinePoint_50 o = some (g, .inl q) ↔ (mvPolynomialEqT Ψ o).bind toAffinePoint_50 = some (g, q) := by
  unfold aevalIdentity_5 mvPolynomialEqT
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma aevalIdentityIffInr {j : P} : aevalIdentity_5 Ψ toAffinePoint_50 o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold aevalIdentity_5
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma PlaceCondition_4.aevalIdentity_5 (h : PlaceCondition_4 Ψ) (h' : PlaceCondition_4 toAffinePoint_50) : PlaceCondition_4 (aevalIdentity_5 Ψ toAffinePoint_50) := by
  rintro a b ⟨g, q | j⟩ e e'
  · obtain ⟨p, e1, e2⟩ := Option.bind_eq_some_iff.1 (aevalIdentityIffBind.1 e)
    obtain ⟨p', e3Impl, e4⟩ := Option.bind_eq_some_iff.1 (aevalIdentityIffBind.1 e')
    obtain rfl := h' _ _ _ e2 e4
    exact h.mvPolynomialEqT _ _ _ e1 e3Impl
  · exact h _ _ _ (aevalIdentityIffInr.1 e) (aevalIdentityIffInr.1 e')

lemma aevalIdentityNeNone (h : Ψ o ≠ none) (h' : ∀ p, mvPolynomialEqT Ψ o = some p → toAffinePoint_50 p ≠ none) : aevalIdentity_5 Ψ toAffinePoint_50 o ≠ none := by
  unfold aevalIdentity_5
  rcases e : Ψ o with _ | ⟨g, s | s⟩
  · exact absurd e h
  · simpa using h' (g, s) (inlIff_2.2 e)
  · simp

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma aevalIdentityIdentity_41 (q : Q) : valuationStrictBound (aevalIdentity_5 Ψ toAffinePoint_50) v (g, .inl q) = valuationStrictBound toAffinePoint_50 (valuationStrictBound (mvPolynomialEqT Ψ) v) (g, q) := by
  rw [bindIdentity_7]; exact sumIdentityEq_2 fun _ => aevalIdentityIffBind
lemma aevalIdentityEqInr (j : P) : valuationStrictBound (aevalIdentity_5 Ψ toAffinePoint_50) v (g, .inr j) = valuationStrictBound Ψ v (g, .inr j) := sumIdentityEq_2 fun _ => aevalIdentityIffInr
lemma inlIdentity_35 (p : G × J) : valuationStrictBound (mvPolynomialEqT Ψ) v p = valuationStrictBound Ψ v (p.1, .inl p.2) := sumIdentityEq_2 fun _ => inlIff_2
end

def addGtCard {T : ℕ} (d : P → zMod T) (φ : zMod T → J → Option P) (o : zMod T × J) : Option (zMod T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → zMod T} {φ : zMod T → J → Option P}
lemma latticeEqPeriodPair {o : zMod T × J} {p : zMod T × P} : addGtCard d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold addGtCard
  cases φ o.1 o.2 with
  | none => simp
  | some s => simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]; grind

lemma PlaceCondition_4.addGtCard (h : ∀ g, PlaceCondition_4 (φ g)) : PlaceCondition_4 (addGtCard d φ) := by
  rintro ⟨g, a⟩ ⟨g', b⟩ p e e'
  obtain ⟨e1, e2⟩ := latticeEqPeriodPair.1 e
  obtain ⟨e3Impl, e4⟩ := latticeEqPeriodPair.1 e'
  obtain rfl : g = g' := add_right_cancel (e2.trans e4.symm)
  exact congrArg _ (h g a b _ e1 e3Impl)

lemma addIdentity_222 [Fintype J] (v : zMod T × J → F) (g : zMod T) (p : P) :
    valuationStrictBound (addGtCard d φ) v (g + d p, p) = valuationStrictBound (φ g) (fun a => v (g, a)) p := by
  simp only [sumIdentity_32, latticeEqPeriodPair, Fintype.sum_prod_type, add_left_inj]
  rw [Fintype.sum_eq_single g fun g' n => by simp [n]]
  simp
end

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.AddGtCard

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

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma cardGt_7 {B : Type} [Fintype B] {p : (zMod T → ι ⊕ B → F) → Prop} {q : (zMod T → ι → F) → Prop}
    (h : subalgebraInProof_7 s fun x => adjoinEqTop (p x)) (f : (zMod T → ι → F) → zMod T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : subalgebraInProof_7 (card B + s) fun x => adjoinEqTop (q x) :=
  submoduleArg (elimGt_2 h) le_rfl fun x => (submoduleSubmoduleGt_5.sumEqCountP _ (e x)).symm

lemma addGt_40 {p q : (zMod T → ι → F) → Prop} (h : subalgebraInProof_7 s fun x => adjoinEqTop (p x)) (h' : subalgebraInProof_7 s' fun x => adjoinEqTop (q x)) :
    subalgebraInProof_7 (s + s') fun x => adjoinEqTop (p x ∧ q x) := submoduleArg (matrixIdentity_25 h h') le_rfl fun _ => submoduleEqMul _ _

lemma cardGt_8 {I : Type} [Fintype I] {p : I → (zMod T → ι → F) → Prop} (h : ∀ i, subalgebraInProof_7 s fun x => adjoinEqTop (p i x)) :
    subalgebraInProof_7 (card I * s) fun x => adjoinEqTop (∀ i, p i x) := by
  have key : ∀ S : Finset I, subalgebraInProof_7 (#S * s) fun x => adjoinEqTop (∀ i ∈ S, p i x) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact submoduleArg (matrixInProof_12.loc (oneGt (s := 0))) (by simp) fun x => by simp
    | insert i S hi ih => exact submoduleArg (addGt_40 (h i) ih) (by simp [hi, add_mul, add_comm]) fun x => by simp
  simpa using key univ

variable [Fintype J] [Fintype J']

def SubmoduleValuationConditionCondition (Kv : Type) (s : ℕ) (ValuationCondition : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  submoduleInProof_14 s fun x : (J ⊕ P) × (C ⊕ Kv) → F => adjoinEqTop (ValuationCondition (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = valuationStrictBound (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def ValuationConditionInlCondition (Kv : Type) (s : ℕ) (ValuationCondition : (zMod T × J → C → F) → Prop)
    (Ψ : (zMod T × J → C → F) → zMod T × J → Option (zMod T × P)) : Prop :=
  subalgebraInProof_7 s fun x : zMod T → (J ⊕ P) × (C ⊕ Kv) → F => adjoinEqTop (ValuationCondition (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = valuationStrictBound (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma ValuationConditionInlCondition.mono {ValuationCondition : (zMod T × J → C → F) → Prop} {Ψ : (zMod T × J → C → F) → zMod T × J → Option (zMod T × P)}
    (h : ValuationConditionInlCondition Kv s ValuationCondition Ψ) (hs : s ≤ s') : ValuationConditionInlCondition Kv s' ValuationCondition Ψ := matrixInProof_12.mono h hs

lemma SubmoduleValuationConditionCondition.addGtCard {ValuationCondition : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : SubmoduleValuationConditionCondition Kv s ValuationCondition φ) (d : P → zMod T) :
    ValuationConditionInlCondition Kv s (fun c => ∀ g, ValuationCondition fun a => c (g, a)) fun c => addGtCard d fun g => φ fun a => c (g, a) := by
  refine submoduleArg (prodGt_3 (submoduleGt_5 h fun y => (y.1.elim 0 d, y))) le_rfl fun x => ?_
  simp only [prodIdentity, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, forall_and]
  refine propextExactsEq (and_congr_right' ⟨fun H g p r => by rw [H, addIdentity_222], fun H g p r => ?_⟩)
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + d p := ⟨g - d p, by simp⟩
  rw [H, addIdentity_222]

def rangeEqD {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  valuationStrictBound (mvPolynomialEqT Ψ) (c · t) o

lemma ValuationConditionInlCondition.aevalIdentity_5 [Fintype C] [Fintype Kv] {ValuationCondition : (zMod T × J → C → F) → Prop} {zMod_275 : (zMod T × J' → C → F) → Prop}
    {Ψ : (zMod T × J → C → F) → zMod T × J → Option (zMod T × (J' ⊕ P))}
    {toAffinePoint_50 : (zMod T × J' → C → F) → zMod T × J' → Option (zMod T × Q)} (h : ValuationConditionInlCondition Kv s ValuationCondition Ψ) (h' : ValuationConditionInlCondition Kv s' zMod_275 toAffinePoint_50) :
    ValuationConditionInlCondition Kv (card J' * (card C + card Kv) + (s + s')) (fun c => ValuationCondition c ∧ zMod_275 (rangeEqD (Ψ c) c))
      fun c => aevalIdentity_5 (Ψ c) (toAffinePoint_50 (rangeEqD (Ψ c) c)) := by
  have h1 := argRelGt (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J ⊕ J' ⊕ P) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inl (.inl a, i.2)) (Sum.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inr p), i.2))))
    h fun _ => CompCondition.existsArithmeticAbelianHeights _
  have h2 := argRelGt (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J' ⊕ Q) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inl p), i.2))) h' fun _ => CompCondition.existsArithmeticAbelianHeights _
  refine submoduleArg (cardGt_7 (addGt_40 h1 h2) (fun x g i => valuationStrictBound (mvPolynomialEqT (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
    (fun o => x o.1 (.inl o.2, i.2)) (g, i.1)) fun x b => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := J'), Sum.forall (α := Q), aevalIdentityIdentity_41, aevalIdentityEqInr]
  constructor
  · rintro ⟨⟨g1, e1⟩, g2, e2⟩
    obtain rfl : b = fun g i => valuationStrictBound (mvPolynomialEqT (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
        (fun o => x o.1 (.inl o.2, i.2)) (g, i.1) :=
      funext₂ fun g i => ((e1 g).1 i.1 i.2).trans (inlIdentity_35 _ (g, i.1)).symm
    exact ⟨rfl, ⟨g1, g2⟩, fun g => ⟨e2 g, (e1 g).2⟩⟩
  · rintro ⟨rfl, ⟨g1, g2⟩, e⟩
    exact ⟨⟨g1, fun g => ⟨fun _ _ => inlIdentity_35 .., (e g).2⟩⟩, g2, fun g => (e g).1⟩

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl

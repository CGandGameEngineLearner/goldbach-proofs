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

variable {I J J' submoduleSubmonoidEnd Kv tupleInProof_2 : Type}

def mvPolynomialInProof_2 [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def cardLeFactorial (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def mvPolynomialIdentity_6 (e : J → J') (f : tupleInProof_2 → Kv) (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) (p : J' × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ tupleInProof_2)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma constInProof_19 [Nonempty J] (e : J → J') (f : tupleInProof_2 → Kv) (p : J' × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ tupleInProof_2)) : CompCondition (mvPolynomialIdentity_6 e f · p) :=
  CompCondition.diteTrueDiteFalseGt (fun _ => .existsArithmeticAbelianHeights _) fun _ => .const _

lemma diteEqLeftEq_4 {e : J → J'} (he : e.Injective) (f : tupleInProof_2 → Kv) (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) (j k) :
    mvPolynomialIdentity_6 e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ i, e i = e j := ⟨j, rfl⟩
  rw [mvPolynomialIdentity_6, dite_eq_left o, he o.choose_spec]

lemma mapInlMapInrEq {e : J → J'} (he : e.Injective) {f : tupleInProof_2 → Kv} (hf : f.Surjective) (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) :
    PrImpl y = PrImpl (mvPolynomialIdentity_6 e f y) := by
  have h1 : PrImpl y = PrImpl fun p : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ tupleInProof_2) => y (p.1, p.2.map id f) := by
    simp only [PrImpl, hf.forall, Sum.map_inl, Sum.map_inr, id]
  rw [h1, prodIdentity_6 (K := Unit) (fun _ (p : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ tupleInProof_2)) => y (p.1, p.2.map id f)) (mvPolynomialIdentity_6 e f y) fun _ => e]
  · simp
  · intro j hj
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, (diteEqLeftEq_4 he ..).symm.trans hj, rfl⟩
    · simp [mvPolynomialIdentity_6, o] at hj
  · intro _ i _
    simp only [diteEqLeftEq_4 he]
    exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun j _ => ⟨fun o => he o, trivial⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma embeddingNonemptyOfCardLe_6 [Nonempty Kv] (grpOverEqSpan : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ) (hvImpl : card Kv ≤ v) :
    SubmoduleCardCondition_10 (N * (5 * (h + τ) + 3)) (N * τ) (submoduleInProof_134 (n := n + 1) grpOverEqSpan) (PrImpl (J := Fin (2 * N)) (submoduleSubmonoidEnd := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, h1, h2, h3, h4⟩ := existsSubmodule_5 grpOverEqSpan (hn.trans hN)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
    (by simp; omega)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using hvImpl)
  refine SubmoduleCardCondition_10.target ⟨_, inferInstance, L, r, ?_, submoduleInProof_27 h2 ?_, h3, h1, h4⟩ _ (constInProof_19 e _)
    (mapInlMapInrEq e.injective (Function.invFun_surjective e'.injective))
  · simpa using Nat.mul_le_mul_right τ hn
  · exact Nat.mul_le_mul_right _ (by omega)

lemma equivGtAdd [Nonempty I] [Nonempty Kv] (grpOverEqSpan : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ) (hvImpl : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, mvPolynomialInProof_2 (fun p => normedFieldEqNorm fun b => x (p, grpOverEqSpan b)) (σ x)) ∧
      InrInlCondition_7 (N * (5 * (h + τ) + 3)) (N * τ) (cardLeFactorial σ) (PrImpl (J := Fin (2 * N)) (submoduleSubmonoidEnd := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => normedFieldEqNorm fun b => x (o q, grpOverEqSpan b)), fun x p q l => ?_, ?_⟩
  · let key : Fin (n + 1) → ℕ := fun i => normedFieldEqNorm fun b => x (o i, grpOverEqSpan b)
    let order := Tuple.sort key
    obtain ⟨hmono, hstable⟩ := Tuple.eq_sort_iff.mp (show order = Tuple.sort key from rfl)
    have hpq := o.symm.strictMono l
    rcases (hmono hpq.le).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · have hle := hstable hpq.le heq
      have hne := order.injective.ne hpq.ne
      exact Or.inr ⟨heq, o.strictMono (lt_of_le_of_ne hle hne)⟩
  · refine ((embeddingNonemptyOfCardLe_6 grpOverEqSpan (e.symm.trans_le hI) hN hvImpl).comp (fun (x : I × Kv ⊕ I × Kv → F) y =>
      x (cond y.1 Sum.inr Sum.inl (o y.2.1, y.2.2))) fun _ => .existsArithmeticAbelianHeights _).congr fun x => propextExactsEq ?_
    rw [funext_iff, Prod.forall, o.surjective.forall]
    simp [cardLeFactorial]

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory

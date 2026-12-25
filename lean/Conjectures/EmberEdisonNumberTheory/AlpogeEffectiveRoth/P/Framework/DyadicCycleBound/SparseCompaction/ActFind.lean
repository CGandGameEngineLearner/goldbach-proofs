module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

def finrankBound_3 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def MvPolynomialSubringCondition (a κ n : ℕ) : Prop := finrankBound_3 a κ ≤ n ∧ n < finrankBound_3 a (κ + 1)

variable {a j k n κ w : ℕ}

lemma MvPolynomialSubringCondition.le (h : MvPolynomialSubringCondition a κ n) : n ≤ 2 ^ κ * a := Nat.le_of_lt_succ h.2

lemma existsFinrankBoundLtSuccOfLe (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), MvPolynomialSubringCondition a κ n := by
  have ex : ∃ κ, n < finrankBound_3 a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec ex⟩
  show finrankBound_3 a (Nat.find ex) ≤ n
  rcases e : Nat.find ex with _ | κ
  · exact Nat.zero_le _
  · exact not_lt.1 (Nat.find_min ex (by omega))

lemma finrankLeFactorial (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : finrankBound_3 a κ < 2 ^ (j + k + 1 + 1) := by
  rcases κ with _ | κ
  · exact Nat.two_pow_pos _
  · have h1 : 2 ^ κ * a ≤ 2 ^ j * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) ha
    have h2 : 0 < 2 ^ j * 2 ^ k := by positivity
    show 2 ^ κ * a + 1 < _
    rw [pow_succ, pow_succ, pow_add]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma sumIdentity_41 (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma powLeMul_4 {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (adjoinEqTop (MvPolynomialSubringCondition a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  rcases κ with _ | κ
  · have : wt (fun p : G × Q => (adjoinEqTop (MvPolynomialSubringCondition a 0 (wt fun i => S (p.1, p.2, i))) : F)) ≤ card G * card Q :=
      (card_le_univ _).trans (by simp)
    omega
  have key : wt (fun p : G × Q => (adjoinEqTop (MvPolynomialSubringCondition a (κ + 1) (wt fun i => S (p.1, p.2, i))) : F)) * (2 ^ κ * a) ≤ wt S := by
    rw [sumIdentity_41 S, wt, card_filter, sum_mul]
    refine sum_le_sum fun p _ => ?_
    split_ifs with c
    · rw [one_mul]; exact Nat.le_of_succ_le (pIff.1 c).1
    · simp
  refine Nat.le_of_mul_le_mul_left ?_ a0
  rw [pow_succ]; nlinarith

lemma submoduleGtAct_6 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, CompCondition (act · i)) (ho : CompCondition o)
    (hJImpl : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    submoduleInProof_14 (20 * (card J + 1) * (w + 1)) fun x => adjoinEqTop (o x = adjoinEqTop (wt (act x) < n)) := by
  have v : ∀ t, CompCondition fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
  have hc : ∀ (p : J → Prop) t, normedFieldEqNorm (valuationLeOne (w + 1) (addBound_2 p t)) = addBound_2 p t := fun p t =>
    kIdentity ((card_le_univ _).trans_lt hJImpl)
  have hw : ∀ x, wt (act x) = addBound_2 (act x · = 1) (card J) := fun x => by rw [addBoundIdentity, wt]; congr
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGtAddBound (fun j => (ha j).supportEqAlgebraMap Sum.inl) fun t k => v (t, k))
    (DyadicCycleBound.submoduleSubmoduleGt_5.submoduleGt_7 (w + 1) (fun k => v (.last _, k)) (fun k => CompCondition.const (valuationLeOne (w + 1) n k))
      (CompCondition.const 0) (ho.supportEqAlgebraMap Sum.inl))) (fun x p => valuationLeOne (w + 1) (addBound_2 (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, kIdentity hn, iffAIdentity, hw]
  refine ⟨fun h => ⟨funext fun p => congrFun (injectiveInProof ((h.1 p.1).trans (hc _ _).symm)) p.2, ?_⟩, ?_⟩
  · have := h.2
    rwa [h.1 (.last _)] at this
  · rintro ⟨rfl, h⟩
    refine ⟨fun t => hc (act x · = 1) t, ?_⟩
    exact h.trans (by rw [← hc (act x · = 1) (card J)]; rfl)

lemma submoduleGtAct_3 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, CompCondition (act · i)) (ho : CompCondition o)
    (hJImpl : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    submoduleInProof_14 (50 * (card J + 1) * (j + k + 2)) fun x => adjoinEqTop (o x = adjoinEqTop (MvPolynomialSubringCondition a κ (wt (act x)))) := by
  have v : ∀ t, CompCondition fun x : ι ⊕ Bool → F => x (.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
  have hJ' : card J < 2 ^ (j + k + 1 + 1) :=
    lt_trans (Nat.lt_succ_of_le hJImpl) (finrankLeFactorial (κ := j + 1) le_rfl hk)
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGt_3
    (submoduleGtAct_6 (fun i => (ha i).supportEqAlgebraMap Sum.inl) (v false) hJ' (finrankLeFactorial (κ := κ) (by omega) hk))
    (submoduleGtAct_6 (fun i => (ha i).supportEqAlgebraMap Sum.inl) (v true) hJ' (finrankLeFactorial (κ := κ + 1) (by omega) hk)))
    (submoduleGt_2 (ho.supportEqAlgebraMap Sum.inl) (v false) (v true) fun o p q => o = 1 ↔ p ≠ 1 ∧ q = 1))
    (fun x b => adjoinEqTop (wt (act x) < finrankBound_3 a (cond b (κ + 1) κ))) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * (j + k))])
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Bool.forall_bool, cond]
  refine and_congr_right fun h => ?_
  rw [h.1, h.2, iffAIdentity, ne_eq, pIff, pIff, not_lt, MvPolynomialSubringCondition]

end

end
end ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData

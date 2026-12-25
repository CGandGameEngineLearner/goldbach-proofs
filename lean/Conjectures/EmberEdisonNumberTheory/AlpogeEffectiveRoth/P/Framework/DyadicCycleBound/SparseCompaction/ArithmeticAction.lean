module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.ValuationConditionGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.ActFind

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

abbrev snocLast (submoduleSubmonoidEnd Kv : Type) := (Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv
abbrev arithmeticActionImpl {submoduleSubmonoidEnd Kv : Type} : snocLast submoduleSubmonoidEnd Kv := .inl (.inl true)

section
variable {J P V submoduleSubmonoidEnd Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma sumEqSingleMulEqZeroOfLeftEq (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) : existsMatrixFull S ν v (ν i) = v i := by
  rw [existsMatrixFull, Fintype.sum_eq_single i fun j n => mul_eq_zero_of_left (valueEqZero_9 fun o => n (h o.1 hi o.2)) _,
    oneIdentity_2 ⟨hi, rfl⟩, one_mul]

lemma valueEqZero_673 {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : existsMatrixFull S ν v p = 0 :=
  sum_eq_zero fun i _ => mul_eq_zero_of_left (valueEqZero_9 fun o => h ⟨i, o⟩) _

lemma oneIdentity_42 {x : P × snocLast submoduleSubmonoidEnd Kv → F} (h : ∀ i, x (i, arithmeticActionImpl) ≠ 1) : PrImpl x = 1 :=
  oneIdentity_2 ⟨fun i m => absurd m (h i), fun i _ m => absurd m.1 (h i)⟩

lemma arithmeticActionProdIdentityGt (x : J × snocLast submoduleSubmonoidEnd Kv → F) (hS : ∀ i, S i = x (i, arithmeticActionImpl)) (h : Set.InjOn ν {i | S i = 1}) :
    PrImpl (fun p : P × snocLast submoduleSubmonoidEnd Kv => existsMatrixFull S ν (fun i => x (i, p.2)) p.1) = PrImpl x := by
  have q : ∀ i, x (i, arithmeticActionImpl) = 1 → ∀ c, existsMatrixFull S ν (fun i => x (i, c)) (ν i) = x (i, c) :=
    fun i m c => sumEqSingleMulEqZeroOfLeftEq h ((hS i).trans m) _
  refine (prodIdentity_6 (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p m => ?_) fun _ i m => ⟨fun _ => q i m _,
    fun _ => q i m _, fun _ _ _ => rfl, fun j m' => ⟨fun o => h ((hS i).trans m) ((hS j).trans m') o,
    by simp only [q i m, q j m']⟩⟩).trans (Fintype.prod_unique _)
  by_contra n
  refine zero_ne_one ((valueEqZero_673 (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans m)

lemma prodIdentity_26 [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F) (Φ : (V → F) → submoduleInProof_3) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => existsMatrixFull S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h) (by simp) (fun p _ n => ?_) fun i m => ?_).symm
  · rw [← h0]
    exact congrArg Φ (funext fun c => valueEqZero_673 (by simpa using n) _)
  · exact congrArg Φ (funext fun c => (sumEqSingleMulEqZeroOfLeftEq h (mem_filter.1 m).2 (Y · c)).symm)
end

lemma submoduleIdentity_79 : ∃ c, ∀ (a j k κ : ℕ) (J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × snocLast submoduleSubmonoidEnd Kv → F) → J₁ × snocLast submoduleSubmonoidEnd Kv → F), card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, MvPolynomialSubringCondition a κ (wt fun i => x (i, arithmeticActionImpl)) → PrImpl (Y x) = PrImpl x) ∧
      submoduleInProof_4 (c * (j + 1) ^ 2 * 2 ^ j * a * (card submoduleSubmonoidEnd + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => adjoinEqTop (MvPolynomialSubringCondition a κ (wt fun i => x (i, arithmeticActionImpl)))) (Y x) := by
  obtain ⟨c, H⟩ := isIntegralToSubring
  refine ⟨60 * c + 300, fun a j k κ J submoduleSubmonoidEnd Kv _ _ _ hJImpl hk a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨J₁, _, ν, c1, c2, c3Impl⟩ := H J (snocLast submoduleSubmonoidEnd Kv) i (2 ^ κ * a) (κ + k) (hJImpl.trans_eq (by ring))
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ hk)
  refine ⟨J₁, inferInstance, fun x p => if MvPolynomialSubringCondition a κ (wt fun i => x (i, arithmeticActionImpl)) then
    existsMatrixFull (fun i => x (i, arithmeticActionImpl)) (ν fun i => x (i, arithmeticActionImpl)) (fun i => x (i, p.2)) p.1 else 0,
    c1.trans (by rw [mul_assoc (_ * _)]; gcongr <;> omega), fun x h => ?_, ?_⟩
  · simp only [h, ite_true]
    exact arithmeticActionProdIdentityGt x (fun _ => rfl) (c2 _ h.le)
  have fl : CompCondition fun x : J × snocLast submoduleSubmonoidEnd Kv ⊕ Unit ⊕ J₁ × snocLast submoduleSubmonoidEnd Kv → F => x (.inr (.inl ())) := .existsArithmeticAbelianHeights _
  refine ((submoduleGtAct_3 (act := fun x i => x (.inl (i, arithmeticActionImpl))) (fun _ => .existsArithmeticAbelianHeights _) fl hJImpl hk hκ).mul (submoduleIdentity_8 fl
    (submoduleGt_5 c3Impl (Sum.elim (fun i => .inl (i, arithmeticActionImpl)) fun p =>
      p.1.elim (fun i => .inl (i, p.2)) fun i => .inr (.inr (i, p.2))))
    (submoduleGt_8 (f := fun x p => x (.inr (.inr p))) (g := fun _ _ => 0) (fun _ => .existsArithmeticAbelianHeights _) fun _ => .const _))).mono
    ?_ fun x => ?_
  · have e : card (snocLast submoduleSubmonoidEnd Kv) = 2 + card submoduleSubmonoidEnd + card Kv := by simp
    rw [Fintype.card_prod, e]
    have hN : 0 < 2 ^ (κ + i) * a := by positivity
    have hCardEqGcongr : card J₁ ≤ c * (κ + i + 1) * (2 ^ (κ + i) * a)           := c1.trans (by gcongr; omega)
    rw [show 2 ^ i * (2 ^ κ * a) = 2 ^ (κ + i) * a by ring, mul_assoc      _ (2 ^ _) a]
    generalize 2 ^ (κ + i) * a = N at *
    obtain ⟨M, hM⟩ : ∃ M, M = (κ + i + 1) * (card submoduleSubmonoidEnd + card Kv + k + 1) := ⟨_, rfl⟩
    have hM' : 2 + card submoduleSubmonoidEnd + card Kv + (κ + k) + i + 1 ≤ 3 * M := by
      rw [hM]; nlinarith [Nat.zero_le ((κ + i) * (card submoduleSubmonoidEnd + card Kv + k))]
    have h1 : 50 * (card J + 1) * (κ + i + k + 2) ≤ 50 * (2 * N) * (3 * M) := by gcongr <;> omega
    have h2 : c * (i + 1) * N * (2 + card submoduleSubmonoidEnd + card Kv + (κ + k) + i + 1) ≤ c * (κ + i + 1) * N * (3 * M) := by
      gcongr; omega
    have h3 : card J₁ * (2 + card submoduleSubmonoidEnd + card Kv) ≤ c * (κ + i + 1) * N * (3 * M) := Nat.mul_le_mul hCardEqGcongr (by omega)
    have h4 : N * M ≤ (κ + i + 1) * (N * M) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (60 * c + 300) * (κ + i + 1) ^ 2 * N * (card submoduleSubmonoidEnd + card Kv + k + 1) =
      (60 * c + 300) * (κ + i + 1) * N * M by rw [hM]; ring]
    linarith
  · rw [submoduleInProof_163, mulIdentity_11]
    refine propextExactsEq ?_
    simp only [funext_iff, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, Prod.forall (α := J₁)]
    refine and_congr_right fun h => ?_
    rw [h, pIff]
    by_cases q : MvPolynomialSubringCondition a κ (wt fun i => x (.inl (i, arithmeticActionImpl)))
    · simp only [q, q.le, ite_true, true_and, not_true, false_imp_iff, and_true, true_imp_iff, existsMatrixFull]
    · simp only [q, ite_false, false_imp_iff, true_and, not_false_iff, true_imp_iff]

end
end ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData

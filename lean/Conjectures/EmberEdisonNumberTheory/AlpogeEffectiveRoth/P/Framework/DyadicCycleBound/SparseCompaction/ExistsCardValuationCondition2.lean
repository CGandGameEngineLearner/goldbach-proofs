module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.BoxEmpty
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.ValuationConditionGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.MatrixEqFinitePlace
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.ExistsCardValuationCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

private lemma powBoundInProof_493 (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [pow_succ 2]; nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  calc (j + 1) ^ 6 * 2 ^ j = (j + 1) ^ 3 * (j + 1) ^ 3 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) * (8 * 2 ^ j) * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by rw [show 8 ^ j = 2 ^ j * 2 ^ j * 2 ^ j by rw [← mul_pow, ← mul_pow]; rfl]; ring

private lemma prodIdentity_51 {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J submoduleSubmonoidEnd Kv : Type} (y : J × IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv → F) :
    (∏ κ : Fin (j + 1), if IntermediateFieldSubmoduleRangeData.MvPolynomialSubringCondition a κ n then PrImpl y else 1) = PrImpl y := by
  obtain ⟨κ, hκ⟩ := IntermediateFieldSubmoduleRangeData.existsFinrankBoundLtSuccOfLe h
  unfold PrImpl
  generalize (_ ∧ _ : Prop) = p
  by_cases q : p
  · simp [q]
  · rw [valueEqZero_9 q]
    exact prod_eq_zero (mem_univ κ) (by simp [hκ])

theorem existsCardValuationCondition_2 : ∃ c, ∀ (T W a j k : ℕ) (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card submoduleSubmonoidEnd + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (ValuationCondition : (zMod T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → ValuationCondition S) ∧
      SubmoduleCardCondition_4 (c * 8 ^ j * W * a * (card submoduleSubmonoidEnd + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card submoduleSubmonoidEnd + card Kv + 1))
        (fun x : zMod T → Q × J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F =>
          adjoinEqTop (ValuationCondition fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * submoduleInProof_87 x)
        (submoduleInProof_87 (Q := Q') (J := J') (submoduleSubmonoidEnd := Fin j ⊕ submoduleSubmonoidEnd) (Kv := Kv)) := by
  obtain ⟨c, H⟩ := IntermediateFieldSubmoduleRangeData.existsCardValuationCondition
  refine ⟨128 * (c + 1) ^ 2, fun T W a j k Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl hk hW hW' _ hT => ?_⟩
  rcases isEmpty_or_nonempty (Q × J × IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv) with hE | hE
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    convert (SubmoduleCardCondition_4.comp (g := submoduleInProof_87 (Q := Empty) (J := Empty)) (fun _ p => p.1.elim) fun p => p.1.elim).mono
      (Nat.zero_le _) le_rfl (Nat.zero_le _) using 2 with x
    simp only [submoduleInProof_87, oneIdentity_4, one_mul, univ_eq_empty (α := Empty), prod_empty, prod_const_one]
    exact prod_eq_one fun g _ => prod_eq_one fun q _ => IntermediateFieldSubmoduleRangeData.oneIdentity_42 fun i => hE.elim (q, i, IntermediateFieldSubmoduleRangeData.arithmeticActionImpl)
  have hj : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hW')
  have a0 : 0 < a := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega) hT)
  have hjW : 2 ^ j ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  have hκ : ∀ κ : Fin (j + 1), κ.1 ≤ j := fun κ => Nat.le_of_lt_succ κ.2
  choose Q₁ J₁ _ _ ValuationCondition Z b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow using fun κ : Fin (j + 1) =>
    H T W a j k κ Q J submoduleSubmonoidEnd Kv hQ hJImpl hk a0 (hκ κ) hW hW' hT
  choose m ρ r1 r2 using fun κ : Fin (j + 1) => IntermediateFieldSubmoduleRangeData.elimEqProd_3 (Q := Q₁ κ) (J := J₁ κ) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)
    (N := c * (j + 1) * 2 ^ j * a) (hκ κ) ((Nat.mul_le_mul_left _ (b2Impl κ)).trans_eq (by
      rw [← pow_sub_mul_pow 2 (hκ κ)]; ring))
  have c1 : c ≤ 128 * (c + 1) ^ 2 := by nlinarith
  refine ⟨Σ κ, Fin (m κ), Fin (c * (j + 1) * 2 ^ j * a), inferInstance, inferInstance, fun S => ∀ κ, ValuationCondition κ S,
    by rw [Fintype.card_fin]; gcongr, ?_, fun S h κ => b3Impl κ S h, ?_⟩
  · have : ∀ κ, 2 ^ j * m κ ≤ (c + 1) * (j + 1) ^ 3 * W := fun κ => by
      have := r1 κ; have := b1Impl κ
      have : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left _ (by positivity)
      linarith
    simp only [Fintype.card_sigma, Fintype.card_fin, mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul,
      show (j + 1) * ((c + 1) * (j + 1) ^ 3 * W) = (c + 1) * (j + 1) ^ 4 * W by ring]
    gcongr; nlinarith
  refine IntermediateFieldSubmoduleRangeData.mulGt_15 (A := Σ κ, Q₁ κ × J₁ κ × IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv) (fun x g p => Z p.1 x g p.2) ?_
    ((StarCastGtCondition.inlMemInr fun κ => (StarCastGtCondition.subringLinearMap (pointSubmoduleLePow κ)).supportEqAlgebraMap (Sum.map id fun p => ⟨κ, p⟩)).mono ?_ (by simp) fun _ x => ?_)
    (fun x p => (ρ p.1.1 (p.1.2, p.2)).elim id fun s => x (.inr ⟨p.1.1, s⟩)) (fun p => ?_) fun x h => ?_
  · have : ∀ κ, card (Q₁ κ × J₁ κ × IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv) ≤
        c * (j + 1) ^ 4 * W * (c * (j + 1) * 2 ^ j * a * (2 * (card submoduleSubmonoidEnd + card Kv + 1))) := fun κ => by
      rw [Fintype.card_prod, Fintype.card_prod]
      refine Nat.mul_le_mul (((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (b1Impl κ)).trans (by gcongr; omega))
        (Nat.mul_le_mul ((b2Impl κ).trans (by gcongr; exact hκ κ)) (by simp; omega))
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    calc _ = 2 * c ^ 2 * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card submoduleSubmonoidEnd + card Kv + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card submoduleSubmonoidEnd + card Kv + 1) := by
        gcongr 2 * ?_ ^ 2 * ?_ * _ * _ * _; exacts [by omega, powBoundInProof_493 j]
      _ = _ := by ring
  · rw [Fintype.card_fin]
    calc _ = c * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card submoduleSubmonoidEnd + card Kv + k + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card submoduleSubmonoidEnd + card Kv + k + 1) := by
        gcongr ?_ * ?_ * _ * _ * _; exacts [by nlinarith, powBoundInProof_493 j]
      _ = _ := by ring
  · rw [prodIdentity]
    exact propextExactsEq ⟨fun h => ⟨fun κ => (h κ).1, funext₂ fun g p => congrFun₂ (h p.1).2 g p.2⟩,
      fun h κ => ⟨h.1 κ, funext₂ fun g p => congrFun₂ h.2 g ⟨κ, p⟩⟩⟩
  · cases ρ p.1.1 (p.1.2, p.2)
    exacts [.const _, .existsArithmeticAbelianHeights _]
  · have e : ∀ κ, submoduleInProof_87 (Z κ x) = _ := fun κ => b4Impl κ x (h κ)
    simp only [submoduleInProof_87, Fintype.prod_sigma, Sum.elim_inr, r2] at e ⊢
    rw [prod_comm (t := univ (α := Fin (j + 1)))]
    simp only [e]
    rw [prod_comm (s := univ (α := Fin (j + 1)))]
    refine prod_congr rfl fun g _ => ?_
    rw [prod_comm]
    exact prod_congr rfl fun q _ => (prodIdentity_51 ((card_le_univ _).trans hJImpl) _).symm

end
end ArithmeticProofFramework.DyadicCycleBound

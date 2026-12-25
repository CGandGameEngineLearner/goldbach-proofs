module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.BoxEmpty
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.Submodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.CardLeMul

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
open CompUnusedVariablesTheory

theorem cardSubmodule_5 (T k : ℕ) (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] (hJImpl : card J ≤ 2 ^ k) :
    SubmoduleCardCondition_4 (card Q * card J * (card Kv + 2 * k + 3)) 0 (card Q * card J * (card Kv + 2 * k + 2))
      (submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleInProof_148 (Q := Q) (J := J) (submoduleSubmonoidEnd := Unit ⊕ submoduleSubmonoidEnd) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, h1, h2, h3, h4⟩ := elimIdentity_21 (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv) hJImpl
  have H : SubmoduleCardCondition_10 _ _ PrImpl DeductionImpl := ⟨A, _, L, fun x i => x (r i), h1, h2, h3, fun _ => .existsArithmeticAbelianHeights _, h4⟩
  rw [mul_assoc, mul_assoc]
  exact (H.inlMemInr Q).prodGt_18 T

private lemma powBoundInProof_657 {G β L n d b τ₁ τ₂ : ℕ} (EvalEvalCondition : 0 < G) (hValuePos_27 : 0 < β) (n0 : 0 < n) (hLNonneg : 0 < L * d)
    (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) + L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤ 10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have L1 : 0 < L := Nat.pos_of_mul_pos_right hLNonneg
  have d1 : d ≤ b := (Nat.le_mul_of_pos_left d L1).trans hb
  have b1Impl : 0 < b := by omega
  have v1 : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ hValuePos_27
  have v0 : 0 < G * n * β := by positivity
  have e : ∀ t, G * (n * β * t) = G * n * β * t := fun t => by ring
  rw [e, e]
  generalize G * n * β = V at *
  generalize G * n = U at *
  obtain ⟨w, hw⟩ : ∃ w, w = b + τ₁ + τ₂ := ⟨_, rfl⟩
  have mvPolynomialInProof : 1 ≤ V * w := Nat.mul_pos v0 (by omega)
  have k1Impl : V * b ≤ V * w := by gcongr; omega
  have k2Impl : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := by gcongr; omega
  have k3 : U * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := by gcongr; omega
  have k4 : V * τ₁ ≤ V * w := by gcongr; omega
  have k5 : U * τ₂ ≤ V * w := by gcongr; omega
  have k6 : V * w ≤ L * (V * w) := Nat.le_mul_of_pos_left _ L1
  have frameInProof_6 := Nat.mul_le_mul_left L (show V * (5 * (d + τ₁) + 3) + U * (5 * (d + τ₂) + 3) ≤ 16 * (V * w) by linarith)
  have frameInProof_7 := Nat.mul_le_mul_left L (show 2 * (V * b) + (V * τ₁ + U * τ₂) ≤ 4 * (V * w) by linarith)
  rw [← hw]
  exact ⟨by linarith, by linarith⟩

theorem cardSubmodule_6 {T G β L B n d b τ₁ τ₂ : ℕ} (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv]
    (EvalEvalCondition : 0 < G) (hValuePos_27 : 0 < β) (constantZeroImpl : 0 < B) (hJImpl : card J ≤ G * B * β) (hvImpl : card submoduleSubmonoidEnd + card Kv + 1 ≤ L * d)
    (hb : L * d + card submoduleSubmonoidEnd + card Kv + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    SubmoduleCardCondition_4 (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂)) (submoduleInProof_148 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (both (submoduleInProof_87 (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (submoduleSubmonoidEnd := Fin τ₁) (Kv := Fin b))
        (submoduleInProof_87 (Q := Q × Fin L) (J := Fin (2 * (G * n))) (submoduleSubmonoidEnd := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain ⟨G, rfl⟩ := Nat.exists_eq_add_one.2 EvalEvalCondition
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_one.2 hValuePos_27
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 constantZeroImpl
  have H := (deductionInProof (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv) (toLexInProof_3 b d h1) (toLexInProof_3 ((β + 1) * b) d h2) hJImpl (by omega)
    (by omega) hn).inlMemInr Q
  have H' := H.target (g' := evalEqZero (existsCardValuationCondition Q (existsCardValuationCondition (Fin L) (existsCardValuationCondition (Fin (G + 1)) PrImpl))) (existsCardValuationCondition Q (existsCardValuationCondition (Fin L) PrImpl)))
    (fun y k => y (k.elim (fun k => (k.1, k.2.1, .inl k.2.2)) fun k => (k.1, k.2.1, .inr k.2.2))) (fun _ => .existsArithmeticAbelianHeights _)
    fun y => by simp only [evalEqZero, existsCardValuationCondition, prod_mul_distrib, Sum.elim_inl, Sum.elim_inr]
  have H'' := H'.target (g' := evalEqZero (existsCardValuationCondition (Q × Fin L × Fin (G + 1)) PrImpl) (existsCardValuationCondition (Q × Fin L) PrImpl))
    (fun y k => y (k.map (fun k => (k.1.1, k.1.2.1, k.1.2.2, k.2)) fun k => (k.1.1, k.1.2, k.2))) (fun _ => .existsArithmeticAbelianHeights _)
    fun y => by simp only [evalEqZero, existsCardValuationCondition, Fintype.prod_prod_type, Sum.map_inl, Sum.map_inr]
  obtain ⟨c1, c2⟩ := powBoundInProof_657 (τ₁ := τ₁) (τ₂ := τ₂) EvalEvalCondition hValuePos_27 (show 0 < n by omega)
    (show 0 < L * d by omega) (show L * d ≤ b by omega)
  have C := (H''.mono (Nat.mul_le_mul_left _ c1) (Nat.mul_le_mul_left _ c2)).prodGt_18 T
  simp only [evalEqZero, prod_mul_distrib] at C
  exact C.mono (le_of_eq (by ring)) le_rfl (le_of_eq (by ring))

end
end ArithmeticProofFramework.DyadicCycleBound

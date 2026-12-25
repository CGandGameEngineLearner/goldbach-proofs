module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.InlInr

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J submoduleSubmonoidEnd : Type} [Fintype J] [Fintype submoduleSubmonoidEnd]

lemma cardEqAdd_4 : card (intermediateFieldInProof_6 x) = 2 * (x + 2) := by simp
lemma cardEqAdd_8 : card (intermediateFieldMatrix x) = 3 * x + 7 := by simp; omega
lemma cardLeAdd_17 (h : 3 * x + 7 ≤ w) : card (matrixInProof_45 x w) ≤ 2 * (x + 2) * w := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (x * w)]
lemma cardLePow_49 : card (submoduleInProof_7 x w) ≤ 2 * (x + 2) ^ 2 * w := by
  have := sum_le_card_nsmul (univ : Finset (Fin (x + 2))) (fun c => c.1 * w) ((x + 2) * w) fun c _ =>
    Nat.mul_le_mul_right _ c.2.le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin, card_univ, smul_eq_mul] at *
  linarith
lemma cardLeAdd_7 (hN : card J ≤ N) : card (dualNumber J x) ≤ 5 * (x + 2) * N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left x hN, Nat.zero_le (x * N)]
lemma cardLePow_39 (hN : card J ≤ N) : card (intermediateFieldInProof_6 x × J × inlInProof_16 (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  have : card (inlInProof_16 (x + 1)) ≤ 10 * (x + 2) := by simp; omega
  rw [Fintype.card_prod, Fintype.card_prod J, cardEqAdd_4]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN this)).trans_eq (by ring)
lemma cardLePow_26 (hN : card J ≤ N) : card (idealInProof_4 J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have := cardLePow_39 (x := x) hN
  have : card (Option (dEqAdd x) × J) ≤ 2 * (x + 2) ^ 2 * N := by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (by simp; nlinarith) hN
  rw [Fintype.card_sum]; linarith [Nat.zero_le ((x + 2) ^ 2 * N)]
lemma addLePow_25 : x + 2 ≤ (x + 2) ^ 2 := Nat.le_self_pow two_ne_zero _

lemma cardLePow_25 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (submoduleMatrix_10 J x w) + card (submoduleMatrix_4 J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have a1 := Nat.mul_le_mul hN (add_le_add ((cardLeAdd_17 h).trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 addLePow_25)))
    (cardLePow_49 (x := x) (w := w)))
  have a2 := Nat.mul_le_mul ((cardLeAdd_7 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 addLePow_25)))
    (show 1 ≤ w by omega)
  have a3 := Nat.mul_le_mul (cardLePow_39 (x := x) hN)
    (show card ((Bool ⊕ Fin (τ + C₁)) ⊕ Fin w) ≤ 2 * w by simp; omega)
  rw [Fintype.card_prod, mul_assoc, ← Fintype.card_prod (J × _)] at a3
  rw [Fintype.card_sum, Fintype.card_sum (α := intermediateFieldInProof_6 x × _), Fintype.card_prod J, Fintype.card_sum (α := matrixInProof_45 x w),
    Fintype.card_prod Bool (dualNumber J x), Fintype.card_prod (intermediateFieldInProof_6 x), Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * w)]

lemma cardLePow_23 (hN : card J ≤ N) (hT : card submoduleSubmonoidEnd ≤ τ) : card (matrixInProof_2 J submoduleSubmonoidEnd x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have t : 1 ≤ τ + 1 := by omega
  have a1 := Nat.mul_le_mul hN (show card (Bool ⊕ submoduleSubmonoidEnd) ≤ (x + 2) ^ 2 * (τ + 1) by
    have := Nat.mul_le_mul_right (τ + 1) (addLePow_25 (x := x)); simp; nlinarith [Nat.zero_le (x * τ)])
  have a2 := Nat.mul_le_mul (Nat.mul_le_mul hN (show card (intermediateFieldMatrix x) ≤ 4 * (x + 2) ^ 2 by
    have := addLePow_25 (x := x); rw [cardEqAdd_8]; omega)) t
  have a3 := Nat.mul_le_mul (cardLePow_39 (x := x) hN) t
  have a4Impl := Nat.mul_le_mul ((cardLeAdd_7 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 addLePow_25))) t
  rw [Fintype.card_sum, Fintype.card_sum (α := J × _), Fintype.card_sum (α := intermediateFieldInProof_6 x × _),
    Fintype.card_sum (α := Bool × _), Fintype.card_prod J, Fintype.card_prod J (intermediateFieldMatrix x), Fintype.card_prod Bool,
    Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * (τ + 1))]

lemma cardLePow (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × dualNumber J x) + (card (Bool × dualNumber J x) +
    (card J * (200 * (s + x * w + card (matrixInProof_45 x w) + card (submoduleInProof_7 x w))) + card (intermediateFieldInProof_6 x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := addLePow_25 (x := x)
  have a1 : s + x * w + card (matrixInProof_45 x w) + card (submoduleInProof_7 x w) ≤ 5 * (x + 2) ^ 2 * (s + w) := by
    have := cardLeAdd_17 h; have := cardLePow_49 (x := x) (w := w)
    nlinarith [Nat.mul_le_mul_right w q, Nat.mul_le_mul_right s q, Nat.zero_le (x * s)]
  have a2 := Nat.mul_le_mul ((cardLeAdd_7 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 q)))
    (show 1 ≤ s + w by omega)
  rw [Fintype.card_prod Bool, Fintype.card_bool, cardEqAdd_4]
  linarith [Nat.mul_le_mul hN a1, Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w)))]

lemma filterLeDist_2 (hN : card J ≤ N) : card J * (2 * s) + card (intermediateFieldInProof_6 x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (intermediateFieldInProof_6 x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := addLePow_25 (x := x)
  have a1 := Nat.mul_le_mul hN (show 2 * s ≤ (x + 2) ^ 2 * (s + w) from Nat.mul_le_mul (by omega) (by omega))
  have a2 := Nat.mul_le_mul_left (2 * (x + 2) * N) (show (x + 1) * w ≤ (x + 2) * (s + w) from
    Nat.mul_le_mul (by omega) (by omega))
  rw [cardEqAdd_4]
  constructor <;> linarith [Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w))), Nat.zero_le ((x + 2) * (C₁ * N * (s + w)))]

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory

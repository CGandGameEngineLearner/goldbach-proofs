import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.LamIdentityAbcStatementCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.DepthSuccLeSucc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.SizeHeight

namespace Arithmetic.AbcPolynomialMethod
open E ChartVanishingPolynomial

section ContainsSpecialLinearTopCondition
variable {x y a b : ℕ}
private theorem eNNRealBound_2 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem powBoundInProof_45 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem xLePow_3 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem eNNRealBound (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := xLePow_3 h' hab
  rw [pow_succ]
  omega
private theorem addLePow_9 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := eNNRealBound h (b := 0) le_rfl (Nat.zero_le a)
end ContainsSpecialLinearTopCondition

private theorem indicatorIdentity_4 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem blockSizeLePow {k x : ℕ} (hx : 1 ≤ x) (hk : k ≤ 2 ^ x) : ExplicitBounds.DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k ≤ 2 ^ (9 * x + 23) := by
  have k2Impl : k + 2 ≤ 2 ^ (x + 1) := eNNRealBound hk (show 2 ≤ 2 ^ 1 by norm_num) hx
  have k1Impl : k + 1 ≤ 2 ^ (x + 1) := addLePow_9 hk
  have c : 16 ≤ 2 ^ 4 := by norm_num
  exact xLePow_3 (eNNRealBound_2 (eNNRealBound_2 (show 32 ≤ 2 ^ 5 by norm_num) (powBoundInProof_45 k1Impl 2)) (eNNRealBound (eNNRealBound
    (eNNRealBound_2 (eNNRealBound_2 (show 128 ≤ 2 ^ 7 by norm_num) (powBoundInProof_45 k2Impl 2)) (powBoundInProof_45 k2Impl 5)) (eNNRealBound_2 c (powBoundInProof_45 k2Impl 5)) (by omega))
    (eNNRealBound_2 c (powBoundInProof_45 k1Impl 3)) (by omega))) (by omega)

theorem mulLePow_80 {l : ℕ} (hl : 16 ≤ l) : 4 * l ≤ sizeDepthFactorial l ∧ 4 * (sizeDepthFactorial l + 1) ≤ 2 ^ l := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 8 := ⟨l - 8, by omega⟩
  have h := indicatorIdentity_4 j
  rw [sizeDepthFactorial, show j + 8 - 3 = j + 5 from rfl, pow_add, pow_add]
  omega

theorem powBoundInProof_818 {l : ℕ} (hl : 16 ≤ l) : factorialSizeDepth l ≤ 2 ^ (10 * (l * (sizeDepthFactorial l + 1))) := by
  obtain ⟨h₁, h₂⟩ := mulLePow_80 hl
  have hN : sizeDepth l ≤ 2 ^ (1 + l + l * 2) :=
    eNNRealBound_2 (show 16 * l + 34 ≤ 2 ^ (1 + l) by rw [pow_add]; omega) (powBoundInProof_45 (show sizeDepthFactorial l + 1 ≤ 2 ^ l by omega) 2)
  unfold factorialSizeDepth WittCoordinateVanishing.factorialInProof_5
  generalize sizeDepthFactorial l = m at *
  refine xLePow_3 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (show 2 * (m + 1) + 2 ≤ 2 ^ l by omega) hN)
    ((Nat.factorial_le_pow _).trans (powBoundInProof_45 (show 2 * m ≤ 2 ^ l by omega) _))) (powBoundInProof_45 (addLePow_9 hN) _)) ?_
  have : 2 * m ≤ l * m := Nat.mul_le_mul_right m (by omega)
  nlinarith

theorem cardLePow {d P : ℕ} (hP : 2 ≤ P) (hd : d + 1 ≤ P) :
    ExplicitBounds.DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 (modularFormCard.powEqMul d (88 * P) 4 (800 * P) (sizeDepthFactorial (800 * P)) (factorialSizeDepth (800 * P))) ≤
      2 ^ (2 ^ 17 * (P * (sizeDepthFactorial (800 * P) + 1))) := by
  obtain ⟨h₁, h₂⟩ := mulLePow_80 (show 16 ≤ 800 * P by omega)
  have hκ := powBoundInProof_818 (show 16 ≤ 800 * P by omega)
  rw [mul_assoc 800] at hκ
  unfold modularFormCard.powEqMul modularFormCard.submoduleInProof_26 modularFormCard.subgroupEquiv
  generalize factorialSizeDepth (800 * P) = κ at *
  generalize sizeDepthFactorial (800 * P) = m at *
  have u : P * 6401 ≤ P * (m + 1) := Nat.mul_le_mul_left P (by omega)
  have h₃ : (3 + d) * (d + 1) ≤ P * (m + 1) := (mul_comm _ _).trans_le (Nat.mul_le_mul hd (by omega))
  have hT := eNNRealBound_2 (eNNRealBound_2 (show 8 ≤ 2 ^ 3 by norm_num) (powBoundInProof_45 (show m + 1 ≤ 2 ^ (800 * P) by omega) 2))
    (indicatorIdentity_4 (800 * P + 4 + 1))
  have hG := eNNRealBound_2 (xLePow_3 (powBoundInProof_45 (eNNRealBound_2 (show 8 ≤ 2 ^ 3 by norm_num) (indicatorIdentity_4 d)) (d + 1)) h₃) (addLePow_9 hκ)
  have hk := eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (show 100 ≤ 2 ^ 7 by norm_num) (indicatorIdentity_4 d)) (powBoundInProof_45 (indicatorIdentity_4 (88 * P)) 4))
    ((add_comm _ _).trans_le (eNNRealBound hG hT (by omega)))
  exact xLePow_3 (blockSizeLePow (by omega) hk) (by omega)

theorem arithmeticLePow {a s n k P : ℕ} (hP : 2 ≤ P) (hs : s ≤ P) (ha : a ≤ 2 ^ 15 * P ^ 3) (hn : 0 < n)
    (hn' : 4 * n ≤ 2 ^ (800 * P)) (hk : k ≤ 2 ^ (2 ^ 17 * (P * n))) :
    towerConstantsSize arithmeticInProof_7 a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n)) := by
  simp only [towerConstantsSize, RationalAbc.arithmeticInProof_16, towerConstantsSize_3, constantFamilyComparisonConstant_2, RationalAbc.towerConstantsSize_2]
  obtain ⟨c, hc, c₁⟩ : ∃ c, (2 * s + 3) * ((4 * s + 2) * a) = c ∧ c ≤ 2 ^ 20 * P ^ 5 := by
    refine ⟨_, rfl, (Nat.mul_le_mul (show _ ≤ 4 * P by omega) (Nat.mul_le_mul (show _ ≤ 8 * P by omega) ha)).trans_eq ?_⟩
    ring
  rw [hc]
  have nlImpl : n ≤ 2 ^ (800 * P) := by omega
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P hn
  have hUNotMemP : P * n ≤ P * n * P := Nat.le_mul_of_pos_right _ (by omega)
  have frameInProof_7 := powBoundInProof_45 hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (2 ^ 21 * (P * n)) :=
    xLePow_3 (eNNRealBound (eNNRealBound_2 (show 2 ≤ 2 ^ 1 by norm_num) (eNNRealBound_2 (show 1000 ≤ 2 ^ 10 by norm_num) frameInProof_7))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) ≤ 2 ^ (2 ^ 45 * (P ^ 7 * n ^ 2)) := by
    have h₁ : (4 * s + 14) * (c * n) ≤ 11 * 2 ^ 20 * (P * n * P ^ 5) :=
      (Nat.mul_le_mul (show _ ≤ 11 * P by omega) (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    have h₂ : P * n ≤ P * n * P ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
    have h₃ : (4 * s + 14) * (c * n) + 10 * (s + 2) ≤ 2 ^ 24 * (P * n * P ^ 5) := by omega
    exact xLePow_3 (powBoundInProof_45 hX _) ((Nat.mul_le_mul_left _ h₃).trans_eq (by ring))
  have hE : arithmeticInProof_27 s (1000 * k ^ 8) ≤ 2 ^ (2 ^ 25 * (P * n * P)) :=
    xLePow_3 (powBoundInProof_45 hX _) ((Nat.mul_le_mul_left _ (show 4 * s + 12 ≤ 16 * P by omega)).trans_eq (by ring))
  have submoduleInProof_24 : 0 < P ^ 7 * n ^ 2 := by positivity
  have hD : logSqrtLog c n (arithmeticInProof_27 s (1000 * k ^ 8)) ≤ 2 ^ (2 ^ 49 * (P ^ 7 * n ^ 2)) := by
    have hb := eNNRealBound_2 (c₁.trans (eNNRealBound_2 (le_refl (2 ^ 20)) (powBoundInProof_45 (indicatorIdentity_4 P) 5))) nlImpl
    have hd : sqrtLog (c * n) ^ 2 ≤ 2 ^ 13 * P :=
      (powLeAdd_6 (eNNRealBound_2 (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 2 ^ 10 * P := by
      have := (Nat.log_mono_right (b := 2) nlImpl).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * sqrtLog (c * n) ^ 2 ≤ 2 ^ 43 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul c₁ hl)) hd).trans_eq (by ring)
    have h₂ := xLePow_3 (b := 2 ^ 28 * (P * n * P)) (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (show 128 ≤ 2 ^ 7 by norm_num)
      (powBoundInProof_45 nlImpl 3)) (hd.trans (indicatorIdentity_4 _))) (powBoundInProof_45 hb 4)) (powBoundInProof_45 hE 4)) (by omega)
    have h₃ : 2 ^ 28 * (P * n * P) * (c * n) ≤ 2 ^ 48 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    exact xLePow_3 (eNNRealBound_2 (eNNRealBound_2 (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (powBoundInProof_45 h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) = R at hR ⊢
  generalize logSqrtLog c n (arithmeticInProof_27 s (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 7 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have w₂ : P * n ≤ P ^ 7 * n ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) P) (Nat.le_self_pow two_ne_zero n)
  generalize P ^ 7 * n ^ 2 = W at *
  have hQ := xLePow_3 (b := 2 ^ 62 * W) (eNNRealBound_2 (powBoundInProof_45 (eNNRealBound_2 (show 100 ≤ 2 ^ 7 by norm_num)
    (powBoundInProof_45 (eNNRealBound_2 (addLePow_9 hR) (powBoundInProof_45 hD 2)) 3)) 200) (powBoundInProof_45 (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2))) (by omega)
  have hL : arithmeticInProof_7 n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 83 * (W * n)) :=
    xLePow_3 (powBoundInProof_45 hQ _) ((Nat.mul_le_mul_left _ (maxLePow_2 hn)).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W hn
  exact xLePow_3 (powBoundInProof_45 (eNNRealBound_2 (eNNRealBound_2 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) frameInProof_7) (addLePow_9 (eNNRealBound_2 (addLePow_9 hL) hR))) 2)
    (by omega)

theorem lamIdentityMulComm : LamIdentityAbcStatementCondition_2 := by
  intro d t
  obtain ⟨P, ePImpl⟩ : ∃ P, P = 2 ^ d * (t + 2) := ⟨_, rfl⟩
  have el : modularFormCard.lamIdentity 4 d t = 800 * P := by rw [modularFormCard.lamIdentity, ePImpl]; ring
  have erImpl : modularFormCard.lamIdentityMatrix d t = 88 * P := by rw [modularFormCard.lamIdentityMatrix, ePImpl]; ring
  have hd : 2 * (d + 1) ≤ P := ePImpl ▸ (mul_comm _ _).trans_le (Nat.mul_le_mul Nat.lt_two_pow_self (by omega))
  have hk := cardLePow (d := d) (P := P) (by omega) (by omega)
  obtain ⟨-, hn⟩ := mulLePow_80 (show 16 ≤ 800 * P by omega)
  have ha : (17 + 3 * (88 * P) ^ 2) * d ≤ 2 ^ 15 * P ^ 3 := by
    have : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact (Nat.mul_le_mul (show _ ≤ 2 ^ 15 * P ^ 2 by rw [mul_pow]; omega) (show d ≤ P by omega)).trans_eq (by ring)
  have hB := arithmeticLePow (s := d + 1) (n := sizeDepthFactorial (800 * P) + 1) (by omega) (by omega) ha (Nat.succ_pos _) hn hk
  simp only [lamIdentity_6, lamIdentity_19, blockSizeLamIdentity, blockSizeLamIdentity_2, lamIdentityBlockSize, modularFormCard.matrixInProof_63, ExplicitBounds.AbsNormFinrankPosTheory.arithmeticInProof_8, ExplicitBounds.AbsNormFinrankPosTheory.arithmeticAbelianHeights_7, el, erImpl]
  rw [mul_assoc 2500, ← ePImpl]
  generalize towerConstantsSize arithmeticInProof_7 _ _ _ _ = B at hB ⊢
  generalize ExplicitBounds.DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 _ = k at hk ⊢
  have n0 : 0 < sizeDepthFactorial (800 * P) + 1 := Nat.succ_pos _
  generalize sizeDepthFactorial (800 * P) + 1 = n at *
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P n0
  have w : P * n ≤ P ^ 7 * n ^ 2 * n :=
    Nat.mul_le_mul_right n ((Nat.le_self_pow (by norm_num) P).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have nlImpl : n ≤ 2 ^ (800 * P) := by omega
  have top : 2 ^ 86 * (P ^ 7 * n ^ 2 * n) ≤ 2 ^ (2500 * P) :=
    xLePow_3 (eNNRealBound_2 (le_refl (2 ^ 86)) (eNNRealBound_2 (eNNRealBound_2 (powBoundInProof_45 (indicatorIdentity_4 P) 7) (powBoundInProof_45 nlImpl 2)) nlImpl)) (by omega)
  generalize P ^ 7 * n ^ 2 * n = V at *
  have c : 100 ≤ 2 ^ 7 := by norm_num
  have hC := eNNRealBound_2 (indicatorIdentity_4 (88 * P)) (eNNRealBound_2 c ((add_comm _ _).trans_le (eNNRealBound
    (eNNRealBound_2 (indicatorIdentity_4 (d + 1)) (powBoundInProof_45 (indicatorIdentity_4 (88 * P)) 4)) (eNNRealBound_2 c (powBoundInProof_45 (indicatorIdentity_4 (d + 1)) 3)) (by omega))))
  have h₁ := (add_comm _ _).trans_le (eNNRealBound hB hC (by omega))
  have h₂ := (add_comm _ _).trans_le (eNNRealBound (eNNRealBound_2 (addLePow_9 hB) hk) h₁ (by omega))
  exact xLePow_3 (addLePow_9 h₂) (le_trans (by omega) top)

end Arithmetic.AbcPolynomialMethod

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.DepthCondition

namespace Arithmetic.AbcPolynomialMethod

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

theorem powLeAdd_6 {b x : ℕ} (h : 6 * b ≤ 2 ^ x) : sqrtLog b ^ 2 ≤ 8 * x + 26 := by
  have h₁ : Nat.log 2 (6 * b) ≤ x := (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two x)
  have h₂ := Nat.sqrt_le' (Nat.log 2 (6 * b) + 1)
  unfold sqrtLog
  generalize Nat.sqrt (Nat.log 2 (6 * b) + 1) = r at h₂
  have h₃ : (2 * r + 3) ^ 2 ≤ 8 * r ^ 2 + 18 := by
    zify
    nlinarith [sq_nonneg (2 * (r : ℤ) - 3)]
  omega

theorem powBoundInProof_1074 {c n E : ℕ} (hc : 0 < c) (hn : 0 < n) (hE : 0 < E) :
    2 ^ n ^ 2 ≤ logSqrtLog c n E := by
  have pos : 0 < sqrtLog (c * n) := Nat.succ_pos _
  have h : n ^ 2 ≤ c * (Nat.log 2 n + 2) * n ^ 2 * sqrtLog (c * n) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact ((Nat.pow_le_pow_right two_pos h).trans (Nat.le_mul_of_pos_left _ four_pos)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem powBoundInProof_1847 {c n E j : ℕ} (hj : 2 ≤ j) (hc : c ≤ 2 ^ 17 * j) (hn : 65 ≤ n) (hn' : n < 2 ^ (4 * j - 1))
    (hE : E ≤ 2 ^ (7700 * (j * n))) :
    logSqrtLog c n E ≤ 2 ^ (2 ^ 17 * ((160 * j + 31517) * (j * n * (j * n)))) := by
  have hMulEqMulLeMulLeft_3 : j * 65 ≤ j * n := Nat.mul_le_mul_left j hn
  have hb : c * n ≤ 2 ^ (17 + j + (4 * j - 1)) :=
    eNNRealBound_2 (hc.trans (eNNRealBound_2 (le_refl (2 ^ 17)) Nat.lt_two_pow_self.le)) hn'.le
  have hd : sqrtLog (c * n) ^ 2 ≤ 40 * j + 178 :=
    (powLeAdd_6 (eNNRealBound_2 (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
  have hl : Nat.log 2 n + 2 ≤ 4 * j := by
    have := Nat.log_lt_of_lt_pow (by omega) hn'
    omega
  have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * sqrtLog (c * n) ^ 2 ≤ 2 ^ 17 * ((160 * j + 712) * (j * n * (j * n))) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hl)) hd).trans_eq (by ring)
  have h₂ : 128 * n ^ 3 * sqrtLog (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤ 2 ^ (30804 * (j * n)) :=
    xLePow_3 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (show 128 ≤ 2 ^ 7 by norm_num) (powBoundInProof_45 hn'.le 3))
      (hd.trans Nat.lt_two_pow_self.le)) (powBoundInProof_45 hb 4)) (powBoundInProof_45 hE 4)) (by omega)
  have h₃ : 30804 * (j * n) * (c * n) ≤ 2 ^ 17 * (30804 * (j * n * (j * n))) :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hc)).trans_eq (by ring)
  have h₄ : 0 < j * n * (j * n) := by positivity
  refine xLePow_3 (eNNRealBound_2 (eNNRealBound_2 (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (powBoundInProof_45 h₂ _)) ?_
  have e : (160 * j + 31517) * (j * n * (j * n)) = (160 * j + 712) * (j * n * (j * n)) + 30805 * (j * n * (j * n)) := by
    ring
  omega

theorem depthSuccLeSucc : DepthCondition_2 := by
  intro hS L K j hj hK hL
  have hk := hS j hj
  have hn : 65 ≤ RationalAbc.depth j + 1 := Nat.succ_le_succ ((show 64 = 2 ^ 6 from rfl).trans_le
    (Nat.pow_le_pow_right two_pos (show 6 ≤ RationalAbc.depthSize j by unfold RationalAbc.depthSize; omega)))
  have hn' : RationalAbc.depth j + 1 < 2 ^ (4 * j - 1) := by
    have h : 2 ^ (RationalAbc.depthSize j + 1) ≤ 2 ^ (4 * j - 1) :=
      Nat.pow_le_pow_right two_pos (by unfold RationalAbc.depthSize; omega)
    rw [pow_succ] at h
    unfold RationalAbc.depth at hn ⊢
    omega
  simp only [RationalAbc.logRadicalCutoff, towerConstantsSize, RationalAbc.arithmeticInProof_16, towerConstantsSize_3, constantFamilyComparisonConstant_2]
  generalize RationalAbc.depth j + 1 = n at *
  generalize RationalAbc.size j = k at *
  obtain ⟨a, ha, a₁, a₂⟩ : ∃ a, (4 * 2 + 2) * (3 * RationalAbc.injOnDistinct j + 5) = a ∧ 0 < a ∧ a ≤ 18030 * j :=
    ⟨_, rfl, by omega, by unfold RationalAbc.injOnDistinct; omega⟩
  rw [ha]
  rw [mul_assoc] at hk
  have hMulEqMulLeMulLeft_3 : j * 65 ≤ j * n := Nat.mul_le_mul_left j hn
  have frameInProof_7 := powBoundInProof_45 hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (385 * (j * n)) :=
    xLePow_3 (eNNRealBound (eNNRealBound_2 (show 2 ≤ 2 ^ 1 by norm_num) (eNNRealBound_2 (show 1000 ≤ 2 ^ 10 by norm_num) frameInProof_7))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : RationalAbc.towerConstantsSize_2 a 2 n (1000 * k ^ 8) ≤ 2 ^ (1068999085 * (j * n * (j * n))) := by
    have h₁ : (2 * 2 + 3) * a * n ≤ 126210 * (j * n) :=
      (Nat.mul_le_mul_right n (show (2 * 2 + 3) * a ≤ 126210 * j by omega)).trans_eq (mul_assoc _ _ _)
    have h₂ : (4 * 2 + 14) * ((2 * 2 + 3) * a * n) + 10 * (2 + 2) ≤ 2776621 * (j * n) := by omega
    exact xLePow_3 (powBoundInProof_45 hX _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  have hD := powBoundInProof_1847 (c := (2 * 2 + 3) * a) (E := arithmeticInProof_27 2 (1000 * k ^ 8)) hj (by omega) hn hn'
    (xLePow_3 (powBoundInProof_45 hX (4 * 2 + 12)) (by omega))
  have hD' := powBoundInProof_1074 (c := (2 * 2 + 3) * a) (n := n) (E := arithmeticInProof_27 2 (1000 * k ^ 8))
    (by omega) (by omega) (Nat.pow_pos (by omega))
  generalize RationalAbc.towerConstantsSize_2 a 2 n (1000 * k ^ 8) = R at *
  generalize logSqrtLog ((2 * 2 + 3) * a) n (arithmeticInProof_27 2 (1000 * k ^ 8)) = D at *
  have mvPolynomialEqDet : j * n ≤ j * n * (j * n) := Nat.le_mul_self _
  have e₁ : 2 ^ 28 * j ^ 2 * (j + 300) * n ^ 2 * K = 2 ^ 28 * ((j * (j * n * (j * n)) + 300 * (j * n * (j * n))) * K) := by
    ring
  rw [show (160 * j + 31517) * (j * n * (j * n)) = 160 * (j * (j * n * (j * n))) + 31517 * (j * n * (j * n)) by ring] at hD
  generalize j * n * (j * n) = U at *
  have hm : (R + 1) * D ^ 2 ≤ 2 ^ (41943040 * (j * U + 300 * U)) := xLePow_3 (eNNRealBound_2 (addLePow_9 hR) (powBoundInProof_45 hD 2)) (by omega)
  have hLLeM := (hL _ (hD'.trans ((Nat.le_self_pow two_ne_zero D).trans (Nat.le_mul_of_pos_left _ R.succ_pos)))).trans
    (powBoundInProof_45 hm K)
  have hW : j * U + 300 * U ≤ (j * U + 300 * U) * K := Nat.le_mul_of_pos_right _ hK
  rw [mul_assoc] at hLLeM
  refine xLePow_3 (eNNRealBound (powBoundInProof_45 (eNNRealBound_2 (eNNRealBound_2 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) frameInProof_7)
    (addLePow_9 (eNNRealBound_2 (addLePow_9 hLLeM) hR))) 2) (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) ?_
  rw [e₁]
  omega

end Arithmetic.AbcPolynomialMethod

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.ToCompComputable
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem

namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth Arithmetic.AbcPolynomialMethod

section ContainsSpecialLinearTopCondition
variable {x y a b : ℕ}
private theorem eNNRealBound_2 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem powBoundInProof_45 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem xLePow_3 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right
    two_pos hab)
private theorem eNNRealBound (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := xLePow_3 h' hab
  rw [pow_succ]
  omega
private theorem addLePow_9 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := eNNRealBound h (b := 0) le_rfl
    (Nat.zero_le a)
end ContainsSpecialLinearTopCondition

private theorem indicatorIdentity_4 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem arithmeticLePow_4 {n k P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (nlImpl : n ≤ 2 ^ (5 * P))
    (hk : k ≤ 2 ^ (45 * (P * n))) : towerConstantsSize arithmeticInProof_7 3 2 n k ≤ 2 ^ (2 ^ 51 * (P ^ 2 * n ^ 2 *
        n)) := by
  simp only [towerConstantsSize, RationalAbc.arithmeticInProof_16, towerConstantsSize_3, constantFamilyComparisonConstant_2, RationalAbc.towerConstantsSize_2]
  rw [show (2 * 2 + 3) * ((4 * 2 + 2) * 3) = 210 from rfl]
  have u : 26 * P ≤ P * n := by nlinarith
  have v : 3 * (P * n * n) ≤ P ^ 2 * n ^ 2 := by nlinarith [Nat.zero_le (P * n * n)]
  have v' : P * n ≤ P * n * n := Nat.le_mul_of_pos_right _ (by omega)
  have frameInProof_7 := powBoundInProof_45 hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (361 * (P * n)) :=
    xLePow_3 (eNNRealBound (eNNRealBound_2 (show 2 ≤ 2 ^ 1 by norm_num) (eNNRealBound_2 (show 1000 ≤ 2 ^ 10 by norm_num) frameInProof_7))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) ≤ 2 ^ (1668542 *
      (P * n * n)) :=
    xLePow_3 (powBoundInProof_45 hX _) ((Nat.mul_le_mul_left _ (show _ ≤ 4622 * n by omega)).trans_eq (by ring))
  have hE : arithmeticInProof_27 2 (1000 * k ^ 8) ≤ 2 ^ (7220 * (P * n)) := xLePow_3 (powBoundInProof_45 hX _) (by omega)
  have hD : logSqrtLog 210 n (arithmeticInProof_27 2 (1000 * k ^ 8)) ≤ 2 ^ (2130000 * (P ^ 2 * n ^ 2))
      := by
    have hb := eNNRealBound_2 (show 210 ≤ 2 ^ 8 by norm_num) nlImpl
    have hd : sqrtLog (210 * n) ^ 2 ≤ 78 * P :=
      (powLeAdd_6 (eNNRealBound_2 (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 6 * P := by
      have := (Nat.log_mono_right (b := 2) nlImpl).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : 210 * (Nat.log 2 n + 2) * n ^ 2 * sqrtLog (210 * n) ^ 2 ≤ 98280 * (P ^ 2 * n ^ 2)
        :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)) hd).trans_eq (by ring)
    have h₂ := xLePow_3 (b := 28890 * (P * n)) (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (show 128 ≤ 2 ^ 7 by
        norm_num)
      (powBoundInProof_45 nlImpl 3)) (hd.trans (indicatorIdentity_4 _))) (powBoundInProof_45 hb 4)) (powBoundInProof_45 hE 4)) (by omega)
    have h₃ : 28890 * (P * n) * (210 * n) = 6066900 * (P * n * n) := by ring
    exact xLePow_3 (eNNRealBound_2 (eNNRealBound_2 (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁))
        (powBoundInProof_45 h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) = R at hR ⊢
  generalize logSqrtLog 210 n (arithmeticInProof_27 2 (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 2 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  generalize P ^ 2 * n ^ 2 = W at *
  have hQ := xLePow_3 (b := 2 ^ 32 * W) (eNNRealBound_2 (powBoundInProof_45 (eNNRealBound_2 (show 100 ≤ 2 ^ 7 by norm_num)
    (powBoundInProof_45 (eNNRealBound_2 (addLePow_9 hR) (powBoundInProof_45 hD 2)) 3)) 200) (powBoundInProof_45 (show 3 ≤ 2 ^ 2 by norm_num) (100
        * n ^ 2))) (by omega)
  have hK : E.WidthExponentTheory.maxInProof_5 n * 530 ≤ 2 ^ 17 * n := by
    unfold E.WidthExponentTheory.maxInProof_5 maxInProof_18
    omega
  have hL : arithmeticInProof_7 n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 49 * (W * n)) :=
    xLePow_3 (powBoundInProof_45 hQ _) ((Nat.mul_le_mul_left _ hK).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W (by omega)
  exact xLePow_3 (powBoundInProof_45 (eNNRealBound_2 (eNNRealBound_2 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) frameInProof_7) (addLePow_9 (eNNRealBound_2
      (addLePow_9 hL) hR))) 2)
    (by omega)

theorem powBoundInProof_1353 {n d t P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (nlImpl : n ≤ 2 ^ (5 * P)) (hd : d ≤ 2 ^ P)
    (hdt : d * (t + 1) ≤ 2 ^ P) : arithmeticRoth_30 n d (arithmeticRoth_9 t) ≤ 2 ^ (45 * (P * n)) := by
  have u : 26 * P ≤ P * n := by nlinarith
  have he : arithmeticRoth_13 n d (arithmeticRoth_9 t) ≤ 2 ^ (9 + 5 * P + P + P) :=
    (show arithmeticRoth_13 n d (arithmeticRoth_9 t) = 384 * n * d * (d * (t + 1)) by unfold arithmeticRoth_13 arithmeticRoth_9; ring).trans_le
      (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (show 384 ≤ 2 ^ 9 by norm_num) nlImpl) hd) hdt)
  have powBoundInProof_3 := eNNRealBound_2 (show 4 ≤ 2 ^ 2 by norm_num) nlImpl
  have hE : explicitBoundsRothTheorem (2 * (n - 1)) (arithmeticRoth_13 n d (arithmeticRoth_9 t)) ≤ 2 ^ (44 * (P * n)) :=
    xLePow_3 (powBoundInProof_45 (xLePow_3 (b := 11 * P) ((show _ ≤ _ + 4 * n by omega).trans (eNNRealBound he powBoundInProof_3 (by
        omega))) (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hK : arithmeticRoth_12 n d (arithmeticRoth_9 t) ≤ 2 ^ (44 * (P * n)) :=
    xLePow_3 (eNNRealBound_2 (eNNRealBound_2 ((Nat.sub_le d 1).trans hd) ((show n + 2 ≤ 4 * n by omega).trans powBoundInProof_3))
        (addLePow_9 he)) (by omega)
  have h₁ := xLePow_3 (b := 44 * (P * n)) powBoundInProof_3 (by omega)
  have h₂ := xLePow_3 (b := 44 * (P * n)) he (by omega)
  have h₃ := xLePow_3 (b := 44 * (P * n)) (eNNRealBound_2 (show 8 ≤ 2 ^ 3 by norm_num) (addLePow_9 (addLePow_9 hd)))
      (by omega)
  refine xLePow_3 (a := 44 * (P * n) + 5) ?_ (by omega)
  unfold arithmeticRoth_30 arithmeticRoth_53
  rw [pow_add]
  omega

theorem roth_with_explicit_powerOfTwo_threshold :
    RothThresholds fun d t => 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5) := by
  intro d t hd f h₁ h₂ α h₃ x y hy hC
  refine rothThresholds_of_binaryFormBounds _ (binaryFormBounds_of_primeVanishing (J₀ := towerConstantsSize arithmeticInProof_7 3 2) (Q :=
      towerConstantsSize arithmeticInProof_7 3 2)
    (fun n d t hn _ => cardConditionArithmetic_2 (Fin 3) Unit (Fin 2) n 2 3 _ (by simp) (by simp) (by simp) (by
        norm_num)
      (nLeAdd_2 n d t).2.1 (by omega) (nLeAdd_2 n d t).1 (by
          have := (nLeAdd_2 n d t).2.1; omega))
    lamInlKey pushNegHG unfoldMaxIdentity_3) d t hd f h₁ h₂ α h₃ x y hy
        (le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) ?_) hC)
  · have hdt := (Nat.lt_pow_succ_log_self one_lt_two (d * (t + 1))).le
    have d₁ : d ≤ d * (t + 1) := Nat.le_mul_of_pos_right d t.succ_pos
    have t₁ : t + 1 ≤ d * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have l₁ : 1 ≤ Nat.log 2 d := Nat.log_pos one_lt_two hd
    have l₂ : Nat.log 2 d ≤ Nat.log 2 (d * (t + 1)) := Nat.log_mono_right d₁
    have sq : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ t.succ_pos
    obtain ⟨P, ePImpl⟩ : ∃ P, P = Nat.log 2 (d * (t + 1)) + 2 := ⟨_, rfl⟩
    have hP : 3 ≤ P := by omega
    replace hdt : d * (t + 1) ≤ 2 ^ P := xLePow_3 hdt (by omega)
    have n₁ : 26 ≤ logInProof_29 d t := by unfold logInProof_29; nlinarith
    have n₂ : logInProof_29 d t ≤ 12 * P * (t + 1) ^ 2 := by unfold logInProof_29; nlinarith
    have nlImpl : logInProof_29 d t ≤ 2 ^ (5 * P) := xLePow_3 (n₂.trans (eNNRealBound_2 (eNNRealBound_2 (show 12 ≤ 2 ^ 4 by
        norm_num) (indicatorIdentity_4 P))
      (powBoundInProof_45 (t₁.trans hdt) 2))) (by omega)
    have hk := powBoundInProof_1353 hP n₁ nlImpl (d₁.trans hdt) hdt
    have hB := arithmeticLePow_4 hP n₁ nlImpl hk
    have top : P ^ 2 * logInProof_29 d t ^ 2 * logInProof_29 d t ≤ 1728 * ((t + 1) ^ 6 * P ^ 5) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n₂ 2)) n₂).trans_eq (by ring)
    have low : P * logInProof_29 d t ≤ P ^ 2 * logInProof_29 d t ^ 2 * logInProof_29 d t :=
      Nat.mul_le_mul_right _ ((Nat.le_self_pow two_ne_zero P).trans (Nat.le_mul_of_pos_right _ (by
          positivity)))
    have u : 26 * P ≤ P * logInProof_29 d t := by nlinarith
    have rationalInProof_4 : d + 4 ≤ 2 ^ (P + 1) := eNNRealBound (d₁.trans hdt) (show 4 ≤ 2 ^ 2 by norm_num) (by omega)
    have d₂ : d + 2 ≤ 2 ^ (P + 1) := by omega
    change _ ≤ 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5)
    rw [← ePImpl, mul_assoc]
    exact xLePow_3 (eNNRealBound_2 rationalInProof_4 (eNNRealBound (eNNRealBound_2 (addLePow_9 (eNNRealBound_2 (addLePow_9 (eNNRealBound hB hB le_rfl)) (powBoundInProof_45
        (addLePow_9 hk) 2)))
      (powBoundInProof_45 d₂ 2)) (eNNRealBound_2 (eNNRealBound_2 (show 8 ≤ 2 ^ 3 by norm_num) d₂) (t₁.trans hdt)) (by omega)))
          (by omega)
  · have : coefficientNorm f = ((∑ i ∈ f.support, |f.coeff i| : ℤ) : ℝ) := by simp [coefficientNorm]
    rw [this]
    exact add_nonneg zero_le_one (Real.log_intCast_nonneg _)

end ExplicitBounds.RothTheorem

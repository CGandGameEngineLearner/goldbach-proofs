import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.EvalIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.LamNonneg
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.LtOfLtOfLe

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Liouville

theorem pushNegHG : MvPolynomialCondition_10 := by
  intro n d k K h e t₀ J₀ Q κ _ hG hN hC F hF hValueNeZero_50 x y hx hy hxy hxH fractionInProof hm hT
  by_contra hcon
  push_neg at hcon
  have hG' := hG
  obtain ⟨_, hh, hzeroZMOD, _, _, hhk, hHzeroZMODHG, hdk, hκ, _, _⟩ := hG'
  have hk1Impl : 1 ≤ k := by omega
  have hAddIdentity_47 : d ≤ k := by omega
  have hValueEqZero_15 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hk0Impl : (0 : ℝ) < k := by linarith
  have hAddIdentity_104 : ((K : ℝ) + e) ≤ k := by exact_mod_cast hHzeroZMODHG
  have hAddEqHzeroZMOD_2 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hzeroZMOD
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hValueNeZero_50 (by simp [optionEquivLeftEqAeval_2])
  have hL1Impl : 1 ≤ IsOpenIsConnectedCondition F := OneLeAbsCastAbsTheory.oneBound_28 hF0
  have hLogEqLogNonneg_59 : 0 ≤ Real.log (IsOpenIsConnectedCondition F) := Real.log_nonneg hL1Impl
  obtain ⟨H, differentiableOnBall_4⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← differentiableOnBall_4] at hT hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hAevalIdentity_5 : H ≤ x := differentiableOnBall_4 ▸ min_le_left _ _
  have polynomialEval_20 : H ≤ y := differentiableOnBall_4 ▸ min_le_right _ _
  have expInProof_149 : 1 ≤ H := differentiableOnBall_4 ▸ le_min hx1 hy1
  have hH0 : 0 < H := by linarith
  have hAddEqBy_78 : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [differentiableOnBall_4, h2]
      nlinarith
    · rw [differentiableOnBall_4, h2]
      exact h1
  have hAddEqBy_9 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast fractionInProof
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [differentiableOnBall_4, h2]
      exact h1
    · rw [differentiableOnBall_4, h2]
      nlinarith
  obtain ⟨logInProof_23, hLogInProof_9⟩ : ∃ logInProof_23 : ℝ, logInProof_23 = Real.log H := ⟨_, rfl⟩
  rw [← hLogInProof_9] at hT hcon
  unfold arithmeticRoth_10 at hT
  push_cast at hT
  have hA1 : (1 : ℝ) ≤ 1 + Real.log (IsOpenIsConnectedCondition F) := by linarith
  have hFinrankEqBy_2 : ((k : ℝ) + 1) ^ 2 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (J₀ : ℝ) + Q + 1 := by
      have h1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  have hMulEqMulLeMulOfNonnegRight : (J₀ : ℝ) + Q + 1 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) this
  have hC0Impl : (0 : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by positivity
  have hCA : ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 ≤ logInProof_23 := by
    have := mul_le_mul_of_nonneg_left hA1 hC0Impl
    linarith
  have hJ₀ : (J₀ : ℝ) ≤ logInProof_23 := by
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hQl : (Q : ℝ) * Real.log (IsOpenIsConnectedCondition F) ≤ logInProof_23 := by
    have h1 : (Q : ℝ) * Real.log (IsOpenIsConnectedCondition F) ≤ ((J₀ : ℝ) + Q + 1) * (1 + Real.log (IsOpenIsConnectedCondition F)) := by
      have h0 : (0 : ℝ) ≤ ((J₀ : ℝ) + 1) * (1 + Real.log (IsOpenIsConnectedCondition F)) :=
        mul_nonneg (by positivity) (by linarith)
      have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have e : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (IsOpenIsConnectedCondition F)) =
          Q * Real.log (IsOpenIsConnectedCondition F) + (((J₀ : ℝ) + 1) * (1 + Real.log (IsOpenIsConnectedCondition F)) + Q) := by ring
      rw [e]
      linarith
    have h2 : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (IsOpenIsConnectedCondition F)) ≤
        ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 * (1 + Real.log (IsOpenIsConnectedCondition F)) :=
      mul_le_mul_of_nonneg_right hMulEqMulLeMulOfNonnegRight (by linarith)
    linarith
  have hKStrictBound : (k : ℝ) * (1 + Real.log (IsOpenIsConnectedCondition F)) ≤ logInProof_23 := by
    have h1 : (k : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log (IsOpenIsConnectedCondition F))
    linarith
  have hkkImpl : (k : ℝ) * k ≤ logInProof_23 := by linarith
  have hLogIdentity_170 : 1 ≤ logInProof_23 := by
    have : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hLogEqLogNonneg_48 : 0 < logInProof_23 := by linarith
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * logInProof_23 := le_mul_of_one_le_right (by linarith) hLogIdentity_170
  have hMulEqMulNonneg_93 : 0 ≤ (d : ℝ) * logInProof_23 := mul_nonneg hd0Impl hLogEqLogNonneg_48.le
  have hLamEqMulNonneg_2 : 0 ≤ κ * logInProof_23 := mul_nonneg hκ hLogEqLogNonneg_48.le
  have hLdNonneg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hLogEqBy_5 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → intLogHeight v ≤ Real.log ((d : ℝ) + 2) +
      logInProof_23 := by
    intro v hv1 hvH
    have hv0Impl : (0 : ℝ) < v := by linarith
    have hvne : v ≠ 0 := by exact_mod_cast hv0Impl.ne'
    have hd2Impl : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [OneLeAbsCastAbsTheory.Liouville.logIdentity_9 hvne, abs_of_pos hv0Impl, hLogInProof_9, ← Real.log_mul hd2Impl
        hH0.ne']
    exact Real.log_le_log hv0Impl hvH
  have hLogEqBy_156 : ∀ v : ℤ, H ≤ (v : ℝ) → logInProof_23 ≤ intLogHeight v := by
    intro v hvImpl
    have hv0Impl : (0 : ℝ) < v := by linarith
    have hvne : v ≠ 0 := by exact_mod_cast hv0Impl.ne'
    rw [OneLeAbsCastAbsTheory.Liouville.logIdentity_9 hvne, abs_of_pos hv0Impl, hLogInProof_9]
    exact Real.log_le_log hH0 hvImpl
  have hLogLeLx := hLogEqBy_5 x hx1 hAddEqBy_78
  have hLogBound_51 := hLogEqBy_5 y hy1 hAddEqBy_9
  have hLhsIdentity := hLogEqBy_156 x hAevalIdentity_5
  have hLiouville := hLogEqBy_156 y polynomialEval_20
  have hLogEqBy_269 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ logInProof_23 := by
    have h1 : Real.log ((d : ℝ) + 2) ≤ k := by linarith
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h3 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ k * Real.log ((d : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hAddIdentity_104 h2
    have h4 : (k : ℝ) * Real.log ((d : ℝ) + 2) ≤ k * k := mul_le_mul_of_nonneg_left h1 hk0Impl.le
    linarith
  have hlm : intLogHeight (optionEquivLeftEqAeval_2 F x y) = Real.log |(optionEquivLeftEqAeval_2 F x y : ℝ)| :=
      OneLeAbsCastAbsTheory.Liouville.logIdentity_9 hm
  have hLmNonneg : 0 ≤ intLogHeight (optionEquivLeftEqAeval_2 F x y) := Real.log_nonneg (le_max_left _ _)
  rw [← hlm] at hcon
  obtain ⟨J, hJdImpl⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * logInProof_23 := ⟨_, rfl⟩
  have hJ0Impl : 0 < J := by
    rw [hJdImpl]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this hLogEqLogNonneg_48
  have extInProof_18 : J / 4 = ((d : ℝ) + 2) * logInProof_23 := by rw [hJdImpl]; ring
  have hLogEqBy_186 : logInProof_23 ≤ J := by rw [hJdImpl]; linarith
  obtain ⟨lam, hLamIdentity_17⟩ : ∃ lam : ℝ, lam = logInProof_23 / J := ⟨_, rfl⟩
  obtain ⟨s, hsdImpl⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hsdImpl]; positivity
  have hLamNonneg_2 : 0 ≤ lam := by
    rw [hLamIdentity_17]
    exact div_nonneg hLogEqLogNonneg_48.le hJ0Impl.le
  obtain ⟨τ, valuationInProof_91⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => intLogHeight (matrixInProof_65 F x y l) / J := ⟨_, rfl⟩
  have hMulEqDivMulCancel : ∀ l, τ l * J = intLogHeight (matrixInProof_65 F x y l) := fun l => by rw [valuationInProof_91, div_mul_cancel₀ _ hJ0Impl.ne']
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => by
    rw [valuationInProof_91]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hJ0Impl.le
  have hz0Impl : matrixInProof_65 F x y 0 = x := rfl
  have hz1Impl : matrixInProof_65 F x y 1 = y := rfl
  have hz2 : matrixInProof_65 F x y 2 = optionEquivLeftEqAeval_2 F x y := rfl
  have hzJ : ∀ l, intLogHeight (matrixInProof_65 F x y l) ≤ J / 4 := by
    intro l
    rw [extInProof_18]
    fin_cases l
    · show intLogHeight x ≤ _
      linarith
    · show intLogHeight y ≤ _
      linarith
    · show intLogHeight (optionEquivLeftEqAeval_2 F x y) ≤ _
      linarith
  have hdivImpl : ∀ a c : ℝ, a ≤ c * logInProof_23 → a / J ≤ c * lam := fun a c h => by
    rw [hLamIdentity_17, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hJ0Impl.le
  have hslImpl : Real.log ((d : ℝ) + 2) ≤ s * logInProof_23 := by
    rw [hsdImpl, one_div, inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < (K : ℝ) + e by linarith)]
    linarith
  obtain ⟨D, hD0, hDl, transcendentalZMod⟩ := hN F hF hValueNeZero_50
  have hM0Impl : x * y * D ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hD0
  have lamInProof_80 : intLogHeight (x * y * D) ≤ k * J := by
    have h1 := OneLeAbsCastAbsTheory.Liouville.mulLeAdd_14 (x * y) D
    have h2 := OneLeAbsCastAbsTheory.Liouville.mulLeAdd_14 x y
    have hLiouville_2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
    have h3 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left hJ0Impl.le hLiouville_2
    linarith
  have hLe_54 : ∀ l, τ l = intLogHeight (matrixInProof_65 F x y l) / J := fun l => by rw [valuationInProof_91]
  obtain ⟨p, hp, hPDvdM, hkp, hvan⟩ := hC J (matrixInProof_65 F x y) (mvPolynomialInProof_116 F) mvPolynomialInProof_170 (arithmeticRoth_34 K (3 * h)) τ
    (arithmeticRoth_18 (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))) (x * y * D)
    (by linarith)
    (fun l => ⟨(hMulEqDivMulCancel l).ge, le_of_mul_le_mul_right (by rw [hMulEqDivMulCancel l]; linarith [hzJ l]) hJ0Impl⟩)
    (fun i => ⟨mvPolynomialInProof_591 hF.1 hAddIdentity_47 hk1Impl hL1Impl (hQl.trans hLogEqBy_186) i, evalEqZero_105 F x y
        i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · obtain ⟨hValueNonneg_24, hLamNonneg_3⟩ := lamNonneg_10 hG hLogEqLogNonneg_48 hLiouville hJdImpl hLamIdentity_17 hsdImpl
        refine ⟨fun f => ⟨mvPolynomialInProof_524 hk1Impl hJ0Impl.le 0 f, ?_, ?_, ?_⟩, ?_, hValueNonneg_24, ?_⟩
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · rw [evalIdentity_219]
          fin_cases f
          · exact hy
          · exact one_pos
        · rw [evalIdentity_219]
          fin_cases f
          · exact hzJ 1
          · show intLogHeight 1 ≤ J / 4
            rw [OneLeAbsCastAbsTheory.Liouville.valueEqZero_125 (by norm_num)]
            positivity
        · intro f f' hff
          rw [evalIdentity_219, evalIdentity_219]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact isCoprime_one_right |
              exact isCoprime_one_left
        · rw [Fin.sum_univ_two, evalIdentity_219, evalIdentity_219]
          show _ ≤ ((K : ℕ) : ℝ) * (intLogHeight y / J) + ((0 : ℕ) : ℝ) * (intLogHeight 1 / J)
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact hLamNonneg_3
      · obtain ⟨hSubMemIdeal_2, hLamNonneg_4⟩ := lamNonneg_8 hG hLogEqLogNonneg_48 hLhsIdentity hLiouville hJdImpl hLamIdentity_17 hsdImpl
        refine ⟨fun f => ⟨mvPolynomialInProof_524 hk1Impl hJ0Impl.le (0 + 1) f, ?_, ?_, ?_⟩, ?_, hSubMemIdeal_2, ?_⟩
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · rw [evalIdentity_217]
          fin_cases f
          · exact hx
          · exact hy
        · rw [evalIdentity_217]
          fin_cases f
          · exact hzJ 0
          · exact hzJ 1
        · intro f f' hff
          rw [evalIdentity_217, evalIdentity_217]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact hxy | exact hxy.symm
        · rw [Fin.sum_univ_two, evalIdentity_217, evalIdentity_217]
          exact hLamNonneg_4
      · omega)
    hM0Impl lamInProof_80
  have hInlEqBy : τ 0 ≤ (1 + s) * lam := by
    rw [hLe_54 0]
    exact hdivImpl _ _ (by rw [hz0Impl]; linarith)
  have hYIdentity_3 : τ 1 ≤ (1 + s) * lam := by
    rw [hLe_54 1]
    exact hdivImpl _ _ (by rw [hz1Impl]; linarith)
  have hInrIdentity_2 : τ 2 ≤ ((d : ℝ) * (1 + s) - κ) * lam := by
    rw [hLe_54 2]
    refine hdivImpl _ _ ?_
    rw [hz2]
    have := mul_nonneg (mul_nonneg hd0Impl hs0) hLogEqLogNonneg_48.le
    linarith
  obtain ⟨P, hP, hPNeBot⟩ := transcendentalZMod x y hx hy hxy hm p hp hkp hPDvdM lam s τ hLamNonneg_2 hs0 (inlInProof_57 0) hInlEqBy (inlInProof_57 1)
      hYIdentity_3 (inlInProof_57 2) hInrIdentity_2
  exact hPNeBot (hvan P hP)

end ExplicitBounds.RothTheorem

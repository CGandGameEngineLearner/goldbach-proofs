module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.ValFrameCondition2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.CardSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.LogLePow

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

def ValFrameCondition (e x C C' : ℕ) : Prop := ∀ (V : Val) (frameInProof : Frame) (T h i₀ i₁ v₀ K n : ℕ), FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z → (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v → 2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    CardBoxCondition frameInProof T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩ W (2 ^ (2 * k)) k

open LtMulDivSuccLogMonoRightTheory in
theorem totalDegreeEqZero {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C)
    (h5 : 2 ≤ c₂) (H : ValFrameCondition_2 x c c₂ C) (H' : SecNilIsNilpotentSecData x C C') : ∃ C'', ValFrameCondition e x C C'' := by
  have ofRealIdentity : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  have hLeAddLeftIdentity_5 : 60 ≤ ofNatCond_2 C := Nat.le_add_left _ _
  obtain ⟨r, μ, tendstoGtAtTop, μ2, hX, hA⟩ := evalEqDerivative (32 * (2 * ofNatCond_2 C + 1)) (4 * ofNatCond_2 C + 2) (by omega) (by omega)
    (h1.trans ofRealIdentity) h2
  obtain ⟨A, eA⟩ : ∃ A, A = 32 * (2 * ofNatCond_2 C + 1) * c ^ r := ⟨_, rfl⟩
  obtain ⟨hExistsCongrBound, eβ⟩ : ∃ g, g = 2 * x + (C' + 1) + 11 := ⟨_, rfl⟩
  obtain ⟨γ, eγ⟩ : ∃ γ, γ = r * C + 1 + (leMulOfPosLeft C μ * 4 * c₂ ^ r + hExistsCongrBound) := ⟨_, rfl⟩
  obtain ⟨D₁, hCInProof_25⟩ : ∃ D₁, D₁ = 8 * leMulOfPosLeft C μ * x ^ r * ofNatCond_2 C := ⟨_, rfl⟩
  obtain ⟨δ, hPowEqDivDiv⟩ : ∃ δ, δ = (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * (hExistsCongrBound + (x ^ r * ofNatCond_2 C + 1) + 1) ^ 3 * D₁ := ⟨_, rfl⟩
  obtain ⟨C'', q1Impl, q2Impl, q3Impl, q4Impl, q5, q6⟩ : ∃ C'', γ * μ ≤ C'' ∧ A ≤ C'' ∧ δ + 4 ≤ C'' ∧ 3 * r + 6 + 2 ≤ C'' ∧
      2 * (C' + 1) ≤ C'' ∧ C ≤ C'' := ⟨γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C, by omega⟩
  refine ⟨C'', fun V frameInProof T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi hi' hk hz hCz hlam hk₀ hv1 hv2Impl hOneIdentity_14 hPowEqAlgebraMap => ?_⟩
  have SubgroupEquivSubCondition : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have A2 : 2 ≤ A := eA ▸ le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨l, el⟩ : ∃ l, l = Nat.log 2 T + 2 := ⟨_, rfl⟩
  rw [← el] at hlam hk₀
  have expLeNorm : 3 ≤ l := by have := Nat.log_pos one_lt_two (show 2 ≤ T by omega); omega
  have hT : T ≤ 2 ^ l := (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have instNoIndexOfNat : ∀ a, a ≤ C'' → l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans hlam
  have hβ := powBoundInProof_341 (x := x) (a := C' + 1) expLeNorm hT E.2.2.2.2.1
  rw [← eβ] at hβ
  have w1Impl : (C' + 1) * (7 * T) ^ 5 ≤ n * ((C' + 1) * (7 * T) ^ 5) := Nat.le_mul_of_pos_left _ n0
  have w2Impl : T ≤ (C' + 1) * (7 * T) ^ 5 :=
    (le_trans (by omega) (Nat.le_self_pow (by omega) (7 * T))).trans (Nat.le_mul_of_pos_left _ C'.succ_pos)
  have submoduleExpSym : n ∣ n * ((C' + 1) * (7 * T) ^ 5) := dvd_mul_right _ _
  generalize n * ((C' + 1) * (7 * T) ^ 5) = w₀ at *
  have hΛ : logLeNatAbs (x ^ (l + 1) * w₀ * (x ^ r * (ofNatCond_2 C * T))) ≤ (hExistsCongrBound + (x ^ r * ofNatCond_2 C + 1) + 1) ^ 3 * l ^ 3 := by
    refine logLePow (by omega) ?_
    rw [add_mul, add_one_mul, pow_add 2, pow_add 2, ← mul_assoc (x ^ r)]
    gcongr
    exact aLePow_11 (by omega) _
  have realInProof_50 : n + l ^ 2 ≤ γ * (n + l ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
  have hPowEqMulLeMulLeft : γ * l ≤ γ * (n + l ^ 2) := Nat.mul_le_mul_left _ (le_add_left (Nat.le_self_pow two_ne_zero l))
  have hMulEqLeMulOfPosRight : γ ≤ γ * l := Nat.le_mul_of_pos_right _ (by omega)
  have hPowIdentity_188 : leMulOfPosLeft C μ * (4 * (x ^ (l + 1) * w₀) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = leMulOfPosLeft C μ * 4 * c₂ ^ r * (x ^ (l + 1) * w₀) := by ring
      _ ≤ 2 ^ (leMulOfPosLeft C μ * 4 * c₂ ^ r * l) * 2 ^ (hExistsCongrBound * l) := Nat.mul_le_mul (aLePow_11 (by omega) _) hβ
      _ ≤ 2 ^ (γ * l) := by rw [← pow_add, ← add_mul]; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos hPowEqMulLeMulLeft
  have hCEqLeMulOfPosRight : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ (by omega)).trans hk₀
  have Lv := existsLogCard H H' E (by omega) ofRealIdentity h4 (by omega) (l := l + 1) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) tendstoGtAtTop (by omega) hX (by omega) submoduleExpSym (le_trans (by gcongr; omega) w1Impl) (w2Impl.trans w1Impl) le_rfl
    (le_trans (by rw [mul_right_comm]; gcongr) hk₀) (by omega) (by omega) hPowIdentity_188
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← eA, ← hCInProof_25] at Lv
  have hOneBoundIdentity := oneBound_45 (x ^ (l + 1) * w₀ * (x ^ r * (ofNatCond_2 C * T)))
  generalize logLeNatAbs (x ^ (l + 1) * w₀ * (x ^ r * (ofNatCond_2 C * T))) = Λ at *
  obtain ⟨D, eD⟩ : ∃ D, D = (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * Λ * D₁ := ⟨_, rfl⟩
  rw [← eD] at Lv
  have D1 : 4000 * (ofNatCond_2 C + 1) ≤ D :=
    calc 4000 * (ofNatCond_2 C + 1) ≤ (0 + 3 * 10 ^ 8) * 1 * (8 * 1 * 1 * ofNatCond_2 C) := by omega
      _ ≤ D := by
          rw [eD, hCInProof_25]
          gcongr
          exacts [Nat.zero_le _, Nat.succ_pos _, Nat.one_le_pow _ _ (by omega)]
  have D2 : D ≤ lam :=
    calc D ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * ((hExistsCongrBound + (x ^ r * ofNatCond_2 C + 1) + 1) ^ 3 * l ^ 3) * D₁ := by
          rw [eD]
          gcongr
          have a1 : r * C + 2 + 3 * 10 ^ 8 ≤ (r * C + 2 + 3 * 10 ^ 8) * l := Nat.le_mul_of_pos_right _ (by omega)
          have a2 : C' * (l + 1) ≤ C' * (2 * l) := Nat.mul_le_mul_left _ (by omega)
          linarith
      _ = δ * l ^ 4 := by rw [hPowEqDivDiv]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (logBound_5 (by omega) δ)
      _ ≤ lam := by rw [← pow_add]; exact instNoIndexOfNat _ q3Impl
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam :=
    calc _ ≤ l * ((3 * r + 6) * l) := by
          have a1 := (Nat.log_anti_left (n := k) one_lt_two μ2).trans (Nat.log_mono_right hk)
          have a2 : r ≤ r * l := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul (by omega) (by linarith)
      _ = (3 * r + 6) * l ^ 2 := by ring
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (logBound_5 (by omega) _)
      _ ≤ lam := by rw [← pow_add]; exact instNoIndexOfNat _ q4Impl
  have hg := logLePow_9 (μ := μ) h0 (eA ▸ hA) hz (by omega) (q2Impl.trans hCz)
  have P0 : 0 < 2 ^ (2 * k) * (k + 1) := by positivity
  have uniformPointsIffValuationSubring : W ≤ v / (2 ^ (2 * k) * (k + 1)) := (Nat.le_div_iff_mul_le P0).2 (mul_assoc W _ _ ▸ hv1)
  have IsOpenConvexCondition : 2 ^ (T / 2 + k₀) ≤ v / (2 ^ (2 * k) * (k + 1)) := by
    refine (Nat.le_div_iff_mul_le P0).2 (le_trans ?_ hv2Impl)
    rw [← mul_assoc, ← pow_add, add_right_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 2 ≤ C'' by omega)))
    have := Nat.mul_le_mul_right T (show 2 ≤ T by omega)
    rw [sq]; omega
  have InlIdentityReprCondition := Nat.div_mul_le_self v (2 ^ (2 * k) * (k + 1))
  have IdealMvPolynomialCondition_2 := Nat.lt_mul_div_succ v P0
  generalize v / (2 ^ (2 * k) * (k + 1)) = W' at *
  have hMap_35 : 2 ^ (2 * k) * (k + 1) ≤ W' * (2 ^ (2 * k) * (k + 1)) :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) IsOpenConvexCondition)
  rw [mul_add_one, mul_comm _ W'] at IdealMvPolynomialCondition_2
  rw [← mul_assoc W'] at InlIdentityReprCondition IdealMvPolynomialCondition_2 hMap_35
  change integralIdentity W' k ≤ v at InlIdentityReprCondition
  have ContainsSpecialLinearCardCondition_7 : v ≤ 2 * integralIdentity W' k := by rw [integralIdentity]; omega
  have y : A ^ (Nat.log μ k + 1) * D * integralIdentity W' k ≤ z ^ 2 * lam * v := by gcongr
  have adjoinRootRoot : K * (A ^ (Nat.log μ k + 1) * D * integralIdentity W' k) ≤ z ^ 2 * lam * K * v :=
    (Nat.mul_le_mul_left K y).trans (le_of_eq (by ring))
  have B := subgroupIffMatrix Lv E.1 E.2.2.2.2.2.1 (by omega) (by omega) A2 D1 (Nat.log μ k + 1) i W' k hi (by omega)
    (Nat.lt_pow_succ_log_self μ2 k) hk IsOpenConvexCondition (by have := Nat.mul_le_mul_right v₀ q5; linarith) (y.trans hPowEqAlgebraMap)
  exact CardBoxCondition.mono B ⟨hj, adjoinRootRoot, Nat.mul_le_mul_right _ adjoinRootRoot, le_rfl, y⟩ (frameFlat E.1 hi hi') uniformPointsIffValuationSubring le_rfl
    (Nat.le_mul_of_pos_left _ (by omega))

end
end ArithmeticProofFramework.DyadicCycleBound

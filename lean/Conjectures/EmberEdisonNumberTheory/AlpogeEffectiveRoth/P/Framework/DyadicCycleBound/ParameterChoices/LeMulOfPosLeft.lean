module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.OfNatCond

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LtMulDivSuccLogMonoRightTheory

variable {V : Val} {frameInProof : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def integralIdentity (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def GenElimCondition (V : Val) (frameInProof : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ integralIdentity W k → D * integralIdentity W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ integralIdentity W k ≤ integralIdentity W' (k / μ) ∧ 2 * integralIdentity W' (k / μ) ≤ A * integralIdentity W k ∧
      ∀ p : AddBoxData, i + (p.epImpl + E) ≤ i₁ → CardBoxCondition frameInProof T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        CardBoxCondition frameInProof T h i (p + bkImpl K E (D * integralIdentity W k)) W (2 ^ (2 * k)) (b * k)

lemma mulLeCard_2 {γ L k k' : ℕ} (hValuePos_30 : 0 < γ) (hLNonneg : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧ G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧
      4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧ G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 8 = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega
  have h1 : L * 2 ^ k' ≤ 2 ^ (2 * k') / γ := by
    rw [Nat.le_div_iff_mul_le hValuePos_30, two_mul, pow_add, mul_right_comm]; gcongr
  have h2 := Nat.mul_div_le (2 ^ (2 * k')) γ
  have h3 := Nat.lt_mul_div_succ (2 ^ (2 * k')) hValuePos_30
  have constantZeroImpl : 0 < 2 ^ (2 * k') / γ := lt_of_lt_of_le (by positivity) h1
  generalize 2 ^ (2 * k') / γ = B at *
  have h4 : 2 ^ (2 * k') ≤ 2 * (γ * B) := by nlinarith
  refine ⟨B, _, constantZeroImpl, by positivity, h1, h2, e, ?_, e ▸ Nat.mul_le_mul_left _ h2⟩
  have := Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3)) h4
  rw [e, mul_left_comm] at this
  omega

def leMulOfPosLeft (C μ : ℕ) : ℕ := 2 * μ * ofNatCond_2 C + 1

lemma addBound_58 {μ X k k' : ℕ} (valueNeZero_2 : 0 < μ) (mvPolynomialInProof : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * ofNatCond_2 C + 2) * μ ≤ X) : ofNatCond_2 C * k + 1 ≤ leMulOfPosLeft C μ * k' ∧ leMulOfPosLeft C μ * k' + ofNatCond_2 C * k + 1 ≤ X * k' ∧
      leMulOfPosLeft C μ * (k' + 1) ≤ 2 * (2 * ofNatCond_2 C + 1) * (k + 1) := by
  have a1 := Nat.mul_le_mul_left (ofNatCond_2 C) h2
  have a2 := Nat.mul_le_mul_left (ofNatCond_2 C) h1
  have a3 := Nat.mul_le_mul_right k' hX
  have a4Impl : k' ≤ μ * k' := Nat.le_mul_of_pos_left _ valueNeZero_2
  have ackBound_2 : leMulOfPosLeft C μ * (k' + 1) ≤ leMulOfPosLeft C μ * (2 * k') := Nat.mul_le_mul_left _ (by omega)
  rw [leMulOfPosLeft] at *
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma existsLogCard (H : ValFrameCondition_2 x c c₂ C) (H' : SecNilIsNilpotentSecData x C C') (E : FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (ofRealIdentity : c ≤ x)
    (xC : x ≤ C) (hOneBound_57 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (tendstoGtAtTop : 0 < r) (valueNeZero_2 : 0 < μ)
    (hX : (4 * ofNatCond_2 C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀) (hw₀ : C' * (7 * T) ^ 5 ≤ w₀)
    (hT₀ : T ≤ w₀) (hΛ : logLeNatAbs (x ^ l * w₀ * (x ^ r * (ofNatCond_2 C * T))) ≤ Λ) (hκ : κ * μ ≤ k₀) (hOneStrictBound_3 : n ≤ κ)
    (hCardBound_13 : r * C + 1 ≤ κ) (leMulOfPosLeft_2 : leMulOfPosLeft C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    GenElimCondition V frameInProof T h i₀ i₁ K (ofNatCond_2 C) μ (3 * r) (32 * (2 * ofNatCond_2 C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * leMulOfPosLeft C μ * x ^ r * ofNatCond_2 C)) k₀ W₀ v₁ := by
  intro i W k hi hk hkT hW hvImpl hD
  have SubgroupEquivSubCondition : 10 ^ 8 ≤ T := E.2.2.1
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have x1 : 1 ≤ x := c1.trans ofRealIdentity
  have hOneBoundIdentity : 1 ≤ Λ := (oneBound_45 _).trans hΛ
  have hLeAddLeftIdentity_5 : 60 ≤ ofNatCond_2 C := Nat.le_add_left _ _
  have hLeDivIffMulLeIdentity : κ ≤ k / μ := (Nat.le_div_iff_mul_le valueNeZero_2).2 (by omega)
  have k1Impl := Nat.mul_div_le k μ
  have matrixIdentity_41 := Nat.lt_mul_div_succ k valueNeZero_2
  generalize k / μ = k' at *
  have mvPolynomialInProof : 0 < k' := by omega
  have k2Impl : k ≤ 2 * μ * k' := by linarith [Nat.mul_le_mul_left μ mvPolynomialInProof]
  have k3 : k' ≤ k := (Nat.le_mul_of_pos_left _ valueNeZero_2).trans k1Impl
  obtain ⟨l1, l2Impl, expLeNorm⟩ := addBound_58 valueNeZero_2 mvPolynomialInProof k1Impl k2Impl hX
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax⟩ := mulLeAdd_16 (C := C) (r := r) E.2.2.2.1 (hOneStrictBound_3.trans hLeDivIffMulLeIdentity) (hCardBound_13.trans hLeDivIffMulLeIdentity)
  have hLNonneg : 0 < leMulOfPosLeft C μ := Nat.succ_pos _
  generalize leMulOfPosLeft C μ = L at *
  have hLeMulOfPosLeft : 0 < w₀ := by omega
  have hPowEqLeMulOfPosLeft_3 : T ≤ x ^ l * w₀ := hT₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨β, hβ⟩ : ∃ β, β = x ^ l * w₀ := ⟨_, rfl⟩
  rw [← hβ] at hΛ leMulOfPosLeft_2 hPowEqLeMulOfPosLeft_3
  have hValuePos_27 : 0 < β := by omega
  obtain ⟨B, G, constantZeroImpl, EvalEvalCondition, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ := mulLeCard_2 (by positivity) hLNonneg
    (leMulOfPosLeft_2.trans (Nat.pow_le_pow_right two_pos hLeDivIffMulLeIdentity)) k3
  obtain ⟨g, hg⟩ : ∃ g, g = c₂ ^ r * G * (2 * B) * β := ⟨_, rfl⟩
  rw [show G * (4 * β * c₂ ^ r * B) = 2 * g by rw [hg]; ring] at subgroupInProof_2 decayLog
  obtain ⟨b, hb⟩ : ∃ b, b = x ^ r * w := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * L * x ^ r * ofNatCond_2 C * integralIdentity W k := ⟨_, rfl⟩
  rw [mul_assoc (_ * Λ) _ (integralIdentity W k), ← hR] at hD ⊢
  have mvPolynomialEval : w ≤ ofNatCond_2 C * k := le_trans (by omega) (Nat.mul_le_mul_left _ k3)
  have b1Impl : L * k' + ofNatCond_2 C * k + 1 ≤ b := l2Impl.trans (hb ▸ Nat.mul_le_mul_left _ submoduleInProof_20)
  have b2Impl : w ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have b3Impl : b ≤ x ^ r * (ofNatCond_2 C * T) := by rw [hb]; gcongr; exact mvPolynomialEval.trans (by gcongr)
  have b4Impl : b + 4 * k' + (2 * k + 3) ≤ 2 * b := by have := Nat.mul_le_mul_right k hLeAddLeftIdentity_5; omega
  have logLeMul : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k hLeAddLeftIdentity_5; omega
  have R1Impl : W * L * (2 * g) * b ≤ R :=
    calc W * L * (2 * g) * b ≤ W * L * (8 * 2 ^ (2 * k)) * (x ^ r * (ofNatCond_2 C * (k + 1))) := by
          rw [hb]; gcongr; exact mvPolynomialEval.trans (by gcongr; omega)
      _ = R := by rw [hR, integralIdentity]; ring
  have R2Impl : integralIdentity W k ≤ W * L * (2 * g) * w :=
    calc integralIdentity W k = W * 2 ^ (2 * k) * (k + 1) := rfl
      _ ≤ W * (2 * g) * (L * w) := by
          gcongr
          · omega
          · exact logLeMul.trans (Nat.mul_le_mul_left _ submoduleInProof_20)
      _ = _ := by ring
  have e0 : c ^ r * (W * L * G) * 2 ^ (2 * k') = c ^ r * (W * L) * (8 * 2 ^ (2 * k)) := by rw [← continuousLinearMapInProof]; ring
  have SubmoduleEvalCondition : c ^ r * (W * L * G) * 2 ^ (2 * k') * (ofNatCond_2 C * k') ≤ R :=
    calc _ ≤ x ^ r * (W * L) * (8 * 2 ^ (2 * k)) * (ofNatCond_2 C * (k + 1)) := by rw [e0]; gcongr; omega
      _ = R := by rw [hR, integralIdentity]; ring
  have hMulEqLeMulOfPosLeft_4 : R ≤ Λ * R := Nat.le_mul_of_pos_left _ hOneBoundIdentity
  have ValFrameCondition_2 : W ≤ W * L := Nat.le_mul_of_pos_right _ hLNonneg
  have hMulEqLeMulOfPosRight_4 : W ≤ W * L * G := ValFrameCondition_2.trans (Nat.le_mul_of_pos_right _ EvalEvalCondition)
  refine ⟨c ^ r * (W * L * G), hMulEqLeMulOfPosRight_4.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, ?_, fun p hp submoduleInProof_39 => ?_⟩
  · calc integralIdentity W k = 1 * W * (1 * 2 ^ (2 * k)) * (k + 1) := by rw [integralIdentity]; ring
      _ ≤ c ^ r * W * (8 * 2 ^ (2 * k)) * (L * (k' + 1)) := by
          gcongr
          · exact Nat.one_le_pow _ _ c1
          · norm_num
          · exact logLeMul.trans (Nat.mul_le_mul_left _ k'.le_succ)
      _ = _ := by rw [integralIdentity, e0]; ring
  · calc 2 * integralIdentity (c ^ r * (W * L * G)) k' = 16 * c ^ r * (W * 2 ^ (2 * k)) * (L * (k' + 1)) := by rw [integralIdentity, e0]; ring
      _ ≤ 16 * c ^ r * (W * 2 ^ (2 * k)) * (2 * (2 * ofNatCond_2 C + 1) * (k + 1)) := by gcongr
      _ = _ := by rw [integralIdentity]; ring
  have eD : (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * R =
      (r * C + 2) * Λ * R + 2 * C' * l * Λ * R + 3 * 10 ^ 8 * (Λ * R) := by ring
  have e1 : c₂ ^ r * (W * L * G) * (2 * (2 * B * β)) = W * L * (2 * g) := by rw [hg]; ring
  have e2 : W * L * (2 * (c₂ ^ r * G * (2 * B))) * (x ^ l * (w₀ * b)) = W * L * (2 * g) * b := by rw [hg, hβ]; ring
  have e3Impl : x ^ l * (w₀ * b) = β * b := by rw [hβ]; ring
  have e4 : c₂ ^ r * (2 * (2 * B * β)) = 4 * β * c₂ ^ r * B := by ring
  have liftExistsNatGe : c₂ ^ r * G * (2 * B) ≤ g := hg ▸ Nat.le_mul_of_pos_right _ hValuePos_27
  have impLieMem : 2 * g ≤ 2 ^ (2 * k + 3) := by rw [pow_add]; omega
  have subDep_3 : 2 * (2 * B * β) ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left _ (by positivity)).trans (e4 ▸ g2)
  have v1 : (C' + 1) * v₀ ≤ W * L * (2 * g) * w := hv₁.trans (hvImpl.trans R2Impl)
  have b0Impl : 0 < b := by omega
  have hMulEqMulLeMulLeft : logLeNatAbs (β * b) ≤ Λ := (powLePowLeftSuccLeSuccLe (Nat.mul_le_mul_left _ b3Impl)).trans hΛ
  have v2 : v₀ ≤ (C' + 1) * v₀ := Nat.le_mul_of_pos_left _ C'.succ_pos
  have v3 : C' * v₀ ≤ (C' + 1) * v₀ := Nat.mul_le_mul_right _ C'.le_succ
  have T1 : C * R ≤ (r * C + 2) * Λ * R :=
    calc C * R = (1 * C + 0) * 1 * R := by ring
      _ ≤ _ := by gcongr <;> omega
  have T2Impl : C' * (2 * R) ≤ 2 * C' * l * Λ * R :=
    calc C' * (2 * R) = 2 * C' * 1 * 1 * R := by ring
      _ ≤ _ := by gcongr; omega
  have SpanBoundArithmeticActionCondition : β ≤ 2 * B * β := Nat.le_mul_of_pos_left _ (by omega)
  have BsImpl := frameInProof_55 H E c1 ofRealIdentity xC hOneBound_57 (U := W * L * G) (N := 2 * (2 * B * β)) (R := R) (Λ := Λ) w1Impl w2Impl submoduleExpSym hValuationEqMax hi
    (by omega) (e4 ▸ g2) (hW₁.trans (hW.trans hMulEqLeMulOfPosRight_4)) (by omega) (e1 ▸ v2.trans v1) (by rw [e1, ← hb]; exact R1Impl)
    SubmoduleEvalCondition (by omega)
    (hb ▸ (powLePowLeftSuccLeSuccLe (Nat.le_mul_of_pos_left _ hValuePos_27)).trans hMulEqMulLeMulLeft) submoduleInProof_39
  have BtImpl := frameInProof_47 H' E (i := i + (p.epImpl + 3 * r)) (W := W * L) (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * b) (R := R) (Λ := Λ) (by omega) (by omega) hl (by positivity)
    (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k + 3 ≤ 3 * T by omega))) (by omega) x1
    (hn.mul_right _) (hw₀.trans (Nat.le_mul_of_pos_right _ b0Impl)) (hW₂.trans (hW.trans ValFrameCondition_2))
    (by rw [e2]; exact v3.trans (v1.trans (Nat.mul_le_mul_left _ b2Impl))) (e2 ▸ R1Impl) (by omega) (e3Impl ▸ hMulEqMulLeMulLeft)
  rw [e3Impl] at BtImpl
  rw [← hb, show c₂ ^ r * (W * L * G) = W * (L * (c₂ ^ r * G)) by ring] at BsImpl
  have endInProof := frameInProof_60 (N := 2 ^ (2 * k)) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (by positivity) hValuePos_27 constantZeroImpl
    (by have : 2 * (c₂ ^ r * G * B * β) = g := by rw [hg]; ring
        omega) l1 b1Impl (by omega) (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k' ≤ 4 * k' by omega)))
    (by omega)
    (calc _ ≤ 10 ^ 8 * (2 * L) * W * g * (2 * b) := by rw [← hg]; gcongr; omega
      _ = 2 * 10 ^ 8 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr)
    (calc _ ≤ 10 * L * W * g * (2 * b) := by rw [← hg]; gcongr
      _ = 10 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr) BsImpl BtImpl (frameFlat E.1 hi (by simp only [addIdentity_91, bkImpl]; omega))
  refine CardBoxCondition.mono endInProof ?_ (frameFlat E.1 hi (by simp only [addIdentity_91, bkImpl]; omega)) le_rfl le_rfl le_rfl
  have ratFuncAlgebraicClosure : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  simp only [AddBoxData.Le, addIdentity_91, addIdentity_92, addIdentity_95, addIdentity_114, addIdentity_103, bkImpl, eD, mul_add K, mul_left_comm K (3 * 10 ^ 8)]
  omega

end LtMulDivSuccLogMonoRightTheory
end
end ArithmeticProofFramework.DyadicCycleBound

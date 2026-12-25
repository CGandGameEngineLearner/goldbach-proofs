module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.CardMatrixCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.ExistsCardValuationCondition2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.BoxFrame
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.ExistsValFrame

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

def insInProof (x C K v w : ℕ) : AddBoxData := ⟨3, C * K * v * logLeNatAbs w, C * K * v * logLeNatAbs w, 0, x * v⟩

def ValFrameCondition_2 (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (frameInProof : Frame) (T h i₀ i₁ v₀ K n : ℕ), FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : AddBoxData), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    HFCondition frameInProof T h (i + 3) p W' (c₂ * N) (τ + C) w → HFCondition frameInProof T h i (insInProof x C K (W * N * w) w + p) W N τ (x * w)

private lemma addIdentity_406 (a b c : ℕ) : a + (b + c) = a + c + b := by omega

theorem restrictImpl_2 (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ ValFrameCondition_2 x c c₂ C := by
  obtain ⟨l, analyticAtInProof, inrInProof_2⟩ := MatrixTranslateIsSymmPhaseCases.existsValFrame
  obtain ⟨x, j, hj, hx⟩ := MatrixTranslateIsSymmPhaseCases.powBoundInProof_361 e l
  obtain ⟨C₁, tr⟩ := @transfer Val.aevalEqZero_2 (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, ins⟩ := @existsVal Val.aevalEqZero_2 x C₁
  obtain ⟨E, hE⟩ : ∃ E, C₂ + 1 = E := ⟨_, rfl⟩
  obtain ⟨C, c1, c2, c3Impl⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + E ≤ C ∧
      400000 * (E + 2) + E * (2 * (1000 * (x + 1 + 2) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, by rw [← max_le_iff]; exact le_max_right _ _⟩
  have p1 : 0 < l ^ 2 * (j + 1) ^ 5 := by positivity
  have p2 : 0 < l * (j + 1) * 2 ^ j := by positivity
  refine ⟨x, _, l * (j + 1) * 2 ^ j * 64, C, by rw [mul_assoc]; omega, hx, by omega, c1.trans Nat.lt_two_pow_self.le,
    by omega, ?_⟩
  rintro V frameInProof T h i₀ i₁ v₀ K n ⟨hF, hΔ, hT, -, -, hK, C₀, C₀', β, φ, ⟨-, hφ⟩, hasImpl, e1, e2, e3Impl, e4⟩ i W W' N k τ w p
    i0 i1Impl hN hk hw minAnalyticAt hNormIdentity_24 hW hWDvdN hPointSubmoduleBound hvImpl hc pb Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl hAevalGt_2 hKEqPeriodPair
  have hECImpl : E ≤ C := by omega
  have padicValNatInProof_3 : E * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ hECImpl).trans hw
  have w1Impl : τ + C₂ + 1 ≤ w := by
    rw [← hE, add_mul, mul_add] at padicValNatInProof_3; omega
  have w2Impl : k + 6 ≤ w := le_trans (by omega) ((Nat.mul_le_mul_right _ (show 6 ≤ C by omega)).trans hw)
  have submoduleMatrix : 1 ≤ N := Nat.pos_of_ne_zero fun o => by rw [o] at hPointSubmoduleBound; omega
  have smoothCurve_4 : C ≤ W := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))).trans hW
  have hWT : W ≤ 2 ^ T :=
    (Nat.le_mul_of_pos_right _ submoduleMatrix).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hWDvdN)
  have evalEvalInProof_14 : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hWT)
  have hNt : C ≤ 2 ^ T * W * N :=
    smoothCurve_4.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ submoduleMatrix))
  have hv' : v₀ * 2 ^ T ≤ 2 ^ T * W * N * w := (Nat.mul_le_mul_right _ hvImpl).trans_eq (by ring)
  have ws : w ≤ K * w * logLeNatAbs w :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (by unfold logLeNatAbs; positivity))
  have distBound_4 := fun i' x' a b c => hφ V frameInProof.D i' w x' (hasImpl i' a b) e4 minAnalyticAt hNormIdentity_24 c
  have HI := ins V frameInProof.D i _ w _ (MatrixTranslateIsSymmPhaseCases.submodulePowLePowRight (elimInProof_62 (distBound_4 i x i0 (by omega) (by omega)) ws)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) fun x' a =>
      tr V frameInProof.D (i + 1) _ x' w _ a (elimInProof_57 (distBound_4 (i + 1) x' (by omega) (by omega) a) a ws)
  have completionIdentityGt := MatrixTranslateIsSymmPhaseCases.oneLePowLeTrans (K := K) (by omega) (show 1 ≤ w by omega) hNt
    (e1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv')) e2 e3Impl
  have step := MatrixTranslateIsSymmPhaseCases.existsCardValuationCondition HI (hF.intermediateFieldGt i0 (by omega) i1Impl) Q J submoduleSubmonoidEnd hQ hJImpl hN hAevalGt_2 hk (by omega) (by omega) padicValNatInProof_3
    (le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ hECImpl) hWDvdN)
    (MatrixTranslateIsSymmPhaseCases.leTransAddLeAddLeft completionIdentityGt (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ hECImpl)) (Nat.mul_div_le _ _)
    (hΔ.trans hv') le_rfl fun J' _ hJ' => inrInProof_2 Q J' hQ (hJ'.trans (Nat.mul_le_mul_right _ hj)) hN
      ((Nat.pow_le_pow_right two_pos (by omega)).trans hW) hWT (by omega) hPointSubmoduleBound w1Impl w2Impl (by omega) hc pb
  obtain ⟨b1Impl, b2Impl⟩ := MatrixTranslateIsSymmPhaseCases.boxFrame_2 (U := C * K * (W * N * w) * logLeNatAbs w) c3Impl (by omega) ws
    (MatrixTranslateIsSymmPhaseCases.idealLeValuationBound (by omega) hW (by omega) hPointSubmoduleBound) (by ring)
  refine MatrixTranslateIsSymmPhaseCases.boxLePow (MatrixTranslateIsSymmPhaseCases.boxFrame_3 (by simpa using hKEqPeriodPair) step) rfl ?_ ?_ le_rfl (Nat.add_le_add_right ?_ _)
  · exact le_trans (le_of_eq (addIdentity_406 ..)) (Nat.add_le_add_right b1Impl p.cm)
  · exact le_trans (le_of_eq (addIdentity_406 ..)) (Nat.add_le_add_right b2Impl p.s)
  · exact le_of_eq (show W * (N * (x * w)) = x * (W * N * w) by ring)

end
end ArithmeticProofFramework.DyadicCycleBound

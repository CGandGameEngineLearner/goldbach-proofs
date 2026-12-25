module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.YSub2

@[expose] public section

open Finset

namespace ArithmeticProofFramework.SubIntegralTheory.IndepCondition
open SpaceAnalyticAtCondition MulUnusedSectionVarsTheory

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] [Inhabited P]
  (D : IndepCondition P Z Ω)

theorem existsExpMatrix : ∃ ψ : DerivationConstLinOrdCases ℚ (P ⊕ Z) → ℝ, submoduleAddSubmonoid ψ ∧ (∀ W : DerivationConstLinOrdCases ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : LabelledTensor P, x.T ≠ 0 → Real.exp (D.F.val x / D.G) ≤ ψ (matrixInProof_26 (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : DerivationConstLinOrdCases ℚ (P ⊕ Z), MemExpCondition D.O S.f T.f → ψ S ≤ ψ T := by
  have drop : ∀ U : DerivationConstLinOrdCases ℚ (P ⊕ Z), ArithmeticProofFramework.IsRationalTensorRestriction U.f (1 * U).f := fun U =>
    ArithmeticProofFramework.IsRationalTensorRestriction.sub' (fun _ a => ((), a)) fun _ => (one_mul _).symm
  have pad : ∀ U : DerivationConstLinOrdCases ℚ (P ⊕ Z), ArithmeticProofFramework.IsRationalTensorRestriction (1 * U).f U.f := fun U =>
    ArithmeticProofFramework.IsRationalTensorRestriction.sub' (fun _ => Prod.snd) fun _ => one_mul _
  obtain ⟨ψ, hψ, H⟩ := (monoRBound (D := D)).aevalIdentity_2 oneIdentity_60
    {r | (∃ W : DerivationConstLinOrdCases ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)) ∨
      (∃ x : LabelledTensor P, x.T ≠ 0 ∧ r = (Real.exp (D.F.val x / D.G), 1, 1, matrixInProof_26 (push (Sum.inl ∘ x.y) x.T))) ∨
      ∃ S T : DerivationConstLinOrdCases ℚ (P ⊕ Z), MemExpCondition D.O S.f T.f ∧ r = (1, S, 1, T)} (by
      rintro _ (⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨S, T, h, rfl⟩) U <;> simp only [one_mul]
      · exact mulBoundInProof_83 (D.expIdentity_46 hW ▸ Real.exp_pos _) fun r hr => (hr.finrankBound (drop U)).existsIntegralFinrankBound W.f
      · have hφ : D.φ (push x.y x.T) = Real.exp (D.F.val x / D.G) := by rw [φ, D.F.push']; rfl
        have move : ArithmeticProofFramework.IsRationalTensorRestriction (push Sum.inl (push x.y x.T)) (push (Sum.inl ∘ x.y : x.V → P ⊕ Z) x.T) :=
          ArithmeticProofFramework.IsRationalTensorRestriction.sub' (fun _ a v => a (x.y v) v) fun _ => rfl
        rw [← hφ, ← le_inv_mul_iff₀ (D.valuePos_48 _)]
        exact mulBoundInProof_83 (inv_pos.2 (D.valuePos_48 _)) fun r hr =>
          ((hr.finrankBound (move.kroneckerMapEqTrace (ArithmeticProofFramework.IsRationalTensorRestriction.reflImpl U.f))).hTExistsIntegral (pushNeZero hx _)).finrankBound (pad U)
      · exact rBound_18 fun r hr => dimBound_7 (IntegralPushCondition.hUExistsIntegral h hr))
  refine ⟨ψ, hψ, fun W hW => ?_, fun x hx => ?_, fun S T h => ?_⟩
  · simpa [hψ.one] using H _ (.inl ⟨W, hW, rfl⟩)
  · simpa [hψ.one] using H _ (.inr (.inl ⟨x, hx, rfl⟩))
  · simpa using H _ (.inr (.inr ⟨S, T, h, rfl⟩))

theorem comapSubmoduleIdentity_20 : ∃ G : TensorValuation (P ⊕ Z), G.distLeAdd D.O ∧ G.comapSubmodule Sum.inl = D.F ∧ ∀ x, G.val x ≤ eNNRealLeBall D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hφ, hmodImpl⟩ := D.existsExpMatrix
  obtain ⟨G, hG⟩ := TensorValuation.logIdentity_8 hψ
  have hpos : ∀ x : LabelledTensor (P ⊕ Z), x.T ≠ 0 → 0 < ψ (matrixInProof_26 (push x.y x.T)) := fun x hx =>
    let ⟨t, ht⟩ := Function.ne_iff.1 (pushNeZero hx x.y)
    one_pos.trans_le (hψ.logBound_2 _ t ht)
  have hG0Impl : ∀ {Q : Type} (H : TensorValuation Q) (x : LabelledTensor Q), x.T = 0 → H.val x = 0 := fun H x hx =>
    (congrArg (fun T => H.val (labelledTensor T x.y)) hx).trans (H.zero _)
  have upper : ∀ x, (G.evalIff _ D.valuePos_63.le).val x ≤ eNNRealLeBall D.F D.w D.σ x := fun x => by
    by_cases hx : x.T = 0
    · exact (hG0Impl _ x hx).trans_le (valueNonneg_114 _ _ D.nonneg x)
    rw [TensorValuation.evalIffEqMul_2, hG, ← le_div_iff₀' D.valuePos_63, ← polynomialIdentity_20, Real.log_le_iff_le_exp (hpos x hx)]
    exact (hu _ (pushNeZero hx _)).trans_eq (D.expIdentity_46 (pushNeZero hx _))
  refine ⟨G.evalIff _ D.valuePos_63.le, TensorValuation.distLeAdd.evalIff (fun {V} _ _ _ _ _ _ S T y _ _ hS hT h => ?_) _ _,
    TensorValuation.ext (funext fun x => le_antisymm ((upper _).trans_eq (D.polynomialIdentity_33 x)) ?_), upper⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.const S y fun v => isEmptyElim v, G.const T y fun v => isEmptyElim v]
    rw [hG, hG]
    exact Real.log_le_log (hpos (labelledTensor S y) hS) (hmodImpl _ _ (h.push y))
  · by_cases hx : x.T = 0
    · exact (hG0Impl _ x hx).trans_le (TensorValuation.valueNonneg_3 _ x)
    show _ ≤ D.G * G.val (labelledTensor x.T (Sum.inl ∘ x.y))
    rw [hG, ← div_le_iff₀' D.valuePos_63, Real.le_log_iff_exp_le (hpos (labelledTensor x.T (Sum.inl ∘ x.y)) hx)]
    exact hφ x hx

end ArithmeticProofFramework.SubIntegralTheory.IndepCondition

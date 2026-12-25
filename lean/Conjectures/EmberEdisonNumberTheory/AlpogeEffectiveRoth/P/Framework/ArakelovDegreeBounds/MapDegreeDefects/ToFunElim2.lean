module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MatrixMulApplyGt

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace NestShrinkNestData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem arithmeticActionEqInl (x : ι ⊕ κ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [arithmeticActionEqSum, projLeftMatrix]

omit [Fintype ι] in
theorem arithmeticActionCastRingHom (z : κ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  funext j
  cases j <;> simp [arithmeticActionEqSum, inclRightMatrix]

theorem matrixEqOne_67 [DecidableEq κ] : (inclRightMatrix ι κ).transpose * inclRightMatrix ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, inclRightMatrix, Matrix.one_apply, eq_comm]

theorem matrixEqEvalDistinct (S : A.M.Sub (ι ⊕ κ)) : restrictedKernel (projLeftMatrix ι κ) S = rationalImage (inclRightMatrix ι κ) (flat S) := by
  refine sIdentity_6 fun x => ?_
  simp only [iffIff, submoduleSystemIffArithmeticAction, subIff_3, specIffTop, arithmeticActionEqInl, arithmeticActionCastRingHom]
  constructor
  · rintro ⟨hx, h0⟩
    have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      funext j
      cases j with
      | inl i => exact (congrFun h0 i).symm
      | inr k => rfl
    exact ⟨fun k => x (.inr k), e.symm ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩

theorem tIdentity_21 {T T' : A.M.Sub κ} (h : rationalImage (inclRightMatrix ι κ) T = rationalImage (inclRightMatrix ι κ) T') : T = T' := by
  classical
  have := congrArg (rationalImage (inclRightMatrix ι κ).transpose) h
  rwa [mulIdentity_204, mulIdentity_204, matrixEqOne_67, rationalImage, rationalImage, matrixEqOne_10, matrixEqS, matrixEqS] at this

theorem elimIdentity_55 (S : A.M.Sub (ι ⊕ κ)) : FiniteMassSubmoduleSystem.rank S = FiniteMassSubmoduleSystem.rank (firstProjection S) + FiniteMassSubmoduleSystem.rank (flat S) := by
  classical
  have hs : intMatrixCast ℚ (inclRightMatrix ι κ).transpose * intMatrixCast ℚ (inclRightMatrix ι κ) = 1 := by
    rw [← mulIdentity_45, matrixEqOne_67, matrixEqOne_10]
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ (projLeftMatrix ι κ)) S, ← addZero hs (flat S)]
  exact congrArg (_ + FiniteMassSubmoduleSystem.rank ·) (matrixEqEvalDistinct S)

theorem evalDistinctIdentity_12 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    restrictedKernel s (rationalImage t S) = rationalImage t (restrictedKernel (s * t) S) := by
  refine sIdentity_6 fun z => ?_
  simp only [iffIff, submoduleSystemIffArithmeticAction, subIff_3, specIffTop, mulIdentity_45, arithmeticActionIdentity]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    exact ⟨x, ⟨hx, h0⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h0⟩

section flatInProof_18
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : projLeftMatrix ι κ' * p = projLeftMatrix ι κ) (h₂ : p * inclRightMatrix ι κ = inclRightMatrix ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem elimIdentity_62 : firstProjection (rationalImage p S) = firstProjection S := by
  rw [firstProjection, ← rationalImage, mulIdentity_204, h₁]

include h₂

theorem flatEqEvalDistinct : flat (rationalImage p S) = rationalImage q (flat S) := by
  apply tIdentity_21 (ι := ι)
  rw [← matrixEqEvalDistinct, evalDistinctIdentity_12, h₁, matrixEqEvalDistinct, mulIdentity_204, mulIdentity_204, h₂]

theorem evalDistinctEqFlat :
    FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank (rationalImage p S) = FiniteMassSubmoduleSystem.rank (flat S) - FiniteMassSubmoduleSystem.rank (rationalImage q (flat S)) := by
  rw [elimIdentity_55 S, elimIdentity_55 (rationalImage p S), elimIdentity_62 h₁, flatEqEvalDistinct h₁ h₂]
  ring

theorem matrixBound_196 (ℓ : Nat.Primes) :
    A.localImageDefectENNReal ℓ (projLeftMatrix ι κ) S + A.localImageDefectENNReal ℓ q (flat S) ≤ A.localImageDefectENNReal ℓ (projLeftMatrix ι κ') (rationalImage p S) + A.localImageDefectENNReal ℓ p S := by
  classical
  rw [← relEqEvalDistinct, h₁, matrixEqEvalDistinct, matrixEqEvalDistinct, flatEqEvalDistinct h₁ h₂, grpOverIdentity_3 ℓ matrixEqOne_67,
    grpOverIdentity_3 ℓ matrixEqOne_67, hIdentity, h₂, ← hIdentity]
  exact add_le_add_right (relBound_54 _ matrixEqOne_67 _ _) _

theorem primesENNRealBound_2 :
    A.globalImageDefectENNReal (projLeftMatrix ι κ) S + A.globalImageDefectENNReal q (flat S) ≤ A.globalImageDefectENNReal (projLeftMatrix ι κ') (rationalImage p S) + A.globalImageDefectENNReal p S :=
  primesBound (matrixBound_196 h₁ h₂ S)

end flatInProof_18

def toFunElim_4 (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem matrixIdentity_520 (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    projLeftMatrix ι κ' * matrixInProof_280 (toFunElim_4 ι e) (Sum.elim 0 v) = projLeftMatrix ι κ := by
  classical
  ext i j
  rcases j with i' | k
  · simp [Matrix.mul_apply, projLeftMatrix, matrixInProof_280, toFunElim_4, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, projLeftMatrix, matrixInProof_280, toFunElim_4]

theorem elimEqMatrix_5 (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    matrixInProof_280 (toFunElim_4 ι e) (Sum.elim 0 v) * inclRightMatrix ι κ = inclRightMatrix ι κ' * matrixInProof_280 e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | k' <;> cases o <;> simp [Matrix.mul_apply, inclRightMatrix, matrixInProof_280, toFunElim_4]

theorem primesENNRealLeX {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.SubNilIsEmptyNilCases κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S) (h : A.SubNilIsEmptyNilCases ι (firstProjection S) a c X y) :
    ∃ X'', X' + A.globalImageDefectENNReal (projLeftMatrix ι κ) S + X ≤ X'' ∧
      A.SubNilIsEmptyNilCases (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  classical
  induction h' with
  | nil κ T a' c' =>
    have ht : projLeftMatrix ι κ = reindexMatrix ℤ (Equiv.sumEmpty ι κ).symm.symm := by
      ext i j
      rcases j with i' | k
      · by_cases hi : i' = i <;> simp [projLeftMatrix, reindexMatrix, hi]
      · exact isEmptyElim k
    obtain ⟨h0, hrunImpl⟩ := matrixMulApplyGt (Equiv.sumEmpty ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert hrunImpl using 1
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · exact add_zero y
  | @step κ κ' _ _ e v T a' c' X' y' hvImpl _ ih =>
    subst hT
    have h₁ := matrixIdentity_520 (ι := ι) e v
    have h₂ := elimEqMatrix_5 (ι := ι) e v
    obtain ⟨X₁, hX, hrunImpl⟩ := ih (rationalImage (matrixInProof_280 (toFunElim_4 ι e) (Sum.elim 0 v)) S) (flatEqEvalDistinct h₁ h₂ S).symm
      (by rwa [elimIdentity_62 h₁])
    have hstepImpl := SubNilIsEmptyNilCases.step (toFunElim_4 ι e) (Sum.elim 0 v) S (Sum.elim a a') (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · exact hvImpl k hj)
      (by convert hrunImpl using 1 <;> funext j <;> cases j <;> rfl)
    refine ⟨A.globalImageDefectENNReal (matrixInProof_280 (toFunElim_4 ι e) (Sum.elim 0 v)) S + X₁, ?_, ?_⟩
    · calc A.globalImageDefectENNReal (matrixInProof_280 e v) (flat S) + X' + A.globalImageDefectENNReal (projLeftMatrix ι κ) S + X
          = A.globalImageDefectENNReal (projLeftMatrix ι κ) S + A.globalImageDefectENNReal (matrixInProof_280 e v) (flat S) + (X' + X) := by ring
        _ ≤ _ := add_le_add_left (primesENNRealBound_2 h₁ h₂ S) _
        _ = A.globalImageDefectENNReal (matrixInProof_280 (toFunElim_4 ι e) (Sum.elim 0 v)) S +
            (X' + A.globalImageDefectENNReal (projLeftMatrix ι κ') (rationalImage (matrixInProof_280 (toFunElim_4 ι e) (Sum.elim 0 v)) S) + X) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [evalDistinctEqFlat h₁ h₂] at hstepImpl
      convert hstepImpl using 1
      simp only [toFunElim_4, Equiv.coe_fn_mk, Option.elim_none, Sum.elim_inr]
      ring

end NestShrinkNestData
end ArithmeticProofFramework

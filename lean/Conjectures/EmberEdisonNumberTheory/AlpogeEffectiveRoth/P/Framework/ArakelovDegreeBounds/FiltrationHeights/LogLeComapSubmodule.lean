module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem matrixIdentity_150 : intMatrixCast ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (intMatrixCast ℚ r) 1 := by
  ext k (i | i)
  · rfl
  · change ((1 : Matrix κ κ ℤ) k i : ℚ) = (1 : Matrix κ κ ℚ) k i
    by_cases h : k = i <;> simp [Matrix.one_apply, h]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem fromColsIdentity_4 : intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext k (i | i)
  · change ((1 : Matrix ι ι ℤ) k i : ℚ) = (1 : Matrix ι ι ℚ) k i
    by_cases h : k = i <;> simp [Matrix.one_apply, h]
  · simp

theorem evalDistinctEqComapSubmodule (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    rationalImage (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (restrictedKernel (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S)) =
            Γ ⊓ S.comap (intMatrixCast ℚ r) ∧
      restrictedKernel (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (restrictedKernel (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S)) = ⊥ := by
  have hIff_2 : ∀ {x}, x ∈ (restrictedKernel (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S)).1 ↔
      ((fun i => x (.inl i)) ∈ Γ.1 ∧ (fun k => x (.inr k)) ∈ S.1) ∧
        arithmeticAction A.M.W (intMatrixCast ℚ r) (fun i => x (.inl i)) = -fun k => x (.inr k) := by
    intro x
    simp only [restrictedKernel, matrixIdentity_150, iffIff, directSumSubmodulesIffInl, submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_6, arithmeticActionEqEval,
      eq_neg_iff_add_eq_zero]
  have fst : ∀ x, arithmeticAction A.M.W (intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))) x = fun i => x (.inl i) :=
    fun x => by rw [fromColsIdentity_4, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero]
  refine ⟨aEqB fun y => ⟨?_, fun hy => ?_⟩, le_bot_iff.1 fun x hx => subIff_3.2 ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨h₁, h₂⟩, e⟩ := hIff_2.1 hx
    rw [fst]
    exact ⟨h₁, submoduleSystemIffArithmeticAction.2 (e ▸ S.1.neg_mem h₂)⟩
  · exact ⟨Sum.elim y (-arithmeticAction A.M.W (intMatrixCast ℚ r) y), hIff_2.2 ⟨⟨hy.1, S.1.neg_mem hy.2⟩, (neg_neg _).symm⟩, fst _⟩
  · have h₁ : (fun i => x (.inl i)) = 0 := fst x ▸ subIff_3.1 (submoduleSystemIffArithmeticAction.1 hx.2)
    have h₂ := (hIff_2.1 hx.1).2
    rw [h₁, LinearMap.map_zero, zero_eq_neg] at h₂
    funext k
    cases k
    exacts [congrFun h₁ _, congrFun h₂ _]

theorem evalDistinctEqTop_2 (h : FiniteMassSubmoduleSystem.rank Γ + FiniteMassSubmoduleSystem.rank S = FiniteMassSubmoduleSystem.rank (Γ ⊓ S.comap (intMatrixCast ℚ r)) + Fintype.card κ) :
    rationalImage (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S) = ⊤ := by
  have h₁ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ (fromCols r (1 : Matrix κ κ ℤ))) (directSumSubspace Γ S)
  have h₂ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (restrictedKernel (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S))
  have e₁ := congrArg FiniteMassSubmoduleSystem.rank (evalDistinctEqComapSubmodule r Γ S).1
  have e₂ := congrArg FiniteMassSubmoduleSystem.rank (evalDistinctEqComapSubmodule r Γ S).2
  rw [FiniteMassSubmoduleSystem.rank_bot] at e₂
  rw [FiniteMassSubmoduleSystem.rank_directSum] at h₁
  refine FiniteMassSubmoduleSystem.aEqB_4 le_top ?_
  rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass]
  linarith

theorem logLeComapSubmodule_2 (ν : CharZeroInjectiveCondition A) (hΓ : A.IsStepGenerated Γ) (hS : A.IsStepGenerated S)
    (top : rationalImage (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S) = ⊤) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.degSupp ν Γ + d.degSupp ν S + ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S) +
        FiniteMassSubmoduleSystem.rank S * Real.log q - d.rationalMapDegreeDefect (directSumSubspace Γ S) (fromCols (intMatrixCast ℚ r) (q • 1)) -
        lamBinEntropy (Fintype.card ι + Fintype.card κ) ≤ d.degSupp ν (Γ ⊓ S.comap (intMatrixCast ℚ r)) := by
  have hsum := submoduleSystemDirectSumSubmodules hΓ hS
  have hK := subSubmoduleSystem (fromCols r (1 : Matrix κ κ ℤ)) hsum
  have h₁ := d.evalDistinctLeIntegralIdentity ν (fromCols r (1 : Matrix κ κ ℤ)) hsum s hs
  have h₂ := d.evalDistinctLeIntegralIdentity ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have scale := d.matrixIdentity_171 hΓ hS (intMatrixCast ℚ r) (1 : Matrix κ κ ℚ) hq.ne'
  have cut := d.matrixLeCard (submoduleSystemInf hsum (comapSubmoduleSub (fromCols (intMatrixCast ℚ r) (q • (1 : Matrix κ κ ℚ))) subInProof_21))
  rw [top, d.subEqZero_11, d.addIdentity_140 ν hΓ hS, ← d.integralIdentityIdentity_4 hsum, matrixIdentity_150] at h₁
  rw [(evalDistinctEqComapSubmodule r Γ S).1, (evalDistinctEqComapSubmodule r Γ S).2, d.subEqZero_9, Finset.sum_empty, ← d.integralIdentityIdentity_4 hK, fromColsIdentity_4] at h₂
  rw [SubmoduleSystem.Sub.matrixEqS, abs_of_pos (Rat.cast_pos.2 hq), ← matrixIdentity_150] at scale
  rw [← matrixIdentity_150] at h₁
  linarith

end FromColsSubTheory
end ArithmeticProofFramework

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace RedDisjointEmptyLeftTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def evalDistinctElim {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem oneApplyEq (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : intMatrixCast R (evalDistinctElim t) = evalDistinctElim (intMatrixCast R t) := by
  ext k (i | j)
  · simp [evalDistinctElim]
  · by_cases h : k = j <;> simp [evalDistinctElim, Matrix.one_apply, h]

section Graph
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev evalDistinctEqComapSubmodule : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).directSum Λ ⊓ comap (evalDistinctElim t) ⊥

omit [DecidableEq ι] in
theorem comapSubmoduleIffInr {x : ι ⊕ κ → M.W} : x ∈ (evalDistinctEqComapSubmodule t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ arithmeticAction M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [iffIff, directSumSubmodulesIffInl, xMemSub, true_and, submoduleSystemIffArithmeticAction, subIff_3, evalDistinctElim, arithmeticActionIdentity_6, arithmeticActionIdentity_11, arithmeticActionEqEval,
    add_neg_eq_zero]

theorem fromColsEqComapSubmodule : (evalDistinctEqComapSubmodule t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.comap t := by
  refine aEqB fun y => ?_
  simp only [specIffTop, comapSubmoduleIffInr, submoduleSystemIffArithmeticAction, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero]
  constructor
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact e ▸ hx
  · exact fun hy => ⟨Sum.elim y (arithmeticAction M.W t y), ⟨hy, rfl⟩, rfl⟩

theorem comapSubmoduleEqBot_8 : evalDistinctEqComapSubmodule t Λ ⊓ comap (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine le_bot_iff.1 fun x hx => subIff_3.2 ?_
  obtain ⟨hx, h₀⟩ := iffIff.1 hx
  rw [submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero] at h₀
  have h₁ := ((comapSubmoduleIffInr t Λ).1 hx).2
  rw [h₀, map_zero] at h₁
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr k => exact (congrFun h₁ k).symm

theorem selIdentityLeRfl : FiniteMassSubmoduleSystem.rank (evalDistinctEqComapSubmodule t Λ) = FiniteMassSubmoduleSystem.rank (M := M) (Λ.comap t) := by
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), fromColsEqComapSubmodule, comapSubmoduleEqBot_8, FiniteMassSubmoduleSystem.rank_bot, add_zero]

omit [DecidableEq ι] in
theorem subEqTop_14 (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).directSum Λ).map (evalDistinctElim t) = ⊤ := by
  rw [evalDistinctElim, directSumSubmodulesIdentity, h, top_sup_eq]
end Graph

variable {A : ArithmeticGaussianGeometry} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem topEqMatrix_4 (Λ : A.M.Sub κ) : restrictedKernel (evalDistinctElim t) (directSumSubspace ⊤ Λ) = evalDistinctEqComapSubmodule (intMatrixCast ℚ t) Λ := by
  rw [restrictedKernel, oneApplyEq]

theorem resRed_4 (d : ArakelovDegree A) (hΛ : A.IsStepGenerated Λ) (P : Nat.Primes) :
    FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((A.red P Λ).comap (intMatrixCast _ t)) - FiniteMassSubmoduleSystem.rank (M := A.M) (Λ.comap (intMatrixCast ℚ t)) ≤
      A.localImageDefect P (evalDistinctElim t) (directSumSubspace ⊤ Λ) := by
  obtain ⟨hle, hrel⟩ := A.map_red_le_and_rel_le P (evalDistinctElim t) (directSumSubspace ⊤ Λ)
  have image := ENNReal.toReal_mono (matrixDistinct P (d.summable (evalDistinctElim t) _ (submoduleSystemDirectSumSubmodules subInProof_24 hΛ))) hrel
  have below := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ (evalDistinctElim t)) (directSumSubspace (⊤ : A.M.Sub ι) Λ)
  have above := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast (AlgebraicClosureZMod P) (evalDistinctElim t)) (A.red P (directSumSubspace (⊤ : A.M.Sub ι) Λ))
  rw [FiniteMassSubmoduleSystem.relEqSub hle, A.rank_red, ← toRealIdentity] at image
  rw [A.rank_red] at above
  rw [← selIdentityLeRfl, ← selIdentityLeRfl, evalDistinctEqComapSubmodule, evalDistinctEqComapSubmodule, ← oneApplyEq, ← oneApplyEq, ← redEqTop P, ← A.red_directSum]
  linarith

variable (d : ArakelovDegree A) (ν : CharZeroInjectiveCondition A)

theorem topLeComapSubmodule (hΛ : A.IsStepGenerated Λ) : d.degSupp ν (restrictedKernel (evalDistinctElim t) (directSumSubspace ⊤ Λ)) ≤
    d.degSupp ν (Λ.comap (intMatrixCast ℚ t) : A.M.Sub ι) + lamBinEntropy (Fintype.card ι + Fintype.card κ) := by
  have hK := subSubmoduleSystem (evalDistinctElim t) (submoduleSystemDirectSumSubmodules subInProof_24 hΛ)
  have cast : intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
    ext i (j | j)
    · by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · simp
  have integralIdentity := d.evalDistinctLeIntegralIdentity ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have cut := d.matrixLeCard hK
  rw [← cast, d.integralIdentityIdentity_4 hK] at cut
  rw [topEqMatrix_4] at integralIdentity cut ⊢
  rw [restrictedKernel, rationalImage, cast, comapSubmoduleEqBot_8, fromColsEqComapSubmodule, d.subEqZero_9, Finset.sum_empty] at integralIdentity
  linarith

def powLeAdd (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * lamBinEntropy (m + 2 * n)

theorem evalDistinctLeComapSubmodule (hΛ : A.IsStepGenerated Λ) {N : ℝ} (hN : 1 ≤ N) (ht : StepLogCondition_2 (intMatrixCast ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.degSupp ν Λ - d.degSupp ν (rationalImage (evalDistinctElim t) (directSumSubspace ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ (evalDistinctElim t) (directSumSubspace ⊤ Λ) -
      powLeAdd (Fintype.card ι) (Fintype.card κ) N ≤ d.degSupp ν (Λ.comap (intMatrixCast ℚ t) : A.M.Sub ι) := by
  have hS : A.IsStepGenerated (directSumSubspace (⊤ : A.M.Sub ι) Λ) := submoduleSystemDirectSumSubmodules subInProof_24 hΛ
  have norm : StepLogCondition_2 (intMatrixCast ℚ (evalDistinctElim t)) N := by
    rintro k (i | j)
    · simpa [evalDistinctElim] using ht k i
    · by_cases h : k = j
      · simpa [evalDistinctElim, h] using hN
      · simpa [evalDistinctElim, h] using zero_le_one.trans hN
  have integralIdentity := d.evalDistinctLeIntegralIdentity ν (evalDistinctElim t) hS s hs
  have law := d.logCardLe hS (zero_lt_one.trans_le hN) norm
  have cut := topLeComapSubmodule t d ν hΛ
  have rank : FiniteMassSubmoduleSystem.rank (rationalImage (evalDistinctElim t) (directSumSubspace ⊤ Λ)) ≤ Fintype.card κ :=
    (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top).trans_eq (by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  have mono : lamBinEntropy (Fintype.card ι + Fintype.card κ) ≤ lamBinEntropy (Fintype.card ι + 2 * Fintype.card κ) := monotoneInProof_4 (by omega)
  rw [d.integralIdentityIdentity_4 hS, Fintype.card_sum, add_assoc, ← two_mul] at law
  rw [d.addIdentity_140 ν subInProof_24 hΛ, d.subEqZero_11, zero_add] at integralIdentity
  rw [powLeAdd]
  linarith

end RedDisjointEmptyLeftTheory
end ArithmeticProofFramework

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.EvalDistinctElim
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Bound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
open AnalyticOnNhdBallMapsToKroneckerData
variable (A : ArithmeticGaussianGeometry) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def SubElimCondition_2 (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.stepSubspaces) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.SubNilIsEmptyNilCases (ι ⊕ μ) (directSumSubspace S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.binEntropyInProof U a₀ ≤ y' ∧
        A.SubNilIsEmptyNilCases (Fin n ⊕ μ) (directSumSubspace (BinaryForms.piSubspace U) S') (Sum.elim a₀ a') 0 X' y'

def SubSupportMonomialCondition (S : A.M.Sub ι) (α s : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ), (∀ j, U j ∈ A.stepSubspaces) ∧
    A.SubNilIsEmptyNilCases (ι ⊕ Fin n) (directSumSubspace S (BinaryForms.piSubspace U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.binEntropyInProof U a)

variable {A}
private theorem iffHcEquivFin {S : A.M.Sub ι} {B : ℝ} : A.SubElimCondition_2 S B ↔ A.SubElimCondition S B := by
  constructor
  · rintro ⟨n, U, a, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc'⟩
  · rintro ⟨ν, _, U, a, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a ∘ e.symm, fun j => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ :=
      (h S' a').trans (AbsoluteValueCastCondition.left (b := a ∘ e.symm) e (sIdentityEq_2 e U) fun i => by simp) X y hc
    exact ⟨X', y', hX, by rw [sumCompBinEntropyEq]; linarith, hc'⟩

private theorem equivFinHc {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.stepSubspaces) (hc : A.SubNilIsEmptyNilCases (ι ⊕ μ) (directSumSubspace S (BinaryForms.piSubspace U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.binEntropyInProof U a) : A.SubSupportMonomialCondition S α s := by
  let e := Fintype.equivFin μ
  obtain ⟨X', y', hX, hy, hc'⟩ := AbsoluteValueCastCondition.right (b := a ∘ e.symm) e (sIdentityEq_2 e U) (fun i => by simp) X y hc
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X', y', fun j => hU _, hc', or_iff_not_imp_left.2 fun hX' => ?_⟩
  have := hs (ne_top_of_le_ne_top hX' hX)
  have := ENNReal.toReal_mono hX' hX
  rw [sumCompBinEntropyEq]
  linarith

theorem existsImpSub {S : A.M.Sub ι} (h : A.IsStepGenerated S) : ∃ B, A.SubElimCondition_2 S B :=
  (existsPolynomialIdentityEvalDistinct h).imp fun _ => iffHcEquivFin.2
theorem SubElimCondition_2.le {S : A.M.Sub ι} {B : ℝ} (h : A.SubElimCondition_2 S B) (n : ℕ) {s : ℝ}
    (hs : A.SubSupportMonomialCondition (existsMatrixDiagonal n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, V, c, X, y, hV, hc, hs⟩ := hs
  obtain ⟨hX, hle⟩ := ((iffHcEquivFin.1 h).existsMatrixDiagonal n).bound hV hc
  exact (hs.resolve_left hX).trans hle
theorem summableFinrankNe (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.globalImageDefectENNReal t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := existsPolynomialIdentityEvalDistinct (subInProof_16 (intMatrixCast ℚ (Matrix.fromRows t (1 : Matrix ι ι ℤ))) h)
  exact ne_top_of_le_ne_top hB.primesENNRealDistinct (primesENNRealBound t S)

variable {α s s' : ℝ}
theorem SubSupportMonomialCondition.mono {S : A.M.Sub ι} (h : A.SubSupportMonomialCondition S α s) (hs : s' ≤ s) : A.SubSupportMonomialCondition S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, hX⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, hX.imp id fun h => hs.trans h⟩
theorem SubSupportMonomialCondition.cardLeFactorial {S : A.M.Sub ι} (h : A.SubSupportMonomialCondition S α s) (e : ι ≃ κ) : A.SubSupportMonomialCondition (reindexSubspace e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  refine ⟨n, U, a, X, y, hU, hc.reindexImpl (e.sumCongr (Equiv.refl _)) ?_ (by rintro (i | i) <;> rfl), hs⟩
  rw [sumCongrIdentity, equivEqS]
theorem SubSupportMonomialCondition.mulGt_3 (S : A.M.Sub ι) (α : ℝ) : A.SubSupportMonomialCondition S α (α * FiniteMassSubmoduleSystem.rank S) := by
  obtain ⟨X, hc⟩ := SubNilIsEmptyNilCases.mulGt_3 S α
  refine equivFinHc (μ := Empty) (U := isEmptyElim) (a := 0) isEmptyElim (hc.reindexImpl (Equiv.sumEmpty ι Empty).symm
    (sIdentity_14 equivEqS_2) fun _ => rfl) fun _ => ?_
  rw [binEntropyEqZero, sub_zero]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg
theorem SubSupportMonomialCondition.primesENNRealLeX {S : A.M.Sub (ι ⊕ κ)} (h' : A.SubSupportMonomialCondition (flat S) α s') (h : A.SubSupportMonomialCondition (firstProjection S) α s) :
    A.SubSupportMonomialCondition S α (s + s' + (A.globalImageDefectENNReal (projLeftMatrix ι κ) S).toReal) := by
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X'', hX, hcImpl⟩ := hc'.addLeX hc
  have hα : Sum.elim (fun _ : ι => α) (fun _ : κ => α) = fun _ => α := Sum.elim_const_const α
  rw [← elimIdentity_5, hα] at hcImpl
  refine equivFinHc (Sum.forall.2 ⟨hU, hU'⟩) hcImpl fun hfin => ?_
  obtain ⟨h₁, hFDivisibility⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨hENNRealAddNeTop, hτ⟩ := ENNReal.add_ne_top.1 h₁
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h₁ hFDivisibility, ENNReal.toReal_add hENNRealAddNeTop hτ] at hle
  have := hs.resolve_left hFDivisibility
  have := hs'.resolve_left hENNRealAddNeTop
  rw [elimEqAdd_2]
  linarith
theorem SubSupportMonomialCondition.evalDistinctElim {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {β : ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β) (h : A.SubSupportMonomialCondition (rationalImage g S) β s) :
    A.SubSupportMonomialCondition S α (s + (A.globalImageDefectENNReal g S).toReal - logRowSupportCost g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hc.evalDistinctElim (a := fun _ => α) hg hab
  have hcImpl := hc'.reindexImpl (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => β) a)) _ equivIdentity_6
    (by rintro ((i | i) | i) <;> rfl)
  rw [← subEqBot_6, ← elimIdentity_5] at hcImpl
  refine equivFinHc (Sum.forall.2 ⟨fun _ => A.subMembership_3, hU⟩) hcImpl fun hfin => ?_
  obtain ⟨hFDivisibility, hτ⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add hFDivisibility hτ] at hle
  have := hs.resolve_left hFDivisibility
  rw [elimEqAdd_2, binEntropyEqZero_2]
  linarith
theorem SubSupportMonomialCondition.indepFunGt {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.stepSubspaces)
    (h : A.SubSupportMonomialCondition (directSumSubspace S (BinaryForms.piSubspace U)) α s) : A.SubSupportMonomialCondition S α (s - A.binEntropyInProof U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  have hc' := hc.reindexImpl (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => α) a)) _ equivIdentity_6
    (by rintro ((i | i) | i) <;> rfl)
  rw [← elimIdentity_5] at hc'
  refine equivFinHc (Sum.forall.2 ⟨hU, hV⟩) hc' fun hfin => ?_
  have := hs.resolve_left hfin
  rw [elimEqAdd_2]
  linarith

end ArithmeticGaussianGeometry
end ArithmeticProofFramework

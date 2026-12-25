module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Count
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ToFunElim2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Matrix2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem SubNilIsEmptyNilCases.primesENNRealLeX {S : A.M.Sub (ι ⊕ κ)} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ} {X X' y y'}
    (h' : A.SubNilIsEmptyNilCases κ (flat S) a' c' X' y') (h : A.SubNilIsEmptyNilCases ι (firstProjection S) a c X y) :
    ∃ X'', X' + A.globalImageDefectENNReal (projLeftMatrix ι κ) S + X ≤ X'' ∧
      A.SubNilIsEmptyNilCases (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := NestShrinkNestData.primesENNRealLeX h' S rfl h

theorem SubNilIsEmptyNilCases.mulGt_3 (S : A.M.Sub ι) (α : ℝ) : ∃ X, A.SubNilIsEmptyNilCases ι S (fun _ => α) 0 X (α * FiniteMassSubmoduleSystem.rank S) :=
  NestShrinkNestData.mulGt_3 α _ ι rfl S

theorem SubNilIsEmptyNilCases.evalDistinctElim {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.SubNilIsEmptyNilCases (κ ⊕ μ) (directSumSubspace (rationalImage g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.globalImageDefectENNReal g S ≤ X' ∧ y - logRowSupportCost g ≤ y' ∧
      A.SubNilIsEmptyNilCases ((ι ⊕ κ) ⊕ μ) (directSumSubspace (directSumSubspace S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := NestShrinkNestData.evalDistinctElim hg hab h

end ArithmeticGaussianGeometry
end ArithmeticProofFramework

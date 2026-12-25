module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.MvPolynomialEqZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.StabKeep

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open ArithmeticProofFramework.ResidueGeometry

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ}

namespace MatrixMvPolynomialMatrixZeroLocus
variable (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) {E : Set (subringInProof B)}

theorem mulIdentity_393 (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.subLeS.2.1 E E hE hE, Set.inter_self]

theorem cellIdentity_16 (hE : MeasurableSet E) : integrableGtNorm (X.e E) = X.C.cell E := X.subLeS.2.2.2.1 E hE

theorem subEqCell (hE : MeasurableSet E) : integrableGtNorm (1 - X.e E) = X.C.cell Eᶜ := by
  rw [← X.subLeS.1, ← Set.union_compl_self E, X.subLeS.2.2.1 E _ hE hE.compl disjoint_compl_right,
    add_sub_cancel_left, X.cellIdentity_16 hE.compl]

theorem commuteInProof_16 (hE : MeasurableSet E) {φ : mvPolynomialMatrix Ω} (h : Stab φ (X.C.cell E)) (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  commuteInProof_8 (X.mulIdentity_393 hE) (X.cellIdentity_16 hE ▸ h) (X.subEqCell hE ▸ h')

theorem indicatorIdentity_25 (hE : MeasurableSet E) : X.e E = addIdentity_57 X.C (E.indicator 1) := by
  have hIndicatorEqCell : ∀ F : Set (subringInProof B), MeasurableSet F → integrableGtNorm (addIdentity_57 X.C (F.indicator 1)) = X.C.cell F := fun F hF => by
    rw [cellIdentity_8 (.indicatorInProof hF)]
    exact congrArg _ (Set.ext fun ω => by simp)
  have compl : 1 - addIdentity_57 X.C (E.indicator 1) = addIdentity_57 X.C (Eᶜ.indicator 1) := by
    rw [sub_eq_iff_eq_add, ← addIdentity_89 (.indicatorInProof hE.compl) (.indicatorInProof hE), Set.indicator_compl_add_self, addIdentityEqOne]
  refine SubmoduleSystem.eIdentity_7 (X.mulIdentity_393 hE) ?_ ((X.cellIdentity_16 hE).trans (hIndicatorEqCell E hE).symm) ?_
  · rw [← addIdentityIdentity (.indicatorInProof hE) (.indicatorInProof hE), ← Set.inter_indicator_one, Set.inter_self]
  · rw [compl]
    exact (X.subEqCell hE).trans (hIndicatorEqCell _ hE.compl).symm

theorem prodIdentity_57 {σ : Type} {F : σ → Set (subringInProof B)} (hF : ∀ β, MeasurableSet (F β)) (l : List σ) :
    X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.subLeS.1
  | cons β l ih =>
    have measurableGtENNReal : MeasurableSet {ω | ∀ β ∈ l, ω ∈ F β} := by
      convert MeasurableSet.biInter (List.finite_toSet l).countable fun β _ => hF β using 1
      ext ω
      simp
    rw [List.map_cons, List.prod_cons, ← ih, ← X.subLeS.2.1 _ _ (hF β) measurableGtENNReal]
    exact congrArg _ (Set.ext fun ω => by simp)

theorem funPropMemGt (β : B) : SubMeasurableMemCellData X.C fun ω => (ω β).1 where
  measurableGtENNReal := by fun_prop
  mem := by
    rw [X.law, existsCastSubmatrix]
    exact (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_fst.comp (measurePreserving_eval _ β))

theorem maxIdentity_11 {N : B → MatrixZModCondition Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (totalDegreeIffEval : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).totalDegreeIffEval.step a) (D : ℕ) (k : B → ℤ) :
    X.e (maxIdentity (p := p) D k) = univToList fun β => (N β).degreeOfEqMinpoly p D (k β) := by
  have line : ∀ i, MeasurableSet {a | coeffFinsuppMeasurableId p D a = i} := fun i =>
    (measurable_id.mul_const _).floor (measurableSet_singleton i)
  have measurableGtENNReal : ∀ β, MeasurableSet {ω : subringInProof B | coeffFinsuppMeasurableId p D (ω β).1 = k β} := fun β => (X.funPropMemGt β).measurableGtENNReal (line _)
  have one : ∀ β, (N β).degreeOfEqMinpoly p D (k β) = X.e {ω | coeffFinsuppMeasurableId p D (ω β).1 = k β} := fun β => by
    rw [← nIdentity_8 (X.funPropMemGt β) (up β) (totalDegreeIffEval β), MatrixZModCondition.degreeOfEqMinpoly, comapSubmoduleCellEq _ (.indicatorInProof (line _)), X.indicatorIdentity_25 (measurableGtENNReal β)]
    rfl
  simp only [one]
  rw [univToList, ← X.prodIdentity_57 measurableGtENNReal]
  exact congrArg _ (Set.ext fun ω => by simp [maxIdentity, coeffFinsuppMeasurableId])
end MatrixMvPolynomialMatrixZeroLocus

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry

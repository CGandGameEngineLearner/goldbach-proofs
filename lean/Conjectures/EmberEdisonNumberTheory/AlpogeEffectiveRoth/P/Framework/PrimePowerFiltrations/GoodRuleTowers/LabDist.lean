module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LogMeasureWeights.IntervalIndicatorWeights.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ValuationMvPolynomialCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

namespace LiftingModel
variable [W.IsDense] {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
variable {ϱ realInProof_38 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltrationRule W (j + 1)}
include h hG
theorem Lift.finsuppEqZMod (hq : O.Lift ϱ γ q) (g : stableGLModPow p j) (s) :
    AtTopMatrixCondition G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (lab q (fun E => ϱ • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1)) s) ∧
    O.embed (lab q (fun E => ϱ • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1)) s) =
      O.Z.F γ (onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) s) ⊞₂ ϱ • (O.G' (column g 0) ⊞₂ O.G' (column g 1)) := by
  obtain ⟨mem, grImpl⟩ := OnePointIcoTheory.finsuppSingleEqMatrixIdentity_2 h hG hq g s
  exact ⟨mem, grImpl⟩
theorem Lift.labEqCard (hq : O.Lift ϱ γ q) (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.embed (fibZMod p C (lab q (fun E => ϱ • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (column g 0) ⊞₂ O.G' (column g 1)) ⊞₂
        fibZMod p C (fun v => O.Z.F γ (onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) v)) s :=
  (OnePointIcoTheory.addEqAevalIdentity h hG hq g C s).2.trans (boxMidIdentityEq _ _)
variable {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E₁ E₂)) (C : Finset (OnePoint (ZMod p)))
include hE
theorem Lift.labIdentity (hq : O.Lift ϱ γ q) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Indep (pairVariables E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, IsFixedByStabilizer Z (y v)) (s) :
    fibZMod p C (fun v => lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      fibZMod p C (lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ fibZMod p C y s := by
  obtain ⟨σ, e₁, e₂, I, hI, off⟩ := OnePointIcoTheory.locEqSubmoduleZMod_2 hE hZImpl
  have move := OnePointIcoTheory.labIdentity_5 hq.isCenteredEquivariant.eqv (OnePointIcoTheory.liftGtAdd O h hG ϱ).isCenteredEquivariant.eqv hE σ
  refine MulAction.injective σ ?_
  simp only [isometrySmulLipschitzWithEq, actSubmoduleGt, move, e₁, e₂]
  exact OnePointIcoTheory.split h hG hq C (fun v hvImpl => ⟨I, ((hy v hvImpl).smul σ).renamingZIdentity hI, off⟩) s
theorem Lift.spanUnivGeMatrixCondition (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    IsAsymptotic (spanUniv_4 W (j + 1) ![E₁, E₂]) (fibZMod p C (lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • onePointZMod_13 D η l j E₁ E₂ ⊞₂ indicatorIdentityZMod D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, IsPolarToInvariants (fibZMod p C (lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ t • spanUniv_4 W (j + 1) ![E₁, E₂]) := by
  obtain ⟨σ, e₁, e₂⟩ := OnePointIcoTheory.algebraicNumbersEqConj hE
  have hy := OnePointIcoTheory.liftGtAdd O h hG ϱ
  refine (spanUnivGeMatrixCondition_2 h hq.isBoundedWeight hq.isCenteredEquivariant.eqv hy.isCenteredEquivariant.eqv hq.isAsymptotic_digitFiltration hy.isAsymptotic_digitFiltration hE C s).2 (le_of_eq ?_) h3 hs
  rw [← OnePointIcoTheory.distSmulEqvEq σ, actSubmoduleGt]
  simp only [OnePointIcoTheory.labIdentity_5 hq.isCenteredEquivariant.eqv hy.isCenteredEquivariant.eqv hE σ, e₁, e₂]
  rw [OnePointIcoTheory.powEqCard h hG hq, (powEqIntegral_2 C).choose_spec.2.2 _ O.Z _ _ (OnePointIcoTheory.linearIndependentZMod 1) γ hq.isBoundedWeight, O.castGtNeSec h hG]
theorem Lift.toNNRealLabGe {G' : PrimePowerFiltrationRule W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (hk : 2 * Real.exp (windowMass η) ≤ C.card * α) (s) :
    let ValuationMvPolynomialCondition : ℝ≥0 → PrimePowerFiltrationRule W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • lab (ValuationMvPolynomialCondition α) (G.up (j + 1)) E₁ E₂ v
    radius (fibZMod p C x s) ^ 2 = C.card ^ 2 * radius (x s) ^ 2 - 2 * C.card * α * lo η l * (hiEnd η l - lo η l) +
      (hiEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (fibZMod p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hiEnd η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibZMod p C x s) (lab (ValuationMvPolynomialCondition (α - (C.card : ℝ≥0)⁻¹)) (ValuationMvPolynomialCondition (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * windowMass η) / C.card := by
  intro ValuationMvPolynomialCondition c x
  obtain ⟨σ, e₁, e₂⟩ := OnePointIcoTheory.algebraicNumbersEqConj hE
  have eqv : ∀ α, Eqv (ValuationMvPolynomialCondition α) := fun α g E u => by
    simp only [ValuationMvPolynomialCondition, isometrySmulLipschitzWithEq, smul_comm g, OnePointIcoTheory.eqvInProof_17 h hG g E u, hG'.isCenteredEquivariant.eqv g E u]
  have move : OnePointIcoTheory.onePointZMod_11 (fun E => c • ValuationMvPolynomialCondition α E) (fun E => c • G.up (j + 1) E) 1 = fun v => σ • x v := funext fun v => by
    rw [smul_comm σ, OnePointIcoTheory.labIdentity_5 (eqv α) (OnePointIcoTheory.eqvInProof_17 h hG) hE σ, e₁, e₂]
    exact (boxIdentity _ _ _).symm
  have last : ∀ a b, OnePointIcoTheory.onePointZMod_11 (ValuationMvPolynomialCondition a) (ValuationMvPolynomialCondition b) 1 s = σ • lab (ValuationMvPolynomialCondition a) (ValuationMvPolynomialCondition b) E₁ E₂ s := fun a b => by
    rw [OnePointIcoTheory.labIdentity_5 (eqv a) (eqv b) hE σ, e₁, e₂]
  have powEqDet := OnePointIcoTheory.zeroGe_2 h hG hG' hα 1 C hk s
  dsimp only at powEqDet
  rwa [move, last, ← actSubmoduleGt, OnePointIcoTheory.distSmulEqvEq, OnePointIcoTheory.distSmulEqvEq, ← smul_comm σ, ← smul_comm σ, _root_.dist_smul,
    _root_.dist_smul] at powEqDet
set_option linter.unusedVariables false in
theorem Lift.labDist_2 (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := lab q (fun E => hiEndNNReal η l • G.up (j + 1) E) E₁ E₂
    dist (fibZMod p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(windowMass η) := by
  intro Φ
  obtain ⟨σ, e₁, e₂⟩ := OnePointIcoTheory.algebraicNumbersEqConj hE
  rw [← dist_smul σ, smul_comm σ, actSubmoduleGt]
  simp only [Φ, OnePointIcoTheory.labIdentity_5 hq.isCenteredEquivariant.eqv (OnePointIcoTheory.liftGtAdd O h hG _).isCenteredEquivariant.eqv hE σ, e₁, e₂]
  exact OnePointIcoTheory.distCard h hG hq 1 C s
end LiftingModel

end ArithmeticProofFramework.ResidueGeometry

module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.DepExpand
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.EvalEqZero

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem exists_liftImpl {c : ℕ → ℕ} (hc : WittVectorRangeCoeffToZModData p c) {K : Type} [Field K] [CharP K p] [Infinite K] {E : Type} [Ring E]
    [Algebra K E] (D : ℕ) {t : ProjectiveVarietiesCondition (elimInrDep dep) →₀ E} (ht : SubmoduleFinrankBoundCondition p K t)
    (hCutEqMin : ∀ I (β : elimInr dep), p ^ (D + β.1.2 + 1) ≤ mapDomainEqDegree p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (depInProof_23 p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, hvalImpl⟩ := ht.injectiveIdentity_3
  obtain ⟨n, M, h, hM, hval'⟩ := ProdEqOneDepTheory.rangeIdentity hc ht hCutEqMin hf hT hcoeff hvalImpl
  obtain ⟨M', ν, g⟩ := h.existsSubalgebraCarrier hc
  exact ⟨_, _, ProdEqOneDepTheory.liftGt_3 hc h g hM hval'⟩

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

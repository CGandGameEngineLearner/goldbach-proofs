module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.ENNRealLeRel

@[expose] public section

open scoped ENNReal

noncomputable section

namespace ArithmeticProofFramework.AddNeTopToRealLeAddTheory
open RealValuedLattice

variable {A : ArithmeticGaussianGeometry} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev relGrpOver_5 (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.realize ℓ U) ((A.pl ℓ).T.subInProof φ (A.realize ℓ U'))).toReal

private theorem appIdentity_4 (U : A.M.Sub ι) : (A.pl ℓ).T.IsPure (A.realize ℓ U) := (A.isPure_and_localRank_eq_rank ℓ U).1

private theorem relDistinct_24 (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) :
    (A.pl ℓ).T.rel (A.realize ℓ U) ((A.pl ℓ).T.subInProof φ (A.realize ℓ U')) ≠ ∞ :=
  relDistinct_4 (appIdentity_4 ℓ U).2.1 hφ _

private theorem relDistinct_26 (d : ArakelovDegree A) (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') :
    (A.pl ℓ).T.rel (A.realize ℓ (U ⊔ U')) (A.realize ℓ U ⊔ A.realize ℓ U') ≠ ∞ := by
  classical
  rw [← ArithmeticGaussianGeometry.matrixEqRel]
  exact ArithmeticGaussianGeometry.matrixDistinct ℓ (d.summable _ _ (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules h h'))

theorem summableGtLog_3 (d : ArakelovDegree A) (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localJoinDefect ℓ U U' := by
  classical
  simp only [ArithmeticGaussianGeometry.matrixIdentity_86]
  exact ArithmeticGaussianGeometry.summableGtLog (d.summable _ _ (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules h h'))

theorem relBound_20 (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) : relGrpOver_5 ℓ φ U U' ≤ φ * rel U U' := by
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (FiniteMassSubmoduleSystem.relDistinct U U'))
    ((A.grpOverPrimes_2 ℓ).relLeENNReal_2 U U' hφ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ, FiniteMassSubmoduleSystem.relIdentity_4] at le

theorem addBound_55 (hφ : 0 ≤ φ) (U U' hGt_10 : A.M.Sub ι) :
    relGrpOver_5 ℓ φ U hGt_10 ≤ relGrpOver_5 ℓ φ U U' + relGrpOver_5 ℓ φ U' hGt_10 :=
  ENNReal.toReal_le_add (relBound_47 φ _ _ _) (relDistinct_24 ℓ hφ U U') (relDistinct_24 ℓ hφ U' hGt_10)

private theorem toRealBound_3 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem addBound_76 (d : ArakelovDegree A) (hφ : 0 ≤ φ) (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') (V : A.M.Sub ι) :
    relGrpOver_5 ℓ φ (U ⊔ U') V ≤ relGrpOver_5 ℓ φ U V + relGrpOver_5 ℓ φ U' V + A.localJoinDefect ℓ U U' :=
  toRealBound_3 (relBound_23 _ _ _ _) (relDistinct_24 ℓ hφ U V) (relDistinct_24 ℓ hφ U' V) (relDistinct_26 ℓ d h h')

theorem addBound_75 (d : ArakelovDegree A) (hφ : 0 ≤ φ) (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') (V : A.M.Sub ι) :
    relGrpOver_5 ℓ φ V (U ⊓ U') ≤ relGrpOver_5 ℓ φ V U + relGrpOver_5 ℓ φ V U' + A.localJoinDefect ℓ U U' := by
  refine toRealBound_3 ?_ (relDistinct_24 ℓ hφ V U) (relDistinct_24 ℓ hφ V U') (relDistinct_26 ℓ d h h')
  rw [ArithmeticGaussianGeometry.comapMatrixEq]
  refine relBound_36 (appIdentity_4 ℓ U) (appIdentity_4 ℓ U') (appIdentity_4 ℓ _) ?_ hφ _
  simp only [← ArithmeticGaussianGeometry.comapMatrixEq, (A.isPure_and_localRank_eq_rank ℓ _).2, FiniteMassSubmoduleSystem.rank_sup_add_rank_inf]

theorem relLeAdd (d : ArakelovDegree A) (hφ : 0 ≤ φ) (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') :
    φ * rel U U' ≤ relGrpOver_5 ℓ φ U U' + A.localJoinDefect ℓ U U' := by
  have le := ENNReal.toReal_le_add (eNNRealLeRel (appIdentity_4 ℓ U') (appIdentity_4 ℓ (U ⊔ U')) ((A.realize ℓ).mono le_sup_right) hφ _)
    (relDistinct_24 ℓ hφ U U') (relDistinct_26 ℓ d h h')
  rwa [(A.isPure_and_localRank_eq_rank ℓ _).2, (A.isPure_and_localRank_eq_rank ℓ _).2, ← FiniteMassSubmoduleSystem.subCardEq, ← FiniteMassSubmoduleSystem.subCardEq, ← relEqSub_2,
    ENNReal.toReal_ofReal (mul_nonneg hφ (relNonneg U U'))] at le

end ArithmeticProofFramework.AddNeTopToRealLeAddTheory

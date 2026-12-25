import Conjectures.EmberEdisonNumberTheory.OpenAIPiExponent.OAI.NumberTheory.PiExponent.Approximation.WeightedFrameDegree
import Conjectures.EmberEdisonNumberTheory.OpenAIPiExponent.OAI.NumberTheory.PiExponent.Geometry.ProjectiveIntrinsicCoefficientLaw
import Conjectures.EmberEdisonNumberTheory.OpenAIPiExponent.OAI.NumberTheory.PiExponent.Geometry.ProjectiveSectionInterface
import Conjectures.EmberEdisonNumberTheory.OpenAIPiExponent.OAI.NumberTheory.PiExponent.Jets.AffineJetCoefficientFrame
import Conjectures.EmberEdisonNumberTheory.OpenAIPiExponent.OAI.NumberTheory.PiExponent.Jets.AffineJetCoefficientInterface
import Conjectures.EmberEdisonNumberTheory.OpenAIPiExponent.OAI.NumberTheory.PiExponent.Polynomials.GlobalPolynomialWeightedBound
import Conjectures.EmberEdisonNumberTheory.OpenAIPiExponent.OAI.NumberTheory.PiExponent.Polynomials.WeightedHomogeneousSubstitution

namespace OAI

noncomputable section
namespace PiExponent.WeightedPullbackDegree
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.Projective
open PiExponent.WeightedCompactification PiExponent.WeightedSliceDegree
open PiExponent.AffineJetPolynomial PiExponent.AffineJetCoefficientFrame
open PiExponent.AffineJetCoefficientInterface
variable {K ι σ : Type} [Field K]
attribute [local irreducible] Frame Sections AffineJetCoefficientInterface.coefficient
  WeightedCompactification.affineChartMap
  AdmissibleBlowupGeometry.affineChart AdmissibleBlowupGeometry.hyperplane
  ProjectiveO1.lineBundle ProjectiveO1.coordinateSection ProjectiveO1.scalars
  ProjectiveO1.coordinateCocycle PiExponentSeshadri.Projective.sectionsMorphism
  PiExponentSeshadri.Projective.CoordinateAtlas.morphism PiExponentSeshadri.Projective.atlasOfFramedSections
  ProjectiveO1.globalSectionChartPolynomial
  ProjectiveIntrinsicCoefficientLaw.CoordinateData.polynomial
  ProjectiveIntrinsicCoefficientLaw.CoordinateData.frame
  ProjectiveIntrinsicCoefficientLaw.CoordinateData.ringEquiv

private abbrev chartSubstitution (a : σ → ι →₀ ℕ) (z : σ) :
    MvPolynomial (ChartVariables z) K →+* MvPolynomial ι K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.monomial (a j.val) (1 : K))

private theorem chartSubstitution_supportBound (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (ρ : ι → ℝ) (B : ℝ) (ha : ∀ j, Finsupp.weight ρ (a j) ≤ B) (n : ℕ)
    (p : MvPolynomial.homogeneousSubmodule σ K n)
    {q : MvPolynomial (ChartVariables z) K} (hq : dehomogenize z p.val = q) :
    SupportBound ρ ((n : ℝ) * B) (chartSubstitution a z q) := by
  rw [← hq]
  change SupportBound ρ ((n : ℝ) * B)
    (MvPolynomial.aeval (fun j : ChartVariables z =>
      MvPolynomial.monomial (a j.val) (1 : K)) (dehomogenize z p.val))
  rw [WeightedHomogeneousSubstitution.dehomogenize_substitution a z hz]
  exact WeightedHomogeneousSubstitution.supportBound_substitution ρ B a ha n p

private theorem ambient_coefficientLaw (n : ℕ) (z : σ) :
    GlobalPolynomialCoefficientLaw.CoefficientLaw
      (WeightedChartRingEvaluation.ambientOpen (R := K) z)
      (coordinatePowerFrame (ProjectiveO1.coordinateSection (R := K) z) n)
      (WeightedChartRingEvaluation.ambientRingEquiv (R := K) z)
      (ProjectiveO1.globalSectionChartPolynomial (R := K) (σ := σ) n z) := by
  unfold WeightedChartRingEvaluation.ambientRingEquiv ProjectiveO1.globalSectionChartPolynomial
  exact GlobalPolynomialCoefficientLaw.coordinate_law
      (ProjectiveO1.lineBundle (R := K) (σ := σ)).sheaf
      ProjectiveO1.coordinateSection ProjectiveO1.scalars ProjectiveO1.coordinateSection_cover
      (Iso.refl (ProjectiveO1.projectiveSpace K σ))
      ProjectiveO1.coordinate_sectionsMorphism_identity n z

theorem pullback_supportBound (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (ρ : ι → ℝ) (B : ℝ) (ha : ∀ j, Finsupp.weight ρ (a j) ≤ B) (n : ℕ)
    (e : Frame (affineChartMap (R := K) a z hz coordinate hcoordinate)
      (lineBundle (R := K) a))
    (s : Sections (ProjectiveO1.lineBundle (R := K) (σ := σ)) n)
    (p : MvPolynomial.homogeneousSubmodule σ K n)
    (hp : dehomogenize z p.val = ProjectiveO1.globalSectionChartPolynomial (R := K) (σ := σ) n z
      (ProjectiveSectionInterface.sectionHom (ProjectiveO1.lineBundle (R := K) (σ := σ)) n s)) :
    SupportBound ρ ((n : ℝ) * B)
      (AffineJetCoefficientInterface.coefficient (affineChartMap (R := K) a z hz coordinate hcoordinate)
        (lineBundle (R := K) a) n e
        (ProjectiveSectionInterface.pullback (ProjectiveO1.lineBundle (R := K) (σ := σ))
          (projectiveMonomialMap (R := K) a) n s)) := by
  exact GlobalPolynomialWeightedBound.coefficient_bound
    (X := Proj (imageGrade (R := K) a)) (Y := ProjectiveO1.projectiveSpace K σ)
    (K := K) (ι := ι) (B := MvPolynomial (ChartVariables z) K)
    (ProjectiveO1.lineBundle (R := K) (σ := σ))
    (projectiveMonomialMap (R := K) a)
    (affineChartMap (R := K) a z hz coordinate hcoordinate)
    (WeightedChartRingEvaluation.ambientOpen (R := K) z)
    (WeightedChartRingEvaluation.chartFactor (R := K) a z hz coordinate hcoordinate)
    (WeightedChartRingEvaluation.chartFactor_comp (R := K) a z hz coordinate hcoordinate) n
    (coordinatePowerFrame (ProjectiveO1.coordinateSection (R := K) z) n)
    (WeightedChartRingEvaluation.ambientRingEquiv (R := K) z)
    (ProjectiveO1.globalSectionChartPolynomial (R := K) (σ := σ) n z)
    (ambient_coefficientLaw (K := K) n z)
    (chartSubstitution a z)
    (WeightedChartRingEvaluation.chartFactor_pullback (R := K) a z hz coordinate hcoordinate)
    ρ ((n : ℝ) * B) e s
    (chartSubstitution_supportBound a z hz ρ B ha n p hp)

end PiExponent.WeightedPullbackDegree
end

end OAI

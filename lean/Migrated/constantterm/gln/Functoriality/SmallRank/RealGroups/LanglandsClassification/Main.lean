-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Functoriality.SmallRank.RealGroups.LanglandsClassification.GindikinKarpelevich
import Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
import Functoriality.SmallRank.RealGroups.LanglandsClassification.SL2Algebra
import Functoriality.SmallRank.RealGroups.LanglandsClassification.StandardModuleCoefficients
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Twisting
import Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Functoriality.SmallRank.RealGroups.LanglandsClassification.VanishingMoments
import Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
section
open NumberField
namespace LocalHarmonicAnalysis
open AutomorphicRepresentationsGL Lr
theorem langlandsUnitaryReal_of_admR (h : RealInducedAdmissibility) : LanglandsUnitaryReal :=
  Lr.langlandsUnitaryReal_of_casselman (casselmanTheoremReal_of_ext_of_inv ext Lr.inv) (exR ext) (standardModule_coefficients ext Lr.inv) h (lim ext mon gk psi Lr.inv big) (zetaR iwasawaLebesgueMeasure_holds)
theorem langlandsUnitaryComplex₂ : LanglandsUnitaryComplex := Lr.langlandsUnitaryComplex_of_casselman (casselmanTheoremComplex_of_ext_of_inv ext Lr.inv) (exC ext) (standardModule_coefficients ext Lr.inv) (lim ext mon gk psi Lr.inv big) (complexExponents_of_iwasawaLebesgueMeasure iwasawaLebesgueMeasure_holds)
theorem irreducible_principalSeries_complex : UnitaryPrincipalSeriesIrreducible := irreducible_complex_of_mackeyRow mackeyRow
theorem temperedParameterInjective : TemperedParameterInjectiveComplex := Lr.temperedParameterInjective_of_coefficients (standardModule_coefficients ext Lr.inv) irreducible_principalSeries_complex (swap_complex_of_ext ext)
theorem parC_jC_iff_eq {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (w) (φ) :
    HasComplexParameter (jC w) π.1 φ ↔ φ = π.parC w := Lr.complexParameter_iff_eq flathAll langlandsUnitaryComplex₂ heckeAbs AutomorphicRepresentationsGL.inv π w φ
end LocalHarmonicAnalysis
end
section
open NumberField
namespace LocalHarmonicAnalysis
open AutomorphicRepresentationsGL Lr
theorem langlandsUnitaryReal₂ : LanglandsUnitaryReal := langlandsUnitaryReal_of_admR (admissible_real ext Lr.inv)
theorem locAll : T.LocalComponentsAdmissible ∧ T.LocInf ∧ T.ComplexConjLocalComponents ∧ T.LocConj := Lr.locAll langlandsUnitaryReal₂ langlandsUnitaryComplex₂
theorem parR_iff {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (w) (φ) :
    HasRealParameter (jR w) π.1 φ ↔ φ = π.parR w := Lr.parR_iff flathAll langlandsUnitaryReal₂ heckeAbs AutomorphicRepresentationsGL.inv π w φ
end LocalHarmonicAnalysis
end

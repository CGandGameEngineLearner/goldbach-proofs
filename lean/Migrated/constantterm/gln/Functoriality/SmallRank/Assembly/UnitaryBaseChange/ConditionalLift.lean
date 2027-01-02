-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
import Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LefschetzNumber
import Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.FrameExistence
import Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.StrongApproximation
import Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
import Functoriality.SmallRank.TraceFormula.TwistedClasses.HermitianSigns
import Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.LocalComponents
import Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.KernelConvolution
import Functoriality.SmallRank.TraceFormula.ConjugationProperness.DefiniteCase
import Functoriality.SmallRank.TraceFormula.ConjugationProperness.MatrixAlgebras
import Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Lift
import Functoriality.SmallRank.PadicGroups.LocalMatching.Main
import Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.TwistedUnfolding
import Functoriality.SmallRank.TraceFormula.UnitaryTori.CentraliserProperness
import Functoriality.SmallRank.TraceFormula.UnitaryTori.FinitelyManyPolynomials
import Functoriality.SmallRank.TraceFormula.UnitaryTori.TwistedOrbitalVanishing
import Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
import Functoriality.SmallRank.AutomorphicForms.CocompactLattices.UnitaryLattice
import Functoriality.SmallRank.AutomorphicForms.CocompactLattices.SingleCosetForms
import Functoriality.SmallRank.PadicGroups.HeckeJacquet.Multiplicativity
import Functoriality.SmallRank.PadicGroups.SphericalCriterion.StringConvexity
import Functoriality.SmallRank.PadicGroups.SphericalCriterion.Main
import Functoriality.SmallRank.PadicGroups.UnitaryIwahori.CosetCount
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.SatakeInversion
import Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.Main
import Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.FiniteAscent
import Functoriality.SmallRank.TraceFormula.UnitaryAscent.Main
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.AscentAndDescent
import Functoriality.SmallRank.RealGroups.UnitaryCohomology.CompactInvariance
import Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.Main
import Functoriality.SmallRank.PadicGroups.HeckeJacquet.UnitaryCosetCount
import Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.Main
import Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.Main
import Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.TrivialCoefficients
import Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.ArchimedeanComponent
import Functoriality.SmallRank.Assembly.SimpleTraceFormula.LocalJacquetLanglands

namespace UnitaryBaseChange
theorem ellipticOrbitsProper_holds : EllipticOrbitsProper := ConjugationProperness.ellipticOrbitsProper_of_cases SimpleTraceFormula.soft SimpleTraceFormula.divisionIdeleGroupProperties_holds ConjugationProperness.matrix_centralizer_proper UnitaryTorusNorm.twistedConj_on_centralizer_of_elliptic (Fn.matrixEllipticClassesFinite_of_centralizerProper ConjugationProperness.matrix_centralizer_proper) ConjugationProperness.definiteDivisionProper_holds
theorem lm : InertPointwiseMatching := LocalDoubleCosetMatching.lm_all
theorem kg : UnitarySphericalHeckeStatement := SphericalIntertwinerFunctionals.unitarySphericalHecke_of_satakeConjugacyReduction IwahoriExponentSpaces.asm mult
theorem inp (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) : LocalGlobalInputs₂ :=
  ⟨soft, am, lm, mult, kg, iwahoriSpherical_generalLinear, jq' mult, trace_identity_on_genEigenspaces, finite_ascent SimpleTraceFormula.supercuspidalCoefficients_holds SimpleTraceFormula.iwahoriDoubleCosetTrace_holds SimpleTraceFormula.cone, smo, gl, SimpleTraceFormula.localJacquetLanglandsTransfer_of smo gl, unl,
    cen gl unl SimpleTraceFormula.iwahoriDoubleCosetTrace_holds, SimpleTraceFormula.supercuspidalCoefficients_holds, SimpleTraceFormula.iwahoriDoubleCosetTrace_holds, SimpleTraceFormula.cone⟩
theorem gd' : DefiniteGroupTraceIdentity := gd twistedOrbitalIntegral_eq_zero_of_reducible soft am lm ellipticOrbitsProper_holds SimpleTraceFormula.supercuspidalCoefficients_holds
theorem hp' (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) (ms : RankinSelbergTheory.ArchimedeanComponentProperty) (h2 : RankinSelbergTheory.H2) (jl : SimpleTraceFormula.GlobalJacquetLanglandsTransfer) : UnitsCuspidalMultiplicityBound :=
  hp aut eulerPoincareExists_holds eulerPoincare_casimir_eigenvalue eulerPoincare_homotopic_id eulerPoincare_decomposition eulerPoincare_lefschetz_one geo ellipticOrbitsProper_holds twistedOrbitalIntegral_eq_zero_of_reducible fla soft am lm loc SimpleTraceFormula.supercuspidalCoefficients_holds smo gl ms h2 jl existsGeneralLinearSymmetricSpace_holds SimpleTraceFormula.soft SimpleTraceFormula.smoothedCuspFormsBounded₂_holds
    SimpleTraceFormula.cuspidalModelComparison_holds arc SimpleTraceFormula.AP_holds ExteriorWeightCohomology.w5 generalLinearLatticeDatum_holds
variable (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) (ms : RankinSelbergTheory.ArchimedeanComponentProperty) (h2 : RankinSelbergTheory.H2) (jl : SimpleTraceFormula.GlobalJacquetLanglandsTransfer)
include smo gl ms h2 jl
theorem final_of (d : AbstractDescentMultiplicity) : UnitaryBaseChangeAscent ∧ UnitaryBaseChangeDescent ∧ Mult1U :=
  DefiniteUnitaryForms₃.final ⟨abstract_ascent, d, inp smo gl, hp' smo gl ms h2 jl, gd', ida, count soft, landB, exf⟩
theorem clozelU_of (d : AbstractDescentMultiplicity) : ClozelU :=
  clozelU abstract_ascent d (inp smo gl) (hp' smo gl ms h2 jl) gd' ida (count soft) landM loc
theorem uliftK_of (g : UnitaryGroupSideStatement) : ULiftK := uliftK abstract_ascent (inp smo gl) (hp' smo gl ms h2 jl) g ida (count soft) landM loc
end UnitaryBaseChange

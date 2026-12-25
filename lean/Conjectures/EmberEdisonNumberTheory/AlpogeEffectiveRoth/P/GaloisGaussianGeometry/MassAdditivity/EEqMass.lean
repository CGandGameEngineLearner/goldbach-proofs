module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Indep

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem ArithmeticGaussianGeometry.eEqMass (A : ArithmeticGaussianGeometry) {k} (E E' E'' : BinaryForms.Data A.M k) (I I' : Finset MixedAlphabetIndex) (hI : Disjoint I I')
    (h : ∀ v a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).fiber p = (E.h A.mass).fiber p ⊞₂ (E'.h A.mass).fiber p :=
  BinaryForms.add (fun S T hS hT => A.prod I I' hI S T hS hT) E E' E'' h h' hg hz p hp

end ArithmeticProofFramework

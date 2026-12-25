module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
section BinaryForms
variable {K : Type} [Field K] (M : FiniteMassSubmoduleSystem.{0} K)
abbrev OneCoordSub := M.Sub Unit
abbrev OneCoordFiltration := L2Filtration (OneCoordSub M)
variable {M}
theorem pairwiseNeEquivFin (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    toZeroMatrix (N.equivFin.symm v).1 0 0 * toZeroMatrix (N.equivFin.symm w).1 0 1 ≠
      toZeroMatrix (N.equivFin.symm v).1 0 1 * toZeroMatrix (N.equivFin.symm w).1 0 0 := by
  have key : ∀ a b : OnePoint K, a ≠ b → toZeroMatrix a 0 0 * toZeroMatrix b 0 1 ≠ toZeroMatrix a 0 1 * toZeroMatrix b 0 0 := by
    intro a b h
    cases a <;> cases b <;> simp_all [toZeroMatrix, eq_comm]
  exact fun v w hvw => key _ _ fun h => hvw (N.equivFin.symm.injective (Subtype.ext h))
def dataOfPoints (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (R : ℕ) : Data M N.card where
  g v := toZeroMatrix (N.equivFin.symm v).1
  det v := by rw [matrixEqOne_2]; exact one_ne_zero
  pairwise_point_ne := pairwiseNeEquivFin N
  z v := roundedTruncation R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := rangeStepIdentity R _
variable [Infinite K]
def onePointData (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (R : ℕ) (s : OnePoint K) : OneCoordFiltration M :=
  (dataOfPoints N z R).saturatedFiltration.fiber (homogeneousCoords s)
open Classical in
def frobeniusData (Λ : Frobenius K) (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (f : ℕ) : Data M (N.image (Λ.down f)).card :=
  dataOfPoints (N.image (Λ.down f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
def frobeniusFiber (Λ : Frobenius K) (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (s : OnePoint K) (f : ℕ) : OneCoordFiltration M :=
  (Λ.Q f)⁻¹ • (frobeniusData Λ N z f).saturatedFiltration.fiber (homogeneousCoords (Λ.down f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev pNeNatDegree (e : ℕ) : OnePoint K → OnePoint K := (Frobenius.ofPerfectRing K p).down e
def frobeniusLimit (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (s : OnePoint K) : OneCoordFiltration M :=
  haveI : Nonempty (OneCoordFiltration M) := ⟨0⟩
  limUnder atTop (frobeniusFiber (Frobenius.ofPerfectRing K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem injectiveOnePoint_2 [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) :=
  Option.map_injective (algebraMap (ZMod p) K).injective
def onePointEmbedding [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), injectiveOnePoint_2 p⟩

end BinaryForms
end ArithmeticProofFramework.ResidueGeometry

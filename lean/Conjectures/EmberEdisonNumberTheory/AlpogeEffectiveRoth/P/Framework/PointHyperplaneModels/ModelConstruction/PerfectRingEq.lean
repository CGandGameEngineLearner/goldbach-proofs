module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsometryPerfectRingTheory
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}

section Hom
variable {Γ : Type} [Group Γ] {a : Action Γ M} {b : Action Γ N} (i : SubAppZModLeComapData a b)
theorem isometryInProof_5 : Isometry i.linearMapIff := isometryCone_2 _ _
theorem distIdentity_136 (x y : M.F) : dist (i.linearMapIff x) (i.linearMapIff y) = dist x y := (isometryInProof_5 i).dist_eq x y
theorem matrixIdentity_146 (x y : M.F) : conePairing (i.linearMapIff x) (i.linearMapIff y) = conePairing x y := matrixIdentity_20 _ _ x y
theorem coneIdentityDistEqEq_2 (x : M.F) : radius (i.linearMapIff x) = radius x := coneIdentity_4 _ _ x
theorem coneIdentityDistEqEq (x y : M.F) : i.linearMapIff (x ⊞₂ y) = i.linearMapIff x ⊞₂ i.linearMapIff y := coneIdentity _ _ x y
theorem mvPolynomialIdentity_2 (t : ℝ≥0) (x : M.F) : i.linearMapIff (t • x) = t • i.linearMapIff x := coneIdentity_2 _ _ t x
theorem distEq_2 (x : M.F) : (i.linearMapIff x).firstMoment = x.firstMoment := coneIdentity_5 _ _ x
theorem distDistIdentityEq (A : ℝ≥0) (x : M.F) : i.linearMapIff (x.truncate A) = (i.linearMapIff x).truncate A := coneIdentity_6 _ _ A x
theorem iffDistDistIdentity {x y z : M.F} : L2Filtration.PairingsCancelOnSteps (i.linearMapIff x) (i.linearMapIff y) (i.linearMapIff z) ↔ L2Filtration.PairingsCancelOnSteps x y z := coneInProof_4 _ _
theorem distIdentity_56 (A : ℝ≥0) (x : M.F) : dist (i.linearMapIff x) ((i.linearMapIff x).truncate A) = dist x (x.truncate A) := by
  rw [← distDistIdentityEq, distIdentity_136]
end Hom

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
theorem appMatrix (i : SubAppZModLeComapData a b) (z : OnePoint (ZMod p) → M.F) : matrixInProof_54 (fun s => i.linearMapIff (z s)) = matrixInProof_54 z := appOnePoint _ _ z
theorem aevalIdentityInfiniteEq (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) : (X.topNullCondition i).onePointInfty_3 = i.linearMapIff X.onePointInfty_3 :=
  appRangeCondition p _ _ _ i.hom (i.logLeNatAbs Unit)
theorem aevalIdentityIdentity_25 (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) : (X.topNullCondition i).aevalIdentity_4 = X.aevalIdentity_4 := by
  rw [PointHyperplaneModel.aevalIdentity_4, aevalIdentityInfiniteEq, coneIdentityDistEqEq_2, PointHyperplaneModel.aevalIdentity_4]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem perfectRingEq (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) : (X.topNullCondition i).V' = i.linearMapIff X.V' := (coneIdentityDistEqEq i _ _).symm

end ArithmeticProofFramework.ResidueGeometry.IsometryPerfectRingTheory

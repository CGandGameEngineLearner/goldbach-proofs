module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOneCompat
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Frame

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
open RadialMetricAction IsCompleteCAT0 BinaryForms PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

theorem onePointIdentity : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have h : Fintype.card (Option (ZMod p)) = p + 1 := by rw [Fintype.card_option, ZMod.card p]
  exact h

theorem pBound : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le

theorem sDistinct_4 (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  classical
  have h : ({s, t} : Finset (OnePoint (ZMod p))).card < (Finset.univ : Finset (OnePoint (ZMod p))).card := by
    have := (Fact.out : p.Prime).two_le
    have := Finset.card_le_two (a := s) (b := t)
    rw [Finset.card_univ, onePointIdentity]
    omega
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, Ne.symm hu.1, Ne.symm hu.2⟩

theorem encodeIff (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨t, ht, -⟩ := sDistinct_4 s s
  obtain ⟨u, hu, hu'⟩ := sDistinct_4 s t
  exact ⟨t, u, ht, hu, hu'⟩

theorem coeffEqRange (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  rw [Finset.sum_const, Finset.card_univ, onePointIdentity, nsmul_eq_mul]
  push_cast
  rfl

variable {X Y Z L : PointHyperplaneModel a}

theorem matrixIdentityEq_4 (X Y : PointHyperplaneModel a) : pairing X Y = pairing Y X := matrixIdentity _ _

theorem mulIdentity_323 (s t : ℝ≥0) (X Y : PointHyperplaneModel a) : pairing (s • X) (t • Y) = s * t * pairing X Y := matrixIdentity_9 _ _ _ _

theorem mulIdentity_49 (s : ℝ≥0) (X Y : PointHyperplaneModel a) : pairing (s • X) Y = s * pairing X Y := matrixIdentity_4 _ _ _

theorem mulIdentity_86 (t : ℝ≥0) (X Y : PointHyperplaneModel a) : pairing X (t • Y) = t * pairing X Y := matrixIdentity_2 _ _ _

theorem tendstoGtAtTop_9 (X : PointHyperplaneModel a) : pairing X X = radius (X.f 0) ^ 2 := matrixEqPow _

theorem matrixIdentity_193 (h : Compatible X Y) (s) : conePairing (X.pointFiltration s) (Y.pointFiltration s) = pairing X Y / 2 := by
  classical
  rw [h.matrixIdentity_87, ite_eq_left rfl]

theorem matrixIdentity_161 (h : Compatible X Y) {s t} (hst : s ≠ t) : conePairing (X.pointFiltration s) (Y.pointFiltration t) = -pairing X Y / 2 := by
  classical
  rw [h.matrixIdentity_87, ite_eq_right hst]

theorem setoidEqPow (X : PointHyperplaneModel a) (s) : radius (X.pointFiltration s) ^ 2 = pairing X X / 2 := by
  rw [← matrixEqPow, matrixIdentity_193 X.topConstSmul]

theorem setoidInProof_6 (h : Compatible X Y) {s t} (hst : s ≠ t) : IdealIndRenameBindData (Y.pointFiltration s) (Y.pointFiltration t) (X.pointFiltration s) :=
  ((Y.setoidInProof_4 hst).sEqStep _).1 (h.setoidInProof_9 hst).1

theorem distIdentity_57 (h : Compatible X Y) (s) :
    dist (X.pointFiltration s) (Y.pointFiltration s) ^ 2 = (pairing X X + pairing Y Y - 2 * pairing X Y) / 2 := by
  rw [integrableOnEqIoi, setoidEqPow, setoidEqPow, matrixIdentity_193 h]
  ring

theorem distIdentity_45 (h : Compatible X Y) (s t) : dist (X.pointFiltration s) (Y.pointFiltration s) = dist (X.pointFiltration t) (Y.pointFiltration t) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distIdentity_57 h, distIdentity_57 h]

variable [Algebra (ZMod p) K]

def lab (X : PointHyperplaneModel a) (v : OnePoint K) : M.F := X.pointFiltration (Function.invFun (onePointEmbedding p) v)

theorem labEqSetoid (X : PointHyperplaneModel a) (s) : lab X (onePointEmbedding p s) = X.pointFiltration s := by
  rw [lab, Function.leftInverse_invFun (onePointEmbedding p).injective]

variable [Infinite K] [CharP K p] [PerfectRing K p]

def aevalEqAlgebraMap (X : PointHyperplaneModel a) : MonotoneCharZeroCondition p M := submoduleInProof_34 p (Finset.univ.map (onePointEmbedding p)) (lab X)

def asIdealEqP (X : PointHyperplaneModel a) (η : MonotoneCharZeroCondition p M) : ℝ := submonoidEnd.TotalDegreeTopCondition (Finset.univ.map (onePointEmbedding p)) (lab X) η

theorem finsuppIdentity_4 (X : PointHyperplaneModel a) (η : MonotoneCharZeroCondition p M) : asIdealEqP X η = ∑ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (X.pointFiltration s) η - η.ringHomEqSupport := by
  simp only [asIdealEqP, submonoidEnd.TotalDegreeTopCondition, Finset.sum_map, labEqSetoid]

theorem starIdentity_7 (X : PointHyperplaneModel a) (t) : (aevalEqAlgebraMap X).ringHomBound t = X.star 1 t := by
  simp only [aevalEqAlgebraMap, submoduleIdentity_2, PointHyperplaneModel.star, frobeniusLimitFp, _root_.one_smul]
  rfl

theorem powEqCard (X : PointHyperplaneModel a) : radius (aevalEqAlgebraMap X) = X.S := by
  rw [S, ← starIdentity_7, submonoidEnd.matrixIdentityMatrixEq]

theorem univLab (X : PointHyperplaneModel a) : submonoidEnd.DegMatrixCondition (Finset.univ.map (onePointEmbedding p)) (lab X) (aevalEqAlgebraMap X) := submoduleInProof_52 p _ _

theorem finrankPos (X : PointHyperplaneModel a) {η : MonotoneCharZeroCondition p M} (h : η.MatrixSubmonoidEndCondition) : asIdealEqP X η ≤ conePairing η (aevalEqAlgebraMap X) := (univLab X).le η h

theorem powIdentity_55 (X : PointHyperplaneModel a) : asIdealEqP X (aevalEqAlgebraMap X) = X.S ^ 2 := by
  rw [← powEqCard]; exact (univLab X).eq

theorem powLeDist_2 {R : PointHyperplaneModel a} (h : Compatible X R) : X.S ^ 2 - R.S ^ 2 - 2 * (asIdealEqP X (aevalEqAlgebraMap R) - asIdealEqP R (aevalEqAlgebraMap R)) ≤
    2 * ((p + 1) * dist (X.pointFiltration OnePoint.infty) (R.pointFiltration OnePoint.infty)) ^ 2 := by
  have h₁ := ((univLab R).powLeDist_2 (univLab X)).2
  have h₂ : ∑ v ∈ Finset.univ.map (onePointEmbedding p), dist (lab R v) (lab X v) =
      (p + 1) * dist (X.pointFiltration OnePoint.infty) (R.pointFiltration OnePoint.infty) := by
    simp only [Finset.sum_map, labEqSetoid]
    rw [← coeffEqRange]
    exact Finset.sum_congr rfl fun s _ => by rw [dist_comm, distIdentity_45 h]
  rwa [h₂, powEqCard, powEqCard] at h₁

end ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition

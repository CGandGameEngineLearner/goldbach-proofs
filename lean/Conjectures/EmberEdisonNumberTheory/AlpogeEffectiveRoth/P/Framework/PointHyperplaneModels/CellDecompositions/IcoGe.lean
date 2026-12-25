module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.IteratedPreimage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.IcoGe3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime]
variable {n n' : M.F} (h : L2Filtration.IsOpposite n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ)
theorem supportMonomialEqZIdentity : (supportMonomial_3 p h j θ ϱ).z = roundedTruncation (ϱ * p ^ j) ((((p : ℝ≥0) ^ j) • n).shift θ) :=
  (supportMonomialGe p h j θ ϱ).z
theorem supportMonomial_5 {x} (hx : L2Filtration.PairingsCancelOnSteps n n' x) : L2Filtration.PairingsCancelOnSteps (supportMonomial_3 p h j θ ϱ).z (supportMonomial_3 p h j θ ϱ).z' x :=
  (supportMonomialGe p h j θ ϱ).comapBound hx
theorem supportMonomial_6 : L2Filtration.PairingsCancelOnSteps n n' (supportMonomial_3 p h j θ ϱ).z ∧ L2Filtration.PairingsCancelOnSteps n n' (supportMonomial_3 p h j θ ϱ).z' :=
  (supportMonomialGe p h j θ ϱ).comapBoundZeroLeOneLe
theorem supportMonomial_15 {u u'} (hu : L2Filtration.IsOpposite u u') (h₁ : L2Filtration.PairingsCancelOnSteps u u' n) (h₂ : L2Filtration.PairingsCancelOnSteps u u' n') :
    L2Filtration.PairingsCancelOnSteps u u' (supportMonomial_3 p h j θ ϱ).z ∧ L2Filtration.PairingsCancelOnSteps u u' (supportMonomial_3 p h j θ ϱ).z' :=
  (supportMonomialGe p h j θ ϱ).topComapBound hu h₁ h₂
theorem appSupportMonomial (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
    (h' : L2Filtration.IsOpposite (FiniteMassSubmoduleSystem.mapFiltration φ hφ n) (FiniteMassSubmoduleSystem.mapFiltration φ hφ n')) :
    (supportMonomial_3 p h' j θ ϱ).z = FiniteMassSubmoduleSystem.mapFiltration φ hφ (supportMonomial_3 p h j θ ϱ).z ∧
      (supportMonomial_3 p h' j θ ϱ).z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ (supportMonomial_3 p h j θ ϱ).z' := by
  have hz : (supportMonomial_3 p h' j θ ϱ).z = FiniteMassSubmoduleSystem.mapFiltration φ hφ (supportMonomial_3 p h j θ ϱ).z := by
    rw [supportMonomialEqZIdentity, supportMonomialEqZIdentity]
    exact (zIdentityIdentity _ _ _ _ _ θ n).symm
  exact ⟨hz, (supportMonomialGe p h' j θ ϱ).yIdentity_9 (hz ▸ (coneInProof_5 φ hφ).2 (supportMonomial_3 p h j θ ϱ).topInProof)
    ((coneInProof_4 φ hφ).2 (supportMonomial_6 h j θ ϱ).2)⟩
theorem distBound_129 (hM : M.mass = 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    dist (((p : ℝ≥0) ^ j)⁻¹ • (supportMonomial_3 p h j θ ϱ).z) n ≤ dist n (n.truncate ϱ) + 2 / p ^ j ∧
      dist (((p : ℝ≥0) ^ j)⁻¹ • (supportMonomial_3 p h j θ ϱ).z') n' ≤ dist n (n.truncate ϱ) + 2 / p ^ j := by
  simpa using (supportMonomialGe p h j θ ϱ).filterLeDist hM (inv_ne_zero (powNeZero_3 p j) ∘ (inv_inv _).trans)
    (abs_le.2 ⟨by linarith [hθ.1], hθ.2.le⟩) (ϱ := ϱ) (by rw [mul_comm]; simp)
theorem distBound_138 (hOneIdentity_23 : M.mass = 1) {x y : M.F} {η : ℝ} (hxy : ∀ t, RealValuedLattice.rankDistance (x.step t) (y.step t) ≤ η)
    (A : ℝ≥0) : dist x y ≤ dist x (x.truncate A) + dist y (y.truncate A) + 2 * A * √η :=
  L2Filtration.distBound_77 hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β' : M.F}
theorem zIdentityLeMul (hM : M.mass = 1) (H : ComapBoundStepData α α' β β') (hβ : L2Filtration.IsOpposite β' β) (ξ : MonotoneCharZeroCondition p M)
    (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.ringHomBound t)) (s : OnePoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ realInProof_75 J : ℕ, 0 < J ∧ ∀ ϱ ≥ realInProof_75, ∀ j, ∃ (e : BinaryForms.TopIntSmulSubData M) (c : Fin J → BinaryForms.TopIntSmulSubData M),
      (∀ S, L2Filtration.PairingsCancelAt (α ⊞₂ β) (α' ⊞₂ β') S → L2Filtration.PairingsCancelAt e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = roundedTruncation R (κ • (α ⊞₂ β))) ∧
      (∀ i, SupportMonomialComapBoundStepStep e (c i) fun m => supportMonomial_3 p H.hValueEqZero_2 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.subInProof_12 j s (c i)) (ξ.subInProof_12 j s (supportMonomial_3 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  obtain ⟨realInProof_75, J, hJImpl, main⟩ := supportMonomialDistinct (p := p) hM H hβ ξ hξ s hε
  refine ⟨realInProof_75, J, hJImpl, fun ϱ hLamBound_3 j => ?_⟩
  obtain ⟨e, c, κ, R, -, he, hc, isOpenMemTarget⟩ := main ϱ hLamBound_3 j
  exact ⟨e, c, he.appInProof_2, ⟨κ, R, by rw [he.z, L2Filtration.natAbsEqX]⟩, hc, isOpenMemTarget⟩
theorem icoGe (hM : M.mass = 1) (H : ComapBoundStepData α α' β β') (hβ : L2Filtration.IsOpposite β' β) (ξ : MonotoneCharZeroCondition p M)
    (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.ringHomBound t)) (s : OnePoint K) (d : FiniteMassSubmoduleSystem.LaxHom M N)
    (hd : L2Filtration.IsOpposite (d.mapFiltration (α ⊞₂ β)) (d.mapFiltration (α' ⊞₂ β'))) (z : N.F)
    (hz : L2Filtration.PairingsCancelOnSteps (d.mapFiltration (α ⊞₂ β)) (d.mapFiltration (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ realInProof_75 : ℕ, ∀ ϱ ≥ realInProof_75, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      conePairing (d.mapFiltration (ξ.subInProof_12 j s (supportMonomial_3 p hβ j θ' ϱ))) z - ε ≤ conePairing (d.mapFiltration (ξ.subInProof_12 j s (supportMonomial_3 p H.hValueEqZero_2 j θ ϱ))) z := by
  obtain ⟨realInProof_75, main⟩ := icoGe_3 (p := p) hM H hβ ξ hξ s d hd z hz hε
  exact ⟨realInProof_75, fun ϱ hLamBound_3 j => (main ϱ hLamBound_3 j).imp fun θ hθ => ⟨hθ.1, θ, hθ⟩⟩

end ArithmeticProofFramework.ResidueGeometry

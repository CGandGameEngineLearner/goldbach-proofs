module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.HsIsEmpty
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.XContext
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.Matrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.ExistsLogLogPos
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.ExistsUltrafilterMatrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.MoveHcolsMatrix

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem exists_primeFunctionals_of_flat_realization (C : LiouvilleFlatCertificate) (Z : FlatMassMoveMoveData C.F) : ∃ Δ, PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration (integratedColumnRank Z.F) Δ := by
  refine exists_primeFunctionals_of_finite_tests _ fun I E P hP => ?_
  refine existsLogLogPos I E _ (Z.addIdentity_88 I E) (Z.massSumCongr I E) P hP (matrixInProof_360 C Z I E) (fun ℓ hℓ => ?_)
    (matrixInProof_345 C Z P hP)
  have hp := hP ℓ hℓ
  rw [matrixIdentity_345 C hp Z]
  set Φ := flatVleftSingleIdentity C hp Z I E
  exact ⟨⟨Φ.hsCard, Φ.hsLeOfTendstoOfTendsto, Φ.hsMono hp.ne_zero (flatVleftIdentity C hp), Φ.hsMove, Φ.hsHx, Φ.hsLeAntisymm,
    Φ.diagonalLePow Z⟩, Φ.matrixGt_4, Φ.leAntisymmMatrixGt⟩

theorem massMove_2 (C : LiouvilleFlatCertificate) (Z : FlatMassMoveMoveData C.F) : HasBinaryGaussianModel :=
  let ⟨Δ, hΔ⟩ := exists_primeFunctionals_of_flat_realization C Z
  ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

theorem nonempty_binaryGaussianModel_of_liouvilleFlat (C : LiouvilleFlatCertificate) : HasBinaryGaussianModel :=
  let ⟨Z⟩ := moveHcolsMatrix C.F (C.homogeneous _ C.mem)
  massMove_2 C Z

end ArithmeticProofFramework.FlatRealization

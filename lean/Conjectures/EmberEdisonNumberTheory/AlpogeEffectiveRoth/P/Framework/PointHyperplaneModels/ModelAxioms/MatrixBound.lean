module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' m m' x y : X}

theorem IdealIndRenameBindData.elimBoxEq_2 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (casesZero : IdealIndRenameBindData n n' x) (ny : IdealIndRenameBindData n n' y)
    (valuationBound : IdealIndRenameBindData m m' x) (my : IdealIndRenameBindData m m' y) (aevalEqZero : IdealIndRenameBindData m m' n) : (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← IdealIndRenameBindData.elimInProof hm (IdealIndRenameBindData.box hm valuationBound aevalEqZero) my, boxMidIdentityEq (x ⊞₂ n), ← IdealIndRenameBindData.elimInProof hn ny casesZero, boxMidIdentityEq y,
    IdealIndRenameBindData.elimInProof hm (IdealIndRenameBindData.box hm valuationBound my) aevalEqZero]

theorem IdealIndRenameBindData.hnEq (hn : n ⊞₂ n' = 0) (casesZero : IdealIndRenameBindData n n' x) (ny : IdealIndRenameBindData n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := (boxMidIdentityEq _ _).trans hn
  rw [IdealIndRenameBindData.elimBoxEq_2 hn hn' casesZero ny casesZero.symm ny.symm (matrixIdentitySmul hn).symm, hn, boxEqTop]

theorem IdealIndRenameBindData.matrixBound_24 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (casesZero : IdealIndRenameBindData n n' x) (ny : IdealIndRenameBindData n n' y)
    (nm : IdealIndRenameBindData n n' m) (valuationBound : IdealIndRenameBindData m m' x) (my : IdealIndRenameBindData m m' y) (aevalEqZero : IdealIndRenameBindData m m' n) :
    conePairing (x ⊞₂ n) (y ⊞₂ m) = conePairing x y + conePairing n y + (conePairing x m + conePairing n m) := by
  rw [IdealIndRenameBindData.matrixBound hm my (IdealIndRenameBindData.box hm valuationBound aevalEqZero), matrixIdentity _ y, matrixIdentity _ m, IdealIndRenameBindData.matrixBound hn casesZero ny, IdealIndRenameBindData.matrixBound hn casesZero nm,
    matrixIdentity y, matrixIdentity y, matrixIdentity m, matrixIdentity m]

end ArithmeticProofFramework.RadialMetricAction

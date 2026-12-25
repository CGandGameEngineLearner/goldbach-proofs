module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' x y z : X} {𝒦 : Set X}

theorem IdealIndRenameBindData.addIdentity_462 (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hy : IdealIndRenameBindData n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [IdealIndRenameBindData.elimBoxEq_2 (valueEqZero_12 h a) (valueEqZero_12 h b) (hx.stepCondition a) (hy.stepCondition a) (hx.stepCondition b)
    (hy.stepCondition b) (((matrixIdentitySmul h).smul a).stepCondition b), addIdentity_5]

theorem IdealIndRenameBindData.matrixIdentity_483 (h : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hz : IdealIndRenameBindData n n' z) (a : ℝ≥0) :
    conePairing z (x ⊞₂ a • n) = conePairing z x + a * conePairing z n := by
  rw [IdealIndRenameBindData.matrixBound (valueEqZero_12 h a) (hx.stepCondition a) (hz.stepCondition a), matrixIdentity_2]

theorem SmulBoxMatrixInfixlData.shift (flat : SmulBoxMatrixInfixlData 𝒦) (h : n ⊞₂ n' = 0) (comapBoundZeroLeOneLe : ∀ x ∈ 𝒦, IdealIndRenameBindData n n' x) :
    SmulBoxMatrixInfixlData {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} where
  zero := ⟨0, flat.zero, 0, by simp⟩
  smul c := by
    rintro _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [boxIdentity, smul_smul]⟩
  box := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, IdealIndRenameBindData.addIdentity_462 h (comapBoundZeroLeOneLe x hx) (comapBoundZeroLeOneLe y hy) a b⟩
  add := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have hxy := flat.box x hx y hy
    have mulLeCast : IdealIndRenameBindData n n' (z ⊞₂ c • n) := IdealIndRenameBindData.box h (comapBoundZeroLeOneLe z hz) ((matrixIdentitySmul h).smul c)
    have inner : ∀ u ∈ 𝒦, conePairing (z ⊞₂ c • n) u = conePairing z u + c * conePairing n u := fun u hu => by
      rw [matrixIdentity, IdealIndRenameBindData.matrixIdentity_483 h (comapBoundZeroLeOneLe z hz) (comapBoundZeroLeOneLe u hu), matrixIdentity u, matrixIdentity u]
    rw [IdealIndRenameBindData.addIdentity_462 h (comapBoundZeroLeOneLe x hx) (comapBoundZeroLeOneLe y hy), IdealIndRenameBindData.matrixIdentity_483 h (comapBoundZeroLeOneLe _ hxy) mulLeCast, IdealIndRenameBindData.matrixIdentity_483 h (comapBoundZeroLeOneLe x hx) mulLeCast,
      IdealIndRenameBindData.matrixIdentity_483 h (comapBoundZeroLeOneLe y hy) mulLeCast, inner _ hxy, inner x hx, inner y hy, flat.add x hx y hy z hz,
      IdealIndRenameBindData.matrixIdentity_15 h (comapBoundZeroLeOneLe x hx) (comapBoundZeroLeOneLe y hy), NNReal.coe_add]
    ring

end ArithmeticProofFramework.RadialMetricAction

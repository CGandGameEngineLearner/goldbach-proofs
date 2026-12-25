import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.SubmoduleConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.MaxConditionCardConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleConditionDisjointCondition

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.DependsOnRenamingTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

theorem existsDisjointRenaming (hV : SubmoduleConditionDisjointCondition) : NeZeroSubmoduleCondition_13 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarArithmeticVar, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p ratFunc_84 disjointInProof_23 distInProof_12
  obtain ⟨⟨J, hJImpl⟩, -⟩ := distInProof_12.1
  obtain ⟨g, K, hK, hex⟩ := ResidueGeometry.existsDisjoint (J \ I') (I ∪ I')
  obtain ⟨-, hKI, hRenaming_2⟩ : Disjoint K (J \ I') ∧ Disjoint K I ∧ Disjoint K I' := by
    simpa [Finset.disjoint_union_right] using hK
  have hfix : submoduleInProof_91 g V = V := funext fun α =>
    ResidueGeometry.Renaming.zIdentity_2 (ResidueGeometry.EquivPermCondition.renaming hex).1
      (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, hRenaming_2⟩) (ratFunc_84 α)
  have submoduleZMod_124 := hVarArithmeticVar q V E₀ p distInProof_12 (fun α => ⟨I', ratFunc_84 α⟩) g
  rw [hfix] at submoduleZMod_124
  refine ⟨fun α => moveVar g (E₀ α), submoduleZMod_124, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) ((J ∩ I' ∪ J \ I' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    rwa [Finset.union_comm, Finset.sdiff_union_inter]
  have hJdImpl : Disjoint (J ∩ I') (J \ I' ∪ K) :=
    Finset.disjoint_union_right.2
      ⟨(Finset.disjoint_sdiff_inter J I').symm, (hRenaming_2.mono_right Finset.inter_subset_right).symm⟩
  refine ResidueGeometry.indepInProof (ResidueGeometry.EquivPermCondition.dependsOnInProof_4 hex hJdImpl hJ')
    (ResidueGeometry.ILeSqrtOfSqLeTheory.dependsOnSubmoduleSize I) ?_
  exact Finset.disjoint_union_left.2
    ⟨disjointInProof_23.symm.mono_left Finset.inter_subset_right, hKI⟩

theorem leRflZMod (hW : MaxConditionCardConditionCondition_2) : SubgroupEquivCondition_4 := by
  obtain ⟨-, -, -, -, -, -, -, primesCondition_5, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine primesCondition_5 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => moveVar g⁻¹ (E α) ω, g⁻¹ • w, hind, fun h hh => ?_, ?_⟩
  · have hT : moveVar (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc moveVar (g * h * g⁻¹) (fun ω α => E α ω)
          = moveVar g (moveVar h (moveVar g⁻¹ (fun ω α => E α ω))) := rfl
        _ = moveVar (g * g⁻¹) (fun ω α => E α ω) := congrArg (moveVar g) hh
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α]
  · have hr : A.reduceFiltration P (g⁻¹ • y) = g⁻¹ • A.reduceFiltration P y := ArithmeticGaussianGeometry.resIdentity_5 P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem submoduleCondition_9 (hW : MaxConditionCardConditionCondition_2) : SubmoduleCondition_24 := by
  obtain ⟨-, -, -, -, -, -, -, primesCondition_5, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine primesCondition_5 S m m' _ _ hS hm fun P _ hq E hE => ?_
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

end ExplicitBounds.DependsOnRenamingTheory

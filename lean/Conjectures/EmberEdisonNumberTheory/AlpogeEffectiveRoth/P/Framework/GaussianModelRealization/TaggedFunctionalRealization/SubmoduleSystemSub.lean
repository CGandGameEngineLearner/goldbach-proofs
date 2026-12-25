module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.MonoLevel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.IsomRelIdentity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

theorem SubMonoMonotoneShiftData.submoduleSystemSub_9 {τ : PreorderMonotoneMonotoneShiftData T} (R : τ.SubMonoMonotoneShiftData) : Nonempty τ.LamSubMonoShiftData := by
  have hO : ∀ φ, R.isomRelIdentity.finRelDistinct.subInProof_45 φ Unit = R.idealMvPowerSeries φ := fun φ => (R.negNegEq φ Unit).trans (SubmoduleSystem.Sub.nIdentity _)
  have hU : (fun p : T × ℝ => R.U p.1 ⊔ R.isomRelIdentity.finRelDistinct.subInProof_45 p.2 Unit) = R.isomRelIdentity.U :=
    funext fun p => congrArg (R.U p.1 ⊔ ·) (hO p.2)
  refine ⟨⟨R.isomRelIdentity.finRelDistinct, R.powDvdIdeal, R.U, R.mono, fun φ => (hO φ).symm, hU ▸ R.isomRelIdentity.gen, fun ϑ φ l => ?_,
    fun φ ρ κ _ _ v l => ?_⟩⟩
  · simp only [hO]
    exact R.isomRelIdentity.shiftIdentity_12 ϑ (l, φ) _
  · rw [R.negNegEq]
    exact R.integralIdentityEqCard φ v l
theorem submoduleSystemSub_9 : Nonempty τ.LamSubMonoShiftData := τ.monoLevel.elim SubMonoMonotoneShiftData.submoduleSystemSub_9
end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework

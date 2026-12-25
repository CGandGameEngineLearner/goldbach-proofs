module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {Ξ x y z : M.F}

theorem IsAsymptotic.reflImpl (Ξ x : M.F) : IsAsymptotic Ξ x x := leAntisymmTransEq_2 (t := 0) rfl
theorem IsAsymptotic.symm (h : IsAsymptotic Ξ x y) : IsAsymptotic Ξ y x := (distMeasureIdentity_2 Ξ y x).trans h
theorem IsAsymptotic.trans (h : IsAsymptotic Ξ x y) (h' : IsAsymptotic Ξ y z) : IsAsymptotic Ξ x z :=
  le_antisymm ((distMeasureBound Ξ x y z).trans (by rw [h, h', add_zero])) (distMeasureNonneg Ξ x z)
theorem IsAsymptotic.smul (h : IsAsymptotic Ξ x y) (c : ℝ≥0) : IsAsymptotic Ξ (c • x) (c • y) := by rw [IsAsymptotic, distMeasureIdentity, h, mul_zero]
theorem tendstoIff_3 :
    IsAsymptotic Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ tendstoGeDist_2 Ξ x y, tendsto_nhds_unique (tendstoGeDist_2 Ξ x y)⟩
theorem IsAsymptotic.distIdentity_28 (h : IsAsymptotic Ξ x y) (z : M.F) : asymptoticDist Ξ x z = asymptoticDist Ξ y z :=
  le_antisymm ((distMeasureBound Ξ x y z).trans (by rw [h, zero_add]))
    ((distMeasureBound Ξ y x z).trans (by rw [h.symm, zero_add]))

end ArithmeticProofFramework.ResidueGeometry

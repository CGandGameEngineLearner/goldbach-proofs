module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.NodeOnePoint

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TendstoNatFloorMulDivAtTopTendstoTheory
open RadialMetricAction BinaryForms

section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] {α : Type*} {l : Filter α}

theorem xEqY_20 {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  rw [← inv_smul_smul₀ hc x, h, inv_smul_smul₀ hc]

theorem tendstoGt_17 {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) :=
  (RadialMetricAction.continuousGe.tendsto (c', x')).comp (hc.prodMk_nhds hx)

theorem tendstoGeDist [IsCompleteCAT0 X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) :=
  (continuousGt.tendsto (x', y')).comp (f := fun i => (x i, y i)) (hx.prodMk_nhds hy)
end Cone

theorem tendstoGtAtTop_37 (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.coe_nonneg).comp (tendstoGtAtTop_19 p)

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem botIdentity_12 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) :
    IsIntegerStepWithin (d.mapFiltration z) R :=
  ⟨fun a => congrArg (d.app Unit) (h.1 a), (congrArg (d.app Unit) h.2.1).trans (d.app_top Unit),
    (congrArg (d.app Unit) h.2.2).trans (L2Filtration.botIdentity_2 _ (d.rank_app Unit))⟩

end ArithmeticProofFramework.ResidueGeometry.TendstoNatFloorMulDivAtTopTendstoTheory

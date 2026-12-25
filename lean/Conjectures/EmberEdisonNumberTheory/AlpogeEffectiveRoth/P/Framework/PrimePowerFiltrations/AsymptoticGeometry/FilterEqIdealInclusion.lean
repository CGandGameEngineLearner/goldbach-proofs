module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.DistBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ClosedAppSubAppDataTriv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IntegralMonoUltrafilterTheory
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}

section MonomialOrderBasisCondition
variable {d : FiniteMassSubmoduleSystem.LaxHom M N} {V : M.F} {V' : N.F} (h : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe d V V')
include h

theorem measureIdentity_29 (x : M.F) : (d.mapFiltration x ⊞₂ V').rankMeasure = differenceMeasure x V := by
  have pair : L2Filtration.jointRankMeasure (d.mapFiltration x) (d.mapFiltration V) = L2Filtration.jointRankMeasure x V := L2Filtration.distEq _ _ _ (h.lowIdentity x).le
  have back : d.mapFiltration V ⊞₂ (d.mapFiltration x ⊞₂ V') = d.mapFiltration x := by
    rw [boxMidIdentityEq]; exact h.topInProof.symm.xIdentity_4 (h.comapBound x).symm
  have sum := L2Filtration.prodIdentity_7 (d.mapFiltration V) (d.mapFiltration x ⊞₂ V')
  rw [back] at sum
  rw [differenceMeasure, ← pair, L2Filtration.measureIdentity_8, sum, ← L2Filtration.map_snd_jointRankMeasure (d.mapFiltration V), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext q
  simp

theorem distEqMul_2 (x y : M.F) : dist (d.mapFiltration x ⊞₂ V') (d.mapFiltration y ⊞₂ V') = asymptoticDist V x y := by
  rw [h.topInProof.symm.distBound (h.comapBound x).symm (h.comapBound y).symm, distIdentity_28 h]

theorem lowIdentity_6 (u : M.F) : d.mapFiltration (u ⊞₂ V) ⊞₂ V' = d.mapFiltration u := by
  rw [d.continuousContinuousEq (h.lowIdentity u), h.topInProof.xIdentity_4 (h.comapBound u)]

theorem distLeMax_2 (x : M.F) (A : ℝ) :
    dist (d.mapFiltration x ⊞₂ V') ((d.mapFiltration x ⊞₂ V').truncate A.toNNReal) ^ 2 ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂differenceMeasure x V := by
  rw [L2Filtration.distEqMax, measureIdentity_29 h]
  refine integral_mono (integrableGtMax (memLpGt x V) _) (integrableGtMax (memLpGt x V) _) fun t => ?_
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (by linarith [Real.le_coe_toNNReal A])) 2
end MonomialOrderBasisCondition

theorem filterEqIdealInclusion {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteMassSubmoduleSystem.{0} K} (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, FiniteMassSubmoduleSystem.ClosedAppSubAppData (H i) (P i)) : ∃ (B : FiniteMassSubmoduleSystem.ClosedAppSubAppData Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.subEqApp b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.surjectiveComap S
    rw [hB, hB]
    exact U.clsIdentity (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.logLeNatAbs (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

end ArithmeticProofFramework.ResidueGeometry.IntegralMonoUltrafilterTheory

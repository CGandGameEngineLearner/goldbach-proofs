import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeReconstruction
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.CompactProjection

namespace LanglandsBCKit.LocalInterfaces

/-! The compact Haar average realizes the Hecke compression.
Only compactness of the chosen level is required. -/

noncomputable section
namespace LanglandsBCLocal.Coset.Hecke

open LanglandsBCLocal.Compact
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Level G)

abbrev averageAt := project (ρ := action K.val) (smooth K.val) K.val.toSubgroup K.property

def averageEnd : Space K →+ End K where
  toFun x := extend K.val (ρ := action K.val)
    (projectFixed (ρ := action K.val) (smooth K.val) (K := K.val.toSubgroup)
      K.property ((action K.val).asModuleEquiv x))
  map_zero' := detect K.val (by rw [extendDelta, map_zero, map_zero]; rfl)
  map_add' x y := detect K.val (by
    rw [extendDelta, addDelta K, extendDelta, extendDelta, map_add, map_add])

theorem averageDelta (x : Space K) :
    averageEnd K x (delta K.val) = averageAt K ((action K.val).asModuleEquiv x) :=
  extendDelta _ _

theorem compression : Compression (averageEnd K) := by
  constructor
  · apply detect K.val
    rw [averageDelta]
    exact projectConst (ρ := action K.val) (smooth K.val) (K := K.val.toSubgroup)
      K.property LinearMap.id (delta K.val) (delta K.val) (fixed K.val)
  · intro s x
    apply detect K.val
    rw [averageDelta, Representation.IntertwiningMap.mul_apply, averageDelta]
    exact (projectNatural (smooth K.val) (K := K.val.toSubgroup) K.property
      (smooth K.val) s ((action K.val).asModuleEquiv x)).symm
  · intro P x hx
    let Q := P.restrictScalars ℂ
    let f := Q.mkQ.comp (action K.val).asModuleEquiv.symm.toLinearMap
    change (action K.val).asModuleEquiv.symm (averageEnd K x (delta K.val)) ∈ Q
    rw [averageDelta, ← Submodule.Quotient.mk_eq_zero]
    apply projectConst (ρ := action K.val) (smooth K.val)
      (K := K.val.toSubgroup) K.property f
    intro g _
    change Submodule.Quotient.mk
      ((action K.val).asModuleEquiv.symm (action K.val g ((action K.val).asModuleEquiv x))) = _
    rw [Representation.asModuleEquiv_symm_map_rho, LinearEquiv.symm_apply_apply]
    exact (Submodule.Quotient.mk_eq_zero Q).mpr (P.smul_mem _ hx)

def maximalEquiv : {P : KernelLattice K // IsCoatom P} ≃ {S : Ideal (End K)ᵐᵒᵖ // IsCoatom S} :=
  (compression K).equivalence

end LanglandsBCLocal.Coset.Hecke
end

end LanglandsBCKit.LocalInterfaces

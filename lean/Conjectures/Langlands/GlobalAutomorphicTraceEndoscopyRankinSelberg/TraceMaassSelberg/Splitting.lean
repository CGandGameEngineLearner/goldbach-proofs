
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Kernel
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Equiv


noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open scoped MonoidAlgebra InnerProductSpace
open Representation

section Permutation
variable (G X : Type) [Group G] [MulAction G X] [Fintype X]

def toHilbert : (X → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ X :=
  (WithLp.linearEquiv 2 ℂ (X → ℂ)).symm

theorem unitary (g : G) (v w : X → ℂ) :
    ⟪toHilbert X (translations G X g v), toHilbert X (translations G X g w)⟫_ℂ =
      ⟪toHilbert X v, toHilbert X w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Equiv.sum_comp (MulAction.toPerm (β := X) g⁻¹) (fun x => ⟪v x, w x⟫_ℂ)

/-- Orthogonal complement after transporting the counting inner product. -/
theorem permutation_semisimple : IsSemisimpleRepresentation (translations G X) := by
  constructor
  intro W
  let e := (Submodule.orderIsoMapComap (toHilbert X).symm).symm
  let U := e W.toSubmodule
  let L := e.symm Uᗮ
  have aux (w : X → ℂ) : w ∈ L ↔ ∀ v ∈ W.toSubmodule,
      ⟪toHilbert X v, toHilbert X w⟫_ℂ = 0 := by
    have hw : w ∈ L ↔ toHilbert X w ∈ Uᗮ := by
      change w ∈ Submodule.map (toHilbert X).symm.toLinearMap Uᗮ ↔ _
      constructor
      · rintro ⟨y,hy,rfl⟩
        simpa using hy
      · exact fun h => ⟨_,h,(toHilbert X).symm_apply_apply _⟩
    rw [hw, Submodule.mem_orthogonal]
    constructor
    · exact fun h v hv => h _ (show (toHilbert X).symm (toHilbert X v) ∈ W.toSubmodule by
        simpa using hv)
    · intro h u hu
      simpa using h ((toHilbert X).symm u) hu
  have invL (g : G) (w : X → ℂ) (hw : w ∈ L) : translations G X g w ∈ L := by
    rw [aux] at hw ⊢
    intro v hv
    have h := hw _ (W.apply_mem_toSubmodule g⁻¹ hv)
    rw [← unitary G X g, self_inv_apply] at h
    exact h
  have hc : IsCompl W.toSubmodule L := by
    apply e.isCompl_iff.mpr
    rw [show e L = Uᗮ from e.apply_symm_apply _]
    exact Submodule.isCompl_orthogonal U
  exact ⟨⟨L,invL⟩, IsCompl.of_eq (Subrepresentation.toSubmodule_injective hc.inf_eq_bot)
    (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩
end Permutation

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)

/-- Internal simple submodules and an equivariant direct-product chart.
There is no character or trace identity among the fields. -/
structure Splitting where
  n : ℕ
  summand : Fin n → Submodule ℂ[G] ρ.asModule
  chart : ρ.asModule ≃ₗ[ℂ[G]] ((i : Fin n) → summand i)
  simple : ∀ i, IsSimpleModule ℂ[G] (summand i)

theorem splitting_exists [Module.Finite ℂ V] (h : IsSemisimpleRepresentation ρ) :
    Nonempty (Splitting ρ) := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp h
  have := Module.Finite.of_restrictScalars_finite ℂ ℂ[G] ρ.asModule
  obtain ⟨n,S,e,hs⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp ℂ[G] ρ.asModule
  exact ⟨⟨n,S,e.trans DFinsupp.linearEquivFunOnFintype,hs⟩⟩

namespace Splitting
variable {ρ} (D : Splitting ρ)

abbrev Space (i : Fin D.n) := RestrictScalars ℂ ℂ[G] (D.summand i)

def block (i : Fin D.n) : Representation ℂ G (D.Space i) := ofModule (D.summand i)

theorem irreducible (i : Fin D.n) :
    @Representation.IsIrreducible G ℂ (D.Space i) _ _ _
      (RestrictScalars.module ℂ ℂ[G] (D.summand i)) (D.block i) :=
  (isSimpleModule_iff_irreducible_ofModule _).mp (D.simple i)

def coordinates : V ≃ₗ[ℂ] ((i : Fin D.n) → D.Space i) where
  __ := (ρ.asModuleEquiv.symm.toAddEquiv.trans D.chart.toAddEquiv).trans
    (AddEquiv.piCongrRight fun i => (RestrictScalars.addEquiv ℂ ℂ[G] (D.summand i)).symm)
  map_smul' z v := by
    ext1 i
    change (RestrictScalars.addEquiv ℂ ℂ[G] (D.summand i)).symm
      (D.chart (ρ.asModuleEquiv.symm (z • v)) i) = z • _
    rw [ρ.asModuleEquiv_symm_map_smul, map_smul, Pi.smul_apply, RestrictScalars.smul_def]
    rfl

theorem intertwines (g : G) (v : V) (i : Fin D.n) :
    D.coordinates (ρ g v) i = D.block i g (D.coordinates v i) := by
  change (RestrictScalars.addEquiv ℂ ℂ[G] (D.summand i)).symm
    (D.chart (ρ.asModuleEquiv.symm (ρ g v)) i) = _
  rw [ρ.asModuleEquiv_symm_map_rho, map_smul, Pi.smul_apply,
    ← (D.block i).asAlgebraHom_of]
  unfold block
  rw [ofModule_asAlgebraHom_apply_apply]
  rfl

theorem finite_block [Module.Finite ℂ V] (i : Fin D.n) : Module.Finite ℂ (D.Space i) := by
  have := Module.Finite.equiv D.coordinates
  exact Module.Finite.of_surjective (LinearMap.proj (R := ℂ) (φ := D.Space) i)
    (LinearMap.proj_surjective _)

end Splitting
end LanglandsAutomorphic.TraceMaassSelberg

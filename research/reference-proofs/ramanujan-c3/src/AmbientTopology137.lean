import OrbitFamily137
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def op (m : ℕ) : (End ℂ (Fin m → ℂ)) →* ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) where
  toFun := LinearMap.toContinuousLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

def GLop (m : ℕ) := Units.map (op m)
abbrev analytic (m : ℕ) : TopologicalSpace (End ℂ (Fin m → ℂ))ˣ :=
  TopologicalSpace.induced (GLop m) inferInstance
attribute [local instance] analytic

theorem embedding (m : ℕ) : Topology.IsEmbedding (GLop m) := by
  refine ⟨Topology.IsInducing.induced _,fun x y e => Units.ext ?_⟩
  exact congrArg (fun g : ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ))ˣ => g.val.toLinearMap) e

local instance analytic_group : IsTopologicalGroup (End ℂ (Fin m → ℂ))ˣ := isTopologicalGroup_induced (GLop m)
local instance analytic_t2 : T2Space (End ℂ (Fin m → ℂ))ˣ := (embedding m).t2Space

theorem analytic_coeff (l : Dual ℂ (End ℂ (Fin m → ℂ))) : Continuous fun u : (End ℂ (Fin m → ℂ))ˣ => l u.val := by
  let e : (End ℂ (Fin m → ℂ)) ≃ₗ[ℂ] ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) := LinearMap.toContinuousLinearMap
  exact (l.comp e.symm.toLinearMap).continuous_of_finiteDimensional.comp
    (Units.continuous_val.comp (embedding m).continuous)

#print axioms analytic_coeff
#print axioms analytic_t2

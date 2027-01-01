import PolarCost139
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


variable {L : Type} [Group L] (ρ : L →* (Matrix (Fin d) (Fin d) ℂ))

variable [TopologicalSpace L] [IsTopologicalGroup L]
def paired (u : L) := (ρ u,dualRep ρ u)

def PolarModel (L : Type) [Group L] [TopologicalSpace L] : Prop :=
  ∃ (d : ℕ) (f : L →* (Matrix (Fin d) (Fin d) ℂ)),
    Topology.IsClosedEmbedding (paired f) ∧ ∀ u, ∃ p, PolarStep f u p

omit [IsTopologicalGroup L] in
theorem polar_metric (he : Topology.IsClosedEmbedding (paired ρ))
    (hp : ∀ u, ∃ p, PolarStep ρ u p) : MetricInput (cost ρ) := by
  have hc : Continuous (cost ρ) := ((energy_cont d).comp he.continuous.fst).add
    ((energy_cont d).comp he.continuous.snd)
  refine ⟨hc,fun _ => add_nonneg (energy_nonneg _) (energy_nonneg _),?_,_,polar_midpoint ρ hp⟩
  intro c
  have hk := he.isCompact_preimage ((energy_compact (d := d) c).prod (energy_compact c))
  apply hk.of_isClosed_subset (isClosed_le hc continuous_const)
  intro x hx
  change energy (ρ x) + energy (dualRep ρ x) ≤ c at hx
  exact ⟨(le_add_of_nonneg_right (energy_nonneg _)).trans hx,
    (le_add_of_nonneg_left (energy_nonneg _)).trans hx⟩

theorem polar_target (h : PolarModel L) : CommonTarget L := by
  obtain ⟨n,f,hf,hp⟩ := h
  exact common_target _ (polar_metric f hf hp)

#print axioms polar_target

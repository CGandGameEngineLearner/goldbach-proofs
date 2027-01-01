import Decay158
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {k : Type} [Field k] [TopologicalSpace k] {D : Disc k} {W : Weights r I}

structure RootChart (D : Disc k) (W : Weights r I) (N : Type) [Group N] [TopologicalSpace N] where
  coord : N ≃ₜ (I → k)
  origin : coord 1 = 0
  U : Subgroup N
  integral : ∀ g, g ∈ U ↔ ∀ i, coord g i ∈ D.O
  tor : Lattice r → N ≃ₜ* N
  scale : ∀ a g i, coord (tor a g) i = D.p ^ W.weight i a * coord g i

namespace RootChart
variable (R : RootChart D W N)

theorem preimage : (R.U : Set N) = R.coord ⁻¹' Set.univ.pi (fun _ => (D.O : Set k)) := by
  ext g
  simp [R.integral,Set.mem_pi]

theorem compact : IsCompact (R.U : Set N) := by
  rw [R.preimage]
  exact R.coord.isCompact_preimage.mpr (isCompact_univ_pi fun _ => D.cmp)

theorem opened [Finite I] : IsOpen (R.U : Set N) := by
  rw [R.preimage]
  exact (isOpen_set_pi (Set.finite_univ) (fun _ _ => D.op)).preimage R.coord.continuous

theorem stable (g : N) (hg : g ∈ R.U) : R.tor W.dominant g ∈ R.U := by
  apply (R.integral _).mpr
  intro i
  rw [R.scale]
  exact D.O.mul_mem (D.positive_mem (W.strict i)) ((R.integral g).mp hg i)

#print axioms compact
#print axioms opened
#print axioms stable

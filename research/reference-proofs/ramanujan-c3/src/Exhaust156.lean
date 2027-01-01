import Shift156
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N] [MeasurableSpace N]

variable [TopologicalSpace N]
structure Exhaust (C : Chart r N Q E) where
  H : ℕ → Subgroup N
  compact : ∀ k, IsCompact (H k : Set N)
  big : ∀ S : Set N, IsCompact S → ∀ᶠ k in atTop, S ⊆ (H k : Set N)
  mass : ∀ k, 0 < C.μ.real (H k)
  openFiber : ∀ a q, IsOpen ((C.proj a) ⁻¹' {q})
  stabilizer : ∀ a, ∃ S : Set N, IsCompact S ∧
    ∀ g h, C.proj a g = C.proj a h → g⁻¹*h ∈ S

namespace Exhaust
variable {C : Chart r N Q E} (X : Exhaust C)

theorem finite_points (k : ℕ) (a : Lattice r) : (C.points (X.H k) a).Finite := by
  obtain ⟨s,hs⟩ := (X.compact k).elim_finite_subcover
    (fun q => (C.proj a) ⁻¹' {q}) (X.openFiber a)
    (fun g _ => mem_iUnion.mpr ⟨C.proj a g,rfl⟩)
  apply s.finite_toSet.subset
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨q,hq,e⟩ := mem_iUnion₂.mp (hs hg)
  rw [show C.proj a g = q from e]
  exact hq

theorem fits (D : Finset (Lattice r)) : ∀ᶠ k in atTop, C.Fits (X.H k) D := by
  unfold Chart.Fits
  apply (eventually_all_finset D).mpr
  intro a _
  obtain ⟨S,hS,ht⟩ := X.stabilizer a
  filter_upwards [X.big S hS] with k hk
  refine ⟨X.finite_points k a,?_⟩
  intro g h e hg
  simpa using (X.H k).mul_mem hg (hk (ht g h e))

theorem contains (D : Finset (Lattice r)) (b : Lattice r → N) :
    ∀ᶠ k in atTop, ∀ a ∈ D, b a ∈ X.H k := by
  apply (eventually_all_finset D).mpr
  intro a _
  filter_upwards [X.big {b a} isCompact_singleton] with k hk
  exact hk (mem_singleton _)

#print axioms fits
#print axioms contains

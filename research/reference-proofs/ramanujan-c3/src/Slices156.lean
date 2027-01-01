import BoxConsequence155
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N] [MeasurableSpace N]

structure Chart (r : ℕ) (N Q E : Type) [Group N] [MeasurableSpace N]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  μ : Measure N
  ht : Q → Lattice r
  proj : Lattice r → N → Q
  rep : Q → N
  level : ∀ a g, ht (proj a g) = a
  section_eq : ∀ q, proj (ht q) (rep q) = q
  amp : Q → ℂ
  fiber : ∀ a q, ht q = a → μ.real ((proj a) ⁻¹' {q}) = ‖amp q‖^2
  meas : ∀ a q, MeasurableSet ((proj a) ⁻¹' {q})
  axis : Q → E
  read : E →ₗ[ℂ] (Q → ℂ)
  inj : Function.Injective read
  at_axis : ∀ p q, read (axis p) q = if p = q then 1 else 0
  orth : ∀ p q, p ≠ q → ⟪axis p,axis q⟫_ℂ = 0
  unit : ∀ p, ‖axis p‖ = 1

namespace Chart
variable (C : Chart r N Q E) (H : Subgroup N)
def points (a : Lattice r) := C.proj a '' (H : Set N)
def stable (a : Lattice r) := ∀ g h, C.proj a g = C.proj a h → g ∈ H → h ∈ H
def cells (a : Lattice r) : Finset Q :=
  if h : (C.points H a).Finite then h.toFinset else ∅

theorem cell_iff {a : Lattice r} (hf : (C.points H a).Finite) (hs : C.stable H a) (q : Q) :
    q ∈ C.cells H a ↔ C.ht q = a ∧ C.rep q ∈ H := by
  rw [cells,dite_eq_left hf,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨C.level _ _,hs g _ ?_ hg⟩
    have e := C.section_eq (C.proj a g)
    rw [C.level] at e
    exact e.symm
  · rintro ⟨rfl,hq⟩
    exact ⟨_,hq,C.section_eq q⟩

#print axioms cell_iff

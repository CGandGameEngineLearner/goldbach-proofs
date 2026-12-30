import SatakeMap161
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G) [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

def double (a : Lattice r) : Set (G ⧸ A.K) :=
  (fun k => (↑(k * A.t a) : G ⧸ A.K)) '' (A.K : Set G)

include ho hc in
theorem finite_double (a : Lattice r) : (A.double a).Finite := by
  let f := fun k : G => (↑(k * A.t a) : G ⧸ A.K)
  let U := fun q : G ⧸ A.K => f ⁻¹' ({q} : Set (G ⧸ A.K))
  have hu (q) : IsOpen (U q) := by
    have e : U q = (fun k => q.out⁻¹ * (k*A.t a)) ⁻¹' (A.K : Set G) := by
      ext k
      change (↑(k*A.t a) : G ⧸ A.K) = q ↔ q.out⁻¹ * (k*A.t a) ∈ A.K
      rw [← QuotientGroup.eq,show (↑q.out : G ⧸ A.K) = q from Quotient.out_eq q,eq_comm]
    rw [e]
    exact ho.preimage (by fun_prop)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U hu (fun k _ => mem_iUnion.mpr ⟨f k,rfl⟩)
  apply s.finite_toSet.subset
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨q,hq,h⟩ := mem_iUnion₂.mp (hs hk)
  change f k ∈ s
  rw [show f k = q from h];exact hq

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem double_move (a : Lattice r) {k : G} (hk : k ∈ A.K) {q : G ⧸ A.K}
    (hq : q ∈ A.double a) : k • q ∈ A.double a := by
  obtain ⟨b,hb,rfl⟩ := hq
  refine ⟨k*b,A.K.mul_mem hk hb,?_⟩
  change (↑(k*b*A.t a) : G ⧸ A.K) = _
  rw [mul_assoc]
  rfl

#print axioms finite_double
#print axioms double_move

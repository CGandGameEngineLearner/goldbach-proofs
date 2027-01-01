import StarConsequence162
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

def orbitK (g : G) : Set (G ⧸ A.K) :=
  (fun k => (↑(k * g) : G ⧸ A.K)) '' (A.K : Set G)

include ho hc in
theorem finite_orbitK (g : G) : (A.orbitK g).Finite := by
  let f := fun k : G => (↑(k * g) : G ⧸ A.K)
  let U := fun q : G ⧸ A.K => f ⁻¹' ({q} : Set (G ⧸ A.K))
  have hu (q) : IsOpen (U q) := by
    have e : U q = (fun k => q.out⁻¹ * (k*g)) ⁻¹' (A.K : Set G) := by
      ext k
      change (↑(k*g) : G ⧸ A.K) = q ↔ q.out⁻¹ * (k*g) ∈ A.K
      rw [← QuotientGroup.eq,show (↑q.out : G ⧸ A.K) = q from Quotient.out_eq q,eq_comm]
    rw [e]
    exact ho.preimage (by fun_prop)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U hu (fun k _ => mem_iUnion.mpr ⟨f k,rfl⟩)
  apply s.finite_toSet.subset
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨q,hq,h⟩ := mem_iUnion₂.mp (hs hk)
  change f k ∈ s
  rw [show f k = q from h];exact hq


def inverseValue (b : A.bi) (q : G ⧸ A.K) := star (b.val (↑(q.out⁻¹)))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem inv_mk (b : A.bi) (g : G) : A.inverseValue b ↑g = star (b.val (↑(g⁻¹))) := by
  obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul A.K g
  rw [inverseValue,hk,mul_inv_rev]
  exact congrArg star (b.property k.val⁻¹ (A.K.inv_mem k.property) (↑g⁻¹))

include ho hc in
theorem inv_finite (b : A.bi) : (Function.support (A.inverseValue b)).Finite := by
  have h := b.val.support.finite_toSet.biUnion
    (fun q _ => A.finite_orbitK ho hc q.out⁻¹)
  apply h.subset
  intro q hq
  have hm : (↑(q.out⁻¹) : G ⧸ A.K) ∈ b.val.support := by
    rw [Finsupp.mem_support_iff]
    intro e
    exact hq (by rw [inverseValue,e,star_zero])
  refine mem_iUnion₂.mpr ⟨_,hm,?_⟩
  obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul A.K q.out⁻¹
  refine ⟨k.val,k.property,?_⟩
  simp only [hk,mul_inv_rev,inv_inv,mul_inv_cancel_left]
  exact Quotient.out_eq q

#print axioms inv_finite
#print axioms inv_mk

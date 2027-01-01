import CentralConsequence168
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical

namespace CompactLevel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* End ℂ E) (K : Subgroup G)

theorem finite_orbit (hk : IsCompact (K : Set G))
    (hs : ∀ x : E, IsOpen {g : G | π g x = x}) (v : E) :
    ((fun g => π g v) '' (K : Set G)).Finite := by
  let U := fun a => {g : G | π g v = π a v}
  have ho (a : G) : IsOpen (U a) := by
    have e : U a = (fun g => a⁻¹ * g) ⁻¹' {g : G | π g v = v} := by
      ext g
      change π g v = π a v ↔ π (a⁻¹*g) v = v
      constructor
      · intro he
        rw [map_mul,mul_apply_eq_comp,he,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]
        rfl
      · intro he
        calc
          π g v = π a (π (a⁻¹*g) v) := by rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left]
          _ = π a v := by rw [he]
    rw [e]
    exact (hs v).preimage (continuous_const.mul continuous_id)
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U ho (fun a _ => mem_iUnion.mpr ⟨a,rfl⟩)
  apply (s.finite_toSet.image (fun g => π g v)).subset
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨g,hg,he⟩ := mem_iUnion₂.mp (hs ha)
  exact ⟨g,hg,Eq.symm he⟩
#print axioms finite_orbit

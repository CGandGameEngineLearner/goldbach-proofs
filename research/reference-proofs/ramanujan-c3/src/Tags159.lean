import Base159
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
variable (A : Iw F G)

theorem idx_right (g : G) (z : A.Z) (k : A.K) : A.idx (g*z.val*k.val) = A.idx g := by
  have he : g*z.val*k.val = A.point (A.parts g).n (A.parts g).a *
      ((A.parts g).z*z).val * ((A.parts g).k*k).val := by
    conv => lhs; rw [(A.parts g).eq]
    rw [mul_assoc _ (A.parts g).k.val,A.comm z,Subgroup.coe_mul,Subgroup.coe_mul]
    simp only [mul_assoc]
  exact (A.spec he).1

theorem recover (g : G) (q : F.Index) (b : G) (z : A.Z) (k : A.K)
    (he : A.base q*g = A.base (A.idx (A.base q*g))*z.val*k.val)
    (hb : g*b⁻¹*k.val*g⁻¹ ∈ A.K) :
    A.idx (A.base (A.idx (A.base q*g))*b*g⁻¹) = q := by
  rw [← A.idx_right _ z ⟨_,hb⟩]
  refine Eq.trans (congrArg A.idx ?_) (A.base_idx q)
  change _ * z.val * (g*b⁻¹*k.val*g⁻¹) = _
  rw [A.comm z]
  have h' : A.base q = z.val * A.base (A.idx (A.base q*g))*k.val*g⁻¹ := by
    rw [← A.comm z,← he,mul_inv_cancel_right]
  exact Eq.trans (by group) h'.symm

variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem tags (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G)) (g : G) :
    ∃ s : Finset G, ∀ k ∈ A.K, ∃ b ∈ s, g*b⁻¹*k*g⁻¹ ∈ A.K := by
  let U := fun b : G => {k : G | g*b⁻¹*k*g⁻¹ ∈ A.K}
  have hu : ∀ b, IsOpen (U b) := fun b => ho.preimage (show Continuous
    (fun k => g*b⁻¹*k*g⁻¹) by fun_prop)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U hu (fun k _ =>
    mem_iUnion.mpr ⟨k,by change g*k⁻¹*k*g⁻¹ ∈ A.K; simp⟩)
  refine ⟨s,?_⟩
  intro k hk
  obtain ⟨b,hb,he⟩ := mem_iUnion₂.mp (hs hk)
  exact ⟨b,hb,he⟩

#print axioms recover
#print axioms tags

import Orbit169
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

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem average (hu : IsUnitaryAction π) (v : E)
    (hf : ((fun g => π g v) '' (K : Set G)).Finite) :
    ∃ z : E, (∀ k ∈ K, π k z = z) ∧
      (∀ R : End ℂ E, (∀ a, Commute R (π a)) → R v = v → R z = z) ∧
      ∀ R : End ℂ E, (∀ a, Commute R (π a)) →
        ∀ x : E, (∀ k ∈ K, π k x = x) → ⟪x,R z⟫_ℂ = ⟪x,R v⟫_ℂ := by
  let s := hf.toFinset
  have mem (x : E) : x ∈ s ↔ ∃ g ∈ K, π g v = x := hf.mem_toFinset
  have hn : s.Nonempty := ⟨π 1 v,(mem _).mpr ⟨1,K.one_mem,rfl⟩⟩
  have hp : (s.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hn
  refine ⟨(s.card : ℂ)⁻¹ • ∑ x ∈ s, x,?_,?_,?_⟩
  · intro k hk
    rw [map_smul,map_sum]
    congr 1
    apply Finset.sum_bij (fun x _ => π k x)
    · intro x hx
      obtain ⟨g,hg,rfl⟩ := (mem x).mp hx
      exact (mem _).mpr ⟨k*g,K.mul_mem hk hg,by rw [map_mul,mul_apply_eq_comp]⟩
    · intro x _ y _ e
      have h := congrArg (π k⁻¹) e
      simp only [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one] at h
      exact h
    · intro x hx
      obtain ⟨g,hg,rfl⟩ := (mem x).mp hx
      exact ⟨π (k⁻¹*g) v,(mem _).mpr ⟨_,K.mul_mem (K.inv_mem hk) hg,rfl⟩,
        by rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left]⟩
    · intros; rfl
  · intro R hc he
    rw [map_smul,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨g,hg,rfl⟩ := (mem x).mp hx
    rw [← mul_apply_eq_comp,(hc g).eq,mul_apply_eq_comp,he]
  · intro R hc x hx
    rw [map_smul,map_sum,inner_smul_right,inner_sum]
    have he (y) (hy : y ∈ s) : ⟪x,R y⟫_ℂ = ⟪x,R v⟫_ℂ := by
      obtain ⟨k,hk,rfl⟩ := (mem y).mp hy
      rw [← mul_apply_eq_comp,(hc k).eq,mul_apply_eq_comp]
      simpa only [hx k hk] using hu k x (R v)
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hp]
#print axioms average

import Matrix166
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

attribute [local instance] Gauge.norm Gauge.ultra
namespace Gauge
variable {A : Iw F G} (R : A.Gauge)

theorem tor_inv (a : Lattice r) : A.t (-a) = (A.t a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← A.add,neg_add_cancel,A.zero]

theorem ends {a b : Lattice r} {z : A.Z} {n : N} {k l : A.K}
    (he : A.inc n * (A.t b * z.val) = k.val * A.t a * l.val) :
    R.level b z ≤ R.top a ∧ R.level (-b) z⁻¹ ≤ R.top (-a) := by
  constructor
  · obtain ⟨i,hi⟩ := R.top_witness b
    have h := R.double_bound a k l i i
    rw [← he,map_mul,R.tor,Matrix.mul_diagonal,R.unip,one_mul,R.size,
      zpow_le_zpow_iff_right₀ R.large] at h
    rw [level,hi]
    exact h
  · have ei : (A.t (-b) * (z⁻¹ : A.Z).val) * A.inc n⁻¹ =
        (l⁻¹ : A.K).val * A.t (-a) * (k⁻¹ : A.K).val := by
      rw [tor_inv,tor_inv,A.comm (z⁻¹),map_inv,Subgroup.coe_inv,Subgroup.coe_inv,Subgroup.coe_inv,
        ← mul_inv_rev,← mul_inv_rev,he,mul_inv_rev,mul_inv_rev,mul_assoc]
    obtain ⟨i,hi⟩ := R.top_witness (-b)
    have h := R.double_bound (-a) l⁻¹ k⁻¹ i i
    rw [← ei,map_mul,R.tor,Matrix.diagonal_mul,R.unip,mul_one,R.size,
      zpow_le_zpow_iff_right₀ R.large] at h
    rw [level,hi]
    exact h
#print axioms ends

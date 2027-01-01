import Extremes166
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

theorem width_comparison {a b : Lattice r} {z : A.Z} {n : N} {k l : A.K}
    (he : A.inc n * (A.t b * z.val) = k.val * A.t a * l.val) :
    R.width b ≤ R.width a ∧ (R.width b = R.width a → R.level b z = R.level a 1) := by
  obtain ⟨h₁,h₂⟩ := R.ends he
  have ha := R.width_int a
  have hb := R.width_int b
  unfold level at *
  rw [map_inv,toAdd_inv] at h₂
  rw [map_one,toAdd_one]
  omega
#print axioms width_comparison

end Gauge

theorem decompose_double (a : Lattice r) (q : G ⧸ A.K) (hq : q ∈ A.double a) :
    ∃ k l : A.K, A.inc (A.parts q.out).n * (A.t (A.degree q) * (A.parts q.out).z.val) =
      k.val * A.t a * l.val := by
  obtain ⟨k,hk,hq⟩ := hq
  obtain ⟨m,hm⟩ := QuotientGroup.mk_out_eq_mul A.K (k*A.t a)
  change (↑(k * A.t a) : G ⧸ A.K) = q at hq
  rw [hq] at hm
  let H := A.parts q.out
  refine ⟨⟨k,hk⟩,m*H.k⁻¹,?_⟩
  change A.inc H.n * (A.t H.a * H.z.val) = k * A.t a * (m*H.k⁻¹).val
  have e : q.out = A.inc H.n * A.t H.a * H.z.val * H.k.val := H.eq
  rw [Subgroup.coe_mul,Subgroup.coe_inv,← mul_assoc,← mul_assoc,← hm]
  exact (mul_inv_eq_iff_eq_mul.mpr e).symm
#print axioms decompose_double

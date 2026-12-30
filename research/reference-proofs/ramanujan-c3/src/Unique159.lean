import IW159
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
theorem comm (z : A.Z) (g : G) : g*z.val = z.val*g :=
  Subgroup.mem_center_iff.mp (A.central z.property) g

theorem zero : A.t 0 = 1 := by
  exact mul_left_cancel (a := A.t 0) (by rw [← A.add,zero_add,mul_one])

theorem unique {n m : N} {a b : Lattice r} {z w : A.Z} {k l : A.K}
    (he : A.point n a * z.val * k.val = A.point m b * w.val * l.val) :
    F.proj a n = F.proj b m ∧ A.χ z = A.χ w := by
  have e : (A.point n a)⁻¹ * A.point m b = (z*w⁻¹).val * (k*l⁻¹).val := by
    apply (inv_mul_eq_iff_eq_mul).mpr
    have h : A.point n a * z.val * k.val * (l.val)⁻¹ * (w.val)⁻¹ = A.point m b := by
      rw [he,mul_inv_cancel_right,mul_inv_cancel_right]
    rw [← h]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv]
    rw [mul_assoc (A.point n a * z.val) k.val, mul_assoc (A.point n a * z.val),
      show k.val*l.val⁻¹*w.val⁻¹ = w.val⁻¹*(k.val*l.val⁻¹) from A.comm (w⁻¹) _]
    simp only [mul_assoc]
  rw [A.diff] at e
  obtain ⟨hab,hu⟩ := A.separate _ _ _ _ e
  have hk := A.integral _ hu
  have hz : (z*w⁻¹).val ∈ A.K := by
    change A.inc _ * A.t (b-a) = _ at e
    rw [hab,A.zero,mul_one] at e
    rw [eq_mul_inv_iff_mul_eq.mpr e.symm]
    exact A.K.mul_mem hk (A.K.inv_mem (k*l⁻¹).property)
  have hc := A.unram _ hz
  rw [map_mul,map_inv,mul_inv_eq_one] at hc
  obtain rfl := sub_eq_zero.mp hab
  exact ⟨(F.same _ _ _).mpr hu,hc⟩

#print axioms unique

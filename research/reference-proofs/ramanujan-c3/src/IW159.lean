import RootConsequence158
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

structure Iw (F : Horosphere r N) (G : Type) [Group G] where
  K : Subgroup G
  Z : Subgroup G
  central : Z ≤ Subgroup.center G
  χ : Z →* ℂˣ
  unit : ∀ z, ‖(χ z : ℂ)‖ = 1
  unram : ∀ z : Z, z.val ∈ K → χ z = 1
  inc : N →* G
  t : Lattice r → G
  add : ∀ a b, t (a+b) = t a * t b
  tor : ∀ a n, t a * inc n = inc (F.tor a n) * t a
  integral : ∀ n ∈ F.D.U, inc n ∈ K
  separate : ∀ n a (z : Z) (k : K), inc n * t a = z.val * k.val → a = 0 ∧ n ∈ F.D.U
  cover : ∀ g : G, ∃ (n : N) (a : Lattice r) (z : Z) (k : K), g = inc n * t a * z.val * k.val

namespace Iw
variable (A : Iw F G)
def point (n : N) (a : Lattice r) := A.inc n * A.t a

theorem prod (n m : N) (a b : Lattice r) :
    A.point n a * A.point m b = A.point (n * F.tor a m) (a+b) := by
  unfold point
  rw [A.add,map_mul,← mul_assoc, mul_assoc (A.inc n),A.tor]
  simp only [mul_assoc]

theorem diff (n m : N) (a b : Lattice r) :
    (A.point n a)⁻¹ * A.point m b = A.point ((F.tor a).symm (n⁻¹*m)) (b-a) := by
  apply (inv_mul_eq_iff_eq_mul).mpr
  rw [A.prod,ContinuousMulEquiv.apply_symm_apply,mul_inv_cancel_left,add_sub_cancel]

#print axioms prod
#print axioms diff

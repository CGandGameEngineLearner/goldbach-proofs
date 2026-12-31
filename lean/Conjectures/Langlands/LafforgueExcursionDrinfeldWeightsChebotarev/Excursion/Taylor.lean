
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
namespace LFInfra.Excursion
variable {K G : Type*} [Field K] [Group G]

/-- Taylor's degree-two trace relation, with the determinant specified by Newton. -/
structure Pseudo2 (K G : Type*) [Field K] [Group G] where
  t : G → K
  d : G →* K
  one : t 1 = 2
  cyc : ∀ x y, t (x*y) = t (y*x)
  newton : ∀ x, 2 * d x = t x ^ 2 - t (x*x)
  cubic : ∀ x y z, t (x*y*z) + t (y*x*z) =
    t x * t (y*z) + t y * t (x*z) + (t (x*y) - t x * t y) * t z

namespace Pseudo2
variable (P : Pseudo2 K G)

lemma polar (x y g h : G) :
    P.t (g*x*y*h) + P.t (g*y*x*h) = P.t x * P.t (g*y*h) +
    P.t y * P.t (g*x*h) + (P.t (x*y) - P.t x * P.t y) * P.t (g*h) := by
  have c := P.cubic x y (h*g)
  simp only [← mul_assoc] at c
  rw [P.cyc _ g, P.cyc _ g, P.cyc (y*h) g, P.cyc (x*h) g, P.cyc h g] at c
  simpa only [mul_assoc] using c

lemma chTrace [CharZero K] (x g h : G) :
    P.t (g*x*x*h) - P.t x * P.t (g*x*h) + P.d x * P.t (g*h) = 0 := by
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by simp)
  linear_combination P.polar x x g h + P.t (g*h) * P.newton x

theorem twoLeg [CharZero K] (g h : G) :
    P.t (g*h) + P.t (g*h⁻¹) * P.d h = P.t g * P.t h := by
  have a := P.chTrace h (g*h⁻¹) 1
  simp only [inv_mul_cancel_right, mul_one] at a
  linear_combination a

/-- The cyclic translate module detects the trace radical. -/
def space : Submodule K (G → K) :=
  Submodule.span K (Set.range fun h : G => fun x : G => P.t (x*h))

lemma stable (g : G) (v : P.space) : (fun x => v.val (x*g)) ∈ P.space := by
  obtain ⟨v,hv⟩ := v
  change (fun x => v (x*g)) ∈ P.space
  induction hv using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    exact Submodule.subset_span ⟨g*a, by simp [mul_assoc]⟩
  | zero => exact P.space.zero_mem
  | add _ _ _ _ a b => exact P.space.add_mem a b
  | smul c _ _ a => exact P.space.smul_mem c a

def action : Representation K G P.space where
  toFun g := {
    toFun v := ⟨fun x => v.val (x*g), P.stable g v⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (funext fun x => congrArg v.val (mul_one x))
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (funext fun x => congrArg v.val (mul_assoc x g h).symm)

/-- Cayley–Hamilton in the faithful action of the trace quotient. -/
theorem cayleyHamilton [CharZero K] (g : G) :
    P.action g ^ 2 - P.t g • P.action g + P.d g • (1 : Module.End K P.space) = 0 := by
  rw [pow_two]
  apply LinearMap.ext
  rintro ⟨v,hv⟩
  apply Subtype.ext
  funext x
  change v (x*g*g) - P.t g * v (x*g) + P.d g * v x = 0
  induction hv using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    exact P.chTrace g x a
  | zero => simp
  | add _ _ _ _ a b =>
    simp only [Pi.add_apply]
    linear_combination a + b
  | smul c _ _ a =>
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * a

end Pseudo2
end LFInfra.Excursion

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

section
open Finset
namespace DigammaPositive

variable {I R : Type*} {a b : R → I} {c : R → ℚ}

def edges (a b : R → I) (c : R → ℚ) (x : I → ℚ) : Prop :=
  ∀ i, x (a i) = c i * x (b i)

theorem replace_row (positive : ∀ i, 0 ≤ c i) (row : (I → ℚ) →ₗ[ℚ] ℚ)
    (unique : ∀ x, edges a b c x → row x = 0 → x = 0)
    (s : Finset I) (covered : ∀ x, (∀ i ∈ s, x i = 0) → row x = 0)
    (x : I → ℚ) (h : edges a b c x) (hs : ∑ i ∈ s, x i = 0) : x = 0 := by
  by_cases zero : row x = 0
  · exact unique x h zero
  let y : I → ℚ := fun i => |x i|
  have hy : edges a b c y := by
    intro i
    simp only [y, h i, abs_mul, abs_of_nonneg (positive i)]
  have eq : row x • y - row y • x = 0 := by
    apply unique
    · intro i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h i, hy i]
      ring
    · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have each (i : I) : row x * y i = row y * x i := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (sub_eq_zero.mp eq) i
  have sumy : ∑ i ∈ s, y i = 0 := by
    apply (mul_eq_zero.mp (show row x * ∑ i ∈ s, y i = 0 from ?_)).resolve_left zero
    rw [mul_sum]
    simp_rw [each]
    rw [← mul_sum, hs, mul_zero]
  apply unique x h
  apply covered
  intro i hi
  exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (x j))).mp sumy i hi)

end DigammaPositive
end

theorem Conjectures.ArxivProblems.PositiveRatioRowReplacement :
  (by
  classical
  exact ∀ (I R : Type) (a b : R → I) (c : R → ℚ), (∀ i, 0 ≤ c i) →
    ∀ row : (I → ℚ) →ₗ[ℚ] ℚ,
    (∀ x : I → ℚ, (∀ i, x (a i) = c i * x (b i)) → row x = 0 → x = 0) →
    ∀ s : Finset I, (∀ x : I → ℚ, (∀ i ∈ s, x i = 0) → row x = 0) →
    ∀ x : I → ℚ, (∀ i, x (a i) = c i * x (b i)) → (∑ i ∈ s, x i) = 0 → x = 0) := by
  intro I R a b c hc row unique s cover x edges total
  exact DigammaPositive.replace_row (a:=a) (b:=b) hc row unique s cover x edges total

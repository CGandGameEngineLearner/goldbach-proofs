import Conjectures.ArxivProblems.HoweRigidTwo.Moments
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp

/-!
Real quadratic character sums. The substitution (x-1)/(x+1) sends the
punctured field to the complement of 1 and preserves the quadratic character
of x²-1. This gives the exact centering required in the long-divisor range.
-/
open Finset
open scoped BigOperators Classical
namespace RigidTwo.Symbols
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def chi (x : ZMod p) : ℝ := (quadraticChar (ZMod p) x : ℤ)

@[simp] theorem at_zero : chi (0 : ZMod p) = 0 := by simp [chi]
@[simp] theorem at_one : chi (1 : ZMod p) = 1 := by simp [chi]

theorem mul (x y : ZMod p) : chi (x*y) = chi x * chi y := by simp [chi,map_mul]

theorem square {x : ZMod p} (hx : x ≠ 0) : chi (x^2) = 1 := by
  simp [chi,quadraticChar_sq_one' hx]

theorem abs_le (x : ZMod p) : |chi x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rcases quadraticChar_dichotomy hx with h|h <;> simp [chi,h]

theorem prime_sum (hp : p ≠ 2) : ∑ x : ZMod p, chi x = 0 := by
  have h : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).trans_ne hp
  unfold chi
  rw [← Int.cast_sum, quadraticChar_sum_zero h, Int.cast_zero]

theorem range_sum (h : ZMod p → ℝ) :
    ∑ n ∈ range p, h (n : ZMod p) = ∑ x : ZMod p, h x := by
  refine sum_bij (fun n _ => (n : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
      ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val he
  · intro x _
    exact ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

theorem polynomial_sum (hp : p ≠ 2) : ∑ x : ZMod p, chi (x^2-1) = -1 := by
  let g (x : ZMod p) := (x-1)/(x+1)
  let A := (univ : Finset (ZMod p)).erase (-1)
  let B := (univ : Finset (ZMod p)).erase 1
  have h2 : (2:ZMod p) ≠ 0 := by
    have hp' : p.Prime := Fact.out
    have h : ¬ p ∣ 2 := fun hh => hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp hh)
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hne (x) (hx : x ∈ A) : x + 1 ≠ 0 := fun he => (mem_erase.mp hx).1
    (eq_neg_of_add_eq_zero_left he)
  have hin : Set.InjOn g ↑A := by
    intro x hx y hy he
    have hh := (div_eq_div_iff (hne x hx) (hne y hy)).mp he
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (2:ZMod p)*(x-y) = 0 from by linear_combination hh)).resolve_left h2
  have him : A.image g = B := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
    · intro x hx
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro he
      have hh := (div_eq_iff (hne x hx)).mp he
      exact h2 (by linear_combination -hh)
    · rw [card_image_of_injOn hin]
      simp [A,B,card_erase_of_mem]
  have hc (x) (hx : x ∈ A) : chi (x^2-1) = chi (g x) := by
    have he : x^2-1 = g x * (x+1)^2 := by
      unfold g
      have h := hne x hx
      field_simp
      ring
    rw [he, mul, square (hne x hx), mul_one]
  have hs : ∑ x ∈ A, chi (x^2-1) = ∑ x ∈ B, chi x := by
    rw [← him, sum_image hin]
    exact sum_congr rfl hc
  rw [← sum_erase_add _ _ (mem_univ (-1 : ZMod p))]
  change (∑ x ∈ A, chi (x^2-1)) + chi ((-1:ZMod p)^2-1) = -1
  rw [hs]
  have hsum := prime_sum hp
  rw [← sum_erase_add _ _ (mem_univ (1 : ZMod p)),at_one] at hsum
  have hb : ∑ x ∈ B, chi x = -1 := eq_neg_of_add_eq_zero_left hsum
  simp [hb]

end
end RigidTwo.Symbols

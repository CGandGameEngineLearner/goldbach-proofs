import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Finset

namespace CrossedDivisor

/-- Bin an ordered pair by its product. -/
def label (x : ℕ × ℕ) : ℕ := x.1 * x.2

/-- Each occupied positive product has at most one factor pair per divisor. -/
theorem fiber_card (S : Finset (ℕ × ℕ)) (n : ℕ) (hn : n ≠ 0) :
    (S.filter fun x => label x = n).card ≤ n.divisors.card := by
  have h : (S.filter fun x => label x = n) ⊆ n.divisorsAntidiagonal := by
    intro x hx
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hx).2, hn⟩
  calc
    _ ≤ n.divisorsAntidiagonal.card := card_le_card h
    _ = n.divisors.card := by rw [← Nat.map_div_right_divisors, card_map]

/-- Grouping a weighted finite set by its positive products costs at most K in squared norm. -/
theorem square_mass (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (K : ℕ)
    (hp : ∀ n ∈ S.image label, n ≠ 0)
    (hK : ∀ n ∈ S.image label, n.divisors.card ≤ K) :
    ∑ n ∈ S.image label, (∑ x ∈ S.filter (fun x => label x = n), w x)^2
      ≤ (K : ℝ) * ∑ x ∈ S, (w x)^2 := by
  calc
    _ ≤ ∑ n ∈ S.image label, (K : ℝ) * ∑ x ∈ S.filter (fun x => label x = n), (w x)^2 := by
      apply sum_le_sum
      intro n hn
      apply (sq_sum_le_card_mul_sum_sq (s := S.filter (fun x => label x = n)) (f := w)).trans
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
      exact_mod_cast (fiber_card S n (hp n hn)).trans (hK n hn)
    _ = _ := by
      rw [← mul_sum]
      rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem label hi)]

/-- The product-bin energy of separable real weights on a rectangle. -/
theorem product_energy (A B : Finset ℕ) (f g : ℕ → ℝ) (K : ℕ)
    (hp : ∀ n ∈ (A ×ˢ B).image label, n ≠ 0)
    (hK : ∀ n ∈ (A ×ˢ B).image label, n.divisors.card ≤ K) :
    ∑ n ∈ (A ×ˢ B).image label,
        (∑ x ∈ (A ×ˢ B).filter (fun x => label x = n), f x.1 * g x.2)^2
      ≤ (K : ℝ) * ((∑ a ∈ A, (f a)^2) * ∑ b ∈ B, (g b)^2) := by
  apply (square_mass (A ×ˢ B) (fun x => f x.1 * g x.2) K hp hK).trans_eq
  congr 1
  simp only [sum_product, mul_pow, sum_mul, mul_sum]
  exact sum_comm

end CrossedDivisor

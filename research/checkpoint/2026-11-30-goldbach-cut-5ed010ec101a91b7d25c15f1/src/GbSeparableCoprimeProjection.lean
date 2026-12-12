import GbActualLargeGcdRegroup
import GbActualFarGramMasks

namespace GoldbachSeparableCoprimeProjection

open OAI.ActualEisensteinCubic GoldbachActualLargeGcdRegroup GoldbachActualFarGramShift
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators

local notation "Id" => Ideal O

/-- After the kernel has separated, the exact coprime projection is a finite
Möbius sum of products with one divisor restriction on each column. -/
theorem coprime_product_eq_mobius (T U : Finset Id) (hT : ∀ A ∈ T, A ≠ 0)
    (a b : Id → ℂ) :
    (∑ p ∈ (T ×ˢ U).filter (fun p => IsCoprime p.1 p.2), a p.1 * star (b p.2)) =
      ∑ D ∈ divisorPool T, (moebius D : ℂ) *
        ((∑ A ∈ T.filter (fun A => D ∣ A), a A) * star (∑ B ∈ U.filter (fun B => D ∣ B), b B)) := by
  rw [Finset.sum_filter, Finset.sum_product]
  have hVal (A : Id) (hA : A ∈ T) (B : Id) :
      (if IsCoprime A B then a A * star (b B) else 0) =
        ∑ D ∈ divisorPool T, if D ∣ A ∧ D ∣ B then (moebius D : ℂ) * (a A * star (b B)) else 0 := by
    have h := coprime_mask T hA (hT A hA) (B := B)
    have h' := congrArg (fun t : ℂ => t * (a A * star (b B))) h
    rw [Finset.sum_mul, Finset.sum_filter] at h'
    simpa only [ite_mul, one_mul, zero_mul] using h'
  calc
    _ = ∑ A ∈ T, ∑ B ∈ U, ∑ D ∈ divisorPool T,
        if D ∣ A ∧ D ∣ B then (moebius D : ℂ) * (a A * star (b B)) else 0 := by
      exact Finset.sum_congr rfl (fun A hA => Finset.sum_congr rfl (fun B _ => hVal A hA B))
    _ = ∑ A ∈ T, ∑ D ∈ divisorPool T, ∑ B ∈ U,
        if D ∣ A ∧ D ∣ B then (moebius D : ℂ) * (a A * star (b B)) else 0 := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ D ∈ divisorPool T, ∑ A ∈ T, ∑ B ∈ U,
        if D ∣ A ∧ D ∣ B then (moebius D : ℂ) * (a A * star (b B)) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro D _
      rw [star_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro A _
      by_cases ha : D ∣ A
      · simp only [ha, true_and, ite_true, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
      · simp [ha]

theorem off_diag_coprime_product_eq_mobius (T U : Finset Id) (hT : ∀ A ∈ T, A ≠ 0)
    (a b : Id → ℂ) (h1 : a 1 * star (b 1) = 0) :
    (∑ p ∈ (T ×ˢ U).filter (fun p => IsCoprime p.1 p.2 ∧ p.1 ≠ p.2), a p.1 * star (b p.2)) =
      ∑ D ∈ divisorPool T, (moebius D : ℂ) *
        ((∑ A ∈ T.filter (fun A => D ∣ A), a A) * star (∑ B ∈ U.filter (fun B => D ∣ B), b B)) := by
  rw [← coprime_product_eq_mobius T U hT a b]
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hcop : IsCoprime p.1 p.2
  · by_cases he : p.1 = p.2
    · obtain ⟨hA, hB⟩ := coprime_equal_ideals_eq_one hcop he
      have hz : a p.1 * star (b p.2) = 0 := by rw [hA, hB, h1]
      simp only [hz, ite_self]
    · simp [hcop, he]
  · simp [hcop]

#print axioms coprime_product_eq_mobius
#print axioms off_diag_coprime_product_eq_mobius

end GoldbachSeparableCoprimeProjection

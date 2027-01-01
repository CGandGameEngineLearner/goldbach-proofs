import Mathlib
namespace SB
theorem dim {k : Type} [Field k] [CharZero k] {n s : ℕ} (hn : 2 ≤ n)
    (r : Fin s → ℕ) (u : ∀ i, Matrix (Fin (2*n)) (Fin (2*r i)) k)
    (v : ∀ i, Matrix (Fin (2*r i)) (Fin (2*n)) k)
    (h : (∑ i, u i * v i) = 1) (h' : ∀ i, v i * u i = 1) :
    0 < s ∧ (∑ i, r i) = n := by
  have tr := congrArg Matrix.trace h
  rw [Matrix.trace_sum, Matrix.trace_one] at tr
  have ht : (∑ i, ((2 * r i : ℕ) : k)) = ((2*n : ℕ) : k) := by
    rw [Fintype.card_fin] at tr
    refine Eq.trans (Finset.sum_congr rfl ?_) tr
    intro i _
    rw [Matrix.trace_mul_comm, h', Matrix.trace_one, Fintype.card_fin]
  have hh : (∑ i, 2 * r i) = 2*n := by exact_mod_cast ht
  rw [← Finset.mul_sum] at hh
  have hs : (∑ i, r i) = n := by omega
  refine ⟨?_,hs⟩
  by_contra! hz
  have he : s = 0 := by omega
  subst s
  simp at hs
  omega
end SB

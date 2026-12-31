import Mathlib
namespace V1Assembly
variable {F M : Type} [Field F] [Group M] {n : ℕ}
  (ν : F → ℤ)
  (mul : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y)
  (add : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν x) (ν y) ≤ ν (x+y))
  (ρ : M →* Matrix (Fin n) (Fin n) F)
def lower (x : M) (z : ℤ) := ∀ i j, ρ x i j ≠ 0 → z ≤ ν (ρ x i j)
include mul add
theorem lowerMul {x y : M} {a b : ℤ} (hx : lower ν ρ x a) (hy : lower ν ρ y b) :
    lower ν ρ (x*y) (a+b) := by
  intro i j
  rw [map_mul,Matrix.mul_apply]
  suffices ∀ s : Finset (Fin n), (∑ k ∈ s, ρ x i k * ρ y k j) ≠ 0 →
      a+b ≤ ν (∑ k ∈ s, ρ x i k * ρ y k j) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    have term (h : ρ x i k * ρ y k j ≠ 0) : a+b ≤ ν (ρ x i k * ρ y k j) := by
      obtain ⟨l,r⟩ := mul_ne_zero_iff.mp h
      rw [mul _ _ l r]
      exact add_le_add (hx i k l) (hy k j r)
    by_cases u : ρ x i k * ρ y k j = 0
    · simpa only [u,zero_add] using ih
    by_cases v : (∑ l ∈ s, ρ x i l * ρ y l j) = 0
    · simpa only [v,add_zero] using term
    intro h
    exact le_trans (le_min (term u) (ih v)) (add _ _ u v h)

theorem exactCartan (D : Subgroup M) (intg : ∀ k ∈ D, lower ν ρ k 0)
    {x t : M} {z : ℤ} (h : ∃ k ∈ D, ∃ l ∈ D, x = k*t*l)
    (ht : lower ν ρ t z ∧ ∃ i j, ρ t i j ≠ 0 ∧ ν (ρ t i j) = z) :
    lower ν ρ x z ∧ ∃ i j, ρ x i j ≠ 0 ∧ ν (ρ x i j) = z := by
  obtain ⟨k,hk,l,hl,rfl⟩ := h
  have step {a b c : M} {u : ℤ} (ha : a ∈ D) (hc : c ∈ D)
      (hb : lower ν ρ b u) : lower ν ρ (a*b*c) u := by
    simpa only [zero_add,add_zero] using lowerMul ν mul add ρ
      (lowerMul ν mul add ρ (intg _ ha) hb) (intg _ hc)
  have bound := step hk hl ht.1
  refine ⟨bound,?_⟩
  by_contra! bad
  have stronger : lower ν ρ (k*t*l) (z+1) := by
    intro i j h
    have := bound i j h
    have := bad i j h
    omega
  have rev := step (D.inv_mem hk) (D.inv_mem hl) stronger
  rw [← mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right] at rev
  obtain ⟨i,j,hij,eq⟩ := ht.2
  have := rev i j hij
  omega
#print axioms exactCartan
end V1Assembly

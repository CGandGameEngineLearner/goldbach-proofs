import Conjectures.CenterManuscripts.GoelMatrixDecision.J09Zeros

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Module
open scoped Classical

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]

theorem height_of_torsion {E : Type} [Field E] [CharZero E] {x : E}
    (h : IsOfFinOrder x) : absLogHeight₁ x = 0 := by
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  have z : (n : ℝ) * absLogHeight₁ x = 0 := by
    rw [← absLogHeight₁_pow, he, absLogHeight₁_one]
  exact (mul_eq_zero.1 z).resolve_left (by positivity)

theorem height_sum {a : ι → K} {s : Finset ι} {H : ℝ} (h : ∀ i ∈ s, absLogHeight₁ (a i) ≤ H) :
    absLogHeight₁ (∑ i ∈ s, a i) ≤ s.card * (H + 1) := by
  induction s using Finset.induction_on with
  | empty => simp [absLogHeight₁_zero]
  | @insert j s hj ih =>
    rw [sum_insert hj, card_insert_of_notMem hj]
    push_cast
    have mid := ih fun i hi ↦ h i (mem_insert_of_mem hi)
    refine (absLogHeight₁_add_le ..).trans ?_
    linarith [h j (mem_insert_self ..), Real.log_two_lt_d9]

theorem torsion_test {x y : K} (hy : y ≠ 0) :
    IsOfFinOrder (x / y) ↔
      x ^ (2 * finrank ℚ K ^ 2).factorial = y ^ (2 * finrank ℚ K ^ 2).factorial := by
  rw [← div_eq_one_iff_eq (pow_ne_zero _ hy), ← div_pow]
  exact ⟨fun h ↦ orderOf_dvd_iff_pow_eq_one.1 <|
    Nat.dvd_factorial h.orderOf_pos (orderOf_le_two_mul_finrank_sq _),
    fun h ↦ isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.factorial_pos _, h⟩⟩

theorem group_relation {a b : ι → K} {n : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i, absLogHeight₁ (a i) ≤ H) (hb : ∀ i, b i ≠ 0)
    (vanish : ∑ i, a i * b i ^ n = 0)
    (indep : ∀ {κ : Type} [Fintype κ] (c d : κ → K), Fintype.card κ ≤ Fintype.card ι →
      (∀ j, absLogHeight₁ (c j) ≤ Fintype.card ι * (H + 1)) →
      (∀ j, d j ≠ 0) → (∀ i j, IsOfFinOrder (d i / d j) → i = j) →
      c ⬝ᵥ d ^ n = 0 → c = 0) (i : ι) :
    ∑ j with IsOfFinOrder (b j / b i), a j * b j ^ n = 0 := by
  classical
  let f (j : ι) := b j ^ (2 * finrank ℚ K ^ 2).factorial
  let g := Set.rangeFactorization f
  have surj : Function.Surjective g := Set.rangeFactorization_surjective
  let r := Function.surjInv surj
  have gr (x) : g (r x) = x := Function.surjInv_eq surj x
  have eq (j l) : g j = g l ↔ IsOfFinOrder (b j / b l) := by
    rw [torsion_test (hb l), Subtype.ext_iff]
    rfl
  let d (x) := b (r x)
  have nd (x y) (h : IsOfFinOrder (d x / d y)) : x = y := by
    simpa only [gr] using (eq (r x) (r y)).2 h
  let c (x) := ∑ j with g j = x, a j * (b j / d x) ^ n
  have cs (x) : absLogHeight₁ (c x) ≤ Fintype.card ι * (H + 1) := by
    refine (height_sum (H := H) ?_).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.card_le_univ _)) (by positivity))
    intro j hj
    have ht : IsOfFinOrder (b j / d x) := (eq j (r x)).1 <|
      (mem_filter.1 hj).2.trans (gr x).symm
    apply (absLogHeight₁_mul_le ..).trans
    rw [height_of_torsion ht.pow, add_zero]
    exact ha j
  have prod (x) : c x * d x ^ n = ∑ j with g j = x, a j * b j ^ n := by
    dsimp only [c]
    rw [Finset.sum_mul]
    exact sum_congr rfl fun j _ ↦ by
      rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero n (hb (r x)))]
  have dd : c ⬝ᵥ d ^ n = 0 := by
    simp only [dotProduct, Pi.pow_apply, prod]
    exact (Finset.sum_fiberwise_of_maps_to (g := g) (fun j _ ↦ mem_univ _) _).trans vanish
  have zero := indep c d (Fintype.card_le_of_surjective _ surj) cs
    (fun x ↦ hb (r x)) nd dd
  simp_rw [← eq]
  rw [← prod, zero, Pi.zero_apply, zero_mul]
end OrbitMeet

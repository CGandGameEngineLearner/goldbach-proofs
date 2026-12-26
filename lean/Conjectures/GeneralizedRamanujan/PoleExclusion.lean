import Mathlib

/-!
DOCUMENTATION / LINK TO MANUSCRIPT
==================================
Source: EDGE-Public, `papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md`
(L317, fixed commit 9eae387a1d9a97f76bf88f0f92381f17e39277b2). Volume 4, step C2.

Manuscript step. For a quotient of a product of numerators by a product of denominators one has
`ord_p` additive, and the total ratio is of order zero. With the convention that a zero is a
POSITIVE order and a pole is a NEGATIVE order, the data are:

* `b i = 0`  : every denominator factor has order zero at `p` (no zeros and no poles),
* `a i ≤ 0`  : every numerator factor has order at most zero at `p` (no zeros),
* `∑ i, (a i - b i) = 0` : the order of the whole quotient at `p` is zero.

Since `b i = 0` forces `∑ i, (a i - b i) = ∑ i, a i`, the hypothesis says the sum of the
non-positive integers `a i` vanishes. A sum of non-positive integers can vanish only if every
summand does, so `a i = 0` for every `i`: each numerator is pole-free at `p`
(order zero, neither zero nor pole). This is exactly step C2, and it is the input to the generic
pointwise temperedness argument of step C3. Empty index families are allowed and vacuous.
-/

theorem Conjectures.GeneralizedRamanujan.PoleExclusion : (by
  classical
  exact ∀ (I : Type) [Fintype I] (a b : I → ℤ), (∀ i, b i=0) → (∀ i, a i ≤ 0) → (∑ i, (a i-b i))=0 → ∀ i, a i=0) := by
  intro I _ a b hb ha hsum
  -- denominators contribute nothing to the order
  have hb0 : ∑ j, b j = 0 := Finset.sum_eq_zero (fun j _ => hb j)
  -- so the order of the quotient equals the sum of the numerator orders
  have hsub : ∑ j, (a j - b j) = ∑ j, a j := by
    rw [Finset.sum_sub_distrib, hb0, sub_zero]
  rw [hsub] at hsum
  -- a vanishing sum of non-positive integers has all terms zero
  intro i
  exact (Finset.sum_eq_zero_iff_of_nonpos (s := Finset.univ) (f := a)
    (fun j _ => ha j)).mp hsum i (Finset.mem_univ i)

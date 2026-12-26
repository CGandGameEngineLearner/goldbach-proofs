import Mathlib

/-!
Correspondence with the manuscript (Volume 4, C1 / C3 of
`papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md`, line 308,
commit 9eae387a1d9a97f76bf88f0f92381f17e39277b2):

If two finite products in a multiplicative group agree up to a scalar `c` and an integral
power `x ^ k` of a coordinate `x`, and both `c` and `x` have order zero for the additive
order map `v`, then the two products have the same total order.  This is the Laurent /
negative-power bookkeeping step used in the generic pointwise temperedness argument.
-/

theorem Conjectures.GeneralizedRamanujan.LaurentUnitOrder : (by
  classical
  exact ∀ (A : Type) [CommGroup A] (v : A → ℤ) (x c : A) (k : ℤ) (n : ℕ) (f g : Fin n → A), (∀ a b, v (a*b)=v a+v b) → v x=0 → v c=0 → (∏ i, f i)=c*x^k*(∏ i, g i) → (∑ i, v (f i))=∑ i, v (g i)) := by
  intro A _ v x c k n f g hv hx hc hprod
  have h1 : v 1 = 0 := by
    have h := hv 1 1
    rw [one_mul] at h
    omega
  have hinv : ∀ a : A, v a⁻¹ = - v a := by
    intro a
    have h := hv a a⁻¹
    rw [mul_inv_cancel, h1] at h
    omega
  have hzpow : ∀ (a : A) (k : ℤ), v (a ^ k) = k * v a := by
    intro a k
    induction k using Int.induction_on with
    | zero => simpa using h1
    | succ m ih =>
      rw [zpow_add_one, hv, ih]
      ring
    | pred m ih =>
      rw [zpow_sub_one, hv, ih, hinv]
      ring
  have hprod_sum : ∀ (s : Finset (Fin n)) (h : Fin n → A),
      v (∏ i ∈ s, h i) = ∑ i ∈ s, v (h i) := by
    intro s h
    induction s using Finset.induction_on with
    | empty => simp [h1]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, hv, Finset.sum_insert ha, ih]
  have hL : v (∏ i, f i) = ∑ i, v (f i) := by
    simpa using hprod_sum Finset.univ f
  have hR : v (∏ i, g i) = ∑ i, v (g i) := by
    simpa using hprod_sum Finset.univ g
  calc ∑ i, v (f i) = v (∏ i, f i) := hL.symm
    _ = v (c * x ^ k * ∏ i, g i) := by rw [hprod]
    _ = v (c * x ^ k) + v (∏ i, g i) := hv _ _
    _ = (v c + v (x ^ k)) + v (∏ i, g i) := by rw [hv]
    _ = (0 + k * 0) + ∑ i, v (g i) := by rw [hzpow, hx, hc, hR]
    _ = ∑ i, v (g i) := by ring

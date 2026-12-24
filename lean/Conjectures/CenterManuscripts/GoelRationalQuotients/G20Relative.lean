import Conjectures.CenterManuscripts.GoelRationalQuotients.G19Rate

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat

variable {ι : Type} [Fintype ι] {B : ℕ} {f : ℕ → ℚ} {a b : ι → ℚ}

theorem relative_term {k i : ι} (ca : ∀ j, Box B (a j)) (cb : ∀ j, Box B (b j))
    (bp : ∀ j, 0 < b j) (ak : a k ≠ 0) (hlt : a i ≠ 0 → b i < b k) (n : ℕ) :
    |a i * b i ^ n * ((a k)⁻¹ * ((b k)⁻¹)^n)| * rate B^n ≤ ((B*B : ℕ):ℚ) := by
  by_cases h : a i = 0
  · simp [h]; positivity
  have h0 : 0 < b i / b k * rate B := mul_pos (div_pos (bp i) (bp k)) rate_pos
  have h1 : b i / b k * rate B ≤ 1 := by
    rw [mul_comm, ← mul_div_assoc, div_le_iff₀ (bp k), one_mul]
    exact rate_le (cb k) (cb i) (hlt h)
  have h2 : |a i / a k| ≤ ((B*B : ℕ):ℚ) := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr ak)]
    exact (ca i).rel (ca k) ak
  calc
    _ = |a i / a k| * (b i / b k * rate B)^n := by
      rw [show a i * b i ^ n * ((a k)⁻¹ * ((b k)⁻¹)^n) = (a i / a k) * (b i / b k)^n
        by rw [div_eq_mul_inv,div_eq_mul_inv,mul_pow]; ring]
      rw [abs_mul,abs_pow,abs_of_pos (div_pos (bp i) (bp k)),mul_pow,mul_assoc]
    _ ≤ _ := (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0.le h1)).trans h2

theorem Represents.relative (r : Represents B f a b) {k : ι} (ak : a k ≠ 0)
    (lead : ∀ i, i ≠ k → a i ≠ 0 → b i < b k) (n : ℕ) :
    |1 - f n * ((a k)⁻¹ * (b k)⁻¹ ^ n)| * rate B^n ≤ ((B*(B*B) : ℕ):ℚ) := by
  classical
  obtain ⟨size,ca,cb,bp,he⟩ := r
  let t := (a k)⁻¹ * ((b k)⁻¹)^n
  let u := fun i ↦ a i * b i ^ n * t
  let s := univ.erase k
  have one : u k = 1 := by
    change a k * b k ^ n * ((a k)⁻¹ * ((b k)⁻¹)^n) = 1
    rw [inv_pow,← mul_inv, mul_inv_cancel₀ (mul_ne_zero ak (pow_ne_zero _ (bp k).ne'))]
  have neg : 1 - f n * t = -∑ i ∈ s, u i := by
    rw [he,sum_mul]
    change 1 - ∑ i, u i = _
    rw [← add_sum_erase univ u (mem_univ k), one]
    dsimp [s]
    ring
  rw [neg, abs_neg]
  calc
    _ ≤ (∑ i ∈ s, |u i|) * rate B^n :=
        mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg rate_pos.le _)
    _ = ∑ i ∈ s, |u i| * rate B^n := sum_mul ..
    _ ≤ ∑ _i ∈ s, ((B*B:ℕ):ℚ) :=
        sum_le_sum fun i hi ↦ relative_term ca cb bp ak (lead i (mem_erase.mp hi).1) n
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_mul B (B*B)]
      have h : s.card ≤ B := card_erase_le.trans size
      gcongr

theorem Series.normalizer (hf : Series B f) (h : f ≠ 0) :
    ∃ t : ℕ → ℚ, Series (3^collectCost B) t ∧
      ∀ R n, errStart (collectCost B) ≤ n →
        |1 - f n * t n| ^ prec (collectCost B) R * (R:ℚ)^n ≤ 1 := by
  obtain ⟨ι,_,a,b,r,inj⟩ := hf.collect
  obtain ⟨k,hk,lead⟩ := exists_lead (r.ne_zero h) inj
  exact ⟨_,series_monomial (r.2.1 k).inv (r.2.2.1 k).inv (inv_pos.mpr (r.2.2.2.1 k)),
    fun R n hn ↦ rate_error (r.2.1 k).pos hn (r.relative hk lead n) R⟩
end SparseRat

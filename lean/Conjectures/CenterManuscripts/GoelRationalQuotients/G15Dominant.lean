import Conjectures.CenterManuscripts.GoelRationalQuotients.G14Separation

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

variable {ι : Type} [Fintype ι] {a b : ι → ℚ} {n B C : ℕ}

def domStart (B C r : ℕ) := B^3 * (2*r*C)

theorem leading_bound {k : ι} (hb : ∀ i, Box B (b i)) (bp : ∀ i, 0 < b i)
    (lead : ∀ i, i ≠ k → a i ≠ 0 → b i < b k)
    (co : ∀ i, |a i| ≤ (C : ℚ) * |a k|) (hn : domStart B C (Fintype.card ι) ≤ n) :
    |a k| * b k ^ n ≤ 2 * |∑ i, a i * b i ^ n| := by
  classical
  have : Nonempty ι := ⟨k⟩
  let r := Fintype.card ι
  have hr : 0 < (r:ℚ) := by exact_mod_cast Fintype.card_pos
  let v := |a k| * b k ^ n
  let u (i : ι) := a i * b i ^ n
  have point (i : ι) (hi : i ∈ univ.erase k) : 2 * (r:ℚ) * |u i| ≤ v := by
    have h := (mem_erase.mp hi).1
    by_cases hz : a i = 0
    · simp only [u, hz, zero_mul, abs_zero, mul_zero, v]
      exact mul_nonneg (abs_nonneg _) (pow_nonneg (bp k).le _)
    have hsep := pow_separation (hb k) (hb i) (bp i) (lead i h hz)
      (T := 2*r*C) hn
    push_cast at hsep
    dsimp [u,v]
    rw [abs_mul, abs_pow, abs_of_pos (bp i)]
    calc
      _ ≤ 2 * r * (C * |a k| * b i ^ n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (co i)
          (pow_nonneg (bp i).le _)) (by positivity)
      _ = |a k| * ((2 * r * C) * b i ^ n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsep.le (abs_nonneg _)
  have rest : 2 * |∑ i ∈ univ.erase k, u i| ≤ v := by
    apply le_of_mul_le_mul_left _ hr
    calc
      _ ≤ (r:ℚ) * (2 * ∑ i ∈ univ.erase k, |u i|) := by
        gcongr
        exact abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ univ.erase k, 2 * (r:ℚ) * |u i| := by rw [← mul_sum]; ring
      _ ≤ ∑ _i ∈ univ.erase k, v := sum_le_sum point
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hcard : (univ.erase k).card ≤ r := card_erase_le
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (abs_nonneg _) (pow_nonneg (bp k).le _))
  change v ≤ 2 * |∑ i, u i|
  have eq : u k = (∑ i, u i) - (∑ i ∈ univ.erase k, u i) :=
    (eq_sub_iff_add_eq).mpr (add_sum_erase _ _ (mem_univ _))
  have va : v = |u k| := by simp [v,u,abs_mul,abs_pow,abs_of_pos (bp k)]
  have rel : v ≤ |∑ i, u i| + |∑ i ∈ univ.erase k, u i| := by
    rw [va,eq]
    exact abs_sub _ _
  linarith only [rest, rel]

theorem exists_lead (ha : a ≠ 0) (inj : Function.Injective b) :
    ∃ k, a k ≠ 0 ∧ ∀ i, i ≠ k → a i ≠ 0 → b i < b k := by
  classical
  let s := univ.filter fun i ↦ a i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image s b hs
  exact ⟨k,(mem_filter.mp hk).2,fun i hi hn ↦
    lt_of_le_of_ne (hm i (mem_filter.mpr ⟨mem_univ _,hn⟩)) (fun e ↦ hi (inj e))⟩

theorem relation_impossible (ha : a ≠ 0) (hb : ∀ i, Box B (b i))
    (bp : ∀ i, 0 < b i) (inj : Function.Injective b)
    (co : ∀ i k, a k ≠ 0 → |a i| ≤ (C:ℚ) * |a k|)
    (hn : domStart B C (Fintype.card ι) ≤ n) :
    ∑ i, a i * b i ^ n ≠ 0 := by
  obtain ⟨k,hk,hm⟩ := exists_lead ha inj
  have h := leading_bound hb bp hm (fun i ↦ co i k hk) hn
  intro hz
  rw [hz, abs_zero, mul_zero] at h
  exact not_lt_of_ge h (mul_pos (abs_pos.mpr hk) (pow_pos (bp k) _))

theorem coefficient_ratio (a : ι → ℚ) {t : ℕ} (ht : absLogHeight a ≤ t) (i k : ι)
    (hk : a k ≠ 0) : |a i| ≤ ((3^t : ℕ):ℚ) * |a k| := by
  have h : Box (3^t) (a i / a k) := ratio_bound ht i k
  have u := h.abs_le
  rw [abs_div] at u
  exact (div_le_iff₀ (abs_pos.mpr hk)).mp u

theorem no_short_relation (ha : a ≠ 0) (hb : ∀ i, Box B (b i))
    (bp : ∀ i, 0 < b i) (inj : Function.Injective b)
    (ht : absLogHeight a ≤ C)
    (hn : domStart B (3^C) (Fintype.card ι) ≤ n) :
    a ⬝ᵥ b ^ n ≠ 0 := by
  simpa only [dotProduct, Pi.pow_apply] using relation_impossible ha hb bp inj
    (coefficient_ratio a ht) hn
end SparseRat

import Mathlib

noncomputable section
namespace Dike
open Finset Real Filter
open scoped Classical Topology

def bill (T M : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range M, ∑ j ∈ range T, if i < j ∧ j < M then (1 - f j) else 0

def gate (T M : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range M, ∑ j ∈ range T, if M ≤ j then max (f i - g j) 0 else 0

private theorem billBound (T M : ℕ) (h : M ≤ T) (f : ℕ → ℝ)
    (hf : ∀ i < T, 0 ≤ f i ∧ f i ≤ 1) :
    (M:ℝ)*(M-1:ℝ)/2 - M*(∑ i ∈ range M, f i) ≤ bill T M f := by
  have hs (n : ℕ) : ∑ i ∈ range n, (i : ℝ) = (n:ℝ)*(n-1:ℝ)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  unfold bill
  rw [sum_comm, ← hs, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range M, ∑ i ∈ range M, if i < j ∧ j < M then (1 - f j) else 0 := by
      apply sum_le_sum
      intro j hj
      have hjm := mem_range.mp hj
      have he : (range M).filter (fun i => i < j ∧ j < M) = range j := by
        ext i
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_filter, he, sum_const, card_range, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ M by exact_mod_cast hjm.le)
        (hf j (hjm.trans_le h)).1]
    _ = _ := by
      apply sum_subset (range_mono h)
      intro j _ hj
      simp [mem_range.mpr.mt hj]

private theorem gateBound (T M : ℕ) (h : M ≤ T) (f g : ℕ → ℝ)
    (hb : ∀ i < T, f i = 0 ∨ f i = 1) (hc : ∀ i < T, g i = 0 ∨ g i = 1)
    (hg : ∀ i < T, 0 ≤ g i ∧ g i ≤ 1) :
    (∑ i ∈ range M, f i) * ((T:ℝ) - (∑ j ∈ range T, g j) - M) ≤ gate T M f g := by
  let D := fun j => if M ≤ j then 1 - g j else 0
  have he : (T:ℝ) - (∑ j ∈ range T, g j) - M ≤ ∑ j ∈ range T, D j := by
    have hh : ∑ j ∈ range T, (1 - g j) ≤
        ∑ j ∈ range T, (D j + if j < M then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro j hj
      by_cases hjm : j < M
      · simp [D, hjm, not_le.mpr hjm, (hg j (mem_range.mp hj)).1]
      · simp [D, hjm, not_lt.mp hjm]
    have hh' : (range T).filter (fun j => j < M) = range M := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    have ht : (∑ j ∈ range T, if j < M then (1 : ℝ) else 0) = M := by
      rw [← sum_filter, hh']
      simp
    rw [sum_sub_distrib, sum_add_distrib, ht] at hh
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hh
    linarith
  unfold gate
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have hi' := hb i ((mem_range.mp hi).trans_le h)
  have hn : 0 ≤ f i := by rcases hi' with e | e <;> simp [e]
  refine (mul_le_mul_of_nonneg_left he hn).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rcases hi' with e | e <;> rcases hc j (mem_range.mp hj) with e' | e' <;>
    by_cases hjm : M ≤ j <;> norm_num [D, e, e', hjm]

theorem contact (K M : ℕ) (hk : 1000000 ≤ K) (u : ℝ) (hu : 0 < u) (hs : u ≤ 1/100000)
    (hl : 1000*K ≤ u^2*M) (hm : (M:ℝ) ≤ u*(K:ℝ)^2)
    (f g : ℕ → ℝ) (hf : ∀ i < K^2, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i < K^2, 0 ≤ g i ∧ g i ≤ 1)
    (hb : ∀ i < K^2, f i = 0 ∨ f i = 1) (hc : ∀ i < K^2, g i = 0 ∨ g i = 1) :
    (1-2*u)*(K:ℝ)^2 ≤ (∑ i ∈ range (K^2), g i) ∨
    (1/2-2*u)*(M:ℝ)^2 ≤ bill (K^2) M f ∨
    10*(K:ℝ)^3 ≤ gate (K^2) M f g := by
  have hK : (1000000 : ℝ) ≤ K := by exact_mod_cast hk
  have hu1 : u ≤ 1 := by linarith
  have ht : M ≤ K^2 := by
    have hh := hm.trans (mul_le_of_le_one_left (sq_nonneg _) hu1)
    exact_mod_cast hh
  have huM : 1 ≤ u*M := by
    have hh := mul_le_mul_of_nonneg_right (show u^2 ≤ u by nlinarith)
      (Nat.cast_nonneg (α := ℝ) M)
    linarith
  refine or_iff_not_imp_left.mpr fun h₁ => or_iff_not_imp_left.mpr fun h₂ => ?_
  have hF : u*M ≤ ∑ i ∈ range M, f i := by
    by_contra! hsmall
    have hb' := billBound (K^2) M ht f hf
    linarith only [hb', not_le.mp h₂, mul_le_mul_of_nonneg_left hsmall.le
      (Nat.cast_nonneg (α := ℝ) M), mul_le_mul_of_nonneg_left huM
      (Nat.cast_nonneg (α := ℝ) M), Nat.cast_nonneg (α := ℝ) M]
  have hG : u*(K:ℝ)^2 ≤ ((↑(K^2 : ℕ) : ℝ) - (∑ j ∈ range (K^2), g j) - M) := by
    rw [Nat.cast_pow]
    linarith only [not_le.mp h₁, hm]
  refine le_trans ?_ (gateBound (K^2) M ht f g hb hc hg)
  refine le_trans ?_ (mul_le_mul hF hG (by positivity) (by linarith))
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (K:ℝ)),
    show 0 ≤ (K:ℝ)^3 by positivity]

end Dike

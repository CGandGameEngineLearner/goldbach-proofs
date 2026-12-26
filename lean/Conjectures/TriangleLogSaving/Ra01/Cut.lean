import Conjectures.TriangleLogSaving.Ra01.Moments

/-! A dual upper bound for a cut with a prescribed number of centers.
The free diagonal v disappears on zero-one vectors. Homogenizing with
the fixed cardinality k leaves a matrix of the original dimension. -/

namespace RAOne
open Finset Ra05Graph

variable {n k : ℕ} (G : Fin n → Fin n → Bool)

def cutM (k U : ℕ) (v : Fin n → ℤ) (i j : Fin n) : ℤ :=
  2 * (k:ℤ)^2 * (32 * gVal G i j + if i = j then v i else 0)
    - k * ((32 * degZ G i + v i) + (32 * degZ G j + v j)) + 64 * U

lemma cutM_symm (hS : ∀ i j, G i j = G j i) (k U : ℕ) (v : Fin n → ℤ) :
    ∀ i j, cutM G k U v i j = cutM G k U v j i := by
  intro i j
  by_cases h : i = j
  · subst j
    rfl
  · rw [cutM, cutM, ite_eq_right h, ite_eq_right (Ne.symm h), gVal_symm G hS i j]
    ring

lemma sum_indicator (M : Fin n → Fin n → ℤ) (C : Finset (Fin n)) :
    ∑ i, ∑ j, M i j * (if i ∈ C then 1 else 0) * (if j ∈ C then 1 else 0) =
    ∑ i ∈ C, ∑ j ∈ C, M i j := by
  have hc : univ.filter (fun i => i ∈ C) = C := by ext; simp
  refine Eq.trans (b := ∑ i, if i ∈ C then ∑ j ∈ C, M i j else 0) ?_ ?_
  · refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ C
    · simp only [hi, ite_true, mul_one, mul_ite, mul_zero]
      rw [← sum_filter, hc]
    · simp [hi]
  · rw [← sum_filter, hc]

lemma cross_sub (C : Finset (Fin n)) :
    (crossCount G C : ℤ) = (∑ i ∈ C, degZ G i) - ∑ i ∈ C, ∑ j ∈ C, gVal G i j := by
  rw [crossCount, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [outDeg, dW_compl_cast]
  rfl

lemma sum_diag (C : Finset (Fin n)) (v : Fin n → ℤ) :
    ∑ i ∈ C, ∑ j ∈ C, (if i = j then v i else 0) = ∑ i ∈ C, v i := by
  refine sum_congr rfl fun i hi => ?_
  rw [sum_ite_eq, ite_eq_left hi]

lemma sum_cutM (C : Finset (Fin n)) (hc : C.card = k) (U : ℕ) (v : Fin n → ℤ) :
    (∑ i ∈ C, ∑ j ∈ C, cutM G k U v i j) =
      64 * (k:ℤ)^2 * ((U:ℤ) - crossCount G C) := by
  rw [cross_sub]
  simp only [cutM, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    hc, sum_diag]
  ring

lemma cut_bound (hS : ∀ i j, G i j = G j i)
    {U : ℕ} {v : Fin n → ℤ} {L : Fin n → Fin n → ℤ} {b : ℤ}
    (hb : 0 < b) (hk : 0 < k)
    (hDD : ∀ i : Fin n,
      ∑ j ∈ univ.erase i, |b * cutM G k U v i j - ∑ t, L i t * L j t| ≤
      b * cutM G k U v i i - ∑ t, L i t * L i t)
    (C : Finset (Fin n)) (hc : C.card = k) : crossCount G C ≤ U := by
  have hp := psd_of_cholesky_dd hb (cutM_symm G hS k U v) (L := L) hDD
    (fun i => if i ∈ C then 1 else 0)
  rw [sum_indicator, sum_cutM G C hc] at hp
  have h : 0 ≤ (U:ℤ) - crossCount G C :=
    nonneg_of_mul_nonneg_right hp (by positivity : (0:ℤ) < 64 * (k:ℤ)^2)
  omega

end RAOne

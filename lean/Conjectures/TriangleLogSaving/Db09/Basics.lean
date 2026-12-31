import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace NrP

open scoped Topology

def δ (m : ℕ) := 1 - 1/((m:ℝ)-1)^2
def F (n : ℕ) := (Icc 3 n).filter Nat.Prime
def W (p : ℕ) := ((p:ℝ)-1)/((p:ℝ)-2)
def sg (n : ℕ) := 2*∏ p ∈ F n, δ p * (if p ∣ n then W p else 1)
def σ (n : ℕ) := ∏ p ∈ (Icc 3 n).filter (fun p => p.Prime ∧ p ∣ n), W p
def topE (h t : ℝ) := ((⌊(1+h)*t⌋₊:ℕ):ℝ)+1
def rows (Y : ℕ) (a b : ℝ) := (Icc 2 Y).filter (fun p : ℕ => p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) < b)
def cells (h t : ℝ) := (Icc 2 ⌊(1+h)*t⌋₊).filter (fun p : ℕ => p.Prime ∧ t ≤ (p:ℝ))

private theorem bound (n : ℕ) (hn : 2 ≤ n) :
    ∏ p ∈ Icc 3 n, δ p = n/(2*((n:ℝ)-1)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [δ]
  | succ n hn ih =>
    have hr : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hs : Icc 3 (n+1) = insert (n+1) (Icc 3 n) := by
      ext
      simp only [mem_Icc,mem_insert]
      omega
    rw [hs,prod_insert (by simp),ih,δ]
    push_cast
    rw [add_sub_cancel_right]
    have ht : (0:ℝ) < n-1 := by linarith
    field_simp
    ring

theorem singular (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ σ n ∧ σ n ≤ sg n ∧ sg n ≤ 2*σ n := by
  have hp (p : ℕ) (h : p ∈ Icc 3 n) : 0 ≤ δ p ∧ δ p ≤ 1 := by
    have hr : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp h).1
    have ht : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith
    unfold δ
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith)), sub_le_self _ (by positivity)⟩
  have hs : 0 ≤ σ n := by
    refine prod_nonneg fun p h => ?_
    have hx : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp h).1).1
    exact div_nonneg (by linarith) (by linarith)
  have he : sg n = 2 * (∏ p ∈ F n, δ p) * σ n := by
    rw [sg,prod_mul_distrib,← prod_filter,← mul_assoc,F,filter_filter]
    rfl
  have hh : F n ⊆ Icc 3 n := filter_subset _ _
  have hi : (∏ p ∈ Icc 3 n, δ p) ≤ ∏ p ∈ F n, δ p := by
    rw [← prod_sdiff hh]
    exact mul_le_of_le_one_left (prod_nonneg (fun p h => (hp p (hh h)).1))
      (prod_le_one₀ (fun p h => (hp p (mem_sdiff.mp h).1).1)
        (fun p h => (hp p (mem_sdiff.mp h).1).2))
  rw [bound _ hn] at hi
  have hm : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht : (1:ℝ)/2 ≤ (n:ℝ)/(2*(n-1)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hk : (∏ p ∈ F n, δ p) ≤ 1 := prod_le_one₀ (fun p h => (hp p (hh h)).1)
    (fun p h => (hp p (hh h)).2)
  rw [he]
  exact ⟨hs,le_mul_of_one_le_left hs (by linarith),mul_le_mul_of_nonneg_right (by linarith) hs⟩
end NrP

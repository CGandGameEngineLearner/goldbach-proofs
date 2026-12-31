import Conjectures.TriangleLogSaving.Da09.Defs

open Finset
open scoped Classical
noncomputable section
namespace Lad

-- The telescoping product and prime restriction adapt our private DB09 Basics.lean.
namespace ToneAux
private def δ (m : ℕ) := 1 - 1/((m:ℝ)-1)^2
private def F (n : ℕ) := (Icc 3 n).filter Nat.Prime
private theorem toneBound (n : ℕ) (hn : 2 ≤ n) :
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

end ToneAux

open ToneAux in
theorem tone (N : ℕ) (hn : 2 ≤ N) :
    let σ := ∏ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p ∣ N), ((p:ℝ)-1)/((p:ℝ)-2)
    1 ≤ sg N ∧ σ ≤ sg N := by
  intro σ
  have hp (p : ℕ) (h : p ∈ Icc 3 N) : 0 ≤ δ p ∧ δ p ≤ 1 := by
    have hr : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp h).1
    have ht : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith
    unfold δ
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith)), sub_le_self _ (by positivity)⟩
  have hs : 1 ≤ σ := by
    refine one_le_prod₀ fun p h => ?_
    have hx : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp h).1).1
    exact (one_le_div (by linarith : (0:ℝ) < p-2)).mpr (by linarith)
  have he : sg N = 2 * (∏ p ∈ F N, δ p) * σ := by
    rw [sg,prod_mul_distrib,← prod_filter,← mul_assoc,filter_filter]
    rfl
  have hh : F N ⊆ Icc 3 N := filter_subset _ _
  have hi : (∏ p ∈ Icc 3 N, δ p) ≤ ∏ p ∈ F N, δ p := by
    rw [← prod_sdiff hh]
    exact mul_le_of_le_one_left (prod_nonneg (fun p h => (hp p (hh h)).1))
      (prod_le_one₀ (fun p h => (hp p (mem_sdiff.mp h).1).1)
        (fun p h => (hp p (mem_sdiff.mp h).1).2))
  rw [toneBound _ hn] at hi
  have hm : (2:ℝ) ≤ N := by exact_mod_cast hn
  have ht : (1:ℝ)/2 ≤ (N:ℝ)/(2*(N-1)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsg : σ ≤ sg N := by
    rw [he]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  exact ⟨hs.trans hsg,hsg⟩

end Lad

import Conjectures.TriangleLogSaving.Dc05.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Wdg

open scoped Topology

-- Telescoping estimate from our DB09 proof.
private def localF (m : ℕ) := 1 - 1/((m:ℝ)-1)^2
private theorem telesc (n : ℕ) (hn : 2 ≤ n) :
    ∏ p ∈ Icc 3 n, localF p = n/(2*((n:ℝ)-1)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [localF]
  | succ n hn ih =>
    have hr : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hs : Icc 3 (n+1) = insert (n+1) (Icc 3 n) := by
      ext
      simp only [mem_Icc,mem_insert]
      omega
    rw [hs,prod_insert (by simp),ih,localF]
    push_cast
    rw [add_sub_cancel_right]
    have ht : (0:ℝ) < n-1 := by linarith
    field_simp
    ring

variable {Z N D : ℕ} {X V d δ : ℝ}

theorem tone (g : Geo Z N D X V d δ) : 1 ≤ sg N := by
  have hn : 2 ≤ N := by
    have ht : (2:ℝ) ≤ N := by nlinarith [g.half,g.prod,g.wide,g.gap]
    exact_mod_cast ht
  let f := localF
  have hf (p : ℕ) (hp : p ∈ Icc 3 N) : 0 ≤ f p ∧ f p ≤ 1 := by
    have ht : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    have hy : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith
    dsimp [f,localF]
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith)), sub_le_self _ (by positivity)⟩
  let P := (Icc 3 N).filter Nat.Prime
  have hs : P ⊆ Icc 3 N := filter_subset _ _
  have hi : (∏ p ∈ Icc 3 N, f p) ≤ ∏ p ∈ P, f p := by
    rw [← prod_sdiff hs]
    exact mul_le_of_le_one_left (prod_nonneg (fun p h => (hf p (hs h)).1))
      (prod_le_one₀ (fun p h => (hf p (mem_sdiff.mp h).1).1)
        (fun p h => (hf p (mem_sdiff.mp h).1).2))
  have hj : (1:ℝ)/2 ≤ ∏ p ∈ Icc 3 N, f p := by
    rw [telesc N hn]
    have hm : (2:ℝ) ≤ N := by exact_mod_cast hn
    rw [le_div_iff₀ (by linarith)]
    linarith
  refine le_trans (show 1 ≤ 2 * ∏ p ∈ P, f p by linarith) ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.prod_le_prod₀ (fun p h => (hf p (hs h)).1) ?_
  intro p h
  apply le_mul_of_one_le_right (hf p (hs h)).1
  have ht : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (hs h)).1
  split
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · exact le_rfl

end Wdg

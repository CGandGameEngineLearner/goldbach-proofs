import Mathlib

/-!
# Rough-fifth window remainder (red team)

`L-goldbach-red-rough-fifth-window-remainder` (task, 134 pts).

If an `L¹`-bounded weight has a large sum over `S ⊆ range N`, then removing the
`N^{1/5}`-rough prime set `C` costs at most `|C|`, so the remainder still beats `E - |C|`.
-/

namespace Conjectures.Goldbach

theorem red_rough_fifth_window_remainder :
    ∀ N : ℕ, 4 ≤ N → Even N →
    let C := (Finset.range N).filter
      (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    ∀ S : Finset ℕ, S ⊆ Finset.range N → ∀ w : ℕ → ℝ, (∀ p ∈ S, |w p| ≤ 1) →
    let E := (((Finset.range N).filter Nat.Prime).card : ℝ) /
      Real.log (Real.log ((N : ℝ) + 16))
    E < |∑ p ∈ S, w p| → E - (C.card : ℝ) < |∑ p ∈ S \ C, w p| := by
  classical
  intro N _hN _hEven
  dsimp only
  intro S _hS w hw hE
  set C := (Finset.range N).filter
    (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5) with hCdef
  have hdisj : Disjoint (S \ C) (S ∩ C) := Finset.disjoint_sdiff_inter S C
  have hunion : (S \ C) ∪ (S ∩ C) = S := Finset.sdiff_union_inter S C
  have h1 : ∑ p ∈ S, w p = ∑ p ∈ S \ C, w p + ∑ p ∈ S ∩ C, w p := by
    rw [← Finset.sum_union hdisj, hunion]
  have h2 : |∑ p ∈ S ∩ C, w p| ≤ (C.card : ℝ) := by
    calc |∑ p ∈ S ∩ C, w p| ≤ ∑ p ∈ S ∩ C, |w p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S ∩ C, (1 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro p hp
          exact hw p (Finset.mem_inter.mp hp).1
      _ = ((S ∩ C).card : ℝ) := by simp
      _ ≤ (C.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := C))
  have htri : |∑ p ∈ S, w p| ≤ |∑ p ∈ S \ C, w p| + |∑ p ∈ S ∩ C, w p| := by
    rw [h1]
    exact abs_add_le _ _
  linarith

end Conjectures.Goldbach

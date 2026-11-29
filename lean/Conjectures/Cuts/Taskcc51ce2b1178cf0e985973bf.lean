import Mathlib
import Conjectures.TwinPrimes.CosinePlancherel

namespace Conjectures.Cuts

namespace Taskcc51ce2b1178cf0e985973bf_aux

/-- The strict short window attached to the scale `X`. -/
def win (X : ℕ) : Finset ℕ :=
  {n ∈ Finset.range (2 * X + 1) | X < n ∧ 50 * n < 51 * X}

lemma mem_win {X n : ℕ} (h : n ∈ win X) :
    n < 2 * X + 1 ∧ X < n ∧ 50 * n < 51 * X := by
  have h' := Finset.mem_filter.mp h
  exact ⟨Finset.mem_range.mp h'.1, h'.2⟩

lemma win_subset_range (X : ℕ) : win X ⊆ Finset.range (2 * X + 5) := by
  intro n hn
  have h := mem_win hn
  exact Finset.mem_range.mpr (by omega)

/-- Reindex a sum over `ZMod N` as a sum over `Finset.range N`. -/
lemma sum_zmod_eq_sum_range {N : ℕ} [NeZero N] (g : ZMod N → ℝ) :
    ∑ j : ZMod N, g j = ∑ n ∈ Finset.range N, g (n : ZMod N) := by
  refine Finset.sum_nbij' (fun j : ZMod N => j.val) (fun n : ℕ => (n : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro b _
    exact Finset.mem_univ _
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro b hb
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)
  · intro a _
    rw [ZMod.natCast_zmod_val]

/-- The lag-two correlation over `ZMod (2X+5)` sees only pairs inside the window. -/
lemma corr_zmod_eq_window {X : ℕ} (x3 : ℕ → ℝ) (hx3 : ∀ n ∉ win X, x3 n = 0) :
    ∑ j : ZMod (2 * X + 5), x3 j.val * x3 (j + 2).val
      = ∑ n ∈ win X with n + 2 ∈ win X, x3 n * x3 (n + 2) := by
  have hN : NeZero (2 * X + 5) := ⟨by omega⟩
  let T : ℕ → ℝ := fun n => x3 n * x3 (((n : ZMod (2 * X + 5)) + 2).val)
  have hstep1 : ∑ j : ZMod (2 * X + 5), x3 j.val * x3 (j + 2).val
      = ∑ n ∈ Finset.range (2 * X + 5), T n := by
    rw [sum_zmod_eq_sum_range]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)]
  have hstep2 : ∑ n ∈ Finset.range (2 * X + 5), T n = ∑ n ∈ win X, T n := by
    refine (Finset.sum_subset (win_subset_range X) ?_).symm
    intro n hn hnW
    simp only [T, hx3 n hnW, zero_mul]
  have hstep3 : ∑ n ∈ win X, T n = ∑ n ∈ win X, x3 n * x3 (n + 2) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hlt : n + 2 < 2 * X + 5 := by
      have h := (mem_win hn).1
      omega
    have hcast : ((n : ZMod (2 * X + 5)) + 2) = (((n + 2 : ℕ) : ZMod (2 * X + 5))) := by
      push_cast; ring
    simp only [T, hcast, ZMod.val_natCast_of_lt hlt]
  have hstep4 : ∑ n ∈ win X, x3 n * x3 (n + 2)
      = ∑ n ∈ win X with n + 2 ∈ win X, x3 n * x3 (n + 2) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro n hnW hnF
    have hnot : n + 2 ∉ win X := fun h => hnF (Finset.mem_filter.mpr ⟨hnW, h⟩)
    rw [hx3 (n + 2) hnot, mul_zero]
  rw [hstep1, hstep2, hstep3, hstep4]

end Taskcc51ce2b1178cf0e985973bf_aux

theorem Taskcc51ce2b1178cf0e985973bf :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) | x1 < x2 ∧ (50 : ℕ) * x2 < (51 : ℕ) * x1}; ∀ (x2 : ℕ) (x3 : ℕ → ℝ), (∀ x4 ∉ x1 x2, x3 x4 = (0 : ℝ)) → ∑ x5 : ZMod ((2 : ℕ) * x2 + (5 : ℕ)), ((ZMod.stdAddChar : ZMod ((2 : ℕ) * x2 + (5 : ℕ)) → ℂ) ((2 : ZMod ((2 : ℕ) * x2 + (5 : ℕ))) * x5)).re * ‖(ZMod.dft : (ZMod ((2 : ℕ) * x2 + (5 : ℕ)) → ℂ) → ZMod ((2 : ℕ) * x2 + (5 : ℕ)) → ℂ) (fun (x6 : ZMod ((2 : ℕ) * x2 + (5 : ℕ))) => (↑(x3 x6.val) : ℂ)) x5‖ ^ (2 : ℕ) = (↑((2 : ℕ) * x2 + (5 : ℕ)) : ℝ) * ∑ x5 ∈ x1 x2 with x5 + (2 : ℕ) ∈ x1 x2, x3 x5 * x3 (x5 + (2 : ℕ)) := by
  dsimp only
  intro x2 x3 hx3
  have hN : NeZero (2 * x2 + 5) := ⟨by omega⟩
  have hc := Conjectures.TwinPrimes.CosinePlancherel (2 * x2 + 5) (fun j => x3 j.val)
  change ∑ x5 : ZMod (2 * x2 + 5),
      (ZMod.stdAddChar ((2 : ZMod (2 * x2 + 5)) * x5)).re *
        ‖ZMod.dft (fun x6 : ZMod (2 * x2 + 5) => (↑(x3 x6.val) : ℂ)) x5‖ ^ (2 : ℕ) =
    (↑(2 * x2 + 5) : ℝ) * ∑ x5 ∈ Taskcc51ce2b1178cf0e985973bf_aux.win x2 with
      x5 + 2 ∈ Taskcc51ce2b1178cf0e985973bf_aux.win x2, x3 x5 * x3 (x5 + 2)
  rw [hc, Taskcc51ce2b1178cf0e985973bf_aux.corr_zmod_eq_window x3 hx3]

end Conjectures.Cuts

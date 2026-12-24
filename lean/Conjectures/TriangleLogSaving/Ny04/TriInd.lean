import Conjectures.TriangleLogSaving.Ny04.Algebra
import Conjectures.TriangleLogSaving.Ny04.Report

namespace XFour
open Finset

namespace TriChecks

/- Three common linear combinations of the eight left-null rows
   give a nonsingular minor simultaneously on every admissible triple. -/
private def col (u i : ℕ) : ℤ :=
  adj (171+u) i + adj 171 i + adj 172 i + adj 173 i + adj 174 i + adj 175 i

private def det (i j k : ℕ) : ℤ :=
  col 5 i * (col 6 j * col 7 k - col 6 k * col 7 j) -
  col 5 j * (col 6 i * col 7 k - col 6 k * col 7 i) +
  col 5 k * (col 6 i * col 7 j - col 6 j * col 7 i)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
private lemma tested : ∀ i ∈ I, ∀ j ∈ nbr i, ∀ k ∈ nbr i ∩ nbr j, det i j k ≠ 0 := by
  decide +kernel

private lemma project (i j k : ℕ) (a b c : ℝ)
    (h : ∀ t : Fin 8, a*(adj (171+t.val) i : ℝ) + b*(adj (171+t.val) j : ℝ) +
      c*(adj (171+t.val) k : ℝ) = 0) (u : ℕ) (hu : u < 8) :
    (col u i : ℝ) * a + (col u j : ℝ) * b + (col u k : ℝ) * c = 0 := by
  have s (v : ℕ) (hv : v < 8) :
      a*(adj (171+v) i : ℝ) + b*(adj (171+v) j : ℝ) + c*(adj (171+v) k : ℝ) = 0 :=
    h ⟨v,hv⟩
  simp only [col, Int.cast_add]
  linear_combination s u hu + s 0 (by decide) + s 1 (by decide) + s 2 (by decide) +
    s 3 (by decide) + s 4 (by decide)

end TriChecks

lemma tri_independent (i j k : ℕ) (ht : Tri i j k) (a b c : ℝ)
    (h : ∀ t : Fin 8, a*(adj (171+t.val) i : ℝ) + b*(adj (171+t.val) j : ℝ) +
      c*(adj (171+t.val) k : ℝ) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have z : (TriChecks.det i j k : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (TriChecks.tested i ht.1 j ht.2.1 k ht.2.2)
  simp only [TriChecks.det,Int.cast_sub,Int.cast_add,Int.cast_mul] at z
  exact nonsingular _ _ _ _ _ _ _ _ _ _ _ _ z
    (TriChecks.project i j k a b c h 5 (by decide))
    (TriChecks.project i j k a b c h 6 (by decide))
    (TriChecks.project i j k a b c h 7 (by decide))

end XFour

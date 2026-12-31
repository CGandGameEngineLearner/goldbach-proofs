-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Sites.GridRule
import GaussianModel.Foundations.Sites.PermutationStableClasses

namespace GaussianFoundations
open Lin.Sub Equiv
variable {L : Lin} {ι κ μ : Type} {α : Type*} [Finite ι] [Finite κ] [Finite μ] {S T A : Set Site} {X : L.Sub ι} {Y Y' : L.Sub κ}

section
variable [Sited L]

end

variable [Tensor L]

theorem comap_left_sup_right (h : Indep X Y) (f : Mat μ ι) : (X.left κ ⊔ Y.right ι).comap (f.left κ) = (X.comap f).left κ ⊔ Y.right μ := by
  refine (eq_of_le_of_rk_le (sup_le ((left_comap ..).trans_le (comap_mono _ le_sup_left))
    ((right_le_comap Y f).trans (comap_mono _ le_sup_right))) ?_).symm
  have e : exc (map (f.left κ) ⊤) (X.left κ ⊔ Y.right ι) = exc (Y.right ι ⊔ (map f ⊤).tens ⊤) (Y.right ι ⊔ X.tens ⊤) := by
    simp only [exc, tens_top, left_map, left_top]; congr 2 <;> order
  rw [rk_left_sup_right (by indep), rk_comap, rk_comap, e, exc_right_sup_tens .top_right (by indep) .top_right h le_top]; simp

theorem dist_tens_tens_le {X' : L.Sub ι} (h : Indep X Y) (h' : Indep X' Y) (k : Indep X' Y') :
    dist (X.tens Y) (X'.tens Y') ≤ dist X X' * rk Y + rk X' * dist Y Y' := by
  rw [← dist_tens_left h h', ← dist_tens_right h' k]; exact dist_triangle ..

end GaussianFoundations

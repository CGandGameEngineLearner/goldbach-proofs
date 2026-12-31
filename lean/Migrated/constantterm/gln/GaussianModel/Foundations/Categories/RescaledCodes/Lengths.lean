-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Categories.FirstLimit.Distance

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Function Statement Bridge
variable {C P ι : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] [Finite ι]
  {W : C} {I J : UnitSubobject C} {ε : ℝ}

section
variable {X B : SumSubobject W ι}

variable (b : IsBundle W) (r : rnk I = 1)
include b r

theorem degree_sup_le_of_sat (s : Sat X ⊤) (l : act I ⊤ ≤ B) (Y : SumSubobject W ι) : dgr (Y ⊔ B) ≤ dgr (X ⊔ B) - dgr I * (rnk (X ⊔ Y) - rnk X) := by
  have full {Y : SumSubobject W ι} (l' : B ≤ Y) (Y' : SumSubobject W ι) : rnk Y' ≤ rnk Y :=
    (subobjectRank_mono le_top).trans (by simpa only [subobjectRank_act b, r, one_mul] using subobjectRank_mono (l.trans l'))
  have sub : act I (X ⊔ Y) ≤ (X ⊔ Y) ⊓ (X ⊔ B) := le_inf (act_le ..) (((act_mono le_rfl le_top).trans l).trans le_sup_right)
  have e : X ⊓ act I (X ⊔ Y) = act I X := le_antisymm (((s.mono le_sup_left le_top).act b I).le_of_null inf_le_right
    (by rw [subobjectRank_act b, r, one_mul]; exact subobjectRank_mono (sup_le (act_le ..) inf_le_left))) (le_inf (act_le ..) (act_mono le_rfl le_sup_left))
  have h := size_modular degree X (act I (X ⊔ Y))
  rw [e, degree_act₂ b, degree_act₂ b, r] at h
  linarith [size_modular degree (X ⊔ Y) (X ⊔ B), dgr_le_of_le_of_rnk_le (show Y ⊔ B ≤ (X ⊔ Y) ⊔ (X ⊔ B) by order) (full le_sup_right _),
    dgr_le_of_le_of_rnk_le (sup_le (le_inf le_sup_left le_sup_left) sub)
      ((subobjectRank_mono inf_le_left).trans (by simpa only [subobjectRank_act b, r, one_mul] using subobjectRank_mono (le_sup_right (a := X) (b := act I (X ⊔ Y)))))]

theorem dist_gap_le {X' Y Y' : SumSubobject W ι} (s : Sat X ⊤) (s' : Sat X' ⊤) (t : Sat Y ⊤) (t' : Sat Y' ⊤) :
    dist (gap (act I ⊤) X Y) (gap (act I ⊤) X' Y') ≤ -2 * dgr I * (dist X X' + dist Y Y') := by
  have one {X X' : SumSubobject W ι} (s : Sat X ⊤) (s' : Sat X' ⊤) Y : gap (act I ⊤) Y X' ≤ gap (act I ⊤) X Y - 2 * dgr I * dist X X' := by
    simp only [gap_eq, sup_comm Y X', sup_assoc, dist_excess, excess]
    nlinarith [degree_sup_le_of_sat b r s (le_sup_right (a := Y)) X', degree_sup_le_of_sat b r s' le_rfl X, dgr_nonpos_of_isConstant Spectator.unit.const I, subobjectRank_mono (le_sup_left (a := X') (b := X))]
  have := one s' s Y'; have := one t' t X
  rw [dist_comm] at *
  rw [Real.dist_eq, abs_le]; constructor <;> linarith [one s s' Y, one t t' X']

end

variable (τ : Twists C P) {X Y : Subobject W}

end GaussianFoundations.Cat

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.Assembly.LinearQuotients
import GaussianModel.FiniteCovers.Assembly.StageGroups
import GaussianModel.FiniteCovers.CuspForms.Main
import GaussianModel.LanglandsGroup.Models.GL2
import GaussianModel.LanglandsGroup.AutomorphicForms.GL2
import GaussianModel.LanglandsGroup.AutomorphicForms.GL1

namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory FiniteCoverTheory.Statement

variable {L : Lin} [World L] [Integers.Large L] {F : Type} [Field F] [NumberField F]

theorem represents_character (h : Equipped L) (Θ : Integers.Theta L) (χ : Ideles.Class F →ₜ* Circle) :
    Represents Θ fun v : Ideles.Place F => {(χ (Ideles.primeClass v) : ℂ)} :=
  have ⟨O, copy⟩ := h.exists_origin Integers.Large.swaps
  (copy.inherits.reaches (reaches_self (P := fun _ _ Θ => Represents Θ _)
    ((hasClassFields_ground O.codes (Classical.arbitrary _)).represents_ideles χ))).represents h.hard Θ

theorem represents_form (h : Equipped L) (Θ : Integers.Theta L) (f : RankTwoForms.Statement.Eigenform F) : Represents Θ (satake f) := by
  refine Reaches.represents ((h.reaches_traces f).mono ?_) h.hard Θ
  rintro _ _ _ _ ⟨_, _, _, _, rfl, t⟩
  exact represents_cuspForm t

end FiniteCoverTheory.Join

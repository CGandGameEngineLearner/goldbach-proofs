-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.NeutralAutomorphism
import GaussianModel.SteinbergRankThree.Labels.GroundFields
import GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.HardSubspaces

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Maass.HardSubspace₂ Filter
open RankTwoForms.Hybrid (Strong)

namespace Constants.Small
variable {L K : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem moved_emb [Ranked L] [Ranked K] (e : Emb L K) (X : L.Sub ι) (g : Mat (κ × ι) (κ × ι)) : moved (e X) g = moved X g := by
  simp only [moved, ← e.map_right, ← e.map_map, e.excess_hom_eq]

theorem separating_of_moved [Ranked L] [Ranked K] {P : Class L} {Q : Class K} (sep : Separating P)
    (f : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), P X → ∃ Y, Q Y ∧ ∀ (κ : Type) [Finite κ] g, moved (κ := κ) Y g = moved X g) : Separating Q := by
  obtain ⟨c, p, sep⟩ := sep
  refine ⟨c, p, fun J ε q => (sep J ε q).mono fun n h k g => ?_⟩
  obtain ⟨X, x, h⟩ := h k g
  obtain ⟨Y, y, e⟩ := f X x
  exact ⟨Y, y, by simpa only [e] using h⟩

end Constants.Small

open Constants.Small

namespace SmallField
variable {L : Lin} [World L] [HasCopies L] {Z : GaussianFoundations.Flow} {Θ : Integers.Theta L} (N : Cover Θ Z)

end SmallField

namespace Origin
variable (O : Origin) {Z : GaussianFoundations.Flow} {Θ : Integers.Theta O.L} (N : Cover Θ Z)

end Origin
end SteinbergRankThree

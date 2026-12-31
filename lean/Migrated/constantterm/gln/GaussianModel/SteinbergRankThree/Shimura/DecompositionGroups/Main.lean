-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.ArtinPullback
import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.LocalArtinMap
import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.InducedEulerFactors

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives Filter MeasureTheory Decomposition

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

theorem Weil.isEuler (W : Weil Z) {M : Cover Θ (.prod GalQ)} (t : TrueFrobenius M) (le : M.field ≤ N.field)
    (h : ∀ (F : Type) [Field F] [NumberField F] (i : F →+* Qbar), ∃ div, (W.artin i).IsTrue N div) : W.IsEuler N := fun F _ _ i =>
  (h F i).elim fun _ k => Decomposition.isEuler k t le

end SteinbergRankThree

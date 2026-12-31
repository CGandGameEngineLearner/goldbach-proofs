import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Reduction
import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Completed
import GaussianModel.QuaternionForms.LocalFactors.MotiveExtensions
import GaussianModel.FiniteCovers.InfinitePlace.LocalMap
-- SPDX-License-Identifier: Apache-2.0

/-! The infinite place and the Frobenius labels must come from the same
stage. We use the construction of the infinite place from
AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.BaseData,
constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451, anonymous,
Apache-2.0, specialized to the data needed for meromorphic continuation. -/
namespace HWContinuation
open GaussianFoundations LanglandsGroupTheory

private theorem infiniteAtStage {L : Lin} [World L] [Sheaves L] [Places L]
    {Z : Flow} (S : FiniteCoverTheory.Stage L Z) :
    ∃ ι, FiniteCoverTheory.IsInfinite S.E.toCover ι := by
  have := S.ground.large
  obtain ⟨K, _, α, φ, h⟩ := QuaternionForms.exists_presentsCover S.Θ.cover
  have := h.integral
  have H := h.hypothesis S.ground.mainTheorems
  obtain ⟨X, ψ, k⟩ := h.exists_extension S.E.toCover
  obtain ⟨I⟩ := FiniteCoverTheory.Infinity.nonempty_atInfinity H X
  exact ⟨I.ι, FiniteCoverTheory.Infinity.isInfinite_of_isLocalMap k H I.isLocalMap⟩

theorem continuation : Reduction := by
  obtain ⟨L₀, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.exists_equipped
  obtain ⟨Z, N, hA⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ
  obtain ⟨L, _, _, _, D, -, -, names⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := D.ground.large
  obtain ⟨ι, h⟩ := infiniteAtStage D
  exact of_stage D names (of_completes (h.completes
    (.of_forall (isFrobenius_frob D.E.toCover))))

end HWContinuation

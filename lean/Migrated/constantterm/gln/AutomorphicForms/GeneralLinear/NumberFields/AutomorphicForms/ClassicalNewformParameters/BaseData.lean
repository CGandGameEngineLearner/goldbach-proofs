-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.EigenformParameter

open GaussianFoundations LanglandsGroupTheory

namespace GeneralLinearForms.ClassicalNewforms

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

theorem s_deltaBase : St_deltaBase := by
  obtain ⟨L₀, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.exists_equipped
  obtain ⟨Z, N, hA⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ
  obtain ⟨L, _, _, _, S, hE, -, nm⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := S.ground.large
  obtain ⟨ι, j, κ, Sp, m, cq, e, je⟩ := EpsilonFactors₂.one L Z S hE
  have := NumberField.of_ringEquiv _ _ (IntermediateField.botEquiv ℚ GaussianFoundations.Motives.Qbar).symm.toRingEquiv
  obtain ⟨Λ, -⟩ := nm ℚ ⊥ (IntermediateField.botEquiv ℚ _).toRingEquiv
  refine ⟨⟨Z, _, ι, j, ⟨κ, Sp, m⟩, cq, S.T.galois, S.T.toFrobenius.5, fun p => (e p).toRatAlgHom,
    fun p g => AlgEquiv.ext fun a => (e p).injective ((je p g a).trans (QuaternionForms.Weil.Numbers.res_apply (e p).toRatAlgHom g.1 a).symm),
    RationalAutomorphy.deltaForm Λ hE S.absolute (infiniteAtStage S)⟩⟩

end GeneralLinearForms.ClassicalNewforms

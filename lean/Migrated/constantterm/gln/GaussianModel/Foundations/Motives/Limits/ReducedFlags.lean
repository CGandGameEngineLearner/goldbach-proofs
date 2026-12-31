-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.Limits.Rounding
import GaussianModel.Foundations.Motives.Limits.LengthLaws
import GaussianModel.Foundations.Motives.Reductions.LocalVolume
import GaussianModel.Foundations.Motives.Reductions.Main

noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule.Over
open Filter Topology MeasureTheory Set Sheaf Places GaussianFoundations.Flag
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] [Sheaves L] [Sheaves L'] [Places L] [Places L'] {Λ : SubspaceLimitRule 𝒰 L L'}
  {ι : Type} [Finite ι] {V V' μ μ'} (h : Λ.Over V V' μ μ') {Δ : ℝ} {y z : ℕ → L.SubspaceFlag} {y' z' : L'.SubspaceFlag}

theorem law_of_stepwise (a : Λ.Tends y y') (b : Λ.Tends z z') (g : L.Place → L.SubspaceFlag → L.SubspaceFlag → ℝ) (g' : L'.Place → L'.SubspaceFlag → L'.SubspaceFlag → ℝ)
    (lip : ∀ᵐ v ∂μ, ∀ y z y' z', |g v y z - g v y' z'| ≤ d2 y y' + d2 z z') (lip' : ∀ᵐ v ∂μ', ∀ y z y' z', |g' v y z - g' v y' z'| ≤ d2 y y' + d2 z z')
    (H : ∀ S y z y' z', Λ.Stepwise S y y' → Λ.Stepwise S z z' → h.joint.Law (fun n v => g v (y n) (z n)) fun v => g' v y' z') :
    h.joint.Law (fun n v => g v (y n) (z n)) fun v => g' v y' z' := .of_near fun ε e => by
  obtain ⟨u, u', s, d, d'⟩ := a.exists_round (half_pos e)
  obtain ⟨w, w', t, k, k'⟩ := b.exists_round (half_pos e)
  obtain ⟨S, s, t⟩ := (s.and t).exists
  exact ⟨_, _, H _ _ _ _ _ s t, (d.and k).mono fun n d => lip.mono fun v l => (l ..).trans (by linarith), lip'.mono fun v l => (l ..).trans (by linarith)⟩

end GaussianFoundations.Motives.SubspaceLimitRule.Over

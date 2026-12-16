module

public import EHP.CircleUniversalBound
public import EHP.Deformation.ImaginaryMobius

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric MeasureTheory
open scoped ENNReal

namespace EHP

theorem inverse_moved_real_target_length_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (β : ℂ) (hβ : β.im ≠ 0)
    (K : Set ℂ) (hK : ∀ w ∈ K, w.im = 0) :
    μH[1] (p.eval ⁻¹' (mobius β '' K)) ≤
      ENNReal.ofReal (mobiusUniversalBound p.natDegree *
        (1 / (2 * |β.im|)) ^ ((p.natDegree : ℝ)⁻¹)) := by
  have hsub : mobius β '' K ⊆
      sphere ((1 / (2 * β.im) : ℝ) * I) (1 / (2 * |β.im|)) := by
    rintro u ⟨w, hw, rfl⟩
    have he : (w.re : ℂ) = w := by
      apply Complex.ext <;> simp [hK w hw]
    rw [← he]
    exact mobius_real_mem_circle β hβ w.re
  exact (measure_mono (preimage_mono hsub)).trans
    (inverse_circle_length_le_universal p hp hn _ _ (by positivity))

end EHP

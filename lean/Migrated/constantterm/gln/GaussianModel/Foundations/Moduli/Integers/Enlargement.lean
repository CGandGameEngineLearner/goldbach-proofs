-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Moduli.Integers.Smooth
import GaussianModel.Foundations.Moduli.Invariant.Main
import GaussianModel.Foundations.Moduli.Subcurve.Swaps

noncomputable section
namespace GaussianFoundations.Moduli
open Filter Galois SmoothCurve GaussianFoundations.Flow Integers

namespace SpecZ

variable {L₀ L L₁ : Lin} [World L₀] [HasCopies L₀] [World L] [Sheaves L] [Places L] [World L₁] {Θ : Theta L₀} {ι : Type} [Finite ι]

theorem act_ext (R : SpecZ L Θ) (φ : Ext L L₁) {Θ₁ : Theta L₁} (e : ∀ t, φ (R.ext (Θ.A t)) = Θ₁.A t) (ξ) {X : L.Sub ι} (m : R.curve.Alg X) :
    Θ₁.field (φ X) ∧ Θ₁.cover.act (line.real ξ) (φ X) = φ (R.smooth.flow ξ X) := by
  have n {ι : Type} [Finite ι] {X : L.Sub ι} (k : R.curve.C X) := φ.neutral_iff.2 (R.curve.C.neutral k)
  let M := agree ((Θ₁.cover.act (line.real ξ)).comp (φ.toFieldEmbedding.toPartialFieldEmb (Θ₁.field.preimage φ.toFieldEmbedding)) fun _ _ _ => id) (φ.toFieldEmbedding.compPartialFieldEmb (R.smooth.translation ξ))
  refine (R.curve.alg_le M.closed (fun _ _ X k => ⟨⟨Θ₁.constants_le (n k), R.curve.alg_of_const k⟩, ?_⟩) (fun g z => M.perm_mem g ?_) m).imp_left And.left
  · exact (Θ₁.cover.act.const _ (n k)).trans (congrArg (φ ·) (R.curve.tr_const k).symm)
  · rw [R.code_eq]
    refine ⟨⟨by simp [e], R.alg_theta _⟩, show Θ₁.cover.act _ (φ _) = φ (R.curve.tr _ _) from ?_⟩
    rw [R.tr_theta, e, e, Θ₁.cover.act_theta]

end SpecZ

end GaussianFoundations.Moduli

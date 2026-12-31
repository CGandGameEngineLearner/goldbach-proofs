import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.StableBound
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.StableLang

namespace GD

theorem stable {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
    (B : IntermediateField k Ω) [IsAlgClosed B] (t : Ω) (ht : Transcendental B t)
    (σ : Ω ≃ₐ[k] Ω) (hb : ∀ b ∈ B, σ b = b ^ Fintype.card k)
    (hs : σ t = t) (z : Ω)
    (M : IntermediateField (IntermediateField.adjoin B {t}) Ω)
    [FiniteDimensional (IntermediateField.adjoin B {t}) M]
    (hm : ∀ n : ℕ, (σ ^ n) z ∈ M) (d : ℕ)
    (hint : ∀ n : ℕ, IsIntegral (Algebra.adjoin B {t}) ((σ ^ n) z) ∧
      IsIntegral (Algebra.adjoin B {t⁻¹}) ((t⁻¹)^d * (σ ^ n) z)) :
    z ∈ Submodule.span B {y : Ω | σ y = y} :=
  orbit_fixed B σ hb z (orbit_finite t ht M (fun n : ℕ => (σ ^ n) z) hm d hint)

end GD

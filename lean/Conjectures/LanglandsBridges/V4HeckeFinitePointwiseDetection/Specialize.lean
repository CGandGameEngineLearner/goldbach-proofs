import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection.SpecializeField
import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection.SpecializeTensor



namespace HFD

set_option maxHeartbeats 400000 in
theorem specialize {C : Subring ℂ} {K : Type} [Field K] (σ : C →+* K)
    (hσ : Function.Injective σ) (ι : Type) [Countable ι] (x : ι → K) :
    ∃ (T : Subring K) (π : T →+* ℂ), (∀ i, x i ∈ T) ∧
      ∀ a : C, ∃ h : σ a ∈ T, π ⟨σ a,h⟩ = a.val := by
  exact specializeTensor (@adjoinPoint) σ hσ ι x

end HFD

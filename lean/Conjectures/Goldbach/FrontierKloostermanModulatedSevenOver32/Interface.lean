import Conjectures.EmberEdisonNumberTheory.FrontierKloostermanInterface.Goldbach.DoubleSieve7PublishedBound
import Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32.Scale

namespace WattDS

/-- The dyad, phase and Kloosterman sum in the two projects agree by definition. -/
theorem published_of_target {κ : ℝ} (h : BlueMod.Target κ) :
    Goldbach.DS7.PublishedKloostermanBoundWith κ := by
  intro ω hω hsupp ε hε
  have hW : BlueMod.GoodWeight ω :=
    ⟨fun j => hω.of_le (by simp), hsupp⟩
  obtain ⟨K, hK, hbound⟩ := h ω hW ε hε
  refine ⟨K, hK, ?_⟩
  intro R m H J τ s γ hR hm hH hJ hs
  have h := hbound R m H J τ s γ ⟨hR, hm, hH, hJ, hs⟩ trivial
  dsimp only
  refine h.trans_eq ?_
  simp only [BlueMod.shape, mul_assoc]
  rfl

end WattDS

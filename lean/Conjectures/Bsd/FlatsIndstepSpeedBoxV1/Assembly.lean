import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Machine
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Price
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Transfer

/- Final construction adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box.lean, Apache-2.0.
   The circuit uses the verified radix pairing construction. -/
noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open scoped Classical
open RadixWire

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 5000000 in
theorem boxed {c : Scale} (g : Data c)
    (hw : ∀ f : Focus c, width (g.Guess f) ≤ boxGuess f)
    (hg : ∀ f : Focus c, Gates (g.run f) (boxCost f)) : Boxed c := by
  refine ⟨g.layout, fun f => ⟨?_⟩⟩
  exact {
    coeff := g.coeff f
    total := g.total f
    balance := g.balance f
    price := g.price f
    bank := { α := g.Guess f, ready := g.ready_guess f }
    small := hw f
    run := g.run f
    gates := hg f
    spec := g.spec f
    visited := g.visited f
  }

theorem boxes_of_data (h : ∀ {c : Scale}, Data c → Boxed c) :
    Conjectures.Bsd.ShaFlatsIndstepV1.SpeedBoxProp := by
  intro _ stamps frame
  constructor
  intro k hk fail
  have base := data_large frame stamps (show 1 ≤ k by omega) fail
  unfold Scale.Large at base ⊢
  filter_upwards [base] with M hM
  filter_upwards [hM] with R₀ hR₀
  filter_upwards [hR₀] with R hR
  filter_upwards [hR] with dS hS
  intro c e₁ e₂ e₃ e₄ e₅
  obtain ⟨g⟩ := hS c e₁ e₂ e₃ e₄ e₅
  exact h g

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
end

import Conjectures.TriangleLogSaving.Oh04.Base
namespace OI
open Finset OE

def ok (w : ℕ → ℝ) := (∀ i ∈ D, 0 ≤ w i) ∧ 3 ≤ (D.filter fun i => 0 < w i).card

def Recover (H : Finset (Finset ℕ)) : Prop :=
  ∀ E ∈ H, ∀ w v, ok w → ok v → (∀ U ∈ H.erase E, (lin U w)^2 = (lin U v)^2) →
    ∀ i ∈ D, w i = v i

end OI

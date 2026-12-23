import Mathlib.Algebra.Ring.Subring.Basic
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_Transcendence_Tensor_Layout

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/IRes.lean
   Original module: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.IRes -/
section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

 
def IRes {K S X Y : Type} [CommRing K] (R : Subring K)
    (L : Layout S X) (T : X → K) (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → R, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x, y)

end OAI.NumberTheory.Transcendence.Tensor.Layout

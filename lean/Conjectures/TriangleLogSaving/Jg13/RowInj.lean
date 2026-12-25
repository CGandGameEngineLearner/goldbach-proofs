import Conjectures.TriangleLogSaving.Jg13.Common

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K
open Finset
private def stamp (U : Finset ℕ) : ℕ := ∑ x ∈ U, 2 ^ x

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private lemma stampCount : (I.image (stamp ∘ r)).card = I.card := by decide +kernel

lemma rowInjective : Set.InjOn r (↑I : Set ℕ) := by
  intro i hi j hj he
  exact injOn_of_card_image_eq stampCount hi hj (congrArg stamp he)
end JG13K

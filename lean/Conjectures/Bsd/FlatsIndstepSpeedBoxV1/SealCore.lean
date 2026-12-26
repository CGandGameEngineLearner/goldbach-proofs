import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.BusRules

/- Adapted from openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Seal.lean (Apache-2.0).
Ported to the merged interfaces using explicit Boolean wiring and cost bounds. -/

open Conjectures.Bsd.PatchUpperFaithfulV3.V3

/-!
# Stamp normalization

Split each supply edge into truly independent endpoints (even in
the presence of loops). Recover the stamp by summing against equality tests
on prescribed prefixes. As a result we have unconditional
locality of the vertex operations.
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp RadixWire
open scoped Classical

/-- Logic inside a sign. -/
def check (P : Prop) : SignType := if P then 1 else 0

lemma check_yes {P : Prop} (h : P) : check P = 1 := ite_eq_left h
lemma check_no {P : Prop} (h : ¬P) : check P = 0 := ite_eq_right h

lemma check_ne {P : Prop} : check P ≠ 0 ↔ P := by simp [check]

lemma check_cast (P : Prop) [Decidable P] :
    (check P : ℚ) = if P then 1 else 0 := by by_cases h : P <;> simp [check, h]

lemma check_pair (P Q : Prop) : check P * check Q = check (P ∧ Q) := by
  by_cases h : P <;> simp [check, h]

lemma check_prod {I : Type} [Fintype I] (P : I → Prop) :
    ∏ i, check (P i) = check (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · simp [check, h]
  obtain ⟨i, ni⟩ := not_forall.mp h
  rw [check_no h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (check_no ni)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box

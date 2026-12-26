import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Routing

/- Exact-width encodings. The output mask is shared by all pins. The summation argument follows openai/math, 25d68c0, Deploy/Code.lean, Apache-2.0. -/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire


namespace End
variable {α : Type} [Bus α] [Finite (Bus.Pin α)]

def enc (a : α) : Bits (width α) :=
  fun i => Bus.send a ((Finite.equivFin (Bus.Pin α)).symm i)

def unpack (α : Type) [Bus α] [Finite (Bus.Pin α)] (u : Bits (width α)) : Bus.Pin α → Bool :=
  fun j => u (Finite.equivFin (Bus.Pin α) j)

def dec (α : Type) [Bus α] [Finite (Bus.Pin α)] (u : Bits (width α)) : Option α :=
  if h : Valid α (unpack α u) then some h.choose else none

lemma unpack_enc (a : α) : unpack α (enc a) = Bus.send a := by
  funext i
  simp [unpack, enc]

lemma dec_enc (a : α) : dec α (enc a) = some a := by
  have h : Valid α (unpack α (enc a)) := ⟨a,(unpack_enc a).symm⟩
  rw [dec, dite_eq_left h]
  exact congrArg some (Bus.inj (h.choose_spec.trans (unpack_enc a)))

lemma dec_eq {u : Bits (width α)} {a : α} : dec α u = some a ↔ u = enc a := by
  refine ⟨?_, fun e => e ▸ dec_enc a⟩
  intro e
  unfold dec at e
  split at e
  · next h =>
      obtain rfl := Option.some.inj e
      funext i
      rw [enc, h.choose_spec]
      exact congrArg u ((Finite.equivFin (Bus.Pin α)).apply_symm_apply i).symm
  · contradiction

lemma enc_injective : Function.Injective (@enc α _ _) :=
  fun _ _ e => Option.some.inj (by simpa only [dec_enc] using congrArg (dec α) e)

lemma sum_dec {M : Type*} [AddCommMonoid M] [Fintype α] (f : Option α → M)
    (zero : f none = 0) :
    ∑ u, f (dec α u) = ∑ a, f (some a) := by
  symm
  apply Fintype.sum_of_injective _ enc_injective
  · intro u hu
    cases e : dec α u with
    | none => exact zero
    | some a => exact False.elim (hu ⟨a, (dec_eq.mp e).symm⟩)
  · intro a
    rw [dec_enc]

lemma enc_free : Gates (@enc α _ _) 0 :=
  Cost.piZero fun i => (Cost.own α).send_wire.eval ((Finite.equivFin (Bus.Pin α)).symm i)

lemma dec_cost (α : Type) [Bus α] [Finite (Bus.Pin α)] [Ready α] :
    Gates (dec α) (2048 * (1 + width α)) := by
  let D := Deck.own (Bits (width α))
  let v (u : Bits (width α)) := Valid α (unpack α u)
  have b : Cost D (unpack α) 0 :=
    Cost.piZero fun i => (Cost.own _).eval ((Finite.equivFin (Bus.Pin α)) i)
  have valid : Cost D v (1024 * width α) :=
    (((b.pair (Cost.const D (True,True))).map (Ready.step (α := α))).fst.congr
      (fun u => true_and (Valid α (unpack α u)))).le (by omega)
  have flag : Cost (D.add v) (fun u => decide (v u)) 0 :=
    Cost.decide_wire v (Cost.last D v)
  have wired : Cost (D.add v) (dec α) (width (Option α) * 1) := by
    apply Cost.pins
    rintro (_ | i)
    · refine (flag.congr ?_).le (by decide)
      intro u
      by_cases h : Valid α (unpack α u)
      · simp only [v, decide_eq_true h, dec, dite_eq_left h]
        rfl
      · simp only [v, decide_eq_false h, dec, dite_eq_right h]
        rfl
    · refine (flag.andBool ((b.weaken v).eval i)).congr ?_
      intro u
      by_cases h : Valid α (unpack α u)
      · simp only [v, decide_eq_true h, Bool.true_and, dec, dite_eq_left h]
        exact (congrFun h.choose_spec i).symm
      · simp only [v, decide_eq_false h, Bool.false_and, dec, dite_eq_right h]
        rfl
  exact (valid.bind wired).le (by rw [widthOption]; omega)

end End

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

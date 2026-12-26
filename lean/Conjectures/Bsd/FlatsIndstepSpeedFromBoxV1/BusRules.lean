import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Level
import Conjectures.Bsd.FlatsIndstepSpeedRadixV1.PairCore

/-
Interface transport and direct Boolean circuits for signs and optional calls.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/{Wire/Bus,Sign,Speed/Run}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1

open RadixWire
open scoped Classical

theorem readyEquiv {α β : Type} [Bus β] [Ready β] (e : α ≃ β) :
    @Ready α (Bus.equiv e) := by
  let : Bus α := Bus.equiv e
  have test (u : Bus.Pin α → Bool) : Valid α u ↔ Valid β u := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e a, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨e.symm b, congrArg Bus.send (e.apply_symm_apply b)⟩
  refine ⟨Gates.congr (Ready.step (α := β)) ?_⟩
  intro p
  exact Prod.ext (propext (and_congr_right fun _ => (test p.1).symm)) rfl

namespace Speed.Assemble

scoped instance readyCall (n w : ℕ) : Ready (Call n w) := readyEquiv (callEquiv n w)
scoped instance readySigned (n : ℕ) : Ready (Signed n) := readyEquiv (Signed.equiv n)
scoped instance readyScore (m p : ℕ) : Ready (Score m p) := readyEquiv (scoreEquiv m p)

end Speed.Assemble

lemma widthOption (α : Type) [Bus α] [Finite (Bus.Pin α)] :
    width (Option α) = width α + 1 := by
  change Nat.card (Option (Bus.Pin α)) = Nat.card (Bus.Pin α) + 1
  let := Fintype.ofFinite (Bus.Pin α)
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

lemma widthSign : width SignType = 2 := by
  change width (Option Bool) = 2
  rw [widthOption, width_bool]

lemma widthSigned (m : ℕ) : width (Signed m) = Nat.clog 2 (2 * m + 1) :=
  width_fin _

variable {σ α : Type} {D : Deck σ} {k : ℕ}

lemma Cost.someFree [Bus α] {x : σ → α} (h : Cost D x k) :
    Cost D (fun s => some (x s)) k := by
  refine h.makes.output ?_
  rintro _ ⟨i, rfl⟩
  cases i with
  | none => exact .inr ⟨true, rfl⟩
  | some i => exact .inl ⟨i, rfl⟩

lemma Cost.isSomeWire [Bus α] {x : σ → Option α} (h : Cost D x k) :
    Cost D (fun s => (x s).isSome = true) k := by
  have a : Cost D (fun s => (x s).isSome) k := by
    refine (h.send_wire.eval none).congr ?_
    intro s
    cases x s <;> rfl
  exact a.map Gates.true_eq

lemma multiply_signs :
    Gates (fun p : SignType × SignType => p.1 * p.2) 4 := by
  have x := (Cost.own (SignType × SignType)).fst.send_wire
  have y := (Cost.own (SignType × SignType)).snd.send_wire
  have keep := (x.eval none).andBool (y.eval none)
  have neg := keep.andBool ((x.eval (some ())).xorBool (y.eval (some ())))
  refine (keep.pair neg).makes.restrict ?_
  rintro _ ⟨i, rfl⟩
  cases i with
  | none =>
    refine ⟨Sum.inl (), ?_⟩
    funext p
    rcases p with ⟨u, v⟩
    cases u <;> cases v <;> rfl
  | some i =>
    cases i
    refine ⟨Sum.inr (), ?_⟩
    funext p
    rcases p with ⟨u, v⟩
    cases u <;> cases v <;> rfl

lemma product_signs {I : Type} (t : Finset I) :
    Gates (fun f : I → SignType => ∏ i ∈ t, f i) (4 * t.card) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, mul_zero]
    exact Cost.const _ _
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((((Cost.own _).eval i).pair ih).map multiply_signs).le (by omega)

theorem cast_sign_prod {R ι : Type*} [CommRing R] (t : Finset ι) (f : ι → SignType) :
    ((∏ i ∈ t, f i : SignType) : R) = ∏ i ∈ t, (f i : R) :=
  map_prod SignType.castHom f t

namespace Speed

variable {n w : ℕ}

@[simp] lemma valid_none : valid (n := n) (w := w) none = 1 := by
  have h : (Call.idle n w).Valid := ⟨Function.bijective_id, fun _ => rfl⟩
  exact ite_eq_left h

@[simp] lemma valid_some (c : Call n w) : valid (some c) = c.eval := rfl

end Speed
end Conjectures.Bsd.ShaFlatsIndstepV1

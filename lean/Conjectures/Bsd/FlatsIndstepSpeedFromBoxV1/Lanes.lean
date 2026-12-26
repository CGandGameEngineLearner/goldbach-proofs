import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Solve
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Coding
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.LastBounds

/-
Block assembly, End (lanes).
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/End.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Closing a representation by packing into lanes
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

open RadixWire

namespace End

/-- Option elimination -/
def once {α β : Type} (u : Option α) (d : β) (f : α → β) :=
  let z := u
  if h : z.isSome then f (z.get h) else d

variable {c : Scale} (l : Level c)

lemma cost_once {σ α β : Type} [Bus α] [Bus β] [Finite (Bus.Pin α)] [Finite (Bus.Pin β)]
    {D : Deck σ} {p : σ → Option α} {k u : ℕ} (d : β) (f : σ → α → β)
    (hp : Cost D p k)
    (hf : ∀ a : α, Cost (D.add (fun s => (p s).getD a))
      (fun s => f s ((p s).getD a)) u) :
    Cost D (fun s => once (p s) d (f s)) (2*k + 4*width α + u + 4*width β) := by
  by_cases h : Nonempty α
  · obtain ⟨a⟩ := h
    have v := hp.map (getDefault_gates a)
    have q := ((hp.isSomeWire.weaken (fun s => (p s).getD a)).itePin (hf a) (Cost.const _ d))
    refine ((v.bind q).congr ?_).le (by omega)
    intro s
    cases p s <;> simp [once]
  · refine ((Cost.const D d).congr ?_).le (Nat.zero_le _)
    intro s
    cases p s with
    | none => rfl
    | some a => exact (h ⟨a⟩).elim

/-- Group blocks into H lanes -/
def lane : Fin c.H × Job l ≃ l.Block := Fintype.equivOfCardEq (by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_prod, Nat.card_fin, job_full, Level.Block, Nat.card_fin])

/-- Index time slots in a lane -/
def slot : Job l × l.Time ≃ Fin (c.T / c.H) := Fintype.equivOfCardEq (by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_prod, Level.Time, Nat.card_fin l.t, Nat.card_fin (c.T / c.H), job_time])

variable {l} (r : Rep l)

abbrev Keys := Job l → r.key.α
abbrev Guess := Job l → r.bank.α
abbrev LaneTape (c : Scale) := Fin (c.T / c.H) → c.Input

def laneFrame (y : LaneTape c) (k : Keys r) (j : Job l) : Frame l r.key :=
  (k j, fun t => y (slot l (j, t)))

/-- Sign function for `Checks`; options allow key/guess decode failure. -/
def test (y : LaneTape c) (k : Option (Keys r)) (g : Option (Guess r)) : SignType :=
  once k 0 fun keys => once g 0 fun guess =>
    ∏ j, settle l (r.run (laneFrame r y keys j, guess j))

/-- Block product within a lane (zero on bad key codes) -/
def laneSum (p : Bits (width (Keys r)) × LaneTape c) : ℚ :=
  ∑ u, (test r p.2 (dec (Keys r) p.1) (some u) : ℚ)

lemma key_width : width (Keys r) ≤ c.T ^ 103 := by
  change width (Job l → r.key.α) ≤ _
  rw [width_fun]
  exact blockScale (job_le l) (r.size_key.trans l.knob_top)

lemma guess_width : width (Guess r) ≤ Nat.card (Job l) * l.mass := by
  change width (Job l → r.bank.α) ≤ _
  rw [width_fun]
  exact Nat.mul_le_mul_left _ r.size_bank

lemma local_tape {σ : Type} {D : Deck σ} {y : σ → LaneTape c} {k : σ → Keys r}
    {g : σ → Guess r} (hy : Cost D y 0) (hk : Cost D k 0) (hg : Cost D g 0)
    (short : l.d = c.s) :
    Cost D (fun s => ∏ j, settle l (r.run (laneFrame r (y s) (k s) j, g s j)))
      (Nat.card (Job l) * (l.cost + l.cost) + 4 * Nat.card (Job l)) := by
  have a : Cost D (fun s j => settle l (r.run (laneFrame r (y s) (k s) j, g s j)))
      (Nat.card (Job l) * (l.cost + l.cost)) := by
    apply Cost.piConst
    intro j
    have f : Cost D (fun s => laneFrame r (y s) (k s) j) 0 :=
      (hk.eval j).pair (Cost.piZero (fun t => hy.eval (slot l (j,t))))
    exact (((f.pair (hg.eval j)).map r.gates).map (settle_gates l short)).le (by omega)
  refine (a.map (product_signs Finset.univ)).le ?_
  rw [Finset.card_univ, Nat.card_eq_fintype_card]

abbrev LocalInput := (Bits (width (Keys r)) × LaneTape c) × Bits (width (Guess r))

lemma test_cost (short : l.d = c.s) :
    Gates (fun p : LocalInput r =>
      test r p.1.2 (dec (Keys r) p.1.1) (dec (Guess r) p.2)) c.fastCost := by
  let X := LocalInput r
  let p := fun x : X => dec (Keys r) x.1.1
  let q := fun x : X => dec (Guess r) x.2
  let D := Deck.own X
  have y : Cost D (fun x => x.1.2) 0 := (Cost.own X).fst.snd
  have k : Cost D p (2048 * (1 + width (Keys r))) := by
    exact ((Cost.own X).fst.fst.map (dec_cost (Keys r))).le (by omega)
  have g : Cost D q (2048 * (1 + width (Guess r))) := by
    exact ((Cost.own X).snd.map (dec_cost (Guess r))).le (by omega)
  let J := Nat.card (Job l)
  let U := J * (l.cost + l.cost) + 4 * J
  let V := 2 * (2048 * (1 + width (Guess r))) + 4 * width (Guess r) + U + 4 * width SignType
  let f (x : X) (a : Keys r) (b : Guess r) := ∏ j, settle l (r.run (laneFrame r x.1.2 a j,b j))
  refine (cost_once (u := V) 0 (fun x a => once (q x) 0 (f x a)) k ?_).le ?_
  · intro a
    let z := fun x => (p x).getD a
    refine cost_once (u := U) 0 (fun x => f x (z x)) (g.weaken z) ?_
    intro b
    exact local_tape r ((y.weaken z).weaken _) ((Cost.last D z).weaken _)
      (Cost.last _ _) short
  · unfold V U J
    rw [widthSign, mul_add (Nat.card (Job l))]
    have := key_width r
    have := guess_width r
    have := cheap_public c
    have := cheap_mass l
    have := cheap_gates l
    have : 0 < c.T ^ 103 := pow_pos c.t_pos _
    have h := Nat.le_mul_of_pos_right (Nat.card (Job l)) (l.vol_pos.trans_le l.cost_min)
    omega

lemma cheap (short : l.d = c.s) : Checks (laneSum r) c.fastCost c.fastCost := by
  have guess := (guess_width r).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2 ^ 60)).trans (cheap_mass l))
  refine ⟨width (Guess r), guess, _, test_cost r short, fun p => ?_⟩
  exact (sum_dec (fun u => (test r p.2 (dec (Keys r) p.1) u : ℚ)) (by simp [test, once])).symm

lemma laneSum_eq (y : LaneTape c) (k : Keys r) :
    laneSum r (enc k, y) = ∏ j, r.block (laneFrame r y k j) := by
  unfold laneSum
  simp only [dec_enc]
  change ∑ u : Guess r, (((∏ j, settle l (r.run (laneFrame r y k j, u j))) : SignType) : ℚ) =
    (∏ j, r.block (laneFrame r y k j) : ℚ)
  simp only [cast_sign_prod, settle_cast, Rep.block, Fintype.prod_sum]

end End

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

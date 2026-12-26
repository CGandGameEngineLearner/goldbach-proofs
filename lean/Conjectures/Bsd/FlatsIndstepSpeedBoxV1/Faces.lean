import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.FaceBounds
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.ColorSelect

/- Adapted from openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Faces.lean.
   Ported to the Goldbach interfaces with direct circuits and explicit estimates. -/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Stamp RadixWire Radix Mail
open scoped Classical

variable {c : Scale} (g : Data c) (f : Focus c)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
private lemma face_frag {X : Type} {D : Deck X}
    {q : X → g.K₁ f} {u : X → Bits (spool f)}
    (hq : Cost D q 0) (hu : Cost D u 0) (a : Dir c.k) (j : g.Rung) (i : ℕ) :
    Cost D (fun x => g.frag f (q x) a j (u x) i) (c.S ^ 3) := by
  let m := j.val + g.F.m * i
  by_cases hm : m < spool f
  · have r : Cost D (fun x => keyEquiv g.Edge (spool f) (book₁ f) (q x)) 0 := hq
    let z : Fin (spool f + 1) := ⟨m, Nat.lt_succ_of_lt hm⟩
    have enabled := ((Cost.const D z).pair (r.fst.eval (g.bridge a))).map
      (RadixWire.Gates.fin_lt (spool f + 1))
    simp only [frag, show j.val + g.F.m * i = m from rfl, dite_eq_left hm]
    refine (enabled.itePin (hu.eval ⟨m, hm⟩) (Cost.const _ false)).le ?_
    rw [width_bool]
    have hs := mail_large c
    have hl := spool_log f
    have hp : 1 ≤ c.S ^ 2 := pow_pos (by omega : 0 < c.S) _
    have h := Nat.mul_le_mul_right (c.S ^ 2) hs
    rw [pow_succ' c.S 2]
    omega
  · simp only [frag, show j.val + g.F.m * i = m from rfl, dite_eq_right hm]
    exact (Cost.const _ false).le (Nat.zero_le _)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
private lemma face_pack (C : g.Color) (s : Slot f) :
    Gates (fun p : g.Input f × g.Charts f (book₁ f) × g.Rolls f =>
      g.pinsHere₂ f C p.1 p.2.1 p.2.2 s) (f.w * c.S ^ 507) := by
  let X := g.Input f × g.Charts f (book₁ f) × g.Rolls f
  let A := Dir c.k × g.Rung
  let signs (x : X) (a : A) (t : Bool) (w : Fin (g.stock f C a.1)) :=
    g.frag f (x.2.1 (g.level g.first t) s) a.1 a.2 (x.2.2 s (g.bridge a.1) t) w.val
  have own := Cost.own X
  have hS := mail_large c
  have side : Cost (.own X) signs (Nat.card A * (Nat.card Bool * (f.w * c.S ^ 500 * c.S ^ 3))) := by
    apply Cost.piConst
    intro a
    apply Cost.piConst
    intro t
    have w : Nat.card (Fin (g.stock f C a.1)) ≤ f.w * c.S ^ 500 := by
      rw [Nat.card_fin]
      have h := g.width₂ f C (.inl a)
      rw [shield_eq] at h
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g.ctrl_base 500))
    refine Cost.le ?_ (Nat.mul_le_mul_right _ w)
    apply Cost.piConst
    intro i
    exact g.face_frag f ((own.snd.fst.eval (g.level g.first t)).eval s)
      (((own.snd.snd.eval s).eval (g.bridge a.1)).eval t) a.1 a.2 i.val
  have cat : Cost (.own X) (fun p : X => fun a : g.Rung × Dir c.k =>
      g.cat₂ f p.1 s a.1 a.2) 0 :=
    Cost.piZero fun a => Cost.piZero fun t => Cost.piZero fun i =>
      (own.fst.snd.eval (!t,a.2.2)).eval (g.port f (s,.inr (a.1,a.2.1,i)))
  refine ((side.pair cat).map (weld_gates (fun a => Bool → Bits ((g.order₂ f C).width a)))).le ?_
  rw [add_zero,add_zero]
  have na : Nat.card A ≤ c.S ^ 3 := by
    dsimp only [A]
    rw [Dir, Base.Rung, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin,
      pow_succ c.S 2,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by simpa using c.bit_bound) (g.P_k.trans g.ctrl_base))
      (g.P_m.trans g.ctrl_base)
  have nb : Nat.card Bool ≤ c.S := by simpa using c.bit_bound
  refine (Nat.mul_le_mul na (Nat.mul_le_mul_right _ nb)).trans ?_
  rw [mul_assoc f.w, ← pow_add, mul_comm c.S (f.w * _), mul_assoc f.w, ← pow_succ,
    mul_comm _ (f.w * _), mul_assoc f.w, ← pow_add]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma face₁_gates (v : g.Vertex) (s : Slot f) :
    Gates (fun w : _ × _ × _ × _ => g.face₁ f v w.1 w.2.1 w.2.2.1 w.2.2.2 s)
      (f.w * c.S ^ shield 100000) := by
  let X := g.Input f × (Slot f → g.Pocket f) × g.Charts f (book₁ f) × g.Rolls f
  have own := Cost.own X
  let side (x : X) (t : Bool) := if t then x.2.1 s else g.pocket f x.1 false s
  have h : Cost (.own X) side 0 := by
    apply Cost.piZero
    intro t
    cases t
    · exact own.fst.map (g.ctrl_pocket f false s)
    · exact own.snd.fst.eval s
  have pins : Cost (.own X) (fun x : X => g.pinsHere₁ f x.1 x.2.1 s) 0 := by
    apply Cost.piZero
    rintro (u | a)
    · exact Cost.piZero fun t => (h.eval t).fst
    · exact (h.eval a.1).snd.eval a.2
  have key := (own.snd.snd.fst.eval v.1).eval s
  have roll := own.snd.snd.snd.eval s
  refine ((key.pair (pins.pair roll)).map (signet_gates g.market (g.order₁ f) (g.stamp₁ f) v
    ((g.sound₁ f).gate v))).le ?_
  simp only [zero_add]
  exact face_pow_le c (g.face_sign f (face_hw f (face_book f) (g.B₁_small.trans (r_S c))))
    (by rw [shield_eq]; decide)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma face₂_gates (v : g.Vertex) (s : Slot f) :
    Gates (fun p : _ × _ × _ × _ × _ =>
      g.face₂ f v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 s)
      (f.w * c.S ^ shield 100000) := by
  let X := g.Input f × g.Charts f (book₁ f) × g.Charts f (book₂ f) × g.Rolls f × g.Rolls f
  let which (p : X) := g.color f (p.2.1 v.1 s)
  let signs (C : g.Color) (p : X) :=
    signet g.market (g.order₂ f C) (g.stamp₂ f C) v (p.2.2.1 v.1 s)
      (g.pinsHere₂ f C p.1 p.2.1 p.2.2.2.1 s) (p.2.2.2.2 s)
  have own := Cost.own X
  have col : Gates which (c.S ^ shield 10000) := by
    simpa only [zero_add] using! ((own.snd.fst.eval v.1).eval s).map (g.color_gates f)
  have per (C : g.Color) : Gates (signs C) (f.w * c.S ^ 2000) := by
    have pins := (own.fst.pair (own.snd.fst.pair own.snd.snd.snd.fst)).map (g.face_pack f C s)
    have key := (own.snd.snd.fst.eval v.1).eval s
    have roll := own.snd.snd.snd.snd.eval s
    refine ((key.pair (pins.pair roll)).map (signet_gates g.market (g.order₂ f C)
      (g.stamp₂ f C) v ((g.sound₂ f C).gate v))).le ?_
    simp only [zero_add,add_zero]
    exact mail_budget le_rfl (g.face_sign f (face_hw f le_rfl g.B₂_small)) (by decide) (by decide)
  refine (Color.select g col per).le ?_
  exact face_pow_le c (g.face_select_fee f (n := width SignType) (by rw [widthSign]))
    (by rw [shield_eq,shield_eq]; decide)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma valid₁_gates :
    Gates (g.Valid₁ f) (f.hop * c.S ^ shield 100000) := by
  have test := ((g.sound₁ f).test).le (face_pow_le c
    (face_hw f (face_book f) (g.B₁_small.trans (r_S c)))
    (show 1303 ≤ shield 30000 by rw [shield_eq]; decide))
  have a : Gates (fun p : g.Book₁ f => fun i => (g.stamp₁ f).valid (p i))
      (Nat.card (Slot f) * (f.w * c.S ^ shield 30000)) := by
    apply Cost.piConst
    intro i
    simpa only [zero_add] using! ((Cost.own _).eval i).map test
  refine (a.map Gates.allFin).le ?_
  rw [Slot,Nat.card_fin]
  exact face_flag_fee f

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma valid₂_gates :
    Gates (fun p : _ × _ => g.Valid₂ f p.1 p.2)
      (f.hop * c.S ^ shield 100000) := by
  let X := g.Book₁ f × g.Book₂ f
  have own := Cost.own X
  have a : Gates (fun p : X => fun i => (g.stamp₂ f (g.color f (p.1 i))).valid (p.2 i))
      (Nat.card (Slot f) * (f.w * c.S ^ shield 30000)) := by
    apply Cost.piConst
    intro i
    let A (p : X) := g.color f (p.1 i)
    let B (C : g.Color) (p : X) := (g.stamp₂ f C).valid (p.2 i)
    have x : Gates A (c.S ^ shield 10000) := by
      simpa only [zero_add] using! (own.fst.eval i).map (g.color_gates f)
    have y (C : g.Color) : Gates (B C) (f.w * c.S ^ 2000) := by
      refine ((own.snd.eval i).map (g.sound₂ f C).test).le ?_
      rw [zero_add]
      exact face_pow_le c (face_hw f le_rfl g.B₂_small) (by decide)
    exact (Color.select g x y).le (g.face_select_fee f (n := width Prop) (by rw [width_prop]; decide))
  refine (a.map Gates.allFin).le ?_
  rw [Slot,Nat.card_fin]
  exact face_flag_fee f

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

end

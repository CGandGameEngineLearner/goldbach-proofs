import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.RotationCore

/- Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Rotation.lean.
   Direct circuits for the local moves, activity masks, and the two relay families. -/

noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Stamp RadixWire Radix Mail
open scoped Classical
variable {c : Scale} (g : Data c) (f : Focus c) {b : ℕ}

private lemma read_mask {X : Type} {D : Deck X}
    {q : X → Key g.Edge (spool f) b}
    (hq : Cost D q 0) (a : g.Edge) (i : Fin (spool f)) :
    Cost D (fun x => i.val < ((q x).width a).val) (8 * Nat.clog 2 (spool f + 1)) := by
  have r : Cost D (fun x => keyEquiv g.Edge (spool f) b (q x)) 0 := hq
  let j : Fin (spool f + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  have t := ((Cost.const D j).pair (r.fst.eval a)).map (RadixWire.Gates.fin_lt (spool f + 1))
  rw [zero_add, zero_add] at t
  exact t

private lemma read_budget : 8 * Nat.clog 2 (spool f + 1) + 4 ≤ c.S ^ 3 := by
  have hs := mail_large c
  have hl := spool_log f
  have hp : 1 ≤ c.S ^ 2 := pow_pos (by omega : 0 < c.S) _
  have h := Nat.mul_le_mul_right (c.S ^ 2) hs
  rw [show (3:ℕ) = 2+1 by rfl, pow_succ']
  omega

private abbrev MoveTest := g.Move × Slot f × Fin (spool f)

private lemma test_count : Nat.card (g.MoveTest f) ≤ f.hop * c.S ^ 1004 := by
  have hs := mail_large c
  have hm := g.P_m.trans (g.P_upper.trans (r0_S c))
  have ht := g.P_site.trans (g.P_upper.trans (r0_S c))
  have h : g.F.m + 1 ≤ c.S ^ 2 := by nlinarith
  rw [MoveTest, Base.Move, Base.Row, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fin,
    Nat.card_prod, Slot, Nat.card_fin, Nat.card_fin, spool, shield_eq]
  refine (Nat.mul_le_mul (Nat.mul_le_mul h (Nat.mul_le_mul ht ht))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (r0_S c) _)))).trans ?_
  rw [Focus.hop, ← pow_two c.S, show (1004:ℕ) = (2+2) + 1000 by decide,
    pow_add c.S (2+2) 1000, pow_add c.S 2 2]
  exact le_of_eq (by ac_rfl)

private def test_move (p : g.Charts f b × g.Rolls f) (i : g.MoveTest f) : Prop :=
  i.2.2.val < ((p.1 i.1.1 i.2.1).width (g.move i.1)).val →
    p.2 i.2.1 (g.move i.1) false i.2.2 = p.2 i.2.1 (g.move i.1) true i.2.2

set_option synthInstance.maxSize 2048 in
lemma moves_gates :
    Gates (fun p : g.Charts f b × _ => g.movesOK f p.1 p.2)
      (f.hop * c.S ^ shield 10000) := by
  let X := g.Charts f b × g.Rolls f
  let x := Cost.own X
  let fee := 8 * Nat.clog 2 (spool f + 1) + 3
  have one : Cost (.own X) (g.test_move f (b := b)) (Nat.card (g.MoveTest f) * fee) := by
    apply Cost.piConst
    rintro ⟨a,s,j⟩
    have enabled := g.read_mask f ((x.fst.eval a.1).eval s) (g.move a) j
    have bit := (x.snd.eval s).eval (g.move a)
    have eq := (((bit.eval false).eval j).pair ((bit.eval true).eval j)).map
      (Gates.eq_pin (α := Bool))
    refine ((enabled.pair eq).map (Gates.binProp (fun u v => u → v))).le ?_
    rw [width_bool]
  have all := one.map Gates.allFin
  refine (all.congr ?_).le ?_
  · intro p
    apply propext
    exact ⟨fun h a s j => h (a,s,j), fun h i => h i.1 i.2.1 i.2.2⟩
  · rw [← Nat.mul_succ]
    have r : fee + 1 ≤ c.S ^ 3 := read_budget f
    refine (Nat.mul_le_mul (g.test_count f) r).trans ?_
    rw [mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := c.bit_bound; omega)
      (by rw [shield_eq]; decide))

set_option synthInstance.maxSize 2048 in
lemma packets_gates (t side : Bool) :
    Gates (fun p : g.Charts f b × g.Rolls f => g.packets f t side p.1 p.2)
      (f.hop * c.S ^ 4) := by
  let X := g.Charts f b × g.Rolls f
  let x := Cost.own X
  rw [Focus.hop, mul_assoc, ← show Nat.card (Slot f) = f.b by simp [Slot]]
  apply Cost.piConst
  intro s
  have mask : Cost (.own X)
      (fun p : X => (g.packets f t side p.1 p.2 s).1)
      (Nat.card (g.Bit f) * (8 * Nat.clog 2 (spool f + 1))) := by
    apply Cost.piConst
    intro i
    exact g.read_mask f ((x.fst.eval (g.shift t i.1.1 side)).eval s) (g.link t i.1) i.2
  have bits : Cost (.own X)
      (fun p : X => (g.packets f t side p.1 p.2 s).2) 0 := by
    apply Cost.piZero
    intro i
    exact (((x.snd.eval s).eval (g.link t i.1)).eval side).eval i.2
  refine (mask.pair bits).le ?_
  rw [add_zero, show (4:ℕ) = 3 + 1 by rfl, pow_succ', ← mul_assoc f.w]
  exact Nat.mul_le_mul (g.courier_card f) ((Nat.le_add_right _ _).trans (read_budget f))

set_option synthInstance.maxSize 2048 in
lemma relay_gates :
    Gates (fun p : _ × g.Charts f b × _ × _ =>
      g.relay f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ shield 100000) := by
  let X := LinkTags f × g.Charts f b × g.Rolls f × Receipts f
  let x := Cost.own X
  have pass (t : Bool) : Cost (.own X)
      (fun p : X => g.courier f (p.1 t)
        (g.packets f t false p.2.1 p.2.2.1)
        (g.packets f t true p.2.1 p.2.2.1) (p.2.2.2 t))
      (f.hop * c.S ^ 50001) := by
    have u := x.snd.fst.pair x.snd.snd.fst
    have hs := u.map (g.packets_gates f t false)
    have hr := u.map (g.packets_gates f t true)
    refine (((x.fst.eval t).pair (hs.pair (hr.pair (x.snd.snd.snd.eval t)))).map
      (g.courier_gates f)).le ?_
    simp only [zero_add, add_zero]
    exact mail_budget (mail_budget (l := 5) le_rfl le_rfl (by decide) (by decide)) le_rfl
      (by decide) (by rw [shield_eq]; decide)
  have board : Cost (.own X) (fun p : X => fun t : Bool =>
      g.courier f (p.1 t) (g.packets f t false p.2.1 p.2.2.1)
        (g.packets f t true p.2.1 p.2.2.1) (p.2.2.2 t))
      (Nat.card Bool * (f.hop * c.S ^ 50001)) := Cost.piConst pass
  have perm : Gates (fun u : Bool → Mail.Index c → Query f.b f.w =>
      fun i : Relay c => u i.1 i.2) 0 :=
    Cost.piZero fun i => ((Cost.own _).eval i.1).eval i.2
  refine (board.map perm).le ?_
  rw [show Nat.card Bool = 2 by simp, two_mul, add_zero]
  exact mail_budget le_rfl le_rfl (by rw [shield_eq]; decide) (by rw [shield_eq]; decide)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

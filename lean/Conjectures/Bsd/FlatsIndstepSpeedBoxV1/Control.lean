import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.ControlCore

/- Adapted from openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Control.lean.
   Ported to the Goldbach interfaces with direct circuits and explicit estimates. -/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Stamp RadixWire Radix Mail
open scoped Classical

variable {c : Scale} (g : Data c) (f : Focus c)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma ctrl_color_width : width g.Color ≤ c.S ^ 5 := by
  change width (Dir c.k → Fin (g.tints + 1)) ≤ _
  rw [width_fun,width_fin]
  have a := mail_large c
  have hk := g.P_k.trans g.ctrl_base
  have h : Nat.card (Dir c.k) ≤ c.S ^ 2 := by
    rw [Dir, Nat.card_prod, Nat.card_fin, pow_two]
    exact Nat.mul_le_mul (by simpa using c.bit_bound) hk
  have l : Nat.clog 2 (g.tints + 1) ≤ c.S ^ 3 := by
    refine (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans ?_
    have := g.tints_le
    have t := Nat.mul_le_mul_left (c.S ^ 2) c.bit_bound
    have hpos : 0 < c.S ^ 2 := pow_pos (by omega) _
    rw [pow_succ c.S 2]; omega
  simpa only [← pow_add] using Nat.mul_le_mul h l

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma ctrl_scatter_cost {α : Type} [Bus α] (h : width α ≤ f.w * c.S ^ 5) :
    pairCost (Slot f) g.Color α ≤ f.hop * c.S ^ 23 := by
  have hb := mail_bp f
  have hw := mail_wp f
  have hS := mail_large c
  have big : 2 ^ shield 1000000 ≤ c.S :=
    (Scale.expLe (by rw [shield_eq,shield_eq]; decide)).trans (mail_aux c)
  have hC : 1 + Nat.card g.Color ≤ c.S ^ 2 := by
    have t := g.colors.trans (r0_S c)
    exact (show 1 + Nat.card g.Color ≤ 2 * c.S by omega).trans
      ((Nat.mul_le_mul_right _ c.bit_bound).trans_eq (pow_two c.S).symm)
  have m : 1 + Nat.card (Slot f) ≤ 2 * f.b := by rw [Slot,Nat.card_fin]; omega
  have wt : 1 + width g.Color + width α + Nat.clog 2 (Nat.card (Slot f)) ≤ 4 * (f.w * c.S ^ 5) := by
    have a := g.ctrl_color_width.trans (Nat.le_mul_of_pos_left _ hw)
    have b := (Assemble.logBank (Slot f)).trans ((width_slot f).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < c.S) 5)))
    have : 0 < f.w * c.S ^ 5 := Nat.mul_pos hw (pow_pos (by omega) _)
    omega
  unfold pairCost
  calc
    _ ≤ c.S * (c.S ^ 2) ^ 8 * (2 * f.b) * (4 * (f.w * c.S ^ 5)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul big (Nat.pow_le_pow_left hC _)) m) wt
    _ = f.hop * c.S ^ 22 * 8 := by unfold Focus.hop; ring
    _ ≤ _ := by rw [pow_succ c.S 22, ← mul_assoc f.hop]; exact Nat.mul_le_mul_left _ (by omega)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma ctrl_drift {X α : Type} [Bus α] [Finite (Bus.Pin α)]
    {D : Deck X} {K : X → g.Book₁ f} {r : X → g.Passport f} {y : X → Slot f → α}
    (h : width α ≤ f.w * c.S ^ 5)
    (hk : Cost D K 0) (hr : Cost D r 0) (hy : Cost D y 0) :
    Cost D (fun p => g.drift f (K p) (r p) (y p)) (f.hop * c.S ^ shield 100000) := by
  have top : Nat.card (Slot f) ≤ f.hop := by
    rw [Slot,Nat.card_fin,Focus.hop]
    exact Nat.le_mul_of_pos_right _ (mail_wp f)
  have send : Cost D (fun p => g.reported f (r p)) (f.hop * c.S ^ shield 10000) := by
    refine Cost.le ?_ (Nat.mul_le_mul_right _ top)
    apply Cost.piConst
    intro i
    exact ((((hr.eval i).eval g.first).snd.fst).map (g.color_gates f)).le (by rw [zero_add])
  have recv : Cost D (fun p => fun i => g.color f (K p i)) (f.hop * c.S ^ shield 10000) := by
    refine Cost.le ?_ (Nat.mul_le_mul_right _ top)
    apply Cost.piConst
    intro i
    exact ((hk.eval i).map (g.color_gates f)).le (by rw [zero_add])
  refine ((send.pair (recv.pair hy)).map scatterColor_gates).le ?_
  rw [add_zero]
  have e : shield 10000 < 10001 := by rw [shield_eq]; decide
  exact mail_budget (mail_budget le_rfl le_rfl e e) (g.ctrl_scatter_cost f h)
    (by rw [shield_eq]; decide) (by rw [shield_eq]; decide)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma hist_gates :
    Gates (fun p : _ × _ × _ => g.hist f p.1 p.2.1 p.2.2)
      (f.hop * c.S ^ shield 100000) := by
  let X := g.Book₁ f × g.Book₂ f × g.Passport f
  let mv := fun p : X => g.drift f p.1 p.2.2 p.2.2
  have v := Cost.own X
  have drifted : Cost (.own X) mv (f.hop * c.S ^ shield 100000) :=
    g.ctrl_drift f ((g.message_width f).trans (Nat.le_mul_of_pos_right _
      (pow_pos (by have := c.bit_bound; omega : 0 < c.S) 5))) v.fst v.snd.snd v.snd.snd
  rw [← add_zero (f.hop * _)]
  apply drifted.bind
  apply Cost.piZero
  intro i
  apply Cost.piZero
  intro j
  by_cases hj : j.val = 0
  · simp only [hist,dite_eq_left hj]
    exact (Cost.const _ i).pair (((v.fst.eval i).weaken mv).pair ((v.snd.fst.eval i).weaken mv))
  · simp only [hist,dite_eq_right hj]
    exact ((Cost.last (.own X) mv).eval i).eval _

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma backbone_gates :
    Gates (fun p : _ × _ × _ × _ => g.backbone f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ shield 200000) := by
  let X := g.Input f × g.Book₁ f × g.Book₂ f × g.Passport f
  have v := Cost.own X
  have call : Cost (.own X) (fun p : X => callEquiv f.b f.v p.1.1) 0 := v.fst.fst
  have shifted : Gates (fun u : g.Hist f => fun i => fun j : g.Rung => u i j.castSucc) 0 :=
    Cost.piZero fun i => Cost.piZero fun j => ((Cost.own _).eval i).eval j.castSucc
  have payload := (v.snd.map (g.hist_gates f)).map shifted
  refine ((call.fst.pair (payload.pair v.snd.snd.snd)).map (letter_gates (g.message_width f))).le ?_
  simp only [zero_add,add_zero]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := c.bit_bound; omega)
    (by rw [shield_eq,shield_eq]; decide))

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma ctrl_pocket (t : Bool) (i : Slot f) :
    Gates (fun x : g.Input f => g.pocket f x t i) 0 := by
  have v := Cost.own (g.Input f)
  have call : Cost (.own (g.Input f)) (fun x : g.Input f => callEquiv f.b f.v x.1) 0 := v.fst
  have a : Cost (.own (g.Input f))
      (fun x : g.Input f => if t then x.1.tgt i else x.1.src i) 0 := by
    cases t
    · exact call.snd.fst.eval i
    · exact call.snd.snd.eval i
  exact a.pair (Cost.piZero fun j => Cost.piZero fun r => Cost.piZero fun u =>
    (v.snd.eval (!r,j)).eval (g.port f (i,.inl (t,u))))

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma pocket_width : width (g.Pocket f) ≤ f.w * c.S ^ 5 := by
  change width (Bits f.v × (Fin c.k → Bool → Bits (g.cap₁ f))) ≤ _
  rw [width_prod,width_bits,width_fun,width_fun,width_bits,Nat.card_fin,
    show Nat.card Bool = 2 by simp]
  have hS := mail_large c
  have hv := (g.v_small f).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g.ctrl_base _))
  have hw : g.cap₁ f ≤ f.w * c.S ^ 3 := by
    exact (Nat.mul_le_mul hv (g.P_h.trans g.ctrl_base)).trans_eq (by ring)
  calc
    _ ≤ f.w * c.S ^ 2 + c.S * (2 * (f.w * c.S ^ 3)) :=
      Nat.add_le_add hv (Nat.mul_le_mul (g.P_k.trans g.ctrl_base) (Nat.mul_le_mul_left _ hw))
    _ ≤ f.w * c.S ^ 4 * 3 := by
      have h := Nat.mul_le_mul_left f.w (Nat.pow_le_pow_right (by omega : 0 < c.S) (by decide : 2 ≤ 4))
      nlinarith only [h]
    _ ≤ _ := by rw [pow_succ c.S 4, ← mul_assoc f.w]; exact Nat.mul_le_mul_left _ (by omega)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma pockets_gates :
    Gates (fun p : _ × _ × _ => g.pockets f p.1 p.2.1 p.2.2)
      (f.hop * c.S ^ shield 200000) := by
  let X := g.Input f × g.Book₁ f × g.Passport f
  have v := Cost.own X
  have p : Cost (.own X) (fun x : X => fun i => g.pocket f x.1 true i) 0 :=
    Cost.piZero fun i => v.fst.map (g.ctrl_pocket f true i)
  refine (g.ctrl_drift f (g.pocket_width f) v.snd.fst v.snd.snd p).le ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := c.bit_bound; omega)
    (by rw [shield_eq,shield_eq]; decide))

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

end

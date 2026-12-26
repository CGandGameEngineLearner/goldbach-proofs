import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Drive
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.WidthBook
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Rotation
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Faces

/- Adapted from openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Machine.lean
   Uses the verified pairing construction and the local circuit interface. -/

noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Stamp RadixWire Scale Mail
open scoped Classical
variable {c : Scale} (g : Data c) (f : Focus c)

private lemma receipts_width : width (Receipts f) ≤ 2 * (f.hop * c.r0 ^ shield 20000) := by
  unfold Receipts Map
  rw [width_fun, width_fun, show Nat.card Bool = 2 by simp]
  have h : Nat.card (Address f) = c.r0 ^ shield 20000 * f.b := by
    rw [Address, Batch, Slot, Nat.card_prod, Nat.card_fin, Nat.card_fin]
    rfl
  rw [h]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul_left _ (mail_addr_w f)).trans ?_
  unfold Focus.hop
  exact le_of_eq (by ac_rfl)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
lemma small : width (g.Guess f) ≤ boxGuess f := by
  have ha : c.S ^ 30 ≤ f.w :=
    (ctrl_s_bound c (by decide : 30 ≤ 100000000)).trans (f.d_low.trans (mail_dw f))
  have hb := (g.width_book₁ f).trans (Nat.mul_le_mul_left f.b ha)
  have hc := (g.width_book₂ f).trans (Nat.mul_le_mul_left f.b ha)
  have hp : width (g.Passport f) ≤ f.hop := by
    unfold Passport Slot
    rw [width_fun, Nat.card_fin]
    exact Nat.mul_le_mul_left f.b (g.message_width f)
  have he := receipts_width f
  have hr := r0_large c
  have hr' : 0 < c.r0 := by omega
  have hd : width (g.Rolls f) ≤ f.hop * c.r0 ^ shield 20000 := by
    apply le_trans (g.width_rolls f)
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right hr'
    rw [shield_eq]
    decide
  have hx := Nat.le_mul_of_pos_right f.hop (pow_pos hr' (shield 20000))
  have hz := Nat.mul_le_mul_right (f.hop * c.r0 ^ shield 20000) hr
  unfold Guess Witness
  rw [width_prod, width_prod, width_prod, width_prod, width_prod, width_prod]
  change width (g.Book₁ f) ≤ f.hop at hb
  change width (g.Book₂ f) ≤ f.hop at hc
  apply le_trans (b := c.r0 * (f.hop * c.r0 ^ shield 20000)) (by omega)
  rw [mul_left_comm, ← pow_succ']
  exact Nat.mul_le_mul_left f.hop (Nat.pow_le_pow_right hr' (by simp only [shield_eq]; decide))

private lemma score_bits : 2 * width (BoxScore f) ≤ 40 * f.hop := by
  have a : Nat.clog 2 (boxScore f) ≤ 2 * f.hop := by
    apply Nat.clog_le_of_le_pow
    rw [boxScore, c.s_eq, two_mul, pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le
      (expLe ((w_lower f).trans (Nat.le_mul_of_pos_left _ (mail_bp f))))
  have b : Nat.clog 2 (slots c) ≤ f.hop := by
    rw [slots, shield_eq, c.r0_eq, ← pow_mul, Nat.clog_pow _ _ (by decide : 1 < 2)]
    refine le_trans ?_ ((w_lower f).trans (Nat.le_mul_of_pos_left _ (mail_bp f)))
    have := c.levels.r
    have := c.levels.ds
    have := c.levels.s
    omega
  have h := Assemble.scoreWidth (boxScore f) (slots c)
  have := hop_pos f
  unfold BoxScore
  omega

private def machineFee := f.hop * c.S ^ shield 300000

private lemma allowance {n : ℕ} (hn : n ≤ 300000) :
    f.hop * c.S ^ shield n ≤ machineFee f := by
  have := c.bit_bound
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  simpa only [shield_eq] using hn

private lemma fee_large : 40 * f.hop ≤ machineFee f := by
  rw [mul_comm]
  apply Nat.mul_le_mul_left
  exact le_trans (show 40 ≤ c.S from le_trans (by decide) (mail_large c))
    (Nat.le_self_pow (by rw [shield_eq]; decide) _)

private lemma fee_box : 64 * machineFee f ≤ boxCost f := by
  have high : 64 ≤ c.s := le_trans (by have := mail_large c; omega : 64 ≤ c.S)
    (by rw [c.s_eq]; exact Nat.lt_two_pow_self.le)
  rw [machineFee, boxCost, mul_left_comm, shield_eq]
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul high (ctrl_s_bound c (by decide : 300000 ≤ 100000000))).trans
    (by rw [← pow_two]; exact Nat.pow_le_pow_right c.s_pos (by decide))

private lemma vertex_bound : Nat.card g.Vertex ≤ c.S ^ 3 := by
  have hc := mail_large c
  have hm := g.P_m.trans g.ctrl_base
  have hs := g.P_site.trans g.ctrl_base
  rw [Base.Vertex, Nat.card_prod, Base.Row, Nat.card_fin]
  have h : g.F.m + 1 ≤ c.S ^ 2 := by
    rw [pow_two]
    exact le_trans (show g.F.m + 1 ≤ 2 * c.S by omega) (Nat.mul_le_mul_right _ c.bit_bound)
  rw [pow_succ c.S 2]
  exact Nat.mul_le_mul h hs

private lemma face_fee : Nat.card g.Vertex * (Nat.card (Slot f) *
    (f.w * c.S ^ shield 100000)) ≤ machineFee f := by
  have := c.bit_bound
  rw [Slot, Nat.card_fin]
  apply (Nat.mul_le_mul_right _ g.vertex_bound).trans
  rw [← mul_assoc f.b, mul_left_comm (c.S ^ 3), ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    (by simp only [shield_eq]; decide))

private lemma faceSigns :
    Gates (fun t : g.Vertex → Slot f → SignType => ∏ v, ∏ i, t v i) (machineFee f) := by
  let X := g.Vertex → Slot f → SignType
  have each : Cost (.own X) (fun t : X => fun v => ∏ i, t v i)
      (Nat.card g.Vertex * (4 * Nat.card (Slot f))) := by
    apply Cost.piConst
    intro v
    simpa only [Finset.card_univ, Nat.card_eq_fintype_card, zero_add] using!
      ((Cost.own X).eval v).map (product_signs Finset.univ)
  refine (each.map (product_signs Finset.univ)).le ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have h : 8 ≤ f.w * c.S ^ shield 100000 :=
    (show 8 ≤ f.w from le_trans (by have := mail_large c; omega : 8 ≤ c.S) (w_lower f)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by have := c.bit_bound; omega) _))
  apply le_trans _ (g.face_fee f)
  rw [mul_comm 4 (Nat.card (Slot f)), mul_comm 4 (Nat.card g.Vertex), ← mul_add]
  apply Nat.mul_le_mul_left
  have nonzero : 1 ≤ Nat.card (Slot f) := by rw [Slot, Nat.card_fin]; exact mail_bp f
  have hh := Nat.mul_le_mul_left (Nat.card (Slot f)) h
  omega

private abbrev StageInput (b : ℕ) := LinkTags f × g.Charts f b × g.Rolls f × Prop ×
  (g.Vertex → Slot f → SignType) × Receipts f

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private lemma stage_cost (b : ℕ) :
    Gates (fun x : g.StageInput f b =>
      g.stage f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) (4 * machineFee f) := by
  have z := Cost.own (g.StageInput f b)
  have test : Gates check 0 := Gates.iteSign
  have ok := z.snd.snd.snd.fst.map test
  have signs := z.snd.snd.snd.snd.fst.map (g.faceSigns f)
  have motion := ((z.snd.fst.pair z.snd.snd.fst).map (g.moves_gates f)).map test
  have packets := (z.fst.pair (z.snd.fst.pair
    (z.snd.snd.fst.pair z.snd.snd.snd.snd.snd))).map (g.relay_gates f)
  refine ((((ok.pair signs).map multiply_signs).pair motion).map multiply_signs |>.pair packets).le ?_
  have hm := allowance f (by decide : 10000 ≤ 300000)
  have hr := allowance f (by decide : 100000 ≤ 300000)
  have ha := fee_large f
  have hb := hop_pos f
  omega

private lemma dock_cost :
    Gates (fun x : Prop × Query f.b f.w × Part f × Part f =>
      dock f x.1 x.2.1 x.2.2.1 x.2.2.2) 8 := by
  let X := Prop × Query f.b f.w × Part f × Part f
  have t := Cost.own X
  have test : Gates check 0 := Gates.iteSign
  have sign := ((t.fst.map test).pair
    ((t.snd.snd.fst.fst.pair t.snd.snd.snd.fst).map multiply_signs)).map multiply_signs
  have lead : Cost (.own X) (fun x : X => fun _ : Unit => x.2.1) 0 :=
    Cost.piZero fun _ => t.snd.fst
  have tail := (t.snd.snd.fst.snd.pair t.snd.snd.snd.snd).map concat_gates
  exact sign.pair (((lead.pair tail).map concat_gates).map (widen_gates (p := slots c)))

private lemma build_faces {A : Type} [Bus A] (t : A → g.Vertex → Slot f → SignType)
    (h : ∀ v s, Gates (fun x => t x v s) (f.w * c.S ^ shield 100000)) :
    Gates t (machineFee f) :=
  (Cost.piConst fun v => Cost.piConst fun i => h v i).le (g.face_fee f)

private lemma first_free : Gates (g.firstKey f) 0 :=
  Cost.piZero fun j => Cost.piZero fun i =>
    (((Cost.own (g.Hist f)).eval i).eval j).snd.fst

private lemma second_free : Gates (g.secondKey f) 0 :=
  Cost.piZero fun j => Cost.piZero fun i =>
    (((Cost.own (g.Hist f)).eval i).eval j).snd.snd

private lemma addr_free : Gates (g.addr f) 0 :=
  Cost.piZero fun t => Cost.piZero fun i =>
    (((Cost.own (g.Hist f)).eval i).eval (g.jump t)).fst

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
theorem gates : Gates (g.run f) (boxCost f) := by
  let X := BoxScore f × g.Input f × g.Guess f
  have v := Cost.own X
  have x := v.snd.fst
  have K := v.snd.snd.fst
  have H := v.snd.snd.snd.fst
  have y := v.snd.snd.snd.snd.fst
  have z := v.snd.snd.snd.snd.snd.fst
  have w := v.snd.snd.snd.snd.snd.snd
  have request := K.pair (H.pair w.fst)
  have q := (x.pair request).map (g.backbone_gates f)
  have histC := request.map (g.hist_gates f)
  have k := histC.map (g.first_free f)
  have h := histC.map (g.second_free f)
  have u := histC.map (g.addr_free f)
  have ps := (x.pair (K.pair w.fst)).map (g.pockets_gates f)
  have f₁ := g.build_faces f (fun p : _ × _ × _ × _ => fun v i =>
    g.face₁ f v p.1 p.2.1 p.2.2.1 p.2.2.2 i) (g.face₁_gates f)
  have f₂ := g.build_faces f (fun p : _ × _ × _ × _ × _ => fun v i =>
    g.face₂ f v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 i) (g.face₂_gates f)
  have signs₁ := (x.pair (ps.pair (k.pair y))).map f₁
  have signs₂ := (x.pair (k.pair (h.pair (y.pair z)))).map f₂
  have out := (u.pair (k.pair (y.pair ((K.map (g.valid₁_gates f)).pair (signs₁.pair w.snd.fst))))).map
    (g.stage_cost f (book₁ f))
  have inside := (u.pair (h.pair (z.pair (((K.pair H).map (g.valid₂_gates f)).pair (signs₂.pair w.snd.snd))))).map
    (g.stage_cost f (book₂ f))
  have auth := (v.fst.pair ((K.pair H).map (g.score_gates f))).map Gates.eq_pin
  refine ((auth.pair (q.pair (out.pair inside))).map (dock_cost f)).le ?_
  apply le_trans _ (fee_box f)
  have h₁ := allowance f (by decide : 100000 ≤ 300000)
  have h₂ := allowance f (by decide : 200000 ≤ 300000)
  have h₃ := score_bits f
  have h₄ := fee_large f
  have h₅ := hop_pos f
  omega

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
end

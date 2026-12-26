import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.ShaAvP443FlatsIndstepV1.BoxChecks
import Conjectures.Bsd.ShaAvP443FlatsIndstepV1.BoxBase

section
/-
Width, validation and circuits for backbone certificates.
Registered definitions obtained from openai/math,
25d68c071b4859f800ddbe07a3d51f37830104d2 under Apache-2.0,
OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Control.lean and Machine.lean.
This version derives all gate and width estimates explicitly.
-/

noncomputable section
open scoped Classical
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Stamp Radix RadixWire
open scoped Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

variable {c : Scale} (g : Data c) (f : Focus c)

private lemma readyKeys {A : Type} [Finite A] (n b : ℕ) : Ready (Key A n b) :=
  readyEquiv (keyEquiv A n b)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
lemma readyGuess : Ready (g.Guess f) := by
  have hr₁ : Ready (Key g.Edge (spool f) (book₁ f)) := readyKeys _ _
  have hr₂ : Ready (Key g.Edge (spool f) (book₂ f)) := readyKeys _ _
  have hb₁ : Ready (g.Book₁ f) := by infer_instance
  have hb₂ : Ready (g.Book₂ f) := by infer_instance
  have hroll : Ready (g.Rolls f) := by infer_instance
  have hi : Ready (g.Info f) := by infer_instance
  have hp : Ready (g.Passport f) := by infer_instance
  have hm : Ready (Mail.Map f) := by infer_instance
  have hr : Ready (Receipts f) := by infer_instance
  have hw : Ready (g.Witness f) := by infer_instance
  infer_instance

private lemma boostR {x y n m : ℕ} (h : x ≤ y * c.r0 ^ n) (e : n ≤ m) :
    x ≤ y * c.r0 ^ m := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (r0_pos _) e))

private lemma receipt_bound (h : 2 ≤ c.r0) :
    width (Receipts f) ≤ f.hop * c.r0 ^ 40002 := by
  have hr : 0 < c.r0 := r0_pos c
  have hw := w_pos f
  have q : width (Mail.Address f) ≤ f.w * c.r0 ^ 20001 := by
    change width (Fin (Mail.count c) × Fin f.b) ≤ _
    rw [width_prod, width_fin, width_fin, Mail.count, shield_eq]
    have h₁ : Nat.clog 2 (c.r0 ^ 20000) ≤ f.w * c.r0 ^ 20000 :=
      (Bound.clogNat _).trans (Nat.le_mul_of_pos_left _ hw)
    have h₂ : Nat.clog 2 f.b ≤ f.w * c.r0 ^ 20000 :=
      ((Bound.db f).trans (Bound.dw f)).trans (Nat.le_mul_of_pos_right _ (pow_pos hr _))
    refine (Nat.add_le_add h₁ h₂).trans ?_
    rw [← mul_two, mul_assoc, pow_succ c.r0 20000]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
  change width (Bool → Mail.Address f → Mail.Address f) ≤ _
  rw [width_fun, width_fun, show Nat.card Bool = 2 by simp,
    show Nat.card (Mail.Address f) = Mail.count c * f.b by
      rw [Mail.Address, Nat.card_prod, Mail.Batch, Nat.card_fin, Slot, Nat.card_fin]]
  apply (Nat.mul_le_mul h (Nat.mul_le_mul_left _ q)).trans
  rw [Mail.count, shield_eq, Focus.hop]
  exact le_of_eq (by ring)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
lemma small : width (g.Guess f) ≤ boxGuess f := by
  let fee := f.hop * c.r0 ^ 50000
  have low := g.P_min.trans g.P_upper
  have h₁ : width (g.Book₁ f) ≤ fee := by
    apply (g.bBookOne f).trans
    rw [← mul_assoc]
    exact boostR (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Bound.dw f))) (by decide)
  have h₂ : width (g.Book₂ f) ≤ fee := by
    apply (g.bBookTwo f).trans
    rw [← mul_assoc]
    exact boostR (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Bound.dw f))) (by decide)
  have h₃ : width (g.Rolls f) ≤ fee := boostR (g.bRollsWidth f) (by decide)
  have h₄ : width (g.Passport f) ≤ fee := by
    change width (Fin f.b → g.Rung → g.Info f) ≤ _
    rw [width_fun, Nat.card_fin]
    exact (Nat.mul_le_mul_left _ (g.message_width f)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (r0_pos _) _))
  have h₅ : width (Receipts f) ≤ fee :=
    boostR (receipt_bound f (le_trans (by decide) low)) (by decide)
  simp only [Guess, Witness, width_prod]
  apply le_trans (b := 7 * fee) (by omega)
  calc
    _ ≤ c.r0 * fee := Nat.mul_le_mul_right _ (le_trans (by decide) low)
    _ = f.hop * c.r0 ^ 50001 := by
      unfold fee
      rw [mul_left_comm, mul_comm c.r0, ← pow_succ]
    _ ≤ boxGuess f := by
      rw [boxGuess, shield_eq]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (r0_pos c) (by decide))

private lemma pocket_width : Bound c f.w 9 (width (g.Pocket f)) := by
  have p := (Bound.r0 c).of g.P_upper
  have v := ((Bound.unit c f.w).right (p.pow 2)).of (g.v_le f)
  have u := ((Bound.unit c f.w).right (p.pow 3)).of (g.ratio_le f _ g.P_h)
  have k := p.of g.P_k
  change Bound c f.w 9 (width (Bits f.v × (Fin c.k → Bool → Bits (g.cap₁ f))))
  rw [width_prod, width_bits, width_fun, width_fun, width_bits,
    Nat.card_fin, show Nat.card Bool = 2 by simp]
  exact (v.add (k.left ((Bound.two c).left u))).relax (by decide)

private lemma color_width : Bound c 1 203 (width g.Color) := by
  have p := (Bound.r0 c).of g.P_upper
  have t : Bound c 1 200 g.tints := by
    rw [Base.tints, shield_eq]
    exact p.pow 200
  change Bound c 1 203 (width ((Bool × Fin c.k) → Fin (g.tints + 1)))
  rw [width_fun, width_fin, Nat.card_prod, Nat.card_fin,
    show Nat.card Bool = 2 by simp]
  exact ((Bound.two c).right (p.of g.P_k)).right (t.add (Bound.one c)).bits

private lemma color_count : Bound c 1 1 (Nat.card g.Color) :=
  (Bound.r0 c).of g.colors

private lemma slot_count : Bound c f.b 0 (Nat.card (Slot f)) := by
  rw [Slot, Nat.card_fin]
  exact Bound.unit _ _

private lemma slot_log : Bound c f.w 0 (Nat.clog 2 (Nat.card (Slot f))) := by
  rw [Slot, Nat.card_fin]
  exact Bound.of_le _ ((Bound.db f).trans (Bound.dw f))

private lemma pair_budget {α : Type} [Bus α] (h : Bound c f.w 9 (width α)) :
    Bound c f.hop 500 (pairCost (Slot f) g.Color α) :=
  (Bound.pair f (slot_count f) g.color_count
    (g.color_width.bump (w_pos f)) h (slot_log f)).relax (by decide)

private lemma freeMap {σ α β : Type} [Bus α] [Bus β] {D : Deck σ} {x : σ → α}
    {y : α → β} {m : ℕ} (h : Cost D x 0) (e : Gates y m) :
    Cost D (fun p => y (x p)) m :=
  (h.map e).le (le_of_eq (zero_add _))

private lemma freeBind {σ α β : Type} [Bus α] [Bus β] {D : Deck σ} {x : σ → α}
    {y : σ → β} {m : ℕ} (h : Cost D x m) (e : Cost (D.add x) y 0) :
    Cost D y m :=
  (h.bind e).le (le_of_eq (add_zero _))

private lemma scatterStep {σ I A C : Type} [Finite I] [Bus A] [Finite (Bus.Pin A)]
    [Bus C] [Finite (Bus.Pin C)] {D : Deck σ} {a b : σ → I → C} {z : σ → I → A}
    {m n : ℕ} (ha : Cost D a m) (hb : Cost D b m) (hz : Cost D z 0)
    (e : m + m + pairCost I C A ≤ n) :
    Cost D (fun p => scatterColor (a p) (b p) (z p)) n := by
  have w : Cost D (fun p => (b p, z p)) m := (hb.pair hz).le (le_of_eq (add_zero _))
  exact ((ha.pair w).map scatterColor_gates).le e

private lemma color_iteration :
    Bound c f.hop 1000000 (Nat.card (Slot f) * c.S ^ 1000000) := by
  have t : Bound c 1 1000000 (c.S ^ 1000000) := by simp only [Bound, one_mul, le_refl]
  exact (slot_count f).mul (t.bump (w_pos f))

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma drift_cost {σ α : Type} [Bus α] [Finite (Bus.Pin α)]
    {D : Deck σ} {K : σ → g.Book₁ f} {r : σ → g.Passport f} {y : σ → Slot f → α}
    (ks : Cost D K 0) (rs : Cost D r 0) (ys : Cost D y 0)
    (ha : Bound c f.w 9 (width α)) :
    Cost D (fun p => g.drift f (K p) (r p) (y p)) (f.hop * c.S ^ 10000000) := by
  let m := Nat.card (Slot f) * c.S ^ 1000000
  have h₁ : Cost D (fun p => g.reported f (r p)) m := by
    apply Cost.piConst
    intro i
    exact freeMap ((rs.eval i).eval g.first).snd.fst (g.color_gates f)
  have h₂ : Cost D (fun p i => g.color f (K p i)) m := by
    apply Cost.piConst
    intro i
    exact freeMap (ks.eval i) (g.color_gates f)
  have hm := color_iteration f
  exact scatterStep h₁ h₂ ys (((hm.add hm).add (g.pair_budget f ha)).lim (by decide))

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
lemma hist_gates :
    Gates (fun p : g.Book₁ f × g.Book₂ f × g.Passport f => g.hist f p.1 p.2.1 p.2.2)
      (f.hop * c.S ^ 10000000) := by
  let T := g.Book₁ f × g.Book₂ f × g.Passport f
  let z := fun p : T => g.drift f p.1 p.2.2 p.2.2
  have x := Cost.own T
  have hx : Cost (.own T) z (f.hop * c.S ^ 10000000) :=
    g.drift_cost f x.fst x.snd.snd x.snd.snd
      ((Bound.of_le c (g.message_width f)).relax (by decide))
  refine freeBind hx ?_
  apply Cost.piZero
  intro i
  apply Cost.piZero
  intro j
  by_cases e : j.val = 0
  · simp only [hist, dite_eq_left e]
    have y := x.weaken z
    exact (Cost.const _ i).pair ((y.fst.eval i).pair (y.snd.fst.eval i))
  · simp only [hist, dite_eq_right e]
    exact ((Cost.last (.own T) z).eval i).eval _

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
lemma pockets_gates :
    Gates (fun p : g.Input f × g.Book₁ f × g.Passport f => g.pockets f p.1 p.2.1 p.2.2)
      (f.hop * c.S ^ 10000000) := by
  let T := g.Input f × g.Book₁ f × g.Passport f
  have h := Cost.own T
  have x : Cost (.own T) (fun p => callEquiv _ _ p.1.1) 0 := h.fst.fst
  have y : Cost (.own T) (fun p i => g.pocket f p.1 true i) 0 := by
    apply Cost.piZero
    intro i
    have b : Cost (.own T) (fun p (j : Fin c.k) (r : Bool) => g.cat₁ f p.1 i (true,j) r) 0 := by
      apply Cost.piZero
      intro j
      apply Cost.piZero
      intro r
      apply Cost.piZero
      intro k
      exact (h.fst.snd.eval (!r,j)).eval (g.port f (i, .inl (true,k)))
    exact (x.snd.snd.eval i).pair b
  exact g.drift_cost f h.snd.fst h.snd.snd y (g.pocket_width f)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
lemma backbone_gates :
    Gates (fun p : g.Input f × g.Book₁ f × g.Book₂ f × g.Passport f =>
      g.backbone f p.1 p.2.1 p.2.2.1 p.2.2.2) (f.hop * c.S ^ 10000000) := by
  let T := g.Input f × g.Book₁ f × g.Book₂ f × g.Passport f
  let z := fun p : T => g.hist f p.2.1 p.2.2.1 p.2.2.2
  have h := Cost.own T
  have hz : Cost (.own T) z (f.hop * c.S ^ 10000000) :=
    freeMap h.snd (g.hist_gates f)
  refine freeBind hz ?_
  have x : Cost (.own T) (fun p => callEquiv _ _ p.1.1) 0 := h.fst.fst
  have a : Cost ((Deck.own T).add z) (fun p i (j : g.Rung) => z p i j.castSucc) 0 :=
    Cost.piZero fun i => Cost.piZero fun j => ((Cost.last _ z).eval i).eval j.castSucc
  exact letter_free (g.message_width f) (x.fst.weaken z) a (h.snd.snd.snd.weaken z)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from the box assembly in openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2, HeckeWeil/Flats/Speed/Box.
The bounds below combine actual Boolean gate derivations on the exported buses.
-/

noncomputable section
open scoped Classical
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Radix RadixWire Mail Stamp
variable {c : Scale} (g : Data c) (f : Focus c)

lemma scoreSpace (f : Focus c) : Bound c f.hop 100100 (width (BoxScore f)) := by
  have sp := (s_le_w f).trans (Nat.le_mul_of_pos_left _ (Bound.bpos f))
  have p : 0 < f.hop := hop_pos f
  have b : Bound c f.hop 0 c.s := Bound.of_le c sp
  have z : Bound c f.hop 1 (Nat.clog 2 (boxScore f)) :=
    (((Bound.unit c f.hop).of (Bound.clogNat _)).add (b.of (Bound.clogNat _))).of Bound.clog_product
  have w : Bound c f.hop 0 (Nat.clog 2 (slots c)) := by
    apply Bound.of_le
    have hs : slots c ≤ c.s := by
      rw [slots,shield_eq]
      simpa only [one_mul] using (((Bound.r0 c).pow 100000).toS (by decide))
    exact (Bound.clogNat _).trans (hs.trans sp)
  have inc (x : ℕ) : Nat.clog 2 (x+1) ≤ Nat.clog 2 x + 1 := by
    apply Bound.clog
    rw [pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) x
    have hn : 0 < 2 ^ Nat.clog 2 x := by positivity
    omega
  change Bound c f.hop 100100
    (width (Signed (boxScore f) × Fin (slots c + 1) × (Bool → Bool → Fin (boxScore f + 1))))
  rw [width_prod, widthSigned, width_prod, width_fun, width_fun, width_fin, width_fin,
    show Nat.card Bool = 2 by simp]
  have one := (Bound.one c).bump p
  have x := ((((Bound.of_le c (show Nat.clog 2 2 ≤ 1 by decide)).bump p).add z).of
    Bound.clog_product).add one
  have y := (Bound.two c).left ((Bound.two c).left ((z.add one).of (inc _)))
  exact ((x.of (inc _)).add (((w.add one).of (inc _)).add y)).relax (by decide)

lemma keysFree :
    Gates (fun d : g.Hist f => (g.addr f d, g.firstKey f d, g.secondKey f d)) 0 := by
  have h := Cost.own (g.Hist f)
  have a : Gates (g.addr f) 0 :=
    Cost.piZero fun t => Cost.piZero fun i => ((h.eval i).eval (g.jump t)).fst
  have l : Gates (g.firstKey f) 0 :=
    Cost.piZero fun j => Cost.piZero fun i => ((h.eval i).eval j).snd.fst
  have r : Gates (g.secondKey f) 0 :=
    Cost.piZero fun j => Cost.piZero fun i => ((h.eval i).eval j).snd.snd
  exact Cost.pair a (Cost.pair l r)

lemma faceCircuit {X : Type} [Bus X] (z : X → g.Vertex → Slot f → SignType)
    (h : ∀ v i, Gates (fun p => z p v i) (f.w * c.S ^ 10000000)) :
    Gates z (f.hop * c.S ^ 10000010) := by
  have a := (slots_bound f).mul (linearB c f.w 10000000)
  refine Cost.le (Cost.piConst (k := Nat.card (Slot f) * (f.w * c.S ^ 10000000)) ?_)
    ((g.vertex_count.left a).lim (by decide))
  intro v
  exact Cost.piConst (z := fun p => z p v) (h v)

abbrev StageIn (b : ℕ) :=
  LinkTags f × g.Charts f b × g.Rolls f × Prop × (g.Vertex → Slot f → SignType) × Receipts f

def stageMap {b : ℕ} (p : g.StageIn f b) : Part f :=
  g.stage f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

set_option maxHeartbeats 15000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
theorem assemble
    (histG : Gates (fun p : g.Book₁ f × g.Book₂ f × g.Passport f =>
      g.hist f p.1 p.2.1 p.2.2) (f.hop * c.S ^ 10000000))
    (backG : Gates (fun p : g.Input f × g.Book₁ f × g.Book₂ f × g.Passport f =>
      g.backbone f p.1 p.2.1 p.2.2.1 p.2.2.2) (f.hop * c.S ^ 10000000))
    (pocketG : Gates (fun p : g.Input f × g.Book₁ f × g.Passport f =>
      g.pockets f p.1 p.2.1 p.2.2) (f.hop * c.S ^ 10000000))
    (check1 : Gates (g.Valid₁ f) (f.hop * c.S ^ 10000000))
    (check2 : Gates (fun p : g.Book₁ f × g.Book₂ f => g.Valid₂ f p.1 p.2)
      (f.hop * c.S ^ 10000000))
    (face1 : ∀ v i, Gates (fun p : g.Input f × (Slot f → g.Pocket f) ×
        g.Charts f (book₁ f) × g.Rolls f => g.face₁ f v p.1 p.2.1 p.2.2.1 p.2.2.2 i)
        (f.w * c.S ^ 10000000))
    (face2 : ∀ v i, Gates (fun p : g.Input f × g.Charts f (book₁ f) ×
        g.Charts f (book₂ f) × g.Rolls f × g.Rolls f =>
        g.face₂ f v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 i)
        (f.w * c.S ^ 10000000))
    (scr : Gates (fun p : g.Book₁ f × g.Book₂ f => g.score f p.1 p.2)
      (f.hop * c.S ^ 1000000))
    (st : ∀ b, Gates (g.stageMap f (b := b)) (f.hop * c.S ^ 10000000))
    (dc : Gates (fun p : Prop × Query f.b f.w × Part f × Part f =>
      dock f p.1 p.2.1 p.2.2.1 p.2.2.2) 8) :
    Gates (g.run f) (boxCost f) := by
  let T := BoxScore f × g.Input f × g.Guess f
  have h := Cost.own T
  have x := h.snd.fst
  have t := h.snd.snd
  have k := t.fst
  have l := t.snd.fst
  have y := t.snd.snd.fst
  have z := t.snd.snd.snd.fst
  have u := t.snd.snd.snd.snd
  have metaKeys := k.pair (l.pair u.fst)
  have q := (x.pair metaKeys).map backG
  have d := composeFree (metaKeys.map histG) (g.keysFree f)
  have ps := (x.pair (k.pair u.fst)).map pocketG
  have auth := (h.fst.pair ((k.pair l).map scr)).map Gates.eq_pin
  have ok₁ := k.map check1
  have ok₂ := (k.pair l).map check2
  have fg₁ := g.faceCircuit f
    (fun p : g.Input f × (Slot f → g.Pocket f) × g.Charts f (book₁ f) × g.Rolls f =>
      fun v i => g.face₁ f v p.1 p.2.1 p.2.2.1 p.2.2.2 i) face1
  have fg₂ := g.faceCircuit f
    (fun p : g.Input f × g.Charts f (book₁ f) × g.Charts f (book₂ f) × g.Rolls f × g.Rolls f =>
      fun v i => g.face₂ f v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 i) face2
  have a := (x.pair (ps.pair (d.snd.fst.pair y))).map fg₁
  have b := (x.pair (d.snd.fst.pair (d.snd.snd.pair (y.pair z)))).map fg₂
  have r := (d.fst.pair (d.snd.fst.pair (y.pair (ok₁.pair (a.pair u.snd.fst))))).map (st (book₁ f))
  have s := (d.fst.pair (d.snd.snd.pair (z.pair (ok₂.pair (b.pair u.snd.snd))))).map (st (book₂ f))
  have sum := (auth.pair (q.pair (r.pair s))).map dc
  refine sum.le ?_
  have hh := Bound.hpos f
  have small := (linearB c f.hop 1000000).lim (n:=10000010) (by decide)
  have big := (linearB c f.hop 10000000).lim (n:=10000010) (by decide)
  have sw := (scoreSpace f).lim (n:=10000010) (by decide)
  have num := ((Bound.num c (x:=8) (by decide)).bump hh).lim (n:=10000010) (by decide)
  have pay : 100 * (f.hop * c.S ^ 10000010) ≤ boxCost f := by
    have hsub := ((Bound.num c (x:=100) (by decide)).left (linearB c f.hop 10000010)).toS (by decide)
    exact hsub.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 8 ≠ 0) _))
  exact le_trans (by omega) pay

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
end
end

/- SPDX-License-Identifier: Apache-2.0
The final box construction follows openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/HeckeWeil/Flats/Speed/Box.lean.
This version passes the actual component circuit bounds to the assembly lemma.
The color pairing used internally is supplied by the verified Radix theorem. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open scoped Classical
open RadixWire

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16000 in
private theorem boxAt {c : Scale} (g : Data c) : Boxed c := by
  refine ⟨g.layout, fun f => ⟨?_⟩⟩
  letI : Ready (g.Guess f) := g.readyGuess f
  have gc : Gates (g.run f) (boxCost f) :=
    g.assemble f (g.hist_gates f) (g.backbone_gates f) (g.pockets_gates f)
      (g.valid₁_gates f) (g.valid₂_gates f) (g.face₁_gates f) (g.face₂_gates f)
      (g.score_gates f) (fun b => g.stage_gates f (b := b) (g.moves_gates f) (g.relay_gates f))
      (Data.dock_gates f)
  exact {
    coeff := g.coeff f
    total := g.total f
    balance := g.balance f
    price := g.price f
    bank := { α := g.Guess f }
    small := g.small f
    run := g.run f
    gates := gc
    spec := g.spec f
    visited := g.visited f
  }

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box

open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box

theorem Conjectures.Bsd.ShaAvP443FlatsIndstepV1.BoxResult : (Conjectures.Bsd.ShaFlatsIndstepV1.SpeedBoxProp) := by
  intro _ stamps frames
  constructor
  intro k hk fail
  have h := data_large frames (k := k) (by omega) fail
  unfold Scale.Large at h ⊢
  refine h.mono fun _ h₁ => h₁.mono fun _ h₂ => h₂.mono fun _ h₃ => h₃.mono fun _ h₄ => ?_
  intro c ek em e₀ er ed
  obtain ⟨g⟩ := h₄ c ek em e₀ er ed
  exact boxAt g

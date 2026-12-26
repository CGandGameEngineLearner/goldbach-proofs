import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Sparse
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Orders

/- Adapted from openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Courier.lean.
   Ported to the Goldbach interfaces with direct circuits and explicit estimates. -/

/-!
# Masked bit transport

Per slot, pack live bits into chunks. Calls required:
live bit mass / hop plus an additive constant. We specialize
to our link families.
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp RadixWire Radix
open scoped Classical

namespace Data
open Mail

variable {c : Scale} (g : Data c) (f : Focus c)

abbrev Bit := g.Track × Fin (spool f)

abbrev Packet := (g.Bit f → Prop) × (g.Bit f → Bool)

abbrev Bundle := Slot f → g.Packet f

def Agree (x y : g.Packet f) : Prop := ∀ i, x.1 i → x.2 i = y.2 i

def masked (x : g.Packet f) (i) := if x.1 i then x.2 i else false

def activeBundle (X : g.Bundle f) (p : Address f) :=
  active (pop (X p.2).1) f.w p.1

/-- Each side moves selected bits to the front and splits the result into chunks.
The batch index gives the position of a chunk within a slot. -/
def chunks (x : g.Packet f) : Batch c → Bits f.w :=
  let packed := pack x.1 (fun i => g.masked f x i)
  fun j b =>
    if h : (finProdFinEquiv (j, b)).val < Nat.card (g.Bit f) then
      packed ⟨_, h⟩
    else false

lemma courier_bits : Nat.card (g.Bit f) ≤ count c * f.w := by
  rw [Bit, Nat.card_prod, Nat.card_fin, Base.Track, Nat.card_prod, Base.Rung, Nat.card_fin]
  have a := g.P_m.trans g.P_upper
  have b := g.P_site.trans g.P_upper
  have hr : 0 < c.r0 := by rw [c.r0_eq]; positivity
  calc
    _ ≤ c.r0 * c.r0 * (f.w * c.r0 ^ shield 1000) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)
    _ = c.r0 ^ (2 + shield 1000) * f.w := by rw [pow_add,pow_two]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr (by rw [shield_eq,shield_eq]; decide))

lemma courier_card : Nat.card (g.Bit f) ≤ f.w * c.S :=
  (g.courier_bits f).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (mail_count c))

lemma courier_log : Nat.clog 2 (Nat.card (g.Bit f)) ≤ c.S ^ 3 := by
  have hS := mail_large c
  have h1 : f.w ≤ spool f + 1 := by
    have hp : 0 < c.r0 := by rw [c.r0_eq]; positivity
    exact (Nat.le_mul_of_pos_right _ (pow_pos hp _)).trans (Nat.le_succ _)
  have h2 := Nat.le_pow_clog (by decide : 1 < 2) (spool f + 1)
  apply Nat.clog_le_of_le_pow
  refine (g.courier_card f).trans ?_
  refine (Nat.mul_le_mul (h1.trans (h2.trans (Scale.expLe (spool_log f))))
    (show c.S ≤ 2 ^ c.S from Nat.lt_two_pow_self.le)).trans ?_
  rw [← pow_add]
  apply Scale.expLe
  have h3 := Nat.le_self_pow (by decide : 2 ≠ 0) c.S
  have h4 := Nat.mul_le_mul_left (c.S ^ 2) (by omega : 2 ≤ c.S)
  rw [pow_succ c.S 2]
  omega

lemma chunks_gates :
    Gates (g.chunks f) (f.w * c.S ^ shield 10000) := by
  let X := g.Packet f
  have own := Cost.own X
  have S := mail_large c
  have pos : 0 < c.S := by omega
  have mask : Cost (.own X) (g.masked f) (f.w * c.S ^ 2) := by
    have h : Cost (.own X) (g.masked f) (Nat.card (g.Bit f) * 4) := by
      apply Cost.piConst
      intro i
      exact ((own.fst.eval i).itePin (own.snd.eval i) (Cost.const _ false)).le
        (by rw [width_bool])
    refine h.le ?_
    rw [pow_two, ← mul_assoc]
    exact Nat.mul_le_mul (g.courier_card f) (by omega)
  have cost : compactCost (g.Bit f) Bool ≤ f.w * c.S ^ 6 := by
    refine (mail_compact c (mail_wp f) (pow_pos pos 3) (g.courier_card f)
      (width_bool.le.trans (pow_pos pos _)) (g.courier_log f)).trans ?_
    rw [mul_assoc, ← pow_add]
  have last : Gates (fun u : Fin (Nat.card (g.Bit f)) → Bool => fun j : Batch c => fun b : Fin f.w =>
      if h : (finProdFinEquiv (j, b)).val < Nat.card (g.Bit f)
        then u ⟨_,h⟩ else false) 0 := by
    apply Cost.piZero
    intro j
    apply Cost.piZero
    intro b
    by_cases h : (finProdFinEquiv (j,b)).val < Nat.card (g.Bit f)
    · simp only [dite_eq_left h]
      exact (Cost.own _).eval _
    · simp only [dite_eq_right h]
      exact Cost.const _ false
  refine (((own.fst.pair mask).map pack_gates).map last).le ?_
  rw [zero_add,add_zero]
  exact mail_budget le_rfl cost (by rw [shield_eq]; decide) (by rw [shield_eq]; decide)

lemma chunks_off (x : g.Packet f) (j : Batch c) (h : ¬ active (pop x.1) f.w j) :
    g.chunks f x j = fun _ => false := by
  funext b
  simp only [chunks, pack]
  split
  · rw [masked, ite_eq_right]
    rw [compact_symm x.1]
    exact fun lt => h (lt_of_le_of_lt (Nat.le_add_left ..) lt)
  · rfl

lemma chunks_eq (x y : g.Packet f) (h : x.1 = y.1) :
    (∀ j, g.chunks f x j = g.chunks f y j) ↔ g.Agree f x y := by
  rcases x with ⟨m, a⟩
  rcases y with ⟨m', b⟩
  dsimp at h; subst m'
  constructor
  · intro e i p
    let q := compact m i
    have le : Nat.card (g.Bit f) ≤ count c * f.w := g.courier_bits f
    obtain ⟨⟨j, w⟩, lin⟩ := finProdFinEquiv.surjective (q.castLE le)
    have eq := congrFun (e j) w
    simp only [chunks, lin, Fin.val_castLE, dite_eq_left q.isLt, Fin.eta, pack] at eq
    change m i at p
    simpa [masked, q, p] using eq
  · intro e
    have : g.masked f (m, a) = g.masked f (m, b) := by
      funext i
      simp only [masked]
      split
      · exact e _ ‹_›
      · rfl
    simp [chunks, this]

def words (X : g.Bundle f) (p : Address f) := g.chunks f (X p.2) p.1

def courier (tag : Slot f → Slot f) (S R : g.Bundle f) (a : Map f) :=
  sparse f (g.activeBundle f S) tag (g.words f S) (g.words f R) a

lemma courier_gates :
    Gates (fun p : _ × _ × _ × _ => g.courier f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ shield 50000) := by
  have S := mail_large c
  have pos : 0 < c.S := by omega
  have wordsCost : Gates (g.words f) (f.hop * c.S ^ shield 10000) := by
    have ch : Gates (fun x : g.Bundle f => fun i => g.chunks f (x i))
        (Nat.card (Slot f) * (f.w * c.S ^ shield 10000)) := by
      apply Cost.piConst
      intro i
      exact (((Cost.own _).eval i).map (g.chunks_gates f)).le (by rw [zero_add])
    have sw : Gates (fun u : Slot f → Batch c → Bits f.w =>
        fun j : Address f => u j.2 j.1) 0 :=
      Cost.piZero fun i => ((Cost.own _).eval i.2).eval i.1
    refine (ch.map sw).le ?_
    simp only [Slot, Nat.card_fin, Focus.hop,add_zero,mul_assoc]
    exact le_rfl
  have activeCost : Gates (g.activeBundle f) (f.hop * c.S ^ 6) := by
    have h : Gates (g.activeBundle f) (Nat.card (Address f) * (f.w * c.S ^ 3 * c.S ^ 2)) := by
      apply Cost.piConst
      intro i
      exact (((Cost.own (g.Bundle f)).eval i.2).fst.map
        (mail_live c (mail_wp f) (pow_pos pos 3) (g.courier_card f) (g.courier_log f)
          (f.w * i.1.val))).le (by rw [zero_add])
    refine h.le ((Nat.mul_le_mul_right _ (mail_card f)).trans ?_)
    unfold Focus.hop
    ring_nf
    exact le_rfl
  let X := (Slot f → Slot f) × g.Bundle f × g.Bundle f × Map f
  have own := Cost.own X
  have a := own.snd.fst.map activeCost
  have b := own.snd.fst.map wordsCost
  have d := own.snd.snd.fst.map wordsCost
  refine ((a.pair (own.fst.pair (b.pair (d.pair own.snd.snd.snd)))).map (sparse_gates f)).le ?_
  simp only [zero_add,add_zero]
  have hh : shield 10000 < 10001 := by rw [shield_eq]; decide
  have h2 := mail_budget (c := c) (B := f.hop) (m := shield 10000) (n := shield 10000)
    le_rfl le_rfl hh hh
  exact mail_budget (mail_budget le_rfl h2 (l := 20000) (by decide) (by decide))
    le_rfl (by rw [shield_eq]; decide) (by rw [shield_eq,shield_eq]; decide)

lemma pop_bundle (S : g.Bundle f) :
    f.w * pop (g.activeBundle f S) ≤ (∑ i, pop (S i).1) + f.hop := by
  rw [pop_eq, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ i, (pop (S i).1 + f.w) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [activeBundle, pop_eq] using pop_active (count c) (pop (S i).1) f.w
    _ = _ := by simp [Focus.hop, Slot, Finset.sum_add_distrib]

lemma uses_courier (tag) (S R : g.Bundle f) (a) :
    f.hop * uses (g.courier f tag S R a) ≤ 3 * f.hop + ∑ i, pop (S i).1 := by
  have sp := uses_sparse f (g.activeBundle f S) tag (g.words f S) (g.words f R) a
  have pop := g.pop_bundle f S
  unfold courier Focus.hop at *
  linear_combination f.w * sp + pop

variable (tag : Perm f) (S R : g.Bundle f)

def guide : Map f := destination f (g.activeBundle f S) tag

/-- Transport agrees on live bits; packing-address witness is forced.
Masks agree by assumption; tag maps receiving slot to sending slot. -/
lemma pass_courier (masks : ∀ i, (S (tag i)).1 = (R i).1) (a) :
    Pass (g.courier f tag S R a) ↔
      a = g.guide f tag S ∧ ∀ i, g.Agree f (S (tag i)) (R i) := by
  rw [courier, pass_sparse]
  · apply and_congr Iff.rfl
    rw [Prod.forall, forall_comm]
    apply forall_congr'
    intro i
    exact g.chunks_eq f _ _ (masks i)
  · rintro ⟨j, i⟩ h
    change g.chunks f (S (tag i)) j = g.chunks f (R i) j
    rw [g.chunks_off f (S (tag i)) j h, g.chunks_off]
    rw [← masks]
    exact h

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

end

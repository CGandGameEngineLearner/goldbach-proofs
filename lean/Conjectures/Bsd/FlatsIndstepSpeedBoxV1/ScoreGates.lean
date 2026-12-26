import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Bill
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Aggregate

/- Circuit construction for the score of a pair of books. Adapted from
   openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Bill.lean. -/

noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Stamp RadixWire Scale Assemble
open scoped Classical
variable {c : Scale} (g : Data c) (f : Focus c)

private lemma w_bits : f.w = 2 ^ (f.bits + c.S * 104) := by
  rw [f.w_eq, f.binary, c.s_eq, shield_eq, ← pow_mul, ← pow_add]

lemma hop_bits : f.hop = 2 ^ (f.d + (f.bits + c.S * 104)) := by
  rw [Focus.hop, f.b_eq, w_bits, ← pow_add]

private lemma score_small : 2 * boxScore f < 2 ^ f.w := by
  have hd := f.d_top
  rw [f.binary, c.h_pow] at hd
  have hu := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd
  have hw : 2 * f.d ≤ f.w := by
    rw [f.w_eq, mul_comm]
    have hs : 2 ≤ c.s := by
      rw [c.s_eq]
      exact Scale.expLe (by have := c.bit_bound; omega : 1 ≤ c.S)
    exact Nat.mul_le_mul_left _ (hs.trans (Nat.le_self_pow (by rw [shield_eq]; decide) _))
  have := c.s_strong
  have := f.d_low
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  rw [boxScore, hop_bits, c.s_eq, ← pow_add, mul_comm, ← pow_succ]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

private lemma ratio_bound : 4 * c.S ^ 1002 ≤ c.s := by
  rw [c.s_eq, c.S_eq, ← pow_mul, show 4 = (2:ℕ)^2 by decide, ← pow_add]
  have he := c.levels.s
  rw [c.S_eq] at he
  have := c.levels.ds
  have := c.levels.r
  have := c.levels.r0
  have := c.levels.m
  exact Scale.expLe (by omega)

private lemma num_tracks : Nat.card g.Track ≤ c.S ^ 2 := by
  have h := g.P_upper.trans (r0_S c)
  rw [Base.Track, Nat.card_prod, Base.Rung, Nat.card_fin, pow_two]
  exact Nat.mul_le_mul (g.P_m.trans h) (g.P_site.trans h)

private lemma score_fee :
    (1 + (f.b + f.b)) * (16 * f.w) +
      (2 * (f.b * (2 * Nat.card g.Track)) * (16 * f.w) + 16 * f.w +
        2 * (2 * (f.b * (16 * f.w)))) ≤ f.hop * c.S ^ shield 100000 := by
  have hb : 1 ≤ f.b := by rw [f.b_eq]; exact Nat.one_le_two_pow
  have hs : 1024 ≤ c.S := g.P_min.trans (g.P_upper.trans (r0_S c))
  have hs2 : 1 ≤ c.S ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (f.b + (f.b + f.b)) * (16 * f.w) +
      (2 * (f.b * (2 * c.S ^ 2)) * (16 * f.w) + 16 * (f.b * f.w) +
        2 * (2 * (f.b * (16 * f.w)))) := by
          have := g.num_tracks
          have hf := Nat.le_mul_of_pos_left f.w hb
          gcongr
    _ = f.hop * (128 + 64 * c.S ^ 2) := by unfold Focus.hop; ring
    _ ≤ f.hop * (c.S * c.S ^ 2) := by
      apply Nat.mul_le_mul_left
      exact le_trans (by omega : _ ≤ 1024 * c.S ^ 2) (Nat.mul_le_mul_right _ hs)
    _ ≤ _ := by
      rw [← pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by rw [shield_eq]; decide))

private lemma traffic_limit (K : g.Book₁ f) (H : g.Book₂ f) :
    g.transport f K H ≤ boxScore f := by
  have flow_le (t : Bool) : g.flow f K H t ≤ f.b * (2 * (c.r0 ^ 2 * spool f)) := by
    unfold flow
    refine (Finset.sum_le_sum (g := fun _ => 2 * (c.r0 ^ 2 * spool f))
      (fun i _ => by
        rw [two_mul]
        exact Nat.add_le_add (g.traffic_le f (K i) t) (g.traffic_le f (H i) t))).trans ?_
    simp [Slot]
  rw [transport, Fintype.sum_bool]
  refine (Nat.add_le_add (flow_le true) (flow_le false)).trans ?_
  calc
    _ = f.hop * (4 * c.r0 ^ 1002) := by
      rw [spool, shield_eq, Focus.hop, show (1002 : ℕ) = 2 + 1000 by decide, pow_add]
      ring
    _ ≤ boxScore f := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left (r0_S c) _)).trans (ratio_bound (c := c)))

private abbrev Both := g.Book₁ f × g.Book₂ f

private lemma entry₁ (i : Slot f) :
    Cost (.own (g.Both f)) (fun p => keyEquiv g.Edge (spool f) (book₁ f) (p.1 i)) 0 :=
  (Cost.own (g.Both f)).fst.eval i

private lemma entry₂ (i : Slot f) :
    Cost (.own (g.Both f)) (fun p => keyEquiv g.Edge (spool f) (book₂ f) (p.2 i)) 0 :=
  (Cost.own (g.Both f)).snd.eval i

private def encTerms (p : g.Both f) : Unit ⊕ Slot f ⊕ Slot f → ℕ :=
  Sum.elim (fun _ => boxScore f - (f.b * book₁ f + f.b * book₂ f))
    (Sum.elim (fun j => (Signed.equiv (book₁ f) (p.1 j).exponent).val)
      (fun j => (Signed.equiv (book₂ f) (p.2 j).exponent).val))

private lemma signed_form {m : ℕ} (a : Signed m) :
    ((Signed.equiv m a).val : ℤ) = a.val + m := by
  have := a.bound
  simp only [Signed.equiv, Equiv.coe_fn_mk]
  omega

private lemma encTerms_sum (p : g.Both f) :
    ∑ i, g.encTerms f p i =
      (Signed.equiv (boxScore f) (g.score f p.1 p.2).exp).val := by
  apply Nat.cast_injective (R := ℤ)
  rw [signed_form, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [encTerms, Sum.elim_inl, Sum.elim_inr, Nat.cast_add, Nat.cast_sum, signed_form,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Slot, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (books_le f), Nat.cast_mul, score, exponent]
  ring

private lemma exp_gates :
    Cost (.own (g.Both f)) (fun p => (g.score f p.1 p.2).exp)
      ((1 + (f.b + f.b)) * (16 * f.w)) := by
  have h : Cost (.own (g.Both f))
      (fun p => Signed.equiv (boxScore f) (g.score f p.1 p.2).exp)
      (Nat.card (Unit ⊕ Slot f ⊕ Slot f) * (16 * f.w)) := by
    apply sumFinFree (g.encTerms f) _ (g.encTerms_sum f) (score_small f)
    rintro (_ | (i | i))
    · exact Cost.const _ _
    · have h₁ : Cost (.own (g.Both f)) (fun p => Signed.equiv (book₁ f) (p.1 i).exponent) 0 :=
        (g.entry₁ f i).snd.fst
      exact h₁.map (RadixWire.Gates.fin_val _)
    · have h₂ : Cost (.own (g.Both f)) (fun p => Signed.equiv (book₂ f) (p.2 i).exponent) 0 :=
        (g.entry₂ f i).snd.fst
      exact h₂.map (RadixWire.Gates.fin_val _)
  rw [show Nat.card (Unit ⊕ Slot f ⊕ Slot f) = 1 + (f.b + f.b) by simp [Slot]] at h
  exact h

private lemma log_gates :
    Cost (.own (g.Both f)) (fun p => (g.score f p.1 p.2).log)
      (2 * (2 * (f.b * (16 * f.w)))) := by
  rw [show (2 : ℕ) = Nat.card Bool by simp, ← show Nat.card (Slot f) = f.b by simp [Slot]]
  apply Cost.piConst
  intro i
  apply Cost.piConst
  intro j
  apply sumFinFree (fun p k => g.meter f (p.1 k) (p.2 k) i j) _ (fun _ => rfl)
    (by have := score_small f; omega : boxScore f < 2 ^ f.w)
  intro k
  cases i <;> cases j
  · exact (g.entry₁ f k).snd.snd.fst.map (RadixWire.Gates.fin_val _)
  · exact (g.entry₁ f k).snd.snd.snd.map (RadixWire.Gates.fin_val _)
  · exact (g.entry₂ f k).snd.snd.fst.map (RadixWire.Gates.fin_val _)
  · exact (g.entry₂ f k).snd.snd.snd.map (RadixWire.Gates.fin_val _)

private abbrev Lanes := Bool × Slot f × Bool × g.Track

private def laneVal (p : g.Both f) (i : g.Lanes f) : ℕ :=
  if i.2.2.1 then ((p.1 i.2.1).width (g.link i.1 i.2.2.2)).val
    else ((p.2 i.2.1).width (g.link i.1 i.2.2.2)).val

private lemma laneVal_sum (p : g.Both f) :
    ∑ i, g.laneVal f p i = g.transport f p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private lemma traffic_gates :
    Cost (.own (g.Both f)) (fun p => g.transport f p.1 p.2)
      (2 * (f.b * (2 * Nat.card g.Track)) * (16 * f.w)) := by
  let D := Deck.own (g.Both f)
  have heach : ∀ i : g.Lanes f, Cost D (fun p => g.laneVal f p i) 0 := by
    rintro ⟨t,i,side,a⟩
    cases side
    · exact ((g.entry₂ f i).fst.eval (g.link t a)).map (RadixWire.Gates.fin_val _)
    · exact ((g.entry₁ f i).fst.eval (g.link t a)).map (RadixWire.Gates.fin_val _)
  have hsum := RadixWire.Cost.sumBound (D := D) Finset.univ f.w (f := g.laneVal f)
    (ks := fun _ => 0) (fun i _ => heach i)
    (fun p => (g.laneVal_sum f p).le.trans_lt ((g.traffic_limit f p.1 p.2).trans_lt
      (by have := score_small f; omega)))
  have card : Nat.card (g.Lanes f) = 2 * (f.b * (2 * Nat.card g.Track)) := by
    rw [Lanes, Nat.card_prod, Nat.card_prod, Nat.card_prod, Slot, Nat.card_fin,
      show Nat.card Bool = 2 by simp]
  rw [Finset.sum_const_zero, zero_add, Finset.card_univ, ← Nat.card_eq_fintype_card, card] at hsum
  exact hsum.congr (g.laneVal_sum f)

private lemma room_gates :
    Cost (.own (g.Both f)) (fun p => (g.score f p.1 p.2).room)
      (2 * (f.b * (2 * Nat.card g.Track)) * (16 * f.w) + 16 * f.w) := by
  let D := Deck.own (g.Both f)
  let total := fun p : g.Both f => g.transport f p.1 p.2
  have hsmall (p : g.Both f) : total p < 2 ^ f.w :=
    (g.traffic_limit f p.1 p.2).trans_lt (by have := score_small f; omega)
  have hq : Cost D (fun p => total p / f.hop)
      (2 * (f.b * (2 * Nat.card g.Track)) * (16 * f.w)) := by
    rw [hop_bits]
    exact ((g.traffic_gates f).map
      (RadixWire.Gates.divTwo (f.d + (f.bits + c.S * 104)))).le (Nat.le_refl _)
  have lt32 : 32 < 2 ^ f.w := by
    have := c.s_strong
    have := c.levels.t
    have := c.levels.j
    have := c.levels.p
    have := c.bit_bound
    have := f.d_low
    have : f.d ≤ f.w := by rw [f.w_eq]; exact Nat.le_mul_of_pos_right _ (pow_pos c.s_pos _)
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 5 < f.w)
  have h := RadixWire.Cost.addN (x := fun _ => 32) (y := fun p => total p / f.hop)
    f.w (fun _ => lt32)
    (fun p => (Nat.div_le_self _ _).trans_lt (hsmall p)) (Cost.const D 32) hq
  rw [zero_add] at h
  exact RadixWire.Cost.fin (n := slots c + 1) (x := fun p : g.Both f => 32 + total p / f.hop)
    (fun p => Nat.lt_succ_of_le (g.room_le f p.1 p.2)) h

lemma score_gates :
    Gates (fun p : _ × _ => g.score f p.1 p.2)
      (f.hop * c.S ^ shield 100000) :=
  ((g.exp_gates f).pair ((g.room_gates f).pair (g.log_gates f))).le (g.score_fee f)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

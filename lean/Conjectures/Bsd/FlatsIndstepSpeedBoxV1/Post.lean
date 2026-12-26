import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Letters

/- Adapted from openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Post.lean
   Reuses the verified pairing circuit and proves the gate budget directly. -/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp RadixWire Radix Scale
open scoped Classical

namespace Mail

def count (c : Scale) := c.r0 ^ shield 20000
abbrev Batch (c : Scale) := Fin (count c)

variable {c : Scale} (f : Focus c)

abbrev Address := Batch c × Slot f
abbrev Map := Address f → Address f
abbrev Words := Address f → Bits f.w

/-- The witness map `a` sends a receiving chunk to its desired sending chunk.
Gather them by sender batch. Within each batch emit a reversed Tag
call: tag from the gathered sender address, checking the gathered receive
words against the send words. -/
def post (a : Map f) (S R : Words f) (live : Batch c → Prop) :
    Batch c → Query f.b f.w :=
  let slots := gatherColor Prod.fst (fun p => (a p).1) (fun p => (a p).2)
  let words := gatherColor Prod.fst (fun p => (a p).1) R
  fun j =>
    if live j then
      some ⟨fun i => slots (j, i), fun i => words (j, i), fun i => S (j, i)⟩
    else none

lemma count_le (c : Scale) : count c ≤ c.S := by
  rw [count, c.r0_eq, shield_eq, ← pow_mul, c.S_eq]
  apply expLe
  have a := c.levels.r
  have b := c.levels.ds
  omega

lemma w_lower : c.S ≤ f.w := by
  calc
    c.S ≤ c.s := by rw [c.s_eq]; exact Nat.lt_two_pow_self.le
    _ ≤ f.d := f.d_low
    _ ≤ f.w := by
      rw [f.w_eq]
      exact Nat.le_mul_of_pos_right _ (pow_pos c.s_pos _)

lemma width_slot : width (Slot f) ≤ f.w := by
  change width (Fin f.b) ≤ f.w
  rw [width_fin, f.b_eq, Nat.clog_pow _ _ (by decide : 1 < 2), f.w_eq]
  exact Nat.le_mul_of_pos_right _ (pow_pos c.s_pos _)

lemma width_batch : width (Batch c) ≤ f.w := by
  change width (Fin (count c)) ≤ f.w
  rw [width_fin]
  exact Nat.clog_le_of_le_pow (((count_le c).trans (w_lower f)).trans Nat.lt_two_pow_self.le)

lemma hop_pos : 0 < f.hop := by
  have hb : 0 < f.b := by rw [f.b_eq]; positivity
  have hw : 0 < f.w := lt_of_lt_of_le (by have := c.bit_bound; omega : 0 < c.S) (w_lower f)
  exact Nat.mul_pos hb hw

lemma width_query : width (Query f.b f.w) ≤ 4 * f.hop := by
  change width (Option (Call f.b f.w)) ≤ 4 * f.hop
  rw [widthOption, width_call, Focus.hop]
  have h := width_slot f
  change width (Fin f.b) ≤ f.w at h
  rw [width_fin] at h
  have hm := Nat.mul_le_mul_left f.b h
  have hp := hop_pos f
  rw [Focus.hop] at hp
  omega

lemma width_address : width (Address f) ≤ 2 * f.w := by
  change width (Batch c × Slot f) ≤ 2 * f.w
  rw [width_prod]
  have a := width_batch f
  have b := width_slot f
  omega

lemma pair_bound (α : Type) [Bus α] (h : width α ≤ f.w) :
    pairCost (Address f) (Batch c) α ≤ 10 * f.hop * c.S ^ 18 := by
  have scale := c.bit_bound
  have hc := count_le c
  have hw := w_lower f
  have hb : 0 < f.b := by rw [f.b_eq]; positivity
  have q : 2 ^ shield 1000000 ≤ c.S := by
    rw [c.S_eq]
    apply expLe
    rw [shield_eq]
    obtain ⟨_, a, b, r, d, _⟩ := c.levels
    omega
  have u : 1 + Nat.card (Batch c) ≤ c.S ^ 2 := by
    rw [Batch, Nat.card_fin, pow_two]
    exact (show 1 + count c ≤ 2 * c.S by omega).trans (Nat.mul_le_mul_right _ scale)
  have v : 1 + Nat.card (Address f) ≤ 2 * c.S * f.b := by
    rw [Address, Slot, Batch, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_assoc]
    have h₀ : 0 < c.S * f.b := Nat.mul_pos (by omega) hb
    have h₁ := Nat.mul_le_mul_right f.b hc
    omega
  have z : 1 + width (Batch c) + width α + Nat.clog 2 (Nat.card (Address f)) ≤ 5 * f.w := by
    have e := (Nat.clog_le_of_le_pow (Bus.card (Address f))).trans (width_address f)
    have b := width_batch f
    omega
  unfold pairCost
  calc
    _ ≤ c.S * (c.S ^ 2) ^ 8 * (2 * c.S * f.b) * (5 * f.w) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q (Nat.pow_le_pow_left u _)) v) z
    _ = 10 * f.hop * c.S ^ 18 := by unfold Focus.hop; ring

lemma post_budget :
    pairCost (Address f) (Batch c) (Slot f) +
    pairCost (Address f) (Batch c) (Bits f.w) +
    Nat.card (Batch c) * (4 * width (Query f.b f.w)) ≤ f.hop * c.S ^ shield 10000 := by
  have a := pair_bound f (Slot f) (width_slot f)
  have b := pair_bound f (Bits f.w) (width_bits _).le
  have sa := c.bit_bound
  have hp : 0 < c.S := by omega
  have u : Nat.card (Batch c) ≤ c.S ^ 18 := by
    rw [Batch, Nat.card_fin]
    exact (count_le c).trans (Nat.le_self_pow (by decide) _)
  have v := Nat.mul_le_mul u (Nat.mul_le_mul_left 4 (width_query f))
  calc
    _ ≤ 10 * f.hop * c.S ^ 18 + 10 * f.hop * c.S ^ 18 +
      c.S ^ 18 * (4 * (4 * f.hop)) := Nat.add_le_add (Nat.add_le_add a b) v
    _ = f.hop * (36 * c.S ^ 18) := by ring
    _ ≤ f.hop * (c.S ^ 6 * c.S ^ 18) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (le_trans (show 36 ≤ 2 ^ 6 by decide) (Nat.pow_le_pow_left sa 6)))
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by rw [shield_eq]; decide))

lemma post_gates :
    Gates (fun p : _ × _ × _ × _ => post f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ shield 10000) := by
  let A := Map f × Words f × Words f × (Batch c → Prop)
  let D := Deck.own A
  let a (p : A) := gatherColor Prod.fst (fun i => (p.1 i).1) (fun i => (p.1 i).2)
  let b (p : A) := gatherColor Prod.fst (fun i => (p.1 i).1) p.2.2.1
  have z := Cost.own A
  have src : Cost D (fun _ => (Prod.fst : Address f → Batch c)) 0 := Cost.const _ _
  have dst : Cost D (fun p : A => fun i => (p.1 i).1) 0 :=
    Cost.piZero fun i => (z.fst.eval i).fst
  have tgt : Cost D (fun p : A => fun i => (p.1 i).2) 0 :=
    Cost.piZero fun i => (z.fst.eval i).snd
  have ha : Cost D a (pairCost (Address f) (Batch c) (Slot f)) := by
    simpa only [zero_add] using! (src.pair (dst.pair tgt)).map gatherColor_gates
  have hb : Cost D b (pairCost (Address f) (Batch c) (Bits f.w)) := by
    simpa only [zero_add] using! (src.pair (dst.pair z.snd.snd.fst)).map gatherColor_gates
  apply Cost.le _ (post_budget f)
  apply ha.bind₂ hb
  apply Cost.piConst
  intro j
  let D' := (D.add a).add b
  have u : Cost D' (fun p : A => fun i => a p (j, i)) 0 :=
    Cost.piZero fun i => ((Cost.last D a).weaken b).eval (j,i)
  have v : Cost D' (fun p : A => fun i => b p (j, i)) 0 :=
    Cost.piZero fun i => (Cost.last (D.add a) b).eval (j,i)
  have w : Cost D' (fun p : A => fun i => p.2.1 (j, i)) 0 :=
    Cost.piZero fun i => ((z.snd.fst.weaken a).weaken b).eval (j,i)
  have q : Cost D' (fun p : A => Call.mk (fun i => a p (j,i))
      (fun i => b p (j,i)) (fun i => p.2.1 (j,i))) 0 := u.pair (v.pair w)
  have hj : Cost D' (fun p : A => p.2.2.2 j) 0 :=
    ((z.snd.snd.snd.weaken a).weaken b).eval j
  simpa only [zero_add] using! hj.itePin q.someFree (Cost.const D' none)

lemma uses_post (a : Map f) (S R : Words f) (live : Batch c → Prop) :
    uses (post f a S R live) = pop live := by
  simp [uses, post]

lemma pass_post (a : Equiv.Perm (Address f)) (S R : Words f) (live : Batch c → Prop)
    (off : ∀ p, ¬ live (a p).1 → S (a p) = R p) :
    Pass (post f a S R live) ↔ ∀ p, S (a p) = R p := by
  let u := matchColor Prod.fst (fun p => (a p).1)
  let tag (j) (i) := (a (u (j, i))).2
  have fst p : (a (u p)).1 = p.1 := by
    apply matchColor_eq Prod.fst (fun p => (a p).1) _ p
    intro z
    exact (Nat.card_congr (a.subtypeEquiv (fun _ => Iff.rfl))).symm
  have eq (j i) : a (u (j, i)) = (j, tag j i) := Prod.ext (fst _) rfl
  have bij j : Function.Bijective (tag j) := by
    rw [Finite.injective_iff_bijective.symm]
    intro i k e
    have : (j, i) = (j, k) := u.injective (a.injective (by rw [eq, eq, e]))
    exact congrArg Prod.snd this
  rw [Pass, ← u.forall_congr_right, Prod.forall]
  refine forall_congr' fun j => ?_
  simp only [post]
  split
  · rw [good_some]
    change Function.Bijective (tag j) ∧
      (∀ i, S (j, tag j i) = R (u (j, i))) ↔ _
    simp only [bij, eq, true_and]
  · exact iff_of_true good_none (fun i => off _ (by rw [fst]; exact ‹¬ live j›))

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Mail

end

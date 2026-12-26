import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.ShaAvP443FlatsIndstepV1.BoxBase
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.BusRules

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
lean/OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/
Letters, Post, Sparse, Courier, Rotation, Control, Faces and Machine.
Adaptation to the fixed interfaces, explicit width bounds and gate counts.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open scoped Classical
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix
open Conjectures.Bsd.ShaFlatsIndstepV1.RadixWire
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

variable {n w : ℕ} {I J : Type}

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def Good (q : Query n w) : Prop := (called q).Valid
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
@[simp] lemma good_none : Good (n := n) (w := w) none := Call.valid_idle n w
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
@[simp] lemma good_some (q : Call n w) : Good (some q) ↔ q.Valid := Iff.rfl

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def Pass (q : I → Query n w) := ∀ i, Good (q i)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def uses (q : I → Query n w) := pop (fun i => (q i).isSome)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma uses_eq [Fintype I] (q : I → Query n w) :
    uses q = ∑ i, if (q i).isSome then 1 else 0 := by
  simp only [uses, pop_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma weight_eq [Fintype I] (z : SignType) (q : I → Query n w) :
    weight (z, q) = (z : ℚ) * check (Pass q) := by
  rw [weight, Pass, ← check_prod, cast_sign_prod]
  simp [check_cast, valid, Call.eval, Good]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def concat (q : I → Query n w) (r : J → Query n w) :
    I ⊕ J → Query n w := weld (fun _ => _) q r

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma pass_concat (q : I → Query n w) (r : J → Query n w) :
    Pass (concat q r) ↔ Pass q ∧ Pass r :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,
    by
      rintro ⟨a, b⟩ (i | j)
      · exact a i
      · exact b j⟩

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma uses_concat [Finite I] [Finite J] (q : I → Query n w) (r : J → Query n w) :
    uses (concat q r) = uses q + uses r := by
  cases nonempty_fintype I
  cases nonempty_fintype J
  rw [uses_eq, Fintype.sum_sum_type, uses_eq, uses_eq]
  rfl

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma pass_unit (q : Query n w) : Pass (fun _ : Unit => q) ↔ Good q :=
  ⟨fun h => h (), fun h _ => h⟩

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma uses_unit (q : Call n w) : uses (fun _ : Unit => some q) = 1 := by simp [uses_eq]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma pass_pi (q : I → J → Query n w) :
    Pass (fun p : I × J => q p.1 p.2) ↔ ∀ i, Pass (q i) :=
  ⟨fun h i j => h (i, j), fun h p => h p.1 p.2⟩

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma uses_pi [Fintype I] [Finite J] (q : I → J → Query n w) :
    uses (fun p : I × J => q p.1 p.2) = ∑ i, uses (q i) := by
  cases nonempty_fintype J
  simp only [uses_eq, Fintype.sum_prod_type]

variable {α : Type} [Bus α] [Finite (Bus.Pin α)]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def enc (h : width α ≤ w) (a : α) : Bits w := fun i =>
  if hi : i.val < width α then Bus.send a ((Finite.equivFin (Bus.Pin α)).symm ⟨i.val, hi⟩)
  else false

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma enc_injective (h : width α ≤ w) : Function.Injective (enc h) := by
  intro x y e
  apply Bus.inj
  funext i
  have q := congrFun e ((Finite.equivFin (Bus.Pin α) i).castLE h)
  have hp : ((Finite.equivFin (Bus.Pin α) i).castLE h).val < width α :=
    (Finite.equivFin (Bus.Pin α) i).isLt
  simp only [enc, dite_eq_left hp] at q
  change Bus.send x ((Finite.equivFin (Bus.Pin α)).symm (Finite.equivFin (Bus.Pin α) i)) =
    Bus.send y ((Finite.equivFin (Bus.Pin α)).symm (Finite.equivFin (Bus.Pin α) i)) at q
  simpa only [Equiv.symm_apply_apply] using q

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def letter (h : width α ≤ w) (tag : Fin n → Fin n) (x y : Fin n → α) :
    Query n w :=
  some ⟨tag, fun i => enc h (x i), fun i => enc h (y i)⟩

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma good_letter (h : width α ≤ w) (tag : Fin n → Fin n) (x y : Fin n → α) :
    Good (letter h tag x y) ↔ Function.Bijective tag ∧ ∀ i, y (tag i) = x i := by
  simp only [letter, good_some, Call.Valid, (enc_injective h).eq_iff]

section Extend
variable [Finite I] {p : ℕ}

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def widen (q : I → Query n w) (j : Fin p) : Query n w :=
  if h : j.val < Nat.card I then q ((Finite.equivFin I).symm ⟨j.val, h⟩) else none

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma pass_widen (q : I → Query n w) (h : Nat.card I ≤ p) :
    Pass (widen (p := p) q) ↔ Pass q := by
  constructor
  · intro g i
    simpa [widen] using g ((Finite.equivFin I i).castLE h)
  · intro g i
    unfold widen
    split
    · exact g _
    · exact good_none

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma uses_widen (q : I → Query n w) (h : Nat.card I ≤ p) :
    uses (widen (p := p) q) = uses q := by
  cases nonempty_fintype I
  rw [uses_eq, uses_eq]
  symm
  apply Fintype.sum_of_injective (fun i => (Finite.equivFin I i).castLE h)
    (Fin.castLE_injective h |>.comp (Finite.equivFin I).injective)
  · intro j out
    have : ¬ j.val < Nat.card I := by
      intro e
      exact out ⟨(Finite.equivFin I).symm ⟨j.val, e⟩, by simp⟩
    rw [widen, dite_eq_right this]
    simp
  · intro i
    have : ((Finite.equivFin I i).castLE h).val < Nat.card I := (Finite.equivFin I i).isLt
    rw [widen, dite_eq_left this]
    simp

end Extend

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

namespace Mail

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def count (c : Scale) := c.r0 ^ shield 20000
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Batch (c : Scale) := Fin (count c)

variable {c : Scale} (f : Focus c)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Address := Batch c × Slot f
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Map := Address f → Address f
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Words := Address f → Bits f.w

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def post (a : Map f) (S R : Words f) (live : Batch c → Prop) :
    Batch c → Query f.b f.w :=
  let slots := gatherColor Prod.fst (fun p => (a p).1) (fun p => (a p).2)
  let words := gatherColor Prod.fst (fun p => (a p).1) R
  fun j =>
    if live j then
      some ⟨fun i => slots (j, i), fun i => words (j, i), fun i => S (j, i)⟩
    else none

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma uses_post (a : Map f) (S R : Words f) (live : Batch c → Prop) :
    uses (post f a S R live) = pop live := by
  simp [uses, post]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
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

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

namespace Mail

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def active {k : ℕ} (m w : ℕ) (j : Fin k) := w * j.val < m

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma pop_active (k m w : ℕ) :
    w * pop (active (k := k) m w) ≤ m + w := by
  rcases w.eq_zero_or_pos with rfl | wp
  · simp
  have f (j : Fin k) (h : active m w j) : j.val < m / w + 1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le wp).mpr (by rw [mul_comm]; exact h.le))
  have le : pop (active (k := k) m w) ≤ m / w + 1 := by
    nth_rw 1 [← Nat.card_fin (m / w + 1)]
    refine Nat.card_le_card_of_injective (fun j => ⟨_, f j.val j.property⟩) ?_
    exact fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val (m / w + 1)) e))
  apply (Nat.mul_le_mul_left w le).trans
  rw [mul_add, mul_one]
  gcongr
  exact Nat.mul_div_le ..

variable {c : Scale} (f : Focus c)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def linear : Address f ≃ Fin (Nat.card (Address f)) :=
  finProdFinEquiv.trans (finCongr (by simp [Address, Batch, Slot]))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma countEst (c : Scale) : Bound c 1 20000 (count c) := by
  rw [count, shield_eq]
  exact (Bound.r0 c).pow 20000

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma address_width : Bound c f.d 20001 (width (Address f)) := by
  change Bound c f.d 20001 (width (Fin (count c) × Fin f.b))
  rw [width_prod, width_fin, width_fin]
  exact ((countEst c).bits.bump (Bound.dpos f)).add (Bound.of_le c (Bound.db f))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma letter_width : width (Batch c → Address f) ≤ f.w := by
  rw [width_fun, show Nat.card (Batch c) = count c from Nat.card_fin _]
  exact Bound.word f ((countEst c).left (address_width f)) (by decide)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Index (c : Scale) := Unit ⊕ Batch c

variable (want : Address f → Prop)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def target := unpack want (linear f).symm

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def route : Equiv.Perm (Address f) :=
  (compact want).trans (linear f).symm

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def prepared (S : Words f) : Words f :=
  let chunks := pack want S
  fun p => chunks (linear f p)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def sparse (tag : Slot f → Slot f) (S R : Words f) (a : Map f) :
    Index c → Query f.b f.w :=
  let goals := target f want
  let q := letter (letter_width f) tag (fun i j => a (j, i)) (fun i j => goals (j, i))
  let m := pop want
  concat (fun _ => q) (post f a (prepared f want S) R (active m f.b))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma uses_sparse (tag : Slot f → Slot f) (S R : Words f) (a : Map f) :
    f.b * uses (sparse f want tag S R a) ≤ 2 * f.b + pop want := by
  simp only [sparse, letter, uses_concat, uses_unit, uses_post]
  rw [mul_add, mul_one]
  have := pop_active (count c) (pop want) f.b
  omega

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma prep_eq (S : Words f) (p) :
    prepared f want S (route f want p) = S p :=
  congrArg S ((route f want).symm_apply_apply p)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma packed (p) (h : want p) :
    active (pop want) f.b (route f want p).1 := by
  have le : (linear f (route f want p)).val < pop want := by
    simpa [route] using (compact_lt want p).mpr h
  exact lt_of_le_of_lt (Nat.le_add_left ..) le

variable (tag : Perm f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def back : Equiv.Perm (Address f) :=
  Equiv.prodCongr (Equiv.refl _) tag

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def destination : Equiv.Perm (Address f) :=
  (back f tag).trans (route f want)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma pass_sparse (S R : Words f) (a : Map f)
    (off : ∀ p, ¬want (back f tag p) → S (back f tag p) = R p) :
    Pass (sparse f want tag S R a) ↔
      a = destination f want tag ∧ ∀ p, S (back f tag p) = R p := by
  simp only [sparse, pass_concat, pass_unit, good_letter, tag.bijective, true_and]
  have auth : (∀ i, (fun j => target f want (j, tag i)) = (fun j => a (j, i))) ↔
      a = destination f want tag :=
    ⟨fun h => funext (fun p => (congrFun (h p.2) p.1).symm), by rintro rfl; exact fun _ => rfl⟩
  rw [auth]
  apply and_congr_right
  rintro rfl
  rw [pass_post]
  · simp only [destination, Equiv.trans_apply, prep_eq]
  · intro p dead
    rw [destination, Equiv.trans_apply, prep_eq]
    apply off
    exact fun hp => dead (packed f want _ hp)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Mail

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

namespace Data
open Mail

variable {c : Scale} (g : Data c) (f : Focus c)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Bit := g.Track × Fin (spool f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Packet := (g.Bit f → Prop) × (g.Bit f → Bool)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Bundle := Slot f → g.Packet f

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def Agree (x y : g.Packet f) : Prop := ∀ i, x.1 i → x.2 i = y.2 i

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def masked (x : g.Packet f) (i) := if x.1 i then x.2 i else false

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def activeBundle (X : g.Bundle f) (p : Address f) :=
  active (pop (X p.2).1) f.w p.1

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def chunks (x : g.Packet f) : Batch c → Bits f.w :=
  let packed := pack x.1 (fun i => g.masked f x i)
  fun j b =>
    if h : (finProdFinEquiv (j, b)).val < Nat.card (g.Bit f) then
      packed ⟨_, h⟩
    else false

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma chunks_off (x : g.Packet f) (j : Batch c) (h : ¬ active (pop x.1) f.w j) :
    g.chunks f x j = fun _ => false := by
  funext b
  simp only [chunks, pack]
  split
  · rw [masked, ite_eq_right]
    rw [compact_symm x.1]
    exact fun lt => h (lt_of_le_of_lt (Nat.le_add_left ..) lt)
  · rfl

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma bitSize : Nat.card (g.Bit f) ≤ count c * f.w := by
  have h := g.track_card
  rw [← Nat.card_eq_fintype_card] at h
  rw [Bit,Nat.card_prod,Nat.card_fin,spool,count,shield_eq,shield_eq,mul_comm f.w,←mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_right _ h).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (g.P_pos.trans_le g.P_upper) (by decide)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma chunks_eq (x y : g.Packet f) (h : x.1 = y.1) :
    (∀ j, g.chunks f x j = g.chunks f y j) ↔ g.Agree f x y := by
  rcases x with ⟨m, a⟩
  rcases y with ⟨m', b⟩
  dsimp at h; subst m'
  constructor
  · intro e i p
    let q := compact m i
    have le : Nat.card (g.Bit f) ≤ count c * f.w := g.bitSize f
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

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def words (X : g.Bundle f) (p : Address f) := g.chunks f (X p.2) p.1

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def courier (tag : Slot f → Slot f) (S R : g.Bundle f) (a : Map f) :=
  sparse f (g.activeBundle f S) tag (g.words f S) (g.words f R) a

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma pop_bundle (S : g.Bundle f) :
    f.w * pop (g.activeBundle f S) ≤ (∑ i, pop (S i).1) + f.hop := by
  rw [pop_eq, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ i, (pop (S i).1 + f.w) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [activeBundle, pop_eq] using pop_active (count c) (pop (S i).1) f.w
    _ = _ := by simp [Focus.hop, Slot, Finset.sum_add_distrib]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma uses_courier (tag) (S R : g.Bundle f) (a) :
    f.hop * uses (g.courier f tag S R a) ≤ 3 * f.hop + ∑ i, pop (S i).1 := by
  have sp := uses_sparse f (g.activeBundle f S) tag (g.words f S) (g.words f R) a
  have pop := g.pop_bundle f S
  unfold courier Focus.hop at *
  linear_combination f.w * sp + pop

variable (tag : Perm f) (S R : g.Bundle f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def guide : Map f := destination f (g.activeBundle f S) tag

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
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

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

open Mail

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c) (σ : Perm f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def place (j : g.Row) : Perm f := σ ^ j.val

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def paint : Equiv.Perm (g.Rolls f) where
  toFun Y s a t := Y ((g.place f σ (g.ends a t).1).symm s) a t
  invFun y i a t := y (g.place f σ (g.ends a t).1 i) a t
  left_inv _ := by simp
  right_inv _ := by simp

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma paint_at (Y : g.Rolls f) (i : Slot f) (a : g.Edge) (t) (j : g.Row)
    (e : (g.ends a t).1 = j) :
    (g.paint f σ Y) (g.place f σ j i) a t = Y i a t := by
  simp [paint, e]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Charts (b : ℕ) := g.Row → g.Keys f b

variable {b : ℕ}

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def chart (K : g.Keys f b) : g.Charts f b :=
  fun j s => K ((g.place f σ j).symm s)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma chart_place (K : g.Keys f b) (j : g.Row) (i) :
    g.chart f σ K j (g.place f σ j i) = K i := by simp [chart]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def movesOK (C : g.Charts f b) (y : g.Rolls f) :=
  ∀ (a : g.Move) (s : Slot f), Tied (C a.1 s) (y s) (g.move a)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma moves_frames (K : g.Keys f b) (Y : g.Rolls f) :
    g.movesOK f (g.chart f σ K) (g.paint f σ Y) = g.Frames f K Y := by
  apply propext
  rw [Frames, forall_comm]
  refine forall_congr' fun a => ?_
  rw [← (g.place f σ a.1).forall_congr_right]
  refine forall_congr' fun i => ?_
  simp only [chart_place, Tied]
  simp only [fun t => g.paint_at f σ Y i (g.move a) t a.1 rfl]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def packets (t side : Bool) (C : g.Charts f b) (y : g.Rolls f) :
    g.Bundle f :=
  fun s =>
    (fun p => p.2.val < ((C (g.shift t p.1.1 side) s).width (g.link t p.1)).val,
     fun p => y s (g.link t p.1) side p.2)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def jump (t : Bool) : g.Row := bif t then Fin.last _ else g.level g.first true

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def returnTag (t : Bool) := (g.place f σ (g.jump t)).symm

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma step_return (t) (j : g.Rung) (i) :
    g.returnTag f σ t (g.place f σ (g.shift t j true) i) =
      g.place f σ (g.shift t j false) i := by
  unfold returnTag place
  have : (g.shift t j true).val = (g.jump t).val + (g.shift t j false).val := by
    cases t <;> simp [Base.shift, jump, Base.level, Base.first, add_comm]
  rw [this, pow_add, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]

section Packet
variable (t : Bool) (K : g.Keys f b) (Y : g.Rolls f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def anchored (side : Bool) :=
  g.packets f t side (g.chart f σ K) (g.paint f σ Y)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma mask (a : g.Track) (w) (side : Bool) (i) :
    (g.anchored f σ t K Y side (g.place f σ (g.shift t a.1 side) i)).1 (a, w) =
      (w.val < ((K i).width (g.link t a)).val) := by
  simp [anchored, packets, chart_place]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma data_at (a : g.Track) (w) (side : Bool) (i) :
    (g.anchored f σ t K Y side (g.place f σ (g.shift t a.1 side) i)).2 (a, w) =
      Y i (g.link t a) side w :=
  congrFun (g.paint_at f σ Y i (g.link t a) side _ rfl) w

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma masks_align (s) :
    (g.anchored f σ t K Y false (g.returnTag f σ t s)).1 =
    (g.anchored f σ t K Y true s).1 := by
  funext ⟨a, w⟩
  obtain ⟨i, rfl⟩ := (g.place f σ (g.shift t a.1 true)).surjective s
  rw [step_return, mask, mask]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma shipment :
    (∀ s, g.Agree f (g.anchored f σ t K Y false (g.returnTag f σ t s))
          (g.anchored f σ t K Y true s)) ↔ g.Links f K Y t := by
  unfold Agree Links
  conv => lhs; intro s; rw [Prod.forall]
  conv => lhs; rw [forall_comm]
  conv => rhs; rw [forall_comm]
  refine forall_congr' fun a => ?_
  rw [← (g.place f σ (g.shift t a.1 true)).forall_congr_right]
  simp only [step_return, mask, data_at]
  rfl

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma mask_mass (side : Bool) :
    ∑ s, pop (g.anchored f σ t K Y side s).1 = ∑ i, g.traffic (K i) t := by
  simp only [pop_eq, traffic, Fintype.sum_prod_type (α₁ := g.Track)]
  conv => lhs; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (g.place f σ (g.shift t a.1 side))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mask]
  have p := pop_fin _ _ (Nat.le_of_lt_succ ((K i).width (g.link t a)).isLt)
  rw [pop_eq] at p
  apply Eq.trans _ p
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

end Packet

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev LinkTags := Bool → Slot f → Slot f
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Receipts := Bool → Map f
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Relay (c : Scale) := Bool × Mail.Index c

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def tags : LinkTags f := fun t => g.returnTag f σ t

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def relay (u : LinkTags f) (C : g.Charts f b) (y : g.Rolls f) (r : Receipts f) :
    Relay c → Query f.b f.w :=
  fun p => g.courier f (u p.1) (g.packets f p.1 false C y) (g.packets f p.1 true C y) (r p.1) p.2

variable (K : g.Keys f b) (Y : g.Rolls f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def receipts : Receipts f :=
  fun t => g.guide f (g.returnTag f σ t) (g.anchored f σ t K Y false)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma pass_relay (r : Receipts f) :
    Pass (g.relay f (g.tags f σ) (g.chart f σ K) (g.paint f σ Y) r) ↔
    r = g.receipts f σ K Y ∧ ∀ t, g.Links f K Y t := by
  apply (pass_pi (fun t => g.courier f (g.returnTag f σ t)
    (g.anchored f σ t K Y false) (g.anchored f σ t K Y true) (r t))).trans
  rw [funext_iff, ← forall_and]
  refine forall_congr' fun t => ?_
  rw [pass_courier _ _ _ _ _ (g.masks_align _ _ _ _ _), shipment]
  rfl

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma uses_relay (r : Receipts f) :
    f.hop * uses (g.relay f (g.tags f σ) (g.chart f σ K) (g.paint f σ Y) r)
      ≤ 6 * f.hop + ∑ t, ∑ i, g.traffic (K i) t := by
  change f.hop * uses (fun p : Relay c => g.courier f (g.returnTag f σ p.1)
      (g.anchored f σ p.1 K Y false) (g.anchored f σ p.1 K Y true) (r p.1) p.2) ≤ _
  rw [uses_pi (fun t => g.courier f (g.returnTag f σ t)
    (g.anchored f σ t K Y false) (g.anchored f σ t K Y true) (r t)), Finset.mul_sum]
  apply (Finset.sum_le_sum fun t _ => g.uses_courier ..).trans
  simp only [mask_mass, Finset.sum_add_distrib]
  simp; omega

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

namespace Data
variable {c : Scale} (g : Data c) (f : Focus c)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Info := Slot f × g.K₁ f × g.K₂ f

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Passport := Slot f → g.Rung → g.Info f

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Hist := Slot f → g.Row → g.Info f

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma info_width : Bound c f.d 20 (width (g.Info f)) := by
  have hd := Bound.of_le c (Bound.db f)
  have a : Bound c f.d 9 (width (g.K₁ f)) :=
    ((Bound.unit c f.d).right ((Bound.r0 c).pow 9)).of (g.bKeyWidth f c.r (r_le_S c))
  have b : Bound c f.d 9 (width (g.K₂ f)) :=
    ((Bound.unit c f.d).right ((Bound.r0 c).pow 9)).of (g.bKeyWidth f c.S le_rfl)
  change Bound c f.d 20 (width (Fin f.b × g.K₁ f × g.K₂ f))
  rw [width_prod, width_prod, width_fin]
  exact hd.add (a.add b)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma message_width : width (g.Rung → g.Info f) ≤ f.w := by
  rw [width_fun, Base.Rung, Nat.card_fin]
  have hm := (Bound.r0 c).of (g.P_m.trans g.P_upper)
  exact Bound.word f (hm.left (g.info_width f)) (by decide)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def reported (r : g.Passport f) (s : Slot f) :=
  g.color f (r s g.first).2.1

variable (x : g.Input f) (K : g.Book₁ f) (H : g.Book₂ f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def drift {α : Type}
    (r : g.Passport f) (y : Slot f → α) :=
  scatterColor (g.reported f r) (fun i => g.color f (K i)) y

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def pockets (r : g.Passport f) :=
  g.drift f K r (fun i => g.pocket f x true i)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def hist (r : g.Passport f) : g.Hist f :=
  let del := g.drift f K r r
  fun i j =>
    if h : j.val = 0 then (i, K i, H i)
    else del i ⟨j.val - 1, by omega⟩

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def backbone (r : g.Passport f) : Query f.b f.w :=
  let h := g.hist f K H r
  letter (g.message_width f) x.1.dst (fun i j => h i j.castSucc) r

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma hist_zero (r : g.Passport f) (s) : g.hist f K H r s 0 = (s, K s, H s) := by
  simp [hist]

variable (π : Perm f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma drift_step {α : Type} {r : g.Passport f}
    (reported : g.reported f r = g.received f π K)
    (y : Slot f → α) (i) :
    g.drift f K r y ((g.step f π K) i) = y (π i) := by
  simp [drift, reported, step, scatterColor]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma hist_step {r : g.Passport f}
    (reported : g.reported f r = g.received f π K)
    (i) (j : g.Rung) :
    g.hist f K H r ((g.step f π K) i) j.succ = r (π i) j := by
  simp [hist, g.drift_step f K π reported]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def record : g.Hist f :=
  fun s j =>
    let i := (g.place f (g.step f π K) j).symm s
    (i, K i, H i)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma record_zero (s) : g.record f K H π s 0 = (s, K s, H s) := by
  unfold record place
  rw [Fin.val_zero, pow_zero]
  rfl

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma record_step (s) (j : g.Rung) :
    g.record f K H π ((g.step f π K) s) j.succ = g.record f K H π s j.castSucc := by
  have eq : (g.place f (g.step f π K) j.succ).symm ((g.step f π K) s) =
      (g.place f (g.step f π K) j.castSucc).symm s := by
    apply (g.place f (g.step f π K) j.succ).injective
    rw [Equiv.apply_symm_apply,
      show g.place f (g.step f π K) j.succ = (g.step f π K) * g.place f (g.step f π K) j.castSucc from pow_succ' ..,
      Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  unfold record
  rw [eq]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def passport : g.Passport f :=
  fun s j => g.record f K H π (π.symm s) j.castSucc

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma truthful : g.reported f (g.passport f K H π) = g.received f π K := by
  funext s
  unfold reported passport
  rw [show g.first.castSucc = 0 from rfl, record_zero]
  rfl

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma history :
    g.hist f K H (g.passport f K H π) = g.record f K H π := by
  funext s j
  cases j using Fin.cases with
  | zero => rw [hist_zero, record_zero]
  | succ j =>
      obtain ⟨s, rfl⟩ := ((g.step f π K)).surjective s
      rw [hist_step _ _ _ _ _ (g.truthful f K H π), record_step]
      simp [passport]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma backbone_iff (m : g.Matches f x π) (r) :
    Good (g.backbone f x K H r) ↔ r = g.passport f K H π := by
  simp only [backbone, good_letter, show x.1.dst = _ from m, π.bijective, true_and]
  constructor
  · intro ok
    have truth : g.reported f r = g.received f π K := by
      funext i
      obtain ⟨i, rfl⟩ := π.surjective i
      rw [reported, ok, received, Equiv.symm_apply_apply]
      dsimp only
      rw [show g.first.castSucc = 0 from rfl, hist_zero]
    have hist_ok (i) (j : g.Row) : g.hist f K H r i j = g.record f K H π i j := by
      induction j using Fin.induction generalizing i with
      | zero => rw [hist_zero, record_zero]
      | succ j ih =>
        obtain ⟨i, rfl⟩ := ((g.step f π K)).surjective i
        rw [hist_step _ _ _ _ _ truth, record_step, ok]
        exact ih i
    funext i j
    obtain ⟨i, rfl⟩ := π.surjective i
    simp [ok, hist_ok, passport]
  · rintro rfl
    rw [history]
    intro i; funext j
    simp [passport]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def firstKey (u : g.Hist f) : g.Charts f (book₁ f) :=
  fun j i => (u i j).2.1

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def secondKey (u : g.Hist f) : g.Charts f (book₂ f) :=
  fun j i => (u i j).2.2

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def addr (u : g.Hist f) : LinkTags f :=
  fun t i => (u i (g.jump t)).1

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma firstKey_record :
    g.firstKey f (g.record f K H π) = g.chart f (g.step f π K) K := rfl
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma secondKey_record :
    g.secondKey f (g.record f K H π) = g.chart f (g.step f π K) H := rfl
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma addr_record :
    g.addr f (g.record f K H π) = g.tags f (g.step f π K) := rfl

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma pockets_at (i : Slot f) :
    g.pockets f x K (g.passport f K H π) ((g.step f π K) i) =
      g.pocket f x true (π i) :=
  g.drift_step f K π (g.truthful f K H π) _ _

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def pinsHere₁ (x : g.Input f) (p : Slot f → g.Pocket f) (s : Slot f) :=
  g.pack₁ f (fun t => if t then p s else g.pocket f x false s)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def face₁ (v : g.Vertex) (x : g.Input f) (p : Slot f → g.Pocket f)
    (k : g.Charts f (book₁ f)) (y : g.Rolls f) (s : Slot f) : SignType :=
  signet g.market (g.order₁ f) (g.stamp₁ f) v (k v.1 s) (g.pinsHere₁ f x p s) (y s)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def pinsHere₂ (C : g.Color) (x : g.Input f)
    (k : g.Charts f (book₁ f)) (y : g.Rolls f) (s : Slot f) :
    Pins (g.order₂ f C).width :=
  weld (fun a => Bool → Bits ((g.order₂ f C).width a))
    (fun a t w => g.frag f (k (g.level g.first t) s) a.1 a.2 (y s (g.bridge a.1) t) w.val)
    (fun a => g.cat₂ f x s a.1 a.2)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def face₂ (v : g.Vertex) (x : g.Input f)
    (k : g.Charts f (book₁ f)) (h : g.Charts f (book₂ f))
    (y z : g.Rolls f) (s : Slot f) : SignType :=
  let signs (C : g.Color) :=
    signet g.market (g.order₂ f C) (g.stamp₂ f C) v (h v.1 s)
      (g.pinsHere₂ f C x k y s) (z s)
  signs (g.color f (k v.1 s))

variable (v : g.Vertex) (x : g.Input f) (π : Perm f)
variable (K : g.Book₁ f) (H : g.Book₂ f) (Y Z : g.Rolls f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private lemma pocket_here (i : Slot f) (t : Bool) :
    let s := g.place f (g.step f π K) (g.level g.first t) i
    (if t then (g.pockets f x K (g.passport f K H π)) s else g.pocket f x false s) =
      g.pocket f x t (bif t then π i else i) := by
  cases t
  · simp [place, Base.level, Base.first]
  · simp [place, Base.level, Base.first, pockets_at]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private lemma pins₁_here (i) (a : Demand₁ c.k) (t : Bool) :
    g.pinsHere₁ f x (g.pockets f x K (g.passport f K H π)) (g.place f (g.step f π K) ((g.order₁ f).edge a t).1 i) a t =
    g.pins₁ f x π i a t := by
  cases a with
  | inl u => exact congrArg Prod.fst (pocket_here g f x π K H i t)
  | inr a =>
    exact congrArg (fun z : g.Pocket f => z.2 a.2 t) (pocket_here g f x π K H i a.1)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma face₁_place (i) :
    g.face₁ f v x (g.pockets f x K (g.passport f K H π)) (g.chart f (g.step f π K) K) (g.paint f (g.step f π K) Y) (g.place f (g.step f π K) v.1 i) =
      signet g.market (g.order₁ f) (g.stamp₁ f) v (K i) (g.pins₁ f x π i) (Y i) := by
  rw [face₁, chart_place]
  apply signet_local
  · rintro a t rfl; exact pins₁_here ..
  · rintro a t rfl; exact g.paint_at _ _ _ _ _ _ _ rfl

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private lemma pins₂_here (i) (a : g.Demand₂) (t : Bool) :
    g.pinsHere₂ f (g.color f (K i)) x (g.chart f (g.step f π K) K) (g.paint f (g.step f π K) Y)
        (g.place f (g.step f π K) ((g.order₂ f (g.color f (K i))).edge a t).1 i) a t =
      g.pins₂ f x π K Y i a t := by
  rcases a with ⟨a, j⟩ | ⟨j, a⟩
  · let s := ((g.step f π K) ^ j.val) i
    have place_eq : g.place f (g.step f π K) (g.level j t) i = g.place f (g.step f π K) (g.level g.first t) s := by
      have e : (g.level j t).val = (g.level g.first t).val + j.val := by
        cases t <;> simp [Base.level, Base.first, add_comm]
      unfold place
      rw [e, pow_add]
      rfl
    funext w
    change g.frag f
        (g.chart f (g.step f π K) K (g.level g.first t) (g.place f (g.step f π K) (g.level j t) i))
        a j
        (g.paint f (g.step f π K) Y (g.place f (g.step f π K) (g.level j t) i) (g.bridge a) t) w.val =
      g.frag f (K s) a j (Y s (g.bridge a) t) w.val
    rw [place_eq, chart_place, g.paint_at f (g.step f π K) Y s _ _ (g.level g.first t) rfl]
  · rfl

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma face₂_place (i) :
    g.face₂ f v x (g.chart f (g.step f π K) K) (g.chart f (g.step f π K) H) (g.paint f (g.step f π K) Y)
      (g.paint f (g.step f π K) Z) (g.place f (g.step f π K) v.1 i) =
    signet g.market (g.order₂ f (g.color f (K i))) (g.stamp₂ f (g.color f (K i))) v (H i)
      (g.pins₂ f x π K Y i) (Z i) := by
  simp only [face₂]
  rw [chart_place, chart_place]
  apply signet_local
  · rintro a t rfl; exact pins₂_here ..
  · rintro a t rfl; exact g.paint_at _ _ _ _ _ _ _ rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Part := Finish f.b f.w (Relay c)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev End := Finish f.b f.w (Fin (slots c))

section Stage
variable {b : ℕ}

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def stage (u : LinkTags f) (k : g.Charts f b)
    (y : g.Rolls f) (legal : Prop)
    (face : g.Vertex → Slot f → SignType) (r : Receipts f) : Part f :=
  (check legal * (∏ v, ∏ s, face v s) * check (g.movesOK f k y),
   g.relay f u k y r)

variable (σ : Perm f) (K : g.Keys f b) (Y : g.Rolls f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma stage_weight {D : Type} (l : g.Layer f D b) (z : l.Assign)
    (face : g.Vertex → Slot f → SignType)
    (h : ∀ v i, face v (g.place f σ v.1 i) =
      signet g.market (l.r i) (l.F i) v (K i) (z i) (Y i))
    (r : Receipts f) :
    weight (g.stage f (g.tags f σ) (g.chart f σ K) (g.paint f σ Y)
        (l.Legal K) face r) =
      if r = g.receipts f σ K Y then (l.panel z K Y : ℚ) else 0 := by
  have all_v (v : g.Vertex) : (∏ s, face v s) = _ :=
    (Equiv.prod_comp (g.place f σ v.1) (face v)).symm.trans
      (Finset.prod_congr rfl (fun i _ => h v i))
  rw [stage, weight_eq, g.pass_relay, g.moves_frames]
  simp only [all_v]
  by_cases e : r = g.receipts f σ K Y
  · rw [ite_eq_left e, and_iff_right e, Layer.panel, ← SignType.coe_mul]
  · simp [check, e]

end Stage

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def dock (auth : Prop) (q : Query f.b f.w)
    (o i : Part f) : End f :=
  (check auth * (o.1 * i.1),
   widen (concat (fun _ : Unit => q) (concat o.2 i.2)))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma slotRoom (c : Scale) :
    Nat.card (Unit ⊕ (Relay c ⊕ Relay c)) ≤ slots c := by
  simp only [Relay, Mail.Index, Mail.Batch, Nat.card_sum, Nat.card_prod, Nat.card_fin,
    show Nat.card Unit = 1 by simp, show Nat.card Bool = 2 by simp, slots, Mail.count, shield_eq]
  have h : 2 ≤ c.r0 := by
    rw [c.r0_eq]
    apply le_trans (show 2 ≤ 2 ^ 1 by decide)
    apply Scale.expLe
    obtain ⟨_,a,b,_⟩ := c.levels
    omega
  have b : 1 ≤ c.r0 ^ 20000 := Nat.one_le_pow _ _ (by omega)
  have e : 16 * c.r0 ^ 20000 ≤ c.r0 ^ 100000 := by
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 4)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  omega

section Dock

variable (auth : Prop) (q : Query f.b f.w) (o i : Part f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma dock_weight :
    weight (dock f auth q o i) =
      if auth ∧ Good q then weight o * weight i else 0 := by
  rcases o with ⟨s, a⟩
  rcases i with ⟨t, b⟩
  rw [dock, weight_eq, pass_widen _ (slotRoom c), pass_concat, pass_unit, pass_concat,
    ← check_pair, ← check_pair, weight_eq, weight_eq]
  simp only [SignType.coe_mul]
  by_cases h : auth <;> by_cases j : Good q <;> simp [h, j, check]
  ring

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma dock_visits (call : Call f.b f.w) :
    visits (dock f auth (some call) o i) = 1 + (uses o.2 + uses i.2) := by
  change uses _ = _
  dsimp only [dock]
  rw [uses_widen _ (slotRoom c), uses_concat, uses_unit, uses_concat]

end Dock

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Witness := g.Passport f × Receipts f × Receipts f

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev Guess :=
  g.Book₁ f × g.Book₂ f × g.Rolls f × g.Rolls f × g.Witness f

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def drive (s : BoxScore f) (x : g.Input f) (K : g.Book₁ f) (H : g.Book₂ f)
    (y z : g.Rolls f) (w : g.Witness f) : End f :=
  let q := g.backbone f x K H w.1
  let d := g.hist f K H w.1
  let k := g.firstKey f d
  let h := g.secondKey f d
  let u := g.addr f d
  let ps := g.pockets f x K w.1
  let o := g.stage f u k y (g.Valid₁ f K)
    (fun v i => g.face₁ f v x ps k y i) w.2.1
  let i := g.stage f u h z (g.Valid₂ f K H)
    (fun v j => g.face₂ f v x k h y z j) w.2.2
  dock f (s = g.score f K H) q o i

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def run : BoxScore f × g.Input f × g.Guess f → End f :=
  fun p =>
    let t := p.2.2
    g.drive f p.1 p.2.1 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

variable (s : BoxScore f) (x : g.Input f) (π : Perm f)
variable (K : g.Book₁ f) (H : g.Book₂ f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma authorize (y z) (w : g.Witness f)
    (nz : weight (g.drive f s x K H y z w) ≠ 0) :
    s = g.score f K H ∧ Good (g.backbone f x K H w.1) := by
  simp only [drive, dock_weight] at nz
  exact (ite_ne_right_iff.mp nz).1

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma authorized_perm (r) (ok : Good (g.backbone f x K H r)) :
    Function.Bijective x.1.dst := by
  simp only [backbone, good_letter] at ok
  exact ok.1

variable (Y Z : g.Rolls f)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
def ticket : g.Witness f :=
  ((g.passport f K H π), g.receipts f (g.step f π K) K Y, g.receipts f (g.step f π K) H Z)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma accepted (m : g.Matches f x π) (r t : Receipts f) :
    weight (g.drive f (g.score f K H) x K H (g.paint f (g.step f π K) Y) (g.paint f (g.step f π K) Z) ((g.passport f K H π), r, t)) =
    if r = g.receipts f (g.step f π K) K Y ∧ t = g.receipts f (g.step f π K) H Z
    then (g.ink f x π K H Y Z : ℚ)
    else 0 := by
  simp only [drive, dock_weight, g.backbone_iff _ _ _ _ _ m,
    history, addr_record, firstKey_record, secondKey_record, and_self, ↓reduceIte]
  rw [show g.Valid₁ f K = (g.outer f).Legal K from rfl,
      show g.Valid₂ f K H = (g.inner f K).Legal H from rfl,
      stage_weight g f (g.step f π K) K Y _ (g.pins₁ f x π),
      stage_weight g f (g.step f π K) H Z _ (g.pins₂ f x π K Y)]
  · simp [ink, ite_mul, mul_ite, ← ite_and, and_comm]
  · exact fun v i => g.face₂_place f v x π K H Y Z i
  · exact fun v i => g.face₁_place f v x π K H Y i

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma machine_weight (m : g.Matches f x π) (w : g.Witness f) :
    weight ((g.drive f s x K H (g.paint f (g.step f π K) Y) (g.paint f (g.step f π K) Z)) w) =
    if s = g.score f K H ∧ w = g.ticket f π K H Y Z then
      (g.ink f x π K H Y Z : ℚ) else 0 := by
  rcases w with ⟨p, r, t⟩
  simp only [ticket, Prod.mk.injEq, ← and_assoc]
  by_cases h : s = g.score f K H ∧ p = (g.passport f K H π)
  · rcases h with ⟨rfl, rfl⟩
    simpa using g.accepted f x π K H Y Z m r t
  · simp only [h, false_and, ↓reduceIte]
    by_contra nz
    obtain ⟨e, ok⟩ := g.authorize _ _ _ _ _ _ _ _ nz
    exact h ⟨e, (g.backbone_iff _ _ _ _ _ m _).mp ok⟩

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma machine_visits (r t) :
    visits ((g.drive f s x K H (g.paint f (g.step f π K) Y) (g.paint f (g.step f π K) Z)) ((g.passport f K H π), r, t)) ≤ (g.score f K H).room.val := by
  simp only [drive, history, firstKey_record, secondKey_record, addr_record, backbone,
    letter, dock_visits, stage]
  have u₁ := g.uses_relay f (g.step f π K) K Y r
  have u₂ := g.uses_relay f (g.step f π K) H Z t
  have eq : g.transport f K H =
      (∑ t, ∑ i, g.traffic (K i) t) + (∑ t, ∑ i, g.traffic (H i) t) := by
    simp only [transport, flow, Finset.sum_add_distrib]
  have pos : 0 < f.hop := Bound.hpos f
  change _ ≤ 32 + g.transport f K H / f.hop
  rw [← Nat.mul_add_div pos]
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [mul_comm, mul_add, mul_one, mul_add, eq]
  omega

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma trace_sum (m : g.Matches f x π) :
    ∑ y, ∑ z, ∑ w, weight (g.drive f s x K H y z w) =
      if s = g.score f K H then g.raw f x π K H else 0 := by
  rw [← Equiv.sum_comp (g.paint f (g.step f π K))]
  conv =>
    lhs; arg 2; intro
    rw [← Equiv.sum_comp (g.paint f (g.step f π K))]
  simp only [g.machine_weight _ _ _ _ _ _ _ _ m]
  split
  · simp [*, raw]
  · simp [*]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma spec :
    g.coeff f s x = ∑ u : g.Guess f, weight (g.run f (s, x, u)) := by
  by_cases h : Function.Bijective x.1.dst
  · obtain ⟨j, m⟩ := g.has_perm f x h
    rw [g.coeff_matches _ _ _ m, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fintype.sum_prod_type (α₁ := g.Rolls f), run,
      g.trace_sum f s x j k b m]
  · rw [g.coeff_bad _ _ h]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨k, b, y, z, w⟩ -
    by_contra nz
    exact h (g.authorized_perm _ _ _ _ _ (g.authorize f s x k b y z w nz).2)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma visited (u : g.Guess f) (nz : weight (g.run f (s, x, u)) ≠ 0) :
    visits (g.run f (s, x, u)) ≤ s.room.val := by
  rcases u with ⟨k, b, y, z, p, r, t⟩
  obtain ⟨e, h⟩ := g.authorize f s x k b y z (p, r, t) nz
  obtain ⟨j, m⟩ := g.has_perm f x (g.authorized_perm f x k b p h)
  have eq := (g.backbone_iff _ _ _ _ _ m p).mp h
  subst p s
  obtain ⟨y, rfl⟩ := (g.paint f (g.step f j k)).surjective y
  obtain ⟨z, rfl⟩ := (g.paint f (g.step f j k)).surjective z
  exact g.machine_visits ..

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
end
end

section
/- Direct cost derivations for the variable-width mail layer.
The packet design is adapted from openai/math, Apache-2.0,
25d68c071b4859f800ddbe07a3d51f37830104d2, HeckeWeil/Flats/Speed/Box. -/

noncomputable section
open scoped Classical
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Radix RadixWire
variable {c : Scale} {n w : ℕ} {σ α I J : Type} {D : Deck σ}

lemma enc_free [Bus α] [Finite (Bus.Pin α)] (h : width α ≤ w)
    {x : σ → α} (e : Cost D x 0) : Cost D (fun s => enc h (x s)) 0 := by
  apply Cost.piZero
  intro i
  by_cases hi : i.val < width α
  · simp only [enc, dite_eq_left hi]
    exact e.send_wire.eval _
  · simp only [enc, dite_eq_right hi]
    exact Cost.const _ _

lemma letter_free [Bus α] [Finite (Bus.Pin α)] (h : width α ≤ w)
    {tag : σ → Fin n → Fin n} {x y : σ → Fin n → α}
    (t : Cost D tag 0) (a : Cost D x 0) (b : Cost D y 0) :
    Cost D (fun s => letter h (tag s) (x s) (y s)) 0 :=
  costSome t (Cost.piZero fun i => enc_free h (a.eval i))
    (Cost.piZero fun i => enc_free h (b.eval i))

lemma concat_free {x : σ → I → Query n w} {y : σ → J → Query n w}
    (hx : Cost D x 0) (hy : Cost D y 0) :
    Cost D (fun s => concat (x s) (y s)) 0 := by
  apply Cost.piZero
  rintro (i | j)
  · exact hx.eval i
  · exact hy.eval j

lemma widen_free [Finite I] {p : ℕ} {x : σ → I → Query n w} (hx : Cost D x 0) :
    Cost D (fun s => widen (p := p) (x s)) 0 := by
  apply Cost.piZero
  intro i
  by_cases hi : i.val < Nat.card I
  · simp only [widen, dite_eq_left hi]; exact hx.eval _
  · simp only [widen, dite_eq_right hi]; exact Cost.const _ _

def popFee (I : Type) :=
  4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I)) + 8 * (Nat.clog 2 (Nat.card I) + 1)

lemma hot [Finite I] (j : ℕ) :
    Gates (fun p : I → Prop => j < pop p) (popFee I) := by
  by_cases e : j ≤ Nat.card I
  · exact Gates.lt_pop_const j e
  · have h (p : I → Prop) : ¬j < pop p := fun a => e (a.le.trans (pop_le p))
    simp only [h]
    exact (Cost.const _ _).le (Nat.zero_le _)

lemma popFee_bound {u v m l : ℕ} (a : Bound c u m (Nat.card I)) (hu : 0 < u)
    (b : Bound c v l (Nat.clog 2 (Nat.card I))) (hv : 0 < v) (p : m + 2*l + 5 ≤ 200000) :
    Bound c (u*v) 200000 (popFee I) := by
  have d := (Bound.one c).bump hv
  have x := ((Bound.num c (x := 4096) (by decide)).left a).mul (d.add b)
  have y := ((Bound.num c (x := 8) (by decide)).bump hu).mul (b.add d)
  exact (x.add y).relax (by omega)

namespace Mail
variable (f : Focus c)

lemma batch_bound (c : Scale) : Bound c 1 20000 (Nat.card (Batch c)) := by
  rw [show Nat.card (Batch c) = count c from Nat.card_fin _]
  exact countEst c

lemma slots_bound : Bound c f.b 0 (Nat.card (Slot f)) := by
  rw [show Nat.card (Slot f) = f.b from Nat.card_fin _]
  exact Bound.unit c _

lemma address_size : Bound c f.b 20000 (Nat.card (Address f)) := by
  rw [show Nat.card (Address f) = Nat.card (Batch c) * Nat.card (Slot f) from Nat.card_prod _ _]
  exact (batch_bound c).left (slots_bound f)

lemma address_log : Bound c f.w 20001 (Nat.clog 2 (Nat.card (Address f))) := by
  rw [show Nat.card (Address f) = Nat.card (Batch c) * Nat.card (Slot f) from Nat.card_prod _ _,
     show Nat.card (Slot f) = f.b from Nat.card_fin _]
  exact (((batch_bound c).bits.bump (Bound.wpos f)).add
    (Bound.of_le c ((Bound.db f).trans (Bound.dw f)))).of Bound.clog_product

lemma post_size [Bus α] (e : width α ≤ f.w) :
    Bound c f.hop 300000 (pairCost (Address f) (Batch c) α) := by
  have h : Bound c f.w 20000 (width (Batch c)) := by
    rw [show width (Batch c) = Nat.clog 2 (count c) from width_fin _]
    exact (countEst c).bits.bump (Bound.wpos f)
  exact (Bound.pair f (address_size f) (batch_bound c) h (Bound.of_le c e)
    (address_log f)).relax (by decide)

lemma clump [Bus α] (e : width α ≤ f.w) :
    Bound c f.hop 60000 (compactCost (Address f) α) :=
  (Bound.compact (Bound.bpos f) (Bound.wpos f) (address_size f) (Bound.of_le c e)
    (address_log f)).relax (by decide)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
lemma post_gates :
    Gates (fun p : Map f × Words f × Words f × (Batch c → Prop) =>
      post f p.1 p.2.1 p.2.2.1 p.2.2.2) (f.hop * c.S ^ 1000000) := by
  let T := Map f × Words f × Words f × (Batch c → Prop)
  have h := Cost.own T
  let a := fun p : T => gatherColor Prod.fst (fun q => (p.1 q).1) (fun q => (p.1 q).2)
  let b := fun p : T => gatherColor Prod.fst (fun q => (p.1 q).1) p.2.2.1
  have h₁ : Cost (.own T) a (pairCost (Address f) (Batch c) (Slot f)) := by
    have q := (Cost.const (.own T) (Prod.fst : Address f → Batch c)).pair
      ((pairFst h.fst).pair (pairSnd h.fst))
    exact (q.map gatherColor_gates).le (le_of_eq (zero_add _))
  have h₂ : Cost (.own T) b (pairCost (Address f) (Batch c) (Bits f.w)) := by
    have q := (Cost.const (.own T) (Prod.fst : Address f → Batch c)).pair
      ((pairFst h.fst).pair h.snd.snd.fst)
    exact (q.map gatherColor_gates).le (le_of_eq (zero_add _))
  have pa := post_size f (α := Slot f) ((width_fin _).le.trans ((Bound.db f).trans (Bound.dw f)))
  have pb := post_size f (α := Bits f.w) (width_bits _).le
  have pc := (batch_bound c).left ((Bound.num c (x := 4) (by decide)).left (Bound.query_width f))
  refine Cost.le (Cost.bind₂ h₁ h₂ (Cost.piConst (k := 4*width (Query f.b f.w)) ?_))
    (((pa.add pb).add pc).lim (by decide))
  intro j
  have A := (Cost.last (.own T) a).weaken b
  have B := Cost.last ((Deck.own T).add a) b
  have H := (h.weaken a).weaken b
  have q : Cost (((Deck.own T).add a).add b) (fun s : T =>
      some (Call.mk (fun i => a s (j,i)) (fun i => b s (j,i)) (fun i => s.2.1 (j,i)))) 0 :=
    costSome (Cost.piZero fun i => A.eval (j,i)) (Cost.piZero fun i => B.eval (j,i))
      (Cost.piZero fun i => H.snd.fst.eval (j,i))
  exact (chooseCost (H.snd.snd.snd.eval j) q (Cost.const _ none)).le (le_of_eq (zero_add _))

end Mail
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Radix RadixWire
variable {c : Scale} {n w : ℕ} {I J : Type}

lemma gatesConcat : Gates (fun p : (I → Query n w) × (J → Query n w) =>
    concat p.1 p.2) 0 :=
  concat_free (Cost.own _).fst (Cost.own _).snd

lemma circuitOfCost {X Y : Type} [Bus X] [Bus Y] {v : ℕ} {f : X → Y}
    (h : Cost (Deck.own X) f v) : Gates f v := h

lemma linearB (c : Scale) (u : ℕ) (n : ℕ) : Bound c u n (u * c.S ^ n) := le_rfl

namespace Mail
variable (f : Focus c)

set_option maxHeartbeats 2400000 in
lemma goalGates : Gates (fun p : (Address f → Prop) × (Slot f → Slot f) × Map f =>
    fun _ : Unit => letter (letter_width f) p.2.1 (fun i j => p.2.2 (j,i))
      (fun i j => target f p.1 (j,i)))
    (f.hop * c.S ^ 60000) := by
  let T := (Address f → Prop) × (Slot f → Slot f) × Map f
  have h := Cost.own T
  have goals : Cost (.own T) (fun p => target f p.1) (compactCost (Address f) (Address f)) := by
    have a := (h.fst.pair (Cost.const _ (⇑(linear f).symm))).map unpack_gates
    exact a.le (by omega)
  have ha := clump f (α := Address f) (Bound.word f (address_width f) (by decide))
  refine Cost.le (goals.bind (l := 0) ?_) (by simpa only [add_zero] using ha.out)
  have e := (h.weaken (fun p => target f p.1))
  have tgt := Cost.last (.own T) (fun p => target f p.1)
  apply Cost.piZero
  intro _
  exact letter_free _ e.snd.fst
    (Cost.piZero fun i => Cost.piZero fun j => e.snd.snd.eval (j,i))
    (Cost.piZero fun i => Cost.piZero fun j => tgt.eval (j,i))

lemma packGates :
    Gates (fun p : (Address f → Prop) × Words f => prepared f p.1 p.2)
      (f.hop * c.S ^ 60000) := by
  have free : Gates (fun v : Fin (Nat.card (Address f)) → Bits f.w =>
      fun p => v (linear f p)) 0 :=
    Cost.piZero fun i => (Cost.own _).eval (linear f i)
  exact (pack_gates.comp free).le (by
    simpa only [add_zero] using (clump f (α := Bits f.w) (width_bits _).le).out)

lemma liveGates : Gates (fun p : Address f → Prop =>
    active (k := count c) (pop p) f.b) (f.hop * c.S ^ 250000) := by
  have a := popFee_bound (address_size f) (Bound.bpos f)
    (address_log f) (Bound.wpos f) (by decide)
  refine Cost.le (Cost.piConst (k := popFee (Address f)) ?_)
    (((batch_bound c).left a).lim (by decide))
  intro j
  exact hot (f.b * j.val)

set_option maxHeartbeats 4000000 in
lemma sparse_gates :
    Gates (fun p : (Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f =>
      sparse f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (f.hop * c.S ^ 2000000) := by
  let T := (Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f
  have h := Cost.own T
  have q := (h.fst.pair (h.snd.fst.pair h.snd.snd.snd.snd)).map (goalGates f)
  have z := (h.fst.pair h.snd.snd.fst).map (packGates f)
  have a := h.fst.map (liveGates f)
  have r := (h.snd.snd.snd.snd.pair (z.pair (h.snd.snd.snd.fst.pair a))).map (post_gates f)
  have u := composeFree (q.pair r) gatesConcat
  have m := linearB c f.hop
  refine Cost.le u ?_
  simp only [zero_add]
  exact ((m 60000).add (((m 60000).add (m 250000)).add (m 1000000))).lim (by decide)
end Mail
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The circuit statements follow openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/{Seal,Pins}.lean.
The constructions below use direct gate counts for the comparisons and zero-cost reindexing.
https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box

open Stamp RadixWire
open scoped Classical

lemma weld_gates {I J : Type} [Finite I] [Finite J]
    (A : I ⊕ J → Type) [∀ i, Bus (A i)] :
    Gates (fun p : _ × _ => weld A p.1 p.2) 0 := by
  let X := (∀ i : I, A (.inl i)) × (∀ j : J, A (.inr j))
  apply Cost.piZero
  rintro (i | j)
  · exact (Cost.own X).fst.eval i
  · exact (Cost.own X).snd.eval j

private lemma universalCheck {I X : Type} [Finite I] [Bus X] (f : X → I → Prop) {n : ℕ}
    (h : ∀ i, Gates (fun x => f x i) n) :
    Gates (fun x => ∀ i, f x i) (Nat.card I * n + Nat.card I) :=
  (Cost.piConst (z := f) h).map Gates.allFin

variable {D : Type} {w b : ℕ} (M : Market)

private lemma checkPosition {A : Type} (a : A) (t : Bool) (i : Fin w) :
    Gates (fun p : Key A w b × Stack A w =>
      (p.1.width a).val ≤ i.val → p.2 a t i = false) (8 * Nat.clog 2 (w + 1) + 3) := by
  let X := Key A w b × Stack A w
  have wd : Cost (.own X) (fun p : X => p.1.width a) 0 := by
    refine (Cost.own X).fst.makes.restrict ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨Sum.inl ⟨a,j⟩, rfl⟩
  have hi := ((Cost.const (.own X) i.castSucc).pair wd).map (Gates.fin_lt (w+1))
  have hy := ((((Cost.own X).snd.eval a).eval t).eval i).pair (Cost.const (.own X) false)
  have he := hy.map Gates.eq_pin
  rw [width_bool] at he
  refine ((hi.orProp he).congr ?_).le (by omega)
  intro p
  exact propext (show (i.val < (p.1.width a).val ∨ p.2 a t i = false) ↔
    ((p.1.width a).val ≤ i.val → p.2 a t i = false) by rw [imp_iff_not_or, not_le])

private def trimPrice (w n : ℕ) : ℕ :=
  n * (2 * (w * (8 * Nat.clog 2 (w+1) + 3) + w) + 2) + n

private lemma trimGate (s : M.S) :
    Gates (fun p : Key M.A w b × Stack M.A w => Trim M s p.1 p.2)
      (trimPrice w (Nat.card M.A)) := by
  let X := Key M.A w b × Stack M.A w
  let f := fun (p : X) (a : M.A) (t : Bool) (i : Fin w) =>
    (p.1.width a).val ≤ i.val → p.2 a t i = false
  let u := fun (p : X) (a : M.A) (t : Bool) => M.edge a t = s → ∀ i, f p a t i
  let k := w * (8 * Nat.clog 2 (w+1) + 3) + w
  have h (a : M.A) (t : Bool) : Gates (fun p => u p a t) k := by
    by_cases e : M.edge a t = s
    · simpa only [u, e, forall_true_left, k, Nat.card_fin] using
        universalCheck (fun p => f p a t) (fun i => checkPosition a t i)
    · simpa only [u, e, false_implies, Gates] using (Cost.const (.own X) True).le (Nat.zero_le k)
  have all := universalCheck (fun p a => ∀ t, u p a t)
    (fun a => universalCheck (fun p => u p a) (h a))
  rw [show Nat.card Bool = 2 by simp] at all
  exact all

private lemma feedGate (s : M.S) :
    Gates (fun p : Stack M.A w => fun a => feed M s p a) 0 := by
  apply Cost.piZero
  intro a
  by_cases h : M.edge a false = s
  · simpa only [id_eq,feed,h,ite_true] using ((Cost.own (Stack M.A w)).eval a).eval false
  by_cases j : M.edge a true = s
  · simpa only [id_eq,feed,h,j,ite_true,ite_false] using ((Cost.own (Stack M.A w)).eval a).eval true
  · simpa only [id_eq,feed,h,j,ite_false] using
      (Cost.const (.own (Stack M.A w)) (fun _ : Fin w => false))

variable (r : Request M.S D) (F : Form M.S M.A r.width w b)

private lemma demandGate (s : M.S) :
    Gates (fun p => demandAt M r s p) 0 := by
  apply Cost.piZero
  intro i
  apply Cost.piZero
  intro t
  by_cases h : r.edge i t = s
  · simpa only [id_eq,demandAt,h,ite_true] using ((Cost.own (Pins r.width)).eval i).eval t
  · simpa only [id_eq,demandAt,h,ite_false] using
      (Cost.const (.own (Pins r.width)) (fun _ : Fin (r.width i) => false))

private lemma costEstimate (n w k : ℕ) :
    trimPrice w n + k + 4 ≤ 2 ^ 20 * (k + (1 + n) * (1 + w) * (1 + Nat.clog 2 w)) := by
  have log : Nat.clog 2 (w+1) ≤ Nat.clog 2 w + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) w
    have : 0 < (2 : ℕ) ^ Nat.clog 2 w := by positivity
    omega
  unfold trimPrice
  calc
    _ ≤ n * (2 * (w * (8 * (Nat.clog 2 w + 1) + 3) + w) + 2) + n + k + 4 := by gcongr
    _ ≤ _ := by
      generalize Nat.clog 2 w = l
      linarith [Nat.zero_le (n*w*l), Nat.zero_le (n*w), Nat.zero_le (n*l), Nat.zero_le (w*l),
        Nat.zero_le n, Nat.zero_le w, Nat.zero_le l, Nat.zero_le k]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma signet_gates [Finite D] (s : M.S) {k : ℕ}
    (h : Gates (fun p : _ × _ × _ => F.sign s p.1 p.2.1 p.2.2) k) :
    Gates (fun p : _ × _ × _ => signet M r F s p.1 p.2.1 p.2.2) (signetCost M w k) := by
  let X := Key M.A w b × Pins r.width × Stack M.A w
  have own := Cost.own X
  have trim := ((own.fst.pair own.snd.snd).map (trimGate M s)).map Gates.iteSign
  have inp := own.fst.pair ((own.snd.fst.map (demandGate M r s)).pair (own.snd.snd.map (feedGate M s)))
  have out := (trim.pair (inp.map h)).map multiply_signs
  exact out.le (by simpa only [Nat.zero_add, Nat.add_zero,signetCost] using costEstimate (Nat.card M.A) w k)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Interfaces adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Faces.lean.
Explicit gate constructions and estimates for the fixed budgets.
https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

open Stamp RadixWire
variable {c : Scale} (g : Data c) (f : Focus c)

private lemma boardCost : Bound c f.w 1000 (spool f) := by
  rw [spool, shield_eq]
  exact (Bound.unit c f.w).right ((Bound.r0 c).pow 1000)

private lemma firstCost : Bound c f.w 1000 (book₁ f) := by
  rw [book₁, shield_eq]
  exact (Bound.unit c f.w).right ((Bound.r c).pow 1000)

private lemma secondCost : Bound c f.w 1000 (book₂ f) := by
  rw [book₂, shield_eq]
  exact (Bound.unit c f.w).right ((Bound.S c).pow 1000)

private lemma hardwareCost {b B : ℕ} (hb : Bound c f.w 1000 b)
    (hB : B ≤ c.S) : Bound c f.w 3000 (hardware (spool f) b B) := by
  have one := (Bound.one c).bump (Bound.wpos f)
  have sum := (boardCost f).add hb
  have cap := (one.add (boardCost f)).add hb
  have lg := Bound.wideBits f sum (by decide)
  have score := ((Bound.one c).add lg).pow 100
  rw [hardware, shield_eq]
  exact (((Bound.basic hB).left cap).right score).relax (by decide)

private lemma localCost {b B : ℕ} (hb : Bound c f.w 1000 b) (hB : B ≤ c.S) :
    Bound c f.w 5000 (signetCost g.market (spool f) (hardware (spool f) b B)) := by
  have edge : Bound c 1 6 (Nat.card g.market.A) := ((Bound.r0 c).pow 6).of g.bEdgeSize
  have lg := Bound.wideBits f (boardCost f) (by decide)
  have one := (Bound.one c).bump (Bound.wpos f)
  have product := (((Bound.one c).add edge).left (one.add (boardCost f))).right ((Bound.one c).add lg)
  have scale := Bound.num c (x := 2^20) (by decide)
  exact (scale.left ((hardwareCost f hb hB).add product)).relax (by decide)

include g in
private lemma dirCount : Bound c 1 2 (Nat.card (Dir c.k)) := by
  rw [Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp]
  exact (Bound.two c).right ((Bound.r0 c).of (g.P_k.trans g.P_upper))

private lemma demandCount : Bound c 1 7 (Nat.card g.Demand₂) := by
  have h : Bound c 1 1 (Nat.card g.Rung) := by
    rw [Base.Rung, Nat.card_fin]
    exact (Bound.r0 c).of (g.P_m.trans g.P_upper)
  rw [Base.Demand₂, Nat.card_sum, Nat.card_prod (Dir c.k) g.Rung, Nat.card_prod g.Rung (Dir c.k)]
  exact ((dirCount g).right h).add (h.right (dirCount g))

private lemma tintCost : Bound c 1 203 (width g.Color) := by
  have ht : Bound c 1 200 g.tints := by
    unfold Base.tints
    rw [shield_eq]
    exact ((Bound.r0 c).of g.P_upper).pow 200
  change Bound c 1 203 (width (Dir c.k → Fin (g.tints+1)))
  rw [width_fun,width_fin]
  exact (dirCount g).right ((ht.add (Bound.one c)).bits)

private lemma fromColors {X A : Type} [Bus X] [Bus A] [Finite (Bus.Pin A)]
    (p : X → g.Color) (z : X → g.Color → A)
    (w : width A ≤ 2) (hp : Gates p (c.S ^ 1000000))
    (hz : ∀ C, Gates (fun x => z x C) (f.w * c.S ^ 50000)) :
    Gates (fun x => z x (p x)) (f.w * c.S ^ 9000000) := by
  let D := Deck.own X
  have cards := (Bound.r0 c).of g.colors
  have cost := ((Bound.two c).of w).right
    ((cards.right (((Bound.two c).right (tintCost g)).add (Bound.one c))).add
      ((Bound.num c (x := 4) (by decide)).right ((Bound.one c).add cards)))
  have hf : Bound c f.w 50000 (f.w * c.S ^ 50000) := le_rfl
  have hc : Bound c 1 1000000 (c.S ^ 1000000) := by rw [Bound, one_mul]
  have hb := ((cards.left hf).add (hc.bump (Bound.wpos f))).add (cost.bump (Bound.wpos f))
  have zc : Cost D z (Nat.card g.Color * (f.w * c.S ^ 50000)) := Cost.piConst hz
  have pick := pickAt ((Cost.last D z).weaken p) (Cost.last (D.add z) p)
  exact (zc.bind₂ hp pick).le (hb.lim (by decide))

private lemma toSlots {X : Type} [Bus X] (z : X → Slot f → Prop)
    (h : ∀ i, Gates (fun p => z p i) (f.w * c.S ^ 9000000)) :
    Gates (fun p => ∀ i, z p i) (f.hop * c.S ^ 10000000) := by
  have e : Bound c f.w 9000000 (f.w * c.S ^ 9000000) := le_rfl
  have card : Nat.card (Slot f) = f.b := Nat.card_fin _
  have hh := (Cost.piConst (z := z) (D := .own X) h).map Gates.allFin
  rw [card] at hh
  have size := Bound.of_le c (u := f.hop) (Nat.le_mul_of_pos_right f.b (Bound.wpos f))
  exact hh.le (((Bound.timesB f e).add size).lim (by decide))

lemma valid₁_gates : Gates (g.Valid₁ f) (f.hop * c.S ^ 10000000) := by
  refine toSlots f (fun p : g.Book₁ f => fun i => (g.stamp₁ f).valid (p i)) ?_
  intro i
  have h := ((Cost.own (g.Book₁ f)).eval i).map (g.sound₁ f).test
  have hb := hardwareCost f (firstCost f) (g.B₁_small.trans (r_le_S c))
  exact h.le (by rw [zero_add]; exact hb.lim (by decide))

lemma valid₂_gates :
    Gates (fun p : _ × _ => g.Valid₂ f p.1 p.2) (f.hop * c.S ^ 10000000) := by
  let X := g.Book₁ f × g.Book₂ f
  refine toSlots f (fun p : X => fun i => (g.stamp₂ f (g.color f (p.1 i))).valid (p.2 i)) ?_
  intro i
  refine fromColors g f (fun p : X => g.color f (p.1 i))
    (fun p C => (g.stamp₂ f C).valid (p.2 i)) (by rw [width_prop]; decide) ?_ ?_
  · exact (((Cost.own X).fst.eval i).map (g.color_gates f)).le (by rw [zero_add])
  · intro C
    have h := ((Cost.own X).snd.eval i).map (g.sound₂ f C).test
    have hb := hardwareCost f (secondCost f) g.B₂_small
    exact h.le (by rw [zero_add]; exact hb.lim (by decide))

private abbrev FaceSource₁ :=
  g.Input f × (Slot f → g.Pocket f) × g.Charts f (book₁ f) × g.Rolls f

private abbrev FaceSource₂ :=
  g.Input f × g.Charts f (book₁ f) × g.Charts f (book₂ f) × g.Rolls f × g.Rolls f

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
private lemma firstPins (s : Slot f) :
    Gates (fun p : g.FaceSource₁ f => g.pinsHere₁ f p.1 p.2.1 s) 0 := by
  have h := Cost.own (g.FaceSource₁ f)
  have hc : Cost (.own (g.FaceSource₁ f))
      (fun p => callEquiv _ _ p.1.1) 0 := h.fst.fst
  apply Cost.piZero
  rintro (u | ⟨a,i⟩)
  · apply Cost.piZero
    intro t
    cases t
    · exact hc.snd.fst.eval s
    · exact (h.snd.fst.eval s).fst
  · cases a
    · apply Cost.piZero
      intro t
      apply Cost.piZero
      intro j
      exact (h.fst.snd.eval (!t,i)).eval (g.port f (s,.inl (false,j)))
    · exact (h.snd.fst.eval s).snd.eval i

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
lemma face₁_gates (v : g.Vertex) (s : Slot f) :
    Gates (fun p : _ × _ × _ × _ => g.face₁ f v p.1 p.2.1 p.2.2.1 p.2.2.2 s)
      (f.w * c.S ^ 10000000) := by
  have h := Cost.own (g.FaceSource₁ f)
  have x := ((h.snd.snd.fst.eval v.1).eval s).pair
    (Cost.pair (firstPins g f s) (h.snd.snd.snd.eval s))
  have e := x.map (signet_gates g.market (g.order₁ f) (g.stamp₁ f) v ((g.sound₁ f).gate v))
  have q := localCost g f (firstCost f) (g.B₁_small.trans (r_le_S c))
  exact e.le (by simp only [Nat.zero_add,Nat.add_zero]; exact q.lim (n := 10000000) (by decide))

private def fragFee := 8 * Nat.clog 2 (spool f + 1) + 4

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
private lemma fragment (s : Slot f) (a : Dir c.k) (j : g.Rung) (t : Bool) (i : ℕ) :
    Gates (fun p : g.FaceSource₂ f =>
      g.frag f (p.2.1 (g.level g.first t) s) a j (p.2.2.2.1 s (g.bridge a) t) i)
      (fragFee f) := by
  let X := g.FaceSource₂ f
  let m := j.val + g.F.m * i
  by_cases hm : m < spool f
  · let n := spool f + 1
    have h := Cost.own X
    have key : Cost (.own X)
        (fun p : X => keyEquiv _ _ _ (p.2.1 (g.level g.first t) s)) 0 :=
      (h.snd.fst.eval (g.level g.first t)).eval s
    have widthValue := key.fst.eval (g.bridge a)
    let ix : Fin n := ⟨m, Nat.lt_succ_of_lt hm⟩
    have less := ((Cost.const (.own X) ix).pair widthValue).map (Gates.fin_lt n)
    have signal := (((h.snd.snd.snd.fst.eval s).eval (g.bridge a)).eval t).eval ⟨m,hm⟩
    have y := Cost.itePin less signal (Cost.const (.own X) false)
    refine (y.congr ?_).le ?_
    · intro p
      dsimp only [m] at hm
      simp only [frag, dite_eq_left hm]
      rfl
    · rw [width_bool]
      unfold fragFee
      dsimp only [n]
      omega
  · apply (Cost.le (k := 0) _ (Nat.zero_le _))
    dsimp only [m] at hm
    simp only [frag,dite_eq_right hm]
    exact Cost.const _ false

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
private lemma pinsCost (C : g.Color) (s : Slot f) :
    Gates (fun p : g.FaceSource₂ f => g.pinsHere₂ f C p.1 p.2.1 p.2.2.2.1 s)
      (f.w * c.S ^ 1000) := by
  let X := g.FaceSource₂ f
  let z := fun p : X => g.pinsHere₂ f C p.1 p.2.1 p.2.2.2.1 s
  have bit (a : g.Demand₂) (t : Bool) (i : Fin ((g.order₂ f C).width a)) :
      Cost (.own X) (fun p => z p a t i) (fragFee f) := by
    rcases a with ⟨a,j⟩ | ⟨j,a⟩
    · exact fragment g f s a j t i.val
    · let ix : Fin (g.cap₂ f) := i
      exact (((Cost.own X).fst.snd.eval (!t, a.2)).eval
        (g.port f (s,.inr (j,a.1,ix)))).le (Nat.zero_le _)
  have lg := Bound.wideBits f ((boardCost f).add ((Bound.one c).bump (Bound.wpos f))) (by decide)
  have fee : Bound c 1 7 (fragFee f) :=
    ((Bound.num c (x := 8) (by decide)).right lg).add (Bound.num c (x := 4) (by decide))
  have words (a : g.Demand₂) (t : Bool) :
      Cost (.own X) (fun p => z p a t) (f.w * c.S ^ 510) := by
    have cap : Bound c f.w 500 ((g.order₂ f C).width a) := by
      have h := g.width₂ f C a
      rw [shield_eq] at h
      exact ((Bound.unit c f.w).right (((Bound.r0 c).of g.P_upper).pow 500)).of h
    have h := Cost.piConst (D := .own X) (z := fun p => z p a t) (bit a t)
    rw [Nat.card_fin] at h
    exact h.le ((cap.right fee).lim (by decide))
  have side (a : g.Demand₂) :
      Cost (.own X) (fun p => z p a) (2 * (f.w * c.S ^ 510)) := by
    have h := Cost.piConst (D := .own X) (z := fun p => z p a) (words a)
    rw [show Nat.card Bool = 2 by simp] at h
    exact h
  have hw : Bound c f.w 510 (f.w * c.S ^ 510) := le_rfl
  have h := Cost.piConst (D := .own X) (z := z) side
  exact h.le (((demandCount g).left ((Bound.two c).left hw)).lim (by decide))

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
lemma face₂_gates (v : g.Vertex) (s : Slot f) :
    Gates (fun p : _ × _ × _ × _ × _ =>
      g.face₂ f v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 s)
      (f.w * c.S ^ 10000000) := by
  let X := g.FaceSource₂ f
  let z := fun (p : X) (C : g.Color) =>
    signet g.market (g.order₂ f C) (g.stamp₂ f C) v (p.2.2.1 v.1 s)
      (g.pinsHere₂ f C p.1 p.2.1 p.2.2.2.1 s) (p.2.2.2.2 s)
  have h := Cost.own X
  have fixed (C : g.Color) : Gates (fun p => z p C) (f.w * c.S ^ 50000) := by
    have x := ((h.snd.snd.fst.eval v.1).eval s).pair
      (Cost.pair (pinsCost g f C s) (h.snd.snd.snd.snd.eval s))
    have e := x.map (signet_gates g.market (g.order₂ f C) (g.stamp₂ f C) v ((g.sound₂ f C).gate v))
    have q := localCost g f (secondCost f) g.B₂_small
    have fee : Bound c f.w 1000 (f.w * c.S ^ 1000) := le_rfl
    exact e.le (by simp only [Nat.zero_add,Nat.add_zero]; exact (fee.add q).lim (by decide))
  have hcol : Gates (fun p : X => g.color f (p.2.1 v.1 s)) (c.S ^ 1000000) :=
    ((((h.snd.fst.eval v.1).eval s).map (g.color_gates f))).le (by rw [zero_add])
  have t := fromColors g f _ z widthSign.le hcol fixed
  exact t.le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := c.bit_bound; omega) (by decide)))

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The two gate interfaces follow the box machine of openai/math
25d68c071b4859f800ddbe07a3d51f37830104d2, HeckeWeil/Flats/Speed/Box/Machine.lean.
These proofs assemble direct circuits using the two local estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open RadixWire

variable {c : Scale} (g : Data c) (f : Focus c) {b : ℕ}

private lemma vertexBudget : Bound c 1 3 (Nat.card g.Vertex) := by
  have m := (Bound.r0 c).of (g.P_m.trans g.P_upper)
  have n := (Bound.r0 c).of (g.P_site.trans g.P_upper)
  rw [Base.Vertex, Nat.card_prod, Base.Row, Nat.card_fin]
  exact (m.add (Bound.one c)).right n

private lemma doubleProduct :
    Gates (fun p : g.Vertex → Slot f → SignType => ∏ v, ∏ s, p v s) (f.hop * c.S ^ 10) := by
  let X := g.Vertex → Slot f → SignType
  have h : Cost (.own X) (fun p : X => fun v => ∏ s, p v s)
      (Nat.card g.Vertex * (4 * (Finset.univ : Finset (Slot f)).card)) := by
    apply Cost.piConst
    intro v
    exact (((Cost.own X).eval v).map (product_signs Finset.univ)).le (by rw [zero_add])
  have p := h.map (product_signs Finset.univ)
  have hb : f.b ≤ f.hop := Nat.le_mul_of_pos_right _ (Bound.wpos f)
  have hu : Bound c f.hop 0 (Nat.card (Slot f)) := (Bound.of_le c hb).of (Nat.card_fin f.b).le
  have four := Bound.num c (x := 4) (by decide)
  have v := vertexBudget g
  have hv := (four.right v).bump (Bound.hpos f)
  refine p.le ?_
  rw [Finset.card_univ, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact ((v.left (four.left hu)).add hv).lim (by decide)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma stage_gates
    (moves_gates : Gates (fun p : g.Charts f b × g.Rolls f => g.movesOK f p.1 p.2)
      (f.hop * c.S ^ 10000))
    (relay_gates : Gates (fun p : LinkTags f × g.Charts f b × g.Rolls f × Receipts f =>
      g.relay f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ 4000000)) :
    Gates (fun p : LinkTags f × g.Charts f b × g.Rolls f × Prop ×
        (g.Vertex → Slot f → SignType) × Receipts f =>
      g.stage f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (f.hop * c.S ^ 10000000) := by
  let X := LinkTags f × g.Charts f b × g.Rolls f × Prop ×
    (g.Vertex → Slot f → SignType) × Receipts f
  have p := Cost.own X
  have legal := p.snd.snd.snd.fst.map Gates.iteSign
  have faces := p.snd.snd.snd.snd.fst.map (doubleProduct g f)
  have checks := ((p.snd.fst.pair p.snd.snd.fst).map moves_gates).map Gates.iteSign
  have sign := (((legal.pair faces).map multiply_signs).pair checks).map multiply_signs
  have link := (p.fst.pair
    (p.snd.fst.pair (p.snd.snd.fst.pair p.snd.snd.snd.snd.snd))).map relay_gates
  have four := (Bound.num c (x := 4) (by decide)).bump (Bound.hpos f)
  have pf : Bound c f.hop 10 (f.hop * c.S ^ 10) := le_rfl
  have pc : Bound c f.hop 10000 (f.hop * c.S ^ 10000) := le_rfl
  have pl : Bound c f.hop 4000000 (f.hop * c.S ^ 4000000) := le_rfl
  refine (sign.pair link).le ?_
  simp only [Nat.zero_add, Nat.add_zero]
  exact ((((pf.add four).add pc).add four).add pl).lim (by decide)

private lemma widenFree {I σ : Type} [Finite I] {p n w : ℕ} {D : Deck σ}
    {q : σ → I → Query n w} (h : Cost D q 0) :
    Cost D (fun x => widen (p := p) (q x)) 0 := by
  apply Cost.piZero
  intro j
  by_cases r : j.val < Nat.card I
  · simp only [widen, dite_eq_left r]
    exact h.eval _
  · simp only [widen, dite_eq_right r]
    exact Cost.const _ none

private lemma joinFree {I J σ : Type} {n w : ℕ} {D : Deck σ}
    {u : σ → I → Query n w} {v : σ → J → Query n w}
    (hu : Cost D u 0) (hv : Cost D v 0) :
    Cost D (fun x => concat (u x) (v x)) 0 := by
  apply Cost.piZero
  rintro (i | j)
  · exact hu.eval i
  · exact hv.eval j

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma dock_gates :
    Gates (fun p : Prop × Query f.b f.w × Part f × Part f =>
      dock f p.1 p.2.1 p.2.2.1 p.2.2.2) 8 := by
  let X := Prop × Query f.b f.w × Part f × Part f
  have p := Cost.own X
  have mat := (p.snd.snd.fst.fst.pair p.snd.snd.snd.fst).map multiply_signs
  have sign := ((p.fst.map Gates.iteSign).pair mat).map multiply_signs
  have q : Cost (.own X) (fun x => fun _ : Unit => x.2.1) 0 := Cost.piZero fun _ => p.snd.fst
  exact sign.pair (widenFree (p := slots c) (joinFree q
    (joinFree p.snd.snd.fst.snd p.snd.snd.snd.snd)))

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
end
end

section
/- Boolean verification and relay circuit estimates for variable-volume mail.
Adaptation of the packet construction of openai/math, Apache-2.0,
25d68c071b4859f800ddbe07a3d51f37830104d2, HeckeWeil/Flats/Speed/Box. -/

noncomputable section
open scoped Classical
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Radix RadixWire Mail Stamp
variable {c : Scale} (g : Data c) (f : Focus c)

lemma bit_count : Bound c f.w 20000 (Nat.card (g.Bit f)) :=
  ((countEst c).left (Bound.unit c f.w)).of (g.bitSize f)

lemma bit_log : Bound c 1 4 (Nat.clog 2 (Nat.card (g.Bit f))) :=
  Bound.wideBits f (g.bit_count f) (by decide)

lemma chunks_gates : Gates (g.chunks f) (f.w * c.S ^ 100000) := by
  let T := g.Packet f
  have h := Cost.own T
  have m : Cost (.own T) (g.masked f) (Nat.card (g.Bit f) * 4) := by
    apply Cost.piConst
    intro i
    exact (chooseCost (h.fst.eval i) (h.snd.eval i) (Cost.const _ false)).le
      (by rw [width_bool])
  have q := (h.fst.pair m).map pack_gates
  let select := fun (z : Fin (Nat.card (g.Bit f)) → Bool) (j : Batch c) (b : Fin f.w) =>
    if h : (finProdFinEquiv (j, b)).val < Nat.card (g.Bit f) then z ⟨_,h⟩ else false
  have a : Gates select 0 := by
    apply Cost.piZero
    intro j
    apply Cost.piZero
    intro b
    by_cases e : (finProdFinEquiv (j, b)).val < Nat.card (g.Bit f)
    · simp only [select, dite_eq_left e]
      exact (Cost.own _).eval _
    · simp only [select, dite_eq_right e]
      exact Cost.const _ false
  have wc := Bound.compact (Bound.wpos f) (show 0 < 1 by decide) (g.bit_count f)
    (Bound.of_le c width_bool.le) (g.bit_log f)
  refine (composeFree q a).le ?_
  rw [zero_add]
  exact (((g.bit_count f).right (Bound.num c (x:=4) (by decide))).add
    (wc.castBase (mul_one _))).lim (by decide)

lemma words_gates : Gates (g.words f) (f.hop * c.S ^ 100000) := by
  let T := g.Bundle f
  let all := fun (x : T) i => g.chunks f (x i)
  have a : Cost (.own T) all (Nat.card (Slot f) * (f.w * c.S ^ 100000)) := by
    apply Cost.piConst
    intro i
    exact (((Cost.own T).eval i).map (g.chunks_gates f)).le (by simp)
  have b : Gates (fun x : Slot f → Batch c → Bits f.w => fun p : Address f => x p.2 p.1) 0 :=
    Cost.piZero fun i => ((Cost.own _).eval i.2).eval i.1
  exact (composeFree a b).le (by
    rw [show Nat.card (Slot f) = f.b from Nat.card_fin _,Focus.hop,mul_assoc])

lemma bundle_gates : Gates (g.activeBundle f) (f.hop * c.S ^ 250000) := by
  have fee := popFee_bound (g.bit_count f) (Bound.wpos f)
    (g.bit_log f) (by decide) (by decide)
  refine Cost.le (Cost.piConst (k := popFee (g.Bit f)) ?_) ?_
  · intro p
    exact (((Cost.own (g.Bundle f)).eval p.2).fst.map (hot (f.w * p.1.val))).le (by simp)
  · exact ((address_size f).mul (fee.castBase (mul_one _))).lim (by decide)

set_option maxHeartbeats 3000000 in
lemma courier_gates :
    Gates (fun p : (Slot f → Slot f) × g.Bundle f × g.Bundle f × Map f =>
      g.courier f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ 3000000) := by
  let T := (Slot f → Slot f) × g.Bundle f × g.Bundle f × Map f
  have h := Cost.own T
  have a := h.snd.fst.map (g.bundle_gates f)
  have b := h.snd.fst.map (g.words_gates f)
  have e := h.snd.snd.fst.map (g.words_gates f)
  have r := (a.pair (h.fst.pair (b.pair (e.pair h.snd.snd.snd)))).map (sparse_gates f)
  refine r.le ?_
  simp only [add_zero,zero_add]
  have m := linearB c f.hop
  exact (((m 250000).add ((m 100000).add (m 100000))).add (m 2000000)).lim (by decide)

lemma spool_count (f : Focus c) : Bound c f.w 1000 (spool f) := by
  rw [spool,shield_eq]
  exact (Bound.unit c f.w).right ((Bound.r0 c).pow 1000)

lemma spool_bits (f : Focus c) : Bound c 1 4 (Nat.clog 2 (spool f+1)) :=
  Bound.wideBits f ((spool_count f).add ((Bound.one c).bump (Bound.wpos f))) (by decide)

lemma track_count : Bound c 1 2 (Nat.card g.Track) :=
  ((Bound.r0 c).pow 2).of (by rw [Nat.card_eq_fintype_card];exact g.track_card)

lemma rung_count : Bound c 1 1 (Nat.card g.Rung) := by
  rw [show Nat.card g.Rung = g.F.m from Nat.card_fin _]
  exact (Bound.r0 c).of (g.P_m.trans g.P_upper)

lemma site_count : Bound c 1 1 (Nat.card g.F.Site) :=
  (Bound.r0 c).of (g.P_site.trans g.P_upper)

lemma row_count : Bound c 1 2 (Nat.card g.Row) := by
  rw [show Nat.card g.Row = g.F.m + 1 from Nat.card_fin _]
  exact ((Bound.r0 c).of (g.P_m.trans g.P_upper)).add (Bound.one c)

lemma move_count : Bound c 1 4 (Nat.card g.Move) := by
  change Bound c 1 4 (Nat.card (g.Row × g.F.Site × g.F.Site))
  rw [Nat.card_prod,Nat.card_prod]
  exact g.row_count.left (g.site_count.left g.site_count)

lemma vertex_count : Bound c 1 3 (Nat.card g.Vertex) := by
  change Bound c 1 3 (Nat.card (g.Row × g.F.Site))
  rw [Nat.card_prod]
  exact g.row_count.left g.site_count

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Radix RadixWire Mail Stamp
variable {c : Scale} (g : Data c) (f : Focus c) {b : ℕ}

lemma keyPin {X A : Type} {D : Deck X} {k w : ℕ} {u : X → Key A w k}
    (a : A) (h : Cost D u 0) : Cost D (fun s => (u s).width a) 0 := by
  refine h.makes.restrict ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨Sum.inl ⟨a,j⟩, rfl⟩

lemma testWidth {X A : Type} {D : Deck X} {k w : ℕ} {u : X → Key A w k}
    (a : A) (i : Fin w) (h : Cost D u 0) :
    Cost D (fun s => i.val < ((u s).width a).val) (8 * Nat.clog 2 (w+1)) := by
  have z := ((Cost.const D i.castSucc).pair (keyPin a h)).map (Gates.fin_lt (w+1))
  exact z.le (by omega)

lemma tieCircuit {A : Type} {w : ℕ} (a : A) :
    Gates (fun p : Key A w b × Stack A w => Tied p.1 p.2 a)
      (w * (8 * Nat.clog 2 (w + 1) + 4) + w) := by
  let T := Key A w b × Stack A w
  have h := Cost.own T
  let t := fun (p : T) (i : Fin w) => i.val < (p.1.width a).val → p.2 a false i = p.2 a true i
  have tc : Cost (.own T) t (Nat.card (Fin w) * (8 * Nat.clog 2 (w + 1) + 4)) := by
    apply Cost.piConst
    intro i
    have x := testWidth a i h.fst
    have y := (h.snd.eval a)
    have e := (((y.eval false).eval i).pair ((y.eval true).eval i)).map Gates.eq_pin
    rw [width_bool] at e
    refine ((x.notProp.orProp e).congr ?_).le (by omega)
    intro s
    exact propext imp_iff_not_or.symm
  exact (tc.map Gates.allFin).le (by rw [Nat.card_fin])

lemma allCircuit {I X : Type} [Finite I] [Bus X] (z : X → I → Prop) {k : ℕ}
    (e : ∀ i, Gates (fun p => z p i) k) :
    Gates (fun p => ∀ i, z p i) (Nat.card I * k + Nat.card I) :=
  (Cost.piConst (z := z) e).map Gates.allFin

set_option maxHeartbeats 3000000 in
lemma moves_gates :
    Gates (fun p : g.Charts f b × g.Rolls f => g.movesOK f p.1 p.2)
      (f.hop * c.S ^ 10000) := by
  let T := g.Charts f b × g.Rolls f
  have h := Cost.own T
  let z := fun (p : T) (a : g.Move) (s : Slot f) => Tied (p.1 a.1 s) (p.2 s) (g.move a)
  have one (a) (s) : Gates (fun p : T => z p a s)
      (spool f * (8 * Nat.clog 2 (spool f + 1) + 4) + spool f) := by
    have q := ((h.fst.eval a.1).eval s).pair (h.snd.eval s)
    exact (q.map (tieCircuit (g.move a))).le (by simp)
  have p := allCircuit (fun x a => ∀ s, z x a s) (fun a => allCircuit (fun x => z x a) (one a))
  have bi := slots_bound f
  have bc := ((Bound.num c (x:=8) (by decide)).left (spool_bits f)).add
    (Bound.num c (x:=4) (by decide))
  have bw := ((spool_count f).right bc).add (spool_count f)
  have b₂ := (bi.mul bw).add (bi.base (Nat.le_mul_of_pos_right _ (Bound.wpos f)))
  exact p.le (((g.move_count.left b₂).add (g.move_count.bump (Bound.hpos f))).lim (by decide))

set_option maxHeartbeats 3000000 in
lemma packets_gates (t side : Bool) :
    Gates (fun p : g.Charts f b × g.Rolls f => g.packets f t side p.1 p.2)
      (f.hop * c.S ^ 50000) := by
  let T := g.Charts f b × g.Rolls f
  have h := Cost.own T
  have q := (g.bit_count f).right ((Bound.num c (x := 8) (by decide)).left (spool_bits f))
  refine Cost.le (Cost.piConst (k := Nat.card (g.Bit f) * (8 * Nat.clog 2 (spool f + 1))) ?_)
    (((slots_bound f).mul q).lim (by decide))
  intro i
  let z := fun (p : T) (j : g.Bit f) => j.2.val <
    ((p.1 (g.shift t j.1.1 side) i).width (g.link t j.1)).val
  have u : Cost (.own T) z (Nat.card (g.Bit f) * (8 * Nat.clog 2 (spool f + 1))) := by
    apply Cost.piConst
    intro j
    exact testWidth (g.link t j.1) j.2 ((h.fst.eval (g.shift t j.1.1 side)).eval i)
  have y : Cost (.own T) (fun p : T => fun j : g.Bit f => p.2 i (g.link t j.1) side j.2) 0 :=
    Cost.piZero fun j => (((h.snd.eval i).eval (g.link t j.1)).eval side).eval j.2
  exact u.pair y

set_option maxHeartbeats 3000000 in
lemma relay_gates :
    Gates (fun p : LinkTags f × g.Charts f b × g.Rolls f × Receipts f =>
      g.relay f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ 4000000) := by
  let T := LinkTags f × g.Charts f b × g.Rolls f × Receipts f
  have h := Cost.own T
  let Q := fun (p : T) (t : Bool) =>
    g.courier f (p.1 t) (g.packets f t false p.2.1 p.2.2.1)
      (g.packets f t true p.2.1 p.2.2.1) (p.2.2.2 t)
  have a : Cost (.own T) Q (Nat.card Bool * (f.hop * c.S ^ 3500000)) := by
    apply Cost.piConst
    intro t
    have ch := h.snd.fst.pair h.snd.snd.fst
    have o := ch.map (g.packets_gates f t false)
    have i := ch.map (g.packets_gates f t true)
    have z := ((h.fst.eval t).pair (o.pair (i.pair (h.snd.snd.snd.eval t)))).map (g.courier_gates f)
    refine z.le ?_
    simp only [zero_add, add_zero]
    have m := linearB c f.hop
    exact (((m 50000).add (m 50000)).add (m 3000000)).lim (by decide)
  have u : Gates (fun x : Bool → Index c → Query f.b f.w => fun p : Relay c => x p.1 p.2) 0 :=
    Cost.piZero fun p => ((Cost.own _).eval p.1).eval p.2
  exact (composeFree a u).le (by
    rw [show Nat.card Bool = 2 by simp]
    exact ((Bound.two c).left (linearB c f.hop 3500000)).lim (by decide))
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
end
end

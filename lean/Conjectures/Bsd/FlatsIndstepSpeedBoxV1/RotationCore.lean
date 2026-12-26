import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Courier
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Panel

/- Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Rotation.lean.
   Slot rotation, relay semantics and accounting. -/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp RadixWire Radix
open scoped Classical

open Mail

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c) (σ : Perm f)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
def place (j : g.Row) : Perm f := σ ^ j.val

/- Switch to slot coordinates. -/
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
def paint : Equiv.Perm (g.Rolls f) where
  toFun Y s a t := Y ((g.place f σ (g.ends a t).1).symm s) a t
  invFun y i a t := y (g.place f σ (g.ends a t).1 i) a t
  left_inv _ := by simp
  right_inv _ := by simp

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
lemma paint_at (Y : g.Rolls f) (i : Slot f) (a : g.Edge) (t) (j : g.Row)
    (e : (g.ends a t).1 = j) :
    (g.paint f σ Y) (g.place f σ j i) a t = Y i a t := by
  simp [paint, e]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
abbrev Charts (b : ℕ) := g.Row → g.Keys f b

variable {b : ℕ}

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
def chart (K : g.Keys f b) : g.Charts f b :=
  fun j s => K ((g.place f σ j).symm s)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
lemma chart_place (K : g.Keys f b) (j : g.Row) (i) :
    g.chart f σ K j (g.place f σ j i) = K i := by simp [chart]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
def movesOK (C : g.Charts f b) (y : g.Rolls f) :=
  ∀ (a : g.Move) (s : Slot f), Tied (C a.1 s) (y s) (g.move a)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
lemma moves_frames (K : g.Keys f b) (Y : g.Rolls f) :
    g.movesOK f (g.chart f σ K) (g.paint f σ Y) = g.Frames f K Y := by
  apply propext
  rw [Frames, forall_comm]
  refine forall_congr' fun a => ?_
  rw [← (g.place f σ a.1).forall_congr_right]
  refine forall_congr' fun i => ?_
  simp only [chart_place, Tied]
  simp only [fun t => g.paint_at f σ Y i (g.move a) t a.1 rfl]

/- For one kind t (adjacent links or closing), collect the
sending (respectively receiving) endpoints and mask to live widths. -/
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
def packets (t side : Bool) (C : g.Charts f b) (y : g.Rolls f) :
    g.Bundle f :=
  fun s =>
    (fun p => p.2.val < ((C (g.shift t p.1.1 side) s).width (g.link t p.1)).val,
     fun p => y s (g.link t p.1) side p.2)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
def jump (t : Bool) : g.Row := bif t then Fin.last _ else g.level g.first true

/- Permutation from receiving slot to sending slot. -/
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
def returnTag (t : Bool) := (g.place f σ (g.jump t)).symm

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
lemma step_return (t) (j : g.Rung) (i) :
    g.returnTag f σ t (g.place f σ (g.shift t j true) i) =
      g.place f σ (g.shift t j false) i := by
  unfold returnTag place
  have : (g.shift t j true).val = (g.jump t).val + (g.shift t j false).val := by
    cases t <;> simp [Base.shift, jump, Base.level, Base.first, add_comm]
  rw [this, pow_add, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]

section Packet
variable (t : Bool) (K : g.Keys f b) (Y : g.Rolls f)

/- Packets still in slot coordinates, from back-end data
indexed by anchors. -/
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
def anchored (side : Bool) :=
  g.packets f t side (g.chart f σ K) (g.paint f σ Y)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
lemma mask (a : g.Track) (w) (side : Bool) (i) :
    (g.anchored f σ t K Y side (g.place f σ (g.shift t a.1 side) i)).1 (a, w) =
      (w.val < ((K i).width (g.link t a)).val) := by
  simp [anchored, packets, chart_place]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
lemma data_at (a : g.Track) (w) (side : Bool) (i) :
    (g.anchored f σ t K Y side (g.place f σ (g.shift t a.1 side) i)).2 (a, w) =
      Y i (g.link t a) side w :=
  congrFun (g.paint_at f σ Y i (g.link t a) side _ rfl) w

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
lemma masks_align (s) :
    (g.anchored f σ t K Y false (g.returnTag f σ t s)).1 =
    (g.anchored f σ t K Y true s).1 := by
  funext ⟨a, w⟩
  obtain ⟨i, rfl⟩ := (g.place f σ (g.shift t a.1 true)).surjective s
  rw [step_return, mask, mask]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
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

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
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

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
abbrev LinkTags := Bool → Slot f → Slot f
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
abbrev Receipts := Bool → Map f
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
abbrev Relay (c : Scale) := Bool × Mail.Index c

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
def tags : LinkTags f := fun t => g.returnTag f σ t

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
def relay (u : LinkTags f) (C : g.Charts f b) (y : g.Rolls f) (r : Receipts f) :
    Relay c → Query f.b f.w :=
  fun p => g.courier f (u p.1) (g.packets f p.1 false C y) (g.packets f p.1 true C y) (r p.1) p.2

variable (K : g.Keys f b) (Y : g.Rolls f)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
def receipts : Receipts f :=
  fun t => g.guide f (g.returnTag f σ t) (g.anchored f σ t K Y false)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
lemma pass_relay (r : Receipts f) :
    Pass (g.relay f (g.tags f σ) (g.chart f σ K) (g.paint f σ Y) r) ↔
    r = g.receipts f σ K Y ∧ ∀ t, g.Links f K Y t := by
  apply (pass_pi (fun t => g.courier f (g.returnTag f σ t)
    (g.anchored f σ t K Y false) (g.anchored f σ t K Y true) (r t))).trans
  rw [funext_iff, ← forall_and]
  refine forall_congr' fun t => ?_
  rw [pass_courier _ _ _ _ _ (g.masks_align _ _ _ _ _), shipment]
  rfl

/- The live bits in the sending packets are exactly the traffic,
so courier overhead is two additive constants per phase. -/
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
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

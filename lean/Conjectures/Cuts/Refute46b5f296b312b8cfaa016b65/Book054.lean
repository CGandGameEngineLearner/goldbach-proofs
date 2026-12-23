import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book042
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.SetTheory.Cardinal.Subfield
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank

open Coloring
open scoped Classical

variable {A D : Format} (P : Bank A D) {k d p w n : ℕ}

abbrev records (w p n : ℕ) := Fmt.pi (fun _ : P.Slot => Fragments.Input w p n)

def distribute (x : (P.records w p n).obj) : (P.intervals k d (fun _ => n)).obj :=
  fun i => Fragments.runs i.1.1.val (P.localWidth k d i) (x i.2.val)

namespace Links
variable {P} (L : P.Links k d) (hd : d ≤ 2 ^ p) (x : (P.records w p n).obj)

def portName (e : L.E × Bool) : B p := (L.place e).2.castLE hd

structure Pieces : Prop where
  lengths : ∀ s, L.FitsLengths s hd (x s).1
  inside : ∀ s i, let a := (x s).2 i
    a.2.1.val + a.2.2.1.val ≤ ((x s).1 a.1).val
  apart : ∀ s i j t, ((x s).2 i).1 = ((x s).2 j).1 →
    Intervals.covers ((x s).2 i).2 t → Intervals.covers ((x s).2 j).2 t → j = i
  live : ∀ (e : L.E × Bool) (t : Fin (L.length e.1)), let s := (L.place e).1
    ∃ i, ((x s).2 i).1 = L.portName hd e ∧ Intervals.covers ((x s).2 i).2 t.val ∧
      ((x s).2 i).2.2.2.val + (t.val - ((x s).2 i).2.1.val) = (L.pointer e.1 e.2 t).val

def base (i : P.Level k d) (e : L.At i × Bool) := 2 ^ i.1.val * (L.location i e).2.val

abbrev pair {i : P.Level k d} (e : L.At i × Bool) : L.E × Bool := (e.1.val, e.2)

def assigned (i : P.Endpoint k d) (a : B n) (e : L.At i.1 × Bool) : Prop :=
  L.site i.1 e = i.2 ∧ ((x i.2.val).2 a).1 = L.portName hd (L.pair e)

variable {L hd x} (h : L.Pieces hd x)

theorem end_lt (L : P.Links k d) (i : P.Level k d) (e : L.At i × Bool) :
    L.base i e + L.length e.1.val < 2 ^ (P.depth (L.site i e).val + 1) := by
  have hb := L.lane_end i e
  have he : L.depth e.1.val = i.1.val := congrArg (fun i : P.Level k d => i.1.val) e.1.2.1
  have hf := L.fits e.1.val
  rw [he] at hf
  simp only [mul_add, mul_one] at hb
  exact lt_of_le_of_lt (Nat.add_le_add_left hf _) hb

include h in
theorem Pieces.bound {i : P.Endpoint k d} {a : B n} {e : L.At i.1 × Bool}
    (he : L.assigned hd x i a e) :
    ((x i.2.val).2 a).2.1.val + ((x i.2.val).2 a).2.2.1.val ≤ L.length e.1.val := by
  have hu : (L.place (L.pair e)).1 = i.2.val := congrArg Subtype.val he.1
  have hv := (h.lengths _).1 _ hu
  have hb := h.inside i.2.val a
  change _ ≤ ((x i.2.val).1 ((x i.2.val).2 a).1).val at hb
  rw [he.2] at hb
  exact hb.trans_eq hv

include h in
theorem Pieces.shifted {i : P.Endpoint k d} {a : B n} {e : L.At i.1 × Bool}
    (he : L.assigned hd x i a e) :
    let v := P.distribute x i a
    let u := ((x i.2.val).2 a).2
    v.1.val = u.1.val + L.base i.1 e ∧ v.2.1.val = u.2.1.val ∧
      v.2.2.val = u.2.2.val % 2 ^ P.localWidth k d i := by
  have hr := L.lanes_correct i.1 e (he.1.symm ▸ h.lengths i.2.val)
  rw [he.1] at hr
  have hend := L.end_lt i.1 e
  rw [he.1] at hend
  have hb := h.bound he
  change _ < 2 ^ P.localWidth k d i at hend
  have h₁ : ((x i.2.val).2 a).2.1.val + L.base i.1 e < 2 ^ P.localWidth k d i := by omega
  have h₂ : ((x i.2.val).2 a).2.2.1.val < 2 ^ P.localWidth k d i := by omega
  have hv := Fragments.adjust_val i.1.1.val (P.localWidth k d i) (Fragments.items (x i.2.val) a)
  have eq : (Fragments.items (x i.2.val) a).1 = PackRank.lanes (x i.2.val).1 (L.portName hd (L.pair e)) :=
    congrArg (PackRank.lanes (x i.2.val).1) he.2
  rw [eq] at hv
  simp only [portName, pair, hr.1, hr.2, ite_true] at hv
  exact ⟨hv.1.trans (Nat.mod_eq_of_lt h₁), hv.2.1.trans (Nat.mod_eq_of_lt h₂), hv.2.2⟩

include h in
theorem Pieces.active (i : P.Endpoint k d) (a : B n) (hu : 0 < (P.distribute x i a).2.1.val) :
    ∃ e, L.assigned hd x i a e := by
  let u := (x i.2.val).2 a
  have hv := (Fragments.adjust_val i.1.1.val (P.localWidth k d i) (Fragments.items (x i.2.val) a)).2.1
  change (P.distribute x i a).2.1.val =
    if Nat.clog 2 ((x i.2.val).1 u.1).val = i.1.1.val then u.2.2.1.val % _ else 0 at hv
  split at hv
  swap
  · omega
  rename_i hl
  have hp : 0 < ((x i.2.val).1 u.1).val := by
    have he : u.2.1.val + u.2.2.1.val ≤ ((x i.2.val).1 u.1).val := h.inside _ _
    have hm := Nat.mod_le u.2.2.1.val (2 ^ P.localWidth k d i)
    omega
  obtain ⟨⟨e, b⟩, hs, ha⟩ := (h.lengths _).2 u.1 hp
  have hi := (h.lengths _).1 (e, b) hs
  rw [ha] at hi
  have he : L.level e = i.1 := by
    apply Subtype.ext
    apply Fin.ext
    change Nat.clog 2 (L.length e) = _
    rwa [hi] at hl
  exact ⟨(⟨e, he, hi ▸ hp⟩, b), Subtype.ext hs, ha.symm⟩

end Links
end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank.Links

open Coloring
open scoped Classical

variable {A D : Format} {P : Bank A D} {k d p w n : ℕ}
  {L : P.Links k d} {hd : d ≤ 2 ^ p} {x : (P.records w p n).obj} (h : L.Pieces hd x)

private def interval (L : P.Links k d) {i : P.Level k d} (e : L.At i × Bool) (t : ℕ) :=
  L.base i e ≤ t ∧ t < L.base i e + 2 ^ i.1.val

private theorem lane_eq {q : ℕ} {i : P.Level k d} {a b : L.At i × Bool}
    (hs : L.site i a = L.site i b) (ha : L.interval a q) (hb : L.interval b q) : a = b := by
  have hf : (L.location i a).1 = (L.location i b).1 := hs
  have ht : (L.location i a).2.val = (L.location i b).2.val := by
    unfold interval base at ha hb
    rcases lt_trichotomy (L.location i a).2.val (L.location i b).2.val with h | h | h
    · have := Nat.mul_le_mul_left (2 ^ i.1.val) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_left (2 ^ i.1.val) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
  exact (L.location i).injective (Sigma.ext hf ((Fin.heq_ext_iff (congrArg (P.lanes d _) hf)).mpr ht))

include h in
private theorem Pieces.logical (i : P.Endpoint k d) (a : B n) (t : ℕ)
    (hc : Intervals.covers (P.distribute x i a) t) :
    ∃ e : L.At i.1 × Bool, L.assigned hd x i a e ∧ L.interval e t ∧
      Intervals.covers ((x i.2.val).2 a).2 (t - L.base i.1 e) := by
  unfold Intervals.covers at hc
  obtain ⟨e, he⟩ := h.active i a (by omega)
  obtain ⟨h₁, h₂, _⟩ := h.shifted he
  rw [h₁, h₂] at hc
  have hlen : L.length e.1.val ≤ 2 ^ i.1.1.val := by
    have he : L.depth e.1.val = i.1.1.val := congrArg (fun j : P.Level k d => j.1.val) e.1.2.1
    rw [← he]
    exact L.fits _
  have hb := h.bound he
  refine ⟨e, he, ?_, ?_⟩
  · unfold interval; omega
  · unfold Intervals.covers; omega

include h in
theorem Pieces.runs : L.Runs (fun _ => n) (P.distribute x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a
    cases (Nat.zero_le (P.distribute x i a).2.1.val).eq_or_lt with
    | inl hz => rw [← hz, add_zero]; exact (P.distribute x i a).1.isLt
    | inr hp =>
      obtain ⟨e, he⟩ := h.active _ _ hp
      obtain ⟨h₁, h₂, _⟩ := h.shifted he
      rw [h₁, h₂]
      have hlen := L.end_lt i.1 e
      rw [he.1] at hlen
      have hb := h.bound he
      change _ < 2 ^ (P.depth i.2.val + 1)
      omega
  · intro i a b t ha hb
    obtain ⟨e, h₁, h₂, h₃⟩ := h.logical _ _ _ ha
    obtain ⟨f, h₄, h₅, h₆⟩ := h.logical _ _ _ hb
    have := lane_eq (h₁.1.trans h₄.1.symm) h₂ h₅
    subst f
    exact h.apart _ _ _ _ (h₁.2.trans h₄.2.symm) h₃ h₆
  · intro i e b hb
    let t := L.vector i e
    have he : (L.place (L.pair e)).1 = t.2.val := rfl
    obtain ⟨a, h₁, h₂, h₃⟩ := h.live (L.pair e) ⟨b.val, hb⟩
    have ha : L.assigned hd x t a e := ⟨rfl, h₁⟩
    obtain ⟨hs, hl, hpos⟩ := h.shifted ha
    have ht : (L.offset i e b).val = b.val + L.base i e := L.offset_val _ _ _
    change Intervals.covers ((x t.2.val).2 a).2 b.val at h₂
    change ((x t.2.val).2 a).2.2.2.val + (b.val - ((x t.2.val).2 a).2.1.val) =
      (L.pointer e.1.val e.2 ⟨b.val, hb⟩).val at h₃
    change _ = _ + L.base i e at hs
    have hbnd : (L.pointer e.1.val e.2 ⟨b.val, hb⟩).val < 2 ^ P.localWidth k d t :=
      (L.pointer _ _ _).isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    rw [Nat.mod_eq_of_lt (show ((x t.2.val).2 a).2.2.2.val < 2 ^ P.localWidth k d t by omega)] at hpos
    refine ⟨a, ?_, ?_⟩
    · change Intervals.covers (P.distribute x t a) _
      unfold Intervals.covers at h₂ ⊢
      rw [hs, hl, ht]
      omega
    · change (P.distribute x t a).2.2.val + (_ - (P.distribute x t a).1.val) = _
      rw [hpos, ht, hs, Nat.add_sub_add_right]
      exact h₃
  · intro i e b hb v hcov
    obtain ⟨a, h₁, h₂, h₃⟩ := h.logical _ _ _ hcov
    have ht : (L.offset i e b).val = b.val + L.base i e := L.offset_val _ _ _
    have he : L.interval e (L.offset i e b).val := by
      unfold interval
      have := b.isLt
      omega
    have eq : a = e := lane_eq h₁.1 h₂ he
    subst a
    have hu := h.bound h₁
    unfold Intervals.covers at h₃
    change _ ∧ (L.offset i e b).val - L.base i e < _ at h₃
    change _ ≤ L.length e.1.val at hu
    omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank.Links
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank

open Coloring
open scoped Classical
variable {A D : Format} (P : Bank A D) (k d w p n : ℕ)

abbrev copies := Fmt.pi (fun _ : P.Endpoint k d => Fragments.Input w p n)
def distributionCost :=
  4 * ((P.records w p n).width + 2 * (P.copies k d w p n).width) +
    Fintype.card (P.Endpoint k d) * (4 * (2 ^ max p n * (100 + (n + 4 * w + 2 * p + k + 2)) ^ 118))

theorem distribute_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (hk : ∀ i, P.depth i ≤ k) :
    Map F u L (P.records w p n) (P.intervals k d (fun _ => n))
      P.distribute (P.distributionCost k d w p n) := by
  let X := P.records w p n
  let Y := P.copies k d w p n
  let f := fun (x : X.obj) (i : P.Endpoint k d) => x i.2.val
  have hc : Circuit F X Y f (X.width + 2 * Y.width) :=
    Circuit.project (fun v => ⟨v.1.2.val, v.2⟩) fun _ _ => rfl
  let b := n + 4 * w + 2 * p + k + 2
  have hd (i : P.Endpoint k d) : Map F u L (Fragments.Input w p n) (.vec n (Intervals.span (P.localWidth k d i)))
      (Fragments.runs i.1.1.val (P.localWidth k d i)) (4 * (2 ^ max p n * (100 + b) ^ 118)) := by
    obtain ⟨s, hs, ht⟩ := Fragments.cheap F (p := p) (n := n) (w := w) (b := b) i.1.1.val
      (P.localWidth k d i) (by unfold b; have := i.1.1.isLt; omega)
      (by unfold b localWidth; have := hk i.2.val; omega)
    exact (Map.circuit hu hs).mono (by omega)
  have he := ((Map.circuit (L := L) hu hc).comp (Map.family hd))
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at he
  exact he

end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
open Coloring
open scoped Classical

variable {m m' V V' k k' d p w : ℕ} {x : Payload m V k} {y : Payload m' V' k'}
  {L : Payload.Traffic x y d} {hd : d ≤ 2 ^ p} {v : (input m m' p w).obj}

theorem Fits.left (h : Fits L hd v) (a : B m) :
    L.links.FitsLengths (.inl (x.seat.write a)) hd (v.1.1.2 a) := by
  constructor
  · rintro ⟨e, _ | _⟩ he
    · have ha := x.seat.injective (Sum.inl.inj he)
      change (L.src e).1 = a at ha
      subst a
      exact h.send e
    · exact (Sum.inr_ne_inl he).elim
  · intro j hj
    obtain ⟨e, he, he'⟩ := h.all_send a j hj
    exact ⟨(e, false), congrArg (fun a => Sum.inl (x.seat.write a)) he, he'⟩

theorem Fits.right (h : Fits L hd v) (a : B m') :
    L.links.FitsLengths (.inr (y.seat.write a)) hd (v.1.2.2 a) := by
  constructor
  · rintro ⟨e, _ | _⟩ he
    · exact (Sum.inl_ne_inr he).elim
    · have ha := y.seat.injective (Sum.inr.inj he)
      change (L.dst e).1 = a at ha
      subst a
      exact h.receive e
  · intro j hj
    obtain ⟨e, he, he'⟩ := h.all_receive a j hj
    exact ⟨(e, true), congrArg (fun a => Sum.inr (y.seat.write a)) he, he'⟩

variable (i : (P m V k m' V' k').Level (max k k') d)

theorem Fits.source (h : Fits L hd v) (e : L.links.At i) :
    address (max m m') (bits k k') false v.1.1 (post hd (L.src e.val)) =
      ((P m V k m' V' k')).codePort i (host m V k m' V' k') hd (L.links.location i (e, false)) := by
  rw [L.links.codePort_of_fits i (host m V k m' V' k') hd (e, false) _ (h.left (L.src e.val).1)]
  simp only [address, post, Equiv.apply_symm_apply, assigned_slot _ _ _ _ _ h.from_size]
  rfl

theorem Fits.destination (h : Fits L hd v) (e : L.links.At i) :
    address (max m m') (bits k k') true v.1.2 (post hd (L.dst e.val)) =
      ((P m V k m' V' k')).codePort i (host m V k m' V' k') hd (L.links.location i (e, true)) := by
  rw [L.links.codePort_of_fits i (host m V k m' V' k') hd (e, true) _ (h.right (L.dst e.val).1)]
  simp only [address, post, Equiv.apply_symm_apply, assigned_slot _ _ _ _ _ h.to_size]
  rfl

theorem Fits.active (h : Fits L hd v) (a : B (m + p)) :
    PeerLayout.active i.1.val v.1.1 a = true ↔ ∃ e : L.links.At i, post hd (L.src e.val) = a := by
  simp only [PeerLayout.active, enabled, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, he⟩
    obtain ⟨e, he₁, he₂⟩ := h.all_send _ _ hp
    have eq : post hd (L.src e) = a := (Match.rowIndex m p).symm_apply_eq.mpr (Prod.ext he₁ he₂)
    rw [← he₁, ← he₂, h.send] at hp he
    exact ⟨⟨e, Subtype.ext (Fin.ext he), hp⟩, eq⟩
  · rintro ⟨e, rfl⟩
    simp only [post, Equiv.apply_symm_apply]
    rw [h.send e.val]
    exact ⟨e.2.2, congrArg (fun i : ((P m V k m' V' k')).Level (max k k') d => i.1.val) e.2.1⟩

private theorem Fits.rows_at (h : Fits L hd v) (e : L.links.At i) (z : B 1) :
    rows (max m m') (bits k k') i.1.val v ((Match.rowIndex (m + p) 1).symm (post hd (L.src e.val), z)) =
      L.links.descriptor i (host m V k m' V' k') hd (e, decide (z ≠ 0)) := by
  have ha := (h.active i _).mpr ⟨e, rfl⟩
  simp only [rows, Equiv.apply_symm_apply, ha, h.peer e.val e.2.2, h.source i e, h.destination i e]
  by_cases hz : z = 0 <;> simp [hz, Bank.Links.descriptor, Bank.Links.opposite]

theorem Fits.correct (h : Fits L hd v) : control hd v = L.links.plan.control.2.1 := by
  funext i
  apply L.links.decoded
  · intro j hj
    let u := Match.rowIndex (m + p) 1 j
    obtain ⟨e, he⟩ := (h.active i u.1).mp hj
    have eq : (Match.rowIndex (m + p) 1).symm (post hd (L.src e.val), u.2) = j :=
      (Match.rowIndex (m + p) 1).symm_apply_eq.mpr (Prod.ext he rfl)
    exact ⟨(e, decide (u.2 ≠ 0)), eq ▸ h.rows_at i e u.2⟩
  · rintro ⟨e, _|_⟩
    · exact ⟨_, h.rows_at i e 0⟩
    · exact ⟨_, h.rows_at i e 1⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload
open Coloring Transcript

abbrev Script (m m' p w n : ℕ) :=
  Format.pair (PeerLayout.input m m' p w)
    (.pair (.vec m (.vec n (Fragments.Entry w p))) (.vec m' (.vec n (Fragments.Entry w p))))

namespace Script
variable {m V k m' V' k' d p w n : ℕ}

abbrev item (w p n : ℕ) := Format.pair (Fragments.Input w p n) (.addr w)
abbrev Out (m V k m' V' k' p w n : ℕ) :=
  Format.pair ((payloadBank m V k m' V' k').records w p n)
    (.pair (PeerLayout.input m m' p w) (Lengths m' V' k'))

def empty (w p n : ℕ) : (Fragments.Input w p n).obj :=
  (fun _ => 0, fun _ => (0, 0, 0, 0))

def pad (w p n : ℕ) : (item w p n).obj := (empty w p n, 0)

def left (v : (Script m m' p w n).obj) : (Redistribute.input m w (item w p n)).obj :=
  (v.1.1.1.1, fun i => ((v.1.1.1.2 i, v.2.1 i), v.1.1.1.1 i))

def right (v : (Script m m' p w n).obj) : (Redistribute.input m' w (item w p n)).obj :=
  (v.1.1.2.1, fun i => ((v.1.1.2.2 i, v.2.2 i), v.1.1.2.1 i))

def pack (v : (Script m m' p w n).obj) : (Out m V k m' V' k' p w n).obj :=
  let l := Redistribute.eval (V := V) (k := k) _ (pad w p n) (left v)
  let r := Redistribute.eval (V := V') (k := k') _ (pad w p n) (right v)
  (Sum.elim (fun i => (l i).1) (fun i => (r i).1), v.1, fun i => Intervals.shrink (k' + 1) (r i).2)

variable {x : Payload m V k} {y : Payload m' V' k'} {M : Traffic x y d}
    {hd : d ≤ 2 ^ p} {v : (Script m m' p w n).obj} (h : PeerLayout.Fits M hd v.1)

include h

theorem source (i : B m) : ((pack (V := V) (k := k) (V' := V') (k' := k') v)).1 (.inl (x.seat.write i)) = (v.1.1.1.2 i, v.2.1 i) := by
  have he := congrFun (Redistribute.correct x _ (pad w p n) (left v) h.from_size) (x.seat.write i)
  rw [(x.seat.valid _ _).mpr rfl] at he
  exact congrArg Prod.fst he

theorem destination (i : B m') : ((pack (V := V) (k := k) (V' := V') (k' := k') v)).1 (.inr (y.seat.write i)) = (v.1.1.2.2 i, v.2.2 i) := by
  have he := congrFun (Redistribute.correct y _ (pad w p n) (right v) h.to_size) (y.seat.write i)
  rw [(y.seat.valid _ _).mpr rfl] at he
  exact congrArg Prod.fst he

theorem empty_source (s : Slot (2 ^ m) V k) (hs : x.seat.read s = none) :
    ((pack (V := V) (k := k) (V' := V') (k' := k') v)).1 (.inl s) = empty w p n := by
  have he := congrFun (Redistribute.correct x _ (pad w p n) (left v) h.from_size) s
  rw [hs] at he
  exact congrArg Prod.fst he

theorem empty_destination (s : Slot (2 ^ m') V' k') (hs : y.seat.read s = none) :
    ((pack (V := V) (k := k) (V' := V') (k' := k') v)).1 (.inr s) = empty w p n := by
  have he := congrFun (Redistribute.correct y _ (pad w p n) (right v) h.to_size) s
  rw [hs] at he
  exact congrArg Prod.fst he

theorem lengths : ((pack (V := V) (k := k) (V' := V') (k' := k') v)).2.2 = y.lengths := by
  funext s
  have he := congrFun (Redistribute.correct y _ (pad w p n) (right v) h.to_size) s
  apply Fin.ext
  change (Redistribute.eval _ (pad w p n) (right v) s).2.val % 2 ^ (k' + 1) = y.used s
  rw [he, used]
  cases hr : y.seat.read s with
  | none => simp [pad]
  | some i =>
    change (v.1.1.2.1 i).val % 2 ^ (k' + 1) = y.length i
    rw [h.to_size, Nat.mod_eq_of_lt ((y.longest i).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))]

theorem fits (s : (payloadBank m V k m' V' k').Slot) :
    M.links.FitsLengths s hd (((pack (V := V) (k := k) (V' := V') (k' := k') v)).1 s).1 := by
  have absent (s : (payloadBank m V k m' V' k').Slot)
      (ha : ∀ a, (M.links.place a).1 ≠ s) : M.links.FitsLengths s hd (empty w p n).1 :=
    ⟨fun a h => (ha a h).elim, fun _ h => (Nat.lt_irrefl _ h).elim⟩
  rcases s with s|s
  · cases he : x.seat.read s with
    | some i => rw [(x.seat.valid _ _).mp he, source h i]; exact h.left i
    | none =>
      rw [empty_source h s he]
      apply absent
      rintro ⟨e, _|_⟩ he'
      · have hh := (x.seat.valid s (M.src e).1).mpr (Sum.inl.inj he').symm
        rw [he] at hh
        contradiction
      · exact Sum.inr_ne_inl he'
  · cases he : y.seat.read s with
    | some i => rw [(y.seat.valid _ _).mp he, destination h i]; exact h.right i
    | none =>
      rw [empty_destination h s he]
      apply absent
      rintro ⟨e, _|_⟩ he'
      · exact Sum.inl_ne_inr he'
      · have hh := (y.seat.valid s (M.dst e).1).mpr (Sum.inr.inj he').symm
        rw [he] at hh
        contradiction

end Script
end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
open Coloring
variable (F : Type) [Field F] {m m' a b p w n t : ℕ}

theorem input_bound (hm : m + p ≤ n) (hm' : m' + p ≤ n) (hw : w ≤ t) (hn : n ≤ t) :
    (input m m' p w).width ≤ 2 ^ n * (100 + t) ^ 3 := by
  let C := 2 ^ n * (100 + t) ^ 2
  have h (k : ℕ) (hk : k + p ≤ n) : (lengths k p w).width ≤ C :=
    (lengths_bound hw).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))
  have h₁ : (Column (m + p) (m' + p)).width ≤ C :=
    (Peers.bound_vec _ (by simpa using hm'.trans hn) hm).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have h₂ : C * 3 ≤ 2 ^ n * (100 + t) ^ 3 := calc
    _ ≤ C * (100 + t) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold C; rw [mul_assoc, ← pow_succ]
  unfold input
  rw [Format.width_pair, Format.width_pair]
  exact (Nat.add_le_add (Nat.add_le_add (h m hm) (h m' hm')) h₁).trans (by omega)

private def turn {R : Format} (side : B 1) (x : (Peers.desc R).obj) : (Peers.desc R).obj :=
  (x.1, if side = 0 then x.2 else (x.2.2, x.2.1))

private theorem cheap_turn (R : Format) (side : B 1) (hr : (Peers.desc R).width ≤ t) :
    Cheap F 0 t (Peers.desc R) (Peers.desc R) (turn side) 6 := by
  have x := Cheap.id F (show (Peers.desc R).width ≤ 2 ^ 0 * (100 + t) ^ 1 by simp only [pow_zero, pow_one, one_mul]; omega)
  by_cases h : side = 0
  · rw [show turn (R := R) side = id by funext x; simp [turn, h]]
    exact x.mono (by decide)
  · rw [show turn (R := R) side = fun x => (x.1, (x.2.2, x.2.1)) by funext x; simp [turn, h]]
    exact x.fst.pair (x.snd.snd.pair x.snd.fst)

private def straight (a b l : ℕ) (x : (input m m' p w).obj) (i : B (m + p)) :
    (Peers.desc (keyFmt a b p)).obj :=
  (active l x.1.1 i, address a b false x.1.1 i, address a b true x.1.2 (x.2 i))

private theorem cheap_straight (hm : m + p ≤ n) (hm' : m' + p ≤ n)
    (h : n + w + a + b + 1 ≤ t) (ht : (Peers.desc (keyFmt a b p)).width ≤ t) (l : ℕ) :
    Cheap F n t (input m m' p w) (.vec (m + p) (Peers.desc (keyFmt a b p))) (straight a b l) 130 := by
  have hw : w ≤ t := by omega
  have hn : n ≤ t := by omega
  let K := keyFmt a b p
  have hK : K.width ≤ t := by change (Peers.desc K).width ≤ t at ht; simp only [Peers.desc, Format.width_pair] at ht; omega
  have x := Cheap.id F (input_bound hm hm' hw hn)
  have old := x.fst.fst
  have flag := old.comp (Peers.lift F (cheap_active F l hw (m := m) (p := p)) hm)
  have a₁ := cheap_address F false (show m + p + w + a + b + 1 ≤ t by omega)
  have a₂ := cheap_address F true (show m' + p + w + a + b + 1 ≤ t by omega)
  have src := old.comp (Peers.lift F a₁ hm)
  have dst := x.fst.snd.comp (Peers.lift F a₂ hm')
  have remote := (dst.pair x.snd).comp (Peers.read F K hK hm' hm hn)
  have hay : Format.bit.width + (Format.pair K K).width ≤ (100 + t) ^ 2 :=
    (by rw [← Format.width_pair]; exact ht.trans (by ring_nf; omega))
  have hk' : K.width + K.width ≤ (100 + t) ^ 2 := by rw [Format.width_pair] at hay; omega
  have pair := (src.pair remote).comp (Peers.zipper F _ hm K K hk')
  have res := (flag.pair pair).comp (Peers.zipper F _ hm .bit (.pair K K) hay)
  exact res.mono (by decide)

theorem cheap_rows (hm : m + p + 1 ≤ n) (hm' : m' + p ≤ n)
    (h : n + w + a + b + 1 ≤ t) (ht : (Peers.desc (keyFmt a b p)).width ≤ t) (l : ℕ) :
    Cheap F n t (input m m' p w) (.vec (m + p + 1) (Peers.desc (keyFmt a b p))) (rows a b l) 132 := by
  have hh : m + p ≤ n := by omega
  have prep := cheap_straight F hh hm' h ht l
  let z := Match.rowIndex (m + p) 1
  have spread := Peers.reindex F (Peers.desc (keyFmt a b p)) ht hh hm (fun i => (z i).1)
  have tw := Cheap.map _ (fun i : B (m + p + 1) => cheap_turn F (keyFmt a b p) (z i).2 ht)
  have finish := Peers.lift F tw hm
  have done := (prep.comp spread).comp finish
  exact done.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout

open Coloring
open scoped Classical
variable {m V k m' V' k' d p w : ℕ}

def height (m k m' k' p : ℕ) := max m m' + bits k k' + p + 2
def size (m k m' k' p w : ℕ) :=
  let n := height m k m' k' p
  16 * (max k k' + 2) * (2 ^ n * (101 + 5 * n + w) ^ 134)

theorem count_bound (hd : d ≤ 2 ^ p) (i : (P m V k m' V' k').Level (max k k') d) :
    (P m V k m' V' k').count _ d i ≤ height m k m' k' p := by
  let K := keyFmt (max m m') (bits k k') p
  let e := ((P m V k m' V' k').codePort i (host _ _ _ _ _ _) hd).trans K.serial.toEmbedding
  have h := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_fin] at h
  have he : height m k m' k' p = K.width + 1 := by simp [K, height, keyFmt, Bank.pairCode, hostFmt]; omega
  unfold Bank.count
  apply Nat.clog_le_of_le_pow
  rw [he, pow_succ]
  have := Nat.two_pow_pos K.width
  omega

private theorem level_cost (F : Type) [Field F] (hd : d ≤ 2 ^ p)
    (i : (P m V k m' V' k').Level (max k k') d) :
    let n := height m k m' k' p
    Cheap F n (1 + 5 * n + w) (input m m' p w) (Perm ((P m V k m' V' k').count _ d i))
      (fun x => control (V := V) (k := k) (V' := V') (k' := k') hd x i) 134 := by
  intro n
  let t := 1 + 5 * n + w
  let K := keyFmt (max m m') (bits k k') p
  let q := (P m V k m' V' k').count _ d i
  have hK : K.width ≤ n := by simp [K, keyFmt, Bank.pairCode, hostFmt, n, height]; omega
  have hq : q ≤ n := count_bound hd i
  have h₁ : m + p + 1 ≤ n := by unfold n height; omega
  have h₂ : m' + p ≤ n := by unfold n height; omega
  have h₃ : n + w + max m m' + bits k k' + 1 ≤ t := by unfold t n height; omega
  have h₄ : (Peers.desc K).width ≤ t := by simp only [Peers.desc, Format.width_pair]; change 1 + (K.width + K.width) ≤ _; omega
  have gen := cheap_rows F h₁ h₂ h₃ h₄ i.1.val
  have hn : Peers.height (m + p + 1) q K ≤ n := max_le h₁ (max_le hq hK)
  have ht : Peers.width (m + p + 1) q K ≤ t := by unfold Peers.width; omega
  let tab := (P m V k m' V' k').portTable i (host _ _ _ _ _ _) hd
  have dec := (Peers.lift F (Peers.cheap_decode F (m + p + 1) K tab) hn).widen ht
  exact (gen.comp dec).mono (by decide)

private theorem broadcast {F I : Type} [Field F] [Fintype I] {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (A : Format) (X : I → Format) (f : A.obj → (Fmt.pi X).obj) (J C : ℕ)
    (hI : Fintype.card I ≤ J + 1) (hA : A.width ≤ C)
    (hslot : ∀ i : I, Map F u L A (X i) (fun x => f x i) (4 * C)) :
    Map F u L A (Fmt.pi X) f (16 * (J + 2) * C) := by
  let R := Fmt.pi (fun _ : I => A)
  have hc := Map.family hslot
  have copy : Circuit F A R (fun x _ => x) (A.width + 2 * R.width) :=
    Circuit.project (A := A) (D := R) (fun v => v.2) (fun _ _ => rfl)
  have h := ((Map.circuit (L := L) hu copy).comp hc)
  have hR : R.width ≤ (J + 1) * C := by
    simp only [R, Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul hI hA
  refine h.mono ?_
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  linarith only [hR, hA, Nat.mul_le_mul_right C hI, Nat.zero_le (J * C), Nat.zero_le C]

theorem realize {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (hd : d ≤ 2 ^ p) :
    Map F u L (input m m' p w) (S m V k m' V' k' d).peers (control hd) (size m k m' k' p w) := by
  let n := height m k m' k' p
  let t := 1 + 5 * n + w
  let C := 2 ^ n * (100 + t) ^ 134
  let A := input m m' p w
  let Z := S m V k m' V' k' d
  let I := Z.Levels
  have hslot (i : I) : Map F u L A (Perm (Z.count i))
      (fun x => control (V := V) (k := k) (V' := V') (k' := k') hd x i) (4 * C) := by
    obtain ⟨r, hr, hb⟩ := level_cost F hd i (w := w)
    change _ + _ + r ≤ C at hb
    have H := Map.circuit (L := L) hu hr
    have ht : r ≤ C := (Nat.le_add_left _ _).trans hb
    exact H.mono (Nat.mul_le_mul_left 4 ht)
  have hI : Fintype.card I ≤ max k k' + 1 := by
    let f : Z.Levels → Fin (max k k' + 1) := fun i => i.1
    have hf : Function.Injective f := Subtype.val_injective
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hA : A.width ≤ C := by
    unfold A C
    refine (input_bound (n := n) (t := t) (by unfold n height; omega)
      (by unfold n height; omega) (by unfold t; omega) (by unfold t; omega)).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have he : size m k m' k' p w = 16 * (max k k' + 2) * C := by
    unfold size
    dsimp only
    rw [show 101 + 5 * height m k m' k' p + w = 100 + t by unfold t n; omega]
  rw [he]
  have done := broadcast (F := F) (L := L) hu A (fun i : I => Perm (Z.count i))
    (control (m := m) (m' := m') (V := V) (k := k) (V' := V') (k' := k') (w := w) hd) (max k k') C hI hA hslot
  dsimp only [I, Z, A] at done
  unfold Channels.peers
  exact done

theorem size_le {t : ℕ} (hm : max m m' ≤ t) (hk : max k k' ≤ t)
    (hp : p ≤ t) (hw : w ≤ t) :
    size m k m' k' p w ≤ 2 ^ (max m m' + p) * (100 + t) ^ 274 := by
  let n := height m k m' k' p
  let a := 100 + t
  have hb : 2 ^ bits k k' ≤ 2 * (max k k' + 1) := Transcript.pow_clog_le_twice (by omega)
  have hc := Nat.lt_two_pow_self (n := bits k k')
  have hn : n ≤ 4 * t + 4 := by unfold n height; omega
  have hu : 101 + 5 * n + w ≤ a ^ 2 := by unfold a; ring_nf; omega
  have hv : 16 * (max k k' + 2) ≤ a ^ 2 := by unfold a; ring_nf; omega
  have ha : 2 ^ (bits k k' + 2) ≤ a ^ 4 := by
    have hh : 2 ^ bits k k' * 4 ≤ a ^ 2 := by unfold a; ring_nf; omega
    rw [pow_add]
    exact hh.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have he : 2 ^ n = 2 ^ (max m m' + p) * 2 ^ (bits k k' + 2) := by
    rw [← pow_add]; congr 1; unfold n height; omega
  change 16 * (max k k' + 2) * (2 ^ n * (101 + 5 * n + w) ^ 134) ≤ _
  rw [he]
  calc
    _ ≤ a ^ 2 * ((2 ^ (max m m' + p) * a ^ 4) * (a ^ 2) ^ 134) :=
      Nat.mul_le_mul hv (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.pow_le_pow_left hu 134))
    _ = _ := by rw [← pow_mul, mul_assoc _ (a ^ 4), mul_left_comm, ← pow_add, ← pow_add]

end OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script

open Coloring PeerLayout
open scoped Classical
variable {m V k m' V' k' d p w n : ℕ} (hd : d ≤ 2 ^ p)

private def prepare : (Out m V k m' V' k' p w n).obj →
    ((S m V k m' V' k' d).shortControl (fun _ => n)).obj :=
  Prod.map (P m V k m' V' k').distribute (Prod.map (PeerLayout.control hd) mask)

def command : (Out m V k m' V' k' p w n).obj → (S m V k m' V' k' d).control.obj :=
  (S m V k m' V' k' d).expandControl (fun _ => n) (fun _ => id)
    ((P m V k m' V' k').sentinel (max k k') d) ∘ prepare hd

private def setupCost (m V k m' V' k' d p w n : ℕ) :=
  (P m V k m' V' k').distributionCost (max k k') d w p n +
    (PeerLayout.size m k m' k' p w + 8000 * (k' + 2) * (Fmt.payload m' V' k').width)

def commandCost (m V k m' V' k' d p w n : ℕ) :=
  setupCost m V k m' V' k' d p w n + (S m V k m' V' k' d).expandCost (fun _ => n)

private theorem setup_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) :
    Map F u L (Out m V k m' V' k' p w n) ((S m V k m' V' k' d).shortControl (fun _ => n))
      (prepare hd) (setupCost m V k m' V' k' d p w n) := by
  let b := P m V k m' V' k'
  have hk (i : b.Slot) : b.depth i ≤ max k k' := by
    rcases i with i | i
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_left _ _)
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_right _ _)
  have ha := b.distribute_net (max k k') d w p n (F := F) (L := L) hu hk
  have hp := PeerLayout.realize (F := F) (L := L) (m := m) (m' := m') (V := V) (V' := V')
    (k := k) (k' := k') (w := w) hu hd
  have hm := mask_net (F := F) (L := L) (m := m') (V := V') (k := k') hu
  have h := ha.par (hp.par hm)
  intro a b i j
  exact h a b i j

theorem command_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) :
    Map F u L (Out m V k m' V' k' p w n) (S m V k m' V' k' d).control
      (command hd) (commandCost m V k m' V' k' d p w n) := by
  have h := setup_net (m := m) (m' := m') (V := V) (V' := V') (k := k) (k' := k')
    (w := w) (n := n) hd (F := F) (L := L) hu
  have he := (S m V k m' V' k' d).expand_control (fun _ => n) (F := F) (L := L) hu
    (fun _ => id) ((P m V k m' V' k').sentinel (max k k') d)
  exact h.comp he

variable {x : Payload m V k} {y : Payload m' V' k'} (M : Traffic x y d)

theorem represents {q : (Script m m' p w n).obj} (hq : PeerLayout.Fits M hd q.1)
    (h : M.links.Pieces hd (pack q).1) : M.links.Represents (command hd (pack q)) := by
  have hm : mask (pack (V := V) (k := k) (V' := V') (k' := k') q).2.2 = M.links.pad := by
    rw [Script.lengths hq]
    exact funext y.mask_eq
  have he : prepare hd (pack q) = ((P m V k m' V' k').distribute (pack q).1, M.links.plan.control.2) :=
    Prod.ext rfl (Prod.ext hq.correct hm)
  rw [command, Function.comp_apply, he]
  exact Bank.Links.Runs.represents (fun _ => n) M.links _ h.runs

end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
open Coloring Transcript

abbrev first (m m' p w n : ℕ) :=
  Format.pair (.pair (Redistribute.input m w (item w p n)) (Redistribute.input m' w (item w p n)))
    (PeerLayout.input m m' p w)

abbrev moved (m V k m' V' k' p w n : ℕ) :=
  Format.pair (.pair (Redistribute.output m V k (item w p n)) (Redistribute.output m' V' k' (item w p n)))
    (PeerLayout.input m m' p w)

abbrev staged (m V k m' V' k' p w n : ℕ) :=
  Format.pair ((payloadBank m V k m' V' k').records w p n)
    (.pair (PeerLayout.input m m' p w) (Fmt.pi (fun _ : Slot (2 ^ m') V' k' => .addr w)))

variable {F : Type} [Field F] {m V k m' V' k' p w n : ℕ}

private def firstPin : (first m m' p w n).pins → (Script m m' p w n).pins
  | .inr j => .inl j
  | .inl (.inl (.inl j)) => .inl (.inl (.inl (.inl j)))
  | .inl (.inl (.inr (i, .inl (.inl j)))) => .inl (.inl (.inl (.inr (i, j))))
  | .inl (.inl (.inr (i, .inl (.inr j)))) => .inr (.inl (i, j))
  | .inl (.inl (.inr (i, .inr j))) => .inl (.inl (.inl (.inl (i, j))))
  | .inl (.inr (.inl j)) => .inl (.inl (.inr (.inl j)))
  | .inl (.inr (.inr (i, .inl (.inl j)))) => .inl (.inl (.inr (.inr (i, j))))
  | .inl (.inr (.inr (i, .inl (.inr j)))) => .inr (.inr (i, j))
  | .inl (.inr (.inr (i, .inr j))) => .inl (.inl (.inr (.inl (i, j))))

private theorem first_net :
    Circuit F (Script m m' p w n) (first m m' p w n) (fun x => ((left x, right x), x.1))
      ((Script m m' p w n).width + 2 * (first m m' p w n).width) := by
  apply Circuit.project firstPin
  rintro x (((j | ⟨i, (t|t)|t⟩) | (j | ⟨i, (t|t)|t⟩)) | j) <;> rfl

private def stage (x : (moved m V k m' V' k' p w n).obj) :
    (staged m V k m' V' k' p w n).obj :=
  (Sum.elim (fun i => (x.1.1 i).1) (fun i => (x.1.2 i).1), x.2, fun i => (x.1.2 i).2)

private def stagePin : (staged m V k m' V' k' p w n).pins → (moved m V k m' V' k' p w n).pins
  | .inl ⟨.inl s, j⟩ => .inl (.inl ⟨s, .inl j⟩)
  | .inl ⟨.inr s, j⟩ => .inl (.inr ⟨s, .inl j⟩)
  | .inr (.inl j) => .inr j
  | .inr (.inr ⟨s, j⟩) => .inl (.inr ⟨s, .inr j⟩)

private theorem stage_net :
    Circuit F (moved m V k m' V' k' p w n) (staged m V k m' V' k' p w n) stage
      ((moved m V k m' V' k' p w n).width + 2 * (staged m V k m' V' k' p w n).width) := by
  apply Circuit.project stagePin
  rintro x (⟨s|s, j⟩|j|⟨s, j⟩) <;> rfl

variable {u v c c' : ℕ} {L : Set (Table F)}

def rawCost (m V k m' V' k' p w n v c c' : ℕ) :=
  4 * ((Script m m' p w n).width + 2 * (first m m' p w n).width) +
  (Redistribute.cost m k w v c + Redistribute.cost m' k' w v c' + 4 * (PeerLayout.input m m' p w).width) +
  4 * ((moved m V k m' V' k' p w n).width + 2 * (staged m V k m' V' k' p w n).width) +
  (4 * ((payloadBank m V k m' V' k').records w p n).width +
    (4 * (PeerLayout.input m m' p w).width + Fintype.card (Slot (2 ^ m') V' k') * (4 * (100 + (w + k' + 1)) ^ 2)))

theorem build (hu : 3 ≤ u) (ht : Radix.Tag F m v c) (ht' : Radix.Tag F m' v c')
    (ha : (item w p n).width ≤ v) :
    Map F u L (Script m m' p w n) (Out m V k m' V' k' p w n) pack (rawCost m V k m' V' k' p w n v c c') := by
  let mid := PeerLayout.input m m' p w
  have peer := Map.circuit (L := L) hu (Circuit.id F mid)
  have entries := Map.circuit (L := L) hu (Circuit.id F ((payloadBank m V k m' V' k').records w p n))
  obtain ⟨r, hr, hb⟩ := Intervals.cheap_shrink F (show w ≤ w + k' + 1 by omega) (show k' + 1 ≤ w + k' + 1 by omega)
  have hs := (Map.circuit (L := L) hu hr).mono (n := 4 * (100 + (w + k' + 1)) ^ 2) (by omega)
  have hall := Map.family (fun _ : Slot (2 ^ m') V' k' => hs)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hall
  have r₁ := Redistribute.realize (L := L) (V := V) (k := k) (w := w) hu ht _ ha (pad w p n)
  have r₂ := Redistribute.realize (L := L) (V := V') (k := k') (w := w) hu ht' _ ha (pad w p n)
  have pre := Map.circuit (L := L) hu (first_net (F := F) (m := m) (m' := m') (p := p) (w := w) (n := n))
  have rows := pre.comp ((r₁.par r₂).par peer)
  have after := rows.comp (Map.circuit hu stage_net)
  have result := after.comp (entries.par (peer.par hall))
  exact result

end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open OAI.LinearAlgebra.TensorSpectrum

structure Row (f g : ℕ → ℝ) (m : ℕ) : Prop where
  pos : ∀ n, 0 < f n
  dec : Antitone (rowDifference f)
  trip : ∀ n, 2 * f n + g n ≤ f (3 * n + m + 2)

variable {f g : ℕ → ℝ} {m n : ℕ}

private theorem Row.slope (h : Row f g m) (n : ℕ) :
    (f n + g n) / (2 * (n : ℝ) + m + 2) ≤ rowDifference f n := by
  have h₁ := (row_secant_bounds f h.dec n (2 * n + m + 2)).1
  rw [show n + (2 * n + m + 2) = 3 * n + m + 2 by omega] at h₁
  push_cast at h₁
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [h.trip n]

private theorem Row.increase (h : Row f g m) {L : ℝ} (hL : L ≤ rowDifference f n)
    {j k : ℕ} (hk : j + k ≤ n) : f j + k * L ≤ f (j + k) := by
  refine le_trans ?_ (row_secant_bounds f h.dec j k).2
  gcongr
  exact hL.trans (h.dec hk)

private theorem log_increase {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ Real.log y - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [sub_div, div_self hy.ne']
  linarith

theorem paired_secants (hf : Row f g m) (hg : Row g f m) (j k b c : ℕ)
    (hb : 0 < b) (hc : 0 < c) :
    4 / (m + (j + b) + (k + c) + 2 : ℕ) ≤
      (Real.log (f (j + b)) - Real.log (f j)) / b +
      (Real.log (g (k + c)) - Real.log (g k)) / c := by
  let N := (j + b) + (k + c)
  let L := (f N + g N) / (2 * (N : ℝ) + m + 2)
  have hL : 0 < L := div_pos (add_pos (hf.pos _) (hg.pos _)) (by positivity)
  have hLf : L ≤ rowDifference f N := hf.slope N
  have hLg : L ≤ rowDifference g N := by
    rw [show L = (g N + f N) / (2 * (N : ℝ) + m + 2) by unfold L; rw [add_comm (g N)]]
    exact hg.slope N
  let X := f (j + b)
  let Y := g (k + c)
  have hX : 0 < X := hf.pos _
  have hY : 0 < Y := hg.pos _
  have hsum : X + Y ≤ (m + (j + b) + (k + c) + 2 : ℕ) * L := by
    have h₁ := hf.increase hLf (j := j + b) (k := k + c) le_rfl
    have h₂ := hg.increase hLg (j := k + c) (k := j + b) (by unfold N; omega)
    rw [add_comm (k + c)] at h₂
    have he : L * (2 * (N : ℝ) + m + 2) = f N + g N := div_mul_cancel₀ _ (by positivity)
    unfold N at he
    unfold X Y
    push_cast at *
    linarith
  have part {f g : ℕ → ℝ} (h : Row f g m) (hf' : L ≤ rowDifference f N)
      {j b : ℕ} (hb : 0 < b) (hN : j + b ≤ N) :
      L / f (j + b) ≤ (Real.log (f (j + b)) - Real.log (f j)) / b := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (by linarith [h.increase hf' hN]) (h.pos _).le).trans
      (log_increase (h.pos j) (h.pos (j + b)))
  calc
    _ ≤ 4 * L / (X + Y) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    _ ≤ L / X + L / Y := by
      field_simp
      nlinarith [sq_nonneg (X - Y)]
    _ ≤ _ := add_le_add (part hf hLf hb (by unfold N; omega))
      (part hg hLg hc (by unfold N; omega))

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

def load (a b c x y z : ℝ) : ℝ := x * (a + b) + y * (a + c) + z * (b + c)

def dStar (x y z : ℝ) : ℝ := x + y + z - x * y * z / (x * y + y * z + z * x)

def area (a b c : ℝ) : ℝ := max (a + b) (max (a + c) (b + c))

variable {a b c x y z s t u : ℝ}

private theorem cauchy (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : s + t + u = 1) :
    x * y * z / (x * y + y * z + z * x) ≤ x * s ^ 2 + y * t ^ 2 + z * u ^ 2 := by
  rcases eq_or_lt_of_le (by positivity : 0 ≤ x * y + y * z + z * x) with h | h
  · rw [← h, div_zero]
    positivity
  apply (div_le_iff₀ h).2
  have h' : 0 ≤ z * (x * s - y * t) ^ 2 + y * (x * s - z * u) ^ 2 + x * (y * t - z * u) ^ 2 := by positivity
  calc
    _ = x * y * z * (s + t + u) ^ 2 := by rw [hs]; ring
    _ ≤ _ := by linarith only [h']

theorem dStar_pos (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < dStar x y z := by
  have := cauchy hx.le hy.le hz.le (show (1 : ℝ) + 0 + 0 = 1 by norm_num)
  unfold dStar
  linarith

private theorem dStar_cycle (x y z : ℝ) : dStar z x y = dStar x y z := by
  unfold dStar
  ring

private theorem load_cycle (a b c x y z : ℝ) : load b c a z x y = load a b c x y z := by
  unfold load
  ring

private theorem area_cycle (a b c : ℝ) : area b c a = area a b c := by
  unfold area
  simp only [add_comm, max_comm, max_left_comm]

structure Polar (a b c v : ℝ) : Prop where
  area_le : area a b c ≤ v
  bound : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → load a b c x y z ≤ v * dStar x y z
  achieves : area a b c < v → ∃ x y z : ℝ,
    0 < x ∧ 0 < y ∧ 0 < z ∧ load a b c x y z = v * dStar x y z

private theorem Polar.rotate {v : ℝ} (h : Polar b c a v) : Polar a b c v := by
  refine ⟨(area_cycle a b c).symm.trans_le h.area_le, ?_, ?_⟩
  · intro x y z hx hy hz
    simpa only [load_cycle a b c, dStar_cycle x y z] using h.bound z x y hz hx hy
  · intro hlt
    obtain ⟨z, x, y, hz, hx, hy, he⟩ := h.achieves ((area_cycle a b c).trans_lt hlt)
    exact ⟨x, y, z, hx, hy, hz, by rwa [load_cycle a b c, dStar_cycle x y z] at he⟩

private theorem certificate {v : ℝ} (hv : 0 ≤ v) (hs : s + t + u = 1)
    (h₁ : a + b ≤ v * (1 - s ^ 2)) (h₂ : a + c ≤ v * (1 - t ^ 2))
    (h₃ : b + c ≤ v * (1 - u ^ 2)) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    load a b c x y z ≤ v * dStar x y z := by
  calc
    _ ≤ x * (v * (1 - s ^ 2)) + y * (v * (1 - t ^ 2)) + z * (v * (1 - u ^ 2)) := by
      unfold load
      gcongr
    _ = v * (x + y + z - (x * s ^ 2 + y * t ^ 2 + z * u ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (cauchy hx hy hz hs) _) hv

private theorem optimizer {v : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (hsum : s + t + u = 1) (h₁ : a + b = v * (1 - s ^ 2))
    (h₂ : a + c = v * (1 - t ^ 2)) (h₃ : b + c = v * (1 - u ^ 2)) :
    load a b c s⁻¹ t⁻¹ u⁻¹ = v * dStar s⁻¹ t⁻¹ u⁻¹ := by
  have he : s⁻¹ * t⁻¹ * u⁻¹ / (s⁻¹ * t⁻¹ + t⁻¹ * u⁻¹ + u⁻¹ * s⁻¹) = 1 := by
    field_simp
    linarith
  rw [load, h₁, h₂, h₃, dStar, he]
  have hr (p : ℝ) (hp : 0 < p) : p⁻¹ * (v * (1 - p ^ 2)) = v * (p⁻¹ - p) := by field_simp
  rw [hr s hs, hr t ht, hr u hu, ← hsum]
  ring

private theorem polar_ordered (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hca : c ≤ a) (hcb : c ≤ b) : Polar a b c (benchmark a b c) := by
  have hM : area a b c = a + b := max_eq_left (max_le (by linarith) (by linarith))
  by_cases h : (a + b) * c ≤ a * b
  · have he : benchmark a b c = a + b := by simp [benchmark, max_eq_right (sub_nonpos.mpr h)]
    rw [he]
    refine ⟨hM.le, ?_, fun h' => (hM.ge.not_gt h').elim⟩
    intro x y z hx hy hz
    refine certificate (s := 0) (t := b / (a + b)) (u := a / (a + b))
      (by positivity) ?_ (by simp) ?_ ?_ hx hy hz
    · field_simp; ring
    · field_simp; nlinarith only [h]
    · field_simp; nlinarith only [h]
  · have h' : a * b < (a + b) * c := lt_of_not_ge h
    let K := a * b + a * c + b * c
    have hK : 0 < K := by unfold K; positivity
    let v := K ^ 2 / (4 * a * b * c)
    have hv : 0 < v := by unfold v; positivity
    have he : benchmark a b c = v := by
      rw [benchmark, max_eq_left (sub_nonneg.mpr h'.le)]
      unfold v K
      field_simp
      ring
    rw [he]
    let s := 1 - 2 * a * b / K
    let t := 1 - 2 * a * c / K
    let u := 1 - 2 * b * c / K
    have hs : 0 < s := sub_pos.mpr ((div_lt_one hK).2 (by unfold K; linarith))
    have ht : 0 < t := sub_pos.mpr ((div_lt_one hK).2 (by unfold K; nlinarith))
    have hu : 0 < u := sub_pos.mpr ((div_lt_one hK).2 (by unfold K; nlinarith))
    have hsum : s + t + u = 1 := by unfold s t u; field_simp; unfold K; ring
    have h₁ : a + b = v * (1 - s ^ 2) := by unfold v s; field_simp; unfold K; ring
    have h₂ : a + c = v * (1 - t ^ 2) := by unfold v t; field_simp; unfold K; ring
    have h₃ : b + c = v * (1 - u ^ 2) := by unfold v u; field_simp; unfold K; ring
    refine ⟨?_, fun _ _ _ => certificate hv.le hsum h₁.le h₂.le h₃.le, fun _ =>
      ⟨s⁻¹, t⁻¹, u⁻¹, by positivity, by positivity, by positivity,
        optimizer hs ht hu hsum h₁ h₂ h₃⟩⟩
    rw [hM, ← he, benchmark]
    exact le_add_of_nonneg_right (by positivity)

theorem polar (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Polar a b c (U a b c) := by
  unfold U
  split_ifs with h h'
  · exact polar_ordered ha hb hc (le_min_iff.mp h).1 (le_min_iff.mp h).2
  · rw [min_eq_left h'] at h
    exact (polar_ordered hb hc ha h' (le_of_not_ge h)).rotate
  · rw [min_eq_right (le_of_not_ge h')] at h
    exact (polar_ordered hc ha hb (le_of_not_ge h) (le_of_not_ge h')).rotate.rotate

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral

def tensor (K : Type) [Field K] (i j k : ℕ) : Tensor K (Fin 3) :=
  Tensor.wire K 0 1 i * Tensor.wire K 0 2 j * Tensor.wire K 1 2 k

theorem tensor_power (K : Type) [Field K] (i j k t : ℕ) :
    tensor K (i ^ t) (j ^ t) (k ^ t) = (tensor K i j k) ^ t := by
  induction t with
  | zero => simp [tensor, Tensor.wire, Tensor.shared_one]
  | succ t ih =>
    rw [pow_succ, pow_succ, pow_succ, pow_succ, ← ih]
    simp only [tensor, Tensor.wire, Tensor.shared_mul]
    exact (congrArg (· * _) (mul_mul_mul_comm _ _ _ _)).trans (mul_mul_mul_comm _ _ _ _)

variable {K L : Type} [Field K] [Field L]

theorem tensor_map (φ : K →+* L) (i j k : ℕ) :
    Tensor.map φ (tensor K i j k) = tensor L i j k := by
  have hw (a b : Fin 3) (n : ℕ) : Tensor.map φ (Tensor.wire K a b n) = Tensor.wire L a b n := by
    apply Tensor.ofRaw_eq
    refine Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s x => ?_
    change Fin n at i x
    change φ (if x = Raw.port {a, b} s i then 1 else 0) =
      if x = Raw.port {a, b} s i then 1 else 0
    split <;> simp
  rw [tensor, tensor, map_mul, map_mul, hw, hw, hw]

abbrev rawWires (K : Type) [Field K] (i j k : ℕ) : Raw K (Fin 3) :=
  Raw.wire K 0 1 i * Raw.wire K 0 2 j * Raw.wire K 1 2 k

variable {i j k r : ℕ}

theorem coeff_wires (x : Fin 3 → (Fin i × Fin j) × Fin k) :
    (rawWires K i j k).coeff x =
      if (x 0).2.val = 0 ∧ (x 1).1.2.val = 0 ∧ (x 2).1.1.val = 0 then
        if (x 1).1.1 = (x 0).1.1 ∧ (x 1).2 = (x 2).2 ∧ (x 2).1.2 = (x 0).1.2 then 1 else 0
      else 0 := by
  change (∑ t : (Fin i × Fin j) × Fin k, ∏ s : Fin 3,
    ((if (x s).1.1 = Raw.port {0, 1} s t.1.1 then 1 else 0) *
      (if (x s).1.2 = Raw.port {0, 2} s t.1.2 then 1 else 0) *
      (if (x s).2 = Raw.port {1, 2} s t.2 then 1 else 0) : K)) = _
  rw [Fintype.sum_eq_single ((x 0).1, (x 1).2)]
  · simp [Fin.prod_univ_three, Raw.port]
    simp only [Fin.ext_iff]
    grind
  · intro t ht
    simp [Fin.prod_univ_three, Raw.port]
    grind

theorem tensor_le_iff (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    tensor K i j k ≤ (r : Tensor K (Fin 3)) ↔ RankLE K i j k r := by
  rw [← Tensor.diag_fin]
  change (∃ A : Fin 3 → (Fin i × Fin j) × Fin k → Fin r → K,
    ∀ x : Fin 3 → (Fin i × Fin j) × Fin k,
      (rawWires K i j k).coeff x =
        ∑ l : Fin r, ∏ s, ∑ y : Fin r, A s (x s) y * if y = l then 1 else 0) ↔ _
  simp only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', Fin.prod_univ_three, coeff_wires]
  constructor
  · rintro ⟨A, hA⟩
    let X (x : Pos i k) := ((x.1, (⟨0, hj⟩ : Fin j)), x.2)
    let Y (y : Pos k j) := (((⟨0, hi⟩ : Fin i), y.2), y.1)
    let Z (z : Pos i j) := (z, (⟨0, hk⟩ : Fin k))
    refine ⟨fun l x => A 1 (X x) l, fun l y => A 2 (Y y) l, fun l z => A 0 (Z z) l, ?_⟩
    intro x y z
    have ha := (hA ![Z z, X x, Y y]).symm
    simp [X, Y, Z, mul_assoc, mul_comm] at ha ⊢
    exact ha
  · rintro ⟨a, b, c, h⟩
    refine ⟨![fun p l => if p.2.val = 0 then c l p.1 else 0,
      fun p l => if p.1.2.val = 0 then a l (p.1.1, p.2) else 0,
      fun p l => if p.1.1.val = 0 then b l (p.2, p.1.2) else 0], ?_⟩
    intro x
    by_cases h₀ : (x 0).2.val = 0
    swap; · simp [h₀]
    by_cases h₁ : (x 1).1.2.val = 0
    swap; · simp [h₁]
    by_cases h₂ : (x 2).1.1.val = 0
    swap; · simp [h₂]
    simpa [h₀, h₁, h₂, mul_assoc, mul_comm, mul_left_comm] using
      (h ((x 1).1.1, (x 1).2) ((x 2).2, (x 2).1.2) (x 0).1).symm

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {P : ℝ → ℝ → ℝ → Prop}

structure Support (F : Type*) [Field F] (P : ℝ → ℝ → ℝ → Prop) : Prop where
  nonneg : ∀ {x y z}, P x y z → 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z
  bound : ∀ {a b c x y z}, 0 ≤ a → 0 ≤ b → 0 ≤ c → P x y z →
    load a b c x y z ≤ exponent F a b c
  attains : ∀ {a b c}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∃ x y z, P x y z ∧ load a b c x y z = exponent F a b c

def DiagonalBound (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ x y z, P x y z → dStar x y z ≤ 1

def Propagation (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  (∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ P x y z ∧ dStar x y z = 1) →
  ∀ x y z, 0 < x → 0 < y → 0 < z →
    P (x / dStar x y z) (y / dStar x y z) (z / dStar x y z)

private theorem boundary {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : dStar x y z ≤ 1) (h' : x = 0 ∨ y = 0 ∨ z = 0) :
    load a b c x y z ≤ area a b c := by
  have hsum : x + y + z ≤ 1 := by
    rcases h' with h' | h' | h' <;> simpa [dStar, h'] using h
  let M := area a b c
  have h₁ : a + b ≤ M := le_max_left _ _
  have h₂ : a + c ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : b + c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  calc
    _ ≤ x * M + y * M + z * M := by unfold load; gcongr
    _ = (x + y + z) * M := by ring
    _ ≤ M := mul_le_of_le_one_left (by linarith) hsum

theorem upper_of_diagonal (hs : Support F P) (hd : DiagonalBound P)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    exponent F a b c ≤ U a b c := by
  have h := polar ha hb hc
  have hU : 0 ≤ U a b c := (add_pos ha hb).le.trans ((le_max_left _ _).trans h.area_le)
  obtain ⟨x, y, z, hP, he⟩ := hs.attains ha.le hb.le hc.le
  obtain ⟨hx, hy, hz⟩ := hs.nonneg hP
  exact he.ge.trans ((h.bound _ _ _ hx hy hz).trans
    (mul_le_of_le_one_right hU (hd x y z hP)))

theorem rigidity_of_contact (hs : Support F P) (hd : DiagonalBound P)
    (hp : Propagation P) : Rigidity F := by
  by_cases ht : ∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ P x y z ∧ dStar x y z = 1
  · left
    intro a b c ha hb hc
    refine le_antisymm (upper_of_diagonal hs hd ha hb hc) ?_
    by_cases h : area a b c < U a b c
    · obtain ⟨x, y, z, hx, hy, hz, he⟩ := (polar ha hb hc).achieves h
      have hh := hs.bound ha.le hb.le hc.le (hp ht x y z hx hy hz)
      let D := dStar x y z
      have hD : 0 < D := dStar_pos hx hy hz
      calc
        U a b c = load a b c x y z / D := (eq_div_iff hD.ne').2 he.symm
        _ = load a b c (x / D) (y / D) (z / D) := by unfold load; ring
        _ ≤ _ := hh
    · exact (le_of_not_gt h).trans (bounds F ha.le hb.le hc.le).1
  · right
    intro a b c ha hb hc hactive
    obtain ⟨x, y, z, hP, he⟩ := hs.attains ha.le hb.le hc.le
    obtain ⟨hx, hy, hz⟩ := hs.nonneg hP
    have hD := hd x y z hP
    rw [← he]
    by_cases h' : x = 0 ∨ y = 0 ∨ z = 0
    · exact (boundary ha hb hx hy hz hD h').trans_lt hactive
    push Not at h'
    have hD' : dStar x y z < 1 := lt_of_le_of_ne hD fun he =>
      ht ⟨x, y, z, hx.lt_of_ne' h'.1, hy.lt_of_ne' h'.2.1, hz.lt_of_ne' h'.2.2, hP, he⟩
    exact ((polar ha hb hc).bound _ _ _ hx hy hz).trans_lt
      (mul_lt_of_lt_one_right ((add_pos ha hb).trans_le (le_max_left _ _) |>.trans hactive) hD')

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral
open scoped NNReal

variable {F : Type} [Field F]

abbrev Point (F : Type) [Field F] := Tensor F (Fin 3) →+* ℝ≥0

def dist (f : Point F) : Fin 3 → Fin 3 → ℝ := Tensor.dist (NNReal.toRealHom.comp f)

def score (f : Point F) (a b c : ℝ) : ℝ :=
  a * dist f 0 1 + b * dist f 0 2 + c * dist f 1 2

def Prices (F : Type) [Field F] (x y z : ℝ) : Prop :=
  ∃ f : Point F, Monotone f ∧ dist f 0 1 = x + y ∧ dist f 0 2 = x + z ∧ dist f 1 2 = y + z

variable {f : Point F} {x y z a b c : ℝ}

theorem mono_real (hf : Monotone f) : Monotone (NNReal.toRealHom.comp f) :=
  fun _ _ h => NNReal.coe_le_coe.mpr (hf h)

theorem dist_bounds (hf : Monotone f) (i j : Fin 3) : 0 ≤ dist f i j ∧ dist f i j ≤ 1 :=
  ⟨Tensor.dist_nonneg _ (mono_real hf) i j, Tensor.dist_le_one _ (mono_real hf) i j⟩

theorem Prices.nonneg (h : Prices F x y z) : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  obtain ⟨f, hf, h₁, h₂, h₃⟩ := h
  have tri (i j k : Fin 3) : dist f i k ≤ dist f i j + dist f j k :=
    Tensor.dist_triangle _ (mono_real hf) i j k
  have comm (i j : Fin 3) : dist f i j = dist f j i := Tensor.dist_comm _ i j
  refine ⟨?_, ?_, ?_⟩
  · linarith [tri 1 0 2, comm 1 0]
  · linarith [tri 0 1 2]
  · linarith [tri 0 2 1, comm 2 1]

theorem Prices.score (h : Prices F x y z) :
    ∃ f : Point F, Monotone f ∧ load a b c x y z = score f a b c := by
  obtain ⟨f, hf, h₁, h₂, h₃⟩ := h
  refine ⟨f, hf, ?_⟩
  rw [Rectangle.score, load, h₁, h₂, h₃]
  ring

theorem score_eq_load (hf : Monotone f) :
    ∃ x y z, Prices F x y z ∧ load a b c x y z = score f a b c := by
  let p := (dist f 0 1 + dist f 0 2 + dist f 1 2) / 2
  refine ⟨p - dist f 1 2, p - dist f 0 2, p - dist f 0 1, ⟨f, hf, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp only [p, load, score]; ring

private theorem nonempty_points (F : Type) [Field F] :
    (Spectrum.points (Tensor F (Fin 3))).Nonempty := by
  obtain ⟨f, hf, _⟩ := Spectrum.extension Tensor.add_le_add_right Tensor.mul_le_mul_left
    Tensor.zero_le Tensor.one_le Tensor.exists_bound (Nat.castRingHom (Tensor F (Fin 3)))
    (Nat.castRingHom ℝ≥0) (fun m n h => Nat.cast_le.mpr ((Tensor.natCast_le_iff m n).mp h))
  exact ⟨f, f, hf, rfl⟩

theorem maximum_score (F : Type) [Field F] (a b c : ℝ) :
    ∃ f : Point F, Monotone f ∧ ∀ g : Point F, Monotone g → score g a b c ≤ score f a b c := by
  let P := Spectrum.points (Tensor F (Fin 3))
  let d (i j : Fin 3) (g : Tensor F (Fin 3) → ℝ≥0) :=
    Real.log (g (Tensor.wire F i j 2)) / Real.log 2
  have hd (i j : Fin 3) : ContinuousOn (d i j) P := by
    apply ContinuousOn.div_const
    have hc : Continuous (fun g : Tensor F (Fin 3) → ℝ≥0 => (g (Tensor.wire F i j 2) : ℝ)) := by fun_prop
    apply ContinuousOn.log hc.continuousOn
    rintro _ ⟨g, hg, rfl⟩
    have h : 1 ≤ g (Tensor.wire F i j 2) := by
      simpa using hg (Tensor.one_le_wire F i j (n := 2) (by decide))
    exact ne_of_gt (show (0 : ℝ) < g (Tensor.wire F i j 2) by positivity)
  have ht : ContinuousOn (fun g => a * d 0 1 g + b * d 0 2 g + c * d 1 2 g) P :=
    (((hd 0 1).const_mul a).add ((hd 0 2).const_mul b)).add ((hd 1 2).const_mul c)
  obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ :=
    (Spectrum.compact_points Tensor.exists_bound).exists_isMaxOn (nonempty_points F) ht
  exact ⟨f, hf, fun g hg => h ⟨g, hg, rfl⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Finset

variable {F : Type*} [Field F] {ι : Type}

variable {s : Set (ι → F)} {x : ι → F}

private theorem ZClosure.evaluate (h : ZClosure s x) {κ : Type} [Fintype κ]
    (p : κ → MvPolynomial ι F) :
    ∃ d : ℕ, d ≤ Fintype.card κ ∧ ∃ (y : Fin d → ι → F) (c : Fin d → F),
      (∀ t, y t ∈ s) ∧ ∀ i, MvPolynomial.eval x (p i) = ∑ t, c t * MvPolynomial.eval (y t) (p i) := by
  classical
  let v (z : ι → F) i := MvPolynomial.eval z (p i)
  let W := Submodule.span F (v '' s)
  have hx : v x ∈ W := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
    intro φ hφ
    let q := ∑ i, MvPolynomial.C (φ (Pi.basisFun F κ i)) * p i
    have eqn (z : ι → F) : φ (v z) = MvPolynomial.eval z q := by
      rw [← (Pi.basisFun F κ).sum_repr (v z), map_sum]
      simp only [map_smul, Pi.basisFun_repr, smul_eq_mul, q, map_sum, map_mul, MvPolynomial.eval_C,
        v, mul_comm]
    rw [eqn]
    apply h
    intro z hz
    rw [← eqn]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span ⟨z, hz, rfl⟩)
  obtain ⟨b, hb, he, _⟩ := Submodule.exists_fun_fin_finrank_span_eq F (v '' s)
  choose y hy hy' using hb
  have hx' : v x ∈ Submodule.span F (Set.range b) := he.symm ▸ hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx'
  refine ⟨Module.finrank F W, ?_, y, c, hy, fun i => ?_⟩
  · simpa using W.finrank_le
  · simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hy', v] using congrFun hc.symm i

theorem ZClosure.power [Fintype ι] (h : ZClosure s x) (n : ℕ) :
    ∃ d : ℕ, d ≤ (n + 1) ^ Fintype.card ι ∧ ∃ (y : Fin d → ι → F) (c : Fin d → F),
      (∀ t, y t ∈ s) ∧ ∀ f : Fin n → ι, ∏ l, x (f l) = ∑ t, c t * ∏ l, y t (f l) := by
  classical
  let p (e : ι → Fin (n + 1)) : MvPolynomial ι F := ∏ i, MvPolynomial.X i ^ (e i).val
  obtain ⟨d, hd, y, c, hy, hc⟩ := h.evaluate p
  refine ⟨d, by simpa using hd, y, c, hy, fun f => ?_⟩
  let e (i : ι) : Fin (n + 1) := ⟨(univ.filter (fun l => f l = i)).card,
    Nat.lt_succ_of_le (by simpa using card_filter_le univ (fun l => f l = i))⟩
  have he (z : ι → F) : MvPolynomial.eval z (p e) = ∏ l, z (f l) := by
    rw [← prod_fiberwise' univ f z]
    simp only [p, map_prod, map_pow, MvPolynomial.eval_X, prod_const, e]
  simpa only [he] using hc e

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F K : Type*} [Field F] [Field K] {i j k r : ℕ} {w : Fin i → Fin j → Fin k → F}

theorem WeightedRankLE.map (h : WeightedRankLE w r) (φ : F →+* K) :
    WeightedRankLE (fun x y z => φ (w x y z)) r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun l x => φ (a l x), fun l y => φ (b l y), fun l z => φ (c l z), ?_⟩
  intro x y z
  simpa only [map_sum, map_mul, apply_ite φ, map_zero] using congrArg φ (h x y z)

theorem supportSize_map (φ : F →+* K) (w : Fin i → Fin j → Fin k → F) :
    supportSize (fun x y z => φ (w x y z)) = supportSize w := by
  classical
  have he (x : F) : φ x = 0 ↔ x = 0 := by rw [← map_zero φ, φ.injective.eq_iff]
  simp only [supportSize, he]

theorem small_coefficients {ι : Type} [Countable ι] (v : ι → F) :
    ∃ (L : Type) (_ : Field L) (φ : L →+* F) (u : ι → L), ∀ t, φ (u t) = v t := by
  let H := Subfield.closure (Set.range v)
  have : Countable H := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max (Set.range v)).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range v)) le_rfl))
  let e : Shrink.{0} H ≃+* H := Shrink.ringEquiv.{0} H
  exact ⟨Shrink.{0} H, inferInstance, H.subtype.comp e.toRingHom,
    fun t => e.symm ⟨v t, Subfield.subset_closure ⟨t, rfl⟩⟩, by simp⟩

theorem small_witness (h : WeightedRankLE w r) :
    ∃ (L : Type) (_ : Field L) (φ : L →+* F) (v : Fin i → Fin j → Fin k → L),
      WeightedRankLE v r ∧ (fun x y z => φ (v x y z)) = w := by
  obtain ⟨a, b, c, hc⟩ := h
  let data : (Fin i × Fin j × Fin k) ⊕ (Fin r × (Pos i k ⊕ Pos k j ⊕ Pos i j)) → F :=
    Sum.elim (fun p => w p.1 p.2.1 p.2.2) (fun p => Sum.elim (a p.1) (Sum.elim (b p.1) (c p.1)) p.2)
  obtain ⟨L, _, φ, u, hu⟩ := small_coefficients data
  refine ⟨L, inferInstance, φ, fun x y z => u (.inl (x, y, z)), ?_, funext fun x =>
    funext fun y => funext fun z => hu (.inl (x, y, z))⟩
  refine ⟨fun l x => u (.inr (l, .inl x)), fun l y => u (.inr (l, .inr (.inl y))),
    fun l z => u (.inr (l, .inr (.inr z))), fun x y z => ?_⟩
  apply φ.injective
  simp only [map_sum, map_mul, apply_ite φ, map_zero, hu]
  exact hc x y z

theorem density_of_closed (h : ∀ (K : Type) [Field K] [IsAlgClosed K], DensityBound K)
    (F : Type*) [Field F] : DensityBound F := by
  intro i j k r hi hj hk w hw
  obtain ⟨L, _, φ, v, hv, he⟩ := small_witness hw
  let : Algebra L F := φ.toAlgebra
  have h' := h (AlgebraicClosure L) i j k r hi hj hk _ (hv.map (algebraMap L (AlgebraicClosure L)))
  have ha : 0 ≤ Real.log i := Real.log_nonneg (by exact_mod_cast hi)
  have hb : 0 ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj)
  have hc : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  rw [← he, supportSize_map, exponent_extension L F ha hb hc]
  rwa [supportSize_map, exponent_extension L (AlgebraicClosure L) ha hb hc] at h'

theorem cells_of_closed (h : ∀ (K : Type) [Field K] [IsAlgClosed K], CellBound K)
    (F : Type*) [Field F] : CellBound F := by
  intro i j k r hi hj hk w u hu hw hr
  obtain ⟨L, _, φ, v, hv, he⟩ := small_witness hr
  let : Algebra L F := φ.toAlgebra
  let ψ := algebraMap L (AlgebraicClosure L)
  have he' (x y z) : ψ (v x y z) ≠ 0 ↔ (x, y) ∈ u := by
    rw [← hw x y z, ← he]
    simp
  have h' := h (AlgebraicClosure L) i j k r hi hj hk _ u hu he' (hv.map ψ)
  obtain ⟨ha, hb⟩ := short_bounds hi hj hu.card_pos
  have hc : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  rw [exponent_extension L F ha (sub_nonneg.mpr hb) hc]
  rwa [exponent_extension L (AlgebraicClosure L) ha (sub_nonneg.mpr hb) hc] at h'

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter Spectral
open scoped NNReal

variable {F : Type} [Field F] {f : Point F} {a b c s : ℝ}

private theorem rounded_wire (hf : Monotone f) {n : ℕ} (hn : 0 < n) (ha : 0 ≤ a)
    (i j : Fin 3) :
    (n : ℝ) ^ (a * dist f i j) ≤ f (Tensor.wire F i j (side n a)) ∧
    (f (Tensor.wire F i j (side n a)) : ℝ) ≤ 2 * (n : ℝ) ^ (a * dist f i j) := by
  have he : (f (Tensor.wire F i j (side n a)) : ℝ) = (side n a : ℝ) ^ dist f i j :=
    Tensor.price_wire _ (mono_real hf) i j (side_pos hn a)
  rw [he, Real.rpow_mul (by positivity)]
  obtain ⟨hl, hu⟩ := dist_bounds hf i j
  refine ⟨Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hl, ?_⟩
  calc
    _ ≤ (2 * (n : ℝ) ^ a) ^ dist f i j :=
      Real.rpow_le_rpow (by positivity) (side_le hn ha) hl
    _ = (2 : ℝ) ^ dist f i j * ((n : ℝ) ^ a) ^ dist f i j :=
      Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hu

private theorem rounded_price (hf : Monotone f) {n : ℕ} (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let M := tensor F (side n a) (side n b) (side n c)
    (n : ℝ) ^ score f a b c ≤ f M ∧ (f M : ℝ) ≤ 8 * (n : ℝ) ^ score f a b c := by
  have hn₀ : 0 < (n : ℝ) := by positivity
  obtain ⟨la, ua⟩ := rounded_wire hf hn ha 0 1
  obtain ⟨lb, ub⟩ := rounded_wire hf hn hb 0 2
  obtain ⟨lc, uc⟩ := rounded_wire hf hn hc 1 2
  dsimp only
  simp only [score, Real.rpow_add hn₀, tensor, f.map_mul, NNReal.coe_mul]
  constructor
  · gcongr
  · calc
      _ ≤ (2 * (n : ℝ) ^ (a * dist f 0 1)) * (2 * (n : ℝ) ^ (b * dist f 0 2)) *
          (2 * (n : ℝ) ^ (c * dist f 1 2)) := by gcongr
      _ = _ := by ring

theorem score_le_exponent (hf : Monotone f) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    score f a b c ≤ exponent F a b c := by
  by_contra! h
  obtain ⟨n, r, hn, hr, hsave⟩ := (exponent_lt_iff_rank ha hb hc).mp h
  have hn₀ : 0 < n := by omega
  have he := hf ((tensor_le_iff (side_pos hn₀ a) (side_pos hn₀ b) (side_pos hn₀ c)).mpr hr)
  rw [map_natCast] at he
  exact hsave.not_ge ((rounded_price hf hn₀ ha hb hc).1.trans (by exact_mod_cast he))

theorem price_gap {s t : ℝ} (hs : 0 ≤ s) (hlt : s < t) :
    ∃ n r : ℕ, 2 ≤ n ∧ 8 * (n : ℝ) ^ s < r ∧ (r : ℝ) < (n : ℝ) ^ t := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (t - s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop 2).and (ht.eventually_gt_atTop 10)).exists
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h₁ := Real.one_le_rpow hn₁ hs
  refine ⟨n, ⌈9 * (n : ℝ) ^ s⌉₊, hn, (lt_of_lt_of_le (by linarith) (Nat.le_ceil _)), ?_⟩
  calc
    _ < 9 * (n : ℝ) ^ s + 1 := Nat.ceil_lt_add_one (by positivity)
    _ ≤ 10 * (n : ℝ) ^ s := by linarith
    _ < (n : ℝ) ^ (t - s) * (n : ℝ) ^ s := mul_lt_mul_of_pos_right hp (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]

private theorem exponent_le_of_scores (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : ∀ f : Point F, Monotone f → score f a b c ≤ s) : exponent F a b c ≤ s := by
  by_contra! hlt
  obtain ⟨n, r, hn, hlo, hhi⟩ := price_gap hs hlt
  have hn₀ : 0 < n := by omega
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn₀
  have hr : 0 < (r : ℝ) := (by positivity : 0 ≤ 8 * (n : ℝ) ^ s).trans_lt hlo
  have hne : (r : Tensor F (Fin 3)) ≠ 0 := by
    intro he
    have hh : r ≤ 0 := (Tensor.natCast_le_iff (K := F) (S := Fin 3) r 0).mp (by simp [he])
    exact hr.not_ge (by exact_mod_cast hh)
  let M := tensor F (side n a) (side n b) (side n c)
  have hp (f : Point F) (hf : Monotone f) : f M < f (r : Tensor F (Fin 3)) := by
    rw [map_natCast]
    apply NNReal.coe_lt_coe.mp
    calc
      (f M : ℝ) ≤ 8 * (n : ℝ) ^ score f a b c := (rounded_price hf hn₀ ha hb hc).2
      _ ≤ 8 * (n : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (h f hf)) (by norm_num)
      _ < _ := hlo
  obtain ⟨C, hC⟩ := Spectrum.strictComparison Tensor.add_le_add_right Tensor.mul_le_mul_left
    Tensor.zero_le Tensor.one_le Tensor.exists_bound hne hp
  obtain ⟨p, hp', hsave⟩ := absorb_overhead (D := C) hn hr hhi
  have hR : RankLE F ((side n a) ^ p) ((side n b) ^ p) ((side n c) ^ p) (r ^ p * C) := by
    apply (tensor_le_iff (pow_pos (side_pos hn₀ a) p) (pow_pos (side_pos hn₀ b) p)
      (pow_pos (side_pos hn₀ c) p)).mp
    rw [tensor_power, Nat.cast_mul, Nat.cast_pow, mul_comm]
    exact hC p
  exact lt_irrefl _ (exponent_lt_of_rank ha hb hc hp'
    (hR.cut (side_pow le_rfl p) (side_pow le_rfl p) (side_pow le_rfl p)) hsave)

theorem support (F : Type) [Field F] : Support F (Prices F) := by
  refine ⟨fun h => h.nonneg, ?_, ?_⟩
  · intro a b c x y z ha hb hc h
    obtain ⟨f, hf, he⟩ := h.score (a := a) (b := b) (c := c)
    exact he.trans_le (score_le_exponent hf ha hb hc)
  · intro a b c ha hb hc
    obtain ⟨f, hf, hmax⟩ := maximum_score F a b c
    obtain ⟨x, y, z, hP, he⟩ := score_eq_load (a := a) (b := b) (c := c) hf
    obtain ⟨hx, hy, hz⟩ := hP.nonneg
    have h₀ : 0 ≤ score f a b c := by rw [← he, load]; positivity
    exact ⟨x, y, z, hP, he.trans (le_antisymm (score_le_exponent hf ha hb hc)
      (exponent_le_of_scores ha hb hc h₀ hmax))⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter

variable {P Q R : ℕ → ℕ → ℝ} {x y z : ℝ}

def Increments (P Q : ℕ → ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ m j k b c : ℕ, 0 < b → 0 < c →
    4 * d * b * c / (m + (j + b) + (k + c) + 2 : ℕ) ≤
      (P m (j + b) - P m j) * c + (Q m (k + c) - Q m k) * b

theorem increments_of_rows (hx : 0 < x)
    (hp : ∀ m n, 0 < P m n) (hq : ∀ m n, 0 < Q m n)
    (h₁ : ∀ m, Row (fun n => (P m n) ^ (1 / x)) (fun n => (Q m n) ^ (1 / x)) m)
    (h₂ : ∀ m, Row (fun n => (Q m n) ^ (1 / x)) (fun n => (P m n) ^ (1 / x)) m) :
    Increments (fun m n => Real.log (P m n)) (fun m n => Real.log (Q m n)) x := by
  intro m j k b c hb hc
  have h := paired_secants (h₁ m) (h₂ m) j k b c hb hc
  simp only [Real.log_rpow (hp _ _), Real.log_rpow (hq _ _)] at h
  dsimp only
  field_simp at h ⊢
  linarith only [h]

private theorem Increments.step (hp : Increments P Q x) (hx : 0 ≤ x)
    {A B C n m : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hm : m ≤ (n + 1) * A) :
    4 * x * B * C / (((n : ℝ) + 3) * (A + B + C)) ≤
      (P m ((n + 1) * B) - P m (n * B)) * C + (Q m ((n + 1) * C) - Q m (n * C)) * B := by
  have he := hp m (n * B) (n * C) B C hB hC
  simp only [← Nat.succ_mul] at he
  apply le_trans _ he
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast
  have hm' : (m : ℝ) ≤ (n + 1) * A := by exact_mod_cast hm
  have hA' : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  linarith

private theorem growth {f : ℕ → ℝ} {v w C : ℝ} (hv : 0 ≤ v)
    (hl : ∀ n : ℕ, v / ((n : ℝ) + 3) ≤ f (n + 1) - f n)
    (hu : ∀ n, f n ≤ w * Real.log ((n : ℝ) + 3) + C) : v ≤ w := by
  have hb (n : ℕ) : f 0 + v * (Real.log ((n : ℝ) + 3) - Real.log 3) ≤ f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : Real.log ((n : ℝ) + 4) - Real.log (n + 3) ≤ 1 / ((n : ℝ) + 3) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
        field_simp
        ring
      have hh := mul_le_mul_of_nonneg_left h hv
      rw [mul_one_div] at hh
      rw [Nat.cast_succ, show (n : ℝ) + 1 + 3 = n + 4 by ring]
      linarith [hl n]
  by_contra! hlt
  have ht : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop ((C - f 0 + v * Real.log 3) / (v - w))).exists
  have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
  linarith [hb n, hu n]

def LogBound (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, P i j ≤ Real.log ((i : ℝ) + j + 1)

theorem weighted_growth (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (p : Increments P Q x) (q : Increments (Function.swap P) R y)
    (r : Increments (Function.swap Q) (Function.swap R) z)
    (hP : LogBound P) (hQ : LogBound Q) (hR : LogBound R)
    {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    4 * (x * B * C + y * A * C + z * A * B) ≤ ((A : ℝ) + B + C) ^ 2 := by
  let S := (A : ℝ) + B + C
  have hS : 0 < S := by unfold S; positivity
  let v := 4 * (x * B * C + y * A * C + z * A * B) / S
  let f (n : ℕ) := P (n * A) (n * B) * C + Q (n * A) (n * C) * B + R (n * B) (n * C) * A
  have hl (n : ℕ) : v / ((n : ℝ) + 3) ≤ f (n + 1) - f n := by
    have h (D : ℕ) : n * D ≤ (n + 1) * D := Nat.mul_le_mul_right D (Nat.le_succ n)
    have h₁ := p.step hx hA hB hC (h A)
    have h₂ := p.step hx hA hB hC (n := n) le_rfl
    have h₃ := q.step hy hB hA hC (h B)
    have h₄ := q.step hy hB hA hC (n := n) le_rfl
    have h₅ := r.step hz hC hA hB (h C)
    have h₆ := r.step hz hC hA hB (n := n) le_rfl
    rw [show (B : ℝ) + A + C = S by unfold S; ring] at h₃ h₄
    rw [show (C : ℝ) + A + B = S by unfold S; ring] at h₅ h₆
    dsimp only [Function.swap, f, v, S] at *
    rw [div_div, mul_comm ((A : ℝ) + B + C)]
    simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆]
  have hu (n : ℕ) : f n ≤ S * Real.log ((n : ℝ) + 3) + S * Real.log S := by
    have hu' {P : ℕ → ℕ → ℝ} (h : LogBound P) {i j : ℕ} (hij : (i : ℝ) + j ≤ S) :
        P (n * i) (n * j) ≤ Real.log ((n : ℝ) + 3) + Real.log S := by
      rw [← Real.log_mul (by positivity) hS.ne']
      refine (h _ _).trans (Real.log_le_log (by positivity) ?_)
      have h₁ : 1 ≤ (A : ℝ) := by exact_mod_cast hA
      have h₂ := mul_le_mul_of_nonneg_left hij (Nat.cast_nonneg (α := ℝ) n)
      push_cast
      unfold S at *
      linarith
    let L := Real.log ((n : ℝ) + 3) + Real.log S
    calc
      _ ≤ L * C + L * B + L * A := by
        unfold f
        gcongr
        · apply hu' hP; unfold S; linarith
        · apply hu' hQ; unfold S; linarith
        · apply hu' hR; unfold S; linarith
      _ = _ := by unfold L S; ring
  have he : v ≤ S := growth (by unfold v; positivity) hl hu
  exact (pow_two S).symm ▸ (div_le_iff₀ hS).mp he

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Finset

variable {G H : Type*} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] {m n k b : ℕ}

private def vary (x : Fin m → G) (s : Finset (Fin m)) :=
  univ.filter fun y : Fin m → G => ∀ i ∉ s, y i = x i

private theorem vary_bound (x : Fin m → G) (s : Finset (Fin m)) :
    (vary x s).card ≤ Fintype.card G ^ s.card := by
  let f (y : vary x s) (i : s) := y.val i.val
  have hf : Function.Injective f := by
    intro y z he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact congrFun he ⟨i, hi⟩
    · exact ((mem_filter.mp y.property).2 i hi).trans ((mem_filter.mp z.property).2 i hi).symm
  simpa only [Fintype.card_fun, Fintype.card_coe] using Fintype.card_le_of_injective f hf

private theorem fresh (hn : n ≤ m)
    (hgap : 2 ^ m * (Fintype.card G ^ n * k * Fintype.card H ^ n) < Fintype.card H ^ m)
    (x : Fin m → G) (f : (Fin m → G) × Fin k → Fin m → H) :
    ∃ z : Fin m → H, ∀ p, n ≤ hammingDist (fun i => (x i, z i)) (fun i => (p.1 i, f p i)) := by
  let S := (univ : Finset (Fin m)).powersetCard n
  let bad (s : Finset (Fin m)) := ((vary x s) ×ˢ univ).biUnion (fun p => vary (f p) s)
  have hs : S.card ≤ 2 ^ m := by
    exact (card_le_card (show S ⊆ univ.powerset from fun _ h =>
      mem_powerset.mpr (mem_powersetCard.mp h).1)).trans_eq (by simp)
  have hc (s) (h : s ∈ S) : (bad s).card ≤ Fintype.card G ^ n * k * Fintype.card H ^ n := by
    have he := (mem_powersetCard.mp h).2
    calc
      _ ≤ ∑ p ∈ vary x s ×ˢ univ, (vary (f p) s).card := card_biUnion_le
      _ ≤ ∑ _ ∈ vary x s ×ˢ (univ : Finset (Fin k)), Fintype.card H ^ s.card :=
        sum_le_sum (fun p _ => vary_bound (f p) s)
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_product, card_univ, Fintype.card_fin, ← he]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (vary_bound x s))
  have ht : (S.biUnion bad).card < (univ : Finset (Fin m → H)).card := by
    calc
      _ ≤ ∑ _ ∈ S, Fintype.card G ^ n * k * Fintype.card H ^ n :=
        card_biUnion_le.trans (sum_le_sum hc)
      _ ≤ 2 ^ m * (Fintype.card G ^ n * k * Fintype.card H ^ n) := by
        simpa using Nat.mul_le_mul_right _ hs
      _ < _ := by simpa using hgap
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card ht
  refine ⟨z, fun p => ?_⟩
  by_contra! hh
  let D := univ.filter fun i => (x i, z i) ≠ (p.1 i, f p i)
  obtain ⟨s, hDs, hs, he⟩ := exists_subsuperset_card_eq (subset_univ D) hh.le (by simpa using hn)
  have hp i (hi : i ∉ s) : (x i, z i) = (p.1 i, f p i) := by
    by_contra h
    exact hi (hDs (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hx : p.1 ∈ vary x s := mem_filter.mpr ⟨mem_univ _, fun i hi => (congrArg Prod.fst (hp i hi)).symm⟩
  have hy : z ∈ vary (f p) s := mem_filter.mpr ⟨mem_univ _, fun i hi => congrArg Prod.snd (hp i hi)⟩
  exact hz (mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨hs, he⟩, mem_biUnion.mpr
    ⟨p, mem_product.mpr ⟨hx, mem_univ _⟩, hy⟩⟩)

theorem code (hb : 0 < b) (hgap : 2 ^ b * Fintype.card G * Fintype.card H * k < Fintype.card H ^ b)
    (hn : 0 < n) :
    ∃ c : (Fin (b * n) → G) → Fin (k ^ n) → Fin (b * n) → H, ∀ x a y d, (x, a) ≠ (y, d) →
      n ≤ hammingDist (fun i => (x i, c x a i)) (fun i => (y i, c y d i)) := by
  classical
  have hH : 0 < Fintype.card H := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h, hb.ne'] at hgap
  let P := (Fin (b * n) → G) × Fin (k ^ n)
  have hsize : 2 ^ (b * n) * (Fintype.card G ^ n * k ^ n * Fintype.card H ^ n) <
      Fintype.card H ^ (b * n) := by
    rw [pow_mul, pow_mul]
    simpa only [mul_pow, mul_assoc, mul_comm, mul_left_comm] using
      pow_lt_pow_left₀ hgap zero_le hn.ne'
  have assign (s : Finset P) : ∃ f : P → Fin (b * n) → H, ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      n ≤ hammingDist (fun i => (x.1 i, f x i)) (fun i => (y.1 i, f y i)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ => Classical.choice (Fintype.card_pos_iff.mp hH), by simp⟩
    | @insert p s hp ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨z, hz⟩ := fresh (Nat.le_mul_of_pos_left _ hb) hsize p.1 f
      refine ⟨Function.update f p z, ?_⟩
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact (hxy rfl).elim
      · simpa [hxy.symm] using hz y
      · rw [hammingDist_comm]; simpa [hxy] using hz x
      · have hx' : x ≠ p := fun h => hp (h ▸ hx)
        have hy' : y ≠ p := fun h => hp (h ▸ hy)
        simpa [hx', hy'] using hf x hx y hy hxy
  obtain ⟨f, hf⟩ := assign univ
  exact ⟨fun x a => f (x, a), fun x a y d => hf (x, a) (mem_univ _) (y, d) (mem_univ _)⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Finset Prices.Motion
open scoped Classical

variable {F X Y T I : Type} [Field F] [Fintype Y]

def Rows (M : Matrix X Y F) (p : ℝ) : Prop := ∀ x, (#{y | M x y ≠ 0} : ℝ) ≤ p

def Narrow (M : Matrix X Y F) (r p : ℝ) : Prop :=
  ∃ e : ℕ, e ≤ r ∧ ∃ (A : Matrix X (Fin e) F) (B : Matrix (Fin e) Y F), M = A * B ∧ Rows B p

def Packed (M : Matrix X Y F) (r p : ℝ) : Prop :=
  ∃ A B, M = A + B ∧ Rows A p ∧ Narrow B r p

variable {M N : Matrix X Y F} {p q r s : ℝ}

theorem Rows.bound (M : Matrix X Y F) : Rows M (Fintype.card Y) :=
  fun _ => Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem Rows.mono (h : Rows M p) (hp : p ≤ q) : Rows M q := fun x => (h x).trans hp

theorem Rows.zero : Rows (0 : Matrix X Y F) 0 := by simp [Rows]

theorem Rows.add (h : Rows M p) (h' : Rows N q) : Rows (M + N) (p + q) := by
  intro x
  let A : Finset Y := {y | M x y ≠ 0}
  let B : Finset Y := {y | N x y ≠ 0}
  have hs : ({y | (M + N) x y ≠ 0} : Finset Y) ⊆ A ∪ B := by
    intro y hy
    simp only [A, B, mem_filter, mem_univ, true_and, mem_union, Matrix.add_apply] at *
    grind
  have he := (card_le_card hs).trans (card_union_le A B)
  exact (show (#{y | (M + N) x y ≠ 0} : ℝ) ≤ A.card + B.card by exact_mod_cast he).trans
    (add_le_add (h x) (h' x))

theorem Rows.sub (h : Rows M p) (h' : Rows N q) : Rows (M - N) (p + q) := by
  rw [sub_eq_add_neg]
  apply h.add
  simpa [Rows] using h'

theorem Narrow.of_factor [Fintype T] {A : Matrix X T F} {B : Matrix T Y F}
    (hM : M = A * B) (hT : (Fintype.card T : ℝ) ≤ r) (hB : Rows B p) : Narrow M r p := by
  let e := (Fintype.equivFin T).symm
  refine ⟨_, hT, fun x i => A x (e i), fun i => B (e i), ?_, fun i => hB (e i)⟩
  rw [hM]
  ext x y
  exact (e.sum_comp (fun i => A x i * B i y)).symm

theorem Narrow.mono (h : Narrow M r p) (hr : r ≤ s) (hp : p ≤ q) : Narrow M s q := by
  obtain ⟨e, he, A, B, hM, hB⟩ := h
  exact ⟨e, he.trans hr, A, B, hM, hB.mono hp⟩

theorem Narrow.trivial (M : Matrix X Y F) : Narrow M (Fintype.card Y) 1 := by
  apply Narrow.of_factor (Matrix.mul_one M).symm le_rfl
  intro y
  simp [Matrix.one_apply, show ({t | y = t} : Finset Y) = {y} by ext; simp [eq_comm]]

theorem Narrow.zero (p : ℝ) : Narrow (0 : Matrix X Y F) 0 p :=
  ⟨0, by simp, 0, 0, by simp, fun i => Fin.elim0 i⟩

theorem Narrow.add (h : Narrow M r p) (h' : Narrow N s p) : Narrow (M + N) (r + s) p := by
  obtain ⟨a, ha, A, B, rfl, hB⟩ := h
  obtain ⟨b, hb, C, D, rfl, hD⟩ := h'
  let L : Matrix X (Fin a ⊕ Fin b) F := fun x => Sum.elim (A x) (C x)
  let R : Matrix (Fin a ⊕ Fin b) Y F := Sum.elim B D
  apply Narrow.of_factor (A := L) (B := R) _ (by simpa using add_le_add ha hb)
  · rintro (i | i)
    · exact hB i
    · exact hD i
  · ext x y
    change (∑ i, A x i * B i y) + (∑ i, C x i * D i y) =
      ∑ i, L x i * R i y
    rw [Fintype.sum_sum_type]
    rfl

theorem Narrow.of_low [Fintype X] (h : Low M r) (hr : Rows M p) : Narrow M r p := by
  obtain ⟨T, _, hT, A, B, he⟩ := h
  have hdim : (M.rank : ℝ) ≤ r := by
    rw [he]
    exact (Nat.cast_le.mpr ((Matrix.rank_mul_le_left _ _).trans A.rank_le_card_width)).trans hT
  rw [Matrix.rank_eq_finrank_span_row] at hdim
  obtain ⟨v, hv, heq, _⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range M.row)
  choose e he using hv
  have hx (x) : M.row x ∈ Submodule.span F (Set.range v) := by
    rw [heq]
    exact Submodule.subset_span ⟨x, rfl⟩
  choose c hc using fun x => (Submodule.mem_span_range_iff_exists_fun _).mp (hx x)
  refine ⟨_, hdim, c, fun i => M (e i), ?_, fun i => hr (e i)⟩
  ext x y
  change M x y = ∑ i, c x i * M (e i) y
  have hh (i) : M (e i) y = v i y := congrFun (he i) y
  simp_rw [hh]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row] using (congrFun (hc x) y).symm

theorem Packed.sum {ι : Type} {M : ι → Matrix X Y F} (t : Finset ι)
    (h : ∀ i ∈ t, Packed (M i) r p) (hp : 0 ≤ p) : Packed (∑ i ∈ t, M i) (t.card * r) (t.card * p) := by
  induction t using Finset.induction_on with
  | empty => simpa using (show Packed (0 : Matrix X Y F) 0 0 from ⟨0, 0, by simp, Rows.zero, Narrow.zero _⟩)
  | @insert i t hi ih =>
    obtain ⟨A, B, h₁, ha, hb⟩ := h i (mem_insert_self _ _)
    obtain ⟨C, D, h₂, hc, hd⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, one_mul]
    refine ⟨C + A, D + B, by rw [h₁, h₂]; abel, hc.add ha, ?_⟩
    exact (hd.mono le_rfl (le_add_of_nonneg_right hp)).add
      (hb.mono le_rfl (le_add_of_nonneg_left (by positivity)))

variable [Fintype I] [DecidableEq I]

private theorem product_rows (f : I → Y → F) (p : I → ℝ)
    (h : ∀ i, (#{y | f i y ≠ 0} : ℝ) ≤ p i) :
    (#{y : I → Y | (∏ i, f i (y i)) ≠ 0} : ℝ) ≤ ∏ i, p i := by
  let B i : Finset Y := {y | f i y ≠ 0}
  have he : ({y : I → Y | (∏ i, f i (y i)) ≠ 0} : Finset _) = Fintype.piFinset B := by
    ext y
    simp [B, prod_ne_zero_iff]
  rw [he, Fintype.card_piFinset, Nat.cast_prod]
  exact prod_le_prod₀ (by intros; positivity) (fun i _ => h i)

theorem Rows.prod (M : I → Matrix Y Y F) (p : I → ℝ) (h : ∀ i, Rows (M i) (p i)) :
    Rows (matPower M) (∏ i, p i) :=
  fun x => product_rows (fun i y => M i (x i) y) _ (fun i => h i _)

theorem Narrow.prod (M : I → Matrix Y Y F) (r p : I → ℝ) (h : ∀ i, Narrow (M i) (r i) (p i)) :
    Narrow (matPower M) (∏ i, r i) (∏ i, p i) := by
  choose e he A B hd hs using h
  let T := ∀ i, Fin (e i)
  let L : Matrix (I → Y) T F := fun x t => ∏ i, A i (x i) (t i)
  let R : Matrix T (I → Y) F := fun t y => ∏ i, B i (t i) (y i)
  apply Narrow.of_factor (A := L) (B := R)
  · ext x y
    change ∏ i, M i (x i) (y i) = ∑ t : T, L x t * R t y
    simp only [hd, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib, L, R, T]
  · simp only [T, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    exact prod_le_prod₀ (by intros; positivity) (fun i _ => he i)
  · exact fun t => product_rows (fun i y => B i (t i) y) _ (fun i => hs i _)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Finset Prices.Motion
open scoped Classical

variable {F Y : Type} [Field F] [Fintype Y] {M : Matrix Y Y F} {q : ℕ}

theorem layers {D : ℝ} (hD : 1 ≤ D) (hc : (Fintype.card Y : ℝ) ≤ D)
    (P R : ℕ → Matrix Y Y F → Prop) (hz : P 0 0) (he : P (q + 1) M)
    (hs : ∀ j A B, P (j + 1) A → P j B → R j (A - B))
    (h : ∀ j : ℕ, 0 < j → j ≤ q → ∃ A, Low (M - A) (D ^ (1 - (j : ℝ) / q)) ∧ P j A) :
    ∃ W : Fin (q + 1) → Matrix Y Y F, M = ∑ j, W j ∧
      ∀ j, Low (W j) (2 * D ^ (1 - (j.val : ℝ) / q)) ∧ R j.val (W j) := by
  have hex (j : ℕ) : ∃ A, (j = 0 → A = 0) ∧ (j = q + 1 → A = M) ∧
      Low (M - A) (D ^ (1 - (j : ℝ) / q)) ∧ (j ≤ q + 1 → P j A) := by
    by_cases hj : j = 0
    · subst j
      refine ⟨0, fun _ => rfl, by omega, ?_, fun _ => hz⟩
      simpa using (Low.full M).mono hc
    by_cases hj' : j ≤ q
    · obtain ⟨A, hA, hP⟩ := h j (by omega) hj'
      exact ⟨A, by omega, by omega, hA, fun _ => hP⟩
    · refine ⟨M, by omega, fun _ => rfl, ?_, fun hlt => by rwa [show j = q + 1 by omega]⟩
      rw [sub_self]
      exact Low.zero.mono (by positivity)
  choose N h₀ h₁ hN hP using hex
  refine ⟨fun j => N (j.val + 1) - N j.val, ?_, fun j => ⟨?_, hs _ _ _ (hP _ (by omega)) (hP _ (by omega))⟩⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => N (i + 1) - N i), sum_range_sub, h₀ _ rfl, h₁ _ rfl, sub_zero]
  · change Low (N (j.val + 1) - N j.val) _
    rw [show N (j.val + 1) - N j.val = (M - N j.val) - (M - N (j.val + 1)) by abel, two_mul]
    apply (hN j.val).sub
    refine (hN (j.val + 1)).mono (Real.rpow_le_rpow_of_exponent_le hD ?_)
    gcongr
    omega

theorem row_layers {D C l : ℝ} (hD : 1 ≤ D) (hc : (Fintype.card Y : ℝ) ≤ D)
    (hl : 1 ≤ l) (hq : (q : ℝ) = l * l) (hC : 1 ≤ C)
    (h : ∀ j : ℕ, 0 < j → j ≤ q → ∃ A, Low (M - A) (D ^ (1 - (j : ℝ) / q)) ∧
      Rows A (D ^ (C * Real.sqrt ((j : ℝ) / q)))) :
    ∃ W : Fin (q + 1) → Matrix Y Y F, M = ∑ j, W j ∧ ∀ j,
      Low (W j) (2 * D ^ (1 - (j.val : ℝ) / q)) ∧ Rows (W j) (2 * D ^ (C * ((j.val : ℝ) + 1) / l)) := by
  let p (j : ℕ) := D ^ (C * (j : ℝ) / l)
  have hp : Monotone p := by
    intro a b hab
    exact Real.rpow_le_rpow_of_exponent_le hD (by gcongr)
  have hlast : D ≤ p (q + 1) := by
    apply le_trans _ (hp (Nat.le_succ q))
    change D ≤ D ^ (C * q / l)
    rw [hq, ← mul_assoc, mul_div_cancel_right₀ _ (by linarith : l ≠ 0)]
    exact Real.self_le_rpow_of_one_le hD (one_le_mul_of_one_le_of_one_le hC hl)
  apply layers hD hc (fun j A => Rows A (p j)) (fun j A => Rows A (2 * D ^ (C * ((j : ℝ) + 1) / l)))
    (Rows.zero.mono (by dsimp [p]; positivity)) ((Rows.bound M).mono (hc.trans hlast))
  · intro j A B ha hb
    have H := ha.sub (hb.mono (hp (Nat.le_succ j)))
    simpa only [p, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, two_mul] using H
  · intro j hj hjq
    obtain ⟨A, he, ha⟩ := h j hj hjq
    refine ⟨A, he, ha.mono (Real.rpow_le_rpow_of_exponent_le hD ?_)⟩
    have h1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    rw [hq, Real.sqrt_div (by positivity), Real.sqrt_mul_self (by linarith), ← mul_div_assoc]
    gcongr
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Finset Prices.Motion
open scoped Classical

variable {F Y : Type} [Field F] [Fintype Y] {M : Matrix Y Y F} {q : ℕ}

private theorem select (v : Fin q → ℝ) (hv : ∀ i, v i ≤ q) (s : Finset (Fin q))
    (h : (q : ℝ) ≤ ∑ i ∈ s, v i) :
    ∃ t ⊆ s, (q : ℝ) ≤ ∑ i ∈ t, v i ∧ ∑ i ∈ t, v i ≤ 2 * q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, h, by simp⟩
  | @insert a s ha ih =>
    by_cases hs : (q : ℝ) ≤ ∑ i ∈ s, v i
    · obtain ⟨t, ht, hv⟩ := ih hs
      exact ⟨t, ht.trans (subset_insert _ _), hv⟩
    · refine ⟨_, Subset.rfl, h, ?_⟩
      rw [sum_insert ha]
      linarith [hv a]

private theorem product_bound {D b : ℝ} (hD : 1 ≤ D) (a : Fin q → ℝ)
    (ha : ∑ i, a i ≤ b) : ∏ i, (2 * D ^ (a i)) ≤ 2 ^ q * D ^ b := by
  rw [prod_mul_distrib, prod_const, card_fin, ← Real.rpow_sum_of_pos (by linarith)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD ha) (by positivity)

private theorem collect_word {D C l : ℝ} (hD : 1 ≤ D) (hc : (Fintype.card Y : ℝ) ≤ D)
    (hl : 1 ≤ l) (hq : (q : ℝ) = l * l) (hC : 1 ≤ C)
    (W : Fin q → Matrix Y Y F) (v : Fin q → ℝ) (hv : ∀ i, v i ≤ q)
    (h : ∀ i, Low (W i) (2 * D ^ (1 - v i / q)) ∧ Rows (W i) (2 * D ^ (C * (v i + 1) / l))) :
    Packed (matPower W) (2 ^ q * D ^ ((q : ℝ) - 1)) (2 ^ q * D ^ (3 * C * l)) := by
  have hq' : 0 < (q : ℝ) := by rw [hq]; positivity
  have cost (u : Fin q → ℝ) (hu : ∑ i, u i ≤ 2 * q) :
      ∏ i, (2 * D ^ (C * (u i + 1) / l)) ≤ 2 ^ q * D ^ (3 * C * l) := by
    apply product_bound hD
    rw [← sum_div, ← mul_sum, sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, mul_one]
    apply (div_le_iff₀ (by linarith)).mpr
    calc
      _ ≤ C * (2 * q + q) := by gcongr
      _ = _ := by rw [hq]; ring
  by_cases hsum : (q : ℝ) ≤ ∑ i, v i
  · obtain ⟨s, _, hlo, hhi⟩ := select v hv univ hsum
    let u i := if i ∈ s then v i else 0
    have hs : ∑ i, u i = ∑ i ∈ s, v i := by simp [u]
    have hh i : Narrow (W i) (2 * D ^ (1 - u i / q)) (2 * D ^ (C * (u i + 1) / l)) := by
      by_cases hi : i ∈ s
      · simp only [u, ite_eq_left hi]
        exact Narrow.of_low (h i).1 (h i).2
      · simp only [u, ite_eq_right hi, zero_div, sub_zero, Real.rpow_one, zero_add, mul_one]
        exact (Narrow.trivial _).mono (by linarith)
          (by linarith [Real.one_le_rpow hD (by positivity : 0 ≤ C / l)])
    have hr : ∑ i, (1 - u i / q) ≤ (q : ℝ) - 1 := by
      rw [sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul, mul_one, ← sum_div, hs]
      exact sub_le_sub_left ((le_div_iff₀ hq').mpr (by simpa using hlo)) _
    exact ⟨0, _, by simp, Rows.zero.mono (by positivity),
      (Narrow.prod W _ _ hh).mono (product_bound hD _ hr) (cost u (hs.le.trans hhi))⟩
  · exact ⟨_, 0, by simp, (Rows.prod W _ (fun i => (h i).2)).mono (cost v (by linarith)),
      (Narrow.zero _).mono (by positivity) le_rfl⟩

theorem collect {D C l : ℝ} (hD : 1 ≤ D) (hc : (Fintype.card Y : ℝ) ≤ D)
    (hl : 1 ≤ l) (hq : (q : ℝ) = l * l) (hC : 1 ≤ C)
    (h : ∀ j : ℕ, 0 < j → j ≤ q → ∃ A, Low (M - A) (D ^ (1 - (j : ℝ) / q)) ∧
      Rows A (D ^ (C * Real.sqrt ((j : ℝ) / q)))) :
    Packed (matPower (fun _ : Fin q => M))
      ((2 * ((q : ℝ) + 1)) ^ q * D ^ ((q : ℝ) - 1)) ((2 * ((q : ℝ) + 1)) ^ q * D ^ (3 * C * l)) := by
  obtain ⟨W, he, hw⟩ := row_layers hD hc hl hq hC h
  have H (v : Fin q → Fin (q + 1)) := collect_word hD hc hl hq hC (W ∘ v)
    (fun i => ((v i).val : ℝ)) (fun i => Nat.cast_le.mpr (Nat.lt_succ_iff.mp (v i).isLt))
    (fun i => hw (v i))
  have eqn : matPower (fun _ : Fin q => M) = ∑ v : Fin q → Fin (q + 1), matPower (W ∘ v) := by
    ext x y
    simp only [matPower, he, Matrix.sum_apply, Fintype.prod_sum, Function.comp_apply]
  rw [eqn]
  have hh := Packed.sum univ (fun v _ => H v) (by positivity)
  simpa [mul_pow, mul_left_comm, mul_comm, mul_assoc] using hh

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
open Spectral Finset

abbrev Leg := Fin 3
abbrev Family (R : Type) (X : Leg → Type) (n : ℕ) := Fin n → (s : Leg) → X s → R

def form {R : Type} [CommSemiring R] {X : Leg → Type} {n : ℕ} (A : Family R X n)
    (x : ∀ s, X s) : R := ∑ l, ∏ s, A l s (x s)

variable {K : Type} [Field K] {X : Leg → Type} [∀ s, Fintype (X s)] {n : ℕ}

abbrev table (T : (∀ s, X s) → K) := Tensor.ofRaw (Raw.ofTable X T)

def raw (A : Family K X n) : Raw K Leg := ⟨X, Fin n, A⟩

theorem table_form (A : Family K X n) : table (form A) = Tensor.ofRaw (raw A) :=
  Tensor.ofRaw_eq (Raw.equiv_coeff (fun _ => Equiv.refl _) (Raw.coeff_ofTable _ _))

theorem form_le (A : Family K X n) : table (form A) ≤ n := by
  rw [table_form]
  have h := Tensor.le_term_count (raw A)
  change _ ≤ (Fintype.card (Fin n) : Tensor K Leg) at h
  rwa [Fintype.card_fin] at h

theorem exists_form {T : (∀ s, X s) → K} (h : table T ≤ n) : ∃ A : Family K X n, T = form A := by
  rw [← Tensor.diag_fin] at h
  obtain ⟨L, hL⟩ := h
  change (s : Leg) → X s → Fin n → K at L
  refine ⟨fun l s y => L s y l, funext fun x => ?_⟩
  have he := (Raw.coeff_ofTable X T x).symm.trans (hL x)
  change T x = ∑ i : Fin n, ∏ s, ∑ j : Fin n, L s (x s) j * if j = i then 1 else 0 at he
  simpa [form, mul_ite] using he

theorem table_add_le (A B : (∀ s, X s) → K) : table (A + B) ≤ table A + table B := by
  simpa using Tensor.span_le X (A + B) (fun i : Bool => if i then A else B)
    (fun _ => 1) (fun _ => by simp)

theorem wire_le (A : Family K X n) (a b : Leg)
    (h : ∀ l m s, s ≠ a → s ≠ b → A l s = A m s) :
    table (form A) ≤ Tensor.wire K a b n := by
  rw [table_form]
  refine ⟨fun s x l => A l s x, fun x => ?_⟩
  change ∑ i, ∏ s, A i s (x s) =
    ∑ i, ∏ s, ∑ j, A j s (x s) * if j = Raw.port {a, b} s i then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']
  refine sum_congr rfl fun i _ => prod_congr rfl fun s _ => ?_
  by_cases he : s ∈ ({a, b} : Finset Leg)
  · rw [Raw.port, ite_eq_left he]
  · simp only [mem_insert, mem_singleton, not_or] at he
    exact congrFun (h i _ s he.1 he.2) _

theorem path_closure {K : Type*} [Field K] [Infinite K] {ι : Type} {A : Set (ι → K)} (P : ι → Polynomial K)
    (Q : Polynomial K) (hQ : Q ≠ 0) (hP : ∀ t, Q.eval t ≠ 0 → (fun i => (P i).eval t) ∈ A) :
    ZClosure A (fun i => (P i).eval 0) := by
  intro p hp
  let R := MvPolynomial.eval₂ Polynomial.C P p
  have he (t : K) : R.eval t = MvPolynomial.eval (fun i => (P i).eval t) p := by
    change Polynomial.evalRingHom t R = _
    unfold R
    rw [MvPolynomial.hom_eval₂, show (Polynomial.evalRingHom t).comp Polynomial.C =
      RingHom.id K by ext; simp]
    rfl
  have hzero : Q * R = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_zero, he]
    by_cases ht : Q.eval t = 0
    · rw [ht, zero_mul]
    · rw [hp _ (hP t ht), mul_zero]
  rw [← he, (mul_eq_zero.mp hzero).resolve_left hQ, Polynomial.eval_zero]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
open Spectral Finset

variable {K : Type} [Field K] {X : Leg → Type} {m n d : ℕ} {a b c : Leg}

theorem third (h : a ≠ b) : ∃ c : Leg, a ≠ c ∧ b ≠ c := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

theorem prod_three (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Leg → K) :
    ∏ s, f s = f a * f b * f c := by
  have he : {a, b, c} = (univ : Finset Leg) := by
    apply eq_univ_of_card
    simp [hab, hac, hbc, Leg]
  rw [← he]
  simp [hab, hac, hbc, mul_assoc]

def Spans (P : Family K X d) (A : Family K X m) : Prop :=
  ∀ s, ∃ u : Fin m → Fin d → K, ∀ j x, ∑ l, u j l * P l s x = A j s x

def extend (m : ℕ) (A : Family K X n) : Family K (fun s => X s ⊕ Fin m) n :=
  fun l s => Sum.elim (A l s) (fun _ => 0)

def extra (X : Leg → Type) (a b : Leg) (m : ℕ) : Family K (fun s => X s ⊕ Fin m) m :=
  fun l s => Sum.elim (fun _ => 0) (fun x => if x = Raw.port {a, b} s l then 1 else 0)

theorem Spans.extend {P : Family K X d} {A : Family K X m} (h : Spans P A) :
    Spans (extend m P) (extend m A) := by
  intro s
  obtain ⟨u, hu⟩ := h s
  refine ⟨u, fun j x => ?_⟩
  cases x <;> simp [Speedup.extend, hu]

theorem extra_const (a b : Leg) (l j : Fin m) (s : Leg) (ha : s ≠ a) (hb : s ≠ b) :
    extra (K := K) X a b m l s = extra X a b m j s := by
  have he : Raw.port {a, b} s l = Raw.port {a, b} s j := by simp [Raw.port, ha, hb]
  simp only [extra, he]

theorem form_append (P : Family K X d) (A : Family K X m) :
    form (Fin.append P A) = form P + form A := by
  funext x
  rw [form, Fin.sum_univ_add]
  simp [form]

theorem table_extra [∀ s, Fintype (X s)] (P : Family K X d) (A : Family K X m) (a b : Leg) :
    table (form (extend m P) + form (extend m A) + form (extra X a b m)) =
      table (form P + form A) + Tensor.wire K a b m := by
  let H := Fin.append P A
  have he : extend m H = Fin.append (extend m P) (extend m A) := by
    funext l s x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) l <;> simp [H, extend]
  rw [← form_append, ← he, ← form_append P A, table_form]
  change _ = Tensor.ofRaw (raw H + Raw.wire K a b m)
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun _ => Equiv.refl _) ?_
  intro x
  change (∀ s, X s ⊕ Fin m) at x
  refine (Raw.coeff_ofTable _ _ x).trans ?_
  change _ = ∑ l : Fin (d + m) ⊕ Fin m, ∏ s, (raw H + Raw.wire K a b m).factor l s (x s)
  rw [Fintype.sum_sum_type]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
open Finset

variable {K : Type} [Field K] [Infinite K] {X : Leg → Type} [∀ s, Fintype (X s)] {d m : ℕ}

theorem spanning_dense (P : Family K X d) (A : Family K X m) (hd : ∀ s, Fintype.card (X s) ≤ d) :
    ZClosure {T | ∃ B : Family K X d, Spans B A ∧ T = form B + form A}
      (form P + form A) := by
  classical
  let e (s : Leg) : X s ↪ Fin d :=
    (Fintype.equivFin (X s)).toEmbedding.trans (Fin.castLEEmb (hd s))
  let B : Family (Polynomial K) X d := fun l s x =>
    (1 - Polynomial.X) * Polynomial.C (P l s x) + Polynomial.X * (if e s x = l then 1 else 0)
  let V (t : K) : Family K X d := fun l s x => (B l s x).eval t
  let M (s : Leg) : Matrix (X s) (X s) (Polynomial K) := fun x y => B (e s y) s x
  let N (t : K) (s : Leg) : Matrix (X s) (X s) K := fun x y => V t (e s y) s x
  have heval (t : K) (s : Leg) : (M s).det.eval t = (N t s).det :=
    (Polynomial.evalRingHom t).map_det (M s)
  have hone (s : Leg) : N 1 s = 1 := by
    ext x y
    simp [N, V, B, Matrix.one_apply, apply_ite]
  let Q := ∏ s, (M s).det
  have hQ : Q ≠ 0 := by
    have : Q.eval 1 = 1 := by simp [Q, Polynomial.eval_prod, heval, hone]
    intro hz
    simp [hz] at this
  let W x := form B x + Polynomial.C (form A x)
  have he (t : K) : (fun x => (W x).eval t) = form (V t) + form A := by
    funext x
    simp only [W, Pi.add_apply, form, V, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have hv : V 0 = P := by funext l s x; simp [V, B, apply_ite]
  rw [← hv, ← he]
  apply path_closure W Q hQ
  intro t ht
  refine ⟨V t, ?_, he t⟩
  intro s
  have hdet : (N t s).det ≠ 0 := by
    simp only [Q, Polynomial.eval_prod, heval, prod_ne_zero_iff] at ht
    exact ht s (mem_univ _)
  have hsurj : Function.Surjective (N t s).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hdet))
  choose c hc using fun j => hsurj (A j s)
  refine ⟨fun j l => ∑ y, if e s y = l then c j y else 0, fun j x => ?_⟩
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]
  simpa only [Matrix.mulVec, dotProduct, N, mul_comm] using congrFun (hc j) x

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
open Finset

variable {K : Type} [Field K] {d m : ℕ}

private theorem exchange (u : Fin m → Fin d → K) (P : Fin d → K) (X Y : Fin m → K)
    (h : ∀ j, ∑ l, u j l * P l = X j) :
    ∑ l, P l * (∑ j, u j l * Y j) = ∑ j, X j * Y j := by
  simp_rw [mul_sum, ← h, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pole (P Q H : Fin d → K) (X Y Z E F : Fin m → K) (G : K)
    (u v : Fin m → Fin d → K) (hu : ∀ j, ∑ l, u j l * P l = X j)
    (hv : ∀ j, ∑ l, v j l * Q l = Y j) :
    ∃ W : Polynomial K,
      W.eval 0 = (∑ l, P l * Q l * H l) + (∑ j, X j * Y j * Z j) + (∑ j, E j * F j * G) ∧
      ∀ t : K, t ≠ 0 → W.eval t =
        (∑ l, P l * Q l * (H l + G / t ^ 4)) +
        (∑ j, (X j + t * E j) * (Y j + t * F j) * (Z j + G / t ^ 2)) +
        (∑ l, (P l + t ^ 3 * ∑ j, v j l * E j) *
          (Q l + t ^ 2 * ∑ j, u j l * (Y j + t * F j)) * (-G / t ^ 4)) := by
  let A l := ∑ j, v j l * E j
  let B t l := ∑ j, u j l * (Y j + t * F j)
  let C := Polynomial.C (R := K)
  let T := Polynomial.X (R := K)
  let W := C (∑ l, P l * Q l * H l) +
    (∑ j, (C (X j) + T * C (E j)) * (C (Y j) + T * C (F j)) * C (Z j)) +
    C (∑ j, E j * F j * G) -
    (∑ l, C (A l) * (∑ j, C (u j l) * (C (Y j) + T * C (F j)))) * (T * C G)
  have he (t : K) : W.eval t = (∑ l, P l * Q l * H l) +
      (∑ j, (X j + t * E j) * (Y j + t * F j) * Z j) +
      (∑ j, E j * F j * G) - (∑ l, A l * B t l) * (t * G) := by
    simp only [W, C, T, B, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨W, by simp [he], fun t ht => ?_⟩
  have hB : ∑ l, P l * B t l = ∑ j, X j * (Y j + t * F j) := exchange u P X _ hu
  have hA : ∑ l, Q l * A l = ∑ j, Y j * E j := exchange v Q Y E hv
  have h₁ l : P l * Q l * (H l + G / t ^ 4) +
      (P l + t ^ 3 * A l) * (Q l + t ^ 2 * B t l) * (-G / t ^ 4) =
      P l * Q l * H l - P l * B t l * (G / t ^ 2) - Q l * A l * (G / t) - A l * B t l * (t * G) := by
    field_simp; ring
  have h₂ j : (X j + t * E j) * (Y j + t * F j) * (Z j + G / t ^ 2) =
      (X j + t * E j) * (Y j + t * F j) * Z j + X j * (Y j + t * F j) * (G / t ^ 2) +
        Y j * E j * (G / t) + E j * F j * G := by field_simp; ring
  change _ = _ + _ + ∑ l, (P l + t ^ 3 * A l) * (Q l + t ^ 2 * B t l) * (-G / t ^ 4)
  rw [add_right_comm, ← sum_add_distrib]
  simp only [h₁, h₂, sum_sub_distrib, sum_add_distrib, ← sum_mul, hA, hB, he]
  ring

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
open Spectral Finset

variable {K : Type} [Field K] [Infinite K] {X : Leg → Type} [∀ s, Fintype (X s)]
    {d m : ℕ} {a b : Leg}

theorem degeneration (P : Family K X d) (A E : Family K X m) (hm : 0 < m) (hab : a ≠ b)
    (hs : Spans P A) (he : ∀ j l s, s ≠ a → s ≠ b → E j s = E l s) :
    ZClosure {T | table T ≤ (d : Tensor K Leg) + (m : Tensor K Leg) + Tensor.wire K a b d}
      (form P + form A + form E) := by
  obtain ⟨c, hac, hbc⟩ := third hab
  obtain ⟨u, hu⟩ := hs a
  obtain ⟨v, hv⟩ := hs b
  let G := E ⟨0, hm⟩
  have hG j : E j c = G c := he j _ c hac.symm hbc.symm
  let P' (t : K) : Family K X d := fun l s x =>
    if s = c then P l s x + G s x / t ^ 4 else P l s x
  let A' (t : K) : Family K X m := fun j s x =>
    if s = c then A j s x + G s x / t ^ 2 else A j s x + t * E j s x
  let B' (t : K) : Family K X d := fun l s x =>
    if s = a then P l s x + t ^ 3 * ∑ j, v j l * E j s x
    else if s = b then P l s x + t ^ 2 * ∑ j, u j l * (A j s x + t * E j s x)
    else -G s x / t ^ 4
  have hpath (x : ∀ s, X s) : ∃ W : Polynomial K,
      W.eval 0 = form P x + form A x + form E x ∧
      ∀ t, t ≠ 0 → W.eval t = form (P' t) x + form (A' t) x + form (B' t) x := by
    let atX {n : ℕ} (M : Family K X n) (s : Leg) l := M l s (x s)
    obtain ⟨W, h₀, hW⟩ := pole (atX P a) (atX P b) (atX P c) (atX A a) (atX A b)
      (atX A c) (atX E a) (atX E b) (G c (x c)) u v (fun j => hu j _) (fun j => hv j _)
    refine ⟨W, ?_, fun t ht => ?_⟩
    · simpa only [form, prod_three hab hac hbc, hG, atX] using h₀
    · simpa only [form, prod_three hab hac hbc, P', A', B', hac, hbc, hab.symm,
        hac.symm, hbc.symm, ↓reduceIte, atX] using hW t ht
  choose W h₀ hW using hpath
  rw [show form P + form A + form E = (fun x => (W x).eval 0) from (funext h₀).symm]
  apply path_closure W Polynomial.X Polynomial.X_ne_zero
  intro t ht
  rw [Polynomial.eval_X] at ht
  change table _ ≤ _
  rw [show (fun x => (W x).eval t) = form (P' t) + form (A' t) + form (B' t) from
    funext (fun x => hW x t ht)]
  have hB := wire_le (B' t) a b (fun l j s ha hb => by funext x; simp [B', ha, hb])
  have hadd {x y x' y' : Tensor K Leg} (hx : x ≤ x') (hy : y ≤ y') : x + y ≤ x' + y' :=
    (Tensor.add_le_add_right _ _ _ hx).trans (by
      rw [add_comm x' y, add_comm x' y']
      exact Tensor.add_le_add_right _ _ _ hy)
  exact (table_add_le _ _).trans (hadd
    ((table_add_le _ _).trans (hadd (form_le (P' t)) (form_le (A' t)))) hB)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
end
end

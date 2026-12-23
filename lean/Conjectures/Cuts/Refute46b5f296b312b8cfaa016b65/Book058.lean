import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book053
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book054
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
open Coloring Transcript

def cost (m k m' k' p w v c c' : ℕ) :=
  50000 * (k + k' + 2) * (c + c' + (2 ^ m + 2 ^ m') * (v + (101 + m + m' + w + k') ^ 60) + 2 ^ (m + p) * (m' + p))

variable {m V k m' V' k' p w n v c c' : ℕ}

private theorem bound (ha : (item w p n).width ≤ v) :
    rawCost m V k m' V' k' p w n v c c' ≤ cost m k m' k' p w v c c' := by
  let K := k + k' + 2
  let N := 2 ^ m + 2 ^ m'
  let B := (101 + m + m' + w + k') ^ 60
  let X := c + c' + N * (v + B) + 2 ^ (m + p) * (m' + p)
  let I := (item w p n).width
  let C := Fintype.card (Slot (2 ^ m) V k)
  let C' := Fintype.card (Slot (2 ^ m') V' k')
  let a := (Fragments.Input w p n).width
  let P := (PeerLayout.input m m' p w).width
  have hi : I = a + w := by simp only [I, a, Format.width_pair, Format.width_addr]
  have hv : N * I ≤ N * (v + B) := Nat.mul_le_mul_left _ (ha.trans (Nat.le_add_right _ _))
  have hs : (Script m m' p w n).width ≤ X := by
    have e : (Script m m' p w n).width = N * I + 2 ^ (m + p) * (m' + p) := by
      simp only [Script, PeerLayout.input, PeerLayout.lengths, I, Fragments.Input,
        Format.width_pair, Format.width_vec, Format.width_addr, N]
      ring
    rw [e]
    unfold X
    omega
  have hP : P ≤ X := by
    rw [Format.width_pair] at hs
    exact (Nat.le_add_right _ _).trans hs
  have hf : (first m m' p w n).width ≤ 3 * X := by
    have e : (first m m' p w n).width = N * (w + I) + P := by
      simp only [first, Redistribute.input, Format.width_pair, Format.width_vec, Format.width_addr, N, I, P]
      ring
    rw [e]
    have hb : N * (w + I) ≤ 2 * X := calc
      _ ≤ N * (2 * I) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (hv.trans (by unfold X; omega))
    omega
  have hb : C + C' ≤ K * N := by
    unfold C C' N
    rw [mul_add]
    exact Nat.add_le_add ((Transcript.card_slots ..).trans (Nat.mul_le_mul_right _ (by omega)))
      ((Transcript.card_slots ..).trans (Nat.mul_le_mul_right _ (by omega)))
  have hh : (C + C') * (I + B) ≤ K * X := calc
    _ ≤ (K * N) * (v + B) := Nat.mul_le_mul hb (Nat.add_le_add_right ha _)
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by unfold X; omega)
  have hrec : ((payloadBank m V k m' V' k').records w p n).width = (C + C') * a := by
    simp only [Bank.records, Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    change Fintype.card (Slot (2 ^ m) V k ⊕ Slot (2 ^ m') V' k') * a = _
    rw [Fintype.card_sum]
  have hmove : (moved m V k m' V' k' p w n).width = (C + C') * I + P := by
    simp only [I, C, C', P, moved, Format.width_pair, Redistribute.output, Fmt.width_pi, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, add_mul]
  have hstage : (staged m V k m' V' k' p w n).width = (C + C') * a + (P + C' * w) := by
    unfold staged
    rw [Format.width_pair, hrec, Format.width_pair, Fmt.width_pi]
    simp only [Format.width_addr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rfl
  have hpow : (100 + (w + k' + 1)) ^ 2 ≤ B :=
    (Nat.pow_le_pow_left (by omega : 100 + (w + k' + 1) ≤ 101 + m + m' + w + k') _).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hr (l b c₀ : ℕ) (hl : l ≤ m + m') (hn : 2 ^ l ≤ N) (hb : b + 1 ≤ K) (hc : c₀ ≤ c + c') :
      Redistribute.cost l b w v c₀ ≤ 10000 * (K * X) := by
    have hp : (101 + l + w) ^ 60 ≤ B := Nat.pow_le_pow_left (by omega) _
    have hle : Redistribute.budget l w v ≤ N * (v + B) := Nat.mul_le_mul hn (Nat.add_le_add_left hp v)
    unfold Redistribute.cost
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hb ((Nat.add_le_add hc hle).trans (Nat.le_add_right _ _)))
  have hr₁ := hr m k c (by omega) (Nat.le_add_right _ _) (by omega) (by omega)
  have hr₂ := hr m' k' c' (by omega) (Nat.le_add_left _ _) (by omega) (by omega)
  have hX : X ≤ K * X := Nat.le_mul_of_pos_left _ (by omega)
  have hsize : cost m k m' k' p w v c c' = 50000 * (K * X) := mul_assoc ..
  unfold rawCost
  rw [hsize, hrec, hstage, hmove]
  have he := Nat.mul_le_mul_left C' hpow
  rw [hi] at hh ⊢
  linarith only [he, hh, hr₁, hr₂, hX, hP, hf, hs, Nat.zero_le (C * w), Nat.zero_le (C' * w),
    Nat.zero_le (C * B), Nat.zero_le (C' * B), Nat.zero_le ((C + C') * a), Nat.zero_le (K * X)]

theorem realize {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (ht : Radix.Tag F m v c) (ht' : Radix.Tag F m' v c')
    (ha : (item w p n).width ≤ v) :
    Map F u L (Script m m' p w n) (Out m V k m' V' k' p w n) pack (cost m k m' k' p w v c c') :=
  (build hu ht ht' ha).mono (bound ha)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script

open Coloring
open scoped Classical
variable {m V k m' V' k' d p w n : ℕ} {x : Payload m V k} {y : Payload m' V' k'}
  {M : Traffic x y d} {hd : d ≤ 2 ^ p} {q : (Script m m' p w n).obj}

structure Bounds (z : (Fragments.Input w p n).obj) : Prop where
  inside : ∀ i, let a := z.2 i
    a.2.1.val + a.2.2.1.val ≤ (z.1 a.1).val
  apart : ∀ i j t, (z.2 i).1 = (z.2 j).1 →
    Intervals.covers (z.2 i).2 t → Intervals.covers (z.2 j).2 t → j = i

def At (z : B n → (Fragments.Entry w p).obj) (port : B p) (pos value : ℕ) : Prop :=
  ∃ i, (z i).1 = port ∧ Intervals.covers (z i).2 pos ∧
    (z i).2.2.2.val + (pos - (z i).2.1.val) = value

structure Valid (M : Traffic x y d) (hd : d ≤ 2 ^ p) (q : (Script m m' p w n).obj) : Prop where
  peer : PeerLayout.Fits M hd q.1
  left : ∀ s, Bounds (q.1.1.1.2 s, q.2.1 s)
  right : ∀ s, Bounds (q.1.1.2.2 s, q.2.2 s)
  send : ∀ e j, At (q.2.1 (M.src e).1) ((M.src e).2.castLE hd) j.val (M.send e j).val
  get : ∀ e j, At (q.2.2 (M.dst e).1) ((M.dst e).2.castLE hd) j.val (M.get e j).val

theorem Valid.pieces (h : Valid M hd q) : M.links.Pieces hd (pack q).1 := by
  let t := pack (V := V) (k := k) (V' := V') (k' := k') q
  have hempty : Bounds (empty w p n) := by
    constructor
    · simp [empty]
    · simp [Intervals.covers, empty]
  have hs (s) : Bounds (t.1 s) := by
    unfold t
    rcases s with s | s
    · cases he : x.seat.read s with
      | none => rw [empty_source h.peer s he]; exact hempty
      | some a => rw [(x.seat.valid _ _).mp he, source h.peer a]; exact h.left a
    · cases he : y.seat.read s with
      | none => rw [empty_destination h.peer s he]; exact hempty
      | some a => rw [(y.seat.valid _ _).mp he, destination h.peer a]; exact h.right a
  refine ⟨fits h.peer, fun s => (hs s).inside, fun s => (hs s).apart, ?_⟩
  rintro ⟨e, _|_⟩ j
  · change At (t.1 (.inl (x.seat.write (M.src e).1))).2 ((M.src e).2.castLE hd) j.val (M.send e j).val
    unfold t
    rw [source h.peer]
    exact h.send _ _
  · change At (t.1 (.inr (y.seat.write (M.dst e).1))).2 ((M.dst e).2.castLE hd) j.val (M.get e j).val
    unfold t
    rw [destination h.peer]
    exact h.get _ _

def decode (hd : d ≤ 2 ^ p) : (Script m m' p w n).obj →
    (PeerLayout.S m V k m' V' k' d).control.obj := command hd ∘ pack

theorem Valid.represents (h : Valid M hd q) : M.links.Represents (decode hd q) :=
  Script.represents hd M h.peer h.pieces

theorem Valid.carries (h : Valid M hd q) (a : (Fmt.payload m V k).obj) (b : (Fmt.payload m' V' k').obj) :
    (PeerLayout.S m V k m' V' k' d).Carries (decode hd q) a b ↔ M.links.Matches a b :=
  Bank.Links.Represents.carries M.links h.represents a b

theorem decode_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} {v c c' : ℕ}
    (hu : 3 ≤ u) (hd : d ≤ 2 ^ p) (ht : Radix.Tag F m v c) (ht' : Radix.Tag F m' v c')
    (ha : (item w p n).width ≤ v) :
    Map F u L (Script m m' p w n) (PeerLayout.S m V k m' V' k' d).control
      (decode hd) (cost m k m' k' p w v c c' + commandCost m V k m' V' k' d p w n) := by
  have h := realize (V := V) (V' := V') (k := k) (k' := k') (L := L) hu ht ht' ha
  have hc := command_net (m := m) (m' := m') (V := V) (V' := V') (k := k) (k' := k')
    (w := w) (n := n) hd (F := F) (L := L) hu
  unfold decode
  exact h.comp hc

end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring Finset

variable {w p n : ℕ} (x : (Input w p n).obj)

abbrev port (i : B n) := (x i).1
abbrev len (i : B n) := (x i).2.1.val
abbrev pos (i : B n) := (x i).2.2.1
abbrev offset (i : B n) := (x i).2.2.2.val
def extent (c : B p) := ((pack x).1 c).val
def start (i : B n) := ((pack x).2 i).2.1.val

def Unique : Prop := ∀ i j, 0 < len x i → 0 < len x j →
  port x i = port x j → pos x i = pos x j → i = j

theorem inside (hx : Fits x) (i : B n) : start x i + len x i ≤ extent x (port x i) := by
  rw [start, starts _ hx, extent, lengths _ hx]
  let f := univ.filter fun j => port x j = port x i ∧ pos x j < pos x i
  change (∑ j ∈ f, len x j) + len x i ≤ _
  rw [add_comm, ← sum_insert (by simp [f] : i ∉ f)]
  exact sum_le_sum_of_subset (insert_subset (by simp) (by
    intro j hj
    simpa using (mem_filter.mp hj).2.1))

theorem earlier_le (hx : Fits x) {i j : B n} (hc : port x i = port x j)
    (ho : pos x i < pos x j) : start x i + len x i ≤ start x j := by
  rw [start, start, starts _ hx, starts _ hx]
  let f := univ.filter fun u => port x u = port x i ∧ pos x u < pos x i
  change (∑ u ∈ f, len x u) + len x i ≤ _
  rw [add_comm, ← sum_insert (by simp [f] : i ∉ f)]
  refine sum_le_sum_of_subset (insert_subset (mem_filter.mpr ⟨mem_univ _, hc, ho⟩) ?_)
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.1.trans hc, (mem_filter.mp hu).2.2.trans ho⟩

theorem bounds (hx : Fits x) (hu : Unique x) : Payload.Script.Bounds (pack x) := by
  refine ⟨inside _ hx, fun i j t h hi hj => ?_⟩
  change port x i = port x j at h
  change start x i ≤ t ∧ t < start x i + len x i at hi
  change start x j ≤ t ∧ t < start x j + len x j at hj
  rcases lt_trichotomy (pos x i) (pos x j) with hlt|he|hgt
  · have := earlier_le x hx h hlt
    omega
  · exact (hu _ _ (by omega) (by omega) h he).symm
  · have := earlier_le x hx h.symm hgt
    omega

abbrev Block (c : B p) := Σ i : {i // port x i = c}, Fin (len x i.val)

def index (hx : Fits x) (c : B p) (i : Block x c) : Fin (extent x c) :=
  ⟨start x i.1.val + i.2.val, (Nat.add_lt_add_left i.2.isLt _).trans_le
    ((inside x hx _).trans_eq (congrArg (extent x) i.1.2))⟩

theorem index_covers (hx : Fits x) (c : B p) (i : Block x c) :
    Intervals.covers ((pack x).2 i.1.val).2 (index x hx c i).val :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.2.isLt _⟩

theorem index_bijective (hx : Fits x) (hu : Unique x) (c : B p) :
    Function.Bijective (index x hx c) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    have ha := index_covers x hx c ⟨i, a⟩
    have hb := index_covers x hx c ⟨j, b⟩
    rw [he] at ha
    have eq : j = i := Subtype.ext ((bounds x hx hu).apart i.val j.val _ (i.2.trans j.2.symm) ha hb)
    subst j
    have h := congrArg Fin.val he
    have : a = b := Fin.ext (Nat.add_left_cancel h)
    rw [this]
  · simp only [Block, Fintype.card_sigma, Fintype.card_fin]
    rw [extent, lengths _ hx]
    exact (sum_subtype _ (by simp) (len x)).symm

def channel (hx : Fits x) (hu : Unique x) (c : B p) : Block x c ≃ Fin (extent x c) :=
  Equiv.ofBijective (index x hx c) (index_bijective x hx hu c)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan

open Coloring Finset
variable {E : Type} {m V k d p w n : ℕ}

abbrev Rows (m w p n : ℕ) := B m → (Input w p n).obj

def name (hd : d ≤ 2 ^ p) (place : E ↪ B m × Fin d) (e : E) := (place e).2.castLE hd

def size (hd : d ≤ 2 ^ p) (place : E ↪ B m × Fin d) (x : Rows m w p n) (e : E) :=
  extent (x (place e).1) (name hd place e)

structure Side (u : Payload m V k) (hd : d ≤ 2 ^ p) (place : E ↪ B m × Fin d)
    (x : Rows m w p n) : Prop where
  fits : ∀ b, Fits (x b)
  unique : ∀ b, Unique (x b)
  bound : ∀ b i, 0 < len (x b) i → offset (x b) i + len (x b) i ≤ u.length b
  apart : ∀ b i j a t, a < len (x b) i → t < len (x b) j →
    offset (x b) i + a = offset (x b) j + t → i = j
  assigned : ∀ b i, 0 < len (x b) i → ∃ e, (place e).1 = b ∧ name hd place e = port (x b) i

def Covers (u : Payload m V k) (x : Rows m w p n) : Prop :=
  ∀ b t, t < u.length b → ∃ i a, a < len (x b) i ∧ offset (x b) i + a = t

def Hit (x : (Input w p n).obj) (c : B p) (t z : ℕ) : Prop :=
  ∃ i a, port x i = c ∧ a < len x i ∧ start x i + a = t ∧ offset x i + a = z

namespace Hit
variable {x : (Input w p n).obj} {c : B p} {t z z' : ℕ}

theorem at_bit (h : Hit x c t z) : Payload.Script.At (pack x).2 c t z := by
  obtain ⟨i, a, hc, ha, rfl, rfl⟩ := h
  refine ⟨i, hc, ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ha _⟩, ?_⟩
  change offset x i + (start x i + a - start x i) = _
  omega

theorem determined (hx : Fits x) (hu : Unique x) (h : Hit x c t z) (h' : Hit x c t z') : z = z' := by
  obtain ⟨i, hi, ht, he⟩ := h.at_bit
  obtain ⟨j, hj, ht', he'⟩ := h'.at_bit
  have hij := (bounds x hx hu).apart i j t (hi.trans hj.symm) ht ht'
  subst j
  exact he.symm.trans he'

end Hit

namespace Side

variable {u : Payload m V k} {hd : d ≤ 2 ^ p} {place : E ↪ B m × Fin d} {x : Rows m w p n}
    (h : Side u hd place x)

include h in
theorem filled (e : E) (t : Fin (size hd place x e)) :
    ∃ v : Fin (u.length (place e).1), Hit (x (place e).1) (name hd place e) t.val v.val := by
  let Y := x (place e).1
  let c := name hd place e
  obtain ⟨⟨i, a⟩, ha⟩ := (index_bijective Y (h.fits _) (h.unique _) c).2 t
  have hb := (Nat.add_lt_add_left a.isLt (offset Y i.val)).trans_le
    (h.bound _ _ (Nat.zero_lt_of_lt a.isLt))
  exact ⟨⟨_, hb⟩, i.val, a.val, i.2, a.isLt, congrArg Fin.val ha, rfl⟩

include h in
theorem separate {e e' : E} {a b v : ℕ} (he : (place e).1 = (place e').1)
    (ha : Hit (x (place e).1) (name hd place e) a v)
    (hb : Hit (x (place e').1) (name hd place e') b v) : e = e' ∧ a = b := by
  rw [he] at ha
  obtain ⟨i, k, hi, hk, ht, hu⟩ := ha
  obtain ⟨j, l, hj, hl, ht', hu'⟩ := hb
  have hij := h.apart _ _ _ _ _ hk hl (hu.trans hu'.symm)
  subst j
  have hn : name hd place e = name hd place e' := hi.symm.trans hj
  have hkl : k = l := Nat.add_left_cancel (hu.trans hu'.symm)
  have hv := congrArg Fin.val hn
  exact ⟨place.injective (Prod.ext he (Fin.ext hv)), by rw [← ht, ← ht', hkl]⟩

def point (e : E) : Fin (size hd place x e) ↪ Fin (u.length (place e).1) where
  toFun t := (h.filled e t).choose
  inj' := by
    intro a b he
    have ha := (h.filled e a).choose_spec
    have hb := (h.filled e b).choose_spec
    change (h.filled e a).choose = (h.filled e b).choose at he
    rw [he] at ha
    exact Fin.ext (h.separate rfl ha hb).2

theorem spec (e : E) (t : Fin (size hd place x e)) :
    Hit (x (place e).1) (name hd place e) t.val (h.point e t).val :=
  (h.filled e t).choose_spec

theorem used (e : E) (i : B n) (hi : port (x (place e).1) i = name hd place e)
    (a : ℕ) (ha : a < len (x (place e).1) i) :
    ∃ t : Fin (size hd place x e), t.val = start (x (place e).1) i + a ∧
      (h.point e t).val = offset (x (place e).1) i + a := by
  let t := index _ (h.fits _) _ ⟨⟨i, hi⟩, ⟨a, ha⟩⟩
  exact ⟨t, rfl, Hit.determined (h.fits _) (h.unique _) (h.spec e t) ⟨i, a, hi, ha, rfl, rfl⟩⟩

include h in
theorem occupied (b : B m) (c : B p) (hc : 0 < extent (x b) c) :
    ∃ e, (place e).1 = b ∧ name hd place e = c := by
  obtain ⟨⟨i, a⟩, _⟩ := (index_bijective _ (h.fits b) (h.unique b) c).2 ⟨0, hc⟩
  obtain ⟨e, he, hi⟩ := h.assigned b i.val (Nat.zero_lt_of_lt a.isLt)
  exact ⟨e, he, hi.trans i.2⟩

theorem onto (hc : Covers u x) (j : u.Bit) :
    ∃ e t, (⟨(place e).1, h.point e t⟩ : u.Bit) = j := by
  obtain ⟨b, ⟨t, ht⟩⟩ := j
  obtain ⟨i, a, ha, rfl⟩ := hc b t ht
  obtain ⟨e, rfl, he⟩ := h.assigned b i (Nat.zero_lt_of_lt ha)
  obtain ⟨j, _, hj⟩ := h.used e i he.symm a ha
  exact ⟨e, j, congrArg (Sigma.mk _) (Fin.ext hj)⟩

end Side
end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring Finset

variable {w p n : ℕ} (x : (Input w p n).obj)

def amount (c : B p) (o : B n) := ∑ i with port x i = c ∧ pos x i = o, len x i

theorem amount_pos (c : B p) (o : B n) (h : 0 < amount x c o) :
    ∃ i, 0 < len x i ∧ port x i = c ∧ pos x i = o := by
  obtain ⟨i, hi, he⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨i, Nat.pos_of_ne_zero he, (mem_filter.mp hi).2⟩

theorem amount_at (hu : Unique x) (i : B n) (hi : 0 < len x i) :
    amount x (port x i) (pos x i) = len x i := by
  refine sum_eq_single i (fun j hj hn => ?_) (by simp)
  obtain ⟨hc, ho⟩ := (mem_filter.mp hj).2
  by_contra! hz
  exact hn (hu _ _ (Nat.pos_of_ne_zero hz) hi hc ho)

private theorem grouped (c : B p) (s : Finset (B n)) :
    ∑ j ∈ s, amount x c j = ∑ i with port x i = c ∧ pos x i ∈ s, len x i := by
  simpa only [amount, filter_filter] using
    sum_fiberwise_eq_sum_filter (univ.filter (fun i => port x i = c)) s (pos x) (len x)

theorem extent_eq (h : Fits x) (c : B p) : extent x c = ∑ j, amount x c j := by
  rw [extent, lengths _ h, grouped]
  simp only [mem_univ, and_true]

theorem start_eq_sum (h : Fits x) (i : B n) :
    start x i = ∑ j ∈ Iio (pos x i), amount x (port x i) j := by
  rw [start, starts _ h, grouped]
  simp only [mem_Iio]

variable {E : Type} {m V k m' V' k' d : ℕ}

def Match (hd : d ≤ 2 ^ p) (src : E ↪ B m × Fin d) (dst : E ↪ B m' × Fin d)
    (x : Rows m w p n) (y : Rows m' w p n) : Prop :=
  ∀ e o, amount (x (src e).1) (name hd src e) o = amount (y (dst e).1) (name hd dst e) o

variable {hd : d ≤ 2 ^ p} {src : E ↪ B m × Fin d} {dst : E ↪ B m' × Fin d}
    {x : Rows m w p n} {y : Rows m' w p n} {u : Payload m V k} {v : Payload m' V' k'}
    (hx : Side u hd src x) (hy : Side v hd dst y) (h : Match hd src dst x y)

include hx hy h in
theorem Match.size_eq (e : E) : size hd src x e = size hd dst y e := by
  unfold size
  rw [extent_eq _ (hx.fits _), extent_eq _ (hy.fits _)]
  exact sum_congr rfl fun j _ => h e j

structure Paired (hd : d ≤ 2 ^ p) (src : E ↪ B m × Fin d) (dst : E ↪ B m' × Fin d)
    (x : Rows m w p n) (y : Rows m' w p n) (e : E) (i j : B n) : Prop where
  source : port (x (src e).1) i = name hd src e
  target : port (y (dst e).1) j = name hd dst e
  order : pos (x (src e).1) i = pos (y (dst e).1) j
  left : 0 < len (x (src e).1) i
  right : 0 < len (y (dst e).1) j

include hx hy h in
theorem Match.aligned {e : E} {i j : B n} (hp : Paired hd src dst x y e i j) :
    len (x (src e).1) i = len (y (dst e).1) j ∧ start (x (src e).1) i = start (y (dst e).1) j := by
  constructor
  · rw [← amount_at _ (hx.unique _) i hp.left, ← amount_at _ (hy.unique _) j hp.right,
      hp.source, hp.target, hp.order]
    exact h _ _
  · rw [start_eq_sum _ (hx.fits _), start_eq_sum _ (hy.fits _), hp.source, hp.target, hp.order]
    exact sum_congr rfl fun j _ => h e j

include hx h in
theorem Match.partner {e : E} {i : B n} (hc : port (x (src e).1) i = name hd src e)
    (hi : 0 < len (x (src e).1) i) : ∃ j, Paired hd src dst x y e i j := by
  have he := amount_at _ (hx.unique _) i hi
  rw [hc, h] at he
  obtain ⟨j, hj, hc', ho⟩ := amount_pos _ _ _ (he.symm ▸ hi)
  exact ⟨j, hc, hc', ho.symm, hi, hj⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring

variable {E : Type} {w p n m V k m' V' k' d : ℕ}
variable {hd : d ≤ 2 ^ p} {src : E ↪ B m × Fin d} {dst : E ↪ B m' × Fin d}
    {x : Rows m w p n} {y : Rows m' w p n} {u : Payload m V k} {v : Payload m' V' k'}
    (hx : Side u hd src x) (hy : Side v hd dst y) (h : Match hd src dst x y) (hc : Covers v y)

def traffic : Payload.Traffic u v d where
  E := E
  src := src
  dst := dst
  length := size hd src x
  send := hx.point
  get e := (finCongr (h.size_eq hx hy e)).toEmbedding.trans (hy.point e)
  disjoint_send e e' i j he hv := hx.separate he (hx.spec e i) (hv.symm ▸ hx.spec e' j)
  disjoint_get e e' i j he hv := by
    let i' := i.cast (h.size_eq hx hy e)
    let j' := j.cast (h.size_eq hx hy e')
    change (hy.point e i').val = (hy.point e' j').val at hv
    exact hy.separate he (hy.spec e i') (hv.symm ▸ hy.spec e' j')
  covers j := by
    obtain ⟨e, t, ht⟩ := hy.onto hc j
    exact ⟨e, t.cast (h.size_eq hx hy e).symm, ht⟩

def assemble (u : B m → B w) (v : B m' → B w) (x : Rows m w p n) (y : Rows m' w p n)
    (peer : B (m + p) → B (m' + p)) : (Payload.Script m m' p w n).obj :=
  ((((u, fun i => (pack (x i)).1), (v, fun i => (pack (y i)).1)), peer),
    (fun i => (pack (x i)).2), (fun i => (pack (y i)).2))

theorem valid (a : B m → B w) (b : B m' → B w) (peer : B (m + p) → B (m' + p))
    (ha : ∀ i, (a i).val = u.length i) (hb : ∀ i, (b i).val = v.length i)
    (hp : ∀ e, 0 < size hd src x e → peer (PeerLayout.post hd (src e)) = PeerLayout.post hd (dst e)) :
    Payload.Script.Valid (traffic hx hy h hc) hd (assemble a b x y peer) := by
  refine ⟨⟨ha, hb, fun _ => rfl, fun e => (h.size_eq hx hy e).symm,
    hx.occupied, hy.occupied, hp⟩, fun _ => bounds _ (hx.fits _) (hx.unique _),
    fun _ => bounds _ (hy.fits _) (hy.unique _), fun e j => (hx.spec e j).at_bit,
    fun e j => (hy.spec e (j.cast (h.size_eq hx hy e))).at_bit⟩

theorem get_of_paired {e : E} {i j : B n} (hp : Paired hd src dst x y e i j) {a : ℕ}
    (ha : a < len (x (src e).1) i) :
    ∃ t : Fin ((traffic hx hy h hc).length e), t.val = start (x (src e).1) i + a ∧
      ((traffic hx hy h hc).send e t).val = offset (x (src e).1) i + a ∧
      ((traffic hx hy h hc).get e t).val = offset (y (dst e).1) j + a := by
  obtain ⟨he, hs⟩ := h.aligned hx hy hp
  obtain ⟨t, ht, hu⟩ := hx.used e i hp.source a ha
  obtain ⟨r, hr, hv⟩ := hy.used e j hp.target a (ha.trans_eq he)
  have eq : t.cast (h.size_eq hx hy e) = r := Fin.ext (ht.trans (by rw [hs, hr]))
  refine ⟨t, ht, hu, ?_⟩
  change (hy.point e (t.cast (h.size_eq hx hy e))).val = _
  rwa [eq]

theorem transmission (e : E) (t : Fin ((traffic hx hy h hc).length e)) :
    ∃ i j a, Paired hd src dst x y e i j ∧ a < len (x (src e).1) i ∧
      ((traffic hx hy h hc).send e t).val = offset (x (src e).1) i + a ∧
      ((traffic hx hy h hc).get e t).val = offset (y (dst e).1) j + a := by
  obtain ⟨i, a, hp, ha, ht, _⟩ := hx.spec e t
  obtain ⟨j, hj⟩ := h.partner hx hp (Nat.zero_lt_of_lt ha)
  obtain ⟨r, hr, hs, hg⟩ := get_of_paired hx hy h hc hj ha
  rw [show t = r from Fin.ext (ht.symm.trans hr.symm)]
  exact ⟨i, j, a, hj, ha, hs, hg⟩

theorem carries_iff (P : E → ℕ → ℕ → Prop) :
    (∀ e t, P e ((traffic hx hy h hc).send e t).val ((traffic hx hy h hc).get e t).val) ↔
      ∀ e i j, Paired hd src dst x y e i j → ∀ a, a < len (x (src e).1) i →
        P e (offset (x (src e).1) i + a) (offset (y (dst e).1) j + a) := by
  constructor
  · intro H e i j hp a ha
    obtain ⟨t, _, hs, hg⟩ := get_of_paired hx hy h hc hp ha
    rw [← hs, ← hg]
    exact H e t
  · intro H e t
    obtain ⟨i, j, a, hp, ha, hs, hg⟩ := transmission hx hy h hc e t
    rw [hs, hg]
    exact H _ _ _ hp _ ha

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)
  {V k V' k' : ℕ} (hx : S.Fits x V k) (hy : U.Fits y V' k')

def transferTo := S.transfer U hx hy (p.boundary ∘ q.boundary.symm)

theorem transfer_named (i : slots a ⊕ slots b) :
    p.transferTo q hx hy (U.index y hy (q.boundary i)) = S.index x hx (p.boundary i) := by
  simp only [transferTo, transfer, Function.comp_apply, Equiv.symm_apply_apply]

variable {l w n : ℕ} (cmd : (Payload.Script S.m U.m l w n).obj)

def Supplies : Prop :=
  ∃ M : Payload.Traffic (S.payload x hx) (U.payload y hy) (2 ^ l),
    Payload.Script.Valid M le_rfl cmd ∧ ∀ e t, p.transferTo q hx hy (M.target e t) = M.source e t

variable {p q hx hy cmd}

theorem Supplies.carries (hs : p.Supplies q hx hy cmd) (i : Val a) (j : Val b)
    (out : (Fmt.payload U.m V' k').obj) :
    ((PeerLayout.S S.m V k U.m V' k' (2 ^ l))).Carries (Payload.Script.decode le_rfl cmd) (S.store x hx (p.exterior i j)) out ↔
      U.store y hy (q.exterior i j) = out := by
  obtain ⟨M, hv, he⟩ := hs
  have hp : (p.exterior i j ∘ (S.index x hx).symm) ∘ p.transferTo q hx hy =
      q.exterior i j ∘ (U.index y hy).symm := by
    funext z
    obtain ⟨t, rfl⟩ := (U.index y hy).surjective z
    obtain ⟨k, rfl⟩ := q.boundary.surjective t
    simp only [Function.comp_apply, transfer_named, Equiv.symm_apply_apply, exterior_boundary]
  unfold store
  exact (hv.carries _ _).trans ((M.matches_iff _ he _ _).trans (by rw [hp, eq_comm]))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open scoped Classical

abbrev Ports (m m' : ℕ) (E D : Format) := Format.pair (.vec m E) (.vec m' D)

variable {m m' w p n : ℕ} (q : B (m + p) → B (m' + p))

def organize (x : (Ports m m' (Row w p n) (Row w p n)).obj) : ((Payload.Script m m' p w n)).obj :=
  ((((fun i => (x.1 i).1, fun i => (x.1 i).2.1), (fun i => (x.2 i).1, fun i => (x.2 i).2.1)), q),
    (fun i => (x.1 i).2.2), (fun i => (x.2 i).2.2))

def emit (x : (Ports m m' (entries w p n) (entries w p n)).obj) : ((Payload.Script m m' p w n)).obj :=
  assemble (total ∘ x.1) (total ∘ x.2) (offsets ∘ x.1) (offsets ∘ x.2) q

def emitCost (m m' w p n : ℕ) :=
  (2 ^ m + 2 ^ m') * (2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140) +
    ((Ports m m' (Row w p n) (Row w p n)).width + 34 * (Payload.Script m m' p w n).width)

private theorem send (F : Type) [Field F] : Circuit F (Ports m m' (Row w p n) (Row w p n)) (Payload.Script m m' p w n) (organize q)
    ((Ports m m' (Row w p n) (Row w p n)).width + 34 * ((Payload.Script m m' p w n)).width) := by
  apply Window.Tile.project_const
  rintro ((((⟨i, j⟩|⟨i, j⟩)|(⟨i, j⟩|⟨i, j⟩))|⟨i, j⟩)|⟨i, j⟩|⟨i, j⟩)
  · exact .inl ⟨.inl (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr (m' + p)).code (q i) j, fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr (.inr j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr j)), fun _ => rfl⟩

theorem emit_net (F : Type) [Field F] :
    Circuit F (Ports m m' (entries w p n) (entries w p n)) (Payload.Script m m' p w n) (emit q) (emitCost m m' w p n) := by
  let M := 2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140
  obtain ⟨k, hk, he⟩ := cheap_entries F w p n
  have make : Circuit F (entries w p n) (Row w p n) compile M := hk.mono (by unfold M; omega)
  have both := (Circuit.map _ (fun _ : B m => make)).par (Circuit.map _ (fun _ : B m' => make))
  have go := both.comp (send (w := w) (n := n) q F)
  have equal : (organize q ∘ Prod.map (fun (x : (Format.vec m (entries w p n)).obj) i => compile (x i))
    (fun (x : (Format.vec m' (entries w p n)).obj) i => compile (x i))) = emit q := rfl
  rw [equal] at go
  simpa only [emitCost, add_mul] using go

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
open Coloring

abbrev Family (w z n : ℕ) := Format.vec z (entries w z n)
abbrev depth (z n : ℕ) := 1 + (z + n)
abbrev Key (n : ℕ) := Format.pair .bit (.addr n)

variable {z n w : ℕ}

def address : B (depth z n) ≃ B 1 × B z × B n :=
  (Assembly.Match.rowIndex 1 (z + n)).trans ((Equiv.refl _).prodCongr (Assembly.Match.rowIndex z n))

def query (i : B n) : B (depth z n) := address.symm (1, 0, i)

def body (x : (Family w z n).obj) (t : B (depth z n)) : (header w z n).obj :=
  let a := address t
  if a.1 = 0 then (a.2.1, (x a.2.1 a.2.2).2) else (0, 0, a.2.2)

def mark (t : B (depth z n)) (v : (header w z n).obj) : (Key n).obj :=
  (if (address t).1 = 0 then decide (v.2.1 = 0) else false, v.2.2)

def keys (x : (Family w z n).obj) := (Key n).keys (fun t => mark t (body x t))

def run (x : (Family w z n).obj) (i : B n) := body x (groupFirst (keys x) (query i))

private theorem first_key (x : (Family w z n).obj) (i : B n) :
    let t := groupFirst (keys x) (query i)
    mark t (body x t) = (false, i) := by
  have h := (Key n).serial.injective (first_spec (keys x) (query i)).1
  exact h.trans (by simp [mark, query, body])

theorem origin (x : (Family w z n).obj) (i : B n) (hi : 0 < (run x i).2.1.val) :
    ∃ c j, 0 < (x c j).2.1.val ∧ (x c j).2.2 = i ∧ run x i = (c, (x c j).2) := by
  let t := groupFirst (keys x) (query i)
  change 0 < (body x t).2.1.val at hi
  by_cases he : (address t).1 = 0
  · have hk : (body x t).2.2 = i := congrArg Prod.snd (first_key x i)
    simp only [body, he, ite_true] at hi hk
    exact ⟨_, _, hi, hk, ite_eq_left he⟩
  · simp [body, he] at hi

theorem positive (x : (Family w z n).obj) (c : B z) (j : B n)
    (hj : 0 < (x c j).2.1.val) : 0 < (run x (x c j).2.2).2.1.val := by
  let i := (x c j).2.2
  let t := groupFirst (keys x) (query i)
  let r : B (depth z n) := address.symm (0, c, j)
  have hn : (x c j).2.1 ≠ 0 := (show 0 < (x c j).2.1 from hj).ne'
  have eq : keys x r = keys x (query i) := by
    simp [keys, Format.keys, r, query, mark, body, hn, i]
  have hle : t ≤ r := (first_spec _ _).2 _ eq
  have he : (address t).1 = 0 := by
    by_contra he
    apply hle.not_gt
    rw [← address.symm_apply_apply t]
    exact (Scheme.rowIndex_lt _ _).mpr (.inl (pos_iff_ne_zero.mpr he))
  have hk : (mark t (body x t)).1 = false := congrArg Prod.fst (first_key x i)
  simp only [mark, he, ite_true, decide_eq_false_iff_not] at hk
  exact (show 0 < (body x t).2.1 from pos_iff_ne_zero.mpr hk)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)
  {z w n : ℕ}

abbrev Entries (m w z n : ℕ) := B m → (entries w z n).obj

structure Spec (child : B U.m ≃ B S.m × B z) (shift : S.Span → U.Span)
    (skip : S.Span → ℕ) (left right : S.Span → B n)
    (send : Entries S.m w z n) (take : Entries U.m w z n) : Prop where
  parent : ∀ t, 0 < S.borderLen x t → (child (shift t).1.1).1 = t.1.1
  bits : ∀ i, let u := (p.boundary i).val; let v := (q.boundary i).val
    v.1 = shift u.1 ∧ v.2.val = skip u.1 + u.2.val
  ordered : ∀ t t', 0 < S.borderLen x t → 0 < S.borderLen x t' →
    t.1.1 = t'.1.1 → S.spanOrd t < S.spanOrd t' → left t < left t'
  merged : ∀ t t', 0 < S.borderLen x t → 0 < S.borderLen x t' →
    (shift t).1.1 = (shift t').1.1 → right t < right t' →
    U.spanOrd (shift t) < U.spanOrd (shift t') ∨
      (shift t = shift t' ∧ skip t + S.borderLen x t ≤ skip t')
  source : ∀ t, 0 < S.borderLen x t →
    let a := send t.1.1 (left t)
    a.1 = (child (shift t).1.1).2 ∧ a.2.1.val = S.borderLen x t ∧ a.2.2 = left t
  target : ∀ t, 0 < S.borderLen x t →
    let a := take (shift t).1.1 (right t)
    a.1 = 0 ∧ a.2.1.val = S.borderLen x t ∧ a.2.2 = left t
  sourceCover : ∀ v i, 0 < (send v i).2.1.val →
    ∃ t, 0 < S.borderLen x t ∧ t.1.1 = v ∧ left t = i
  targetCover : ∀ v i, 0 < (take v i).2.1.val →
    ∃ t, 0 < S.borderLen x t ∧ (shift t).1.1 = v ∧ right t = i

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Finset
open scoped Classical

namespace SpanPlan
variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj}
  {a b : Wire} {G : Diagram F a b} (p : S.Presentation r G) {z w n : ℕ}

abbrev Edge (a b : Wire) := slots a ⊕ slots b
abbrev here (i : Edge a b) := S.owner r (p.boundary i)
abbrev span (i : Edge a b) := (p.boundary i).val.1
abbrev sub (i : Edge a b) := (p.boundary i).val.2.val

structure Tiles (x : Entries S.m w z n) (row : Edge a b → B n) (off : Edge a b → ℕ) : Prop where
  bound : ∀ i, off i < (x (here p i) (row i)).2.1.val
  full : ∀ v j k, k < (x v j).2.1.val → ∃ i, here p i = v ∧ row i = j ∧ off i = k
  apart : ∀ i j, here p i = here p j → row i = row j → off i = off j → i = j
  sorted : ∀ i j, here p i = here p j → row i < row j ∨ row i = row j ∧ off i < off j →
    S.spanOrd (span p i) < S.spanOrd (span p j) ∨ span p i = span p j ∧ sub p i < sub p j

namespace Tiles
variable {p} {x : Entries S.m w z n} {row : Edge a b → B n} {off : Edge a b → ℕ}
  (h : Tiles p x row off) (v : B S.m)

private def orig (i : S.fiber r v) := p.boundary.symm i.val
private theorem local_host (i : S.fiber r v) : here p (orig (p:=p) v i) = v := by
  simp only [here, orig, Equiv.apply_symm_apply]; exact i.property

private abbrev L (x : Entries S.m w z n) (i : B n) := (x v i).2.1.val

private def tile : S.fiber r v ≃ Σ i : B n, Fin (L v x i) := by
  let g (i : S.fiber r v) := orig (p:=p) v i
  have host (i) : here p (g i) = v := local_host v i
  let f (i : S.fiber r v) : Σ j, Fin (L v x j) :=
    ⟨row (g i), ⟨off (g i), by simpa only [host] using h.bound (g i)⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j eq
    have e := h.apart (g i) (g j) ((host i).trans (host j).symm)
      (congrArg Sigma.fst eq) (congrArg (fun a => a.2.val) eq)
    exact Subtype.ext (p.boundary.symm.injective e)
  · rintro ⟨j, k⟩
    obtain ⟨i, hi, hj, hk⟩ := h.full _ _ k.val k.isLt
    refine ⟨⟨p.boundary i, hi⟩, ?_⟩
    apply Sigma.ext
    · simpa only [f, g, orig, Equiv.symm_apply_apply] using hj
    · apply (Fin.heq_ext_iff (by simp [f, g, orig, hj])).mpr
      simpa only [f, g, orig, Equiv.symm_apply_apply] using hk

include h in
theorem total_eq : (∑ i, (x v i).2.1.val) = S.load r v := by
  simpa only [Fintype.card_sigma, Fintype.card_fin, Scheme.load] using (Fintype.card_congr (h.tile v)).symm

variable {V k : ℕ} (hs : S.Fits r V k)

omit [Field F] in
private theorem index_lt (i j : S.exposed r) (hh : S.owner r i = S.owner r j)
    (ho : S.spanOrd i.val.1 < S.spanOrd j.val.1 ∨ i.val.1 = j.val.1 ∧ i.val.2.val < j.val.2.val) :
    (S.index r hs i).2.val < (S.index r hs j).2.val := by
  rw [S.index_val, S.index_val, hh]
  rcases ho with ho|⟨eq, hij⟩
  · have less : S.spanIndex i.val.1 < S.spanIndex j.val.1 := by
      change (Match.rowIndex _ _).symm
        ((Match.rowIndex S.h S.k).symm i.val.1.1.2, i.val.1.2) <
        (Match.rowIndex _ _).symm ((Match.rowIndex S.h S.k).symm j.val.1.1.2, j.val.1.2)
      simp [Scheme.spanOrd, Scheme.row, Scheme.rowIndex_lt, Prod.ext_iff] at ho ⊢
      tauto
    have small (u : S.exposed r) : u.val.2.val < S.extent r (S.owner r u) (S.spanIndex u.val.1) := by
      simp [Scheme.extent, Scheme.owner, u.property]
    have hi := small i
    rw [hh] at hi
    exact Routing.offset_lt (S.extent r (S.owner r j)) Fin.val
      (u := ⟨_, ⟨_, hi⟩⟩) (z := ⟨_, ⟨_, small j⟩⟩) less
  · rw [congrArg S.spanIndex eq]
    exact Nat.add_lt_add_left hij _

include h in
theorem ordinal (a : Edge a b) :
    (S.index r hs (p.boundary a)).2.val =
      (∑ j with j < row a, (x (here p a) j).2.1.val) + off a := by
  let v := here p a
  let e := (h.tile v).trans ((Routing.pack (L v x) Fin.val
    (fun _ _ _ _ he => Fin.ext he)).trans (finCongr (h.total_eq v)))
  let f (q : S.fiber r v) := orig (p:=p) v q
  have key (i j : S.fiber r v) (hi : e i < e j) :
      row (f i) < row (f j) ∨ row (f i) = row (f j) ∧ off (f i) < off (f j) := by
    rcases lt_trichotomy (row (f i)) (row (f j)) with lt|eq|gt
    · exact .inl lt
    · change Routing.offset (L v x) Fin.val (row (f i)) + off (f i) <
        Routing.offset (L v x) Fin.val (row (f j)) + off (f j) at hi
      exact .inr ⟨eq, by rw [eq] at hi; omega⟩
    · exact (hi.not_gt (Routing.offset_lt (L v x) Fin.val (u := h.tile v j) (z := h.tile v i) gt)).elim
  let idx (i : S.fiber r v) : Fin (S.load r v) :=
    ⟨(S.index r hs i.val).2.val, by
      have hb := (S.index r hs i.val).2.isLt
      change _ < S.load r (S.owner r i.val) at hb
      rwa [i.property] at hb⟩
  have mono : StrictMono (idx ∘ e.symm) := by
    intro i j hij
    let u := e.symm i
    let w := e.symm j
    have ho := h.sorted (f u) (f w) ((local_host v u).trans (local_host v w).symm)
      (key u w (by simpa [u, w] using hij))
    have ea (t : S.fiber r v) : p.boundary (f t) = t.val := p.boundary.apply_symm_apply _
    change (S.index r hs u.val).2.val < (S.index r hs w.val).2.val
    apply index_lt hs _ _ (u.property.trans w.property.symm)
    unfold span sub at ho
    rwa [ea u, ea w] at ho
  let i : S.fiber r v := ⟨p.boundary a, rfl⟩
  have he := congrFun mono.eq_id (e i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] at he
  have hi := congrArg Fin.val he
  change _ = (∑ j with j < row (f i), (x v j).2.1.val) + off (f i) at hi
  rwa [show f i = a from p.boundary.symm_apply_apply a] at hi

end Tiles
end SpanPlan
end OAI.LinearAlgebra.MatrixExponent.Assembly
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {u m n : ℕ} {L : Set (Table F)}
  {X Y : Snapshot.{v} F x y} {C D : Format}

theorem Transforms.checked (hu : 3 ≤ u) (R : Selected X Y C)
    (head : X.state → C.obj → Val x → Val y → D.obj)
    (first : Assembly.Computes F u L (X.port.pair C) D
      (fun p : (X.state × C.obj) × Val x × Val y => (X.encode p.1.1 p.2.1 p.2.2, p.1.2))
      (fun p => head p.1.1 p.1.2 p.2.1 p.2.2) (fun p => if ((R.index p.1.1).read p.1.2).isSome then 1 else 0) m)
    (second : Assembly.Computes F u L D Y.port
      (fun p : (Σ s, R.choice s) × Val x × Val y => head p.1.1 ((R.index p.1.1).write p.1.2) p.2.1 p.2.2)
      (fun p => Y.encode (R.next p.1.1 p.1.2) p.2.1 p.2.2)
      (fun p => R.scalar p.1.1 p.1.2) n) :
    Transforms F u L X Y (m + n + 4 * C.width) := by
  let _ := Fintype.ofFinite D.obj
  obtain ⟨f, hf, ef⟩ := first
  obtain ⟨g, hg, eg⟩ := second
  refine Transforms.of_selector hu R (hf.comp hg) fun s a b c t => ?_
  have hc := ef ((s, c), a, b)
  dsimp only at hc
  simp only [hc, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases h : (R.index s).read c with
  | none => simp
  | some i =>
    rw [(R.index s).valid _ _ |>.mp h]
    simp only [Option.isSome_some, ite_true, Option.elim_some, one_mul]
    exact eg (⟨s, i⟩, a, b) t

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {I : Type*} {w s t : ℕ} {L : Set (Table F)}
  {X Y C A B : Format} {x : I → X.obj} {y : I → Y.obj} {c : I → C.obj}
  {a : I → A.obj} {b : I → B.obj} {weight : I → F}

theorem Computes.with_channels (h : Computes F w L X (.pair Y C) x (fun i => (y i, c i)) weight s)
    (k : Computes F w L (.pair C A) B (fun i => (c i, a i)) b (fun _ => 1) t) :
    Computes F w L (.pair X A) (.pair Y B) (fun i => (x i, a i)) (fun i => (y i, b i)) weight (s + t) := by
  let _ := Fintype.ofFinite C.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hj⟩ := k
  refine ⟨_, hf.with_channels hg, ?_⟩
  rintro i ⟨z, v⟩
  change (∑ t, f (x i) (z, t) * g (t, a i) v) =
    @ite F ((y i, b i) = (z, v)) (Classical.propDecidable _) (weight i) 0
  simp only [he, ite_mul, zero_mul]
  by_cases h : y i = z
  · simp only [Prod.mk.injEq, h, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hj, mul_ite, mul_one, mul_zero]
  · simp only [Prod.mk.injEq, h, false_and, ite_false, Finset.sum_const_zero]

variable {m V k m' V' k' p l n v c₁ c₂ : ℕ}

def shipCost (Y : Format) (m V k m' V' k' p l n v c₁ c₂ : ℕ) :=
  4 * Y.width + (Payload.Script.cost m k m' k' p l v c₁ c₂ +
    Payload.Script.commandCost m V k m' V' k' (2 ^ p) p l n)

theorem Computes.shipped {cmd : I → ((Payload.Script m m' p l n)).obj} {f : I → (Fmt.payload m V k).obj}
    {g : I → (Fmt.payload m' V' k').obj}
    (h : Computes F w L X (.pair Y (Payload.Script m m' p l n)) x (fun i => (y i, cmd i)) weight s)
    (ok : ∀ i b, ((PeerLayout.S m V k m' V' k' (2 ^ p))).Carries (Payload.Script.decode le_rfl (cmd i)) (f i) b ↔ g i = b)
    (hw : 3 ≤ w) (sc : Radix.Tag F m v c₁) (dt : Radix.Tag F m' v c₂)
    (room : (Payload.Script.item l p n).width ≤ v)
    (run : Kernel F w L (((PeerLayout.S m V k m' V' k' (2 ^ p))).control.pair (Fmt.payload m V k)) (Fmt.payload m' V' k') (((PeerLayout.S m V k m' V' k' (2 ^ p))).kernel F) t) :
    Computes F w L (.pair X (Fmt.payload m V k)) (.pair Y (Fmt.payload m' V' k'))
      (fun i => (x i, f i)) (fun i => (y i, g i)) weight (s + shipCost Y m V k m' V' k' p l n v c₁ c₂ + t) := by
  let action : ((Payload.Script m m' p l n)).obj → ((PeerLayout.S m V k m' V' k' (2 ^ p))).control.obj := Payload.Script.decode le_rfl
  have decode := Payload.Script.decode_net (V := V) (k := k) (V' := V') (k' := k')
    (L := L) hw (le_rfl : 2 ^ p ≤ 2 ^ p) sc dt room
  have keep := Map.circuit (L := L) hw (Circuit.id F Y)
  have move := Computes.of_map (x := fun i => (y i, cmd i))
    (y := fun i => (y i, action (cmd i))) (keep.par decode) (fun _ => rfl)
  have cmds := h.comp move
  simp only [mul_one] at cmds
  apply cmds.with_channels
  let _ : DecidableEq (Fmt.payload m' V' k').obj := Classical.typeDecidableEq _
  exact ⟨_, run, fun i b => if_congr (ok i b) rfl rfl⟩

universe v
theorem Transforms.deterministic {x y : Wire} {X Y : Snapshot.{v} F x y}
    (q : X.state → Y.state) (he : ∀ i, X.eval i = Y.eval (q i))
    (h : Computes F w L X.port Y.port
      (fun p : X.state × Val x × Val y => X.encode p.1 p.2.1 p.2.2)
      (fun p => Y.encode (q p.1) p.2.1 p.2.2) (fun _ => 1) n) :
    Transforms F w L X Y n := by
  obtain ⟨k, hk, hc⟩ := h
  refine ⟨k, hk, fun i => ⟨Unit, inferInstance, fun _ => q i, fun _ => 1, ?_, ?_⟩⟩
  · intro a b; simp only [he, Fintype.sum_unique, one_mul]
  · intro a b t; simpa only [Fintype.sum_unique] using hc (i, a, b) t

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (z w l : ℕ)

namespace SpanProgram
abbrev Paths := Format.vec l (SpanPlan.header w z (S.h + l))
abbrev Response := Format.pair (Paths S z w l) (.vec z (Paths S z w l))
abbrev Question := Format.pair (.addr S.ℓ) (.addr S.h)
abbrev Grid (A : Format) := Format.vec S.m (.vec S.h A)
abbrev Bank := SpanPlan.Ports S.m (S.m + z) (SpanPlan.entries w z (S.h + l)) (SpanPlan.entries w z (S.h + l))
end SpanProgram

abbrev SpanProgram := B S.ℓ → B S.h → (SpanProgram.Response S z w l).obj

namespace SpanProgram
variable {S z w l}

def query (S : Scheme F) (x : S.format.obj) : (Grid S (Question S)).obj := fun v k => ((x v).2 k, k)

def reorder (x : (Grid S (Response S z w l)).obj) : (Bank S z w l).obj :=
  (fun v j =>
    let a := Match.rowIndex S.h l j
    (x v a.1).1 a.2,
   fun v j =>
    let b := Match.rowIndex S.m z v
    let a := Match.rowIndex S.h l j
    (x b.1 a.1).2 b.2 a.2)

def peer (m z : ℕ) (i : B (m + z)) := (Match.rowIndex (m + z) z).symm (i, 0)

variable (g : SpanProgram S z w l) (x : S.format.obj)

def plan := reorder (S := S) (z := z) (w := w) (l := l) (fun v k => g ((x v).2 k) k)
abbrev send := (plan g x).1
abbrev take := (plan g x).2

def commands := SpanPlan.emit (peer S.m z) (plan g x)

variable [Field F]

def gate := lookup F (Question S) (Response S z w l) (fun a b => @ite F (g a.1 a.2 = b) (Classical.propDecidable _) 1 0)

def size (S : Scheme F) (z w l : ℕ) := (Question S).width + (Response S z w l).width

def cost (S : Scheme F) (z w l : ℕ) :=
  4 * (S.format.width + 34 * (Grid S (Question S)).width) +
    2 ^ S.m * (2 ^ S.h * (1 + (Question S).width + (Response S z w l).width)) +
    4 * ((Grid S (Response S z w l)).width + 2 * (Bank S z w l).width) +
    4 * SpanPlan.emitCost S.m (S.m + z) w z (S.h + l)

theorem action {u : ℕ} {P : Set (Table F)} (hu : 3 ≤ u) (hw : size S z w l ≤ u) (hg : gate g ∈ P) :
    Map F u P S.format (Payload.Script S.m (S.m + z) z w (S.h + l)) (commands g) (cost S z w l) := by
  have start : Circuit F S.format (Grid S (Question S)) (query S)
      (S.format.width + 34 * (Grid S (Question S)).width) := by
    apply Window.Tile.project_const
    rintro ⟨v, k, j|j⟩
    · exact .inl ⟨(v, .inr (k, j)), fun _ => rfl⟩
    · exact .inr ⟨(Format.addr S.h).code k j, fun _ => rfl⟩
  have one : Map F u P (Question S) (Response S z w l) (fun a => g a.1 a.2) (1 + ((Question S)).width + ((Response S z w l)).width) := Kernel.lookup hw hg
  have all := Map.vec _ (fun _ : B S.m => Map.vec _ (fun _ : B S.h => one))
  have split : Circuit F (Grid S (Response S z w l)) (Bank S z w l) reorder
      ((Grid S (Response S z w l)).width + 2 * (Bank S z w l).width) := by
    let tap : (Bank S z w l).pins → (Grid S (Response S z w l)).pins
      | .inl (v, j, t) => (v, (Match.rowIndex S.h l j).1, .inl ((Match.rowIndex S.h l j).2, t))
      | .inr (v, j, t) => ((Match.rowIndex S.m z v).1, (Match.rowIndex S.h l j).1,
          .inr ((Match.rowIndex S.m z v).2, (Match.rowIndex S.h l j).2, t))
    exact Circuit.project tap (by rintro _ (⟨v, j, t⟩|⟨v, j, t⟩) <;> rfl)
  have post := SpanPlan.emit_net (w := w) (n := S.h + l) (peer S.m z) F
  exact (((Map.circuit hu start).comp all).comp (Map.circuit hu split)).comp (Map.circuit hu post)

end SpanProgram
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
open Coloring

variable (F : Type) [Field F] (w z n : ℕ)

private theorem cheap_mark (j : B (depth z n)) : Cheap F 0 ((4 + 3 * (z + n + w))) (header w z n) (Key n) (mark j) 20 := by
  have ha : ((header w z n)).width ≤ 2 ^ 0 * (100 + ((4 + 3 * (z + n + w)))) ^ 1 := by simp [header]; omega
  have hw : (Format.addr w).width ≤ 2 ^ 0 * (100 + ((4 + 3 * (z + n + w)))) ^ 1 := by simp; omega
  have hb : Format.bit.width ≤ 2 ^ 0 * (100 + ((4 + 3 * (z + n + w)))) ^ 1 := by simp; omega
  have i := Cheap.id F ha
  unfold mark
  by_cases he : (address j).1 = 0
  · simp only [ite_eq_left he]
    have eq := (i.snd.fst.pair (Cheap.const F ha hw 0)).comp (cheap_eq F (show w ≤ (4 + 3 * (z + n + w)) by omega))
    exact (eq.pair i.snd.snd).mono (by decide)
  · simp only [ite_eq_right he]
    exact ((Cheap.const F ha hb false).pair i.snd.snd).mono (by decide)

private theorem body_net : Circuit F (Family w z n) (Format.vec (depth z n) (header w z n)) body ((Family w z n).width + 34 * ((Format.vec (depth z n) (header w z n))).width) := by
  apply Window.Tile.project_const
  rintro ⟨j, i⟩
  by_cases he : (address j).1 = 0
  · cases i with
    | inl a =>
      refine .inr ⟨(Format.addr z).code (address j).2.1 a, ?_⟩
      intro x
      change (Format.addr z).code (body x j).1 a = _
      rw [body, ite_eq_left he]
    | inr b =>
      refine .inl ⟨((address j).2.1, (address j).2.2, .inr b), ?_⟩
      intro x
      change (Format.pair (.addr w) (.addr n)).code (body x j).2 b = _
      rw [body, ite_eq_left he]
      rfl
  · refine .inr ⟨((header w z n)).code (0, 0, (address j).2.2) i, ?_⟩
    intro x
    change ((header w z n)).code (body x j) i = _
    rw [body, ite_eq_right he]

theorem cheap : Cheap F (depth z n) ((4 + 3 * (z + n + w))) (Family w z n) (entries w z n) run 200 := by
  have hm : ((header w z n)).width ≤ (4 + 3 * (z + n + w)) := by simp [header]; omega
  have big : ((Format.vec (depth z n) (header w z n))).width ≤ 2 ^ (depth z n) * (100 + ((4 + 3 * (z + n + w)))) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have mid : (Family w z n).width ≤ ((Format.vec (depth z n) (header w z n))).width := by
    simp only [Family, entries, Format.width_vec, ← mul_assoc, ← pow_add]
    gcongr
    unfold depth
    omega
  have low : (entries w z n).width ≤ ((Format.vec (depth z n) (header w z n))).width := by
    simp only [entries, Format.width_vec]
    gcongr
    unfold depth
    omega
  have init : Cheap F (depth z n) ((4 + 3 * (z + n + w))) (Family w z n) (Format.vec (depth z n) (header w z n)) body 2 := by
    refine ⟨_, body_net F w z n, ?_⟩
    calc
      _ ≤ 100 * (2 ^ (depth z n) * (100 + ((4 + 3 * (z + n + w)))) ^ 1) := by omega
      _ ≤ _ := by rw [mul_comm 100, pow_succ (100 + ((4 + 3 * (z + n + w)))) 1, ← mul_assoc]; gcongr; omega
  have room : (depth z n) + (Key n).width ≤ (4 + 3 * (z + n + w)) := by simp [Key, depth]; omega
  have mark' := Cheap.map _ (fun j => cheap_mark F w z n j)
  have key := mark'.comp (cheap_keys (Key n) F (depth z n) (k := (4 + 3 * (z + n + w))) (by omega))
  have find := key.comp ((cheap_first F (depth z n) (Key n).width).widen room)
  have read := ((Cheap.id F big).pair find).comp (Cheap.lookup F (depth z n) ((4 + 3 * (z + n + w))) (header w z n) (by omega) hm)
  have out : Cheap F (depth z n) ((4 + 3 * (z + n + w))) (Format.vec (depth z n) (header w z n)) (entries w z n) (fun x i => x (query i)) 2 :=
    Cheap.project F big (low.trans big) (fun i => (query i.1, i.2)) (fun _ _ => rfl)
  exact ((init.comp read).comp out).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

namespace SpanPlan

variable (m m' w p n : ℕ)

private theorem width_row : (Row w p n).width = w + 2 ^ p * w + 2 ^ n * (p + 3 * w) := by
  simp only [Row, Fragments.Input, Fragments.Entry, Intervals.span, Format.width_pair, Format.width_vec, Format.width_addr]
  ring

theorem emit_price : emitCost m m' w p n =
    (2 ^ m + 2 ^ m') * (2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140 + 35 * (w + 2 ^ p * w + 2 ^ n * (p + 3 * w))) +
      34 * 2 ^ (m + p) * (m' + p) := by
  have hs : (Payload.Script m m' p w n).width =
      (2 ^ m + 2 ^ m') * (Row w p n).width + 2 ^ (m + p) * (m' + p) := by
    simp only [Payload.Script, PeerLayout.input, PeerLayout.lengths, Row, Fragments.Input,
      Format.width_pair, Format.width_vec, Format.width_addr]
    ring
  rw [emitCost, hs, Ports, Format.width_pair, Format.width_vec, Format.width_vec, width_row]
  generalize (100 + (2 * n + p + w)) ^ 140 = B
  ring

end SpanPlan

namespace SpanProgram
variable {F : Type} (S : Scheme F) (z w l : ℕ)

theorem size_eq : size S z w l = S.ℓ + S.h + (1 + 2 ^ z) * 2 ^ l * (z + w + (S.h + l)) := by
  simp only [size, Question, Response, Paths, SpanPlan.header, Format.width_vec, Format.width_pair, Format.width_addr]
  ring

theorem price : cost S z w l =
    4 * 2 ^ S.m * (2 ^ S.d * S.m) +
    2 ^ (S.m + S.h) * (1 + 4 * S.ℓ + 137 * (S.ℓ + S.h) + 13 * (1 + 2 ^ z) * 2 ^ l * (z + w + (S.h + l))) +
    4 * SpanPlan.emitCost S.m (S.m + z) w z (S.h + l) := by
  simp only [cost, Scheme.format, Grid, Question, Response, Paths, Bank,
    SpanPlan.Ports, SpanPlan.entries, SpanPlan.header, Format.width_pair, Format.width_vec, Format.width_addr, pow_add]
  ring

end SpanProgram
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  {z w n : ℕ}

theorem sub_lt (p : S.Presentation x G) (i : Edge a b) :
    sub p i < S.borderLen x (span p i) := by
  rw [S.len_at x (p.boundary i)]
  exact (p.boundary i).val.2.isLt

theorem span_pos (p : S.Presentation x G) (i : Edge a b) :
    0 < S.borderLen x (span p i) := Nat.zero_lt_of_lt (sub_lt p i)

theorem exists_bit (p : S.Presentation x G) (t : S.Span) (k : ℕ)
    (hk : k < S.borderLen x t) : ∃ i, span p i = t ∧ sub p i = k := by
  unfold Scheme.borderLen at hk
  split_ifs at hk with ht
  · obtain ⟨i, he⟩ := p.boundary.surjective ⟨⟨t, ⟨k, hk⟩⟩, ht⟩
    exact ⟨i, congrArg (fun u => u.val.1) he, congrArg (fun u => u.val.2.val) he⟩
  · omega

private theorem bit_eq {i j : Edge a b} (hh : span p i = span p j) (hs : sub p i = sub p j) :
    i = j := by
  apply p.boundary.injective
  apply Subtype.ext
  exact Sigma.ext hh ((Fin.heq_ext_iff (congrArg (S.width x) hh)).mpr hs)

namespace Spec

variable {child : B U.m ≃ B S.m × B z} {shift : S.Span → U.Span}
  {skip : S.Span → ℕ} {left right : S.Span → B n}
  {send : Entries S.m w z n} {take : Entries U.m w z n}
  (h : Spec p q child shift skip left right send take)
include h

theorem left_inj {t t' : S.Span} (ht : 0 < S.borderLen x t) (ht' : 0 < S.borderLen x t')
    (hv : t.1.1 = t'.1.1) (he : left t = left t') : t = t' := by
  rcases lt_trichotomy (S.spanOrd t) (S.spanOrd t') with hh|hh|hh
  · exact ((h.ordered t t' ht ht' hv hh).ne he).elim
  · exact S.ext_span hv hh
  · exact ((h.ordered t' t ht' ht hv.symm hh).ne he.symm).elim

theorem right_inj {t t' : S.Span} (ht : 0 < S.borderLen x t) (ht' : 0 < S.borderLen x t')
    (hv : (shift t).1.1 = (shift t').1.1) (he : right t = right t') : t = t' := by
  apply h.left_inj ht ht'
  · rw [← h.parent _ ht, ← h.parent _ ht', hv]
  · rw [← (h.target _ ht).2.2, ← (h.target _ ht').2.2, hv, he]

private theorem moved (i : Edge a b) : here q i = (shift (span p i)).1.1 :=
  congrArg (fun t : U.Span => t.1.1) (h.bits i).1

theorem leftTiles : Tiles p send (left ∘ span p) (sub p) where
  bound i := (sub_lt p i).trans_eq (h.source _ (span_pos p i)).2.1.symm
  full v j k hk := by
    obtain ⟨t, ht, rfl, rfl⟩ := h.sourceCover v j (Nat.zero_lt_of_lt hk)
    obtain ⟨i, rfl, hi⟩ := exists_bit p t k (hk.trans_eq (h.source t ht).2.1)
    exact ⟨i, rfl, rfl, hi⟩
  apart i j hv he hs := bit_eq (h.left_inj (span_pos p i) (span_pos p j) hv he) hs
  sorted i j hv hh := by
    rcases hh with hl|⟨he, hs⟩
    · left
      change left (span p i) < left (span p j) at hl
      rcases lt_trichotomy (S.spanOrd (span p i)) (S.spanOrd (span p j)) with ho|ho|ho
      · exact ho
      · exact (hl.ne (congrArg left (S.ext_span hv ho))).elim
      · exact (hl.not_gt (h.ordered _ _ (span_pos p j) (span_pos p i) hv.symm ho)).elim
    · exact .inr ⟨h.left_inj (span_pos p i) (span_pos p j) hv he, hs⟩

theorem rightTiles : Tiles q take (right ∘ span p) (sub p) where
  bound i := by
    rw [h.moved i]
    exact (sub_lt p i).trans_eq (h.target _ (span_pos p i)).2.1.symm
  full v j k hk := by
    obtain ⟨t, ht, rfl, rfl⟩ := h.targetCover v j (Nat.zero_lt_of_lt hk)
    obtain ⟨i, rfl, hi⟩ := exists_bit p t k (hk.trans_eq (h.target t ht).2.1)
    exact ⟨i, h.moved i, rfl, hi⟩
  apart i j hv he hs := by
    rw [h.moved i, h.moved j] at hv
    exact bit_eq (h.right_inj (span_pos p i) (span_pos p j) hv he) hs
  sorted i j hv hh := by
    rw [h.moved i, h.moved j] at hv
    have hi : span q i = shift (span p i) ∧ sub q i = skip (span p i) + sub p i := h.bits i
    have hj : span q j = shift (span p j) ∧ sub q j = skip (span p j) + sub p j := h.bits j
    simp only [hi.1, hj.1, hi.2, hj.2]
    rcases hh with hl|⟨he, hs⟩
    · rcases h.merged _ _ (span_pos p i) (span_pos p j) hv hl with ho|⟨he, hk⟩
      · exact .inl ho
      · exact .inr ⟨he, by have := sub_lt p i; omega⟩
    · rw [h.right_inj (span_pos p i) (span_pos p j) hv he]
      exact .inr ⟨rfl, Nat.add_lt_add_left hs _⟩

end Spec
end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open scoped Classical

def childDst (m z : ℕ) : B m ↪ B m × B z :=
  ⟨fun v => (v, 0), fun _ _ he => congrArg Prod.fst he⟩

namespace Spec
variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  {z w n : ℕ} {child : B U.m ≃ B S.m × B z} {shift : S.Span → U.Span}
  {skip : S.Span → ℕ} {left right : S.Span → B n}
  {send : Entries S.m w z n} {take : Entries U.m w z n}
  (h : Spec p q child shift skip left right send take)
include h

private theorem send_hit {v : B U.m} {i o : B n}
    (hp : 0 < len (offsets (send (child v).1)) i)
    (hc : port (offsets (send (child v).1)) i = (child v).2)
    (ho : pos (offsets (send (child v).1)) i = o) :
    ∃ t, 0 < S.borderLen x t ∧ left t = i ∧ left t = o ∧ (shift t).1.1 = v := by
  obtain ⟨t, ht, hv, hi⟩ := h.sourceCover _ _ hp
  obtain ⟨hs, _, he⟩ := h.source t ht
  rw [hv, hi] at hs he
  exact ⟨t, ht, hi, hi.trans (he.symm.trans ho),
    child.injective (Prod.ext ((h.parent _ ht).trans hv) (hs.symm.trans hc))⟩

private theorem take_hit {v : B U.m} {j o : B n}
    (hp : 0 < len (offsets (take v)) j)
    (ho : pos (offsets (take v)) j = o) :
    ∃ t, 0 < S.borderLen x t ∧ right t = j ∧ left t = o ∧ (shift t).1.1 = v := by
  obtain ⟨t, ht, hv, hj⟩ := h.targetCover _ _ hp
  have he := (h.target t ht).2.2
  rw [hv, hj] at he
  exact ⟨t, ht, hj, he.symm.trans ho, hv⟩

theorem is_pair {v : B U.m} {i j : B n}
    (hp : Paired le_rfl child.toEmbedding (childDst U.m z) (offsets ∘ send) (offsets ∘ take) v i j) :
    ∃ t, 0 < S.borderLen x t ∧ left t = i ∧ right t = j ∧ (shift t).1.1 = v := by
  obtain ⟨s, _, hi, ho, _⟩ := h.send_hit hp.left hp.source hp.order
  obtain ⟨t, ht, hj, he, hv⟩ := h.take_hit hp.right rfl
  exact ⟨t, ht, he.trans (ho.symm.trans hi), hj, hv⟩

theorem matched (hl : ∀ v, Unique (offsets (send v))) (hr : ∀ v, Unique (offsets (take v))) :
    Match le_rfl child.toEmbedding (childDst U.m z) (offsets ∘ send) (offsets ∘ take) := by
  intro v o
  let l := offsets (send (child v).1)
  let r := offsets (take v)
  change amount l (child v).2 o = amount r 0 o
  have agree (t : S.Span) (ht : 0 < S.borderLen x t) (ho : left t = o) (hv : (shift t).1.1 = v) :
      amount l (child v).2 o = amount r 0 o := by
    have hs := h.source t ht
    have hd := h.target t ht
    rw [← h.parent t ht, hv] at hs
    rw [hv] at hd
    have hs' : port l (left t) = _ ∧ len l (left t) = _ ∧ pos l (left t) = _ := hs
    have hd' : port r (right t) = _ ∧ len r (right t) = _ ∧ pos r (right t) = _ := hd
    have a := amount_at l (hl _) _ (hs'.2.1.symm ▸ ht)
    have b := amount_at r (hr _) _ (hd'.2.1.symm ▸ ht)
    rw [hs'.1, hs'.2.2, hs'.2.1, ho] at a
    rw [hd'.1, hd'.2.2, hd'.2.1, ho] at b
    exact a.trans b.symm
  by_cases hs : 0 < amount l (child v).2 o
  · obtain ⟨i, hi, hc, ho⟩ := amount_pos _ _ _ hs
    obtain ⟨t, ht, _, he, hv⟩ := h.send_hit hi hc ho
    exact agree t ht he hv
  by_cases hd : 0 < amount r 0 o
  · obtain ⟨j, hj, _, ho⟩ := amount_pos _ _ _ hd
    obtain ⟨t, ht, _, he, hv⟩ := h.take_hit hj ho
    exact agree t ht he hv
  omega

end Spec
end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Tiles
open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj}
  {a b : Wire} {G : Diagram F a b} {p : S.Presentation r G} {z w n V k : ℕ}
  {x : Entries S.m w z n} {row : Edge a b → B n} {off : Edge a b → ℕ}
  (h : Tiles p x row off) (hs : S.Fits r V k) (hk : k < w)
include h hs hk

theorem small (v : B S.m) : (∑ i, (x v i).2.1.val) < 2 ^ w := by
  rw [h.total_eq v]
  exact (hs.2 v).trans_lt (Nat.pow_lt_pow_right (by decide) hk)

theorem total_at (v : B S.m) : (total (x v)).val = (S.payload r hs).length v :=
  (total_val _ (h.small hs hk v)).trans (h.total_eq v)

theorem at_bit (i : Edge a b) :
    (S.index r hs (p.boundary i)).2.val = offset (offsets (x (here p i))) (row i) + off i := by
  rw [h.ordinal hs i]
  exact congrArg (· + off i) (offset_val _ (h.small hs hk _) _).symm

theorem covers : Covers (S.payload r hs) (offsets ∘ x) := by
  intro v t ht
  obtain ⟨i, hi⟩ := (p.boundary.trans (S.index r hs)).surjective ⟨v, ⟨t, ht⟩⟩
  have hv : here p i = v := congrArg Sigma.fst hi
  have ho : (S.index r hs (p.boundary i)).2.val = t := congrArg (fun z => z.2.val) hi
  rw [h.at_bit hs hk i, hv] at ho
  exact ⟨row i, off i, hv ▸ h.bound i, ho⟩

theorem side {E : Type} {d : ℕ} (hd : d ≤ 2 ^ z) (place : E ↪ B S.m × Fin d)
    (hu : ∀ v, Unique (offsets (x v)))
    (hp : ∀ v j, 0 < (x v j).2.1.val →
      ∃ e, (place e).1 = v ∧ name hd place e = (x v j).1) :
    Side (S.payload r hs) hd place (offsets ∘ x) := by
  have val v i : offset ((offsets ∘ x) v) i = Routing.offset (fun j => (x v j).2.1.val) Fin.val i :=
    offset_val _ (h.small hs hk v) i
  refine ⟨?_, hu, ?_, ?_, hp⟩
  · intro v c
    exact (sum_le_sum_of_subset (subset_univ _)).trans_lt (h.small hs hk v)
  · intro v i hi
    let l := len ((offsets ∘ x) v) i
    have hh := (Routing.offsetIndex (fun j => (x v j).2.1.val) Fin.val
      ⟨i, ⟨l - 1, Nat.sub_lt hi Nat.one_pos⟩⟩).isLt
    change Routing.offset _ _ i + (l - 1) < _ at hh
    rw [← val, h.total_eq] at hh
    change _ + l ≤ S.load r v
    omega
  · intro v i j a t hi hj he
    rw [val, val] at he
    let l := fun i => (x v i).2.1.val
    let e := Routing.pack l Fin.val (fun _ _ _ _ eq => Fin.ext eq)
    have eq : e ⟨i, ⟨a, hi⟩⟩ = e ⟨j, ⟨t, hj⟩⟩ := Fin.ext he
    exact congrArg Sigma.fst (e.injective eq)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Tiles
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Spec
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  {z w n V k V' k' : ℕ} {child : B U.m ≃ B S.m × B z} {shift : S.Span → U.Span}
  {skip : S.Span → ℕ} {left right : S.Span → B n}
  {send : Entries S.m w z n} {take : Entries U.m w z n}
  (h : Spec p q child shift skip left right send take)
  (hx : S.Fits x V k) (hy : U.Fits y V' k') (hs : k < w) (ht : k' < w)
include h

private theorem sourceUnique (v : B S.m) : Unique (offsets (send v)) := by
  intro i j hi hj _ he
  obtain ⟨t, ht, hv, rfl⟩ := h.sourceCover v i hi
  obtain ⟨t', ht', hv', rfl⟩ := h.sourceCover v j hj
  change (send v (left t)).2.2 = (send v (left t')).2.2 at he
  have hh := (h.source _ ht).2.2
  have hh' := (h.source _ ht').2.2
  rw [hv] at hh
  rw [hv'] at hh'
  rwa [hh, hh'] at he

private theorem targetUnique (v : B U.m) : Unique (offsets (take v)) := by
  intro i j hi hj _ he
  obtain ⟨t, ht, hv, rfl⟩ := h.targetCover v i hi
  obtain ⟨t', ht', hv', rfl⟩ := h.targetCover v j hj
  apply congrArg right
  apply h.left_inj ht ht'
  · rw [← h.parent _ ht, ← h.parent _ ht', hv, hv']
  · rw [← (h.target _ ht).2.2, ← (h.target _ ht').2.2, hv, hv']
    exact he

include hs in
private theorem srcSide : Side (S.payload x hx) le_rfl child.toEmbedding (offsets ∘ send) := by
  apply h.leftTiles.side hx hs le_rfl _ h.sourceUnique
  intro v j _
  exact ⟨child.symm (v, (send v j).1), by simp, by simp [name]⟩

include ht in
private theorem dstSide : Side (U.payload y hy) le_rfl (childDst U.m z) (offsets ∘ take) := by
  apply h.rightTiles.side hy ht le_rfl _ h.targetUnique
  intro v j hj
  obtain ⟨t, ht, rfl, rfl⟩ := h.targetCover v j hj
  exact ⟨(shift t).1.1, rfl, (h.target t ht).1.symm⟩

include hs ht in
theorem supplies :
    p.Supplies q hx hy
      (emit (fun i => (Match.rowIndex U.m z).symm (child.symm (Match.rowIndex S.m z i), 0))
        (send, take)) := by
  have a := h.srcSide hx hs
  have b := h.dstSide hy ht
  have c := h.matched h.sourceUnique h.targetUnique
  have d := h.rightTiles.covers hy ht
  let M := traffic a b c d
  refine ⟨M, ?_, ?_⟩
  · refine valid a b c d _ _ _ (h.leftTiles.total_at hx hs) (h.rightTiles.total_at hy ht) ?_
    intro e _
    change (Match.rowIndex U.m z).symm
      (child.symm (Match.rowIndex S.m z ((Match.rowIndex S.m z).symm (child e))), 0) =
        (Match.rowIndex U.m z).symm (e, 0)
    simp
  · intro e k
    obtain ⟨i, j, n, paired, hn, hi, hj⟩ := transmission a b c d e k
    obtain ⟨t, hp, rfl, rfl, hv⟩ := h.is_pair paired
    have hu : (child e).1 = t.1.1 := hv ▸ h.parent t hp
    change n < (send (child e).1 (left t)).2.1.val at hn
    rw [hu, (h.source t hp).2.1] at hn
    obtain ⟨z, hz, hoff⟩ := exists_bit p t n hn
    have hleft : here p z = (child e).1 := (congrArg (fun t : S.Span => t.1.1) hz).trans hu.symm
    have hright : here q z = e := (congrArg (fun u : U.Span => u.1.1) (h.bits z).1).trans
      ((congrArg (fun t => (shift t).1.1) hz).trans hv)
    have hl : S.index x hx (p.boundary z) = M.source e k := by
      refine Sigma.ext hleft ((Fin.heq_ext_iff (congrArg (S.payload x hx).length hleft)).mpr ?_)
      rw [h.leftTiles.at_bit hx hs, hleft, Function.comp_apply, hz, hoff]
      exact hi.symm
    have hr : U.index y hy (q.boundary z) = M.target e k := by
      refine Sigma.ext hright ((Fin.heq_ext_iff (congrArg (U.payload y hy).length hright)).mpr ?_)
      rw [h.rightTiles.at_bit hy ht, hright, Function.comp_apply, hz, hoff]
      exact hj.symm
    rw [← hr, ← hl, p.transfer_named]

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Spec
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring Finset
open scoped Classical

variable {F : Type} {d k e : ℕ}

abbrev Key (d : ℕ) := Option (B d) × Bool

def code (d : ℕ) : Key d ↪ B (d + 2) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Key, Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_fin, pow_add]
    have := Nat.one_le_pow d 2 (by decide)
    omega))

def parse (i : B (d + 2)) : Key d := Function.invFun (code d) i

@[simp] theorem parse_code (p : Key d) : parse (code d p) = p :=
  Function.leftInverse_invFun (code d).injective _

variable (P : Assembly.Pattern F d k e) (v : B k)

def lane (i : B e) := code d ((P.peer v i).map Prod.fst, P.direction v i)

def mate (i : B e) := ((P.peer v i).map fun z => z.2.2).getD i

def order (i : B e) := if P.direction v i then mate P v i else i

def length (s : B (d + 2)) := ∑ i with lane P v i = s, P.width v i

def offset (i : B e) :=
  ∑ j with lane P v j = lane P v i ∧ order P v j < order P v i, P.width v j

private theorem prefix_le (i : B e) (a : Finset (B e)) (ha : i ∈ a)
    (hall : ∀ j, lane P v j = lane P v i → order P v j < order P v i → j ∈ a) :
    offset P v i + P.width v i ≤ ∑ j ∈ a, P.width v j := by
  unfold offset
  rw [add_comm, ← sum_insert (by simp)]
  refine sum_le_sum_of_subset (insert_subset ha ?_)
  intro j hj
  exact hall j (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2

theorem inside (i : B e) : offset P v i + P.width v i ≤ length P v (lane P v i) :=
  prefix_le P v i _ (by simp) (fun _ h _ => mem_filter.mpr ⟨mem_univ _, h⟩)

theorem before {i j : B e} (h : lane P v i = lane P v j) (h' : order P v i < order P v j) :
    offset P v i + P.width v i ≤ offset P v j :=
  prefix_le P v i _ (mem_filter.mpr ⟨mem_univ _, h, h'⟩)
    (fun _ a b => mem_filter.mpr ⟨mem_univ _, a.trans h, b.trans h'⟩)

def index (p : P.Pin v) : Σ s, Fin (length P v s) :=
  ⟨lane P v p.1, offset P v p.1 + p.2.val,
    (Nat.add_lt_add_left p.2.isLt _).trans_le (inside P v p.1)⟩

theorem bijective (uniq : ∀ i j, 0 < P.width v i → 0 < P.width v j →
    lane P v i = lane P v j → order P v i = order P v j → i = j) :
    Function.Bijective (index P v) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ he
    have hc : lane P v i = lane P v j := congrArg Sigma.fst he
    have hw : offset P v i + x.val = offset P v j + y.val :=
      congrArg (fun p => p.2.val) he
    have hi := x.isLt
    have hj := y.isLt
    rcases lt_trichotomy (order P v i) (order P v j) with h|h|h
    · have := before P v hc h; omega
    · have h' := uniq _ _ (by omega) (by omega) hc h
      subst j
      rw [show x = y from Fin.ext (by omega)]
    · have := before P v hc.symm h; omega
  · simp only [Pattern.Pin, Fintype.card_sigma, Fintype.card_fin, length, sum_filter]
    rw [sum_comm]; simp

variable (back : B d → B d)

def pattern : Assembly.Pattern F d k (d + 2) where
  width := length P
  direction _ s := (parse s).2
  peer v s := if length P v s = 0 then none else (parse s).1.map fun c =>
    (c, 0, code d (some (back c), !(parse s).2))
  value v x := P.value v fun i j => x (index P v ⟨i, j⟩).1 (index P v ⟨i, j⟩).2

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring Finset
open scoped Classical

variable {F : Type} (S : Scheme F)

abbrev key := Format.pair (.addr S.ℓ) (.vec S.d (.addr S.d))

abbrev scheme : Scheme F :=
  { S with e := S.d + 2, ℓ := (key S).width,
           decode := fun c => let a := (key S).serial.symm c
             pattern (S.decode a.1) a.2 }

theorem label_width : (scheme S).ℓ = S.ℓ + 2 ^ S.d * S.d := by simp [key]

def back (r : S.format.obj) (i : B S.m) (j : B S.d) : B S.d :=
  ∑ k, if (r ((r i).1 j)).1 k = i then k else 0

def rows (r : S.format.obj) : (scheme S).format.obj :=
  fun i => ((r i).1, fun z => (key S).serial ((r i).2 z, back S r i))

abbrev template (D : Template F) : Template F :=
  { D with scheme := scheme D.scheme, order := Equiv.refl _ }

def record (D : Template F) (r : D.format.obj) : (template D).format.obj :=
  (rows D.scheme r.1, r.2)

variable (r : S.format.obj)

theorem at_row (v : S.Vtx) :
    (scheme S).pattern (rows S r) v = pattern (S.pattern r v) (back S r v.1) := by
  simp only [Scheme.pattern, rows, scheme, Equiv.symm_apply_apply]

theorem width (v : S.Vtx) (c : B (S.d + 2)) :
    (scheme S).width (rows S r) (v, c) = length (S.pattern r v) v.2.2 c := by
  rw [Scheme.width, at_row]; rfl

theorem direction (v : S.Vtx) (c : B (S.d + 2)) :
    (scheme S).direction (rows S r) (v, c) = (parse c).2 := by
  rw [Scheme.direction, at_row]; rfl

theorem peer (v : S.Vtx) (c : B (S.d + 2)) :
    (scheme S).peer (rows S r) (v, c) =
      if length (S.pattern r v) v.2.2 c = 0 then none else
      (parse c).1.map fun j => (((r v.1).1 j, v.2.1, 0),
        code S.d (some (back S r v.1 j), !(parse c).2)) := by
  rw [Scheme.peer, at_row]
  simp only [pattern]
  split
  · rfl
  · cases (parse c).1 <;> rfl

abbrev Recip := Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r

theorem back_eq (hr : Recip S r) {i l : B S.m} {j k : B S.d}
    (hj : (r i).1 j = l) (hk : (r l).1 k = i) (hne : i ≠ l) : back S r i j = k := by
  have hu := hr i j (by rw [hj]; exact hne.symm)
  rw [hj] at hu
  have eq a : (r l).1 a = i ↔ a = k := ⟨fun h => hu.unique h hk, fun h => h ▸ hk⟩
  simp only [back, hj, eq, sum_ite_eq', mem_univ, ite_true]

abbrev band (v : S.Vtx) (i : B S.e) := lane (S.pattern r v) v.2.2 i
abbrev priority (v : S.Vtx) (i : B S.e) := order (S.pattern r v) v.2.2 i
abbrev start (v : S.Vtx) (i : B S.e) := offset (S.pattern r v) v.2.2 i

theorem distinct (h : S.Proper r) (v : S.Vtx) (i j : B S.e)
    (hc : band S r v i = band S r v j) (hp : priority S r v i = priority S r v j)
    (hk : S.k = 0) : i = j := by
  have : Subsingleton (B S.k) := by rw [hk]; exact inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨he, hd⟩ := Prod.mk.inj ((code S.d).injective hc)
  unfold priority order at hp
  rw [hd] at hp
  split at hp
  · unfold mate at hp
    cases hi : (S.pattern r v).peer v.2.2 i with
    | none =>
      have hj : (S.pattern r v).peer v.2.2 j = none := by simpa [hi] using he.symm
      simpa [hi, hj] using hp
    | some a =>
      cases hj : (S.pattern r v).peer v.2.2 j with
      | none => simp [hi, hj] at he
      | some b =>
        have hab : a = b := Prod.ext (by simpa [hi, hj] using he)
          (Prod.ext (Subsingleton.elim ..) (by simpa [hi, hj] using hp))
        subst b
        have hi' : S.peer r (v, i) = some (((r v.1).1 a.1, v.2.1, a.2.1), a.2.2) := by simp [Scheme.peer, hi]
        have hj' : S.peer r (v, j) = some (((r v.1).1 a.1, v.2.1, a.2.1), a.2.2) := by simp [Scheme.peer, hj]
        exact congrArg Prod.snd (Option.some.inj ((h _ _ hi').1.symm.trans (h _ _ hj').1))
  · exact hp

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring Finset
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {v w : S.Vtx} {c d : B S.d}

private abbrev other (S : Scheme F) (r : S.format.obj) (v : S.Vtx) := mate (S.pattern r v) v.2.2

structure Contact (S : Scheme F) (r : S.format.obj) (v w : S.Vtx) (c d : B S.d) : Prop where
  left : (r v.1).1 c = w.1
  right : (r w.1).1 d = v.1
  block : v.2.1 = w.2.1
  ne : v.1 ≠ w.1

theorem Contact.symm (h : Contact S r v w c d) : Contact S r w v d c :=
  ⟨h.right, h.left, h.block.symm, h.ne.symm⟩

variable {i j : B S.e}

theorem contact (pr : S.Proper r) (h : S.peer r (v, i) = some (w, j)) (ne : v.1 ≠ w.1) :
    ∃ c d, Contact S r v w c d := by
  have hw := (pr _ _ h).1
  unfold Scheme.peer at h hw
  obtain ⟨q, _, hq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨z, _, hz⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨q.1, z.1, congrArg (fun x => x.1.1) hq, congrArg (fun x => x.1.1) hz,
    congrArg (fun x => x.1.2.1) hq, ne⟩

namespace Contact
variable (h : Contact S r v w c d) (pr : S.Proper r) (hr : Recip S r) (hk : S.k = 0)
include h

include hr in
theorem band_of (he : S.peer r (v, i) = some (w, j)) :
    band S r v i = code S.d (some c, S.direction r (v, i)) ∧ other S r v i = j := by
  obtain ⟨q, hq, ep⟩ := Option.map_eq_some_iff.mp he
  have ea : (r v.1).1 q.1 = w.1 := congrArg (fun x => x.1.1) ep
  have ej : q.2.2 = j := congrArg Prod.snd ep
  have ec : q.1 = c := (back_eq S r hr h.right ea h.ne.symm).symm.trans
    (back_eq S r hr h.right h.left h.ne.symm)
  simp [band, lane, other, mate, Scheme.direction, hq, ec, ej]

include hk in
private theorem peer_of {b : Bool} (hi : band S r v i = code S.d (some c, b)) :
    S.peer r (v, i) = some (w, other S r v i) ∧ S.direction r (v, i) = b := by
  have : Subsingleton (B S.k) := by rw [hk]; exact inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨hp, hd⟩ := Prod.mk.inj ((code S.d).injective hi)
  obtain ⟨q, hq, hc⟩ := Option.map_eq_some_iff.mp hp
  refine ⟨?_, hd⟩
  simp only [Scheme.peer, other, mate, hq, Option.map_some, Option.getD_some, hc, h.left, h.block,
    Subsingleton.elim q.2.1 w.2.2]

include pr hr hk in
private theorem pair {b : Bool} (hi : band S r v i = code S.d (some c, b)) :
    let j := other S r v i
    band S r w j = code S.d (some d, !b) ∧ other S r w j = i ∧
      priority S r v i = priority S r w j ∧ S.width r (v, i) = S.width r (w, j) := by
  intro j
  obtain ⟨hv, hd⟩ := h.peer_of hk hi
  obtain ⟨hw, he, hne⟩ := pr _ _ hv
  obtain ⟨hb, hm⟩ := h.symm.band_of hr hw
  have hs : S.direction r (w, j) = !b := by
    rw [hd] at hne
    change b ≠ S.direction r (w, j) at hne
    cases b <;> simpa using hne.symm
  refine ⟨hb.trans (by rw [hs]), hm, ?_, he⟩
  change (if S.direction r (v, i) then j else i) = (if S.direction r (w, j) then other S r w j else j)
  rw [hd, hs, hm]
  cases b <;> rfl

include pr hr hk in
private theorem sums (b : Bool) (f : B S.e → Prop) [DecidablePred f] :
    (∑ i with band S r v i = code S.d (some c, b) ∧ f (priority S r v i), S.width r (v, i)) =
    (∑ j with band S r w j = code S.d (some d, !b) ∧ f (priority S r w j), S.width r (w, j)) := by
  apply sum_bij' (fun i _ => other S r v i) (fun j _ => other S r w j)
  · intro i hi
    obtain ⟨hc, hf⟩ := (mem_filter.mp hi).2
    obtain ⟨ha, _, he, _⟩ := h.pair pr hr hk hc
    exact mem_filter.mpr ⟨mem_univ _, ha, he ▸ hf⟩
  · intro j hj
    obtain ⟨hd, hf⟩ := (mem_filter.mp hj).2
    obtain ⟨ha, _, he, _⟩ := h.symm.pair pr hr hk hd
    rw [Bool.not_not] at ha
    exact mem_filter.mpr ⟨mem_univ _, ha, he ▸ hf⟩
  · intro i hi; exact (h.pair pr hr hk (mem_filter.mp hi).2.1).2.1
  · intro j hj; exact (h.symm.pair pr hr hk (mem_filter.mp hj).2.1).2.1
  · intro i hi; exact (h.pair pr hr hk (mem_filter.mp hi).2.1).2.2.2

include pr hr hk in
theorem agree (hi : S.peer r (v, i) = some (w, j)) :
    band S r w j = code S.d (some d, !(S.direction r (v, i))) ∧
    length (S.pattern r v) v.2.2 (band S r v i) = length (S.pattern r w) w.2.2 (band S r w j) ∧
    start S r v i = start S r w j := by
  obtain ⟨hc, hj⟩ := h.band_of hr hi
  obtain ⟨hd, _, he, _⟩ := h.pair pr hr hk hc
  rw [hj] at hd he
  refine ⟨hd, ?_, ?_⟩
  · rw [hc, hd]
    have eq := h.sums pr hr hk (S.direction r (v, i)) (fun _ => True)
    simp only [and_true] at eq
    exact eq
  · have eq := h.sums pr hr hk (S.direction r (v, i)) (fun k => k < priority S r v i)
    rw [←hc, ←hd] at eq
    conv at eq => rhs; rw [he]
    exact eq

end Contact
end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring Finset
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj)

def Across := ∀ v w i j, 0 < S.width r (v, i) → S.peer r (v, i) = some (w, j) → v.1 ≠ w.1

def span (q : S.Span) : (scheme S).Span := (q.1, band S r q.1 q.2)

theorem side (q : S.Span) : ((scheme S)).direction (rows S r) (span S r q) = S.direction r q := by
  rw [span, direction, band, lane, parse_code]; rfl

theorem exterior {q : S.Span} (he : S.peer r q = none) : ((scheme S)).peer (rows S r) (span S r q) = none := by
  have h := Option.map_eq_none_iff.mp he
  rw [span, peer]
  simp [band, lane, h]

variable (pr : S.Proper r) (hr : Recip S r) (hk : S.k = 0) (ne : Across S r)
include pr hr hk ne

theorem linked {p q : S.Span} (hp : 0 < S.width r p) (he : S.peer r p = some q) :
    ((scheme S)).peer (rows S r) (span S r p) = some (span S r q) ∧
    ((scheme S)).width (rows S r) (span S r p) = ((scheme S)).width (rows S r) (span S r q) ∧
    start S r p.1 p.2 = start S r q.1 q.2 := by
  obtain ⟨v, i⟩ := p
  obtain ⟨w, j⟩ := q
  obtain ⟨c, d, h⟩ := contact pr he (ne v w i j hp he)
  obtain ⟨hb, hsize, hoff⟩ := h.agree pr hr hk he
  have ha := (h.band_of hr he).1
  refine ⟨?_, ?_, hoff⟩
  · have hn : length (S.pattern r v) v.2.2 (band S r v i) ≠ 0 := by
      have ht := inside (S.pattern r v) v.2.2 i
      change start S r v i + S.width r (v, i) ≤ length (S.pattern r v) v.2.2 (band S r v i) at ht
      omega
    have : Subsingleton (B S.k) := by rw [hk]; exact inferInstanceAs (Subsingleton (Fin 1))
    rw [span, peer, ite_eq_right hn, ha, parse_code]
    simp only [span, Option.map_some, h.left, h.block, back_eq S r hr h.left h.right h.ne, hb,
      Subsingleton.elim (0 : B S.k) w.2.2]
  · exact (width S r _ _).trans (hsize.trans (width S r _ _).symm)

theorem proper : ((scheme S)).Proper (rows S r) := by
  rintro ⟨v, c⟩ y hy
  have hp : length (S.pattern r v) v.2.2 c ≠ 0 := by
    intro h
    have hh := (peer S r v c).symm.trans hy
    rw [ite_eq_left h] at hh; cases hh
  obtain ⟨i, hi, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have hl : band S r v i = c := (mem_filter.mp hi).2
  have hw : 0 < S.width r (v, i) := Nat.pos_of_ne_zero hpos
  have hx : (v, c) = span S r (v, i) := by simp only [span, hl]
  rw [hx] at hy ⊢
  cases he : S.peer r (v, i) with
  | none => rw [exterior S r he] at hy; cases hy
  | some q =>
    obtain ⟨hq, hl, _⟩ := linked S r pr hr hk ne hw he
    have hb := pr _ _ he
    have heq := Option.some.inj (hy.symm.trans hq)
    rw [heq]
    refine ⟨(linked S r pr hr hk ne (hw.trans_eq hb.2.1) hb.1).1, hl, ?_⟩
    simpa only [side] using hb.2.2

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring
open scoped Classical

variable {F : Type} {d k e : ℕ} (P : Assembly.Pattern F d k e) (Q : Assembly.Pattern F d k (d + 2))
  (b : B d → B d) (h : Q = pattern P b)

private def rename (j : B k) (p : P.Pin j) : Q.Pin j :=
  ⟨lane P j p.1, offset P j p.1 + p.2.val, by
    rw [h]; exact (index P j p).2.isLt⟩

private theorem rename_bijective (j : B k) (hu : Function.Bijective (index P j)) :
    Function.Bijective (rename P Q b h j) := by subst Q; exact hu

private theorem rename_table (j : B k) (t : Q.Pin j → Bool) :
    Q.value j (fun q i => t ⟨q, i⟩) =
    P.value j (fun q i => t (rename P Q b h j ⟨q, i⟩)) := by subst Q; rfl

variable (S : Scheme F) (r : S.format.obj) (pr : S.Proper r) (hk : S.k = 0)

def pins (v : S.Vtx) : S.LocalPin r v ≃ ((scheme S)).LocalPin (rows S r) v :=
  Equiv.ofBijective (rename _ _ _ (at_row S r v) v.2.2)
    (rename_bijective _ _ _ (at_row S r v) v.2.2
      (bijective _ _ (fun i j _ _ hl ho => distinct S r pr v i j hl ho hk)))

theorem table (v : S.Vtx) (t : ((scheme S)).LocalPin (rows S r) v → Bool) :
    ((scheme S)).table (rows S r) v t = S.table r v (t ∘ pins S r pr hk v) :=
  rename_table _ _ _ (at_row S r v) v.2.2 t

variable [Field F] {x y : Wire} {G : Diagram F x y}
  (a : S.Seating r G)

def seat : ((scheme S)).Seating (rows S r) G where
  vertex := a.vertex
  pin v := (a.pin v).trans (pins S r pr hk (a.vertex v))
  cover p := a.cover (S.port r p.1.1 ((pins S r pr hk p.1.1).symm ⟨p.1.2, p.2⟩))
  sample v t := (table S r pr hk _ t).trans (a.sample v _)
  vacant v hv t := (table S r pr hk _ t).trans (a.vacant v hv _)

theorem seat_ends (t : G.End) :
    let p := a.ends t
    let q := (seat S r pr hk a).ends t
    q.1 = span S r p.1 ∧ q.2.val = start S r p.1.1 p.1.2 + p.2.val := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective t
  dsimp only
  rw [Scheme.Seating.ends_at, Scheme.Seating.ends_at]
  exact ⟨rfl, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {r : D.format.obj}
  {P : Rounds.Board F x y D.scheme.h} (p : D.Presents r P)
  (hl : ∀ e, P.diagram.source e ≠ P.diagram.target e)

private theorem ends_host (t : P.diagram.End) :
    (p.pres.toSeating.ends t).1.1.1 = p.host (P.place (P.diagram.station t)).1 := by
  obtain ⟨⟨v, i⟩, rfl⟩ := P.diagram.portEquiv.surjective t
  rw [p.pres.toSeating.ends_at, Diagram.station_port]
  exact congrArg Prod.fst (p.vertex v)

include p hl in
theorem across : Across ((D.scheme)) r.1 := by
  have sep (e : P.diagram.E) :
      (p.pres.toSeating.ends (.inl (.inr e))).1.1.1 ≠
      (p.pres.toSeating.ends (.inr (.inr e))).1.1.1 := by
    rw [ends_host, ends_host]
    exact fun he => hl e (P.one (Prod.ext (p.host.injective he) (P.edge e).1.symm))
  intro v w i j hp he
  obtain ⟨t, ht⟩ := p.pres.toSeating.ends.surjective ⟨(v, i), 0, hp⟩
  have h : (p.pres.toSeating.ends t).1 = (v, i) := congrArg Sigma.fst ht
  rw [← h] at he
  rcases t with (q|q)|(q|q)
  · rw [p.pres.input] at he; cases he
  · have hw := Option.some.inj ((p.pres.internal q).1.symm.trans he)
    simpa only [h, hw] using sep q
  · rw [p.pres.output] at he; cases he
  · have hw := Option.some.inj (((p.pres.internal q).symm p.pres.proper).1.symm.trans he)
    simpa only [h, hw] using (sep q).symm

variable (hk : D.scheme.k = 0)

def presentation : ((scheme D.scheme)).Presentation (rows D.scheme (Prod.fst r)) P.diagram where
  toSeating := seat ((D.scheme)) r.1 p.pres.proper hk p.pres.toSeating
  proper := proper ((D.scheme)) r.1 p.pres.proper p.reciprocal hk (across p hl)
  internal e := by
    obtain ⟨h, h'⟩ := p.pres.internal e
    obtain ⟨he, _, ho⟩ := linked ((D.scheme)) r.1 p.pres.proper p.reciprocal hk (across p hl)
      (Nat.zero_lt_of_lt (p.pres.toSeating.ends (.inl (.inr e))).2.isLt) h
    have a := seat_ends ((D.scheme)) r.1 p.pres.proper hk p.pres.toSeating (.inl (.inr e))
    have b := seat_ends ((D.scheme)) r.1 p.pres.proper hk p.pres.toSeating (.inr (.inr e))
    exact ⟨by rw [a.1, b.1, he], by rw [a.2, b.2, ho, h']⟩
  input i := by
    rw [(seat_ends ((D.scheme)) r.1 p.pres.proper hk p.pres.toSeating _).1]
    exact exterior ((D.scheme)) r.1 (p.pres.input i)
  output i := by
    rw [(seat_ends ((D.scheme)) r.1 p.pres.proper hk p.pres.toSeating _).1]
    exact exterior ((D.scheme)) r.1 (p.pres.output i)

def present : (template D).Presents (record D r) P where
  pres := presentation p hl hk
  host := p.host
  vertex := p.vertex
  directed t := by
    have he := (seat_ends ((D.scheme)) r.1 p.pres.proper hk p.pres.toSeating t).1
    exact (congrArg (((scheme D.scheme)).direction (rows D.scheme (Prod.fst r))) he).trans ((side ((D.scheme)) r.1 _).trans (p.directed t))
  live := p.live
  closed := p.closed
  reciprocal := p.reciprocal
  edge := p.edge
  core := p.core
  load := p.load

theorem ends (t : P.diagram.End) :
    let x := p.pres.toSeating.ends t
    let y := (present p hl hk).pres.toSeating.ends t
    y.1 = span ((D.scheme)) r.1 x.1 ∧ y.2.val = start ((D.scheme)) r.1 x.1.1 x.1.2 + x.2.val :=
  seat_ends ((D.scheme)) r.1 p.pres.proper hk p.pres.toSeating t

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring Finset

variable (F : Type) [Field F] {m d t : ℕ} (hm : m ≤ t) (hd : 2 ^ d ≤ t)
include hm hd

private theorem check_code (k : B d) :
    Cheap F 0 t (.pair (.addr m) (.addr m)) (.addr d)
      (fun x => if x.1 = x.2 then k else 0) 7 := by
  have hw : d ≤ t := Nat.lt_two_pow_self.le.trans hd
  have ha : (Format.pair (.addr m) (.addr m)).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have hb : (Format.pair (.addr d) (.addr d)).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have kk := Cheap.const F ha hb (k, 0)
  have h := (kk.pair (cheap_eq F hm)).comp ((cheap_select F d).widen hw)
  convert h.mono (d := 7) (by decide) using 1
  funext x
  simp

abbrev Masks (m d : ℕ) := Format.vec m (.vec d (.addr d))

def reverse (x : (Neighborhood.Rows m d).obj) : (Masks m d).obj :=
  fun i j => ∑ k, if x (x i j) k = i then k else 0

theorem cheap_reverse : Cheap F m t (Neighborhood.Rows m d) (Masks m d) reverse 24 := by
  have hw : d ≤ t := Nat.lt_two_pow_self.le.trans hd
  have hp : (Perm m).width ≤ 2 ^ m * (100 + t) ^ 2 :=
    (column_width m hm).trans (by gcongr; omega)
  have pos := Cheap.const F (Neighborhood.width hm hd) hp id
  have get := Cheap.lookup F m t (.addr m) hm (by simpa)
  have pair (j k : B d) : Cheap F m t (Neighborhood.Rows m d) (Column m d)
      (fun x i => if x (x i j) k = i then k else 0) 14 := by
    have col := ((Neighborhood.column F hm hd k).pair (Neighborhood.column F hm hd j)).comp get
    exact ((col.pair pos).zip.comp (Cheap.map _ fun _ => check_code F hm hd k)).mono (by decide)
  let D := Format.vec d (.vec d (.vec m (.addr d)))
  let A := Format.vec m (.vec d (.vec d (.addr d)))
  have ha : A.width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [A, Format.width_vec, Format.width_addr]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ t * (t * t) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have eq : D.width = A.width := by simp only [D, A, Format.width_vec]; ring
  have all := Cheap.share _ (fun j => Cheap.share _ (pair j) hd) hd
  have swap : Cheap F m t D A (fun x i j k => x j k i) 4 :=
    Cheap.project F (eq.le.trans ha) ha (fun i => (i.2.1, i.2.2.1, i.1, i.2.2.2)) (fun _ _ => rfl)
  have sums : Cheap F 0 t (.vec d (Column d d)) (Column d d) (fun x j => ∑ k, x j k) 12 := by
    have lift {A D : Format} {f : A.obj → D.obj} {c} (h : Cheap F d t A D f c) :
        Cheap F 0 t A D f (c + 1) := by
      obtain ⟨n, hn, hc⟩ := h
      refine ⟨n, hn, hc.trans ?_⟩
      rw [pow_zero, one_mul, pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    exact lift (Cheap.map _ fun _ => lift (SpanPlan.cheap_sum F hw))
  exact ((all.comp swap).comp (Cheap.map _ fun _ => sums)).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring

variable {F : Type} [Field F] (D : Template F)

private def nav (r : D.format.obj) : (Neighborhood.Rows (D.scheme.m) (D.scheme.d)).obj := D.nav r

private def emit (x : ((D.format.pair (Masks (D.scheme.m) (D.scheme.d)))).obj) : (template D).format.obj :=
  (fun i => ((x.1.1 i).1, fun z => (key D.scheme).serial ((x.1.1 i).2 z, x.2 i)), x.1.2)

private theorem emit_net : Circuit F ((D.format.pair (Masks (D.scheme.m) (D.scheme.d)))) (template D).format (emit D)
    (((D.format.pair (Masks (D.scheme.m) (D.scheme.d)))).width + 2 * (template D).format.width) := by
  let K := key D.scheme
  let e : slots (word K.width) ≃ K.pins :=
    @Fintype.equivOfCardEq _ _ (slotsFintype _) K.finite ((card_slots _).trans (wd_word _))
  have he (x : K.obj) (i) : (Format.addr K.width).code (K.serial x) i = K.code x (e i) := by
    rw [Format.serial, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  let pick (i : B (D.scheme.m)) (j : B D.scheme.h) : K.pins → ((D.format.pair (Masks (D.scheme.m) (D.scheme.d)))).pins
    | .inl a => .inl (.inl (i, .inr (j, a)))
    | .inr a => .inr (i, a)
  let read : (template D).format.pins → ((D.format.pair (Masks (D.scheme.m) (D.scheme.d)))).pins
    | .inl (i, .inl a) => .inl (.inl (i, .inl a))
    | .inl (i, .inr (j, a)) => pick i j (e a)
    | .inr a => .inl (.inr a)
  refine Circuit.project read ?_
  rintro x (⟨i, j | ⟨j, a⟩⟩ | z)
  · rfl
  · refine (he ((x.1.1 i).2 j, x.2 i) a).trans ?_
    change _ = ((D.format.pair (Masks (D.scheme.m) (D.scheme.d)))).code x (pick i j (e a))
    cases e a <;> rfl
  · rfl

def cost := 8 * D.format.width + 2 * (template D).format.width + 2 * (2 ^ (D.scheme.m) * (100 + (D.scheme.m) + 2 ^ (D.scheme.d)) ^ 24)

theorem record_net : Circuit F D.format (template D).format (record D) (cost D) := by
  have get : Circuit F D.format (Neighborhood.Rows (D.scheme.m) (D.scheme.d)) (nav D)
      (D.format.width + 2 * (Neighborhood.Rows (D.scheme.m) (D.scheme.d)).width) :=
    Circuit.project (fun q => .inl (q.1, .inl q.2)) (fun _ _ => rfl)
  obtain ⟨n, hn, hc⟩ := cheap_reverse F (Nat.le_add_right (D.scheme.m) (2 ^ (D.scheme.d))) (Nat.le_add_left (2 ^ (D.scheme.d)) (D.scheme.m))
  have c := ((Circuit.id F D.format).pair (get.comp hn)).comp (emit_net D)
  refine c.mono ?_
  unfold cost
  rw [show ((D.format.pair (Masks (D.scheme.m) (D.scheme.d)))).width = D.format.width + ((Masks (D.scheme.m) (D.scheme.d))).width from Format.width_pair .., add_assoc 100]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj)

theorem ordered {v : S.Vtx} {i j : B S.e}
    (hi : S.peer r (v, i) = none) (hj : S.peer r (v, j) = none)
    (hc : band S r v i = band S r v j) (ho : i < j) :
    start S r v i + S.width r (v, i) ≤ start S r v j := by
  apply before _ _ hc
  have hi' := Option.map_eq_none_iff.mp hi
  have hj' := Option.map_eq_none_iff.mp hj
  simpa [order, mate, hi', hj'] using ho

abbrev dim := S.k + (S.d + 2 + S.e)

abbrev cat {i j : ℕ} (a : B i) (b : B j) : B (i + j) := (Match.rowIndex i j).symm (a, b)

def slot (b : Bool) (P : Assembly.Pattern F S.d S.k S.e) (v : B S.k) (i : B S.e) :=
  cat v (cat (if b then lane P v i else 0) i)

def pos (b : Bool) (t : S.Span) : B (S.h + dim S) :=
  cat t.1.2.1 (slot S b (S.pattern r t.1) t.1.2.2 t.2)

def fragment (w : ℕ) (b : Bool) (P : Assembly.Pattern F S.d S.k S.e)
    (z : B S.h) (j : B (dim S)) : (SpanPlan.header w 0 (S.h + dim S)).obj :=
  let v := (Match.rowIndex S.k (S.d + 2 + S.e) j).1
  let i := (Match.rowIndex (S.d + 2) S.e (Match.rowIndex S.k (S.d + 2 + S.e) j).2).2
  let n := if P.peer v i = none ∧ j = slot S b P v i then P.width v i else 0
  (0, Fin.ofNat (2 ^ w) n, cat z (slot S false P v i))

def program (w : ℕ) : SpanProgram S 0 w (dim S) :=
  fun l z => (fragment S w false (S.decode l) z, fun _ => fragment S w true (S.decode l) z)

def list (w : ℕ) (b : Bool) (i : B S.m) (j : B (S.h + dim S)) :=
  let z := Match.rowIndex S.h (dim S) j
  fragment S w b (S.decode ((r i).2 z.1)) z.1 z.2

theorem send (w : ℕ) : (program S w).send r = list S r w false := rfl

theorem no_suffix {m : ℕ} (v : B m) : Match.rowIndex m 0 v = (v, 0) := by
  apply (Match.rowIndex m 0).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  change v.val = 0 + 1 * v.val
  omega

theorem take (w : ℕ) : (program S w).take r = list S r w true := by
  funext i j
  simp only [SpanProgram.take, SpanProgram.plan, SpanProgram.reorder, no_suffix, program, list]

theorem row_entry (w : ℕ) (b : Bool) (q : S.Span) :
    list S r w b q.1.1 (pos S r b q) =
      (0, Fin.ofNat (2 ^ w) (S.borderLen r q), pos S r false q) := by
  simp only [list, fragment, pos, slot, cat, Equiv.apply_symm_apply, Scheme.pattern, and_true]
  simp only [Scheme.borderLen, Scheme.peer, Scheme.pattern, Scheme.width, Option.map_eq_none_iff]

theorem row_cover (w : ℕ) (b : Bool) (i : B S.m) (j : B (S.h + dim S))
    (hj : 0 < (list S r w b i j).2.1.val) :
    ∃ q, 0 < S.borderLen r q ∧ q.1.1 = i ∧ pos S r b q = j := by
  obtain ⟨⟨z, a⟩, rfl⟩ := (Match.rowIndex S.h (dim S)).symm.surjective j
  let p := S.decode ((r i).2 z)
  let v := (Match.rowIndex S.k (S.d + 2 + S.e) a).1
  let n := (Match.rowIndex (S.d + 2) S.e (Match.rowIndex S.k (S.d + 2 + S.e) a).2).2
  simp only [list, Equiv.apply_symm_apply, fragment] at hj
  change 0 < (Fin.ofNat (2 ^ w) (if p.peer v n = none ∧ a = slot S b p v n then p.width v n else 0)).val at hj
  split at hj
  · rename_i he
    refine ⟨((i, z, v), n), ?_, rfl, ?_⟩
    · have hw := lt_of_lt_of_le hj (Nat.mod_le _ _)
      simp only [Scheme.borderLen, Scheme.peer, Option.map_eq_none_iff, Scheme.width]
      change 0 < if p.peer v n = none then p.width v n else 0
      rwa [ite_eq_left he.1]
    · exact congrArg (cat z) he.2.symm
  · simp at hj

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end
end

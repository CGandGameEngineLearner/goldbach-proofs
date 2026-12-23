import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book069
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Encloses
open Coloring Packing History.Reset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {a b x y : Wire} {u N r s : ℕ}
    {L : Fringe x y T} {D : Template F} {A : Attachment D} {raw : A.format.obj}
    {G : HostNet F L D.scheme.h u} {B' : Border F T a b x y} (q : A.Encloses raw G B')
    (e : G.Restore N r s)

abbrev Members (z : G.V × Cell D.scheme.h) := {t // G.park t = z}

def memberKey (z : G.V × Cell D.scheme.h) : Members z ↪ B A.k where
  toFun t := q.slot t
  inj' i j he := Subtype.ext (q.distinct (i.property.trans j.property.symm) he)

omit [Field F] in
include e in
private theorem members_le (z : G.V × Cell D.scheme.h) : Fintype.card (Members z) ≤ r := by
  let f : Members z → Fin r := fun t => e.slot t.val
  have hf : Function.Injective f := fun i j h =>
    Subtype.ext (e.unique (Prod.ext (i.property.trans j.property.symm) h))
  simpa using Fintype.card_le_of_injective f hf

def number (t : T) : Fin r := rank (q.memberKey (G.park t)) (members_le e _) ⟨t, rfl⟩

theorem number_at (t : T) (z : G.V × Cell D.scheme.h) (h : G.park t = z) :
    q.number e t = rank (q.memberKey z) (members_le e z) ⟨t, h⟩ := by subst z; rfl

abbrev Rack (G : HostNet F L D.scheme.h u) (t : T) :=
  {v // ∃ i, L.tensor i = t ∧ (G.far i).1 = v}

omit [Field F] [Fintype T] in
theorem rack_near {t : T} (v : Rack G t) : v.val ∈ G.N (G.park t).1 := by
  obtain ⟨i, hf, he⟩ := v.property
  rw [← he, ← hf]
  exact G.ns _ _ (G.tether i).2.2

abbrev chart := q.core.fullChart q.full

def rackKey (t : T) : Rack G t ↪ Option (B D.scheme.d) where
  toFun v := q.chart.label (G.park t).1 v.val
  inj' i j h := Subtype.ext (q.chart.inj _ (Finset.mem_insert_of_mem (rack_near i))
    (Finset.mem_insert_of_mem (rack_near j)) h)

omit [Field F] [Fintype T] in
include e in
private theorem rack_le (t : T) : Fintype.card (Rack G t) ≤ s := by
  let f : Rack G t → Fin s := fun v => e.pin v.property.choose
  have hf : Function.Injective f := by
    intro v w h
    have hv := v.property.choose_spec
    have hw := w.property.choose_spec
    have he := (e.outlet _ _ (hv.1.trans hw.1.symm)).mp h
    exact Subtype.ext (hv.2.symm.trans ((congrArg Prod.fst he).trans hw.2))
  simpa using Fintype.card_le_of_injective f hf

def pin (i : slots x ⊕ slots y) : Fin s :=
  rank (q.rackKey (L.tensor i)) (rack_le e _) ⟨(G.far i).1, i, rfl, rfl⟩

theorem pin_at (i : slots x ⊕ slots y) (t : T) (h : L.tensor i = t) :
    q.pin e i = rank (q.rackKey t) (rack_le e _) ⟨(G.far i).1, i, h, rfl⟩ := by subst t; rfl

abbrev canonical : G.Restore N r s where
  degree := e.degree
  slot := q.number e
  unique := by
    intro i j h
    obtain ⟨hv, ht⟩ := Prod.mk.inj h
    rw [number_at q e _ _ hv, number_at q e j _ rfl] at ht
    exact congrArg Subtype.val ((rank (q.memberKey _) _).injective ht)
  pin := q.pin e
  outlet := by
    intro i j h
    rw [pin_at q e _ _ h, pin_at q e j _ rfl, (rank (q.rackKey _) _).injective.eq_iff, Subtype.ext_iff]
    have he : (G.far i).2 = (G.far j).2 :=
      (G.tether i).2.1.trans ((congrArg (fun t => (G.park t).2) h).trans (G.tether j).2.1.symm)
    exact ⟨fun k => Prod.ext k he, congrArg Prod.fst⟩
  pins := Restore.pins q.chart e.degree

include q in
theorem place_inj : Function.Injective G.units.place := by
  intro i j h
  apply Sum.inl.inj (β := T)
  apply q.pres.vertex.injective
  rw [q.internal, q.internal, h]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Encloses
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing Finset
open scoped Classical

def amount (u n : ℕ) : ℝ := if n = 0 then 0 else max (n : ℝ) u

theorem amount_ge (u n : ℕ) : (n : ℝ) ≤ amount u n := by
  unfold amount; split <;> simp_all

theorem amount_le (u n : ℕ) {c : ℝ} (hc : (n : ℝ) ≤ c) (hs : c = 0 ∨ (u : ℝ) ≤ c) :
    amount u n ≤ c := by
  by_cases hn : n = 0
  · simpa [amount, hn] using hc
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  exact (ite_eq_right hn).le.trans (max_le hc (hs.resolve_left (ne_of_gt (hp.trans_le hc))))

variable {F : Type} [Field F] (S : Scheme F)

abbrev template (m h u : ℕ) : Template F where
  scheme := Script.scheme S m h
  count := (script S).width
  load j := amount u (∑ s, Script.size ((script S).serial.symm j) s)
  park _ := 0
  past _ := 0
  order := .refl _

variable {S} {T : Type} [Fintype T] {a b x y : Wire} {u N r s m : ℕ}
    {L : Fringe x y T} {D : Template F} {A : Attachment D} {raw : A.format.obj}
    {G : HostNet F L D.scheme.h u} {B' : Border F T a b x y} (q : A.Encloses raw G B')
    (e : G.Restore N r s) (hl : ∀ i, G.src i ≠ G.dst i) (E : Directory e.adj m)

abbrev board : Rounds.Board F a b D.scheme.h where
  V := e.Space
  diagram := ((e.route B' q.tether)).graph
  place := Prod.swap
  one := Prod.swap_injective
  adj := e.adj
  sym := Tether.adj_symm e.sw G.C G.cs
  edge := e.route_support B' q.tether
  charge v := amount u (((e.route B' q.tether)).graph.arity v)
  cover _ := amount_ge _ _

def name : Cell D.scheme.h × e.Space ↪ B m × B D.scheme.h × B 0 where
  toFun z := (E.host z.2, cellIndex _ z.1, 0)
  inj' _ _ he := Prod.ext ((cellIndex _).injective (congrArg (fun v => v.2.1) he))
    (E.host.injective (congrArg Prod.fst he))

def dataAt (v : Cell D.scheme.h × e.Space) := ((e.frame B' q.tether q.place_inj hl)).encode q.pres (fun i j => E.index i.2 j.2) v

def tape (i : B m) (j : B D.scheme.h) : Script A.scheme :=
  Function.extend (name e E) (dataAt q e hl E) (fun _ => Script.vacant A.scheme) (i, j, 0)

def display : ((template A.scheme m D.scheme.h u)).format.obj :=
  let label i j := (script A.scheme).serial (tape q e hl E i j)
  (fun i => (E.nav i, label i), fun i =>
    ((decide (i ∈ Set.range E.host), false), fun j => (E.flags i j, E.flags i j), label i))

theorem tape_at (v : Cell D.scheme.h × e.Space) :
    tape q e hl E (E.host v.2) (cellIndex _ v.1) = dataAt q e hl E v :=
  (name e E).injective.extend_apply _ _ v

theorem show_label (v : ((template A.scheme m D.scheme.h u)).scheme.Vtx) :
    ((template A.scheme m D.scheme.h u)).scheme.pattern (display q e hl E).1 v = Script.pattern (tape q e hl E v.1 v.2.1) :=
  congrArg (fun i => Script.pattern i) ((script A.scheme).serial.symm_apply_apply _)

def written : Written ((e.frame B' q.tether q.place_inj hl)) q.pres (display q e hl E).1 where
  vertex := name e E
  index i j := E.index i.2 j.2
  dir := q.directed
  code v := by
    rw [show_label]
    exact congrArg (fun i => Script.pattern i) (tape_at q e hl E v)
  idle v hv := by
    obtain ⟨i, j, k⟩ := v
    have : k = 0 := Fin.eq_zero k
    subst k
    rw [show_label]
    exact congrArg (fun a => Script.pattern a)
      (Function.extend_apply' (dataAt q e hl E) (fun _ => Script.vacant A.scheme) _ hv)
  nav i b := by
    have hi := e.route_support B' q.tether i
    cases b
    · exact Prod.ext (E.nav_link _ _ hi.2) (Prod.ext (congrArg (cellIndex _) hi.1.symm) rfl)
    · exact Prod.ext (E.nav_link _ _ (Tether.adj_symm _ _ G.cs _ _ hi.2))
        (Prod.ext (congrArg (cellIndex _) hi.1) rfl)

def presents : ((template A.scheme m D.scheme.h u)).Presents (display q e hl E) (board (D := D) q e) where
  pres := (written q e hl E).presentation
  host := E.host
  vertex _ := rfl
  directed := (written q e hl E).directed
  live _ := decide_eq_true_iff
  closed := E.closed
  reciprocal := E.reciprocal
  edge := E.marks
  core := E.marks
  load v i := by
    change amount u (∑ j, Script.size ((script A.scheme).serial.symm
      ((script A.scheme).serial (tape q e hl E (E.host v) (cellIndex _ i)))) j) = _
    rw [Equiv.symm_apply_apply, tape_at q e hl E (i, v)]
    have ht {X Y : Type} [Fintype X] (l : X → ℝ) (g : X → Y) (hg : Function.Injective g) (x : X) :
        push g l (g x) = l x := by simp [push, hg.eq_iff]
    have hi := ht (board (D := D) q e).charge (board (D := D) q e).place (board (D := D) q e).one (i, v)
    refine Eq.trans ?_ hi.symm
    let w := written q e hl E
    have hc := Fintype.card_congr (w.seating.pin (i, v))
    simp only [Diagram.Port, Scheme.LocalPin, Fintype.card_sigma, Fintype.card_sum, card_slots, Fintype.card_fin] at hc
    refine congrArg (amount u) (Eq.trans ?_ hc.symm)
    exact sum_congr rfl fun j _ => (w.width _ j).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F}

structure Data (A : Attachment D) (N r s u : ℕ) (a b : Wire) where
  T : Type
  [finite : Fintype T]
  x : Wire
  y : Wire
  L : Fringe x y T
  G : HostNet F L D.scheme.h u
  border : Border F T a b x y
  raw : A.format.obj
  q : A.Encloses raw G border
  allocation : G.Restore N r s
  core : ∀ v, (G.C v).card ≤ 3
  loopless : ∀ i, G.src i ≠ G.dst i

instance proofInstance073_1 : ProjectionType (@Data.finite) := @Data.finite

namespace Data
variable {A : Attachment D} {N r s u : ℕ} {a b : Wire} (X Y : Data A N r s u a b)

abbrev e := X.q.canonical X.allocation
abbrev old := X.border.attach X.G.diagram
abbrev p := X.q.pres
abbrev host := X.q.core.post.host
abbrev route := X.e.route X.border X.q.tether
abbrev f := X.e.frame X.border X.q.tether X.q.place_inj X.loopless
abbrev Space := Cell D.scheme.h × X.e.Space

def location : X.old.V → X.G.V × Cell D.scheme.h := Sum.elim X.G.units.place X.G.park
def seat : X.old.V → B A.k := Sum.elim (fun _ => 0) X.q.slot
def letter (v : X.G.V) (k : Cell D.scheme.h) := X.raw.2 (X.host v) (cellIndex _ k)

theorem vertex (w : X.old.V) : X.p.vertex w =
    (X.host (X.location w).1, cellIndex _ (X.location w).2, X.seat w) := by
  cases w
  · exact (X.q.internal _).trans (Prod.ext rfl (Prod.ext (X.q.core.block _) rfl))
  · exact (X.q.frozen _).trans (Prod.ext rfl (Prod.ext (X.q.core.block _) rfl))

theorem token (w : X.old.V) :
    Chain.Frame.token X.p w = (X.letter (X.location w).1 (X.location w).2, X.seat w) := by
  unfold Chain.Frame.token
  rw [X.vertex]
  rfl

theorem exists_iff (v : X.G.V) (k : Cell D.scheme.h) (j : B A.k) :
    (∃ w, X.location w = (v, k) ∧ X.seat w = j) ↔ A.live (X.letter v k) j = true := by
  have eq := X.q.occupied (X.host v, cellIndex _ k, j)
  change A.live (X.letter v k) j = true ↔ _ at eq
  rw [eq]
  constructor
  · rintro ⟨w, he, hs⟩
    exact ⟨w, by rw [X.vertex, he, hs]⟩
  · rintro ⟨w, hw⟩
    rw [X.vertex] at hw
    obtain ⟨ha, hb⟩ := Prod.mk.inj hw
    exact ⟨w, Prod.ext (X.host.injective ha) ((cellIndex _).injective (Prod.mk.inj hb).1), (Prod.mk.inj hb).2⟩

theorem seat_core (w : X.old.V) : X.seat w = 0 ↔ w.isLeft := by
  cases w
  · exact iff_of_true rfl rfl
  · exact iff_of_false (X.q.positive _) Bool.false_ne_true

theorem map_member {v : X.G.V} {v' : Y.G.V} {k : Cell D.scheme.h}
    (he : X.letter v k = Y.letter v' k) (i : Attachment.Encloses.Members (G := X.G) (v, k)) :
    ∃ j : Attachment.Encloses.Members (G := Y.G) (v', k),
      X.q.memberKey _ i = Y.q.memberKey _ j := by
  have hi := (X.exists_iff v k (X.q.slot i.val)).mp ⟨.inr i.val, i.property, rfl⟩
  rw [he] at hi
  obtain ⟨w, hw, hs⟩ := (Y.exists_iff _ _ _).mpr hi
  cases w with
  | inl w => exact (X.q.positive _ hs.symm).elim
  | inr j => exact ⟨⟨j, hw⟩, hs.symm⟩

theorem number_eq {v : X.G.V} {v' : Y.G.V} {k : Cell D.scheme.h}
    (he : X.letter v k = Y.letter v' k) {i : X.T} {j : Y.T}
    (hi : X.G.park i = (v, k)) (hj : Y.G.park j = (v', k)) (h : X.q.slot i = Y.q.slot j) :
    X.e.slot i = Y.e.slot j := by
  change X.q.number X.allocation i = Y.q.number Y.allocation j
  rw [X.q.number_at X.allocation i _ hi, Y.q.number_at Y.allocation j _ hj]
  exact History.Reset.rank_eq (X.map_member Y he) (Y.map_member X he.symm) h

theorem owner_base (w : X.old.V) : (cells (X.route.owner w).2).1 = (X.location w).1 := by
  cases w <;> rfl

theorem owner_block (w : X.old.V) : (X.route.owner w).1 = (X.location w).2 := by cases w <;> rfl

theorem owner_eq {v : X.G.V} {v' : Y.G.V} {k : Cell D.scheme.h} {w : X.old.V} {w' : Y.old.V}
    (he : X.letter v k = Y.letter v' k) (hw : X.location w = (v, k)) (hw' : Y.location w' = (v', k))
    (h : X.seat w = Y.seat w') : (cells (X.route.owner w).2).2 = (cells (Y.route.owner w').2).2 := by
  rcases w with w|i <;> rcases w' with w'|j
  · rfl
  · exact (Y.q.positive _ h.symm).elim
  · exact (X.q.positive _ h).elim
  · exact congrArg (fun t => (Tether.member ((), t) : Tether.Host Unit r s (Tether.width N r s)))
      (X.number_eq Y he hw hw' h)

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

abbrev tag := Chain.Frame.token X.p
abbrev endAt := endpoint X.old
abbrev plug (e : X.old.E) (b : Bool) := (X.p.wirePin e b).1.2
abbrev base (w : X.old.V) := (X.location w).1
abbrev block (w : X.old.V) := (X.location w).2
abbrev port (q : X.old.End) := (X.p.toSeating.ends q).1.2

theorem span_at (q : X.old.End) :
    (X.p.toSeating.ends q).1 = (X.p.vertex (X.old.station q), X.port q) := by
  obtain ⟨⟨w, i⟩, rfl⟩ := X.old.portEquiv.surjective q
  rw [Scheme.Seating.ends_at, Diagram.station_port]
  unfold port
  rw [Scheme.Seating.ends_at]
  rfl

theorem join (e : X.old.E) (t : Bool) :
    ∃ j, (A.decode (X.tag (X.endAt e t)).1).peer (X.tag (X.endAt e t)).2 (X.plug e t) =
        some (j, X.seat (X.endAt e (!t)), X.plug e (!t)) ∧
      X.q.core.post.nav (X.base (X.endAt e t)) j = X.base (X.endAt e (!t)) ∧
      X.block (X.endAt e t) = X.block (X.endAt e (!t)) := by
  have h := X.p.wirePin_peer e t
  have hs (u : Bool) : (X.p.wirePin e u).1 = (X.p.vertex (X.endAt e u), X.plug e u) :=
    Prod.ext (X.p.wirePin_at _ _) rfl
  rw [hs, hs, Scheme.peer] at h
  change ((A.decode (X.tag (X.endAt e t)).1).peer (X.tag (X.endAt e t)).2 (X.plug e t)).map _ = _ at h
  cases hv : (A.decode (X.tag (X.endAt e t)).1).peer (X.tag (X.endAt e t)).2 (X.plug e t) with
  | none => rw [hv] at h; cases h
  | some z =>
    rw [hv, Option.map_some, Option.some.injEq, X.vertex, X.vertex] at h
    obtain ⟨w, he⟩ := Prod.mk.inj h
    obtain ⟨hn, w⟩ := Prod.mk.inj w
    obtain ⟨hb, ht⟩ := Prod.mk.inj w
    refine ⟨z.1, congrArg some (Prod.ext rfl (Prod.ext ht he)), ?_, (cellIndex _).injective hb⟩
    exact X.host.injective ((X.q.core.host_nav _ _).trans hn)

private theorem incident (w : X.old.V) (j : B A.e)
    (hw : 0 < (A.decode (X.tag w).1).width (X.tag w).2 j) :
    ∃ p, X.old.station p = w ∧ X.port p = j := by
  let k : A.scheme.Pin (A.rows X.raw) := ⟨(X.p.vertex w, j), ⟨0, hw⟩⟩
  obtain ⟨p, hp⟩ := X.p.toSeating.ends.surjective k
  have he := congrArg Sigma.fst hp
  rw [X.span_at] at he
  obtain ⟨hv, hs⟩ := Prod.mk.inj he
  exact ⟨p, X.p.vertex.injective hv, hs⟩

theorem map_port {q : X.old.End} {w : Y.old.V} (he : X.tag (X.old.station q) = Y.tag w) :
    ∃ q' : Y.old.End, Y.old.station q' = w ∧ X.port q = Y.port q' ∧ q.isRight = q'.isRight ∧
      (q ∈ Set.range (boundaryEnd X.old) ↔ q' ∈ Set.range (boundaryEnd Y.old)) := by
  have hw := (X.p.toSeating.ends q).2.pos
  rw [X.span_at] at hw
  change 0 < (A.decode (X.tag (X.old.station q)).1).width (X.tag (X.old.station q)).2 (X.port q) at hw
  rw [he] at hw
  obtain ⟨q', hv, hs⟩ := Y.incident w (X.port q) hw
  subst w
  refine ⟨q', rfl, hs.symm, ?_, ?_⟩
  · rw [← X.q.directed q, ← Y.q.directed q', X.span_at, Y.span_at]
    exact congrArg₂ (fun t j => (A.decode t.1).direction t.2 j) he hs.symm
  · rw [← X.p.no_peer, ← Y.p.no_peer, X.span_at, Y.span_at]
    unfold Scheme.peer
    simp only [Option.map_eq_none_iff]
    exact Iff.of_eq (congrArg₂ (fun (t : B A.ℓ × B A.k) j => (A.decode t.1).peer t.2 j = none) he hs.symm)

theorem map_edge (e : X.old.E) (t : Bool) {w : Y.old.V} (he : X.tag (X.endAt e t) = Y.tag w) :
    ∃ (g : Y.old.E) (j : B D.scheme.d),
      Y.endAt g t = w ∧ X.q.core.post.nav (X.base (X.endAt e t)) j = X.base (X.endAt e (!t)) ∧
      Y.q.core.post.nav (Y.base w) j = Y.base (Y.endAt g (!t)) ∧
      X.seat (X.endAt e (!t)) = Y.seat (Y.endAt g (!t)) ∧ ∀ b, X.plug e b = Y.plug g b := by
  obtain ⟨i, hi, hp, ht, hh⟩ := X.map_port Y (q := tip X.old e t) ((congrArg X.tag (station_tip _ _)).trans he)
  rcases Chain.Frame.either i with ⟨v, hv⟩|⟨g, b, rfl⟩
  · obtain ⟨z, hz⟩ := hh.mpr ⟨v, hv.symm⟩
    cases t <;> cases z <;> cases hz
  rw [side_tip, side_tip] at ht
  subst b
  rw [station_tip] at hi
  subst w
  change X.plug e t = Y.plug g t at hp
  obtain ⟨j, hj, ha, _⟩ := X.join e t
  obtain ⟨k, hk, hb, _⟩ := Y.join g t
  rw [he, hp, hk] at hj
  obtain ⟨rfl, hz⟩ := Prod.mk.inj (Option.some.inj hj)
  obtain ⟨hs, hl⟩ := Prod.mk.inj hz.symm
  exact ⟨g, k, rfl, ha, hb, hs, fun b => by cases t <;> cases b <;> assumption⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

abbrev nav := X.q.core.post.nav
abbrev Edge := slots X.x ⊕ slots X.y

theorem near_side (i : X.Edge) :
    X.endAt (.inr i) i.isRight = .inl (portEnd X.G.diagram i) := by cases i <;> rfl

theorem far_side (i : X.Edge) :
    X.endAt (.inr i) (!i.isRight) = .inr (X.L.tensor i) := by rw [X.q.tether]; cases i <;> rfl

theorem frozen_end (e : X.old.E) (t : Bool) (v : X.T) (h : X.endAt e t = .inr v) :
    ∃ i, e = .inr i ∧ t = !i.isRight ∧ X.L.tensor i = v := by
  rw [X.q.tether]
  rcases e with e|i|j <;> cases t <;>
    first | exact ⟨_, rfl, rfl, Sum.inr.inj h⟩ | exact (Sum.inl_ne_inr h).elim

def SameLabels (v : X.G.V) (w : Y.G.V) :=
  ∀ j, X.q.chart.label v (X.nav v j) = Y.q.chart.label w (Y.nav w j)

theorem SameLabels.symm {v : X.G.V} {w : Y.G.V} (h : X.SameLabels Y v w) :
    Y.SameLabels X w v := fun j => (h j).symm

theorem rack_map {t : X.T} {t' : Y.T} (ht : X.tag (.inr t) = Y.tag (.inr t'))
    (h : X.SameLabels Y (X.G.park t).1 (Y.G.park t').1)
    (v : Attachment.Encloses.Rack X.G t) :
    ∃ w : Attachment.Encloses.Rack Y.G t', X.q.rackKey t v = Y.q.rackKey t' w := by
  obtain ⟨i, hi, he⟩ := v.property
  have hp : X.endAt (.inr i) (!i.isRight) = .inr t := (X.far_side i).trans (congrArg Sum.inr hi)
  obtain ⟨g, j, hg, ha, hb, _⟩ := X.map_edge Y (.inr i) (!i.isRight) ((congrArg X.tag hp).trans ht)
  obtain ⟨q, rfl, hs, hv⟩ := Y.frozen_end g _ _ hg
  rw [hp, Bool.not_not, X.near_side] at ha
  rw [hs, Bool.not_not, Y.near_side] at hb
  refine ⟨⟨(Y.G.far q).1, q, hv, rfl⟩, ?_⟩
  change X.nav (X.G.park t).1 j = (X.G.far i).1 at ha
  change Y.nav (Y.G.park t').1 j = (Y.G.far q).1 at hb
  exact (congrArg _ (ha.trans he).symm).trans ((h j).trans (congrArg _ hb))

theorem outlet_eq (i : X.Edge) (j : Y.Edge)
    (hh : X.tag (.inr (X.L.tensor i)) = Y.tag (.inr (Y.L.tensor j)))
    (hl : X.SameLabels Y (X.G.park (X.L.tensor i)).1 (Y.G.park (Y.L.tensor j)).1)
    (he : X.q.chart.label (X.G.park (X.L.tensor i)).1 (X.G.far i).1 =
      Y.q.chart.label (Y.G.park (Y.L.tensor j)).1 (Y.G.far j).1) :
    X.e.pin i = Y.e.pin j := by
  change X.q.pin X.allocation i = Y.q.pin Y.allocation j
  unfold Attachment.Encloses.pin
  exact History.Reset.rank_eq (X.rack_map Y hh hl) (Y.rack_map X hh.symm (SameLabels.symm _ _ hl)) he

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X : Data A N r s u a b)

abbrev part (v : X.Space) := (cells v.2).2
abbrev home (v : X.Space) := (cells v.2).1

def which (e : X.old.E) (k : ℕ) :=
  match e with
  | .inl _ => decide (k ≠ 0)
  | .inr i =>
    if (if i.isRight then Tether.Plan.length (Tether.width N r s) s - k else k) ≤ Nat.clog 2 (Tether.width N r s) + 1 then i.isRight else !i.isRight

theorem node_home (e : X.old.E) (k : ℕ) : X.home (X.route.node e k) = X.base (X.endAt e (X.which e k)) := by
  rcases e with e|i
  · change X.home (if k = 0 then _ else _) = X.base (X.endAt _ (decide (k ≠ 0)))
    by_cases h : k = 0
    · rw [ite_eq_left h, decide_eq_false (not_not.mpr h)]; rfl
    · rw [ite_eq_right h, decide_eq_true h]; rfl
  · change (cells (X.e.travel i k).2).1 = _
    rw [travel_base, which]
    by_cases h : (if i.isRight then Tether.Plan.length (Tether.width N r s) s - k else k) ≤ Nat.clog 2 (Tether.width N r s) + 1
    · rw [ite_eq_left h, ite_eq_left h, X.near_side]; rfl
    · rw [ite_eq_right h, ite_eq_right h, X.far_side]; rfl

theorem node_block (e : X.old.E) (k : ℕ) (z : Bool) :
    (X.route.node e k).1 = X.block (X.endAt e z) := by
  obtain ⟨_, _, _, hg⟩ := X.join e false
  have eq : X.block (X.endAt e false) = X.block (X.endAt e true) := hg
  have hb (t : Bool) : X.block (X.endAt e t) = X.block (X.endAt e z) := by
    cases z <;> cases t <;> first | rfl | exact eq | exact eq.symm
  rcases e with e|i
  · change (if k = 0 then (X.e.oldCore e).1 else (X.e.oldCore e).2).1 = _
    split <;> first | exact hb false | exact hb true
  · refine Eq.trans ?_ (hb i.isRight)
    rw [X.near_side]
    change (X.e.travel i k).1 = (X.G.far i).2
    unfold HostNet.Restore.travel Tether.Plan.walk
    split_ifs <;> rfl

theorem distinct (e : X.old.E) : Function.Injective (fun z => X.base (X.endAt e z)) := by
  have hn : X.base (X.endAt e false) ≠ X.base (X.endAt e true) := by
    rcases e with e|q
    · change (X.G.units.place (X.G.diagram.source e)).1 ≠ (X.G.units.place (X.G.diagram.target e)).1
      rw [X.G.units.left, X.G.units.right]
      exact X.loopless _
    · have hc : X.base (X.endAt (.inr q) q.isRight) ≠ X.base (X.endAt (.inr q) (!q.isRight)) := by
        rw [X.near_side, X.far_side]
        intro hh
        exact (X.G.tether q).1 ((congrArg X.G.frozen hh).mpr (X.G.kept _))
      cases q <;> first | exact hc | exact hc.symm
  intro t z h
  cases t <;> cases z <;> first | rfl | exact (hn h).elim | exact (hn h.symm).elim

theorem root_home (z : X.Space) : X.home (X.f.root z) = X.home z := by
  rcases z with ⟨k, (w|⟨⟨w, t⟩, p⟩)|⟨w|⟨⟨w, t⟩, p⟩, j⟩⟩ <;> rfl

theorem leg_eq (i : X.route.Edge) (b : Bool) : X.f.leg i b = X.which i.1 (point i b) := by
  apply X.distinct
  have h := congrArg X.home (X.f.anchor (tip (X.route.graph) i b))
  rw [X.root_home, station_tip, endpoint_node, ref_tip, station_tip] at h
  exact ((X.owner_base _).symm.trans h.symm).trans (X.node_home i.1 _)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

structure Link (e : X.old.E) (g : Y.old.E) : Prop where
  tags : ∀ z, X.tag (X.endAt e z) = Y.tag (Y.endAt g z)
  group : ∀ z, X.block (X.endAt e z) = Y.block (Y.endAt g z)
  port : ∀ z, X.plug e z = Y.plug g z
  labels : ∀ z, X.SameLabels Y (X.base (X.endAt e z)) (Y.base (Y.endAt g z))
  paired : ∀ z, LocalPair X.q.chart Y.q.chart (X.base (X.endAt e z)) (X.base (X.endAt e (!z)))
    (Y.base (Y.endAt g z)) (Y.base (Y.endAt g (!z)))

theorem seat_tag (w : X.old.V) : X.seat w = (X.tag w).2 := (congrArg Prod.snd (X.token w)).symm

variable {X Y} {e : X.old.E} {g : Y.old.E}

theorem Link.kind (h : X.Link Y e g) (z : Bool) : (X.endAt e z).isLeft = (Y.endAt g z).isLeft := by
  have ht : X.seat (X.endAt e z) = Y.seat (Y.endAt g z) := by rw [X.seat_tag, Y.seat_tag, h.tags]
  have hh : (X.endAt e z).isLeft = true ↔ (Y.endAt g z).isLeft = true := by
    rw [← X.seat_core, ← Y.seat_core, ht]
  exact Bool.eq_iff_iff.mpr hh

theorem Link.cases (h : X.Link Y e g) :
    (∃ i j, e = .inl i ∧ g = .inl j) ∨ (∃ i j, e = .inr i ∧ g = .inr j ∧ i.isRight = j.isRight) := by
  have ha := h.kind false
  have hb := h.kind true
  rcases e with e|i|j <;> rcases g with e'|i'|j' <;>
    first | exact .inl ⟨_, _, rfl, rfl⟩ | exact .inr ⟨_, _, rfl, rfl, rfl⟩ | (cases ha; done) | cases hb

theorem Link.turns (h : X.Link Y e g) : X.route.turns e = Y.route.turns g := by
  rcases h.cases with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl, eq⟩ <;> rfl

theorem Link.which (h : X.Link Y e g) (k : ℕ) : X.which e k = Y.which g k := by
  rcases h.cases with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl, eq⟩
  · rfl
  · simp only [Data.which, eq]

theorem Link.part (h : X.Link Y e g) (k : ℕ) : X.part (X.route.node e k) = Y.part (Y.route.node g k) := by
  rcases h.cases with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl, dir⟩
  · change X.part (if k = 0 then _ else _) = Y.part (if k = 0 then _ else _)
    split_ifs <;> rfl
  · have ht := h.tags (!i.isRight)
    have hg := h.group (!i.isRight)
    have ha := h.labels (!i.isRight)
    have hf := h.paired i.isRight
    have hb := h.paired (!i.isRight)
    rw [Bool.not_not] at hb
    rw [X.near_side, X.far_side, dir, Y.near_side, Y.far_side] at hf hb
    rw [X.far_side, dir, Y.far_side] at ht hg ha
    have hp := X.outlet_eq Y i j ht ha hb.label
    have eq : X.e.slot (X.L.tensor i) = Y.e.slot (Y.L.tensor j) := by
      simp only [Data.tag, X.token, Y.token] at ht
      obtain ⟨hc, hs⟩ := Prod.mk.inj ht
      change (X.G.park (X.L.tensor i)).2 = (Y.G.park (Y.L.tensor j)).2 at hg
      change X.letter _ (X.G.park (X.L.tensor i)).2 = Y.letter _ (Y.G.park (Y.L.tensor j)).2 at hc
      rw [← hg] at hc
      exact X.number_eq Y hc rfl (Prod.ext rfl hg.symm) hs
    exact travel_suffix X.e Y.e X.q.chart Y.q.chart rfl rfl i j hf hb eq hp dir k

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

structure View (v : X.G.V) (w : Y.G.V) (k : Cell D.scheme.h) where
  sees : X.G.V → Y.G.V → Prop
  self : sees v w
  nav : ∀ j, sees (X.nav v j) (Y.nav w j)
  letter : ∀ x y, sees x y → X.letter x k = Y.letter y k
  labels : ∀ x y, sees x y → X.SameLabels Y x y
  pair : ∀ x y t l, sees x y → sees t l → LocalPair X.q.chart Y.q.chart x t y l

namespace View
variable {X Y} {v : X.G.V} {w : Y.G.V} {k : Cell D.scheme.h} (h : X.View Y v w k)

def symm : Y.View X w v k where
  sees x y := h.sees y x
  self := h.self
  nav := h.nav
  letter _ _ he := (h.letter _ _ he).symm
  labels _ _ he := SameLabels.symm _ _ (h.labels _ _ he)
  pair _ _ _ _ he ht :=
    let t := h.pair _ _ _ _ he ht
    ⟨t.same.symm, t.full.symm, t.label.symm, t.back, t.forth⟩

def sites (x : X.Space) (y : Y.Space) : Prop :=
  x.1 = k ∧ y.1 = k ∧ h.sees (X.home x) (Y.home y) ∧ X.part x = Y.part y

theorem sites_unique {x : X.Space} {y z : Y.Space} (ha : h.sites x y) (hb : h.sites x z) : y = z :=
  Prod.ext (ha.2.1.trans hb.2.1.symm)
    (cells.injective (Prod.ext ((h.pair _ _ _ _ ha.2.2.1 hb.2.2.1).same.mp rfl)
      (ha.2.2.2.symm.trans hb.2.2.2)))

def related (x : X.old.V) (y : Y.old.V) : Prop :=
  X.block x = k ∧ Y.block y = k ∧ h.sees (X.base x) (Y.base y) ∧ X.seat x = Y.seat y

theorem tags {x : X.old.V} {y : Y.old.V} (he : h.related x y) : X.tag x = Y.tag y := by
  simp only [Data.tag, X.token, Y.token]
  change (X.letter (X.base x) (X.block x), _) = (Y.letter (Y.base y) (Y.block y), _)
  rw [he.1, he.2.1, h.letter _ _ he.2.2.1, he.2.2.2]

theorem owners {x : X.old.V} {y : Y.old.V} (he : h.related x y) :
    h.sites (X.route.owner x) (Y.route.owner y) := by
  refine ⟨(X.owner_block _).trans he.1, (Y.owner_block _).trans he.2.1, ?_, ?_⟩
  · change h.sees (cells _).1 (cells _).1
    rw [X.owner_base, Y.owner_base]; exact he.2.2.1
  · exact X.owner_eq Y (h.letter _ _ he.2.2.1) (Prod.ext rfl he.1) (Prod.ext rfl he.2.1) he.2.2.2

theorem vertex {x : X.old.V} (hv : X.base x = v) (hk : X.block x = k) :
    ∃ y : Y.old.V, Y.base y = w ∧ h.related x y := by
  have hh := (X.exists_iff v k (X.seat x)).mp ⟨x, Prod.ext hv hk, rfl⟩
  rw [h.letter _ _ h.self] at hh
  obtain ⟨y, hy, hs⟩ := (Y.exists_iff w k _).mpr hh
  have hy₁ : Y.base y = w := congrArg Prod.fst hy
  exact ⟨y, hy₁, hk, congrArg Prod.snd hy, by rw [hv, hy₁]; exact h.self, hs.symm⟩

theorem link (e : X.old.E) (t : Bool) (hv : X.base (X.endAt e t) = v) (hk : X.block (X.endAt e t) = k) :
    ∃ g : Y.old.E, X.Link Y e g ∧ ∀ b, h.related (X.endAt e b) (Y.endAt g b) := by
  obtain ⟨y, hy, hh⟩ := h.vertex hv hk
  obtain ⟨g, j, hg, hx, hy', hs, hp⟩ := X.map_edge Y e t (h.tags hh)
  subst y
  have ht : h.related (X.endAt e (!t)) (Y.endAt g (!t)) := by
    obtain ⟨_, _, _, hx'⟩ := X.join e t
    obtain ⟨_, _, _, hz⟩ := Y.join g t
    refine ⟨hx'.symm.trans hh.1, hz.symm.trans hh.2.1, ?_, hs⟩
    rw [← hx, ← hy', hv, hy]
    exact h.nav j
  have hr (b : Bool) : h.related (X.endAt e b) (Y.endAt g b) := by cases t <;> cases b <;> assumption
  exact ⟨g, ⟨fun z => h.tags (hr z), fun z => (hr z).1.trans (hr z).2.1.symm, hp,
    fun z => h.labels _ _ (hr z).2.2.1, fun z => h.pair _ _ _ _ (hr z).2.2.1 (hr (!z)).2.2.1⟩, hr⟩

theorem node {e : X.old.E} {g : Y.old.E} (l : X.Link Y e g)
    (hr : ∀ b, h.related (X.endAt e b) (Y.endAt g b)) (i : ℕ) :
    h.sites (X.route.node e i) (Y.route.node g i) := by
  refine ⟨(X.node_block e i false).trans (hr false).1, (Y.node_block g i false).trans (hr false).2.1, ?_, l.part _⟩
  rw [X.node_home, Y.node_home, l.which]
  exact (hr _).2.2.1

end View
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} {X Y : Data A N r s u a b}
  {v : X.G.V} {w : Y.G.V} {k : Cell D.scheme.h}
  {x : X.Space} {y : Y.Space}

private def trunk (x : Tether.Host Unit r s (Tether.width N r s)) : Tether.Host Unit r s (Tether.width N r s) :=
  (Detour.owner x).elim Tether.core (fun p => Tether.member p.1)

private theorem root_part (x : X.Space) : X.part (X.f.root x) = trunk (X.part x) := by
  rcases x with ⟨i, (v|⟨⟨v, t⟩, p⟩)|⟨v|⟨⟨v, t⟩, p⟩, j⟩⟩ <;> rfl

namespace View
variable (h : X.View Y v w k)

theorem flip (hs : h.sites x y) : h.symm.sites y x :=
  ⟨hs.2.1, hs.1, hs.2.2.1, hs.2.2.2.symm⟩

theorem homes (hs : h.sites x y) : X.home x = v ↔ Y.home y = w :=
  (h.pair _ _ _ _ hs.2.2.1 h.self).same

theorem roots (hs : h.sites x y) : h.sites (X.f.root x) (Y.f.root y) := by
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · rw [root_home, root_home]; exact hs.2.2.1
  · rw [root_part, root_part, hs.2.2.2]

theorem member (hs : h.sites x y) (hv : X.home x = v) {i : X.old.V} (he : X.route.owner i = x) :
    ∃ j, Y.route.owner j = y ∧ X.tag i = Y.tag j := by
  have hg : X.base i = v := (X.owner_base i).symm.trans ((congrArg X.home he).trans hv)
  have hk : X.block i = k := (X.owner_block i).symm.trans ((congrArg Prod.fst he).trans hs.1)
  obtain ⟨j, _, hj⟩ := h.vertex hg hk
  exact ⟨j, h.sites_unique (he ▸ h.owners hj) hs, h.tags hj⟩

theorem occupies (hs : h.sites x y) (hv : X.home x = v) :
    x ∈ Set.range X.route.owner ↔ y ∈ Set.range Y.route.owner := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj, _⟩ := h.member hs hv hi
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi, _⟩ := h.symm.member (h.flip hs) ((h.homes hs).mp hv) hj
    exact ⟨i, hi⟩

theorem initial (hs : h.sites x y) (hv : X.home x = v) :
    Function.extend X.route.owner X.tag (fun _ => (0, 0)) (X.f.root x) =
    Function.extend Y.route.owner Y.tag (fun _ => (0, 0)) (Y.f.root y) := by
  have eq := h.roots hs
  have hr := (X.root_home x).trans hv
  by_cases he : X.f.root x ∈ Set.range X.route.owner
  · obtain ⟨i, hi⟩ := he
    obtain ⟨j, hj, hp⟩ := h.member eq hr hi
    rw [← hi, ← hj, X.f.one.extend_apply, Y.f.one.extend_apply, hp]
  · rw [Function.extend_apply' _ _ _ he, Function.extend_apply' _ _ _ (mt (h.occupies eq hr).mpr he)]

theorem segment (i : X.route.Edge) (b : Bool) (hv : X.home (endpoint X.route.graph i b) = v)
    (hk : (endpoint X.route.graph i b).1 = k) :
    ∃ j : Y.route.Edge, ∀ t,
      h.sites (endpoint X.route.graph i t) (endpoint Y.route.graph j t) ∧
      X.f.lane X.p (tip X.route.graph i t) = Y.f.lane Y.p (tip Y.route.graph j t) := by
  have ha := X.node_home i.1 (point i b)
  have hb := X.node_block i.1 (point i b) (X.which i.1 (point i b))
  rw [endpoint_node] at hv hk
  obtain ⟨g, hg, hr⟩ := h.link i.1 _ (ha.symm.trans hv) (hb.symm.trans hk)
  let j : Y.route.Edge := ⟨g, i.2.cast (congrArg (· + 1) hg.turns)⟩
  refine ⟨j, fun t => ?_⟩
  have ht : point i t = point j t := rfl
  have hl : X.f.leg i t = Y.f.leg j t := by rw [X.leg_eq, Y.leg_eq, ← ht, hg.which]
  constructor
  · rw [endpoint_node, endpoint_node, ← ht]
    exact h.node hg hr _
  · rw [lane, lane, old_tip, old_tip, side_tip, side_tip, hl]
    exact congrArg (fun q => Chain.Frame.pair A.e (t, q)) (hg.port _)

theorem exterior (i : slots a ⊕ slots b) (hs : h.sites x y) (hv : X.home x = v)
    (hi : X.route.graph.station (boundaryEnd X.route.graph i) = x) :
    ∃ j, Y.route.graph.station (boundaryEnd Y.route.graph j) = y ∧
      X.f.lane X.p (boundaryEnd X.route.graph i) = Y.f.lane Y.p (boundaryEnd Y.route.graph j) := by
  have hx : X.route.owner (X.old.station (boundaryEnd X.old i)) = x := by cases i <;> exact hi
  obtain ⟨z, hz, ht⟩ := h.member hs hv hx
  obtain ⟨_, he, ha, hb, hm⟩ := X.map_port Y ht
  obtain ⟨j, rfl⟩ := hm.mp ⟨i, rfl⟩
  refine ⟨j, ?_, ?_⟩
  · have he := (congrArg Y.route.owner he).trans hz
    cases j <;> exact he
  · rw [lane, lane, old_boundary, old_boundary]
    apply congrArg (Chain.Frame.pair A.e)
    exact Prod.ext (by cases i <;> cases j <;> exact hb) ha

end View
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data.View
open Packing Coloring Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} {X Y : Data A N r s u a b}
  {v : X.G.V} {w : Y.G.V} {k : Cell D.scheme.h}
  {x : X.Space} {y : Y.Space} (h : X.View Y v w k)
  (l : X.Space → X.Space → B 3) (t : Y.Space → Y.Space → B 3)

def Aligned (x : X.Space) (y : Y.Space) : Prop :=
  ∀ z z', h.sites z z' → z.2 ∈ X.e.adj x.2 → z'.2 ∈ Y.e.adj y.2 → l x z = t y z'

theorem reverse (a : h.Aligned l t x y) : h.symm.Aligned t l y x :=
  fun z z' hs ha hb => (a z' z (h.symm.flip hs) hb ha).symm

private theorem adjacent (i : X.route.Edge) (b : Bool) :
    (endpoint X.route.graph i (!b)).2 ∈ X.e.adj (endpoint X.route.graph i b).2 := by
  have he := (X.e.route_support X.border X.q.tether i).2
  cases b
  · exact he
  · exact Tether.adj_symm _ _ X.G.cs _ _ he

theorem reply (hs : h.sites x y) (hv : X.home x = v) (ha : h.Aligned l t x y)
    (q : X.route.graph.End) (hq : X.route.graph.station q = x) :
    X.f.entry X.p l x (X.f.lane X.p q) = Y.f.entry Y.p t y (X.f.lane X.p q) := by
  rcases either q with ⟨i, rfl⟩|⟨e, b, rfl⟩
  · obtain ⟨j, hj, he⟩ := h.exterior i hs hv hq
    rw [← hq, X.f.entry_eq X.p l X.q.directed, he, ← hj, Y.f.entry_eq Y.p t Y.q.directed]
    cases i <;> cases j <;> rfl
  · have hx := (station_tip e b).symm.trans hq
    obtain ⟨g, hg⟩ := h.segment e b ((congrArg X.home hx).trans hv) ((congrArg Prod.fst hx).trans hs.1)
    have hy := h.sites_unique (hx ▸ (hg b).1) hs
    have ht := ha _ _ (hg (!b)).1 (hx ▸ adjacent e b) (hy ▸ adjacent g b)
    rw [← hq, X.f.entry_eq X.p l X.q.directed, (hg b).2, ← (station_tip (G := Y.route.graph) g b).trans hy,
      Y.f.entry_eq Y.p t Y.q.directed, opposite_tip, opposite_tip]
    change (true, true, l _ (X.route.graph.station (tip X.route.graph e (!b))), _) =
      (true, true, t _ (Y.route.graph.station (tip Y.route.graph g (!b))), _)
    simp only [station_tip, hx, hy, ht, (hg (!b)).2]

theorem answer (hs : h.sites x y) (hv : X.home x = v) (ha : h.Aligned l t x y) :
    X.f.encode X.p l x = Y.f.encode Y.p t y := by
  apply Prod.ext
  · exact decide_eq_decide.mpr (h.occupies hs hv)
  refine Prod.ext (h.initial hs hv) ?_
  funext j
  change X.f.entry X.p l x j = Y.f.entry Y.p t y j
  by_cases a : ∃ q, X.f.mark X.p q = (x, j)
  · obtain ⟨q, hq⟩ := a
    obtain ⟨hx, rfl⟩ := Prod.mk.inj hq
    exact h.reply l t hs hv ha q hx
  by_cases b : ∃ q, Y.f.mark Y.p q = (y, j)
  · obtain ⟨q, hq⟩ := b
    obtain ⟨hy, rfl⟩ := Prod.mk.inj hq
    exact (h.symm.reply t l (h.flip hs) ((h.homes hs).mp hv) (h.reverse l t ha) q hy).symm
  rw [entry, entry, dite_eq_right a, dite_eq_right b]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data.View
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Neighborhood

abbrev Raw (m d : ℕ) := Format.pair (Rows m d) (.vec m (Group.Flags d))

variable {m d t : ℕ}

def inspect (r : (Raw m d).obj) (v : B m) : (Preview d).obj :=
  let walk := walks 2 r.1 v
  (fun i j => decide (walk i = walk j), fun i => r.2 (walk i))

private theorem flags_width : (Group.Flags d).width = 2 ^ (d + 1) := by
  rw [Group.Flags, Format.width_vec, Format.width_pair, Format.width_bit, pow_succ]

private theorem scales (h : m + 2 ^ radius d ≤ t) : m ≤ t ∧ 2 ^ d ≤ t ∧ (Group.Flags d).width ≤ t := by
  have hh : 2 ^ (d + 1) ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2) (show d + 1 ≤ radius d by unfold radius; omega)).trans
    ((Nat.le_add_left _ _).trans h)
  rw [flags_width]
  exact ⟨(Nat.le_add_right _ _).trans h, (Nat.pow_le_pow_right (by decide) (by omega)).trans hh, hh⟩

theorem rawWidth (h : m + 2 ^ radius d ≤ t) : (Raw m d).width ≤ 2 ^ m * (100 + t) ^ 3 := by
  obtain ⟨hm, hd, hf⟩ := scales h
  simp only [Raw, Format.width_pair, Format.width_vec, Neighborhood.Rows, Format.width_addr, ← mul_add]
  apply Nat.mul_le_mul_left
  rw [Format.width_bit]
  have := Nat.mul_le_mul hd hm
  ring_nf at this ⊢
  omega

variable (F : Type) [Field F]

theorem cheap_preview (h : m + 2 ^ radius d ≤ t) :
    Cheap F m t (Raw m d) (.vec m (Preview d)) inspect 60 := by
  obtain ⟨hm, _, hf⟩ := scales h
  let q := radius d
  have hq : 2 ^ q ≤ t := (Nat.le_add_left _ _).trans h
  have base := Cheap.id F (rawWidth h)
  have route := base.fst.comp ((cheap_walks F m d 2 (by decide)).widen h)
  have bits := route.comp (cheap_equal F hm hq)
  have take := Cheap.lookup F m t (Group.Flags d) hm hf
  have all := Cheap.share _ (fun i => (base.snd.pair (route.comp (column F hm hq i))).comp take) hq
  let X := Format.vec q (.vec m (Group.Flags d))
  let Y := Format.vec m (.vec q (Group.Flags d))
  have hb : Y.width ≤ 2 ^ m * (100 + t) ^ 2 := by
    rw [show Y.width = 2 ^ m * (2 ^ q * (Group.Flags d).width) by unfold Y; rw [Format.width_vec, Format.width_vec]]
    apply Nat.mul_le_mul_left
    nlinarith only [Nat.mul_le_mul hq hf]
  have hc : X.width = Y.width := by simp only [X, Y, Format.width_vec]; ring
  have copy : Cheap F m t X Y (fun a x i => a i x) 3 :=
    Cheap.project F (hc.le.trans hb) hb (fun z => (z.2.1, z.1, z.2.2)) fun _ _ => rfl
  exact (bits.pair (all.comp copy)).zip.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)

abbrev Letters := Window.Walks 2 (D.scheme.d) (.addr A.ℓ)
abbrev Question := Format.pair .bit (.pair (Preview (D.scheme.d)) (Letters A))

def query (raw : A.format.obj) (v : B D.scheme.m) (k : B D.scheme.h) : (Question A).obj :=
  (D.live raw.1 v, preview D raw.1 v, (Window.reads 2 (A.rows raw) v).2 k)

namespace Data
variable {A} {N r s u : ℕ} {a b : Wire} (X Y : Data A N r s u a b)
  {v : X.G.V} {w : Y.G.V} {k : Cell D.scheme.h}

abbrev word (v : X.G.V) (k : Cell D.scheme.h) := query A X.raw (X.host v) (cellIndex _ k)

theorem letter_at (i : Option (B (D.scheme.d))) :
    (X.word v k).2.2 (address i none) = X.letter (hop X.q.core v i) k := by
  change X.raw.2 (Neighborhood.walks 2 (D.nav X.raw.1) (X.host v) (address i none)) _ = _
  rw [follows]; rfl

theorem agree_at (hh : X.word v k = Y.word w k) : Agree X.q.core Y.q.core v w :=
  agree _ _ _ _ (congrArg (fun t => t.2.1) hh)

def observe (hh : X.word v k = Y.word w k) : X.View Y v w k where
  sees x y := ∃ i, hop X.q.core v i = x ∧ hop Y.q.core w i = y
  self := ⟨none, rfl, rfl⟩
  nav j := ⟨some j, rfl, rfl⟩
  letter := by
    rintro _ _ ⟨i, rfl, rfl⟩
    rw [← X.letter_at, ← Y.letter_at, hh]
  labels := by
    rintro _ _ ⟨i, rfl, rfl⟩ j
    exact (X.agree_at Y hh).code X.q.full i i (some j)
  pair := by
    rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
    exact (X.agree_at Y hh).pair X.q.full i j

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

abbrev parent (v : X.e.Space) := (cells v).1
abbrev seatAt (v : X.e.Space) := (cells v).2
abbrev child (v : X.G.V) (t : (Tether.Host Unit r s (Tether.width N r s))) : X.e.Space := cells.symm (v, t)
abbrev shell (v : X.e.Space) := X.e.adj v

theorem child_parent (v : X.G.V) (t : (Tether.Host Unit r s (Tether.width N r s))) : X.parent (X.child v t) = v :=
  congrArg Prod.fst (cells.apply_symm_apply (v, t))

theorem child_seat (v : X.G.V) (t : (Tether.Host Unit r s (Tether.width N r s))) : X.seatAt (X.child v t) = t :=
  congrArg Prod.snd (cells.apply_symm_apply (v, t))

theorem eq_child (v : X.e.Space) : X.child (X.parent v) (X.seatAt v) = v := cells.symm_apply_apply _

theorem project_edge {v y : X.e.Space} (h : y ∈ X.shell v) :
    X.parent y ∈ insert (X.parent v) (X.G.N (X.parent v)) :=
  project X.q.chart X.G.ns X.e.degree X.G.sub h

abbrev Key (d t : ℕ) := Option (B d) × B t

def key (v y : X.e.Space) : Key D.scheme.d (bits r s (Tether.width N r s)) :=
  (X.q.chart.label (X.parent v) (X.parent y), suffix r s (Tether.width N r s) (X.seatAt y))

def keys (v : X.e.Space) : ↥(X.shell v) ↪ Key D.scheme.d (bits r s (Tether.width N r s)) where
  toFun y := X.key v y
  inj' y z he := by
    obtain ⟨hh, hr⟩ := Prod.mk.inj he
    have eq := X.q.chart.inj _ (X.project_edge y.property) (X.project_edge z.property) hh
    exact Subtype.ext (cells.injective (Prod.ext eq ((suffix ..).injective hr)))

def rank (v : X.e.Space) : ↥(X.shell v) ↪ B 3 :=
  History.Reset.rank (X.keys v) (by
    rw [Fintype.card_coe]; exact (Tether.adj_degree X.e.sw X.G.C X.core v).trans (by decide : 4 ≤ 2 ^ 3))

def index (v w : X.e.Space) := if h : w ∈ X.shell v then X.rank v ⟨w, h⟩ else 0

theorem decode {v w : X.e.Space} (h : w ∈ X.shell v) :
    hop X.q.core (X.parent v) (X.key v w).1 = X.parent w := by
  apply History.Reset.label_spec
  rcases mem_insert.mp (X.project_edge h) with he|he
  · exact .inl he
  right
  have hh : X.parent w ∈ D.adj X.G (X.parent v) := by simp [Template.adj, X.q.full, he]
  obtain ⟨j, hj, _⟩ := (X.q.core.edge _ _).mp hh
  exact ⟨j, X.host.injective ((X.q.core.host_nav _ _).trans hj)⟩

variable {X Y} {v : X.e.Space} {w : Y.e.Space}
    (h : Agree X.q.core Y.q.core (X.parent v) (Y.parent w))
    (eq : X.seatAt v = Y.seatAt w)

include h eq in
theorem neighbors (z : ↥(X.shell v)) : ∃ t : ↥(Y.shell w), X.keys v z = Y.keys w t := by
  let j := (X.key v z.val).1
  let w' := hop Y.q.core (Y.parent w) j
  let t := Y.child w' (X.seatAt z.val)
  have hv : hop X.q.core (X.parent v) j = X.parent z.val := X.decode z.property
  have l := h.pair X.q.full none j
  have l' := h.pair X.q.full j none
  have c := h.core none j
  rw [hv] at l l' c
  have mem := links_eq X.q.chart X.G.ns X.e.degree Y.q.chart Y.G.ns Y.e.degree l l' c
    (X.seatAt v) (X.seatAt z.val)
  change X.child (X.parent z.val) (X.seatAt z.val) ∈ X.shell (X.child (X.parent v) (X.seatAt v)) ↔
    t ∈ Y.shell (Y.child (Y.parent w) (X.seatAt v)) at mem
  rw [X.eq_child, X.eq_child, eq, Y.eq_child] at mem
  refine ⟨⟨t, mem.mp z.property⟩, ?_⟩
  change X.key v z.val = Y.key w t
  unfold key t
  rw [Y.child_parent, Y.child_seat]
  exact Prod.ext l.label rfl

include h eq in
theorem index_eq {z : X.e.Space} {t : Y.e.Space} (hz : z ∈ X.shell v) (ht : t ∈ Y.shell w)
    (same : X.key v z = Y.key w t) : X.index v z = Y.index w t := by
  simp only [index, dite_eq_left hz, dite_eq_left ht]
  exact History.Reset.rank_eq (neighbors h eq) (neighbors h.symm eq.symm) same

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

abbrev hostOut := Restore.host X.host r s (Tether.width N r s)

def directory : Directory X.e.adj ((D.scheme.m) + (bits r s (Tether.width N r s))) :=
  Directory.numbered X.e.adj (Tether.adj_symm X.e.sw X.G.C X.G.cs) X.hostOut X.rank

abbrev frame := display X.q X.e X.loopless X.directory
abbrev pres := presents X.q X.e X.loopless X.directory
abbrev record := tape X.q X.e X.loopless X.directory

def combine (i : B (D.scheme.m)) (j : B (bits r s (Tether.width N r s))) := (Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s))).symm (i, j)

theorem child_address (v : X.G.V) (j : (Tether.Host Unit r s (Tether.width N r s))) :
    X.hostOut (X.child v j) = combine (X.host v) (suffix r s (Tether.width N r s) j) := by
  unfold combine
  apply (Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s))).eq_symm_apply.mpr
  rw [hostOut, host_parts, cells.apply_symm_apply]

theorem child_active (v : B (D.scheme.m)) (j : B (bits r s (Tether.width N r s))) :
    combine v j ∈ Set.range X.hostOut ↔ D.live X.raw.1 v = true ∧ j ∈ Set.range (suffix r s (Tether.width N r s)) := by
  rw [X.q.core.live]
  constructor
  · rintro ⟨y, hy⟩
    rw [← X.eq_child y, X.child_address] at hy
    obtain ⟨hv, hj⟩ := Prod.mk.inj ((Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s))).symm.injective hy)
    exact ⟨⟨_, hv⟩, _, hj⟩
  · rintro ⟨⟨v, rfl⟩, ⟨j, rfl⟩⟩
    exact ⟨X.child v j, X.child_address ..⟩

theorem record_idle (v : B ((D.scheme.m) + (bits r s (Tether.width N r s)))) (k : B D.scheme.h) (hv : v ∉ Set.range X.hostOut) :
    X.record v k = Script.vacant A.scheme := by
  have hh : (v, k, 0) ∉ Set.range (name X.e X.directory) := by
    rintro ⟨z, hz⟩; exact hv ⟨z.2, congrArg Prod.fst hz⟩
  exact Function.extend_apply' (dataAt X.q X.e X.loopless X.directory) (fun _ => Script.vacant A.scheme) _ hh

theorem directory_index : X.directory.index = X.index := by
  funext v w
  unfold directory Directory.numbered index
  dsimp only
  split_ifs <;> rfl

theorem record_at (v : X.G.V) (j : (Tether.Host Unit r s (Tether.width N r s))) (k : Cell D.scheme.h) :
    X.record (combine (X.host v) (suffix r s (Tether.width N r s) j)) (cellIndex _ k) =
    X.f.encode X.p (fun i j => X.index i.2 j.2) (k, X.child v j) := by
  rw [← X.child_address]
  rw [← X.directory_index]
  exact tape_at X.q X.e X.loopless X.directory (k, X.child v j)

theorem agree_record {v : X.G.V} {w : Y.G.V} (k : Cell D.scheme.h)
    (h : X.word v k = Y.word w k) (j : (Tether.Host Unit r s (Tether.width N r s))) :
    X.record (combine (X.host v) (suffix r s (Tether.width N r s) j)) (cellIndex _ k) =
      Y.record (combine (Y.host w) (suffix r s (Tether.width N r s) j)) (cellIndex _ k) := by
  rw [X.record_at, Y.record_at]
  let f := X.observe Y h
  have hx : X.home (k, X.child v j) = v := X.child_parent v j
  have hy : Y.home (k, Y.child w j) = w := Y.child_parent w j
  have eq : X.seatAt (X.child v j) = Y.seatAt (Y.child w j) := (X.child_seat ..).trans (Y.child_seat ..).symm
  have hs : f.sites (k, X.child v j) (k, Y.child w j) := ⟨rfl, rfl, by rw [hx, hy]; exact f.self, eq⟩
  apply f.answer _ _ hs hx
  intro z t ht ha hb
  have hc : Agree X.q.core Y.q.core (X.parent (X.child v j)) (Y.parent (Y.child w j)) := by
    rw [X.child_parent, Y.child_parent]; exact X.agree_at Y h
  exact index_eq hc eq ha hb (Prod.ext (f.pair _ _ _ _ hs.2.2.1 ht.2.2.1).label
    (congrArg (suffix r s (Tether.width N r s)) ht.2.2.2))

theorem uniform {v w : B (D.scheme.m)} {k : B D.scheme.h} (h : query A X.raw v k = query A Y.raw w k) (j : B (bits r s (Tether.width N r s))) :
    X.record (combine v j) k = Y.record (combine w j) k := by
  have hh : D.live X.raw.1 v = D.live Y.raw.1 w := congrArg (fun t : (Question A).obj => t.1) h
  have hv : combine v j ∈ Set.range X.hostOut ↔ combine w j ∈ Set.range Y.hostOut := by
    rw [X.child_active, Y.child_active, hh]
  by_cases he : combine v j ∈ Set.range X.hostOut
  · obtain ⟨hl, i, rfl⟩ := (X.child_active ..).mp he
    obtain ⟨v, rfl⟩ := (X.q.core.live _).mp hl
    obtain ⟨w, rfl⟩ := (Y.q.core.live _).mp (hh.symm.trans hl)
    obtain ⟨k, rfl⟩ := (cellIndex _).surjective k
    exact X.agree_record Y k h i
  · rw [X.record_idle _ _ he, Y.record_idle _ _ (mt hv.mpr he)]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

def Next (v : B ((D.scheme.m) + (bits r s (Tether.width N r s)))) (i : B 3) (t : X.e.Space) : Prop :=
  ∃ w, X.hostOut w = v ∧ t ∈ X.shell w ∧ X.directory.index w t = i

def jump (v : B ((D.scheme.m) + (bits r s (Tether.width N r s)))) (i : B 3) : Option (Key (D.scheme.d) (bits r s (Tether.width N r s))) :=
  if h : ∃ y, X.Next v i y then some (X.key h.choose_spec.choose h.choose) else none

theorem next_eq {v w : X.e.Space} {i : B 3} (h : w ∈ X.shell v) (hi : X.index v w = i) :
    X.jump (X.hostOut v) i = some (X.key v w) := by
  have ht : ∃ y, X.Next (X.hostOut v) i y := ⟨w, v, rfl, h, by rw [X.directory_index, hi]⟩
  unfold jump
  rw [dite_eq_left ht]
  have hu := ht.choose_spec.choose_spec
  have hv := X.hostOut.injective hu.1
  rw [hv] at hu ⊢
  have he := hu.2.2.trans hi.symm
  rw [X.directory_index, index, index, dite_eq_left hu.2.1, dite_eq_left h] at he
  exact congrArg (fun w => some (X.key v w)) (congrArg Subtype.val ((X.rank v).injective he))

theorem jump_eq {v : X.e.Space} {w : Y.e.Space} (h : Agree X.q.core Y.q.core (X.parent v) (Y.parent w))
    (eq : X.seatAt v = Y.seatAt w) (i : B 3) : X.jump (X.hostOut v) i = Y.jump (Y.hostOut w) i := by
  have transfer (X Y : Data A N r s u a b) (v : X.e.Space) (w : Y.e.Space)
      (h : Agree X.q.core Y.q.core (X.parent v) (Y.parent w)) (eq : X.seatAt v = Y.seatAt w)
      (ht : ∃ t, X.Next (X.hostOut v) i t) : X.jump (X.hostOut v) i = Y.jump (Y.hostOut w) i := by
    obtain ⟨z, t, he, hz, hi⟩ := ht
    have := X.hostOut.injective he
    subst t
    rw [X.directory_index] at hi
    obtain ⟨t, ht⟩ := neighbors h eq ⟨z, hz⟩
    have hm := index_eq h eq hz t.property ht
    rw [X.next_eq hz hi, Y.next_eq t.property (hm.symm.trans hi)]
    exact congrArg some ht
  by_cases ha : ∃ t, X.Next (X.hostOut v) i t
  · exact transfer _ _ _ _ h eq ha
  by_cases hb : ∃ t, Y.Next (Y.hostOut w) i t
  · exact (transfer _ _ _ _ h.symm eq.symm hb).symm
  rw [jump, jump, dite_eq_right ha, dite_eq_right hb]

theorem jump_idle {v : B ((D.scheme.m) + (bits r s (Tether.width N r s)))} (hv : v ∉ Set.range X.hostOut) (i : B 3) :
    X.jump v i = none := dite_eq_right fun ⟨_, t, h, _⟩ => hv ⟨t, h⟩

theorem navigate (v : B (D.scheme.m)) (j : B (bits r s (Tether.width N r s))) (i : B 3) :
    let w := combine v j
    X.directory.nav w i = (X.jump w i).elim w (fun z => combine (step (D.nav X.raw.1) v z.1) z.2) ∧
      X.directory.flags w i = (X.jump w i).isSome := by
  let w := combine v j
  change X.directory.nav w i = _ ∧ _
  have flags : X.directory.flags w i = true ↔ ∃ t, X.Next w i t := by
    exact @decide_eq_true_iff _ (Classical.propDecidable _)
  by_cases ht : ∃ t, X.Next w i t
  · obtain ⟨z, t, he, hz, hi⟩ := ht
    have hj := X.next_eq hz (X.directory_index ▸ hi)
    rw [he] at hj
    change X.directory.nav w i = (X.jump w i).elim w _ ∧ X.directory.flags w i = (X.jump w i).isSome
    rw [hj]
    refine ⟨?_, flags.mpr ⟨z, t, he, hz, hi⟩⟩
    have hv := X.directory.nav_link t z hz
    change X.directory.nav (X.hostOut t) (X.directory.index t z) = X.hostOut z at hv
    rw [he, hi] at hv
    rw [hv]
    have hp : X.host (X.parent t) = v := by
      rw [← X.eq_child t, X.child_address] at he
      exact (Prod.mk.inj ((Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s))).symm.injective he)).1
    have hs : step (D.nav X.raw.1) v (X.key t z).1 = X.host (X.parent z) := by
      rw [← hp, ← X.decode hz]
      cases (X.key t z).1 <;> first | rfl | exact (X.q.core.host_nav ..).symm
    change X.hostOut z = combine (step (D.nav X.raw.1) v (X.key t z).1) _
    rw [hs]
    exact ((congrArg X.hostOut (X.eq_child z)).symm.trans (X.child_address ..))
  · have hj : X.jump w i = none := dite_eq_right ht
    change X.directory.nav w i = (X.jump w i).elim w _ ∧ X.directory.flags w i = (X.jump w i).isSome
    rw [hj]
    refine ⟨?_, Bool.eq_false_iff.mpr (mt flags.mp ht)⟩
    exact dite_eq_right ht

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing Coloring
open scoped Classical

abbrev Hint (d l : ℕ) := Format.pair .bit (.pair .bit (.pair (.addr d) (.addr l)))
abbrev Output (ℓ d l : ℕ) := Format.pair (.addr ℓ) (.pair .bit (.vec 3 (Hint d l)))

def hint {d l : ℕ} (j : B l) : Option (Data.Key d l) → (Hint d l).obj
  | none => (false, false, 0, j)
  | some (none, k) => (true, false, 0, k)
  | some (some i, k) => (true, true, i, k)

def follow {m d l : ℕ} (g : B m → B d → B m) (v : B m) (q : (Hint d l).obj) :=
  (Match.rowIndex m l).symm (if q.2.1 then g v q.2.2.1 else v, q.2.2.2)

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)

abbrev Query := Format.pair (.addr (D.scheme.h)) (.pair (.addr (bits r s (Tether.width N r s))) (Question A))
abbrev Reply := Output (script A.scheme).width (D.scheme.d) (bits r s (Tether.width N r s))
abbrev Replies := Format.vec ((D.scheme.m) + (bits r s (Tether.width N r s))) (.vec (D.scheme.h) (Reply A N r s))

def ask (x : A.format.obj) (i : B ((D.scheme.m) + (bits r s (Tether.width N r s)))) (k : B (D.scheme.h)) : (Query A N r s).obj :=
  (k, (Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s)) i).2, query A x (Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s)) i).1 k)

namespace Data
variable {A N r s} {u : ℕ} {a b : Wire} (X Y : Data A N r s u a b)

def respond : (Replies A N r s).obj := fun i k =>
  ((script A.scheme).serial (X.record i k), decide (i ∈ Set.range X.hostOut),
    fun j => hint (Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s)) i).2 (X.jump i j))

theorem same_jump {v w : B (D.scheme.m)} {k : B (D.scheme.h)} (he : query A X.raw v k = query A Y.raw w k) (j : B (bits r s (Tether.width N r s))) (i : B 3) :
    X.jump (combine v j) i = Y.jump (combine w j) i := by
  have hh : D.live X.raw.1 v = D.live Y.raw.1 w := congrArg (fun t : (Question A).obj => t.1) he
  have hv : combine v j ∈ Set.range X.hostOut ↔ combine w j ∈ Set.range Y.hostOut := by
    rw [X.child_active, Y.child_active, hh]
  by_cases hx : combine v j ∈ Set.range X.hostOut
  · obtain ⟨hl, z, rfl⟩ := (X.child_active ..).mp hx
    obtain ⟨v, rfl⟩ := (X.q.core.live _).mp hl
    obtain ⟨w, rfl⟩ := (Y.q.core.live _).mp (hh.symm.trans hl)
    obtain ⟨k, rfl⟩ := (cellIndex _).surjective k
    rw [← X.child_address, ← Y.child_address]
    apply X.jump_eq Y
    · rw [X.child_parent, Y.child_parent]; exact X.agree_at Y he
    · rw [X.child_seat, Y.child_seat]
  · rw [X.jump_idle hx, Y.jump_idle (mt hv.mpr hx)]

theorem consistent {v w : B ((D.scheme.m) + (bits r s (Tether.width N r s)))} {j k : B (D.scheme.h)} (he : ask A N r s X.raw v j = ask A N r s Y.raw w k) :
    X.respond v j = Y.respond w k := by
  obtain ⟨⟨x, i⟩, rfl⟩ := (Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s))).symm.surjective v
  obtain ⟨⟨y, l⟩, rfl⟩ := (Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s))).symm.surjective w
  simp only [ask, Equiv.apply_symm_apply, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, he⟩ := he
  have hv : combine x i ∈ Set.range X.hostOut ↔ combine y i ∈ Set.range Y.hostOut := by
    have hh : D.live X.raw.1 x = D.live Y.raw.1 y := congrArg (fun t : (Question A).obj => t.1) he
    rw [X.child_active, Y.child_active, hh]
  simp only [respond, Equiv.apply_symm_apply]
  exact Prod.ext (congrArg (script A.scheme).serial (X.uniform Y he i)) (Prod.ext (decide_eq_decide.mpr hv)
    (funext fun t => congrArg (hint i) (X.same_jump Y he i t)))

end Data

def render {u : ℕ} (g : B (D.scheme.m) → B (D.scheme.d) → B (D.scheme.m)) (x : (Replies A N r s).obj) :
    (template A.scheme ((D.scheme.m) + (bits r s (Tether.width N r s))) (D.scheme.h) u).format.obj :=
  let lab i k := (x i k).1
  let z i j := (x i 0).2.2 j
  (fun i => (fun j => follow g (Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s)) i).1 (z i j), lab i),
   fun i => (((x i 0).2.1, false), fun j => ((z i j).1, (z i j).1), lab i))

variable {A N r s} {u : ℕ} {a b : Wire}
theorem Data.rendered (X : Data A N r s u a b) : render A N r s (D.nav X.raw.1) X.respond = X.frame := by
  have hr (i : B ((D.scheme.m) + (bits r s (Tether.width N r s)))) (j : B 3) :
      follow (D.nav X.raw.1) (Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s)) i).1 ((X.respond i 0).2.2 j) = X.directory.nav i j ∧
      ((X.respond i 0).2.2 j).1 = X.directory.flags i j := by
    obtain ⟨⟨v, l⟩, rfl⟩ := (Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s))).symm.surjective i
    simp only [Data.respond, Equiv.apply_symm_apply]
    change follow _ _ (hint l (X.jump (Data.combine v l) j)) = X.directory.nav (Data.combine v l) j ∧
      (hint l (X.jump (Data.combine v l) j)).1 = X.directory.flags (Data.combine v l) j
    rw [(X.navigate v l j).1, (X.navigate v l j).2]
    rcases X.jump (Data.combine v l) j with _|⟨_|_, k⟩ <;> exact ⟨rfl, rfl⟩
  exact Prod.ext (funext fun v => Prod.ext (funext fun j => (hr v j).1) rfl)
    (funext fun v => Prod.ext rfl (Prod.ext (funext fun j => Prod.ext (hr v j).2 (hr v j).2) rfl))

theorem lookup_exists :
    ∃ g : (Query A N r s).obj → (Reply A N r s).obj,
      ∀ (X : Data A N r s u a b) v j, g (ask A N r s X.raw v j) = X.respond v j := by
  let rel q z := ∃ X : Data A N r s u a b, ∃ v j, ask A N r s X.raw v j = q ∧ X.respond v j = z
  let g q := if t : ∃ z, rel q z then t.choose else (Reply A N r s).serial.symm 0
  refine ⟨g, fun X v j => ?_⟩
  have e : ∃ z, rel (ask A N r s X.raw v j) z := ⟨_, X, v, j, rfl, rfl⟩
  obtain ⟨Y, w, k, hq, he⟩ := e.choose_spec
  exact (dite_eq_left e).trans (he.symm.trans (Y.consistent X hq))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)

abbrev Queries := Format.vec ((D.scheme.m) + (bits r s (Tether.width N r s))) (.vec (D.scheme.h) (Query A N r s))
abbrev ReadyQueries := Format.pair (Neighborhood.Rows (D.scheme.m) (D.scheme.d)) (Queries A N r s)
abbrev Source := Format.pair (.vec (D.scheme.m) .bit) (.pair (Raw (D.scheme.m) (D.scheme.d)) A.scheme.format)
abbrev Gathered := Format.pair (.vec (D.scheme.m) .bit) (.pair (.vec (D.scheme.m) (Preview (D.scheme.d))) (Fmt.groups (D.scheme.m) (D.scheme.d) (D.scheme.h) (Letters A)))

def collect (x : A.format.obj) : (Source A).obj :=
  (D.live x.1, (D.nav x.1, D.flags x.1), A.rows x)

def gathered (x : A.format.obj) : (Gathered A).obj :=
  (D.live x.1, preview D x.1, Window.reads 2 (A.rows x))

def spread (x : (Gathered A).obj) : (ReadyQueries A N r s).obj :=
  (fun v => (x.2.2 v).1, fun v k =>
    let w := Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s)) v
    (k, w.2, x.1 w.1, x.2.1 w.1, (x.2.2 w.1).2 k))

theorem collect_net : Circuit F A.format (Source A) (collect A) (A.format.width + 2 * (Source A).width) := by
  let tap : (Source A).pins → A.format.pins
    | .inl (v, i) => .inl (.inr (v, .inl (.inl i)))
    | .inr (.inl (.inl (v, j))) => .inl (.inl (v, .inl j))
    | .inr (.inl (.inr (v, j))) => .inl (.inr (v, .inr (.inl j)))
    | .inr (.inr (v, .inl j)) => .inl (.inl (v, .inl j))
    | .inr (.inr (v, .inr j)) => .inr (v, j)
  exact Circuit.project tap (by rintro x (⟨v, i⟩|(⟨v, j⟩|⟨v, j⟩)|⟨v, j|j⟩) <;> rfl)

theorem spread_net : Circuit F (Gathered A) (ReadyQueries A N r s) (spread A N r s)
    ((Gathered A).width + 34 * (ReadyQueries A N r s).width) := by
  apply Window.Tile.project_const
  rintro (⟨v, i⟩|⟨v, k, i|i|i|i|i⟩)
  · exact .inl ⟨.inr (.inr (v, .inl i)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr (D.scheme.h)).code k i, fun _ => rfl⟩
  · exact .inr ⟨(Format.addr (bits r s (Tether.width N r s))).code (Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s)) v).2 i, fun _ => rfl⟩
  · exact .inl ⟨.inl ((Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s)) v).1, i), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl ((Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s)) v).1, i)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr ((Match.rowIndex (D.scheme.m) (bits r s (Tether.width N r s)) v).1, .inr (k, i))), fun _ => rfl⟩

def queryCost (v z : ℕ) :=
  4 * (A.format.width + 2 * (Source A).width)+
    (4 * (Format.vec (D.scheme.m) .bit).width + (4 * (2 ^ (D.scheme.m) * (100 + ((D.scheme.m) + 2 ^ radius (D.scheme.d))) ^ 60) + 3 * Window.readCost (D.scheme.m) (D.scheme.d) v z))+
    4 * ((Gathered A).width + 34 * (ReadyQueries A N r s).width)

variable {A N r s} {u w v z : ℕ} {a b : Wire} {P : Set (Table F)}

theorem queries (hw : 3 ≤ w) (ht : Access F w P ((D.scheme.m) + (D.scheme.d)) v z)
    (cap : 2 ^ (D.scheme.h) * (Letters A).width ≤ v) :
    Computes F w P A.format (ReadyQueries A N r s) (fun X : Data A N r s u a b => X.raw)
      (fun X => (D.nav X.raw.1, ask A N r s X.raw)) (fun _ => 1) (queryCost A N r s v z) := by
  let I := Data A N r s u a b
  let live := Format.vec (D.scheme.m) .bit
  have start := Computes.of_map (L := P) (x := fun X : I => X.raw)
    (Map.circuit hw (collect_net A)) (fun _ => rfl)
  have keep := Computes.of_map (y := fun X : I => D.live X.raw.1) (L := P) (x := fun X : I => D.live X.raw.1)
    (Map.circuit hw (Circuit.id F live)) (fun _ => rfl)
  obtain ⟨t, hg, hb⟩ := cheap_preview F (m := (D.scheme.m)) (d := (D.scheme.d)) le_rfl
  have hc : Circuit F (Raw (D.scheme.m) (D.scheme.d)) (.vec (D.scheme.m) (Preview (D.scheme.d))) inspect (2 ^ (D.scheme.m) * (100 + ((D.scheme.m) + 2 ^ radius (D.scheme.d))) ^ 60) :=
    hg.mono (by omega)
  have scan := Computes.of_map (L := P) (x := fun X : I => (collect A X.raw).2.1)
    (Map.circuit hw hc) (fun _ => rfl)
  have move := Window.reads_net hw ht (fun X : I => A.rows X.raw) (fun X => X.q.core.reciprocal) cap
  have stop := Computes.of_map (L := P) (x := fun X : I => gathered A X.raw)
    (Map.circuit hw (spread_net A N r s)) (fun _ => rfl)
  have done := (start.comp (keep.par (scan.par move))).comp stop
  simp only [one_mul] at done
  exact done

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing Finset
open scoped Classical

variable {F : Type} [Field F]

theorem local_map {P Q : Format} {g : P.obj → Q.obj} {R : ℕ}
    (hp : ∀ j : Q.pins, ∃ z : Finset P.pins, z.card ≤ R ∧ ∀ x y,
      (∀ k ∈ z, P.code x k = P.code y k) → Q.code (g x) j = Q.code (g y) j) :
    Circuit F P Q g (P.width + Install.localCost R * Q.width) := by
  have h : Install.Depends (Q.code ∘ g ∘ P.code.symm) R := by
    intro j
    obtain ⟨z, hz, he⟩ := hp j
    refine ⟨z, hz, fun x y h => he _ _ ?_⟩
    simpa only [Equiv.apply_symm_apply] using h
  exact h.bnet F

private abbrev Before (m d h l ℓ : ℕ) :=
  Format.pair (Neighborhood.Rows m d) (.vec (m + l) (.vec h (Output ℓ d l)))

private abbrev After (m _d h l ℓ : ℕ) :=
  Format.pair (Fmt.rows (m + l) 3 h (.addr ℓ))
    (.vec (m + l) (.pair (.pair .bit .bit) (.pair (Group.Flags 3) (.vec h (.addr ℓ)))))

private def rr {m d h l ℓ : ℕ} (x : (Before m d h l ℓ).obj) : (After m d h l ℓ).obj :=
  let lab i k := (x.2 i k).1
  let z i j := (x.2 i 0).2.2 j
  (fun i => (fun j => follow x.1 (Match.rowIndex m l i).1 (z i j), lab i),
   fun i => (((x.2 i 0).2.1, false), fun j => ((z i j).1, (z i j).1), lab i))

private theorem build (m d h L ℓ : ℕ) :
    Circuit F (Before m d h L ℓ) (After m d h L ℓ) rr
      ((Before m d h L ℓ).width + Install.localCost (2 ^ d + (Hint d L).width) * (After m d h L ℓ).width) := by
  let P := Before m d h L ℓ
  let Q := After m d h L ℓ
  let g : P.obj → Q.obj := rr
  let R := 2 ^ d + (Hint d L).width
  have hr : 1 ≤ R := (Nat.two_pow_pos d).trans_le (Nat.le_add_right _ _)
  let ok (j : Q.pins) := ∃ z : Finset P.pins, z.card ≤ R ∧ ∀ x y,
    (∀ k ∈ z, P.code x k = P.code y k) → Q.code (g x) j = Q.code (g y) j
  have pick {j : Q.pins} (i : P.pins) (eq : ∀ x, Q.code (g x) j = P.code x i) : ok j :=
    ⟨{i}, by simpa using hr, fun x y he => (eq _).trans ((he i (by simp)).trans (eq _).symm)⟩
  apply local_map
  change ∀ j, ok j
  rintro (⟨v, ⟨j, b⟩|⟨k, b⟩⟩|⟨v, (b|b)|⟨j, b|b⟩|⟨k, b⟩⟩)
  · obtain ⟨z, hz⟩ := Match.append_pin m L b
    let v₀ := (Match.rowIndex m L v).1
    let tick (x : P.obj) := (x.2 v 0).2.2 j
    let lift : (Hint d L).pins → P.pins := fun i => .inr (v, 0, .inr (.inr (j, i)))
    have eq (x : P.obj) : Q.code (g x) (.inl (v, .inl (j, b))) =
        z.elim ((Format.addr m).code (if (tick x).2.1 then x.1 v₀ (tick x).2.2.1 else v₀))
          ((Format.addr L).code (tick x).2.2.2) := by
      change (Format.addr (m + L)).code (follow x.1 v₀ (tick x)) b = _
      unfold follow
      rw [hz]
    rcases z with k|k
    · let src : B d → P.pins := fun i => .inl (v₀, i, k)
      refine ⟨univ.image src ∪ univ.image lift, ?_, ?_⟩
      · exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans_eq (by simp)) card_image_le)
      · intro x y he
        have ht : tick x = tick y := by
          apply (Hint d L).code.injective
          funext i
          exact he _ (mem_union_right _ (mem_image_of_mem lift (mem_univ i)))
        rw [eq, eq, ht]
        simp only [Sum.elim_inl]
        split
        · exact he _ (mem_union_left _ (mem_image_of_mem src (mem_univ _)))
        · rfl
    · exact pick (lift (.inr (.inr (.inr k)))) (fun x => eq x)
  · exact pick (.inr (v, k, .inl b)) (fun _ => rfl)
  · exact pick (.inr (v, 0, .inr (.inl b))) (fun _ => rfl)
  · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  · exact pick (.inr (v, 0, .inr (.inr (j, .inl b)))) (fun _ => rfl)
  · exact pick (.inr (v, 0, .inr (.inr (j, .inl b)))) (fun _ => rfl)
  · exact pick (.inr (v, k, .inl b)) (fun _ => rfl)

variable {D : Template F} (A : Attachment D) (N r s : ℕ)

abbrev RawReply := Format.pair (Neighborhood.Rows (D.scheme.m) (D.scheme.d)) (Replies A N r s)
abbrev result (u : ℕ) := template A.scheme ((D.scheme.m) + (bits r s (Tether.width N r s))) (D.scheme.h) u
def readsBound (_ : Attachment D) (N r s : ℕ) := 2 ^ (D.scheme.d) + (Hint (D.scheme.d) (bits r s (Tether.width N r s))).width

theorem render_circuit (u : ℕ) :
    Circuit F (RawReply A N r s) (result A N r s u).format
      (fun x => render A N r s x.1 x.2)
      ((RawReply A N r s).width + Install.localCost (readsBound A N r s) * (result A N r s u).format.width) :=
  build (D.scheme.m) (D.scheme.d) (D.scheme.h) (bits r s (Tether.width N r s)) (script A.scheme).width

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)

def gateWidth := (Query A N r s).width + (Reply A N r s).width

def cost (u v z : ℕ) :=
  queryCost A N r s v z +
    (4 * (Neighborhood.Rows (D.scheme.m) (D.scheme.d)).width + 2 ^ ((D.scheme.m) + (bits r s (Tether.width N r s))) * (2 ^ (D.scheme.h) * (1 + (Query A N r s).width + (Reply A N r s).width))) +
    4 * ((RawReply A N r s).width + Install.localCost (readsBound A N r s) * (result A N r s u).format.width)

variable {A N r s} {u : ℕ} {a b : Wire}

theorem control :
    ∃ gate : Table F, ∀ {w v z : ℕ} {P : Set (Table F)}, 3 ≤ w → gate ∈ P →
      gateWidth A N r s ≤ w → Access F w P ((D.scheme.m) + (D.scheme.d)) v z → 2 ^ (D.scheme.h) * (Letters A).width ≤ v →
      Computes F w P A.format (result A N r s u).format
        (fun X : Data A N r s u a b => X.raw) (fun X => X.frame) (fun _ => 1) (cost A N r s u v z) := by
  let I := Data A N r s u a b
  obtain ⟨g, hg⟩ := lookup_exists (A := A) (N := N) (r := r) (s := s) (a := a) (b := b) (u := u)
  let gate := lookup F (Query A N r s) (Reply A N r s) (fun x y => @ite F (g x = y) (Classical.propDecidable _) 1 0)
  refine ⟨gate, ?_⟩
  intro w v z P hw allowed wide ht cap
  have one : Map F w P (Query A N r s) (Reply A N r s) g
      (1 + (Query A N r s).width + (Reply A N r s).width) := Kernel.lookup wide allowed
  have all := Map.vec _ (fun _ : B ((D.scheme.m) + (bits r s (Tether.width N r s))) => Map.vec _ (fun _ : B (D.scheme.h) => one))
  have keep := Map.circuit (L := P) hw (Circuit.id F (Neighborhood.Rows (D.scheme.m) (D.scheme.d)))
  have start := queries (a := a) (b := b) (u := u) (N := N) (r := r) (s := s) hw ht cap
  have go := Computes.of_map (A := ReadyQueries A N r s) (B := RawReply A N r s) (x := fun X : I => (D.nav X.raw.1, ask A N r s X.raw))
    (y := fun X : I => (D.nav X.raw.1, X.respond)) (keep.par all)
    (fun X => Prod.ext rfl (funext fun i => funext fun j => hg X i j))
  have finish := Computes.of_map (A := RawReply A N r s) (B := (result A N r s u).format) (L := P) (x := fun X : I => (D.nav X.raw.1, X.respond))
    (Map.circuit hw (render_circuit A N r s u)) (fun X => X.rendered)
  have run := (start.comp go).comp finish
  simp only [one_mul] at run
  exact run

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s u : ℕ)

abbrev Occupied (l : B A.ℓ) := {i : B A.k // A.live l i = true ∧ i ≠ 0}

def destination (l : B A.ℓ) (i : B A.k) : B (bits r s (Tether.width N r s)) :=
  if he : A.live l i = true ∧ i ≠ 0 then
    if h : Fintype.card (Occupied A l) ≤ r then
      suffix r s (Tether.width N r s) (Tether.member ((), History.Reset.rank (Function.Embedding.subtype _) h ⟨i, he⟩))
    else 0
  else 0

def shift (raw : A.format.obj) (t : A.scheme.Span) : (result A N r s u).scheme.Span :=
  ((Data.combine t.1.1 (destination A N r s (raw.2 t.1.1 t.1.2.1) t.1.2.2), t.1.2.1, 0),
    Chain.Frame.pair A.e (A.scheme.direction (A.rows raw) t, t.2))

namespace Data
variable {A N r s u} {a b : Wire} (X : Data A N r s u a b)

private def occupied (z : X.G.V × Cell D.scheme.h) :
    Attachment.Encloses.Members z ≃ Occupied A (X.letter z.1 z.2) := by
  let f (t : Attachment.Encloses.Members z) : Occupied A (X.letter z.1 z.2) :=
    ⟨X.q.slot t.val, (X.exists_iff ..).mp ⟨.inr t.val, t.property, rfl⟩, X.q.positive t.val⟩
  refine Equiv.ofBijective f ⟨fun i j he => (X.q.memberKey z).injective (congrArg Subtype.val he), ?_⟩
  rintro ⟨j, hj, h0⟩
  obtain ⟨w, hw, he⟩ := (X.exists_iff ..).mpr hj
  rcases w with w|t
  · exact (h0 he.symm).elim
  · exact ⟨⟨t, hw⟩, Subtype.ext he⟩

theorem destination_eq (t : X.T) :
    destination A N r s (X.tag (.inr t)).1 (X.tag (.inr t)).2 =
      suffix r s (Tether.width N r s) (Tether.member ((), X.e.slot t)) := by
  let z := X.G.park t
  let l := X.letter z.1 z.2
  let v := X.occupied z
  have hv : ∀ i, (v i).val = X.q.memberKey z i := fun _ => rfl
  have hc : Fintype.card (Occupied A l) ≤ r := by
    rw [← Fintype.card_congr v]
    refine LE.le.trans ?_ (Fintype.card_fin r).le
    apply Fintype.card_le_of_injective (fun i => X.e.slot i.val)
    exact fun i j h => Subtype.ext (X.e.unique (Prod.ext (i.property.trans j.property.symm) h))
  have hi : A.live l (X.q.slot t) = true ∧ X.q.slot t ≠ 0 := (v ⟨t, rfl⟩).property
  unfold tag
  rw [X.token]
  change destination A N r s l (X.q.slot t) = _
  rw [destination, dite_eq_left hi, dite_eq_left hc]
  apply congrArg (fun i => suffix r s (Tether.width N r s) (Tether.member ((), i)))
  change _ = X.q.number X.allocation t
  rw [X.q.number_at X.allocation t z rfl]
  exact History.Reset.rank_eq (fun i => ⟨v.symm i, (congrArg Subtype.val (v.apply_symm_apply i)).symm.trans (hv _)⟩)
    (fun i => ⟨v i, (hv i).symm⟩) rfl

theorem boundary_shift (i : slots a ⊕ slots b) :
    let x := (X.p.boundary i).val
    let y := (X.pres.pres.boundary i).val
    y.1 = shift A N r s u X.raw x.1 ∧ y.2.val = x.2.val ∧
      (result A N r s u).scheme.width X.frame.1 y.1 = A.scheme.width (A.rows X.raw) x.1 := by
  let g := written X.q X.e X.loopless X.directory
  let t := boundaryEnd X.route.graph i
  let j := boundaryEnd X.old i
  have hx : (X.p.boundary i).val = X.p.toSeating.ends j := by cases i <;> rfl
  have hy : (X.pres.pres.boundary i).val = g.seating.ends t := by cases i <;> rfl
  have he : X.f.old X.p t = X.p.toSeating.ends j := X.f.old_boundary X.p i
  have ord : (g.seating.ends t).2.val = (X.p.toSeating.ends j).2.val :=
    (g.ends _).2.trans (congrArg (fun q => q.2.val) he)
  have sz : (result A N r s u).scheme.width X.frame.1 (g.seating.ends t).1 =
      A.scheme.width (A.rows X.raw) (X.p.toSeating.ends j).1 := by rw [(g.ends _).1, g.size, he]
  rw [hx, hy]
  refine ⟨(g.ends _).1.trans ?_, ord, sz⟩
  have eqt : t = X.route.original j := by cases i <;> rfl
  obtain ⟨u', hu⟩ : ∃ u' : X.T, X.old.station j = .inr u' := by
    cases i <;> exact ⟨_, rfl⟩
  have site := (X.span_at j).trans (congrArg (fun v => (X.p.vertex v, X.port j)) hu)
  have dir := X.q.directed j
  unfold Written.span shift
  change (g.vertex (X.route.graph.station t), X.f.lane X.p t) = _
  rw [Chain.Frame.lane, he, eqt, X.route.station_original, X.route.side_original, dir, site, hu]
  change ((X.hostOut (Tether.member ((X.G.park u').1, X.e.slot u')), cellIndex _ (X.G.park u').2, 0), _) =
    ((combine (X.p.vertex (.inr u')).1 (destination A N r s (X.tag (.inr u')).1 (X.tag (.inr u')).2),
      (X.p.vertex (.inr u')).2.1, 0), _)
  rw [X.destination_eq, X.vertex]
  exact congrArg (fun y => ((y, cellIndex _ (X.G.park u').2, (0 : B 0)), _))
    (X.child_address (X.G.park u').1 (Tether.member ((), X.e.slot u')))

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper
namespace CoefficientTensor

variable {X Y Z U V W : Type*}

def firstFlattening (T : Tensor Coeff X Y Z) : Matrix (Y × Z) X Coeff :=
  fun yz x => T x yz.1 yz.2

def flatteningRank [Fintype X] (T : Tensor Coeff X Y Z) : ℕ :=
  (firstFlattening T).rank

theorem firstFlattening_restrict [Fintype X] [Fintype Y] [Fintype Z]
    (a : U → X → Coeff) (b : V → Y → Coeff) (c : W → Z → Coeff)
    (T : Tensor Coeff X Y Z) :
    firstFlattening (Tensor.restrict a b c T) =
      (show Matrix (V × W) (Y × Z) Coeff from
        fun vw yz => b vw.1 yz.1 * c vw.2 yz.2) * firstFlattening T *
        Matrix.transpose a := by
  funext vw u
  change (∑ x, ∑ y, ∑ z, a u x * b vw.1 y * c vw.2 z * T x y z) =
    ∑ x, (∑ yz : Y × Z, (b vw.1 yz.1 * c vw.2 yz.2) * T x yz.1 yz.2) * a u x
  simp only [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  ring

theorem flatteningRank_mono [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor Coeff X Y Z} {S : Tensor Coeff U V W} (h : Restricts T S) :
    flatteningRank S ≤ flatteningRank T := by
  rcases h with ⟨a, b, c, rfl⟩
  unfold flatteningRank
  rw [firstFlattening_restrict]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

@[simp] theorem flatteningRank_zero [Fintype X] :
    flatteningRank (0 : Tensor Coeff X Y Z) = 0 := by
  exact Matrix.rank_zero

theorem flatteningRank_le_card [Fintype X] (T : Tensor Coeff X Y Z) :
    flatteningRank T ≤ Fintype.card X :=
  Matrix.rank_le_card_width _

theorem card_le_flatteningRank_of_identity [Fintype X]
    {I : Type*} [Fintype I] [DecidableEq I]
    (T : Tensor Coeff X Y Z) (rows : I → Y × Z) (cols : I → X)
    (hidentity : ∀ i j, T (cols j) (rows i).1 (rows i).2 =
      if i = j then 1 else 0) :
    Fintype.card I ≤ flatteningRank T := by
  have heq : (firstFlattening T).submatrix rows cols = (1 : Matrix I I Coeff) := by
    funext i j
    exact hidentity i j
  have h := Matrix.rank_submatrix_le (firstFlattening T) rows cols
  rw [heq, Matrix.rank_one] at h
  exact h

@[simp] theorem flatteningRank_natTensor (n : ℕ) :
    flatteningRank (natTensor n) = n := by
  classical
  apply Nat.le_antisymm
  · simpa only [Fintype.card_fin] using flatteningRank_le_card (natTensor n)
  · have h := card_le_flatteningRank_of_identity (natTensor n)
      (fun i : Fin n => (i, i)) id (by
        intro i j
        simp [natTensor, eq_comm])
    simpa only [Fintype.card_fin] using h

theorem flatteningRank_le_of_rankAtMost [Fintype X] [Fintype Y] [Fintype Z]
    {T : Tensor Coeff X Y Z} {r : ℕ} (h : Tensor.RankAtMost T r) :
    flatteningRank T ≤ r := by
  have h' := flatteningRank_mono ((rankAtMost_iff_natTensor_restricts T r).mp h)
  simpa only [flatteningRank_natTensor] using h'

theorem flatteningRank_le_rank [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) : flatteningRank T ≤ rank T :=
  flatteningRank_le_of_rankAtMost (rank_spec T)

theorem flatteningRank_matrixCoefficients
    {A B C : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Nonempty C] :
    flatteningRank (Tensor.matrixCoefficients (K := Coeff) A B C) =
      Fintype.card A * Fintype.card B := by
  classical
  apply Nat.le_antisymm
  · simpa only [Fintype.card_prod] using
      flatteningRank_le_card (Tensor.matrixCoefficients (K := Coeff) A B C)
  · let c : C := Classical.choice inferInstance
    have h := card_le_flatteningRank_of_identity
      (Tensor.matrixCoefficients (K := Coeff) A B C)
      (fun i : A × B => ((i.2, c), (c, i.1))) id (by
        intro i j
        simp only [Tensor.matrixCoefficients, id_eq]
        split_ifs <;> simp_all [Prod.ext_iff])
    simpa only [Fintype.card_prod] using h

theorem flatteningRank_square (n : ℕ) :
    flatteningRank (Tensor.matrixCoefficients (K := Coeff) (Fin n) (Fin n) (Fin n)) =
      n ^ 2 := by
  by_cases hn : n = 0
  · subst n
    exact Nat.eq_zero_of_le_zero (by
      simpa using flatteningRank_le_card
        (Tensor.matrixCoefficients (K := Coeff) (Fin 0) (Fin 0) (Fin 0)))
  · let : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    simpa only [Fintype.card_fin, pow_two] using
      (flatteningRank_matrixCoefficients (A := Fin n) (B := Fin n) (C := Fin n))

private def blockRows : (Y × Z) ⊕ (V × W) → (Y ⊕ V) × (Z ⊕ W)
  | .inl yz => (.inl yz.1, .inl yz.2)
  | .inr vw => (.inr vw.1, .inr vw.2)

private def insertBlockRows [DecidableEq Y] [DecidableEq Z]
    [DecidableEq V] [DecidableEq W] :
    Matrix ((Y ⊕ V) × (Z ⊕ W)) ((Y × Z) ⊕ (V × W)) Coeff
  | (.inl y, .inl z), .inl yz => if yz = (y, z) then 1 else 0
  | (.inr v, .inr w), .inr vw => if vw = (v, w) then 1 else 0
  | _, _ => 0

theorem blockMatrix_rank {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n Coeff) (B : Matrix p q Coeff) :
    Matrix.rank (blockMatrix A B) = A.rank + B.rank := by
  have hblock : blockMatrix A B = Matrix.fromBlocks A 0 0 B := by
    funext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  rw [hblock]
  let e : (m ⊕ p → Coeff) ≃ₗ[Coeff] (m → Coeff) × (p → Coeff) :=
    LinearEquiv.sumArrowLequivProdArrow m p Coeff Coeff
  let d : (n ⊕ q → Coeff) ≃ₗ[Coeff] (n → Coeff) × (q → Coeff) :=
    LinearEquiv.sumArrowLequivProdArrow n q Coeff Coeff
  have hcomp :
      e.toLinearMap.comp (Matrix.fromBlocks A 0 0 B).mulVecLin =
        (A.mulVecLin.prodMap B.mulVecLin).comp d.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · funext i
      change ((Matrix.fromBlocks A 0 0 B).mulVecLin x) (Sum.inl i) =
        (A.mulVecLin (x ∘ Sum.inl)) i
      simp [Matrix.fromBlocks_mulVec]
    · funext i
      change ((Matrix.fromBlocks A 0 0 B).mulVecLin x) (Sum.inr i) =
        (B.mulVecLin (x ∘ Sum.inr)) i
      simp [Matrix.fromBlocks_mulVec]
  have hmap :
      (LinearMap.range (Matrix.fromBlocks A 0 0 B).mulVecLin).map e.toLinearMap =
        (LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin) := by
    rw [← LinearMap.range_comp, hcomp, LinearEquiv.range_comp, LinearMap.range_prodMap]
  let ep :
      ((LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin)) ≃ₗ[Coeff]
        (LinearMap.range A.mulVecLin) × (LinearMap.range B.mulVecLin) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), ⟨x.1.2, x.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  calc
    (Matrix.fromBlocks A 0 0 B).rank =
        Module.finrank Coeff
          ((LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin)) :=
      (e.ofSubmodules _ _ hmap).finrank_eq
    _ = Module.finrank Coeff
        ((LinearMap.range A.mulVecLin) × (LinearMap.range B.mulVecLin)) :=
      ep.finrank_eq
    _ = A.rank + B.rank := Module.finrank_prod

theorem flatteningRank_blockSum_eq_blockMatrix_rank
    [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor Coeff X Y Z) (S : Tensor Coeff U V W) :
    flatteningRank (blockSum T S) =
      Matrix.rank (blockMatrix (firstFlattening T) (firstFlattening S)) := by
  classical
  let D : Matrix ((Y × Z) ⊕ (V × W)) (X ⊕ U) Coeff :=
    blockMatrix (firstFlattening T) (firstFlattening S)
  have hsub : (firstFlattening (blockSum T S)).submatrix blockRows id = D := by
    funext yz x
    rcases yz with yz | vw <;> rcases x with x | u <;> rfl
  have hmul : insertBlockRows * D = firstFlattening (blockSum T S) := by
    funext yz x
    change (∑ j : (Y × Z) ⊕ (V × W), insertBlockRows yz j * D j x) =
      blockSum T S x yz.1 yz.2
    rcases yz with ⟨y, z⟩
    rcases y with y | v <;> rcases z with z | w <;> rcases x with x | u <;>
      simp [insertBlockRows, D, blockMatrix, firstFlattening,
        blockSum, Fintype.sum_sum_type, ite_mul]
  apply Nat.le_antisymm
  · change (firstFlattening (blockSum T S)).rank ≤ D.rank
    rw [← hmul]
    exact Matrix.rank_mul_le_right _ _
  · have h := Matrix.rank_submatrix_le (firstFlattening (blockSum T S)) blockRows id
    rw [hsub] at h
    exact h

theorem flatteningRank_blockSum [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor Coeff X Y Z) (S : Tensor Coeff U V W) :
    flatteningRank (blockSum T S) = flatteningRank T + flatteningRank S := by
  rw [flatteningRank_blockSum_eq_blockMatrix_rank]
  exact blockMatrix_rank _ _

end CoefficientTensor

namespace TensorRep

def flatteningRank (T : TensorRep) : ℕ := CoefficientTensor.flatteningRank T.coeff

theorem Restricts.flatteningRank_le {A B : TensorRep} (h : Restricts A B) :
    flatteningRank B ≤ flatteningRank A :=
  CoefficientTensor.flatteningRank_mono h

theorem Equivalent.flatteningRank_eq {A B : TensorRep} (h : Equivalent A B) :
    flatteningRank A = flatteningRank B :=
  Nat.le_antisymm h.2.flatteningRank_le h.1.flatteningRank_le

end TensorRep

namespace TensorClass

def flatteningRank : TensorClass → ℕ :=
  Quotient.lift TensorRep.flatteningRank (fun _ _ h => h.flatteningRank_eq)

@[simp] theorem flatteningRank_ofRep (T : TensorRep) :
    flatteningRank (ofRep T) = T.flatteningRank := rfl

theorem flatteningRank_mono {A B : TensorClass} (h : A ≤ B) :
    flatteningRank A ≤ flatteningRank B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      exact TensorRep.Restricts.flatteningRank_le h

theorem flatteningRank_ofTensor {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor Coeff X Y Z) :
    flatteningRank (ofTensor T) = CoefficientTensor.flatteningRank T := by
  apply Nat.le_antisymm
  · exact CoefficientTensor.flatteningRank_mono (TensorRep.restricts_ofTensor T)
  · exact CoefficientTensor.flatteningRank_mono (TensorRep.ofTensor_restricts T)

theorem flatteningRank_le_rank (T : TensorClass) : flatteningRank T ≤ rank T := by
  induction T using Quotient.inductionOn with | h T =>
    exact CoefficientTensor.flatteningRank_le_rank T.coeff

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Upper
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open OAI.MatrixMultiplication.Foundation
open OAI.LinearAlgebra.MatrixExponent.Upper.CoefficientTensor
open scoped NNReal

namespace OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass

noncomputable instance : Add TensorClass where
  add A B := Quotient.liftOn₂ A B
    (fun a b => ofTensor (blockSum a.coeff b.coeff)) (by
      intro a b a' b' ha hb
      exact ofTensor_eq (ha.1.blockSum hb.1) (ha.2.blockSum hb.2))

noncomputable instance : Mul TensorClass where
  mul A B := Quotient.liftOn₂ A B
    (fun a b => ofTensor (Tensor.product a.coeff b.coeff)) (by
      intro a b a' b' ha hb
      exact ofTensor_eq (ha.1.product hb.1) (ha.2.product hb.2))

def emptyTensor : Tensor Coeff Empty Empty Empty := fun x => nomatch x
def unitTensor : Tensor Coeff PUnit.{1} PUnit.{1} PUnit.{1} := fun _ _ _ => 1

noncomputable instance : Zero TensorClass := ⟨ofTensor emptyTensor⟩
noncomputable instance : One TensorClass := ⟨ofTensor unitTensor⟩

theorem ofTensor_add {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor Coeff X Y Z) (S : Tensor Coeff U V W) :
    ofTensor T + ofTensor S = ofTensor (blockSum T S) := by
  apply ofTensor_eq
  · exact (TensorRep.ofTensor_restricts T).blockSum (TensorRep.ofTensor_restricts S)
  · exact (TensorRep.restricts_ofTensor T).blockSum (TensorRep.restricts_ofTensor S)

theorem ofTensor_mul {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor Coeff X Y Z) (S : Tensor Coeff U V W) :
    ofTensor T * ofTensor S = ofTensor (Tensor.product T S) := by
  apply ofTensor_eq
  · exact (TensorRep.ofTensor_restricts T).product (TensorRep.ofTensor_restricts S)
  · exact (TensorRep.restricts_ofTensor T).product (TensorRep.restricts_ofTensor S)

private theorem add_comm_aux (A B : TensorClass) : A + B = B + A := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      change ofRep a + ofRep b = ofRep b + ofRep a
      rw [← ofTensor_coeff a, ← ofTensor_coeff b, ofTensor_add, ofTensor_add]
      have heq : Tensor.pullback (Equiv.sumComm _ _) (Equiv.sumComm _ _)
          (Equiv.sumComm _ _) (blockSum b.coeff a.coeff) = blockSum a.coeff b.coeff := by
        funext x y z
        rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> rfl
      rw [← heq]
      exact ofTensor_pullback_equiv _ _ _ _

private theorem add_assoc_aux (A B C : TensorClass) : (A + B) + C = A + (B + C) := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        change (ofRep a + ofRep b) + ofRep c = ofRep a + (ofRep b + ofRep c)
        rw [← ofTensor_coeff a, ← ofTensor_coeff b, ← ofTensor_coeff c]
        simp only [ofTensor_add]
        have heq : Tensor.pullback (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
            (Equiv.sumAssoc _ _ _) (blockSum a.coeff (blockSum b.coeff c.coeff)) =
            blockSum (blockSum a.coeff b.coeff) c.coeff := by
          funext x y z
          rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
            rcases z with (z | z) | z <;> rfl
        rw [← heq]
        exact ofTensor_pullback_equiv _ _ _ _

private theorem zero_add_aux (A : TensorClass) : 0 + A = A := by
  induction A using Quotient.inductionOn with | h a =>
    change 0 + ofRep a = ofRep a
    rw [← ofTensor_coeff a]
    change ofTensor emptyTensor + ofTensor a.coeff = _
    rw [ofTensor_add]
    have heq : Tensor.pullback (Equiv.emptySum Empty _) (Equiv.emptySum Empty _)
        (Equiv.emptySum Empty _) a.coeff = blockSum emptyTensor a.coeff := by
      funext x y z
      rcases x with x | x
      · exact x.elim
      rcases y with y | y
      · exact y.elim
      rcases z with z | z
      · exact z.elim
      rfl
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _

private theorem mul_comm_aux (A B : TensorClass) : A * B = B * A := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      change ofRep a * ofRep b = ofRep b * ofRep a
      rw [← ofTensor_coeff a, ← ofTensor_coeff b, ofTensor_mul, ofTensor_mul]
      have heq : Tensor.pullback (Equiv.prodComm _ _) (Equiv.prodComm _ _)
          (Equiv.prodComm _ _) (Tensor.product b.coeff a.coeff) =
          Tensor.product a.coeff b.coeff := by
        funext x y z
        exact mul_comm _ _
      rw [← heq]
      exact ofTensor_pullback_equiv _ _ _ _

private theorem mul_assoc_aux (A B C : TensorClass) : (A * B) * C = A * (B * C) := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        change (ofRep a * ofRep b) * ofRep c = ofRep a * (ofRep b * ofRep c)
        rw [← ofTensor_coeff a, ← ofTensor_coeff b, ← ofTensor_coeff c]
        simp only [ofTensor_mul]
        have heq : Tensor.pullback (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
            (Equiv.prodAssoc _ _ _) (Tensor.product a.coeff (Tensor.product b.coeff c.coeff)) =
            Tensor.product (Tensor.product a.coeff b.coeff) c.coeff := by
          funext x y z
          exact (mul_assoc _ _ _).symm
        rw [← heq]
        exact ofTensor_pullback_equiv _ _ _ _

private theorem one_mul_aux (A : TensorClass) : 1 * A = A := by
  induction A using Quotient.inductionOn with | h a =>
    change 1 * ofRep a = ofRep a
    rw [← ofTensor_coeff a]
    change ofTensor unitTensor * ofTensor a.coeff = _
    rw [ofTensor_mul]
    have heq : Tensor.pullback (Equiv.punitProd _) (Equiv.punitProd _)
        (Equiv.punitProd _) a.coeff = Tensor.product unitTensor a.coeff := by
      funext x y z
      exact (one_mul _).symm
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _

private theorem zero_mul_aux (A : TensorClass) : 0 * A = 0 := by
  induction A using Quotient.inductionOn with | h a =>
    change 0 * ofRep a = 0
    rw [← ofTensor_coeff a]
    change ofTensor emptyTensor * ofTensor a.coeff = ofTensor emptyTensor
    rw [ofTensor_mul]
    apply ofTensor_eq
    · refine ⟨fun x => x.elim, fun y => y.elim, fun z => z.elim, ?_⟩
      funext x
      exact x.elim
    · refine ⟨fun x => x.1.elim, fun y => y.1.elim, fun z => z.1.elim, ?_⟩
      funext x
      exact x.1.elim

private theorem left_distrib_aux (A B C : TensorClass) : A * (B + C) = A * B + A * C := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        change ofRep a * (ofRep b + ofRep c) = ofRep a * ofRep b + ofRep a * ofRep c
        rw [← ofTensor_coeff a, ← ofTensor_coeff b, ← ofTensor_coeff c]
        simp only [ofTensor_add, ofTensor_mul]
        have heq : Tensor.pullback (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _)
            (Equiv.prodSumDistrib _ _ _)
            (blockSum (Tensor.product a.coeff b.coeff) (Tensor.product a.coeff c.coeff)) =
            Tensor.product a.coeff (blockSum b.coeff c.coeff) := by
          funext x y z
          rcases x with ⟨x, x'⟩
          rcases y with ⟨y, y'⟩
          rcases z with ⟨z, z'⟩
          rcases x' with x' | x' <;> rcases y' with y' | y' <;> rcases z' with z' | z' <;>
            simp [Tensor.pullback, Tensor.product, blockSum, Equiv.prodSumDistrib]
        rw [← heq]
        exact ofTensor_pullback_equiv _ _ _ _

noncomputable instance : CommSemiring TensorClass where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1
  nsmul := nsmulRec
  nsmul_zero := by intros; rfl
  nsmul_succ := (by intros; rfl); add_assoc := add_assoc_aux; add_comm := add_comm_aux
  zero_add := zero_add_aux; add_zero A := by rw [add_comm_aux]; exact zero_add_aux A
  mul_assoc := mul_assoc_aux
  mul_comm := mul_comm_aux
  one_mul := one_mul_aux
  mul_one A := by rw [mul_comm_aux]; exact one_mul_aux A
  zero_mul := zero_mul_aux
  mul_zero A := by rw [mul_comm_aux]; exact zero_mul_aux A
  left_distrib := left_distrib_aux
  right_distrib A B C := by
    rw [mul_comm_aux, left_distrib_aux, mul_comm_aux C A, mul_comm_aux C B]

theorem add_mono {A B C D : TensorClass} (hAB : A ≤ B) (hCD : C ≤ D) :
    A + C ≤ B + D := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        induction D using Quotient.inductionOn with | h d =>
          exact TensorRep.Restricts.ofTensor (hAB.blockSum hCD)

theorem mul_mono {A B C D : TensorClass} (hAB : A ≤ B) (hCD : C ≤ D) :
    A * C ≤ B * D := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        induction D using Quotient.inductionOn with | h d =>
          exact TensorRep.Restricts.ofTensor (hAB.product hCD)

theorem zero_le (A : TensorClass) : 0 ≤ A := by
  induction A using Quotient.inductionOn with | h a =>
    change 0 ≤ ofRep a
    rw [← ofTensor_coeff a]
    apply ofTensor_le
    refine ⟨fun x => x.elim, fun y => y.elim, fun z => z.elim, ?_⟩
    funext x
    exact x.elim

structure Character where
  toHom : TensorClass →+* ℝ≥0
  monotone' : Monotone toHom

noncomputable instance : CoeFun Character (fun _ => TensorClass → ℝ≥0) := ⟨fun f => f.toHom⟩

@[simp] theorem Character.map_zero (f : Character) : f 0 = 0 := f.toHom.map_zero
@[simp] theorem Character.map_one (f : Character) : f 1 = 1 := f.toHom.map_one
@[simp] theorem Character.map_add (f : Character) (A B : TensorClass) :
    f (A + B) = f A + f B := f.toHom.map_add A B
@[simp] theorem Character.map_mul (f : Character) (A B : TensorClass) :
    f (A * B) = f A * f B := f.toHom.map_mul A B

end OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper
namespace CoefficientTensor

theorem matrixCoefficients_pullback_injective
    {K A B C X Y Z : Type*} [CommSemiring K]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (a : X → A) (b : Y → B) (c : Z → C)
    (ha : Function.Injective a) (hb : Function.Injective b) (hc : Function.Injective c) :
    Tensor.pullback (Prod.map a b) (Prod.map b c) (Prod.map c a)
      (Tensor.matrixCoefficients (K := K) A B C) =
      Tensor.matrixCoefficients (K := K) X Y Z := by
  funext x y z
  change (if b x.2 = b y.1 ∧ c y.2 = c z.1 ∧ a z.2 = a x.1 then (1 : K) else 0) =
    if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0
  simp only [ha.eq_iff, hb.eq_iff, hc.eq_iff]

def squareProductCoordinates (n m : ℕ) :
    ((Fin n × Fin n) × (Fin m × Fin m)) ≃ (Fin (n * m) × Fin (n * m)) where
  toFun p := (finProdFinEquiv (p.1.1, p.2.1), finProdFinEquiv (p.1.2, p.2.2))
  invFun p :=
    ((((finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)).symm p.1).1,
        ((finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)).symm p.2).1),
      (((finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)).symm p.1).2,
        ((finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)).symm p.2).2))
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, ⟨u, v⟩⟩
    simp only [Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨i, j⟩
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

theorem square_product_pullback (n m : ℕ) :
    Tensor.pullback (squareProductCoordinates n m) (squareProductCoordinates n m)
      (squareProductCoordinates n m) (Upper.matrixTensor (n * m) (n * m) (n * m)) =
      Tensor.product (Upper.matrixTensor n n n) (Upper.matrixTensor m m m) := by
  let e : (Fin n × Fin m) ≃ Fin (n * m) := finProdFinEquiv
  have he := matrixCoefficients_pullback_injective (K := Coeff) e e e
    e.injective e.injective e.injective
  funext x y z
  let x' : (Fin n × Fin m) × (Fin n × Fin m) := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  let y' : (Fin n × Fin m) × (Fin n × Fin m) := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  let z' : (Fin n × Fin m) × (Fin n × Fin m) := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  calc
    _ = Tensor.matrixCoefficients (K := Coeff) (Fin n × Fin m) (Fin n × Fin m)
        (Fin n × Fin m) x' y' z' := congrFun (congrFun (congrFun he x') y') z'
    _ = _ := (Tensor.matrixCoefficients_product (K := Coeff) x' y' z').symm

theorem square_restricts_of_le {n m : ℕ} (h : n ≤ m) :
    Restricts (Upper.matrixTensor m m m) (Upper.matrixTensor n n n) := by
  let e : Fin n → Fin m := fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun k : Fin m => k.val) hij
  have hr := Restricts.pullback (Upper.matrixTensor m m m)
    (Prod.map e e) (Prod.map e e) (Prod.map e e)
  have hp := matrixCoefficients_pullback_injective (K := Coeff) e e e he he he
  change Tensor.pullback (Prod.map e e) (Prod.map e e) (Prod.map e e)
    (Upper.matrixTensor m m m) = Upper.matrixTensor n n n at hp
  rwa [hp] at hr

theorem square_rankAtMost_cubic (n : ℕ) :
    Tensor.RankAtMost (Upper.matrixTensor n n n) (n ^ 3) := by
  let a : (Fin n × Fin n × Fin n) → (Fin n × Fin n) → Coeff :=
    fun p x => if p.1 = x.1 ∧ p.2.1 = x.2 then 1 else 0
  let b : (Fin n × Fin n × Fin n) → (Fin n × Fin n) → Coeff :=
    fun p y => if p.2.1 = y.1 ∧ p.2.2 = y.2 then 1 else 0
  let c : (Fin n × Fin n × Fin n) → (Fin n × Fin n) → Coeff :=
    fun p z => if p.2.2 = z.1 ∧ z.2 = p.1 then 1 else 0
  have hr := Tensor.rankAtMost_sum_rankOne a b c
  have heq : (fun x y z => ∑ p, Tensor.rankOne (a p) (b p) (c p) x y z) =
      Upper.matrixTensor n n n := by
    funext x y z
    rw [Finset.sum_eq_single (x.1, x.2, y.2)]
    · by_cases hxy : x.2 = y.1 <;> by_cases hyz : y.2 = z.1 <;>
        by_cases hzx : z.2 = x.1 <;>
          simp [a, b, c, Tensor.rankOne, Upper.matrixTensor, Tensor.matrixCoefficients, hxy, hyz, hzx]
    · intro p hp hne
      by_cases hi : p.1 = x.1
      · by_cases hj : p.2.1 = x.2
        · by_cases hk : p.2.2 = y.2
          · exact (hne (Prod.ext hi (Prod.ext hj hk))).elim
          · simp [a, b, c, Tensor.rankOne, hk]
        · simp [a, b, c, Tensor.rankOne, hj]
      · simp [a, b, c, Tensor.rankOne, hi]
    · simp
  rw [heq] at hr
  simpa [Fintype.card_prod, Fintype.card_fin, pow_succ, mul_assoc] using hr

end CoefficientTensor

namespace TensorClass

noncomputable def square (n : ℕ) : TensorClass :=
  ofTensor (Upper.matrixTensor n n n)

theorem square_mul (n m : ℕ) : square n * square m = square (n * m) := by
  unfold square
  rw [ofTensor_mul, ← CoefficientTensor.square_product_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

theorem square_mono {n m : ℕ} (h : n ≤ m) : square n ≤ square m :=
  ofTensor_le (CoefficientTensor.square_restricts_of_le h)

@[simp] theorem square_one : square 1 = 1 := by
  let e : (Fin 1 × Fin 1) ≃ PUnit :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => (0, 0)
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  have heq : Tensor.pullback e e e unitTensor = Upper.matrixTensor 1 1 1 := by
    funext x y z
    have h₁ : x.2 = y.1 := Subsingleton.elim _ _
    have h₂ : y.2 = z.1 := Subsingleton.elim _ _
    have h₃ : z.2 = x.1 := Subsingleton.elim _ _
    simp [Tensor.pullback, unitTensor, Upper.matrixTensor, Tensor.matrixCoefficients, h₁, h₂, h₃]
  change ofTensor (Upper.matrixTensor 1 1 1) = ofTensor unitTensor
  rw [← heq]
  exact ofTensor_pullback_equiv _ e e e

theorem square_pow (n j : ℕ) : square (n ^ j) = square n ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← square_mul, ih, pow_succ]

theorem rank_square_le (n : ℕ) : rank (square n) ≤ n ^ 3 := by
  rw [square, rank_ofTensor]
  exact (CoefficientTensor.rank_le_iff _ _).mpr
    (CoefficientTensor.square_rankAtMost_cubic n)

theorem square_rank_upper (n : ℕ) : rank (square n) ≤ n ^ 3 := rank_square_le n

theorem flatteningRank_square (n : ℕ) : flatteningRank (square n) = n ^ 2 := by
  rw [square, flatteningRank_ofTensor]
  exact CoefficientTensor.flatteningRank_square n

theorem square_rank_lower (n : ℕ) : n ^ 2 ≤ rank (square n) := by
  rw [← flatteningRank_square n]
  exact flatteningRank_le_rank (square n)

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Upper
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open OAI.MatrixMultiplication.Foundation
open OAI.LinearAlgebra.MatrixExponent.Upper.CoefficientTensor

namespace OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass

theorem ofTensor_zero {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] :
    ofTensor (0 : Tensor Coeff X Y Z) = 0 := by
  change ofTensor (0 : Tensor Coeff X Y Z) = ofTensor emptyTensor
  apply ofTensor_eq
  · refine ⟨fun x => x.elim, fun y => y.elim, fun z => z.elim, ?_⟩
    funext x
    exact x.elim
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
    funext x y z
    simp [Tensor.restrict]

theorem natCast_eq_ofTensor_natTensor (n : ℕ) :
    (n : TensorClass) = ofTensor (natTensor n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, ofTensor_natTensor_zero]
    exact ofTensor_zero.symm
  | succ n ih =>
    rw [Nat.cast_succ, ih, ofTensor_natTensor_add n 1, ← ofTensor_add,
      ofTensor_natTensor_one]
    rfl

theorem rank_add_le (A B : TensorClass) : rank (A + B) ≤ rank A + rank B := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      change rank (ofRep a + ofRep b) ≤ rank (ofRep a) + rank (ofRep b)
      rw [← ofTensor_coeff a, ← ofTensor_coeff b, ofTensor_add]
      simp only [rank_ofTensor]
      exact CoefficientTensor.rank_blockSum_le _ _

theorem rank_mul_le (A B : TensorClass) : rank (A * B) ≤ rank A * rank B := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      change rank (ofRep a * ofRep b) ≤ rank (ofRep a) * rank (ofRep b)
      rw [← ofTensor_coeff a, ← ofTensor_coeff b, ofTensor_mul]
      simp only [rank_ofTensor]
      exact CoefficientTensor.rank_product_le _ _

theorem le_rank_natCast (A : TensorClass) : A ≤ (rank A : TensorClass) := by
  induction A using Quotient.inductionOn with | h a =>
    change ofRep a ≤ (rank (ofRep a) : TensorClass)
    rw [← ofTensor_coeff a, rank_ofTensor, natCast_eq_ofTensor_natTensor]
    exact ofTensor_le ((rankAtMost_iff_natTensor_restricts _ _).mp
      (CoefficientTensor.rank_spec a.coeff))

theorem one_le_of_ne_zero {A : TensorClass} (hA : A ≠ 0) : 1 ≤ A := by
  induction A using Quotient.inductionOn with | h a =>
    change ofRep a ≠ 0 at hA
    change 1 ≤ ofRep a
    have ha : a.coeff ≠ 0 := by
      intro h
      apply hA
      rw [← ofTensor_coeff a, h, ofTensor_zero]
    rw [← ofTensor_coeff a]
    have h := ofTensor_le (nonzero_restricts_natTensor_one ha)
    rw [ofTensor_natTensor_one] at h
    exact h

theorem rank_eq_zero_iff (A : TensorClass) : rank A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hle := le_rank_natCast A
    rw [h, Nat.cast_zero] at hle
    exact le_antisymm hle (zero_le A)
  · rintro rfl
    change rank (ofTensor emptyTensor) = 0
    rw [rank_ofTensor, CoefficientTensor.rank_eq_zero_iff]
    funext x
    exact x.elim

theorem mul_le_rank_mul (z x : TensorClass) : z * x ≤ (rank x : TensorClass) * z := by
  rw [mul_comm (rank x : TensorClass) z]
  exact mul_mono (le_refl z) (le_rank_natCast x)

@[simp] theorem Character.map_natCast (f : Character) (n : ℕ) : f n = n :=
  by simp

theorem Character.le_rank (f : Character) (A : TensorClass) : f A ≤ rank A := by
  have h := f.monotone' (le_rank_natCast A)
  simpa only [Character.map_natCast] using h

theorem Character.one_le (f : Character) {A : TensorClass} (hA : A ≠ 0) : 1 ≤ f A := by
  have h := f.monotone' (one_le_of_ne_zero hA)
  simpa only [Character.map_one] using h

end OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass
end
end

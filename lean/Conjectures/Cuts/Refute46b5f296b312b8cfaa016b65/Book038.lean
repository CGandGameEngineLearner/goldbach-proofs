import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book028
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book033
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book034
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book037
import Mathlib.Data.List.NodupEquivFin
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Finset
open scoped Classical

variable {F : Type} {x y : Wire} (G : Diagram F x y) (V : Type)

structure Chain where
  owner : G.V → V
  turns : G.E → ℕ
  node : G.E → ℕ → V
  start : ∀ e, node e 0 = owner (G.source e)
  finish : ∀ e, node e (turns e + 1) = owner (G.target e)

namespace Chain
variable {G V} (C : Chain G V)

abbrev Edge := Σ e, Fin (C.turns e + 1)
abbrev Turn := Σ e, Fin (C.turns e)

def before (t : C.Turn) : C.Edge := ⟨t.1, t.2.castSucc⟩
def after (t : C.Turn) : C.Edge := ⟨t.1, t.2.succ⟩
def joint (t : C.Turn) := C.node t.1 (t.2.val + 1)
def first (e : G.E) : C.Edge := ⟨e, 0⟩
def last (e : G.E) : C.Edge := ⟨e, Fin.last _⟩

def src : slots x ⊕ C.Edge → V
  | .inl i => C.owner (G.src.symm (.inl i)).1
  | .inr e => C.node e.1 e.2.val

def dst : slots y ⊕ C.Edge → V
  | .inl i => C.owner (G.dst.symm (.inl i)).1
  | .inr e => C.node e.1 (e.2.val + 1)

def left (p : slots x ⊕ G.E) := p.map id C.first
def right (p : slots y ⊕ G.E) := p.map id C.last

theorem src_left (p : slots x ⊕ G.E) : C.src (C.left p) = C.owner (G.src.symm p).1 := by
  cases p <;> first | rfl | exact C.start _

theorem dst_right (p : slots y ⊕ G.E) : C.dst (C.right p) = C.owner (G.dst.symm p).1 := by
  cases p <;> first | rfl | exact C.finish _

variable [Field F]

def factor (v : V) (a : slots x ⊕ C.Edge → Bool) (b : slots y ⊕ C.Edge → Bool) :=
  (∏ w : {w // C.owner w = v}, G.weight w (a ∘ C.left) (b ∘ C.right)) *
  (∏ t : {t // C.joint t = v}, if b (.inr (C.before t)) = a (.inr (C.after t)) then (1 : F) else 0)

theorem local_factor : Diagram.Local C.src C.dst C.factor := by
  intro v a b a' b' ha hb
  unfold factor
  refine congrArg₂ (· * ·) (prod_congr rfl fun w _ => ?_) (prod_congr rfl fun t _ => ?_)
  · exact G.local_weight _ _ _ _ _
      (fun p hp => ha _ ((C.src_left p).trans ((congrArg C.owner hp).trans w.property)))
      (fun p hp => hb _ ((C.dst_right p).trans ((congrArg C.owner hp).trans w.property)))
  · rw [hb (.inr (C.before t)) t.property, ha (.inr (C.after t)) t.property]

variable [Fintype V]
abbrev graph := Diagram.ofLocal C.src C.dst C.factor

def original : G.End → C.graph.End := Sum.map C.left C.right

theorem station_original (i : G.End) : C.graph.station (C.original i) = C.owner (G.station i) := by
  cases i <;> first | exact C.src_left _ | exact C.dst_right _

private def consistent (z : C.Edge → Bool) := ∀ t, z (C.before t) = z (C.after t)

omit [Fintype V] [Field F] in
private theorem constant (z : C.Edge → Bool) (hz : C.consistent z) (e : C.Edge) :
    z e = z (C.first e.1) := by
  obtain ⟨e, k⟩ := e
  induction k using Fin.induction with
  | zero => rfl
  | succ i hi => exact (hz ⟨e, i⟩).symm.trans hi

private def repeatBits : (G.E → Bool) ≃ {z : C.Edge → Bool // C.consistent z} where
  toFun z := ⟨fun e => z e.1, fun _ => rfl⟩
  invFun z := z.val ∘ C.first
  left_inv _ := rfl
  right_inv z := Subtype.ext (funext fun e => (C.constant z.val z.property e).symm)

private theorem product (a : Val x) (b : Val y) (z : C.Edge → Bool) :
    (∏ v, C.graph.vertex a b z v) =
      if C.consistent z then ∏ v, G.vertex a b (z ∘ C.first) v else 0 := by
  have he (v : V) : C.graph.vertex a b z v =
      C.factor v (Sum.elim (bits x a) z) (Sum.elim (bits y b) z) :=
    Diagram.vertex_ofLocal _ _ _ C.local_factor a b z v
  simp only [he, factor, prod_mul_distrib]
  change (_ * ∏ v, ∏ t : {t // C.joint t = v}, if z (C.before t) = z (C.after t) then (1 : F) else 0) = _
  rw [Fintype.prod_fiberwise C.owner (fun v => G.weight v _ _),
    Fintype.prod_fiberwise C.joint (fun t => if z (C.before t) = z (C.after t) then (1 : F) else 0)]
  by_cases h : C.consistent z
  · rw [ite_eq_left h]
    have hl : Sum.elim (bits x a) z ∘ C.left = Sum.elim (bits x a) (z ∘ C.first) := by
      funext p; cases p <;> rfl
    have hr : Sum.elim (bits y b) z ∘ C.right = Sum.elim (bits y b) (z ∘ C.first) := by
      funext p; cases p with
      | inl _ => rfl
      | inr e => exact C.constant z h (C.last e)
    simp only [show ∀ t, z (C.before t) = z (C.after t) from h, ite_true, prod_const_one, mul_one, hl, hr]
    rfl
  · rw [ite_eq_right h]
    obtain ⟨t, ht⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ t) (ite_eq_right ht), mul_zero]

theorem eval : C.graph.eval = G.eval := by
  let : DecidableEq C.Edge := Classical.typeDecidableEq _
  funext a b
  unfold Diagram.eval
  simp only [C.product]
  rw [← sum_filter]
  refine (sum_subtype (p := C.consistent) (F := inferInstance) _ mem_filter_univ (fun z => ∏ v, G.vertex a b (z ∘ C.first) v)).trans ?_
  exact (Fintype.sum_equiv C.repeatBits _ _ (fun _ => rfl)).symm

end Chain
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]

def tip (G : Diagram F x y) (e : G.E) (b : Bool) : G.End :=
  cond b (.inr (.inr e)) (.inl (.inr e))

def endpoint (G : Diagram F x y) (e : G.E) (b : Bool) := cond b (G.target e) (G.source e)

omit [Field F] in
theorem station_tip (e : G.E) (b : Bool) : G.station (tip G e b) = endpoint G e b := by cases b <;> rfl

omit [Field F] in
theorem side_tip (e : G.E) (b : Bool) : (tip G e b).isRight = b := by cases b <;> rfl

omit [Field F] in
theorem tip_inj {e e' : G.E} {b b' : Bool} (h : tip G e b = tip G e' b') : e = e' ∧ b = b' := by
  cases b <;> cases b' <;> cases h <;> exact ⟨rfl, rfl⟩

namespace Chain
variable (C : Chain G V)

def relay (t : C.Turn) (b : Bool) : ((C.graph)).End :=
  cond b (.inr (.inr (C.before t))) (.inl (.inr (C.after t)))

theorem station_relay (t : C.Turn) (b : Bool) : ((C.graph)).station (C.relay t b) = C.joint t := by
  cases b <;> rfl

theorem side_relay (t : C.Turn) (b : Bool) : (C.relay t b).isRight = b := by cases b <;> rfl

theorem side_original (e : G.End) : (C.original e).isRight = e.isRight := by cases e <;> rfl

abbrev Place := G.End ⊕ C.Turn × Bool

def use : C.Place → ((C.graph)).End := Sum.elim C.original (Function.uncurry C.relay)

def parse : ((C.graph)).End → C.Place
  | .inl (.inl i) => .inl (.inl (.inl i))
  | .inr (.inl i) => .inl (.inr (.inl i))
  | .inl (.inr ⟨e, k⟩) => Fin.cases (.inl (tip G e false)) (fun j => .inr (⟨e, j⟩, false)) k
  | .inr (.inr ⟨e, k⟩) => Fin.lastCases (.inl (tip G e true)) (fun j => .inr (⟨e, j⟩, true)) k

theorem parse_original (e : G.End) : C.parse (C.original e) = .inl e := by
  rcases e with (i|e)|(j|e) <;> first | rfl | simp [original, right, last, parse, tip]

theorem parse_relay (t : C.Turn) (b : Bool) : C.parse (C.relay t b) = .inr (t, b) := by
  cases b
  · exact Fin.cases_succ _
  · simp [relay, before, parse]

def positions : C.Place ≃ ((C.graph)).End where
  toFun := C.use
  invFun := C.parse
  left_inv
    | .inl e => C.parse_original e
    | .inr (t, b) => C.parse_relay t b
  right_inv := by
    rintro ((i|⟨e, k⟩)|(j|⟨e, k⟩))
    · rfl
    · induction k using Fin.cases with
      | zero => rfl
      | succ k =>
        change C.use (C.parse (C.relay ⟨e, k⟩ false)) = _
        rw [parse_relay]; rfl
    · rfl
    · induction k using Fin.lastCases with
      | last =>
        change C.use (C.parse (C.original (tip G e true))) = _
        rw [parse_original]; rfl
      | cast k =>
        change C.use (C.parse (C.relay ⟨e, k⟩ true)) = _
        rw [parse_relay]; rfl

theorem cases_end (e : ((C.graph)).End) :
    (∃ q, e = C.original q) ∨ (∃ t b, e = C.relay t b) := by
  obtain ⟨q | ⟨t, b⟩, rfl⟩ := C.positions.surjective e
  · exact .inl ⟨q, rfl⟩
  · exact .inr ⟨t, b, rfl⟩

def value (G : Diagram F x y) (v : G.V) (z : G.End → Bool) :=
  Transcript.sample (G.table v) (fun i => z (G.portEquiv ⟨v, i⟩))

theorem test (v : V) (z : ((C.graph)).End → Bool) :
    value (C.graph) v z = (∏ w : {w // C.owner w = v}, value G w (z ∘ C.original)) *
      if ∀ t, C.joint t = v → z (C.relay t true) = z (C.relay t false) then 1 else 0 := by
  change ((C.graph)).weight v (z ∘ Sum.inl) (z ∘ Sum.inr) = _
  rw [Diagram.weight_ofLocal _ _ _ C.local_factor]
  apply congrArg₂ (· * ·)
  · rfl
  · change (∏ t : {t // C.joint t = v}, if z (C.relay t true) = z (C.relay t false) then (1 : F) else 0) = _
    split
    · rename_i h
      exact prod_eq_one (fun t _ => ite_eq_left (h _ t.property))
    · rename_i h
      push Not at h
      obtain ⟨t, hv, ht⟩ := h
      exact prod_eq_zero (mem_univ ⟨t, hv⟩) (ite_eq_right ht)

end Chain
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  (C : Chain G V)

structure Frame where
  root : V → V
  one : Function.Injective C.owner
  fix : ∀ v, root (C.owner v) = C.owner v
  agrees : ∀ e e', G.source e = G.source e' → G.target e = G.target e' →
    C.turns e = C.turns e' ∧ C.node e = C.node e'
  simple : ∀ e i j, i ≤ C.turns e + 1 → j ≤ C.turns e + 1 → C.node e i = C.node e j → i = j
  atJoint : ∀ t, root (C.joint t) = C.owner (G.source t.1) ∨ root (C.joint t) = C.owner (G.target t.1)

namespace Frame
variable {C} (f : C.Frame)

def side (t : C.Turn) := decide (f.root (C.joint t) = C.owner (G.target t.1))

omit [Field F] [Fintype V] in
theorem side_eq (t : C.Turn) : f.root (C.joint t) = C.owner (endpoint G t.1 (f.side t)) := by
  unfold side endpoint
  by_cases h : f.root (C.joint t) = C.owner (G.target t.1)
  · simp [h]
  · simp only [decide_eq_false h, Bool.cond_false]
    exact (f.atJoint t).resolve_right h

omit [Field F] [Fintype V] in
theorem away (t : C.Turn) : f.root (C.joint t) ≠ C.joint t := by
  intro e
  have h := t.2.isLt
  rcases f.atJoint t with hp|hp
  · have := f.simple t.1 (t.2.val + 1) 0 (by omega) (by omega) (e.symm.trans (hp.trans (C.start _).symm))
    omega
  · have := f.simple t.1 (t.2.val + 1) (C.turns t.1 + 1) (by omega) le_rfl
      (e.symm.trans (hp.trans (C.finish _).symm))
    omega

omit [Field F] [Fintype V] in
include f in
theorem joints {t t' : C.Turn} (e : t.1 = t'.1) (h : C.joint t = C.joint t') : t = t' := by
  obtain ⟨i, j⟩ := t
  obtain ⟨k, l⟩ := t'
  change i = k at e
  subst k
  have eq := f.simple i (j.val + 1) (l.val + 1) (by omega) (by omega) h
  rw [show j = l by apply Fin.ext; omega]

def fromTurn (t : C.Turn) := tip G t.1 (f.side t)

def ref (p : C.graph.End) := (C.parse p).elim id (fun t => f.fromTurn t.1)

theorem orig (p : G.End) : f.ref (C.original p) = p := by rw [ref, parse_original]; rfl

theorem pass (t : C.Turn) (b : Bool) : f.ref (C.relay t b) = f.fromTurn t := by
  rw [ref, parse_relay]; rfl

theorem anchor (p : C.graph.End) : f.root (C.graph.station p) = C.owner (G.station (f.ref p)) := by
  rcases C.cases_end p with ⟨q, rfl⟩|⟨t, b, rfl⟩
  · rw [orig, station_original, f.fix]
  · rw [pass, station_relay, fromTurn, station_tip]; exact f.side_eq t

theorem unique {p q : C.graph.End} (hv : C.graph.station p = C.graph.station q)
    (hd : p.isRight = q.isRight) (hr : f.ref p = f.ref q) : p = q := by
  rcases C.cases_end p with ⟨p, rfl⟩|⟨t, b, rfl⟩ <;> rcases C.cases_end q with ⟨q, rfl⟩|⟨t', b', rfl⟩
  · rw [orig, orig] at hr
    rw [hr]
  · rw [station_original, station_relay] at hv
    exact (f.away t' (hv ▸ f.fix _)).elim
  · rw [station_relay, station_original] at hv
    exact (f.away t (hv.symm ▸ f.fix _)).elim
  · rw [station_relay, station_relay] at hv
    rw [side_relay, side_relay] at hd
    rw [pass, pass] at hr
    rw [f.joints (tip_inj hr).1 hv, hd]

end Frame
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame)

def point (i : C.Edge) (b : Bool) := cond b (i.2.val + 1) i.2.val

omit [Field F] [Fintype V] in
theorem point_le (i : C.Edge) (b : Bool) : point i b ≤ C.turns i.1 + 1 := by
  cases b <;> first | exact i.2.isLt.le | exact i.2.isLt

theorem endpoint_node (i : C.Edge) (b : Bool) : endpoint (C.graph) i b = C.node i.1 (point i b) := by
  cases b <;> rfl

def leg (i : C.Edge) (b : Bool) := decide (f.root (C.node i.1 (point i b)) = C.owner (G.target i.1))

omit [Field F] [Fintype V] in
include f in
theorem separate (e : G.E) : C.owner (G.source e) ≠ C.owner (G.target e) := by
  intro h
  have := f.simple e 0 (C.turns e + 1) (by omega) le_rfl ((C.start _).trans (h.trans (C.finish _).symm))
  omega

theorem ref_tip (i : C.Edge) (b : Bool) : f.ref (tip (C.graph) i b) = tip G i.1 (f.leg i b) := by
  obtain ⟨e, k⟩ := i
  cases b
  · induction k using Fin.cases with
    | zero =>
      change f.ref (C.original (tip G e false)) = tip G e (decide (f.root (C.node e 0) = C.owner (G.target e)))
      rw [orig, C.start, f.fix, decide_eq_false (f.separate e)]
    | succ k => exact f.pass ⟨e, k⟩ false
  · induction k using Fin.lastCases with
    | last =>
      change f.ref (C.original (tip G e true)) =
        tip G e (decide (f.root (C.node e (C.turns e + 1)) = C.owner (G.target e)))
      simp only [orig, C.finish, f.fix, decide_true]
    | cast k => exact f.pass ⟨e, k⟩ true

variable {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)

def old (z : ((C.graph)).End) := p.toSeating.ends (f.ref z)

theorem old_tip (i : C.Edge) (b : Bool) : f.old p (tip (C.graph) i b) = p.wirePin i.1 (f.leg i b) := by
  unfold old
  rw [ref_tip]; rfl

theorem old_here {q q' : ((C.graph)).End} (h : ((C.graph)).station q = ((C.graph)).station q') :
    (f.old p q).1.1 = (f.old p q').1.1 := by
  have hv (e : G.End) : (p.toSeating.ends e).1.1 = p.vertex (G.station e) := by
    obtain ⟨⟨u, i⟩, rfl⟩ := G.portEquiv.surjective e
    rw [Scheme.Seating.ends_at, G.station_port]; rfl
  have e := f.one ((f.anchor q).symm.trans ((congrArg f.root h).trans (f.anchor q')))
  rw [old, old, hv, hv, e]

theorem parallel {e e' : G.E} {t t' : Bool} (hd : p.Directed)
    (h : (p.wirePin e t).1 = (p.wirePin e' t').1) :
    G.source e = G.source e' ∧ G.target e = G.target e' ∧
      ∀ b, (p.wirePin e b).1 = (p.wirePin e' b).1 := by
  have he : t = t' := (p.wirePin_dir hd _ _).symm.trans ((congrArg (S.direction r) h).trans (p.wirePin_dir hd _ _))
  subst t'
  have ht : (p.wirePin e (!t)).1 = (p.wirePin e' (!t)).1 :=
    Option.some.inj ((p.wirePin_peer _ _).symm.trans ((congrArg (S.peer r) h).trans (p.wirePin_peer _ _)))
  have pair (b : Bool) : (p.wirePin e b).1 = (p.wirePin e' b).1 := by cases t <;> cases b <;> assumption
  have eq (b : Bool) := p.vertex.injective ((p.wirePin_at _ _).symm.trans
    ((congrArg Prod.fst (pair b)).trans (p.wirePin_at _ _)))
  exact ⟨eq false, eq true, pair⟩

theorem align {i j : C.Edge} (hu : G.source i.1 = G.source j.1) (hv : G.target i.1 = G.target j.1)
    (hk : i.2.val = j.2.val) (b : Bool) :
    endpoint (C.graph) i b = endpoint (C.graph) j b ∧ f.leg i b = f.leg j b := by
  have hp : point i b = point j b := by unfold point; rw [hk]
  have he : C.node i.1 (point i b) = C.node j.1 (point j b) := by rw [(f.agrees _ _ hu hv).2, hp]
  rw [endpoint_node, endpoint_node]
  exact ⟨he, by simp only [leg, he, hv]⟩

theorem other {i j : C.Edge} (b : Bool) (hd : p.Directed)
    (hv : endpoint (C.graph) i b = endpoint (C.graph) j b)
    (hs : (f.old p (tip (C.graph) i b)).1 = (f.old p (tip (C.graph) j b)).1) :
    endpoint (C.graph) i (!b) = endpoint (C.graph) j (!b) ∧
      (f.old p (tip (C.graph) i (!b))).1 = (f.old p (tip (C.graph) j (!b))).1 := by
  rw [old_tip, old_tip] at hs
  obtain ⟨hc, ht, hp⟩ := parallel p hd hs
  obtain ⟨hn, he⟩ := f.agrees _ _ hc ht
  rw [endpoint_node, endpoint_node, he] at hv
  have hh := f.simple j.1 _ _ ((point_le i b).trans_eq (congrArg (·+1) hn)) (point_le j b) hv
  have hi : i.2.val = j.2.val := by cases b <;> simpa [point] using hh
  obtain ⟨hz, hl⟩ := f.align hc ht hi (!b)
  rw [old_tip, old_tip, hl]
  exact ⟨hz, hp _⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain.Frame
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain.Frame
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame) {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)

def pair (e : ℕ) : Bool × B e ≃ B (1 + e) := Fintype.equivOfCardEq (by simp [pow_add])

def lane (q : ((C.graph)).End) := pair S.e (q.isRight, (f.old p q).1.2)

def mark (q : ((C.graph)).End) := (((C.graph)).station q, f.lane p q)

def offset (q : ((C.graph)).End) := (f.old p q).2.val

theorem equal_mark {q q' : ((C.graph)).End} (h : f.mark p q = f.mark p q') :
    ((C.graph)).station q = ((C.graph)).station q' ∧ q.isRight = q'.isRight ∧ (f.old p q).1 = (f.old p q').1 := by
  obtain ⟨hv, he⟩ := Prod.mk.inj h
  obtain ⟨hs, ht⟩ := Prod.mk.inj ((pair _).injective he)
  exact ⟨hv, hs, Prod.ext (f.old_here p hv) ht⟩

theorem mark_inj {q q' : ((C.graph)).End} (h : f.mark p q = f.mark p q')
    (hn : f.offset p q = f.offset p q') : q = q' := by
  obtain ⟨hv, hd, hs⟩ := f.equal_mark p h
  exact f.unique hv hd (p.toSeating.ends.injective (Sigma.ext hs ((Fin.heq_ext_iff (congrArg (S.width r) hs)).mpr hn)))

private theorem parallel_bit (hd : p.Directed) (e : G.E) (b : Bool)
    (a : Fin (S.width r (p.wirePin e b).1)) :
    ∃ k, (p.wirePin k b).1 = (p.wirePin e b).1 ∧ (p.wirePin k b).2.val = a.val := by
  obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨(p.wirePin e b).1, a⟩
  have hv : (p.toSeating.ends q).1 = (p.wirePin e b).1 := by rw [hq]
  have dir : q.isRight = b := (hd q).symm.trans ((congrArg (S.direction r) hv).trans (p.wirePin_dir hd e b))
  have inside : S.peer r (p.toSeating.ends q).1 ≠ none := by rw [hv, p.wirePin_peer]; simp
  have hw := congrArg (fun t => t.2.val) hq
  rcases q with (i|k)|(i|k)
  · exact (inside (p.input i)).elim
  · subst b; exact ⟨k, hv, hw⟩
  · exact (inside (p.output i)).elim
  · subst b; exact ⟨k, hv, hw⟩

theorem covers (hd : p.Directed) (q : ((C.graph)).End) (k : ℕ) (hk : k < S.width r (f.old p q).1) :
    ∃ z, f.mark p z = f.mark p q ∧ f.offset p z = k := by
  rcases C.cases_end q with ⟨e, rfl⟩|⟨t, b, rfl⟩
  · rw [old, orig] at hk
    obtain ⟨j, hj⟩ := p.toSeating.ends.surjective ⟨(p.toSeating.ends e).1, ⟨k, hk⟩⟩
    have hs : (p.toSeating.ends j).1 = (p.toSeating.ends e).1 := by rw [hj]
    have hv : G.station j = G.station e := by
      obtain ⟨⟨a, i⟩, rfl⟩ := G.portEquiv.surjective j
      obtain ⟨⟨b, l⟩, rfl⟩ := G.portEquiv.surjective e
      rw [G.station_port, G.station_port]
      rw [Scheme.Seating.ends_at, Scheme.Seating.ends_at] at hs
      exact p.vertex.injective (congrArg Prod.fst hs)
    have hb : j.isRight = e.isRight := (hd j).symm.trans ((congrArg (S.direction r) hs).trans (hd e))
    refine ⟨C.original j, ?_, ?_⟩
    · simp only [mark, lane, station_original, hv, C.side_original j, C.side_original e, hb, old, orig, hs]
    · rw [offset, old, orig, hj]
  · rw [old, pass] at hk
    obtain ⟨e, hs, hk⟩ := parallel_bit p hd t.1 (f.side t) ⟨k, hk⟩
    obtain ⟨hc, ht, hp⟩ := parallel p hd hs
    obtain ⟨hn, he⟩ := f.agrees e t.1 hc ht
    let u : C.Turn := ⟨e, t.2.cast hn.symm⟩
    have hv : C.joint u = C.joint t := congrFun he (t.2.val + 1)
    have hb : f.side u = f.side t := by unfold side; rw [hv, show G.target u.1 = _ from ht]
    have hu : f.old p (C.relay u b) = p.wirePin e (f.side t) := by rw [old, pass, fromTurn, hb]; rfl
    have hq : f.old p (C.relay t b) = p.wirePin t.1 (f.side t) := by rw [old, pass]; rfl
    refine ⟨C.relay u b, ?_, ?_⟩
    · simp only [mark, lane, station_relay, hv, C.side_relay u b, C.side_relay t b, hu, hq, hs]
    · rw [offset, hu]; exact hk

def opposite (G : Diagram F x y) : G.End → Option G.End
  | .inl (.inr e) => some (tip G e true)
  | .inr (.inr e) => some (tip G e false)
  | _ => none

omit [Field F] in
theorem opposite_tip (e : G.E) (b : Bool) : opposite G (tip G e b) = some (tip G e (!b)) := by cases b <;> rfl

theorem old_boundary (i : slots x ⊕ slots y) :
    f.old p (boundaryEnd (C.graph) i) = p.toSeating.ends (boundaryEnd G i) := by
  have hi : boundaryEnd (C.graph) i = C.original (boundaryEnd G i) := by cases i <;> rfl
  rw [hi, old, orig]

omit [Field F] in
theorem either (j : G.End) : (∃ i, j = boundaryEnd G i) ∨ (∃ e b, j = tip G e b) := by
  rcases j with (i|e)|(i|e)
  · exact .inl ⟨.inl i, rfl⟩
  · exact .inr ⟨e, false, rfl⟩
  · exact .inl ⟨.inr i, rfl⟩
  · exact .inr ⟨e, true, rfl⟩

theorem contacts (hd : p.Directed) {q q' : ((C.graph)).End} (h : f.mark p q = f.mark p q') :
    (opposite (C.graph) q).map (f.mark p) = (opposite (C.graph) q').map (f.mark p) := by
  obtain ⟨hv, hb, hs⟩ := f.equal_mark p h
  have ne (i : slots x ⊕ slots y) (e : C.Edge) (b : Bool) :
      (f.old p (boundaryEnd (C.graph) i)).1 ≠ (f.old p (tip (C.graph) e b)).1 := by
    rw [old_boundary, old_tip]
    intro he
    have hh := (p.no_peer _).mpr ⟨i, rfl⟩
    rw [he, p.wirePin_peer] at hh
    cases hh
  rcases either q with ⟨i, rfl⟩ | ⟨e, b, rfl⟩ <;> rcases either q' with ⟨j, rfl⟩ | ⟨d, c, rfl⟩
  · cases i <;> cases j <;> rfl
  · exact (ne _ _ _ hs).elim
  · exact (ne _ _ _ hs.symm).elim
  · rw [side_tip, side_tip] at hb
    subst c
    rw [station_tip, station_tip] at hv
    obtain ⟨hx, hy⟩ := f.other p b hd hv hs
    simp only [opposite_tip, Option.map_some, mark, lane, station_tip, side_tip e (!b), side_tip d (!b), hx, hy]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain.Frame
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Finset
open scoped Classical

variable {F X : Type} [Field F] [Fintype X] {a b : Wire}
    {G : Diagram F a b} {f : G.V → X}

def Separated (G : Diagram F a b) (f : G.V → X) :=
  ∀ i, f (G.source i) ≠ f (G.target i)

namespace Separated
variable (h : G.Separated f)

abbrev edges : G.E ≃ G.Between f where
  toFun i := ⟨i, h i⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

abbrev ends : G.End ≃ (G.coarsen f).End :=
  ((Equiv.refl _).sumCongr h.edges).sumCongr ((Equiv.refl _).sumCongr h.edges)

theorem station (t : G.End) : (G.coarsen f).station (h.ends t) = f (G.station t) := by
  rcases t with (_|_)|(_|_) <;> rfl

omit [Field F] [Fintype X] in
private theorem lift {Y : Type} (t : Y ⊕ G.Between f → Bool) (w : (G.partition f).Inside) :
    (G.partition f).lift t w = t ∘ Sum.map id h.edges := by
  funext i
  rcases i with i|i
  · rfl
  have he : (G.partition f).edges.symm i = .inl (h.edges i) :=
    (G.partition f).edges.symm_apply_eq.mpr rfl
  change Sum.elim (t ∘ .inr) _ ((G.partition f).edges.symm i) = _
  rw [he]
  rfl

theorem weight (q : X) (w : (G.coarsen f).End → Bool) :
    (G.coarsen f).weight q (w ∘ .inl) (w ∘ .inr) =
      ∏ v : {v // f v = q}, G.weight v (w ∘ h.ends ∘ .inl) (w ∘ h.ends ∘ .inr) := by
  let _ : IsEmpty ((G.partition f).hidden q) := ⟨fun i => h i.val.val i.val.property⟩
  rw [Clustering.weight_collapse, Fintype.sum_unique]
  simp only [h.lift]
  rfl

include h in
theorem zero (v : G.V) (hv : (G.coarsen f).arity (f v) = 0) : G.arity v = 0 := by
  by_contra! hn
  have hdeg : 0 < Fintype.card {q : G.End // G.station q = v} := by rw [G.degree v]; omega
  obtain ⟨q, hq⟩ := Classical.choice (Fintype.card_pos_iff.mp hdeg)
  have hc : 0 < Fintype.card {z // (G.coarsen f).station z = f v} :=
    Fintype.card_pos_iff.mpr ⟨⟨h.ends q, by rw [h.station, hq]⟩⟩
  rw [(G.coarsen f).degree (f v), hv] at hc
  exact lt_irrefl _ hc

include h in
theorem prune_eval (neutral : ∀ v, G.arity v = 0 → ∀ t, Transcript.sample (G.table v) t = 1) :
    (G.coarsen f).prune.eval = G.eval := by
  let K := G.coarsen f
  have hz (q : X) (hq : ¬ 0 < K.arity q) (u : Val a) (v : Val b) (z : K.E → Bool) :
      K.vertex u v z q = 1 := by
    let w : K.End → Bool := Sum.elim (Sum.elim (bits a u) z) (Sum.elim (bits b v) z)
    change (G.coarsen f).weight q (w ∘ .inl) (w ∘ .inr) = 1
    rw [h.weight]
    refine prod_eq_one fun i _ => ?_
    have he : G.arity i = 0 := h.zero i (i.2.symm ▸ Nat.eq_zero_of_not_pos hq)
    exact neutral i he (fun j => w (h.ends (G.portEquiv ⟨i.val, j⟩)))
  refine Eq.trans ?_ (G.eval_coarsen f)
  funext u v
  change K.prune.eval u v = K.eval u v
  unfold eval
  apply sum_congr rfl
  intro z _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => 0 < K.arity v) (K.vertex u v z)]
  rw [show (∏ q : {q // ¬0 < K.arity q}, K.vertex u v z q) = 1 from
    prod_eq_one fun q _ => hz _ q.2 _ _ _, mul_one]
  rfl

end Separated
end OAI.LinearAlgebra.MatrixExponent.Diagram
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Cells
open Finset Packing
open scoped Classical

variable {D T : ℕ} {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]

private theorem per_cell (l : U → ℝ) (hD : 0 < D) (hl : ∀ u, 0 ≤ l u)
    (hm : ∑ u, l u ≤ (D : ℝ) * T) :
    ∃ b : U → Fin D, ∑ i, (push b l i) ^ 2 ≤ (∑ u, (l u) ^ 2) + 2 * T*∑ u, l u := by
  obtain ⟨b, hb⟩ := bins (fun _ : U => ()) l D T hD hl (by simpa [push] using hm)
  refine ⟨b, ?_⟩
  have eq (i : Fin D) : push (fun x => ((), b x)) l ((), i) = push b l i := by
    apply sum_congr rfl
    intro j _
    by_cases h : b j = i <;> simp [h]
  rw [Fintype.sum_prod_type] at hb
  simpa only [Fintype.sum_unique, eq] using hb

def chooseBin (D T : ℕ) (hD : 0 < D) (l : U → ℝ) : U → Fin D :=
  if h : (∀ u, 0 ≤ l u) ∧ (∑ u, l u) ≤ (D : ℝ) * T
  then (per_cell l hD h.1 h.2).choose else fun _ => ⟨0, hD⟩

omit [Fintype Y] in
private theorem push_column (b : X → U → Y) (l : X × U → ℝ) (x : X) (i : Y) :
    push (fun p : X × U => (p.1, b p.1 p.2)) l (x, i) = push (b x) (fun u => l (x, u)) i := by
  unfold push
  rw [Fintype.sum_prod_type, sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · simp

private theorem squares (f : X → Y) (l : X → ℝ) (hf : Function.Injective f) :
    (∑ y, (push f l y) ^ 2) = ∑ x, (l x) ^ 2 := by
  rw [← sum_push f (fun x => (l x) ^ 2)]
  apply sum_congr rfl
  intro y _
  by_cases h : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := h
    simp [push, hf.eq_iff]
  · have hn : ∀ x, f x ≠ y := fun x he => h ⟨x, he⟩
    simp [push, hn]

variable {F : Type} {x y : Wire} {h a g : ℕ} {L θ : ℝ} {P : Board F x y h}
    (C : Cells P a g D T L) (row : P.diagram.V → U)

def column (c : C.A) (u : U) := push (fun i => (C.cell i, row i)) P.charge (c, u)
def bin (hD : 0 < D) (v : P.diagram.V) := chooseBin D T hD (C.column row (C.cell v)) (row v)

theorem bin_sq (hD : 0 < D) (hr : Function.Injective (fun i => (C.cell i, row i)))
    (h₁ : ∑ v, P.charge v ≤ L) (h₂ : ∑ v, P.charge v ^ 2 ≤ L * T) :
    ∑ z, (push (C.pack (C.bin row hD)) P.charge z) ^ 2 ≤ 3 * L * T := by
  let f := fun v => (C.cell v, row v)
  let l := push f P.charge
  let b := fun c => chooseBin D T hD (C.column row c)
  have hb (c : C.A) : ∑ i, (push (b c) (C.column row c) i) ^ 2 ≤
      (∑ u, (l (c, u)) ^ 2) + 2 * T*∑ u, l (c, u) := by
    have hp u := push_nonneg f P.charge P.charge_nonneg (c, u)
    have hm : (∑ u, l (c, u)) ≤ (D : ℝ) * T := by
      rw [← push_fst, show l = push f P.charge from rfl, push_comp]
      exact C.mass c
    have h : (∀ u, 0 ≤ C.column row c u) ∧ (∑ u, C.column row c u) ≤ (D : ℝ) * T := ⟨hp, hm⟩
    simp only [b, chooseBin, dite_eq_left h]
    exact (per_cell _ hD h.1 h.2).choose_spec
  let merge := fun p : C.A × U => (p.1, b p.1 p.2)
  change (∑ z, (push (merge ∘ f) P.charge z) ^ 2) ≤ _
  simp only [← push_comp, Fintype.sum_prod_type, merge, push_column]
  refine (sum_le_sum (fun c _ => hb c)).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  rw [← Fintype.sum_prod_type (fun p => (l p) ^ 2), ← Fintype.sum_prod_type l]
  unfold l
  rw [squares f P.charge hr, sum_push]
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) T)]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Cells
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)

abbrev LocalLoop (v : G.V) := {e : G.E // G.source e = v ∧ G.target e = v}

variable [Field F]

def embedEnd : G.removeLoops.End ↪ G.End :=
  let c : G.removeLoops.E ↪ G.E := ⟨Subtype.val, Subtype.val_injective⟩
  ((Function.Embedding.refl (slots a)).sumMap c).sumMap ((Function.Embedding.refl (slots b)).sumMap c)

theorem station_embedEnd (p : G.removeLoops.End) :
    G.station (G.embedEnd p) = G.removeLoops.station p := by
  rcases p with (p|p)|(p|p) <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Transcript Finset

abbrev View := List Bool × List (List Bool)
abbrev Recipe (F : Type) := View → View → F

structure Panel where
  ext : ℕ
  count : ℕ
  width : Fin count → ℕ

namespace Panel
variable (P : Panel)

def size := ∑ i, P.width i
abbrev Inner := Σ i, Fin (P.width i)
abbrev Port := Fin P.ext ⊕ P.Inner

def wire := Wire.pair (word P.ext) (word P.size)

theorem wd_wire : wd P.wire = P.ext + P.size := by simp [wire, wd, wd_word]

private def bitOrder (n : ℕ) := (positions (word n)).trans (finCongr (wd_word n))

private def serial : Fin P.size ≃ P.Inner :=
  (Fintype.orderIsoFinOfCardEq (Lex P.Inner) (by simp [size, Inner])).toEquiv.trans ofLex

def port : slots P.wire ≃ P.Port :=
  (bitOrder P.ext).sumCongr ((bitOrder P.size).trans P.serial)

def number (i : P.Port) := ((positions P.wire) (P.port.symm i)).val

def block : P.Port → ℕ := Sum.elim (fun _ => 0) (fun i => i.1.val + 1)

theorem block_le (i : P.Port) : P.block i ≤ P.count := by
  cases i with
  | inl _ => exact Nat.zero_le _
  | inr i => exact i.1.isLt

private theorem bitOrder_val (n : ℕ) (i : Fin n) :
    ((positions (word n)) ((bitOrder n).symm i)).val = i.val := by
  simp [bitOrder]

theorem number_ext (i : Fin P.ext) : P.number (.inl i) = i.val := by
  change ((positions (word P.ext)) ((bitOrder P.ext).symm i)).val = _
  exact bitOrder_val _ _

theorem number_inner (i : P.Inner) :
    P.number (.inr i) = P.ext + Processor.start P.width i.1 + i.2.val := by
  change wd (word P.ext) + ((positions (word P.size)) ((bitOrder P.size).symm (P.serial.symm i))).val = _
  rw [wd_word, bitOrder_val, Nat.add_assoc]
  congr 1
  exact Processor.serial_rank _ _ (toLex i)

theorem monotone (i j : P.Port) (h : P.number i ≤ P.number j) : P.block i ≤ P.block j := by
  cases i with
  | inl _ => exact Nat.zero_le _
  | inr i =>
    rw [number_inner] at h
    cases j with
    | inl j => rw [number_ext] at h; have := j.isLt; omega
    | inr j =>
      rw [number_inner] at h
      change i.1.val + 1 ≤ j.1.val + 1
      by_contra! he
      have hj : j.1 < i.1 := Fin.lt_def.mpr (by omega)
      have hh := Processor.start_left P.width _ _ hj
      have := j.2.isLt
      omega

def view (x : Val P.wire) : View :=
  (List.ofFn fun i => bits P.wire x (P.port.symm (.inl i)),
    List.ofFn fun j : Fin P.count => List.ofFn fun i => bits P.wire x (P.port.symm (.inr ⟨j, i⟩)))

def table {F : Type} (Q : Panel) (f : Recipe F) : Table F :=
  ⟨P.wire, Q.wire, fun x y => f (P.view x) (Q.view y)⟩

end Panel
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Transcript Finset Classical

variable {X V E : Type} {f : X → V}

structure Enum (f : X → V) where
  count : V → ℕ
  elem : ∀ v, Fin (count v) ≃ {x // f x = v}

namespace Enum
def any [Fintype X] (f : X → V) : Enum f :=
  ⟨fun v => Fintype.card {x // f x = v}, fun _ => (Fintype.equivFin _).symm⟩

variable (B : Enum f)

def full : (Σ v, Fin (B.count v)) ≃ X :=
  (Equiv.sigmaCongrRight B.elem).trans (Equiv.sigmaFiberEquiv f)

abbrev get (v : V) (i : Fin (B.count v)) := B.full ⟨v, i⟩

def index (x : X) := (B.elem (f x)).symm ⟨x, rfl⟩

theorem owner (v : V) (i : Fin (B.count v)) : f (B.get v i) = v := (B.elem v i).property

@[simp] theorem get_index (x : X) : B.get (f x) (B.index x) = x :=
  congrArg Subtype.val ((B.elem (f x)).apply_symm_apply ⟨x, rfl⟩)

theorem count_eq [Fintype X] (v : V) : B.count v = Fintype.card {x // f x = v} :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr (B.elem v))

end Enum

structure Side (f : X → V) (g : E → V) where
  ext : Enum f
  inner : Enum g

namespace Side

variable {g : E → V} (S : Side f g) (w : E → ℕ)

abbrev panel (v : V) : Panel :=
  ⟨S.ext.count v, S.inner.count v, fun j => w (S.inner.get v j)⟩

abbrev Bit := Σ e, Fin (w e)

def ports : (Σ v, slots (S.panel w v).wire) ≃ X ⊕ Bit w :=
  (Equiv.sigmaCongrRight fun v => (S.panel w v).port).trans <|
    (Equiv.sigmaSumDistrib _ _).trans <|
      S.ext.full.sumCongr ((Equiv.sigmaAssoc fun v j => Fin (w (S.inner.get v j))).symm.trans
        (Equiv.sigmaCongrLeft (β := fun e => Fin (w e)) S.inner.full))

theorem ports_ext (v : V) (i : Fin (S.ext.count v)) :
    S.ports w ⟨v, (S.panel w v).port.symm (.inl i)⟩ = .inl (S.ext.get v i) := by
  simp [ports, Enum.get, Equiv.sigmaAssoc]

theorem ports_inner (v : V) (i : Fin (S.inner.count v)) (k : Fin (w (S.inner.get v i))) :
    S.ports w ⟨v, (S.panel w v).port.symm (.inr ⟨i, k⟩)⟩ = .inr ⟨S.inner.get v i, k⟩ := by
  simp [ports, Enum.get, Equiv.sigmaAssoc]

theorem owner (i : X ⊕ Bit w) :
    ((S.ports w).symm i).1 = Sum.elim f (fun e => g e.1) i := by
  obtain ⟨⟨v, k⟩, rfl⟩ := (S.ports w).surjective i
  rw [Equiv.symm_apply_apply]
  obtain ⟨j|⟨j, l⟩, rfl⟩ := (S.panel w v).port.symm.surjective k
  · rw [S.ports_ext w v j]; exact (S.ext.owner _ _).symm
  · rw [S.ports_inner w v j l]; exact (S.inner.owner _ _).symm

def peer (i : Bit w) : V × ℕ :=
  let s := (S.ports w).symm (.inr i)
  (s.1, (positions (S.panel w s.1).wire s.2).val)

theorem peer_offset (e : E) : ∃ n : ℕ, ∀ k, S.peer w ⟨e, k⟩ = (g e, n + k.val) := by
  obtain ⟨⟨v, i⟩, rfl⟩ := S.inner.full.surjective e
  refine ⟨S.ext.count v + Processor.start (S.panel w v).width i, fun k => ?_⟩
  change S.peer w ⟨S.inner.get v i, k⟩ = (g (S.inner.get v i), _)
  unfold peer
  rw [← ports_inner, Equiv.symm_apply_apply, S.inner.owner]
  exact congrArg (fun n => (v, n)) ((S.panel w v).number_inner ⟨i, k⟩)

def view (v : V) (x : X → Bool) (y : Bit w → Bool) : View :=
  (List.ofFn (fun i => x (S.ext.get v i)),
    List.ofFn (fun i => List.ofFn (fun k => y ⟨S.inner.get v i, k⟩)))

theorem read (v : V) (x : X → Bool) (z : Bit w → Bool) :
    (S.panel w v).view ((bits (S.panel w v).wire).symm (fun i => Sum.elim x z (S.ports w ⟨v, i⟩))) =
      S.view w v x z := by
  simp only [Panel.view, Equiv.apply_symm_apply, view]
  refine Prod.ext (congrArg List.ofFn (funext fun i => ?_))
    (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_)))
  · rw [S.ports_ext w v i]; rfl
  · rw [S.ports_inner w v i j]; rfl

theorem wd_panel [Fintype X] [Fintype E] (v : V) :
    wd (S.panel w v).wire = Fintype.card {x // f x = v} + ∑ e, if g e = v then w e else 0 := by
  rw [Panel.wd_wire]
  change S.ext.count v + (∑ i, w (S.inner.get v i)) = _
  rw [S.ext.count_eq, ← sum_filter, sum_subtype _ (by simp : ∀ e, e ∈ univ.filter (fun e => g e = v) ↔ g e = v) w]
  exact congrArg _ ((S.inner.elem v).sum_comp (fun j => w j.val))

end Side
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Restore Restore.Chain.Frame
open scoped Classical

abbrev BundleReader (F : Type) (a e : ℕ) :=
  B a → (B e → ℕ) → (B e → Bool) → (B e → ℕ → Bool) → F

variable {F : Type} {x y : Wire} (G : Diagram F x y) {a e : ℕ} (read : BundleReader F a e)

structure BundleOrder where
  label : G.V → B a
  width : G.V × B e → ℕ
  dir : G.V × B e → Bool
  place : G.End ≃ Σ j, Fin (width j)
  station : ∀ i, (place i).1.1 = G.station i
  direction : ∀ i, dir (place i).1 = i.isRight
  paired : ∀ i j, (place i).1 = (place j).1 →
    (opposite G i).map (fun t => (place t).1) = (opposite G j).map (fun t => (place t).1)
  aligned : ∀ i, (place (tip G i false)).2.val = (place (tip G i true)).2.val
  sample : ∀ v z, read (label v) (fun j => width (v, j)) (fun j => dir (v, j)) z =
    Transcript.sample (G.table v) (fun i =>
      let t := place (G.portEquiv ⟨v, i⟩)
      z t.1.2 t.2.val)

namespace BundleOrder
variable {G read} (o : BundleOrder G read)

def lane (i : G.End) := (o.place i).1.2
def offset (i : G.End) := (o.place i).2.val

theorem position (i : G.End) : (o.place i).1 = (G.station i, o.lane i) := Prod.ext (o.station i) rfl

theorem fills {s : G.V × B e} {n : ℕ} (hn : n < o.width s) :
    ∃ i, (o.place i).1 = s ∧ o.offset i = n := by
  obtain ⟨i, hi⟩ := o.place.surjective ⟨s, ⟨n, hn⟩⟩
  exact ⟨i, by rw [hi], by rw [offset, hi]⟩

theorem size (v : G.V) (s : B e) : o.width (v, s) ≤ G.arity v := by
  let take (t : Fin (o.width (v, s))) : {i // G.station i = v} :=
    ⟨o.place.symm ⟨(v, s), t⟩, by rw [← o.station, Equiv.apply_symm_apply]⟩
  have inj : Function.Injective take := fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (o.place.symm.injective (congrArg Subtype.val h))).2
  simpa only [Fintype.card_fin, G.degree] using Fintype.card_le_of_injective take inj

def peer (s : G.V × B e) :=
  if h : 0 < o.width s then
    (opposite G (o.place.symm ⟨s, ⟨0, h⟩⟩)).map (fun t => (o.place t).1)
  else none

theorem peer_at (i : G.End) :
    o.peer (o.place i).1 = (opposite G i).map (fun t => (o.place t).1) := by
  rw [peer, dite_eq_left (o.place i).2.pos]
  exact o.paired _ _ (by rw [Equiv.apply_symm_apply])

theorem peer_edge (i : G.E) (b : Bool) :
    o.peer (o.place (tip G i b)).1 = some (o.place (tip G i (!b))).1 := by
  rw [peer_at, opposite_tip]; rfl

theorem width_le {s t : G.V × B e} (h : o.peer s = some t) : o.width s ≤ o.width t := by
  by_contra! hn
  obtain ⟨i, hs, hi⟩ := o.fills hn
  rw [← hs, peer_at] at h
  rcases either i with ⟨j, rfl⟩|⟨j, b, rfl⟩
  · cases j <;> cases h
  rw [opposite_tip, Option.map_some, Option.some.injEq] at h
  have hh : o.offset (tip G j b) = o.offset (tip G j (!b)) := by
    cases b <;> first | exact o.aligned _ | exact (o.aligned _).symm
  have ht := (o.place (tip G j (!b))).2.isLt
  exact (Nat.lt_irrefl _ ((hi.symm.trans hh).trans_lt (ht.trans_eq (congrArg o.width h))))

theorem peer_source {s t : G.V × B e} (h : o.peer s = some t) :
    ∃ i b, (o.place (tip G i b)).1 = s ∧ (o.place (tip G i (!b))).1 = t := by
  have hw : 0 < o.width s := by by_contra he; simp [peer, he] at h
  obtain ⟨i, rfl, _⟩ := o.fills hw
  rcases either i with ⟨j, rfl⟩|⟨j, b, rfl⟩
  · rw [peer_at] at h
    cases j <;> cases h
  exact ⟨j, b, rfl, Option.some.inj ((o.peer_edge j b).symm.trans h)⟩

end BundleOrder
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
open Coloring Restore Restore.Chain.Frame
open scoped Classical
variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)

def turn (v : G.V) (j : B e) : Option (B e) :=
  (o.peer (v, j)).bind fun t => if t.1 = v then some t.2 else none

theorem turn_tip (i : G.E) (b : Bool) :
    o.turn (G.station (tip G i b)) (o.lane (tip G i b)) =
      if G.source i = G.target i then some (o.lane (tip G i (!b))) else none := by
  rw [turn, ← o.position, o.peer_edge, Option.bind_some, o.position]
  cases b <;> simp [station_tip, endpoint, eq_comm]

theorem turn_outer (i : slots x ⊕ slots y) :
    o.turn (G.station (boundaryEnd G i)) (o.lane (boundaryEnd G i)) = none := by
  rw [turn, ← o.position, o.peer_at]
  cases i <;> rfl

theorem loop_tip {v : G.V} (i : G.LocalLoop v) (b : Bool) :
    G.station (tip G i.val b) = v := by
  rw [station_tip, endpoint, i.property.1, i.property.2]
  cases b <;> rfl

theorem loop_turn {v : G.V} (i : G.LocalLoop v) (b : Bool) :
    o.turn v (o.lane (tip G i.val b)) = some (o.lane (tip G i.val (!b))) := by
  simpa only [loop_tip, i.property.1, i.property.2, ite_true] using o.turn_tip i.val b

theorem loop_side {v : G.V} (i : G.LocalLoop v) (b : Bool) :
    o.dir (v, o.lane (tip G i.val b)) = b := by
  simpa only [o.position, loop_tip, side_tip] using o.direction (tip G i.val b)

theorem retain [Field F] (i : G.End) : o.turn (G.station i) (o.lane i) = none ↔ i ∈ Set.range G.embedEnd := by
  constructor
  · intro hi
    rcases either i with ⟨j, rfl⟩|⟨j, b, rfl⟩
    · exact ⟨boundaryEnd G.removeLoops j, by cases j <;> rfl⟩
    · have hj : G.source j ≠ G.target j := by
        intro h
        rw [turn_tip, ite_eq_left h] at hi
        contradiction
      exact ⟨tip G.removeLoops ⟨j, hj⟩ b, by cases b <;> rfl⟩
  · rintro ⟨j, rfl⟩
    rcases either j with ⟨k, rfl⟩|⟨k, b, rfl⟩
    · rw [show G.embedEnd (boundaryEnd G.removeLoops k) = boundaryEnd G k by cases k <;> rfl,
        turn_outer]
    · rw [show G.embedEnd (tip G.removeLoops k b) = tip G k.val b by cases b <;> rfl, turn_tip,
        ite_eq_right k.property]

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder

open Coloring Restore Restore.Chain.Frame
open scoped Classical

variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)

abbrev Closed (width : B e → ℕ) (dir : B e → Bool) (turn : B e → Option (B e)) :=
  {j : Σ i, Fin (width i) // dir j.1 = false ∧ turn j.1 ≠ none}

abbrev loops (v : G.V) :=
  Closed (fun j => o.width (v, j)) (fun j => o.dir (v, j)) (o.turn v)

private def sourceBit (v : G.V) (i : G.LocalLoop v) : o.loops v :=
  let t := tip G i.val false
  ⟨⟨o.lane t, ⟨o.offset t, by
    have h := (o.place t).2.isLt
    change o.offset t < o.width (o.place t).1 at h
    simpa only [o.position, t, loop_tip] using h⟩⟩,
    o.loop_side i false, by simp [t, o.loop_turn]⟩

private theorem sourceBit_bijective (v : G.V) : Function.Bijective (o.sourceBit v) := by
  constructor
  · intro i j h
    have hl : o.lane (tip G i.val false) = o.lane (tip G j.val false) :=
      congrArg (fun b => b.val.1) h
    have hn : o.offset (tip G i.val false) = o.offset (tip G j.val false) :=
      congrArg (fun b => b.val.2.val) h
    have hp : (o.place (tip G i.val false)).1 = (o.place (tip G j.val false)).1 := by
      simp only [o.position, loop_tip, hl]
    have he := o.place.injective (Sigma.ext hp ((Fin.heq_ext_iff (congrArg o.width hp)).mpr hn))
    exact Subtype.ext (tip_inj he).1
  · rintro ⟨⟨l, n⟩, hd, ht⟩
    obtain ⟨i, hi, hn⟩ := o.fills n.isLt
    have hv : G.station i = v := (o.station i).symm.trans (congrArg Prod.fst hi)
    have hl : o.lane i = l := congrArg Prod.snd hi
    have hs : i.isRight = false := by rw [← o.direction, hi]; exact hd
    have hc : o.turn (G.station i) (o.lane i) ≠ none := by rw [hv, hl]; exact ht
    rcases either i with ⟨r, rfl⟩|⟨r, b, rfl⟩
    · exact (hc (o.turn_outer r)).elim
    have hb : b = false := (side_tip r b).symm.trans hs
    subst b
    have hr : G.source r = G.target r := by
      by_contra h
      exact hc (by rw [turn_tip, ite_eq_right h])
    let j : G.LocalLoop v := ⟨r, hv, hr.symm.trans hv⟩
    refine ⟨j, Subtype.ext ?_⟩
    exact Sigma.ext hl ((Fin.heq_ext_iff (congrArg (fun t => o.width (v, t)) hl)).mpr hn)

def loopBits (v : G.V) : G.LocalLoop v ≃ o.loops v :=
  Equiv.ofBijective (o.sourceBit v) (o.sourceBit_bijective v)

theorem loopBits_lane (v : G.V) (i : G.LocalLoop v) :
    (o.loopBits v i).val.1 = o.lane (tip G i.val false) := rfl

theorem loopBits_offset (v : G.V) (i : G.LocalLoop v) :
    (o.loopBits v i).val.2.val = o.offset (tip G i.val false) := rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
open Coloring Restore Restore.Chain.Frame

variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)

def keepWidth (p : G.V × B e) := if o.turn p.1 p.2 = none then o.width p else 0

variable [Field F]

private def keepPlace (i : G.removeLoops.End) : Σ p, Fin (o.keepWidth p) :=
  let t := o.place (G.embedEnd i)
  ⟨t.1, ⟨t.2.val, by
    have h : o.turn t.1.1 t.1.2 = none := by
      rw [show t.1.1 = G.station (G.embedEnd i) from o.station _]
      exact (o.retain _).mpr ⟨i, rfl⟩
    rw [keepWidth, ite_eq_left h]
    exact t.2.isLt⟩⟩

private theorem keepPlace_bijective : Function.Bijective o.keepPlace := by
  constructor
  · intro i j he
    have hp := congrArg Sigma.fst he
    change (o.place (G.embedEnd i)).1 = (o.place (G.embedEnd j)).1 at hp
    have hn : (o.place (G.embedEnd i)).2.val = (o.place (G.embedEnd j)).2.val :=
      congrArg (fun t => t.2.val) he
    exact G.embedEnd.injective (o.place.injective
      (Sigma.ext hp ((Fin.heq_ext_iff (congrArg o.width hp)).mpr hn)))
  · rintro ⟨p, n⟩
    have h : o.turn p.1 p.2 = none := by
      by_contra ht
      have := n.pos
      simp [keepWidth, ht] at this
    obtain ⟨i, hi, hn⟩ := o.fills (show n.val < o.width p by simpa [keepWidth, h] using n.isLt)
    have ht : o.turn (G.station i) (o.lane i) = none := by
      rw [← hi, o.position] at h
      exact h
    obtain ⟨j, rfl⟩ := (o.retain i).mp ht
    exact ⟨j, Sigma.ext hi ((Fin.heq_ext_iff (congrArg o.keepWidth hi)).mpr hn)⟩

def keep : G.removeLoops.End ≃ Σ p, Fin (o.keepWidth p) :=
  Equiv.ofBijective o.keepPlace o.keepPlace_bijective

theorem keep_pos (i : G.removeLoops.End) : (o.keep i).1 = (o.place (G.embedEnd i)).1 := rfl

theorem keep_offset (i : G.removeLoops.End) :
    (o.keep i).2.val = (o.place (G.embedEnd i)).2.val := rfl

theorem keep_station (i : G.removeLoops.End) : (o.keep i).1.1 = G.removeLoops.station i :=
  (o.station _).trans (G.station_embedEnd i)

theorem keep_direction (i : G.removeLoops.End) : o.dir (o.keep i).1 = i.isRight := by
  rw [keep_pos, o.direction]
  cases i <;> rfl

theorem keep_paired (i j : G.removeLoops.End) (he : (o.keep i).1 = (o.keep j).1) :
    (opposite G.removeLoops i).map (fun t => (o.keep t).1) =
      (opposite G.removeLoops j).map (fun t => (o.keep t).1) := by
  have hm (q : G.removeLoops.End) : (opposite G.removeLoops q).map (fun t => (o.keep t).1) =
      (opposite G (G.embedEnd q)).map (fun t => (o.place t).1) := by
    rcases q with (q|q)|(q|q) <;> rfl
  rw [hm, hm]
  exact o.paired _ _ he

theorem keep_aligned (i : G.removeLoops.E) :
    (o.keep (tip G.removeLoops i false)).2.val = (o.keep (tip G.removeLoops i true)).2.val :=
  o.aligned i.val

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram

open Assembly.Restore
open scoped Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b) [Field F]

private def extendSide {I : Type} (v : G.V) (x : I ⊕ G.removeLoops.E → Bool)
    (z : G.LocalLoop v → Bool) : I ⊕ G.E → Bool
  | .inl i => x (.inl i)
  | .inr e => if h : G.source e ≠ G.target e then x (.inr ⟨e, h⟩)
    else if hv : G.source e = v ∧ G.target e = v then z ⟨e, hv⟩ else false

private theorem weight_remove (v : G.V) (x : slots a ⊕ G.removeLoops.E → Bool)
    (y : slots b ⊕ G.removeLoops.E → Bool) :
    G.removeLoops.weight v x y = ∑ z : G.LocalLoop v → Bool,
      G.weight v (G.extendSide v x z) (G.extendSide v y z) := by
  unfold removeLoops
  rw [weight_ofLocal]
  · rfl
  · intro w x₁ y₁ x₂ y₂ hx hy
    change (∑ z : G.LocalLoop w → Bool, G.weight w (G.extendSide w x₁ z) (G.extendSide w y₁ z)) =
      ∑ z : G.LocalLoop w → Bool, G.weight w (G.extendSide w x₂ z) (G.extendSide w y₂ z)
    apply Finset.sum_congr rfl
    intro z _
    apply G.local_weight
    · rintro (p|e) hp
      · exact hx (.inl p) hp
      · by_cases h : G.source e ≠ G.target e
        · simpa only [extendSide, dite_eq_left h] using hx (.inr ⟨e, h⟩) hp
        · simp only [extendSide, dite_eq_right h]
    · rintro (p|e) hp
      · exact hy (.inl p) hp
      · by_cases h : G.source e ≠ G.target e
        · simpa only [extendSide, dite_eq_left h] using hy (.inr ⟨e, h⟩) hp
        · simp only [extendSide, dite_eq_right h]

theorem loopTable (v : G.V) (x : G.removeLoops.End → Bool)
    (y : (G.LocalLoop v → Bool) → G.End → Bool)
    (retained : ∀ z p, G.removeLoops.station p = v → y z (G.embedEnd p) = x p)
    (removed : ∀ z (e : G.LocalLoop v) d, y z (tip G e.val d) = z e) :
    Transcript.sample (G.removeLoops.table v) (fun p => x (G.removeLoops.portEquiv ⟨v, p⟩)) =
      ∑ z, Transcript.sample (G.table v) (fun p => y z (G.portEquiv ⟨v, p⟩)) := by
  change G.removeLoops.weight v (x ∘ Sum.inl) (x ∘ Sum.inr) =
    ∑ z, G.weight v (y z ∘ Sum.inl) (y z ∘ Sum.inr)
  rw [weight_remove]
  apply Finset.sum_congr rfl
  intro z _
  apply G.local_weight
  · rintro (p|e) hp
    · exact (retained z (.inl (.inl p)) hp).symm
    · by_cases h : G.source e ≠ G.target e
      · rw [extendSide, dite_eq_left h]
        exact (retained z (.inl (.inr ⟨e, h⟩)) hp).symm
      · have hv : G.source e = v ∧ G.target e = v := ⟨hp, (not_ne_iff.mp h).symm.trans hp⟩
        rw [extendSide, dite_eq_right h, dite_eq_left hv]
        exact (removed z ⟨e, hv⟩ false).symm
  · rintro (p|e) hp
    · exact (retained z (.inr (.inl p)) hp).symm
    · by_cases h : G.source e ≠ G.target e
      · rw [extendSide, dite_eq_left h]
        exact (retained z (.inr (.inr ⟨e, h⟩)) hp).symm
      · have hv : G.source e = v ∧ G.target e = v := ⟨(not_ne_iff.mp h).trans hp, hp⟩
        rw [extendSide, dite_eq_right h, dite_eq_left hv]
        exact (removed z ⟨e, hv⟩ true).symm

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder

open Coloring Restore Restore.Chain.Frame

variable {F : Type} {x y : Wire} {G : Diagram F x y} {a e : ℕ}
    {read : BundleReader F a e} (o : BundleOrder G read)

private def forget : G.prune.V × B e ↪ G.V × B e :=
  (Function.Embedding.subtype _).prodMap (Function.Embedding.refl _)

private def prunePosition : (Σ j, Fin (o.width j)) ≃ (Σ j : G.prune.V × B e, Fin (o.width (forget j))) where
  toFun t := ⟨(⟨t.1.1, t.2.pos.trans_le (o.size _ _)⟩, t.1.2), t.2⟩
  invFun t := ⟨forget t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def prune : BundleOrder G.prune read where
  label v := o.label v.val
  width j := o.width (forget j)
  dir j := o.dir (forget j)
  place := o.place.trans o.prunePosition
  station i := by
    apply Subtype.ext
    cases i <;> exact o.station _
  direction i := o.direction i
  paired i j h := by
    apply (Option.map_injective (forget (G := G) (e := e)).injective)
    have he (t : G.End) : opposite G.prune t = opposite G t := by
      rcases t with (t|t)|(t|t) <;> rfl
    rw [Option.map_map, Option.map_map, he, he]
    exact o.paired i j (congrArg forget h)
  aligned i := o.aligned i
  sample v z := by
    refine (o.sample v.val z).trans ?_
    apply congrArg (Transcript.sample (G.table v.val))
    funext i
    cases i <;> rfl

@[simp] theorem prune_label (v : G.prune.V) : o.prune.label v = o.label v.val := rfl

@[simp] theorem prune_width (v : G.prune.V) (j : B e) :
    o.prune.width (v, j) = o.width (v.val, j) := rfl

@[simp] theorem prune_dir (v : G.prune.V) (j : B e) :
    o.prune.dir (v, j) = o.dir (v.val, j) := rfl

@[simp] theorem prune_lane (i : G.End) : o.prune.lane i = o.lane i := rfl

@[simp] theorem prune_offset (i : G.End) : o.prune.offset i = o.offset i := rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.BundleOrder
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Classical Finset
variable {F V I : Type} [Field F] {a b : Wire} {d : ℕ}

private abbrev thin (G : Bundled F a b) : Bundled F .unit .unit where
  V := G.V
  E := G.E
  state _ := Unit
  width _ := 1
  code _ := binaryCode _ _ (by simp)
  src := G.src
  dst := G.dst
  left := Empty.elim
  right := Empty.elim
  station _ _ _ _ := 1
  locality _ _ _ _ _ _ _ _ _ _ := rfl

private theorem thin_arity (G : Bundled F a b) (v : G.V) : (thin G).arity v = G.degree v := by
  simp [Bundled.arity, Bundled.degree, thin]

namespace Fanout
variable {G : Bundled F a b} {T : Trie V d} (H : Fanout G T I)

private abbrev unitFan : Fanout (thin G) T I :=
  ⟨H.site, H.one, H.near, H.group⟩

private theorem fan_arity (v : Node G.V d) : H.route.net.degree v = H.unitFan.route.net.arity v := by
  rw [← thin_arity]
  unfold Bundled.arity
  rfl

theorem fan_degree {k : ℕ} (hk : ∀ v, G.degree v ≤ k) (v : Node G.V d) :
    H.route.net.degree v ≤ 2 * k := by
  rw [fan_arity]
  cases v with
  | inl v => rw [Routes.old_arity, thin_arity]; have := hk v; omega
  | inr v =>
    refine (H.unitFan.relay_le v).trans ?_
    rw [thin_arity]
    exact Nat.mul_le_mul_left 2 (hk _)

end Fanout
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Transcript Finset Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

variable {F : Type} {a b : Wire}

structure Drawing (G : Bundled F a b) where
  left : Side G.left G.src
  right : Side G.right G.dst
  recipe : G.V → Recipe F

namespace Drawing
variable {G : Bundled F a b} (D : Drawing G)

abbrev front (v : G.V) := D.left.panel G.width v
abbrev back (v : G.V) := D.right.panel G.width v

abbrev diagram : Diagram F a b where
  V := G.V
  E := G.Bit
  table v := (D.front v).table (D.back v) (D.recipe v)
  src := D.left.ports G.width
  dst := D.right.ports G.width

theorem source (e : G.Bit) : D.diagram.source e = G.src e.1 := D.left.owner G.width (.inr e)
theorem target (e : G.Bit) : D.diagram.target e = G.dst e.1 := D.right.owner G.width (.inr e)

theorem exterior (q : slots a ⊕ slots b) :
    Packing.portEnd D.diagram q = Sum.elim G.left G.right q := by
  cases q with
  | inl i => exact D.left.owner G.width (.inl i)
  | inr i => exact D.right.owner G.width (.inl i)

theorem arity (v : G.V) : D.diagram.arity v = G.arity v := by
  change wd (D.left.panel G.width v).wire + wd (D.right.panel G.width v).wire = _
  rw [Side.wd_panel, Side.wd_panel, Bundled.arity]
  omega

theorem count (v : G.V) : (D.front v).count + (D.back v).count = G.degree v := by
  change D.left.inner.count v + D.right.inner.count v = _
  simp only [Enum.count_eq, Fintype.card_subtype, card_filter, Bundled.degree]

theorem vertex (x : Val a) (y : Val b) (z : G.Bit → Bool) (v : G.V) :
    D.diagram.vertex x y z v =
      D.recipe v (D.left.view G.width v (bits a x) z) (D.right.view G.width v (bits b y) z) :=
  congrArg₂ (D.recipe v) (D.left.read G.width v (bits a x) z) (D.right.read G.width v (bits b y) z)

variable [Field F]

theorem eval
    (valid : ∀ x y s v, D.diagram.vertex x y (G.pack s) v = G.station v x y s)
    (invalid : ∀ x y z, z ∉ Set.range G.pack → ∃ v, D.diagram.vertex x y z v = 0) :
    D.diagram.eval = G.eval := by
  rw [← Bundled.eval_diagram]
  funext x y
  apply sum_congr rfl
  intro z _
  by_cases h : z ∈ Set.range G.pack
  · obtain ⟨s, rfl⟩ := h
    exact prod_congr rfl fun v _ => (valid x y s v).trans (G.vertex x y s v).symm
  · obtain ⟨v, hv⟩ := invalid x y z h
    exact (prod_eq_zero (mem_univ v) hv).trans (G.invalid x y z h).symm

end Drawing
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Transcript Finset Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

namespace Side
variable {X Y V E : Type} {f : X → V} {g : Y → V} {u v : E → V}
  (P : Side f u) (Q : Side g v) (w : E → ℕ) (a : V) (b : Bool)

def remote : (P.panel w a).Port → Bool × Option (V × ℕ)
  | .inl _ => (b, none)
  | .inr ⟨i, j⟩ => (b, some (Q.peer w ⟨P.inner.get a i, j⟩))

theorem adjacent (i j : (P.panel w a).Port)
    (h : (P.panel w a).number i + 1 = (P.panel w a).number j)
    (he : (P.panel w a).block i = (P.panel w a).block j) :
    P.remote Q w a b j = Diagram.advance (P.remote Q w a b i) := by
  rcases i with i | ⟨i, k⟩ <;> rcases j with j | ⟨j, l⟩
  · rfl
  · simp [Panel.block] at he
  · simp [Panel.block] at he
  · have hij : i = j := Fin.ext (Nat.succ.inj he)
    subst j
    rw [Panel.number_inner, Panel.number_inner] at h
    have hl : k.val + 1 = l.val := by dsimp only at h; omega
    obtain ⟨s, hs⟩ := Q.peer_offset w (P.inner.get a i)
    unfold remote
    simp only [hs, Diagram.advance, Option.map_some, Nat.add_assoc, hl]

end Side

namespace Drawing
variable {F : Type} {a b : Wire} {G : Bundled F a b} (D : Drawing G) (v : G.V)

private abbrev Both := (D.front v).Port ⊕ (D.back v).Port

private def place : D.Both v ≃ Fin (D.diagram.arity v) :=
  ((D.front v).port.symm.sumCongr (D.back v).port.symm).trans
    (positions (.pair (D.front v).wire (D.back v).wire))

private theorem left_val (i : (D.front v).Port) :
    (D.place v (.inl i)).val = (D.front v).number i := rfl

private theorem right_val (i : (D.back v).Port) :
    (D.place v (.inr i)).val = wd (D.front v).wire + (D.back v).number i := rfl

private theorem left_peer (i : (D.front v).Port) :
    D.diagram.peer v (D.place v (.inl i)) = D.left.remote D.right G.width v false i := by
  let e := positions (.pair (D.front v).wire (D.back v).wire)
  change D.diagram.portPeer v (e.symm (e (.inl ((D.front v).port.symm i)))) = _
  rw [Equiv.symm_apply_apply]
  change (false, (D.left.ports G.width ⟨v, (D.front v).port.symm i⟩).elim (fun _ => none)
    (fun j => some (D.right.peer G.width j))) = _
  rcases i with i | ⟨i, k⟩
  · rw [D.left.ports_ext G.width v i]; rfl
  · rw [D.left.ports_inner G.width v i k]; rfl

private theorem right_peer (i : (D.back v).Port) :
    D.diagram.peer v (D.place v (.inr i)) = D.right.remote D.left G.width v true i := by
  let e := positions (.pair (D.front v).wire (D.back v).wire)
  change D.diagram.portPeer v (e.symm (e (.inr ((D.back v).port.symm i)))) = _
  rw [Equiv.symm_apply_apply]
  change (true, (D.right.ports G.width ⟨v, (D.back v).port.symm i⟩).elim (fun _ => none)
    (fun j => some (D.left.peer G.width j))) = _
  rcases i with i | ⟨i, k⟩
  · rw [D.right.ports_ext G.width v i]; rfl
  · rw [D.right.ports_inner G.width v i k]; rfl

private def block : D.Both v → ℕ
  | .inl i => (D.front v).block i
  | .inr i => (D.front v).count + 1 + (D.back v).block i

private theorem block_lt (i : D.Both v) : D.block v i < G.degree v + 2 := by
  have hc := D.count v
  have ef : (D.front v).count = D.left.inner.count v := rfl
  cases i with
  | inl i => have := (D.front v).block_le i; unfold block; dsimp only; omega
  | inr i => have := (D.back v).block_le i; unfold block; dsimp only; omega

private theorem block_mono (i j : D.Both v) (h : (D.place v i).val ≤ (D.place v j).val) :
    D.block v i ≤ D.block v j := by
  have ef : (D.front v).count = D.left.inner.count v := rfl
  rcases i with i | i <;> rcases j with j | j
  all_goals simp only [left_val, right_val] at h
  all_goals simp only [block]
  · exact (D.front v).monotone i j h
  · have := (D.front v).block_le i; omega
  · have : (D.front v).number j < wd (D.front v).wire := Fin.isLt _
    omega
  · exact Nat.add_le_add_left ((D.back v).monotone i j (by omega)) _

private theorem block_next (i j : D.Both v)
    (h : (D.place v i).val + 1 = (D.place v j).val) (he : D.block v i = D.block v j) :
    D.diagram.peer v (D.place v j) = Diagram.advance (D.diagram.peer v (D.place v i)) := by
  have ef : (D.front v).count = D.left.inner.count v := rfl
  rcases i with i | i <;> rcases j with j | j
  all_goals simp only [block] at he
  · rw [left_peer, left_peer]
    exact D.left.adjacent D.right _ _ _ i j h he
  · have := (D.front v).block_le i; omega
  · have := (D.front v).block_le j; omega
  · rw [right_peer, right_peer]
    rw [right_val, right_val] at h
    apply D.right.adjacent D.left
    · exact Nat.add_left_cancel (by rwa [Nat.add_assoc] at h)
    · exact Nat.add_left_cancel he

theorem order {R : ℕ} (hR : ∀ v, G.degree v + 2 ≤ R) : D.diagram.PortOrder R := by
  intro v
  let block (i : Fin (D.diagram.arity v)) : Fin R :=
    ⟨D.block v ((D.place v).symm i), (D.block_lt v _).trans_le (hR v)⟩
  refine ⟨block, ?_, ?_⟩
  · intro i j h
    apply D.block_mono
    simpa only [Equiv.apply_symm_apply] using (show i.val ≤ j.val from h)
  · intro i j h he
    obtain ⟨i, rfl⟩ := (D.place v).surjective i
    obtain ⟨j, rfl⟩ := (D.place v).surjective j
    exact D.block_next v i j h (by simpa [block] using congrArg Fin.val he)

end Drawing
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

abbrev Decoder (α : Type) := List Bool → Option α

variable {α β : Type}

def decode (X : Type) (n : ℕ) (c : X ↪ (Fin n → Bool)) (tag : X → α) : Decoder α :=
  Function.extend (fun x => List.ofFn (c x)) (fun x => some (tag x)) (fun _ => none)

variable {X : Type} {n : ℕ} (c : X ↪ (Fin n → Bool)) (tag : X → α)

theorem decode_good (x : X) : decode X n c tag (List.ofFn (c x)) = some (tag x) :=
  Function.Injective.extend_apply
    (show Function.Injective (fun x => List.ofFn (c x)) from List.ofFn_injective.comp c.injective) _ _ x

theorem decode_none (x : List Bool) (h : ¬ ∃ j, List.ofFn (c j) = x) :
    decode X n c tag x = none := by simp [decode, Function.extend, h]

def Decoder.map (f : α → β) (D : Decoder α) : Decoder β := fun x => (D x).map f

theorem decode_comp (f : α → β) : decode X n c (f ∘ tag) = (decode X n c tag).map f := by
  funext x
  by_cases h : ∃ j, List.ofFn (c j) = x
  · obtain ⟨j, rfl⟩ := h
    simp [Decoder.map, decode_good]
  · simp [Decoder.map, decode_none _ _ _ h]

def padBits (u n : ℕ) (x : Fin n → Bool) : Fin (Diagram.padWidth u n) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else false

theorem padBits_injective (u n : ℕ) : Function.Injective (padBits u n) := by
  intro x y h
  funext i
  simpa [padBits] using congrFun h (Fin.castLE (Diagram.le_padWidth u n) i)

def Decoder.pad (u n : ℕ) (D : Decoder α) : Decoder α :=
  Function.extend (fun x => List.ofFn (padBits u n x)) (fun x => D (List.ofFn x)) (fun _ => none)

theorem decode_pad {F : Type} {a b : Wire} (G : Bundled F a b) (e : G.E) (u : ℕ)
    (tag : G.state e → α) :
    decode _ _ ((G.pad u).code e) tag = Decoder.pad u (G.width e) (decode _ _ (G.code e) tag) := by
  let w := G.width e
  have hp (s : G.state e) : (G.pad u).code e s = padBits u w (G.code e s) := rfl
  have hi : Function.Injective (fun z => List.ofFn (padBits u w z)) :=
    List.ofFn_injective.comp (padBits_injective u w)
  funext x
  by_cases h : ∃ z, List.ofFn (padBits u w z) = x
  · obtain ⟨z, rfl⟩ := h
    rw [Decoder.pad, hi.extend_apply]
    by_cases hz : ∃ s, G.code e s = z
    · obtain ⟨s, rfl⟩ := hz
      rw [← hp, decode_good, decode_good]
    · rw [decode_none, decode_none]
      · rintro ⟨s, hs⟩; exact hz ⟨s, List.ofFn_injective hs⟩
      · rintro ⟨s, hs⟩; exact hz ⟨s, hi hs⟩
  · rw [decode_none _ _ _ (fun ⟨s, hs⟩ => h ⟨G.code e s, hs⟩)]
    simp [Decoder.pad, Function.extend, show ¬ ∃ z, List.ofFn (padBits u (G.width e) z) = x from h]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Classical Finset OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

abbrev Program (F α : Type) := List Bool → List Bool → List α → F
abbrev Call (α : Type) := Bool × ℕ × Decoder α

variable {F α V X : Type} {a b : Wire} {G : Bundled F a b}

structure Exterior (f : X → V) where
  ports : V → List X
  nodup : ∀ v, (ports v).Nodup
  mem : ∀ v i, i ∈ ports v ↔ f i = v

variable {f : X → V}

def Exterior.enum (B : Exterior f) : Enum f where
  count v := (B.ports v).length
  elem v := (List.Nodup.getEquiv _ (B.nodup v)).trans (Equiv.subtypeEquivRight (B.mem v))

theorem Exterior.values (B : Exterior f) (v : V) (x : X → Bool) :
    List.ofFn (fun i => x (B.enum.get v i)) = (B.ports v).map x := by
  change List.ofFn (x ∘ (B.ports v).get) = _
  rw [← List.map_ofFn, List.ofFn_get]

structure Script (G : Bundled F a b) (α : Type) where
  left : Exterior G.left
  right : Exterior G.right
  tag : ∀ e, G.state e ↪ α
  program : G.V → Program F α
  reads : G.V → List G.E
  incident : ∀ v e, e ∈ reads v → G.src e = v ∨ G.dst e = v
  run : ∀ v x y z, G.station v x y z =
    program v ((left.ports v).map (bits a x)) ((right.ports v).map (bits b y))
      ((reads v).map fun e => tag e (z e))

def Call.read (t : Call α) (x y : View) : Option α :=
  t.2.2 (((if t.1 then y else x).2[t.2.1]?).getD [])

def render [Zero F] (f : Program F α) (reads checks : List (Call α)) : Recipe F :=
  fun x y => if ∀ c ∈ checks ++ reads, c.read x y ≠ none then
    f x.1 y.1 (reads.filterMap (fun c => c.read x y)) else 0

namespace Script
variable (p : Script G α)

abbrev source : Side G.left G.src := ⟨p.left.enum, Enum.any G.src⟩
abbrev target : Side G.right G.dst := ⟨p.right.enum, Enum.any G.dst⟩

def signal (e : G.E) := decode _ _ (G.code e) (p.tag e)

def call (v : G.V) (e : G.E) : Call α :=
  if G.src e = v then (false, (p.source.inner.index e).val, p.signal e)
  else (true, (p.target.inner.index e).val, p.signal e)

def checks (v : G.V) := (univ.filter fun e => G.src e = v).toList

abbrev drawing [Field F] : Drawing G where
  left := p.source
  right := p.target
  recipe v := render (p.program v) ((p.reads v).map (p.call v))
    ((checks (G := G) v).map (p.call v))

theorem read_side {X E V : Type} {l : X → V} {f : E → V} (S : Side l f)
    (w : E → ℕ) (x : X → Bool) (s : Side.Bit w → Bool) (e : E) :
    (((S.view w (f e) x s).2[(S.inner.index e).val]?).getD []) =
      List.ofFn (fun i => s ⟨e, i⟩) := by
  let q (e : E) := List.ofFn (fun i => s ⟨e, i⟩)
  change ((List.ofFn (fun j => q (S.inner.get (f e) j)))[(S.inner.index e).val]?).getD [] = q e
  simp

theorem read_call (v : G.V) (e : G.E) (h : G.src e = v ∨ G.dst e = v)
    (x : Val a) (y : Val b) (z : G.Bit → Bool) :
    (p.call v e).read (p.source.view G.width v (bits a x) z) (p.target.view G.width v (bits b y) z) =
      p.signal e (List.ofFn fun i => z ⟨e, i⟩) := by
  by_cases hs : G.src e = v
  · subst v
    simp only [call, ite_true, Call.read, Bool.false_eq_true, ite_false]
    rw [read_side]
  · have he := h.resolve_left hs
    subst v
    simp only [call, ite_eq_right hs, Call.read, ite_true]
    rw [read_side]

variable [Field F]

private theorem valid (x : Val a) (y : Val b) (s : G.State) (v : G.V) :
    p.drawing.diagram.vertex x y (G.pack s) v = G.station v x y s := by
  rw [Drawing.vertex, p.run]
  let l := p.source.view G.width v (bits a x) (G.pack s)
  let r := p.target.view G.width v (bits b y) (G.pack s)
  have h (e : G.E) (he : G.src e = v ∨ G.dst e = v) :
      (p.call v e).read l r = some (p.tag e (s e)) :=
    (p.read_call v e he _ _ _).trans (decode_good (G.code e) (p.tag e) (s e))
  have hv : ∀ c ∈ (checks (G := G) v).map (p.call v), c.read l r ≠ none := by
    simp only [List.forall_mem_map, checks, mem_toList, mem_filter, mem_univ, true_and]
    intro e he
    rw [h e (.inl he)]
    exact Option.some_ne_none _
  have hr (es : List G.E) (hs : es ⊆ p.reads v) :
      (es.map (p.call v)).filterMap (fun c => c.read l r) = es.map (fun e => p.tag e (s e)) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons, List.filterMap_cons, h e (p.incident _ _ (hs (by simp)))]
      exact congrArg _ (ih (fun _ ht => hs (List.mem_cons_of_mem _ ht)))
  change render _ _ _ l r = _
  have ha : ∀ c ∈ (p.reads v).map (p.call v), c.read l r ≠ none := by
    rw [List.forall_mem_map]
    intro e he
    rw [h e (p.incident _ _ he)]
    exact Option.some_ne_none _
  rw [render, ite_eq_left (List.forall_mem_append.mpr ⟨hv, ha⟩), hr _ (fun _ he => he)]
  exact congrArg₂ (fun a b => p.program v a b _) (p.left.values _ _) (p.right.values _ _)

private theorem invalid (x : Val a) (y : Val b) (z : G.Bit → Bool) (h : z ∉ Set.range G.pack) :
    ∃ v, p.drawing.diagram.vertex x y z v = 0 := by
  have he : ∃ e, ¬ ∃ t, List.ofFn (G.code e t) = List.ofFn (fun i => z ⟨e, i⟩) := by
    by_contra! hh
    choose s hs using hh
    exact h ⟨s, funext fun j => congrFun (List.ofFn_injective (hs j.1)) j.2⟩
  obtain ⟨e, he⟩ := he
  refine ⟨G.src e, ?_⟩
  rw [Drawing.vertex]
  apply ite_eq_right
  intro h'
  have hx := h' (p.call (G.src e) e) (List.mem_append_left _ (List.mem_map_of_mem (by simp [checks])))
  exact hx ((p.read_call (G.src e) e (.inl rfl) _ _ _).trans (decode_none _ _ _ he))

theorem eval : p.drawing.diagram.eval = G.eval := p.drawing.eval p.valid p.invalid

end Script
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Finset Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

variable {α F : Type}

def strings (s : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => insert [] ((s ×ˢ strings s n).image fun p => p.1 :: p.2)

theorem mem_strings (s : Finset α) (n : ℕ) (l : List α)
    (hl : l.length ≤ n) (h : ∀ x ∈ l, x ∈ s) : l ∈ strings s n := by
  induction n generalizing l with
  | zero => simp [strings, List.length_eq_zero_iff.mp (by omega : l.length = 0)]
  | succ n ih =>
    cases l with
    | nil => exact mem_insert_self _ _
    | cons x l =>
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨(x, l), mem_product.mpr ⟨h x (by simp), ?_⟩, rfl⟩
      exact ih _ (Nat.succ_le_succ_iff.mp hl) (fun y hy => h _ (List.mem_cons_of_mem _ hy))

theorem card_strings (s : Finset α) (n : ℕ) : (strings s n).card ≤ (s.card + 1) ^ n := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le _).trans ?_)
    rw [card_product, pow_succ', add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

def Panel.ofList (e : ℕ) (xs : List ℕ) : Panel := ⟨e, xs.length, xs.get⟩

private theorem panel_roundtrip (p : Panel) : Panel.ofList p.ext (List.ofFn p.width) = p := by
  cases p with
  | mk e n f =>
    simp only [Panel.ofList, Panel.mk.injEq, true_and, List.length_ofFn]
    exact Function.hfunext (by simp) (fun i j h => by simp [Fin.val_eq_val_of_heq h])

def panels (k u : ℕ) : Finset Panel :=
  ((range (u + 1)) ×ˢ strings (range (u + 1)) k).image fun p => Panel.ofList p.1 p.2

theorem panel_mem (p : Panel) {k u : ℕ} (hk : p.count ≤ k) (hu : wd p.wire ≤ u) :
    p ∈ panels k u := by
  rw [Panel.wd_wire] at hu
  refine mem_image.mpr ⟨(p.ext, List.ofFn p.width), mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_strings _ _ _ (by simpa using hk) ?_⟩, panel_roundtrip p⟩
  rintro _ hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have h : p.width i ≤ p.size := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact mem_range.mpr (by omega)

theorem panel_count (k u : ℕ) : (panels k u).card ≤ (u + 1) * (u + 2) ^ k := by
  refine card_image_le.trans ?_
  rw [card_product, card_range]
  exact Nat.mul_le_mul_left _ (by simpa only [card_range] using card_strings (range (u + 1)) k)

def calls (d : Finset (Decoder α)) (k : ℕ) : Finset (Call α) :=
  univ ×ˢ (range k ×ˢ d)

def menu [Zero F] (ops : Finset (Program F α)) (dec : Finset (Decoder α)) (k u : ℕ) : Finset (Table F) :=
  let side := panels k u
  let args := strings (calls dec k) k
  ((side ×ˢ side) ×ˢ (ops ×ˢ (args ×ˢ args))).image fun s =>
    s.1.1.table s.1.2 (render s.2.1 s.2.2.1 s.2.2.2)

theorem menu_count [Zero F] (ops : Finset (Program F α)) (dec : Finset (Decoder α)) (k u : ℕ) :
    (menu ops dec k u).card ≤ ((u + 1) * (u + 2) ^ k) ^ 2 * ops.card * ((2 * k * dec.card + 1) ^ k) ^ 2 := by
  have ha : (strings (calls dec k) k).card ≤ (2 * k * dec.card + 1) ^ k := by
    simpa [calls, mul_assoc] using card_strings (calls dec k) k
  refine card_image_le.trans ?_
  rw [card_product, card_product, card_product, card_product, ← pow_two, ← pow_two, ← mul_assoc]
  gcongr
  exact panel_count _ _

namespace Script
variable [Field F] {a b : Wire} {G : Bundled F a b} (s : Script G α)
  (ops : Finset (Program F α)) (dec : Finset (Decoder α)) (k u : ℕ)

theorem menu_mem (ho : ∀ v, s.program v ∈ ops) (hc : ∀ e, s.signal e ∈ dec)
    (hw : ∀ v, G.arity v ≤ u) (hv : ∀ v, G.degree v ≤ k) (hr : ∀ v, (s.reads v).length ≤ k)
    (v : G.V) : s.drawing.diagram.table v ∈ menu ops dec k u := by
  let L := s.drawing.front v
  let R := s.drawing.back v
  have hdeg : L.count + R.count ≤ k := (s.drawing.count v).trans_le (hv v)
  have hwidth : wd L.wire + wd R.wire ≤ u := (s.drawing.arity v).trans_le (hw v)
  have hm (e : G.E) (he : G.src e = v ∨ G.dst e = v) : s.call v e ∈ calls dec k := by
    unfold call calls
    split_ifs with h
    · have h' : (s.source.inner.index e).val < L.count := by
        change _ < s.source.inner.count v
        rw [← h]
        exact Fin.isLt _
      exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr (h'.trans_le (show L.count ≤ k by omega)), hc e⟩⟩
    · have h' : (s.target.inner.index e).val < R.count := by
        change _ < s.target.inner.count v
        rw [← he.resolve_left h]
        exact Fin.isLt _
      exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr (h'.trans_le (show R.count ≤ k by omega)), hc e⟩⟩
  have hl (l : List G.E) (hn : l.length ≤ k) (hi : ∀ e ∈ l, G.src e = v ∨ G.dst e = v) :
      l.map (s.call v) ∈ strings (calls dec k) k := by
    refine mem_strings _ _ _ (by simpa using hn) ?_
    rintro _ h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact hm e (hi e he)
  let c := checks (G := G) v
  have hn : c.length ≤ k := by
    have : c.length = L.count := by
      change (univ.filter fun e => G.src e = v).toList.length = s.source.inner.count v
      rw [Enum.count_eq, Fintype.card_subtype, length_toList]
    omega
  refine mem_image.mpr ⟨((L, R), s.program v, (s.reads v).map (s.call v), c.map (s.call v)), ?_, rfl⟩
  simp only [mem_product]
  refine ⟨⟨panel_mem _ (by omega) (by omega), panel_mem _ (by omega) (by omega)⟩,
    ho v, hl _ (hr v) (s.incident v), hl _ hn ?_⟩
  simp only [c, checks, mem_toList, mem_filter, mem_univ, true_and]
  exact fun _ h => .inl h

end Script
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Finset

variable {F α V E X Y : Type} {a b : Wire} {G : Bundled F a b}

def Exterior.lift {f : X → V} (P : Exterior f) (Y : Type) :
    Exterior (Sum.inl ∘ f : X → V ⊕ Y) where
  ports := Sum.elim P.ports (fun _ => [])
  nodup := by rintro (v|v); exact P.nodup v; simp
  mem := by rintro (v|v) i <;> simp [P.mem]

def pairs (l : List (E × E)) : List E := l.flatMap (fun p => [p.1, p.2])

theorem length_pairs (l : List (E × E)) : (pairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => change (p.1 :: p.2 :: pairs l).length = _; simp [ih]; omega

theorem pairs_forall (l : List (E × E)) (p : E → Prop) :
    (∀ e ∈ pairs l, p e) ↔ ∀ t ∈ l, p t.1 ∧ p t.2 := by
  simp [pairs]
  grind

def equalPairs : List α → Prop
  | [] => True
  | [_] => False
  | x :: y :: l => x = y ∧ equalPairs l

def checkPairs [Field F] : Program F α := fun _ _ l => if equalPairs l then 1 else 0

theorem checkPairs_eq [Field F] (f : E → α) (l : List (E × E)) (x y : List Bool) :
    checkPairs x y ((pairs l).map f) = if ∀ p ∈ l, f p.1 = f p.2 then (1 : F) else 0 := by
  have h : equalPairs ((pairs l).map f) ↔ ∀ p ∈ l, f p.1 = f p.2 := by
    induction l with
    | nil => simp [pairs, equalPairs]
    | cons p l ih =>
      change (f p.1 = f p.2 ∧ equalPairs ((pairs l).map f)) ↔ _
      rw [List.forall_mem_cons, ih]
  simp only [checkPairs, h]

namespace Script
variable (p : Script G α)

abbrev pad (u : ℕ) : Script (G.pad u) α :=
  ⟨p.left, p.right, p.tag, p.program, p.reads, p.incident, p.run⟩

theorem signal_pad (u : ℕ) (e : G.E) :
    (p.pad u).signal e = Decoder.pad u (G.width e) (p.signal e) := decode_pad _ _ _ _

variable (R : Routes G Y)

def endpoint (v : G.V) (e : G.E) : R.Hop :=
  if G.src e = v then ⟨e, 0⟩ else ⟨e, Fin.last _⟩

private theorem endpoint_incident (v : G.V) (e : G.E) (he : G.src e = v ∨ G.dst e = v) :
    R.src (endpoint R v e) = .inl v ∨ R.dst (endpoint R v e) = .inl v := by
  unfold endpoint
  split_ifs with h
  · exact .inl (by simp [Routes.src, h])
  · exact .inr (by simp [Routes.dst, he.resolve_left h])

private def routeTag (i : R.Hop) := p.tag i.1

private theorem endpoint_tag (v : G.V) (s : R.Data) (e : G.E) :
    p.routeTag R (endpoint R v e) (s (endpoint R v e)) = p.tag e (R.read v s e) := by
  unfold Routes.read
  by_cases h : G.src e = v
  · rw [ite_eq_left h, show endpoint R v e = ⟨e, 0⟩ from ite_eq_left h]
    rfl
  · rw [ite_eq_right h, show endpoint R v e = ⟨e, Fin.last _⟩ from ite_eq_right h]
    rfl

abbrev Visit := Σ e, Fin (R.length e)
def visits (v : Y) := univ.filter (fun i : Visit R => R.via i.1 i.2 = v)
def ends (i : Visit R) : R.Hop × R.Hop := (⟨i.1, i.2.castSucc⟩, ⟨i.1, i.2.succ⟩)
def matched (v : Y) := (visits R v).toList.map (ends R)

variable [Field F] [Fintype Y]

abbrev route : Script R.net α where
  left := p.left.lift Y
  right := p.right.lift Y
  tag := p.routeTag R
  program := Sum.elim p.program (fun _ => checkPairs)
  reads := Sum.elim (fun v => (p.reads v).map (endpoint R v)) (fun v => pairs (matched R v))
  incident := by
    rintro (v|v) e he
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      exact endpoint_incident R v i (p.incident v i hi)
    · have h : ∀ e ∈ pairs (matched R v), R.src e = .inr v ∨ R.dst e = .inr v := by
        rw [pairs_forall]
        rintro _ hs
        obtain ⟨⟨i, j⟩, hi, rfl⟩ := List.mem_map.mp hs
        have hj := (mem_filter.mp (mem_toList.mp hi)).2
        exact ⟨.inr (by simp [ends, Routes.dst, hj]), .inl (by simp [ends, Routes.src, hj])⟩
      exact h e he
  run := by
    rintro (v|v) x y z
    · change G.station v x y (R.read v z) =
        p.program v _ _ (((p.reads v).map (endpoint R v)).map (fun e => p.routeTag R e (z e)))
      rw [p.run, List.map_map]
      simp only [Function.comp_def, endpoint_tag]
      rfl
    · change (if R.Valid v z then 1 else 0) =
        checkPairs [] [] ((pairs (matched R v)).map (fun e => p.routeTag R e (z e)))
      rw [checkPairs_eq]
      have he : (∀ i ∈ matched R v,
          p.routeTag R i.1 (z i.1) = p.routeTag R i.2 (z i.2)) ↔ R.Valid v z := by
        simp only [matched, List.forall_mem_map, mem_toList, visits, mem_filter, mem_univ, true_and,
          ends, routeTag, Routes.Valid, Sigma.forall]
        constructor
        · exact fun h e j hj => (p.tag e).injective (h e j hj)
        · exact fun h e j hj => congrArg (p.tag e) (h e j hj)
      simp only [he]

private theorem visit_count (v : Y) : (visits R v).card ≤ R.net.degree (.inr v) := by
  unfold visits Bundled.degree
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [card_filter, Fintype.sum_sigma, Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  rw [Fin.sum_univ_succ]
  simp [Routes.src]

theorem length_route (v : Y) : ((p.route R).reads (.inr v)).length ≤ 2 * R.net.degree (.inr v) := by
  change (pairs (matched R v)).length ≤ _
  rw [length_pairs, matched, List.length_map, length_toList]
  exact Nat.mul_le_mul_left _ (visit_count R v)

end Script
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Surface.Stage

variable {F U X E V K : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}

structure Rules (S : Sharing C a b Y) where
  left : Exterior S.left
  right : Exterior S.right
  tag : ∀ k, Y.state k ↪ Symbol (M * t)
  label : Place C → Label F (M * r) (M * t)
  reads : Place C → List K
  seen : ∀ i k, k ∈ reads i → k ∈ S.reads i
  run : ∀ i x y s a' b', (item C i).table (S.param x y s) a' b' =
    label i ((left.ports i).map (bits a x)) ((right.ports i).map (bits b y))
      ((reads i).map fun k => tag k (s k)) a'.val b'.val

namespace Rules
variable {S : Sharing C a b Y} (L : Rules S)
def signal (k : K) := decode _ _ (Y.code k) (L.tag k)
end Rules

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Finset Classical

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y) (v : V)

def contacts : Finset S.Edge :=
  univ.filter fun e => e.1 ∈ S.seen v ∧ (S.source e = .inr (.inl v) ∨ S.target e = .inr (.inl v))

def mates (i : ↥(contacts S v)) : S.Edge × S.Edge :=
  (i.val, ⟨i.val.1, .inl ⟨v, (mem_filter.mp i.property).2.1⟩⟩)

def hubReads : List S.Edge := pairs ((contacts S v).attach.toList.map (mates S v))

omit [Field F] in
theorem hub_meets : ∀ e ∈ hubReads S v, S.source e = .inr (.inl v) ∨ S.target e = .inr (.inl v) := by
  unfold hubReads
  rw [pairs_forall]
  rintro _ he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact ⟨(mem_filter.mp i.property).2.2, .inl rfl⟩

theorem hub_eval {α : Type} (tag : ∀ k, Y.state k ↪ α) (z : S.State) (x y : List Bool) :
    checkPairs x y ((hubReads S v).map (fun e => tag e.1 (z e))) =
      if S.checks (.inr (.inl v)) z then (1 : F) else 0 := by
  rw [hubReads, checkPairs_eq]
  simp only [List.forall_mem_map, mem_toList, mem_attach, true_implies]
  congr 1
  apply propext
  constructor
  · intro h k j hj e he
    have hj' : v = j.val := Sum.inl.inj (Sum.inr.inj hj)
    subst v
    let i : ↥(contacts S j.val) := ⟨⟨k, e⟩, mem_filter.mpr ⟨mem_univ _, j.property, he⟩⟩
    exact (tag k).injective (h i)
  · intro h i
    obtain ⟨_, hs, he⟩ := mem_filter.mp i.property
    exact congrArg (tag i.val.1) (h _ ⟨v, hs⟩ rfl i.val.2 he)

theorem length_hubReads : (hubReads S v).length ≤ 2 * S.base.degree (.inr (.inl v)) := by
  rw [hubReads, length_pairs, List.length_map, length_toList, card_attach]
  apply Nat.mul_le_mul_left
  simp only [contacts, card_filter, Bundled.degree, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs <;> grind

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Surface.Stage Classical

inductive Signal (M r t : ℕ) where
  | key : Symbol (M * t) → Signal M r t
  | front : Wedge r → Signal M r t
  | back : Wedge t → Signal M r t

variable {M r t : ℕ}

abbrev Args (M r t : ℕ) := List (Symbol (M * t)) × (Fin M → Wedge r) × (Fin M → Wedge t)

def symbols (u : Args M r t) : List (Signal M r t) :=
  u.1.map .key ++ List.ofFn (fun j => .front (u.2.1 j)) ++ List.ofFn (fun j => .back (u.2.2 j))

private theorem symbols_injective : Function.Injective (symbols (M := M) (r := r) (t := t)) := by
  rintro ⟨x, a, b⟩ ⟨x', a', b'⟩ h
  unfold symbols at h
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_ofFn, List.length_map] at hl
  obtain ⟨h, hb⟩ := List.append_inj h (by simp only [List.length_append, List.length_ofFn, List.length_map]; omega)
  obtain ⟨hx, ha⟩ := List.append_inj h (by simp only [List.length_map]; omega)
  have hx' := Function.Injective.list_map (fun _ _ he => Signal.key.inj he) hx
  have ha' : a = a' := funext fun i => Signal.front.inj (congrFun (List.ofFn_injective ha) i)
  have hb' : b = b' := funext fun i => Signal.back.inj (congrFun (List.ofFn_injective hb) i)
  exact Prod.ext hx' (Prod.ext ha' hb')

variable {F : Type} [Field F]

def load (f : Label F (M * r) (M * t)) : Program F (Signal M r t) :=
  fun x y => Function.extend symbols
    (fun u => f x y u.1 (Chunk.join u.2.1) (Chunk.join u.2.2)) (fun _ => 0)

theorem load_symbols (f : Label F (M * r) (M * t)) (x y : List Bool) (u : Args M r t) :
    load f x y (symbols u) = f x y u.1 (Chunk.join u.2.1) (Chunk.join u.2.2) :=
  symbols_injective.extend_apply _ _ u

def Signal.first : Signal M r t → Wedge r
  | .front a => a
  | _ => ⟨[], by simp⟩

def Signal.second : Signal M r t → Wedge t
  | .back a => a
  | _ => ⟨[], by simp⟩

def chamber {α : Type} (g : α → Wedge r) (z : List F) : Program F α :=
  fun _ _ u => wick fieldKernel (z.zipWith (fun v s => Surface.modes v (g s)) u).flatten

theorem chamber_eval {α I : Type} (g : α → Wedge r) (h : I → α) (z : I → F)
    (l : List I) (x y : List Bool) :
    chamber g (l.map z) x y (l.map h) = Layout.read z (g ∘ h) l := by
  unfold chamber Layout.read
  congr 1
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.flatten_cons, List.flatMap_cons, ih,
      Function.comp_apply]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral

section
variable {K S : Type} [Field K] [Fintype S] {O : Subring K} (A B C : Raw K S)

private theorem comm_add : (equiv O).r (A + B) (B + A) := by
  refine relabel (Equiv.sumComm _ _) (fun _ => Equiv.sumComm _ _) ?_
  rintro (i | i) s (x | x) <;> rfl

private theorem assoc_add : (equiv O).r ((A + B) + C) (A + (B + C)) := by
  refine relabel (Equiv.sumAssoc _ _ _) (fun _ => Equiv.sumAssoc _ _ _) ?_
  rintro ((i | i) | i) s ((x | x) | x) <;> rfl

private theorem nil_add : (equiv O).r (0 + A) (A) := by
  refine relabel (Equiv.emptySum Empty _) (fun _ => Equiv.emptySum Empty _) ?_
  rintro (i | i)
  · exact i.elim
  rintro s (x | x)
  · exact x.elim
  rfl

private theorem comm_mul : (equiv O).r (A * B) (B * A) := by
  refine relabel (Equiv.prodComm _ _) (fun _ => Equiv.prodComm _ _) ?_
  intro i s x
  exact mul_comm _ _

private theorem assoc_mul : (equiv O).r ((A * B) * C) (A * (B * C)) := by
  refine relabel (Equiv.prodAssoc _ _ _) (fun _ => Equiv.prodAssoc _ _ _) ?_
  intro i s x
  exact mul_assoc _ _ _

private theorem unit_mul : (equiv O).r (1 * A) (A) := by
  refine relabel (Equiv.punitProd _) (fun _ => Equiv.punitProd _) ?_
  intro i s x
  exact one_mul _

private theorem nil_mul : (equiv O).r (0 * A) (0) := by
  refine relabel (Equiv.emptyProd _) (fun _ => Equiv.emptyProd _) ?_
  intro i
  exact i.1.elim

private theorem distrib_left : (equiv O).r (A * (B + C)) (A * B + A * C) := by
  refine relabel (Equiv.prodSumDistrib _ _ _) (fun _ => Equiv.prodSumDistrib _ _ _) ?_
  rintro ⟨i, j | j⟩ s ⟨x, y | y⟩
  · rfl
  · exact mul_zero _
  · exact mul_zero _
  · rfl

end

def ITensor {K : Type} [Field K] (O : Subring K) (S : Type) [Fintype S] :=
  Quotient (equiv O (S := S))

namespace ITensor

variable {K S : Type} [Field K] [Fintype S] {O : Subring K}

def ofRaw (A : Raw K S) : ITensor O S := Quotient.mk _ A

theorem ofRaw_eq {A B : Raw K S} (h : (equiv O).r A B) : ofRaw (O := O) A = ofRaw B :=
  Quotient.sound h

instance : LE (ITensor O S) :=
  ⟨Quotient.lift₂ (fun a b => Restricts O b a) fun _ _ _ _ h g => propext
    ⟨fun t => g.2.trans (t.trans h.1), fun t => g.1.trans (t.trans h.2)⟩⟩

theorem ofRaw_le (A B : Raw K S) : ofRaw (O := O) A ≤ ofRaw B ↔ Restricts O B A := Iff.rfl

instance : PartialOrder (ITensor O S) where
  le := (· ≤ ·)
  le_refl A := Quotient.inductionOn A (fun a => Restricts.refl a)
  le_trans A B C := Quotient.inductionOn₃ A B C fun _ _ _ h g => Restricts.trans g h
  le_antisymm A B := Quotient.inductionOn₂ A B fun _ _ h g => Quotient.sound ⟨g, h⟩

instance : Zero (ITensor O S) := ⟨ofRaw 0⟩
instance : One (ITensor O S) := ⟨ofRaw 1⟩

instance : Add (ITensor O S) :=
  ⟨Quotient.map₂ (· + ·) fun _ _ h _ _ g => ⟨h.1.add g.1, h.2.add g.2⟩⟩

instance : Mul (ITensor O S) :=
  ⟨Quotient.map₂ (· * ·) fun _ _ h _ _ g => ⟨h.1.mul g.1, h.2.mul g.2⟩⟩

theorem ofRaw_add (A B : Raw K S) : ofRaw (O := O) (A + B) = ofRaw A + ofRaw B := rfl
theorem ofRaw_mul (A B : Raw K S) : ofRaw (O := O) (A * B) = ofRaw A * ofRaw B := rfl

private theorem comm_add (A B : ITensor O S) : A + B = B + A :=
  Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Valued.comm_add a b)

private theorem comm_mul (A B : ITensor O S) : A * B = B * A :=
  Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Valued.comm_mul a b)

private theorem distrib_left (A B C : ITensor O S) : A * (B + C) = A * B + A * C :=
  Quotient.inductionOn₃ A B C fun a b c => ofRaw_eq (Valued.distrib_left a b c)

instance : CommSemiring (ITensor O S) where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1
  nsmul := nsmulRec; add_assoc A B C := Quotient.inductionOn₃ A B C fun a b c => ofRaw_eq (Valued.assoc_add a b c); add_comm := comm_add
  zero_add A := Quotient.inductionOn A fun a => ofRaw_eq (Valued.nil_add a); add_zero A := (comm_add A 0).trans (Quotient.inductionOn A fun a => ofRaw_eq (Valued.nil_add a))
  mul_assoc A B C := Quotient.inductionOn₃ A B C fun a b c => ofRaw_eq (Valued.assoc_mul a b c)
  mul_comm := comm_mul
  one_mul A := Quotient.inductionOn A fun a => ofRaw_eq (Valued.unit_mul a)
  mul_one A := (comm_mul A 1).trans (Quotient.inductionOn A fun a => ofRaw_eq (Valued.unit_mul a))
  zero_mul A := Quotient.inductionOn A fun a => ofRaw_eq (Valued.nil_mul a)
  mul_zero A := (comm_mul A 0).trans (Quotient.inductionOn A fun a => ofRaw_eq (Valued.nil_mul a))
  left_distrib := distrib_left
  right_distrib A B C := by rw [comm_mul, distrib_left, comm_mul C A, comm_mul C B]

theorem add_le_add_right (A B C : ITensor O S) : A ≤ B → A + C ≤ B + C :=
  Quotient.inductionOn₃ A B C fun _ _ c h => Restricts.add h (.refl c)

theorem mul_le_mul_left (A B C : ITensor O S) : A ≤ B → C * A ≤ C * B :=
  Quotient.inductionOn₃ A B C fun _ _ c h => Restricts.mul (.refl c) h

end ITensor
end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral Raw

variable {K S U : Type} [Field K] [Fintype S] [Fintype U] [Nonempty S] {O : Subring K}

def Integral {A : Raw K (S ⊕ U)} (O : Subring K) (v : A.Covectors) : Prop :=
  ∀ u y, v u y ∈ O

theorem restricts_pad (A : Raw K (S ⊕ U)) (B : Raw K S) :
    Restricts O A (pad U B) ↔ ∃ v : A.Covectors, Integral O v ∧ Restricts O (A.close v) B := by
  constructor
  · rintro ⟨L, hl, h⟩
    let v : A.Covectors := fun u => L (.inr u) ()
    refine ⟨v, fun u y => hl _ _ _, fun s => L (.inl s), fun s => hl (.inl s), fun x => ?_⟩
    let x' : ∀ s, (pad U B).leg s := Sum.rec x (fun _ => ())
    refine Eq.trans ?_ (close_action A v (fun s => L (.inl s) (x s))).symm
    have hx := h x'
    rw [pad_coeff] at hx
    simp only [Fintype.prod_sum_type] at hx
    exact hx
  · rintro ⟨v, hv, L, hl, h⟩
    refine ⟨Sum.rec L (fun u _ => v u), ?_, fun x => ?_⟩
    · rintro (s | u) x y
      · exact hl s x y
      · exact hv u y
    · refine (pad_coeff B x).trans ((h _).trans ((close_action A v
        (fun s => L s (x (.inl s)))).trans ?_))
      simp only [Fintype.prod_sum_type]
      rfl

theorem pad_restricts (A B : Raw K S) :
    Restricts O (pad U A) (pad U B) ↔ Restricts O A B := by
  classical
  rw [restricts_pad]
  constructor
  · rintro ⟨v, hv, h⟩
    suffices Restricts O A ((pad U A).close v) from this.trans h
    refine ⟨fun s x y => if y = x then weight (∏ u, v u ()) s else 0, ?_, fun x => ?_⟩
    · intro s x y
      have H : (∏ u, v u ()) ∈ O := O.prod_mem fun u _ => hv u ()
      dsimp only [weight]
      split_ifs <;> simp [H]
    · change (∀ s, A.leg s) at x
      change (∑ i : A.term, ∏ s, A.factor i s (x s) * weight ((pad U A).scalar v i) s) = _
      simp [pad_scalar, mul_comm]
  · intro h
    let v : (pad U A).Covectors := fun _ _ => 1
    have he : (equiv O).r ((pad U A).close v) A := by
      refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s x => ?_
      change A.term at i
      change A.factor i s x * weight ((pad U A).scalar v i) s = A.factor i s x
      simp [pad_scalar, weight, v]
    exact ⟨v, fun _ _ => O.one_mem, he.1.trans h⟩

theorem close_add (A B : Raw K (S ⊕ U)) (v : (A + B).Covectors) :
    (equiv O).r ((A + B).close v)
      (A.close (fun u x => v u (.inl x)) + B.close (fun u x => v u (.inr x))) := by
  have hl (i : A.term) :
      (A + B).scalar v (.inl i) = A.scalar (fun u x => v u (.inl x)) i := by
    apply Finset.prod_congr rfl
    intro u _
    change (∑ y : A.leg (.inr u) ⊕ B.leg (.inr u),
      v u y * Sum.elim (A.factor i (.inr u)) (fun _ => 0) y) = _
    simp [Fintype.sum_sum_type]
  have hr (i : B.term) :
      (A + B).scalar v (.inr i) = B.scalar (fun u x => v u (.inr x)) i := by
    apply Finset.prod_congr rfl
    intro u _
    change (∑ y : A.leg (.inr u) ⊕ B.leg (.inr u),
      v u y * Sum.elim (fun _ => 0) (B.factor i (.inr u)) y) = _
    simp [Fintype.sum_sum_type]
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_
  rintro (i | i) s (x | x)
  · exact congrArg (fun a => A.factor i (.inl s) x * weight a s) (hl i)
  · exact zero_mul _
  · exact zero_mul _
  · exact congrArg (fun a => B.factor i (.inl s) x * weight a s) (hr i)

theorem close_mul (A : Raw K S) (B : Raw K (S ⊕ U)) (v : (pad U A * B).Covectors) :
    (equiv O).r ((pad U A * B).close v) (A * B.close (fun u x => v u ((), x))) := by
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_
  rintro ⟨i, j⟩ s ⟨x, y⟩
  have h : (pad U A * B).scalar v (i, j) = B.scalar (fun u z => v u ((), z)) j := by
    apply Finset.prod_congr rfl
    intro u _
    change (∑ z : Unit × B.leg (.inr u), v u z * (1 * B.factor j (.inr u) z.2)) = _
    simp [Fintype.sum_prod_type]
    rfl
  change A.factor i s x * B.factor j (.inl s) y * weight ((pad U A * B).scalar v (i, j)) s = _
  rw [h, mul_assoc]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral Raw

variable {K S : Type} [Field K] [Fintype S] (U : Type) [Fintype U] {O : Subring K}

theorem pad_zero : (equiv O).r (pad U (0 : Raw K S)) 0 := by
  constructor <;>
    exact ⟨fun _ _ _ => 0, fun _ _ _ => O.zero_mem, fun _ => Finset.sum_congr rfl fun i _ => Empty.elim i⟩

theorem pad_one : (equiv O).r (pad U (1 : Raw K S)) 1 := by
  let e (s : S ⊕ U) : (pad U (1 : Raw K S)).leg s ≃ Unit :=
    match s with
    | .inl _ => Equiv.refl Unit
    | .inr _ => Equiv.refl Unit
  refine relabel (Equiv.refl _) e ?_
  rintro i (s | u) x <;> rfl

theorem pad_mul (A B : Raw K S) : (equiv O).r (pad U (A * B)) (pad U A * pad U B) := by
  let e (s : S ⊕ U) : (pad U (A * B)).leg s ≃ (pad U A * pad U B).leg s :=
    match s with
    | .inl s => Equiv.refl (A.leg s × B.leg s)
    | .inr _ => (Equiv.punitProd Unit).symm
  refine relabel (Equiv.refl _) e ?_
  rintro i (s | u) x
  · rfl
  · exact (one_mul (1 : K)).symm

theorem pad_add (A B : Raw K S) : Restricts O (pad U A + pad U B) (pad U (A + B)) := by
  classical
  let L (s : S ⊕ U) : (pad U (A + B)).leg s → (pad U A + pad U B).leg s → K :=
    match s with
    | .inl s => fun (x y : A.leg s ⊕ B.leg s) => if y = x then 1 else 0
    | .inr _ => fun _ _ => 1
  refine ⟨L, ?_, fun x => Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun s _ => ?_⟩
  · rintro (s | u) x y
    · change A.leg s ⊕ B.leg s at x y
      change (if y = x then (1 : K) else 0) ∈ O
      split_ifs <;> simp
    · exact O.one_mem
  change A.term ⊕ B.term at i
  cases s with
  | inl s =>
    have key (z : A.leg s ⊕ B.leg s) (f : A.leg s ⊕ B.leg s → K) :
        f z = ∑ y, (if y = z then (1 : K) else 0) * f y := by simp [ite_mul]
    exact key (x (.inl s)) ((A + B).factor i s)
  | inr u =>
    change 1 = ∑ y : Unit ⊕ Unit, 1 * (pad U A + pad U B).factor i (.inr u) y
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, one_mul]
    cases i
    · exact (add_zero (1 : K)).symm
    · exact (zero_add (1 : K)).symm

namespace ITensor

variable [Nonempty S]

def pad : ITensor O S → ITensor O (S ⊕ U) :=
  Quotient.map (Raw.pad U) fun _ _ h =>
    ⟨(pad_restricts _ _).mpr h.1, (pad_restricts _ _).mpr h.2⟩

theorem pad_ofRaw (A : Raw K S) : pad U (ofRaw (O := O) A) = ofRaw (Raw.pad U A) := rfl

theorem pad_le_ofRaw_iff (s : ITensor O S) (A : Raw K (S ⊕ U)) :
    pad U s ≤ ofRaw A ↔ ∃ v : A.Covectors, Integral O v ∧ s ≤ ofRaw (A.close v) :=
  Quotient.inductionOn s fun a => restricts_pad A a

theorem pad_close_le (A : Raw K (S ⊕ U)) (v : A.Covectors) (h : Integral O v) :
    pad U (ofRaw (O := O) (A.close v)) ≤ ofRaw A :=
  (pad_le_ofRaw_iff U _ A).mpr ⟨v, h, le_rfl⟩

theorem padding : Prices.Padding (pad (O := O) (S := S) U) where
  zero := ofRaw_eq (pad_zero U)
  one := ofRaw_eq (pad_one U)
  le_iff s t := Quotient.inductionOn₂ s t fun a b => pad_restricts b a
  mul s t := Quotient.inductionOn₂ s t fun a b => ofRaw_eq (pad_mul U a b)
  pad_add_le s t := Quotient.inductionOn₂ s t fun a b => pad_add U a b
  split {s x y} := by
    refine Quotient.inductionOn₂ x y fun A B h => ?_
    obtain ⟨v, hi, hv⟩ := (pad_le_ofRaw_iff U s (A + B)).mp h
    rw [ofRaw_eq (close_add _ _ v), ofRaw_add] at hv
    exact ⟨_, _, pad_close_le U A _ (fun t z => hi t (.inl z)),
      pad_close_le U B _ (fun t z => hi t (.inr z)), hv⟩
  factor {s a x} := by
    refine Quotient.inductionOn₂ a x fun A B h => ?_
    obtain ⟨v, hi, hv⟩ := (pad_le_ofRaw_iff U s (Raw.pad U A * B)).mp h
    rw [ofRaw_eq (close_mul _ _ v), ofRaw_mul] at hv
    exact ⟨_, pad_close_le U B _ (fun t z => hi t ((), z)), hv⟩

end ITensor
end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Spectral

variable {K S U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype U] {O : Subring K}

theorem zero_le (A : ITensor O S) : 0 ≤ A := by
  refine Quotient.inductionOn A fun a => ?_
  exact ⟨fun _ x => x.elim, fun _ x => x.elim, fun x => (x (Classical.arbitrary S)).elim⟩

theorem ofRaw_eq_zero (A : Raw K S) : ofRaw (O := O) A = 0 ↔ ∀ x, A.coeff x = 0 := by
  constructor
  · intro h
    have h' : Restricts O 0 A := h.le
    exact (Raw.zero_restricts_iff A).mp h'.forget
  · intro h
    apply le_antisymm _ (zero_le _)
    refine ⟨fun _ _ _ => 0, fun _ _ _ => O.zero_mem, fun x => ?_⟩
    exact (h x).trans (Finset.sum_eq_zero fun i _ => Empty.elim i).symm

def scalar (O : Subring K) (S : Type) [Fintype S] [Nonempty S] (c : K) : ITensor O S :=
  ofRaw (Raw.ofTable (fun _ => Unit) (fun _ => c))

theorem scalar_one : scalar O S 1 = 1 := by
  apply ofRaw_eq
  refine equiv_coeff (fun _ => Equiv.refl Unit) fun x => ?_
  erw [Raw.coeff_ofTable]
  change 1 = ∑ _ : Unit, ∏ _ : S, (1 : K)
  simp

theorem scalar_mul (c d : K) : scalar O S (c * d) = scalar O S c * scalar O S d := by
  apply ofRaw_eq
  refine equiv_coeff (fun _ => (Equiv.punitProd Unit).symm) fun x => ?_
  erw [Raw.coeff_mul, Raw.coeff_ofTable, Raw.coeff_ofTable, Raw.coeff_ofTable]

theorem pad_scalar (c : K) : pad U (scalar O S c) = scalar O (S ⊕ U) c := by
  apply ofRaw_eq
  let e (s : S ⊕ U) : (Raw.pad U (Raw.ofTable (fun _ : S => Unit) (fun _ => c))).leg s ≃ Unit :=
    match s with
    | .inl _ => Equiv.refl Unit
    | .inr _ => Equiv.refl Unit
  refine equiv_coeff e fun x => ?_
  erw [Raw.pad_coeff, Raw.coeff_ofTable, Raw.coeff_ofTable]

theorem scalar_coeff (A : Raw K S) (x : ∀ s, A.leg s) :
    scalar O S (A.coeff x) ≤ ofRaw A :=
  Restricts.pullback (fun s _ => x s) (fun y => Raw.coeff_ofTable _ _ y)

theorem positive_scalar (f : ITensor O S →+* ℝ) (hf : Monotone f) (c : K) (h : c ≠ 0) :
    0 < f (scalar O S c) := by
  apply lt_of_le_of_ne
  · simpa using hf (zero_le (scalar O S c))
  intro hz
  have he := congrArg f (scalar_mul (S := S) (O := O) c c⁻¹)
  rw [mul_inv_cancel₀ h, scalar_one, map_one, map_mul, ← hz, zero_mul] at he
  exact one_ne_zero he

theorem lower_bound (f : ITensor O S →+* ℝ) (hf : Monotone f)
    (A : ITensor O (S ⊕ U)) (hA : A ≠ 0) : ∃ B, pad U B ≤ A ∧ 0 < f B := by
  revert hA
  refine Quotient.inductionOn A fun a ha => ?_
  obtain ⟨x, hx⟩ := not_forall.mp fun he => ha ((ofRaw_eq_zero a).mpr he)
  exact ⟨scalar O S (a.coeff x), by rw [pad_scalar]; exact scalar_coeff a x,
    positive_scalar f hf _ hx⟩

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Spectral

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]
  (O : Subring K) (X : S → Type) [∀ s, Fintype (X s)]

def table (f : (∀ s, X s) → K) : ITensor O S := ofRaw (Raw.ofTable X f)

theorem table_coeff (A : Raw K S) : table O A.leg A.coeff = ofRaw A :=
  ofRaw_eq (equiv_coeff (fun _ => Equiv.refl _) (Raw.coeff_ofTable _ _))

theorem table_zero : table O X 0 = 0 :=
  (ofRaw_eq_zero _).mpr (fun x => Raw.coeff_ofTable _ _ x)

theorem table_add (f g : (∀ s, X s) → K) : table O X (f + g) ≤ table O X f + table O X g := by
  classical
  let P := Raw.ofTable X f
  let Q := Raw.ofTable X g
  let R := Raw.ofTable X (f + g)
  let L (s : S) (x : X s) (y : X s ⊕ X s) := if Sum.elim id id y = x then (1 : K) else 0
  refine ⟨L, ?_, fun x => ?_⟩
  · intro s x y
    change X s at x
    change X s ⊕ X s at y
    unfold L
    split_ifs <;> simp
  · change ∀ s, X s at x
    change R.coeff x = (P + Q).applyLocal (B := R) L x
    erw [Raw.applyLocal_add, Raw.coeff_ofTable]
    have hs (t : (∀ s, X s) → K) :
        (Raw.ofTable X t).applyLocal (B := R)
          (fun s (a b : X s) => if b = a then 1 else 0) x = t x := by
      let T := Raw.ofTable X t
      change (∑ i : T.term, ∏ s, ∑ y : X s, (if y = x s then (1 : K) else 0) * T.factor i s y) = _
      have step (s : S) (q : X s → K) : (∑ y, (if y = x s then (1 : K) else 0) * q y) = q (x s) := by
        simp [ite_mul]
      refine (Finset.sum_congr rfl (fun i _ => Finset.prod_congr rfl (fun s _ => step s _))).trans ?_
      exact Raw.coeff_ofTable _ t x
    exact congrArg₂ (· + ·) (hs f).symm (hs g).symm

open Classical in
theorem table_single (c : K) (a : ∀ s, X s) :
    table O X (fun x => if x = a then c else 0) ≤ scalar O S c := by
  classical
  let C := Raw.ofTable (fun _ : S => Unit) (fun _ => c)
  let L (s : S) (x : X s) (_ : Unit) : K := if x = a s then 1 else 0
  refine ⟨L, ?_, fun x => ?_⟩
  · intro s x y
    change X s at x
    unfold L
    split_ifs <;> simp
  · change ∀ s, X s at x
    rw [Raw.coeff_ofTable]
    change _ = ∑ i : C.term, ∏ s, ∑ y : Unit, L s (x s) y * C.factor i s y
    by_cases h : x = a
    · subst x
      simp only [↓reduceIte, L, one_mul]
      have e := (Raw.coeff_ofTable (fun _ : S => Unit) (fun _ => c) (fun _ => ())).symm
      refine e.trans (Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun s _ => ?_)
      exact (Fintype.sum_unique (fun x : Unit => C.factor i s x)).symm
    · obtain ⟨s, hs⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.prod_eq_zero (Finset.mem_univ s) ?_
      simp [L, hs]

theorem table_bound (f : (∀ s, X s) → K) (B : ITensor O S) (h : ∀ i, scalar O S (f i) ≤ B) :
    ∃ n : ℕ, table O X f ≤ B * (n : ITensor O S) := by
  classical
  let part (t : Finset (∀ s, X s)) (x : ∀ s, X s) := if x ∈ t then f x else 0
  have g (t : Finset (∀ s, X s)) : table O X (part t) ≤ B * (t.card : ITensor O S) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [show part ∅ = 0 by ext; simp [part], table_zero]
      exact zero_le _
    | @insert i t hi ih =>
      let v (x : ∀ s, X s) := if x = i then f i else 0
      have he : part (insert i t) = part t + v := by
        ext x
        by_cases h : x = i <;> simp [part, v, h, hi]
      have succ (T : Type 1) [CommSemiring T] (X : T) (n : ℕ) :
          X * ((n + 1 : ℕ) : T) = X * n + X := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [he, Finset.card_insert_of_notMem hi, succ]
      refine (table_add _ _ _ _).trans ((add_le_add_right _ _ _ ih).trans ?_)
      have hv : table O X v ≤ B := (table_single O X _ _).trans (h i)
      rw [add_comm _ (table O X v), add_comm _ B]
      exact add_le_add_right _ _ _ hv
  have hv := g Finset.univ
  rw [show part Finset.univ = f by ext; simp [part]] at hv
  exact ⟨_, hv⟩

theorem upper_bound {U : Type} [Fintype U] (A : ITensor O (S ⊕ U)) :
    ∃ (s : ITensor O S) (n : ℕ), A ≤ pad U s * n := by
  classical
  refine Quotient.inductionOn A fun a => ?_
  let L (i : ∀ s, a.leg s) := scalar O S (a.coeff i)
  let B := ∑ i, L i
  have hb (i : ∀ s, a.leg s) : L i ≤ B := by
    unfold B
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simpa only [zero_add] using add_le_add_right _ _ (L i)
      (zero_le (∑ j ∈ Finset.univ.erase i, L j))
  have hu i : scalar O (S ⊕ U) (a.coeff i) ≤ pad U B := by
    rw [← pad_scalar]
    exact ((padding U).le_iff _ _).mpr (hb i)
  obtain ⟨n, hn⟩ := table_bound O a.leg a.coeff (pad U B) hu
  rw [table_coeff] at hn
  exact ⟨B, n, hn⟩

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor

variable {K S U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype U] {O : Subring K}

theorem extensionData (f : ITensor O S →+* ℝ) (hf : Monotone f) :
    Prices.ExtensionData (pad U) f :=
  ⟨padding U, hf, add_le_add_right, mul_le_mul_left, zero_le, lower_bound f hf, upper_bound O⟩

theorem extension_iff {I : Type*} (f : ITensor O S →+* ℝ) (hf : Monotone f)
    (X : I → ITensor O (S ⊕ U)) (p : I → ℝ) :
    (∃ g : ITensor O (S ⊕ U) →+* ℝ, Monotone g ∧
      (∀ B, g (pad U B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ B, pad U B ≤ (w.map X).prod → f B ≤ (w.map p).prod :=
  (extensionData f hf).extension_iff X p

theorem assisted_minimum (f : ITensor O S →+* ℝ) (hf : Monotone f) (A : ITensor O (S ⊕ U)) :
    IsLeast {r | ∃ g : ITensor O (S ⊕ U) →+* ℝ,
      Monotone g ∧ (∀ B, g (pad U B) = f B) ∧ g A = r} (Prices.assisted (pad U) f A) :=
  (extensionData f hf).assisted_minimum A

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end
end

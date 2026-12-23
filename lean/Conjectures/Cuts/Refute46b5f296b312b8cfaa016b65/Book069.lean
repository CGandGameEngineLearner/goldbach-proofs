import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book065
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book067
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Chain.Frame
open scoped Classical

variable {F : Type} (S : Scheme F)

abbrev terminal (e : ℕ) := Format.pair .bit (.pair .bit (.pair (.addr 3) (.addr (1 + e))))

abbrev script := Format.pair .bit (.pair (.pair (.addr S.ℓ) (.addr S.k)) (.vec (1 + S.e) (terminal S.e)))

theorem script_width : (script S).width = 1 + ((S.ℓ + S.k) + 2 ^ (1 + S.e) * (1 + (1 + (3 + (1 + S.e))))) := by
  simp only [script, terminal, Format.width_pair, Format.width_addr, Format.width_vec]
  rw [Format.width_bit, Format.width_addr]

abbrev Script := (script S).obj

namespace Script
variable {S} (a : Script S)

def vacant (S : Scheme F) : Script S := (false, (0, 0), fun _ => (false, false, 0, 0))

def dir {e : ℕ} (j : B (1 + e)) := ((pair e).symm j).1

def channel {e : ℕ} (j : B (1 + e)) := ((pair e).symm j).2

def size (i : B (1 + S.e)) :=
  if (a.2.2 i).1 then (S.decode a.2.1.1).width a.2.1.2 (channel i) else 0

def peer (i : B (1 + S.e)) : Option (B 3 × B 0 × B (1 + S.e)) :=
  if (a.2.2 i).2.1 then some ((a.2.2 i).2.2.1, 0, (a.2.2 i).2.2.2) else none

def read (z : ∀ i, Fin (size a i) → Bool) (j : B (1 + S.e)) (n : ℕ) :=
  if h : n < size a j then z j ⟨n, h⟩ else false

variable [Field F]

def test (z : B (1 + S.e) → ℕ → Bool) : F :=
  let p := S.decode a.2.1.1
  let k := a.2.1.2
  if a.1 then p.value k (fun j i => z (pair S.e (p.direction k j, j)) i.val)
  else if ∀ j n, n < size a (pair S.e (true, j)) →
    z (pair S.e (true, j)) n = z (pair S.e (false, j)) n then 1 else 0

def pattern : Assembly.Pattern F 3 0 (1 + S.e) where
  width _ := size a
  direction _ := dir
  peer _ := peer a
  value _ z := test a (read a z)

abbrev scheme (S : Scheme F) (m h : ℕ) : Scheme F :=
  ⟨m, 3, h, 0, 1 + S.e, (script S).width, fun i => pattern ((script S).serial.symm i)⟩

end Script

namespace Chain.Frame
variable [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame) {S} {r : S.format.obj} (p : S.Presentation r G)
  (index : V → V → B 3)

def token (v : G.V) : B S.ℓ × B S.k :=
  let t := p.vertex v
  ((r t.1).2 t.2.1, t.2.2)

def entry (v : V) (j : B (1 + S.e)) : (terminal S.e).obj :=
  if h : ∃ q, f.mark p q = (v, j) then
    match (opposite (C.graph) h.choose).map (f.mark p) with
    | some (w, i) => (true, true, index v w, i)
    | none => (true, false, 0, 0)
  else (false, false, 0, 0)

def encode (v : V) : Script S :=
  (decide (v ∈ Set.range C.owner), Function.extend C.owner (token p) (fun _ => (0, 0)) (f.root v),
    f.entry p index v)

theorem token_eq (v : V) (u : G.V) (hu : f.root v = C.owner u) :
    (f.encode p index v).2.1 = token p u := by
  unfold encode
  rw [hu, f.one.extend_apply]

theorem entry_eq (hd : p.Directed) (q : ((C.graph)).End) :
    f.entry p index (((C.graph)).station q) (f.lane p q) =
      match (opposite (C.graph) q).map (f.mark p) with
      | some (w, i) => (true, true, index (((C.graph)).station q) w, i)
      | none => (true, false, 0, 0) := by
  have h : ∃ z, f.mark p z = (((C.graph)).station q, f.lane p q) := ⟨q, rfl⟩
  rw [entry, dite_eq_left h, f.contacts p hd (q' := q) h.choose_spec]

theorem marked (v : V) (j : B (1 + S.e)) :
    (f.entry p index v j).1 = true ↔ ∃ q, f.mark p q = (v, j) := by
  unfold entry
  split
  · rename_i h
    split <;> exact iff_of_true rfl h
  · exact iff_of_false Bool.false_ne_true (by assumption)

theorem old_at (q : ((C.graph)).End) : (f.old p q).1.1 = p.vertex (G.station (f.ref q)) := by
  unfold old
  obtain ⟨⟨u, i⟩, he⟩ := G.portEquiv.surjective (f.ref q)
  rw [← he, Scheme.Seating.ends_at, G.station_port]; rfl

theorem dir_lane (q : ((C.graph)).End) : Script.dir (f.lane p q) = q.isRight :=
  congrArg Prod.fst ((pair S.e).symm_apply_apply _)

theorem length (q : ((C.graph)).End) :
    Script.size (f.encode p index (((C.graph)).station q)) (f.lane p q) = S.width r (f.old p q).1 := by
  have active := (f.marked p index _ _).mpr ⟨q, rfl⟩
  change ((f.encode p index (((C.graph)).station q)).2.2 (f.lane p q)).1 = true at active
  rw [Script.size, ite_eq_left active, f.token_eq p index _ _ (f.anchor q)]
  unfold Scheme.width Scheme.pattern token
  rw [old_at]
  simp only [Script.channel, lane, Equiv.symm_apply_apply]

theorem ordinal (q : ((C.graph)).End) :
    f.offset p q < Script.size (f.encode p index (((C.graph)).station q)) (f.lane p q) := by
  rw [length]; exact (f.old p q).2.isLt

theorem used (hd : p.Directed) (v : V) (j : B (1 + S.e)) (n : ℕ)
    (hn : n < Script.size (f.encode p index v) j) :
    ∃ q, f.mark p q = (v, j) ∧ f.offset p q = n := by
  have ha : (f.entry p index v j).1 = true := by
    by_contra h
    simp [Script.size, encode, h] at hn
  obtain ⟨q, hq⟩ := (f.marked p index v j).mp ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
  rw [length] at hn
  exact f.covers p hd q n hn

theorem peer_used {v : V} {j : B (1 + S.e)}
    (hn : Script.peer (f.encode p index v) j ≠ none) : ∃ q, f.mark p q = (v, j) := by
  by_contra h
  simp [Script.peer, encode, entry, h] at hn

end Chain.Frame
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain.Frame
open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame) {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)
  (index : V → V → B 3)

theorem lane_pass (t : C.Turn) (b : Bool) :
    f.lane p (C.relay t b) = pair S.e (b, (p.toSeating.ends (f.fromTurn t)).1.2) := by
  rw [lane, C.side_relay t b, old, pass]

theorem offset_pass (t : C.Turn) (b : Bool) :
    f.offset p (C.relay t b) = (p.toSeating.ends (f.fromTurn t)).2.val := by
  rw [offset, old, pass]

def listener (z : B (1 + S.e) → ℕ → Bool) (q : ((C.graph)).End) := z (f.lane p q) (f.offset p q)

private theorem relay_test (hd : p.Directed) (v : V) (hv : v ∉ Set.range C.owner)
    (z : B (1 + S.e) → ℕ → Bool) :
    (∀ j n, n < Script.size (f.encode p index v) (pair S.e (true, j)) →
      z (pair S.e (true, j)) n = z (pair S.e (false, j)) n) ↔
    ∀ t, C.joint t = v → f.listener p z (C.relay t true) = f.listener p z (C.relay t false) := by
  constructor
  · intro hs t ht
    have hn := f.ordinal p index (C.relay t true)
    rw [C.station_relay, ht, lane_pass, offset_pass] at hn
    simp only [listener, lane_pass, offset_pass]
    exact hs _ _ hn
  · intro hs j n hn
    obtain ⟨q, hq, hm⟩ := f.used p index hd v _ _ hn
    obtain ⟨he, hl⟩ := Prod.mk.inj hq
    rcases C.cases_end q with ⟨i, rfl⟩|⟨t, b, rfl⟩
    · exact (hv ⟨_, (C.station_original i).symm.trans he⟩).elim
    rw [C.station_relay] at he
    rw [lane_pass] at hl
    rw [offset_pass] at hm
    obtain ⟨_, hj⟩ := Prod.mk.inj ((pair _).injective hl)
    simpa only [listener, lane_pass, offset_pass, hj, hm] using hs t he

theorem eval_script (hd : p.Directed) (v : V) (z : B (1 + S.e) → ℕ → Bool) :
    Script.test (f.encode p index v) z = value (C.graph) v (f.listener p z) := by
  rw [C.test]
  by_cases hv : v ∈ Set.range C.owner
  · obtain ⟨u, rfl⟩ := hv
    have no (t : C.Turn) : C.joint t ≠ C.owner u := by
      intro he; exact f.away t (he.symm ▸ f.fix u)
    have empty (t : C.Turn) (ht : C.joint t = C.owner u) :
        f.listener p z (C.relay t true) = f.listener p z (C.relay t false) := (no t ht).elim
    rw [ite_eq_left empty, mul_one, prod_eq_single (⟨u, rfl⟩ : {w // C.owner w = C.owner u})]
    · have yes : (f.encode p index (C.owner u)).1 = true := decide_eq_true ⟨u, rfl⟩
      rw [Script.test, ite_eq_left yes, token_eq _ _ _ _ _ (f.fix u)]
      let a : S.LocalPin r (p.vertex u) → Bool := fun i =>
        z (pair S.e (S.direction r (p.vertex u, i.1), i.1)) i.2.val
      change S.table r (p.vertex u) a = _
      rw [p.sample]
      apply congrArg (Transcript.sample (G.table u))
      funext i
      change a (p.pin u i) = f.listener p z (C.original (G.portEquiv ⟨u, i⟩))
      rw [listener, lane, offset, C.side_original, old, orig, ← hd, Scheme.Seating.ends_at]
      rfl
    · exact fun i _ hi => (hi (Subtype.ext (f.one i.property))).elim
    · simp
  · have no : ¬(f.encode p index v).1 = true := by simpa [encode] using hv
    have eq : (∏ w : {w // C.owner w = v}, value G w (f.listener p z ∘ C.original)) = 1 :=
      prod_eq_one fun i _ => (hv ⟨i.val, i.property⟩).elim
    rw [eq, one_mul, Script.test, ite_eq_right no]
    exact if_congr (f.relay_test p index hd v hv z) rfl rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain.Frame
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame) {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)
  {m h : ℕ} (out : (Script.scheme S m h).format.obj)

structure Written where
  vertex : V ↪ ((Script.scheme S m h)).Vtx
  index : V → V → B 3
  dir : p.Directed
  code : ∀ v, ((Script.scheme S m h)).pattern out (vertex v) = Script.pattern (f.encode p index v)
  idle : ∀ v ∉ Set.range vertex, ((Script.scheme S m h)).pattern out v = Script.pattern (Script.vacant S)
  nav : ∀ (i : C.Edge) (b : Bool),
    let v := endpoint (C.graph) i b
    let w := endpoint (C.graph) i (!b)
    ((out (vertex v).1).1 (index v w), (vertex v).2.1, 0) = vertex w

namespace Written
variable {f p out} (a : Written f p out)

def span (q : ((C.graph)).End) : ((Script.scheme S m h)).Span := (a.vertex (((C.graph)).station q), f.lane p q)

theorem width (v : V) (j : B (1 + S.e)) :
    ((Script.scheme S m h)).width out (a.vertex v, j) = Script.size (f.encode p a.index v) j := by
  unfold Scheme.width; rw [a.code]; rfl

theorem size (q : ((C.graph)).End) : ((Script.scheme S m h)).width out (a.span q) = S.width r (f.old p q).1 := by
  unfold span; rw [width, Chain.Frame.length]

theorem side (q : ((C.graph)).End) : ((Script.scheme S m h)).direction out (a.span q) = q.isRight := by
  unfold span Scheme.direction; rw [a.code]
  exact f.dir_lane p q

def address (v : V) (i : ((C.graph)).Port v) : ((Script.scheme S m h)).LocalPin out (a.vertex v) :=
  let e := ((C.graph)).portEquiv ⟨v, i⟩
  ⟨f.lane p e, ⟨f.offset p e, by
    rw [a.width]
    exact (f.ordinal p a.index e).trans_eq (congrArg (fun w => Script.size (f.encode p a.index w) (f.lane p e)) (((C.graph)).station_port ⟨v, i⟩))⟩⟩

theorem bijective (v : V) : Function.Bijective (a.address v) := by
  constructor
  · intro i j he
    have ht : ((C.graph)).portEquiv ⟨v, i⟩ = ((C.graph)).portEquiv ⟨v, j⟩ := by
      apply f.mark_inj p _ (congrArg (fun z => z.2.val) he)
      refine Prod.ext ?_ (congrArg Sigma.fst he)
      exact (((C.graph)).station_port ⟨v, i⟩).trans (((C.graph)).station_port ⟨v, j⟩).symm
    exact eq_of_heq (Sigma.mk.inj (((C.graph)).portEquiv.injective ht)).2
  · rintro ⟨j, n⟩
    obtain ⟨e, he, hn⟩ := f.used p a.index a.dir v j n.val (n.isLt.trans_eq (a.width v j))
    obtain ⟨hv, hj⟩ := Prod.mk.inj he
    obtain ⟨⟨u, i⟩, rfl⟩ := ((C.graph)).portEquiv.surjective e
    rw [Diagram.station_port] at hv
    change u = v at hv
    subst u
    exact ⟨i, Sigma.ext hj ((Fin.heq_ext_iff (congrArg (fun j => ((Script.scheme S m h)).width out (a.vertex v, j)) hj)).mpr hn)⟩

private theorem eval_pattern (b : Script S) (q : Assembly.Pattern F 3 0 (1 + S.e)) (hq : q = Script.pattern b)
    (j : B 0) (x : ∀ i, Fin (q.width j i) → Bool) :
    q.value j x = Script.test b (fun i n => if h : n < q.width j i then x i ⟨n, h⟩ else false) :=
  by subst q; rfl

def seating : ((Script.scheme S m h)).Seating out (C.graph) where
  vertex := a.vertex
  pin v := Equiv.ofBijective _ (a.bijective v)
  cover q := by
    by_contra hv
    have hn := Nat.zero_lt_of_lt q.2.isLt
    unfold Scheme.width at hn
    rw [a.idle _ hv] at hn
    exact Nat.not_lt_zero _ hn
  sample v x := by
    let z (i : B (1 + S.e)) (n : ℕ) :=
      if t : n < ((Script.scheme S m h)).width out (a.vertex v, i) then x ⟨i, ⟨n, t⟩⟩ else false
    have hw : ((Script.scheme S m h)).table out (a.vertex v) x = Script.test (f.encode p a.index v) z :=
      eval_pattern _ _ (a.code v) _ (fun i j => x ⟨i, j⟩)
    rw [hw, f.eval_script p a.index a.dir]
    apply congrArg (Transcript.sample (((C.graph)).table v))
    funext i
    change z (a.address v i).1 (a.address v i).2.val = x (a.address v i)
    unfold z
    rw [dite_eq_left (a.address v i).2.isLt]
  vacant v hv x := by
    unfold Scheme.table
    rw [eval_pattern _ _ (a.idle v hv)]
    simp [Script.test, Script.vacant, Script.size]

theorem ends (q : ((C.graph)).End) :
    (a.seating.ends q).1 = a.span q ∧ (a.seating.ends q).2.val = f.offset p q := by
  obtain ⟨⟨v, i⟩, rfl⟩ := ((C.graph)).portEquiv.surjective q
  rw [Scheme.Seating.ends_at, span, Diagram.station_port]
  exact ⟨rfl, rfl⟩

end Written
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Written
open Coloring Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} {f : C.Frame} {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G}
  {m h : ℕ} {out : (Script.scheme S m h).format.obj} (a : Written f p out)

theorem peer (q : ((C.graph)).End) : ((Script.scheme S m h)).peer out (a.span q) = (opposite (C.graph) q).map a.span := by
  unfold Scheme.peer span
  rw [a.code]
  change (Script.peer (f.encode p a.index (((C.graph)).station q)) (f.lane p q)).map _ = _
  let pin (v : (terminal S.e).obj) : Option (B 3 × B 0 × B (1 + S.e)) :=
    if v.2.1 then some (v.2.2.1, 0, v.2.2.2) else none
  change (pin (f.entry p a.index (((C.graph)).station q) (f.lane p q))).map _ = _
  rw [f.entry_eq p a.index a.dir q]
  rcases either q with ⟨i, rfl⟩|⟨e, b, rfl⟩
  · cases i <;> rfl
  rw [opposite_tip]
  change some (((out (a.vertex (((C.graph)).station (tip (C.graph) e b))).1).1
      (a.index (((C.graph)).station (tip (C.graph) e b)) (((C.graph)).station (tip (C.graph) e (!b)))),
      (a.vertex (((C.graph)).station (tip (C.graph) e b))).2.1, 0), _) =
      some (a.vertex (((C.graph)).station (tip (C.graph) e (!b))), _)
  rw [station_tip, station_tip, a.nav]
  rfl

private theorem source {q : ((Script.scheme S m h)).Span} (he : ((Script.scheme S m h)).peer out q ≠ none) :
    ∃ z, a.span z = q := by
  obtain ⟨v, j⟩ := q
  unfold Scheme.peer at he
  by_cases hv : v ∈ Set.range a.vertex
  · obtain ⟨z, rfl⟩ := hv
    rw [a.code] at he
    have hj : Script.peer (f.encode p a.index z) j ≠ none := by
      intro ht
      apply he
      change (Script.peer (f.encode p a.index z) j).map _ = none
      rw [ht]; rfl
    obtain ⟨q, hq⟩ := f.peer_used p a.index hj
    exact ⟨q, congrArg (fun t => (a.vertex t.1, t.2)) hq⟩
  · rw [a.idle _ hv] at he
    exact (he rfl).elim

theorem internal_size (e : C.Edge) (b : Bool) :
    ((Script.scheme S m h)).width out (a.span (tip (C.graph) e b)) = S.width r (p.wirePin e.1 false).1 := by
  rw [a.size, old_tip]
  cases f.leg e b
  · rfl
  · exact (p.proper _ _ (p.internal _).1).2.1.symm

theorem offset_tip (e : C.Edge) (b : Bool) :
    f.offset p (tip (C.graph) e b) = (p.wirePin e.1 false).2.val := by
  rw [offset, old_tip]
  cases f.leg e b
  · rfl
  · exact (p.internal _).2.symm

include a in
theorem proper : ((Script.scheme S m h)).Proper out := by
  intro i j he
  obtain ⟨q, rfl⟩ := a.source (q := i) (by rw [he]; simp)
  rw [peer] at he
  rcases either q with ⟨k, rfl⟩|⟨e, b, rfl⟩
  · cases k <;> cases he
  rw [opposite_tip, Option.map_some, Option.some.injEq] at he
  subst j
  rw [peer, opposite_tip, Bool.not_not, a.internal_size, a.internal_size, a.side, a.side, side_tip, side_tip]
  exact ⟨rfl, rfl, by cases b <;> decide⟩

def presentation : ((Script.scheme S m h)).Presentation out (C.graph) where
  toSeating := a.seating
  proper := a.proper
  internal e := by
    change ((Script.scheme S m h)).Joins out (a.seating.ends (tip (C.graph) e false)) (a.seating.ends (tip (C.graph) e true))
    constructor
    · rw [(a.ends _).1, (a.ends _).1, peer, opposite_tip]; rfl
    · rw [(a.ends _).2, (a.ends _).2, offset_tip, offset_tip]
  input i := by rw [(a.ends _).1, peer]; rfl
  output i := by rw [(a.ends _).1, peer]; rfl

theorem directed : a.presentation.Directed := by
  intro t
  exact (congrArg (((Script.scheme S m h)).direction out) (a.ends t).1).trans (a.side t)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Written
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
open BatchDescent.Phase

structure Size where
  m : ℕ
  V : ℕ
  k : ℕ
  m' : ℕ
  V' : ℕ
  k' : ℕ
  p : ℕ
  l : ℕ
  n : ℕ
  W : ℕ
  w : ℕ
  v : ℕ

namespace Size
variable (i : Size)
abbrev outer := 1000 + i.W + i.k + i.k'
abbrev short := 1000 + i.W + i.k + i.k' + i.p + i.l + i.n
abbrev long := i.short + i.m + i.m' + i.w + i.v
abbrev hosts := 2 ^ i.m + 2 ^ i.m'
abbrev links := i.hosts * 2 ^ i.p
abbrev slots := i.links * 2 ^ i.n
abbrev volume := i.V + i.V'
abbrev q := max i.k i.k'
abbrev height := PeerLayout.height i.m i.k i.m' i.k' i.p
abbrev bound (s : ℕ) := i.links * i.long ^ s + i.slots * i.short ^ s

theorem outer_two : 2 ≤ i.outer := by unfold outer; omega
theorem outer_le : i.outer ≤ i.short := by unfold outer short; omega
theorem two : 2 ≤ i.short := by unfold short; omega
theorem le_long : i.short ≤ i.long := by unfold long; omega
theorem two_long : 2 ≤ i.long := i.two.trans i.le_long

end Size

abbrev Short := Poly Size.short
abbrev Long := Poly Size.long
def Work (f : Size → ℕ) := ∃ s : ℕ, ∀ i, f i ≤ i.bound s

variable {f g : Size → ℕ}
theorem Short.long (h : Short f) : Long f := h.grow Size.le_long

theorem num (s : ℕ) : Short (fun _ => s) := Poly.const Size.two s
theorem k : Short Size.k := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem k' : Short Size.k' := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem q : Short Size.q := (k.add k').mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
theorem p : Short Size.p := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem l : Short Size.l := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem n : Short Size.n := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem rate : Short Size.W := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem m : Long Size.m := Poly.of_le Size.two_long (fun i => by unfold Size.long; omega)
theorem m' : Long Size.m' := Poly.of_le Size.two_long (fun i => by unfold Size.long; omega)
theorem w : Long Size.w := Poly.of_le Size.two_long (fun i => by unfold Size.long; omega)
theorem v : Long Size.v := Poly.of_le Size.two_long (fun i => by unfold Size.long; omega)

namespace Work

theorem mono (hf : Work f) (h : ∀ i, g i ≤ f i) : Work g :=
  let ⟨s, hs⟩ := hf
  ⟨s, fun i => (h i).trans (hs i)⟩

theorem add (hf : Work f) (hg : Work g) : Work (fun i => f i + g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨max s t + 1, fun i => (Nat.add_le_add (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.two_long ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.two ..))

theorem mul (hf : Work f) (hg : Short g) : Work (fun i => f i * g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg.bound
  refine ⟨s + t, fun i => (Nat.mul_le_mul (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_mul, mul_assoc i.links, mul_assoc i.slots, pow_add, pow_add]
  gcongr
  exact i.le_long

theorem scale (hf : Work f) (hg : Short g) : Work (fun i => g i * f i) :=
  (hf.mul hg).mono fun _ => (mul_comm ..).le

theorem links (hf : Long f) : Work (fun i => i.links * f i) :=
  let ⟨s, hs⟩ := hf.bound
  ⟨s, fun i => (Nat.mul_le_mul_left _ (hs i)).trans (Nat.le_add_right ..)⟩

theorem slots : Work Size.slots := ⟨0, fun i => by simp only [Size.bound, pow_zero, mul_one]; omega⟩
end Work

abbrev Outer := Poly Size.outer

theorem outer_num (s : ℕ) : Outer (fun _ => s) := Poly.const Size.outer_two s
theorem outer_k : Outer Size.k := Poly.of_le Size.outer_two (fun i => by unfold Size.outer; omega)
theorem outer_k' : Outer Size.k' := Poly.of_le Size.outer_two (fun i => by unfold Size.outer; omega)
theorem outer_q : Outer Size.q :=
  (outer_k.add outer_k').mono fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
theorem outer_rate : Outer Size.W := Poly.of_le Size.outer_two (fun i => by unfold Size.outer; omega)

def Heavy (f : Size → ℕ) := ∃ s : ℕ, ∀ i, f i ≤ i.bound s + i.volume * i.outer ^ s

theorem Work.heavy (h : Work f) : Heavy f :=
  let ⟨s, hs⟩ := h
  ⟨s, fun i => (hs i).trans (Nat.le_add_right ..)⟩

namespace Heavy
theorem mono (hf : Heavy f) (h : ∀ i, g i ≤ f i) : Heavy g :=
  let ⟨s, hs⟩ := hf
  ⟨s, fun i => (h i).trans (hs i)⟩

theorem add (hf : Heavy f) (hg : Heavy g) : Heavy (fun i => f i + g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨max s t + 1, fun i => (Nat.add_le_add (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_add_add_comm, add_add_add_comm (i.links * _ ^ s), ← mul_add, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.two_long ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.two ..)))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.outer_two ..))

theorem mul (hf : Heavy f) (hg : Outer g) : Heavy (fun i => f i * g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg.bound
  refine ⟨s + t, fun i => (Nat.mul_le_mul (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_mul, add_mul]
  simp only [mul_assoc, pow_add]
  gcongr
  · exact i.outer_le.trans i.le_long
  · exact i.outer_le

theorem scale (hf : Heavy f) (hg : Outer g) : Heavy (fun i => g i * f i) :=
  (hf.mul hg).mono fun _ => (mul_comm ..).le

theorem volume : Heavy Size.volume := ⟨0, fun i => by rw [pow_zero, mul_one]; exact Nat.le_add_left ..⟩
end Heavy
end OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
open Coloring Finset
open scoped Classical

namespace Size
variable (i : Size)
abbrev bank := payloadBank i.m i.V i.k i.m' i.V' i.k'
abbrev channels := i.bank.channels i.q (2 ^ i.p)
abbrev endpts := i.bank.Endpoint i.q (2 ^ i.p)
abbrev gates := 2 ^ i.p * 2 ^ i.n

theorem levels : ∀ a, i.bank.depth a ≤ i.q := by
  rintro (a|a)
  · exact (Nat.lt_succ_iff.mp a.1.isLt).trans (le_max_left ..)
  · exact (Nat.lt_succ_iff.mp a.1.isLt).trans (le_max_right ..)

theorem rows : Fintype.card i.endpts ≤ (i.q + 1) ^ 2 * i.hosts := by
  change Fintype.card (Σ j : i.bank.Level i.q (2 ^ i.p), i.bank.AtDepth j.1.val) ≤ _
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : i.bank.Level i.q (2 ^ i.p), Fintype.card i.bank.Slot :=
      sum_le_sum fun _ _ => Fintype.card_subtype_le _
    _ = Fintype.card (i.bank.Level i.q (2 ^ i.p)) * Fintype.card i.bank.Slot := by simp
    _ ≤ (i.q + 1) * ((i.q + 1) * i.hosts) := Nat.mul_le_mul (i.bank.level_count ..) (bank_slots ..)
    _ = _ := by rw [pow_two, mul_assoc]

theorem sends : 2 ^ i.p ≤ i.gates := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
theorem receives : 2 ^ i.n ≤ i.gates := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
theorem gate_pos : 0 < i.gates := (Nat.two_pow_pos _).trans_le i.sends

theorem fragment : (Fragments.Input i.l i.p i.n).width ≤ i.gates * (i.l + (i.p + 3 * i.l)) := by
  simp only [Fragments.Input, Fragments.Entry, Intervals.span, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [mul_add i.gates]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ i.sends) (Nat.mul_le_mul i.receives ?_)
  omega

theorem item : (Payload.Script.item i.l i.p i.n).width ≤ i.gates * (i.l + (i.p + 3 * i.l) + i.l) := by
  rw [Payload.Script.item, Format.width_pair, Format.width_addr, mul_add i.gates]
  exact Nat.add_le_add i.fragment (Nat.le_mul_of_pos_left _ i.gate_pos)
end Size

theorem host_gates : Work (fun i => i.hosts * i.gates) :=
  Work.slots.mono (fun _ => (mul_assoc ..).symm.le)

theorem slot_gates : Work (fun i => Fintype.card i.bank.Slot * i.gates) :=
  (host_gates.scale (q.add (num 1))).mono fun _ =>
    (Nat.mul_le_mul_right _ (bank_slots ..)).trans_eq (mul_assoc ..)

theorem end_gates : Work (fun i => Fintype.card i.endpts * i.gates) :=
  (host_gates.scale ((q.add (num 1)).pow 2)).mono fun i =>
    (Nat.mul_le_mul_right _ i.rows).trans_eq (mul_assoc ..)

private theorem fixed_width {J : Type} [Fintype J] (A : Format) :
    (Fmt.pi (fun _ : J => A)).width = Fintype.card J * A.width := by simp

private theorem packed {f : Size → ℕ} (hf : Work (fun i => f i * i.gates)) :
    Work (fun i => f i * (Fragments.Input i.l i.p i.n).width) :=
  (hf.mul (l.add (p.add ((num 3).mul l)))).mono fun i =>
    (Nat.mul_le_mul_left _ i.fragment).trans_eq (mul_assoc ..).symm

theorem distribution :
    Work (fun i => i.bank.distributionCost i.q (2 ^ i.p) i.l i.p i.n) := by
  have ha : Work (fun i => (i.bank.records i.l i.p i.n).width) :=
    (packed slot_gates).mono (fun _ => (fixed_width _).le)
  have hb : Work (fun i => (i.bank.copies i.q (2 ^ i.p) i.l i.p i.n).width) :=
    (packed end_gates).mono (fun _ => (fixed_width _).le)
  have hc : Short (fun i => (100 + (i.n + 4 * i.l + 2 * i.p + i.q + 2)) ^ 118) :=
    ((num 100).add ((((n.add ((num 4).mul l)).add ((num 2).mul p)).add q).add (num 2))).pow 118
  refine ((ha.add (hb.scale (num 2))).scale (num 4)).add ?_
  refine ((end_gates.mul hc).scale (num 4)).mono fun i => ?_
  have e : 2 ^ max i.p i.n ≤ i.gates := by
    change 2 ^ max i.p i.n ≤ 2 ^ i.p * 2 ^ i.n
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
  rw [mul_left_comm _ 4, mul_assoc (Fintype.card i.endpts)]
  gcongr

end OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
open Coloring Finset
open scoped Classical

theorem height : Long Size.height := by
  have hm : Long (fun i => max i.m i.m') := (m.add m').mono fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  exact ((hm.add (Short.long (q.add (num 1)).clog)).add p.long).add (num 2).long

private theorem pow_height (i : Size) : 2 ^ i.height ≤ i.links * (8 * (i.q + 1)) := by
  have hm : 2 ^ max i.m i.m' ≤ i.hosts := by
    rcases max_choice i.m i.m' with h|h
    · rw [h]; exact Nat.le_add_right ..
    · rw [h]; exact Nat.le_add_left ..
  calc
    _ = 2 ^ max i.m i.m' * 2 ^ Nat.clog 2 (i.q + 1) * 2 ^ i.p * 4 := by
      unfold Size.height PeerLayout.height PeerLayout.bits; rw [pow_add, pow_add, pow_add]; rfl
    _ ≤ i.hosts * (2 * (i.q + 1)) * 2 ^ i.p * 4 := by gcongr; exact Transcript.pow_clog_le_twice (by omega)
    _ = _ := by unfold Size.links; ring

private theorem addresses {f : Size → ℕ} (hf : Long f) : Work (fun i => 2 ^ i.height * f i) :=
  (Work.links ((Short.long ((num 8).mul (q.add (num 1)))).mul hf)).mono fun i =>
    (Nat.mul_le_mul_right _ (pow_height i)).trans_eq (mul_assoc ..)

private theorem peers : Work (fun i => PeerLayout.size i.m i.k i.m' i.k' i.p i.l) := by
  have h := (((num 101).long.add ((num 5).long.mul height)).add l.long).pow 134
  exact (addresses h).scale ((num 16).mul (q.add (num 2)))

private theorem columns : Heavy (fun i => (Fmt.payload i.m i.V i.k).width) := by
  refine ((Heavy.volume.scale (outer_num 2)).scale (outer_k.add (outer_num 1))).mono fun i => ?_
  exact (Fmt.width_payload ..).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))

private theorem columns' : Heavy (fun i => (Fmt.payload i.m' i.V' i.k').width) := by
  refine ((Heavy.volume.scale (outer_num 2)).scale (outer_k'.add (outer_num 1))).mono fun i => ?_
  exact (Fmt.width_payload ..).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))

private theorem cap : Heavy (fun i => i.bank.capacity) :=
  (columns.add columns').mono (fun _ => (bank_capacity ..).le)

private theorem locals : Heavy (fun i => ∑ a, 2 ^ i.channels.localWidth a) :=
  ((cap.scale (outer_num 2)).scale (outer_q.add (outer_num 1))).mono fun i => i.bank.local_volume i.q (2 ^ i.p)

private theorem labels : Work (fun i => ∑ a, 2 ^ i.channels.count a * i.channels.count a) := by
  refine ((addresses height).scale (q.add (num 1))).mono fun i => ?_
  calc
    _ ≤ ∑ _a : i.bank.Level i.q (2 ^ i.p), 2 ^ i.height * i.height := by
      refine sum_le_sum fun j _ => ?_
      have h := PeerLayout.count_bound le_rfl j
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) h
    _ = Fintype.card (i.bank.Level i.q (2 ^ i.p)) * (2 ^ i.height * i.height) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (i.bank.level_count ..)

private theorem split_bound {A D : Format} (S : Channels A D) (j k : ℕ)
    (hk : ∀ i, S.localWidth i ≤ k) :
    S.expandCost (fun _ => j) ≤ 4 * (Fintype.card S.I * 2 ^ j * (100 + 4 * j) ^ 101 +
      (∑ i, 2 ^ S.localWidth i) * (100 + 4 * k) ^ 101 + (∑ i, 2 ^ S.count i * S.count i) + D.width) := by
  have step (i : S.I) : Channels.pointerCost j (S.localWidth i) ≤
      4 * (2 ^ j * (100 + 4 * j) ^ 101 + 2 ^ S.localWidth i * (100 + 4 * k) ^ 101) := by
    unfold Channels.pointerCost
    apply Nat.mul_le_mul_left
    rcases le_total (S.localWidth i) j with h|h
    · rw [max_eq_left h]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans (Nat.le_add_right ..)
    · rw [max_eq_right h]
      have := hk i
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans (Nat.le_add_left ..)
  have ht := sum_le_sum (s := univ) (fun i _ => step i)
  simp only [← mul_sum, sum_add_distrib, ← sum_mul, sum_const, card_univ, smul_eq_mul] at ht
  rw [← mul_assoc (2 ^ j), mul_comm (2 ^ j) (Fintype.card S.I)] at ht
  let U := Format.pair (Fmt.pi (fun i => Perm (S.count i))) (Fmt.raw D.pins)
  change (∑ i, Channels.pointerCost j (S.localWidth i)) + 4 * U.width ≤ _
  rw [show U.width = (∑ i, 2 ^ S.count i * S.count i) + D.width by simp [U]]
  omega

private theorem expand : Heavy (fun i => i.channels.expandCost (fun _ => i.n)) := by
  have ha : Work (fun i => Fintype.card i.channels.I * 2 ^ i.n) :=
    end_gates.mono fun i => Nat.mul_le_mul_left _ i.receives
  have hj := ha.mul (((num 100).add ((num 4).mul n)).pow 101)
  have ht := ((outer_num 100).add ((outer_num 4).mul (outer_q.add (outer_num 1)))).pow 101
  refine ((((hj.heavy.add (locals.mul ht)).add labels.heavy).add columns').scale (outer_num 4)).mono fun i => ?_
  exact split_bound i.channels _ _ (fun j => Nat.succ_le_succ (i.levels j.2.val))

theorem command : Heavy (fun i => Payload.Script.commandCost i.m i.V i.k i.m' i.V' i.k' (2 ^ i.p) i.p i.l i.n) :=
  (distribution.heavy.add (peers.heavy.add (columns'.scale ((outer_num 8000).mul
    (outer_k'.add (outer_num 2)))))).add expand

end OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
open Coloring

namespace Size
variable (i : Size)
abbrev cap := (Payload.Script.item i.l i.p i.n).width + i.v
def control := Payload.Script.cost i.m i.k i.m' i.k' i.p i.l i.cap
  (i.W * (2 ^ i.m * i.cap)) (i.W * (2 ^ i.m' * i.cap))
def payload := 500000 * ((102 + i.q) ^ 8 + i.W) * (i.q + 1) ^ 2*
  (1 + i.volume + 2 ^ i.p * i.hosts * (i.v + i.w + 1))

theorem links_pos : 0 < i.links := by unfold links hosts; positivity
theorem host_links : i.hosts ≤ i.links := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

end Size

private theorem names {f : Size → ℕ} (h : Long f) : Work (fun i => i.hosts * f i) :=
  (Work.links h).mono fun i => Nat.mul_le_mul_right _ i.host_links

private theorem threshold : Work (fun i => i.hosts * i.cap) := by
  have g := ((l.add (p.add ((num 3).mul l))).add l)
  refine ((host_gates.mul g).add (names v)).mono fun i => ?_
  unfold Size.cap
  rw [mul_add]
  exact Nat.add_le_add_right ((Nat.mul_le_mul_left _ i.item).trans_eq (mul_assoc ..).symm) _

private theorem control : Work Size.control := by
  have mail : Work (fun i => i.W * (2 ^ i.m * i.cap) + i.W * (2 ^ i.m' * i.cap)) :=
    (threshold.scale rate).mono fun i => by unfold Size.hosts; rw [add_mul, mul_add i.W]
  have cost := (((((num 101).long.add m).add m').add l.long).add k'.long).pow 60
  have prep : Work (fun i => i.hosts * (i.cap + (101 + i.m + i.m' + i.l + i.k') ^ 60)) :=
    (threshold.add (names cost)).mono fun _ => by rw [mul_add]
  have shift : Work (fun i => 2 ^ (i.m + i.p) * (i.m' + i.p)) := by
    refine (Work.links (m'.add p.long)).mono fun i => ?_
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  exact ((mail.add prep).add shift).scale ((num 50000).mul ((k.add k').add (num 2)))

private theorem payload : Heavy Size.payload := by
  have one : Work (fun _ => 1) := (Work.links (num 1).long).mono (fun i => by rw [mul_one]; exact i.links_pos)
  have long : Work (fun i => 2 ^ i.p * i.hosts * (i.v + i.w + 1)) := by
    refine (Work.links ((v.add w).add (num 1).long)).mono fun i => ?_
    rw [mul_comm (2 ^ i.p) i.hosts]
  exact ((one.heavy.add Heavy.volume).add long.heavy).scale
    (((outer_num 500000).mul ((((outer_num 102).add outer_q).pow 8).add outer_rate)).mul
      ((outer_q.add (outer_num 1)).pow 2))

theorem total : Heavy (fun i => i.control +
    Payload.Script.commandCost i.m i.V i.k i.m' i.V' i.k' (2 ^ i.p) i.p i.l i.n + i.payload) :=
  (control.heavy.add command).add payload

end OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
open Assembly

theorem shipment_le : ∃ K : ℕ, ∀ (F : Type) [Field F] (W : Prices F)
    (size m V k m' V' k' p l n : ℕ),
    let s := 1000 + W.W + k + k' + p + l + n
    let t := s + m + m' + W.w + W.w ^ W.power
    W.shipment size m V k m' V' k' p l n ≤
      4 * size + (2 ^ m + 2 ^ m') * 2 ^ p * (t ^ K + 2 ^ n * s ^ K) + (V + V') * (1000 + W.W + k + k') ^ K := by
  obtain ⟨j, h⟩ := Shipment.total
  refine ⟨j, ?_⟩
  intro F _ W size m V k m' V' k' p l n s t
  let i : Shipment.Size := ⟨m, V, k, m', V', k', p, l, n, W.W, W.w, W.w ^ W.power⟩
  change 4 * size + (i.control + Payload.Script.commandCost m V k m' V' k' (2 ^ p) p l n) + i.payload ≤ _
  rw [add_assoc]
  refine (Nat.add_le_add_left (h i) _).trans_eq ?_
  change 4 * size + (i.links * t ^ j + i.links * 2 ^ n * s ^ j + (V + V') * i.outer ^ j) = 4 * size + i.links * (t ^ j + 2 ^ n * s ^ j) + (V + V') * i.outer ^ j
  ring

theorem shipment_bound : ∃ K : ℕ, ∀ (F : Type) [Field F] (W : Prices F)
    (size m V k m' V' k' p l n : ℕ),
    let s := 1000 + W.W + k + k' + p + l + n
    let t := s + m + m' + W.w + W.w ^ W.power
    W.shipment size m V k m' V' k' p l n ≤
      4 * size + (2 ^ m + 2 ^ m') * 2 ^ p * (t ^ K + 2 ^ n * s ^ K) + (V + V') * s ^ K := by
  obtain ⟨K, h⟩ := shipment_le
  refine ⟨K, ?_⟩
  intro F _ W size m V k m' V' k' p l n s t
  have he : 1000 + W.W + k + k' ≤ s := by unfold s; omega
  exact (h F W size m V k m' V' k' p l n).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he K)) _)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical

def hop {d : ℕ} : Option (B d) ↪ B (d + 1) :=
  (⟨fun i => i.elim (0, 0) (fun j => (j, 1)), by
    rintro (_|i) (_|j) h
    · rfl
    · exact ((by decide : (0 : B 1) ≠ 1) (congrArg Prod.snd h)).elim
    · exact ((by decide : (1 : B 1) ≠ 0) (congrArg Prod.snd h)).elim
    · exact congrArg some (Prod.mk.inj h).1⟩ : Option (B d) ↪ B d × B 1).trans
      (Match.rowIndex d 1).symm.toEmbedding

def reverseHop (d : ℕ) (p : B d → Bool) : B (d + 1) :=
  (Format.addr (d + 1)).code.symm fun i =>
    decide (∃ j, p j = true ∧ (Format.addr (d + 1)).code (hop (some j)) i = true)

private theorem reverse_of_unique {d : ℕ} {p : B d → Bool} (j : B d)
    (h : ∀ k, p k = true ↔ k = j) : reverseHop d p = hop (some j) := by
  unfold reverseHop
  apply (Format.addr (d + 1)).code.symm_apply_eq.mpr
  funext i
  simp [h]

variable {F : Type} (S : Scheme F) (r : S.format.obj)

abbrev Flags := Format.vec S.m (.vec S.d .bit)
def flags : (Flags S).obj := fun i j => decide ((r i).1 j = i)
abbrev contact (v : B S.m) (i : Option (B S.d)) := ((Match.rowIndex S.m (S.d + 1))).symm (v, hop i)

def extended (v : B S.m) (i : B (S.d + 1)) :=
  let j := Match.rowIndex S.d 1 i
  if j.2 = 1 then (r v).1 j.1 else v

theorem extended_self (v : B S.m) : extended S r v (hop none) = v := by
  change extended S r v ((Match.rowIndex _ _).symm (0, 0)) = v
  simp [extended]

theorem extended_peer (v : B S.m) (j : B S.d) : extended S r v (hop (some j)) = (r v).1 j := by
  change extended S r v ((Match.rowIndex _ _).symm (j, 1)) = _
  simp only [extended, Equiv.apply_symm_apply, ite_true]

def perm (i : B (S.m + (S.d + 1))) :=
  let x := (Match.rowIndex S.m (S.d + 1)) i
  let y := extended S r x.1 x.2
  ((Match.rowIndex S.m (S.d + 1))).symm (y, if y = x.1 then x.2 else reverseHop S.d (fun j => decide ((r y).1 j = x.1)))

theorem perm_self (v : B S.m) : perm S r (contact S v none) = contact S v none := by
  simp only [perm, contact, Equiv.apply_symm_apply, extended_self, ite_true]

variable (hr : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r)
include hr

theorem perm_link (v w : B S.m) (i j : B S.d) (h : v ≠ w) (hv : (r v).1 i = w) (hw : (r w).1 j = v) :
    perm S r (contact S v (some i)) = contact S w (some j) := by
  have he := hr v i (hv.trans_ne h.symm)
  rw [hv] at he
  have eq : reverseHop S.d (fun l => decide ((r w).1 l = v)) = hop (some j) := by
    apply reverse_of_unique
    intro k
    rw [decide_eq_true_eq]
    exact ⟨fun h => he.unique h hw, fun h => h ▸ hw⟩
  simp only [perm, contact, Equiv.apply_symm_apply, extended_peer, hv, ite_eq_right h.symm, eq]

theorem perm_involutive : Function.Involutive (perm S r) := by
  intro i
  obtain ⟨⟨v, j⟩, rfl⟩ := ((Match.rowIndex S.m (S.d + 1))).symm.surjective i
  by_cases he : extended S r v j = v
  · have hh : perm S r (((Match.rowIndex S.m (S.d + 1))).symm (v, j)) = ((Match.rowIndex S.m (S.d + 1))).symm (v, j) := by
      simp only [perm, Equiv.apply_symm_apply, he, ite_true]
    rw [hh, hh]
  let a := Match.rowIndex S.d 1 j
  have ht : a.2 = 1 := by
    by_contra hn
    exact he (ite_eq_right hn)
  have hj : j = hop (some a.1) := (Match.rowIndex S.d 1).eq_symm_apply.mpr (Prod.ext rfl ht)
  rw [hj, extended_peer] at he
  obtain ⟨k, hk, _⟩ := hr v a.1 he
  rw [hj]
  change perm S r (perm S r (contact S v (some a.1))) = _
  rw [perm_link S r hr _ _ _ k (Ne.symm he) rfl hk, perm_link S r hr _ _ _ _ he hk rfl]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring Install
open scoped Classical

private theorem any_net (F : Type) [Field F] (d : ℕ) :
    Circuit F (.vec d .bit) .bit (fun x => decide (∃ i, x i = true)) (2 * 2 ^ d + 1) := by
  have h := (BNet.any F (B d)).rename (Equiv.prodUnique (B d) Unit).symm (.refl _)
  rw [Fintype.card_fin] at h
  unfold Circuit
  convert h using 1
  funext x u
  change decide (∃ i, x (i, ()) = true) = _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, decide_eq_true_eq]
  rfl

theorem reverseNet (F : Type) [Field F] (d : ℕ) :
    Circuit F (.vec d .bit) (.addr (d + 1)) (reverseHop d) (100 * (2 ^ d) ^ 2) := by
  let X := Format.vec d .bit
  let Y := Format.vec d X
  let A := Format.addr (d + 1)
  have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  let e : A.pins ↪ B d := (Fintype.equivFin A.pins).toEmbedding.trans
    (Fin.castLEEmb ((Format.width_addr _).le.trans hd))
  let mask (i j : B d) := Function.extend e (A.code (hop (some j))) (fun _ => false) i
  let send (x : X.obj) : Y.obj := fun i j => x j && mask i j
  let take (x : X.obj) : A.obj := A.code.symm (fun i => x (e i))
  have hs : Depends (Y.code ∘ send ∘ X.code.symm) 1 := by
    rintro ⟨i, j, t⟩
    exact ⟨{(j, ())}, by simp, fun _ _ h => congrArg (· && mask i j) (h (j, ()) (by simp))⟩
  have hr : Circuit F X A take (X.width + 2 * A.width) :=
    Circuit.project (fun i => (e i, ())) (fun x i => congrFun (A.code.apply_symm_apply _) i)
  let row (x : X.obj) := decide (∃ j, x j = true)
  have ho : Circuit F Y X (fun x i => row (x i)) (2 ^ d * (2 * 2 ^ d + 1)) :=
    Circuit.map _ (fun _ => any_net F d)
  have hm : Circuit F X Y send (X.width + 34 * Y.width) := hs.bnet F
  have eqn : take ∘ (fun x i => row (x i)) ∘ send = reverseHop d := by
    funext x
    apply congrArg A.code.symm
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [row, send, mask, e.injective.extend_apply, A]
  rw [← eqn]
  refine ((hm.comp ho).comp hr).mono ?_
  simp only [X, Y, A, Format.width_vec]
  rw [Format.width_bit, Format.width_addr, mul_one]
  have hp : 1 ≤ 2 ^ d := Nat.two_pow_pos d
  nlinarith

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring Rounds.Contraction
open scoped Classical

variable {F : Type} [Field F] (W : Prices F)
variable {m k k' V V' p w n : ℕ}

def checker (z : (((Payload.Script m m p w n)).pair (Fmt.payload m V k)).obj) (x : ((Fmt.payload m V' k')).obj) : F :=
  ((PeerLayout.S m V k m V' k' (2 ^ p))).kernel F (Payload.Script.decode le_rfl z.1, z.2) x

theorem checker_net {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (hm : 1 ≤ m)
    (ht : 2 ^ p * ((max k k' + 1) * (2 ^ m + 2 ^ m)) < 2 ^ W.w) :
    Kernel F u L (((Payload.Script m m p w n)).pair (Fmt.payload m V k)) (Fmt.payload m V' k') checker (W.shipment ((Fmt.payload m V k)).width m V k m V' k' p w n) := by
  let v := (Payload.Script.item w p n).width + W.w ^ W.power
  have hm' : m ≤ W.w := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (((Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))).trans_lt ht)).le
  obtain ⟨a, ha, tag⟩ := W.tag m v hm hm' (Nat.le_add_left ..)
  have decode := Payload.Script.decode_net (L := L) (V := V) (k := k) (V' := V') (k' := k')
    (w := w) (n := n) hu (le_rfl : 2 ^ p ≤ 2 ^ p) tag tag (Nat.le_add_right _ _)
  have kernel : Kernel F u L (((PeerLayout.S m V k m V' k' (2 ^ p))).control.pair (Fmt.payload m V k)) (Fmt.payload m V' k') (((PeerLayout.S m V k m V' k' (2 ^ p))).kernel F)
      (W.transferCost m V k m V' k' p) := by
    have h := payload_kernel (K := F) (L := L) m V k m V' k' (2 ^ p) hu ht W.tag
    simp only [payloadChannels] at h
    unfold PeerLayout.S PeerLayout.P Prices.transferCost
    exact h
  have go := (decode.par (Map.circuit (L := L) hu (Circuit.id F (Fmt.payload m V k)))).then_kernel kernel
  have hb : Payload.Script.cost m k m k' p w v a a ≤
      Payload.Script.cost m k m k' p w v (W.W * (2 ^ m * v)) (W.W * (2 ^ m * v)) := by
    unfold Payload.Script.cost; gcongr
  refine go.mono ?_
  rw [add_comm _ (4 * ((Fmt.payload m V k)).width)]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hb _) _) _

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring Rounds.Contraction
open scoped Classical

variable {F : Type} [Field F] (S : Scheme F)

abbrev instruction (V t p w n : ℕ) :=
  ((Payload.Script S.m S.m p w n).pair (Payload.Script S.m S.m 0 w n)).pair (Dictionary.headers S V t)

def price (W : Prices F) (S : Scheme F) (V t V' k' p w n : ℕ) :=
  let k := height S t
  let a := (Fmt.payload S.m V k).width
  W.shipment a S.m V k S.m V k p w n + W.shipment a S.m V k S.m V' k' 0 w n +
    Dictionary.price S V t + 64 * ((instruction S V t p w n).width + (Fmt.payload S.m V' k').width + a)

variable (V t V' k' p w n : ℕ)

def value (x : ((instruction S V t p w n)).obj) (y : ((Fmt.payload S.m V' k')).obj) :=
  ∑ z : Tape S V t, checker (F := F) (x.1.1, z) z * checker (F := F) (x.1.2, z) y *
    Dictionary.weight S V t x.2 z

theorem evaluate (W : Prices F) {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (hm : 1 ≤ S.m)
    (ht : 2 ^ p * ((max (height S t) k' + 1) * (2 ^ S.m + 2 ^ S.m)) < 2 ^ W.w)
    (size : Dictionary.arity S t ≤ u) (label : Dictionary.label S t ∈ L) :
    Kernel F u L (((instruction S V t p w n)).pair (Fmt.payload S.m V' k')) (.wire .unit)
      (fun z _ => value S V t V' k' p w n z.1 z.2) (price W S V t V' k' p w n) := by
  let k := height S t
  have hc : 2 ^ p * ((max k k + 1) * (2 ^ S.m + 2 ^ S.m)) < 2 ^ W.w := by
    refine lt_of_le_of_lt ?_ ht
    rw [max_self]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (le_max_left ..)))
  have hd : 2 ^ 0 * ((max k k' + 1) * (2 ^ S.m + 2 ^ S.m)) < 2 ^ W.w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.two_pow_pos _)) ht
  have left := checker_net (V := V) (V' := V) (w := w) (n := n) (L := L) W hu hm hc
  have right := checker_net (V := V) (V' := V') (w := w) (n := n) (L := L) W hu hm hd
  have station := Dictionary.realize (V := V) hu size label
  have h := Kernel.contract hu left right station
  unfold price
  dsimp only
  rw [Format.width_pair, Format.width_pair]
  exact h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header

open Coloring Dictionary
open scoped Classical
variable {F : Type} [Field F] (S : Scheme F) (V t : ℕ)

def arity := (key S).width + (header S).width
private def mapLabel (A B : Format) (f : A.obj → B.obj) :=
  lookup F A B (fun x y => if f x = y then 1 else 0)

def label := mapLabel (F:=F) (key S) (header S) (select S)

abbrev names := Format.vec S.m (.vec (n S) (key S))
abbrev lines := Format.vec S.m (line S)
def rowCost := 4 * (S.format.width + 34 * (names S).width) +
  2 ^ S.m * (2 ^ (n S) * (1 + (key S).width + (header S).width))

variable {S V t} {u v c : ℕ} {L : Set (Table F)}

theorem rows_net (hu : 3 ≤ u) (ha : arity S ≤ u) (hl : label S ∈ L) :
    Map F u L S.format (lines S) (row S) (rowCost S) := by
  have a : Circuit F S.format (names S) (labels S) (S.format.width + 34 * (names S).width) := by
    apply Window.Tile.project_const
    rintro ⟨i, j, k|k⟩
    · exact .inl ⟨(i, .inr ((Match.rowIndex S.h S.k j).1, k)), fun _ => rfl⟩
    · exact .inr ⟨(Format.addr S.k).code (Match.rowIndex S.h S.k j).2 k, fun _ => rfl⟩
  have b : Map F u L (key S) (header S) (select S) (1 + (key S).width + (header S).width) :=
    Kernel.lookup ha hl
  exact (Map.circuit hu a).comp (Map.vec _ fun _ : B S.m => Map.vec _ fun _ : B (n S) => b)

private theorem unary {A : Format} {δ : ℕ} (hw : A.width ≤ δ) (f : Bool → A.obj) :
    Cheap F 0 δ .bit A f 2 := by
  have dep : Install.Depends (A.code ∘ f ∘ Format.bit.code.symm) 1 := by
    intro i
    refine ⟨Finset.univ, le_rfl, fun x y he => ?_⟩
    rw [funext (fun j => he j (Finset.mem_univ _))]
  refine ⟨_, dep.bnet F, ?_⟩
  change 1 + A.width + (1 + 34 * A.width) ≤ _
  ring_nf
  omega

def scale (S : Scheme F) (t : ℕ) := wordSize S t + (header S).width

private theorem host :
    Cheap F (n S) (scale S t) (line S) (.pair (.addr (wordSize S t)) (line S))
      (fun x => (length S t x, pack S x)) 50 := by
  let δ := scale S t
  have hn : n S + 1 ≤ δ := by unfold δ scale wordSize; omega
  have he : S.e + t + 1 ≤ δ := by unfold δ scale wordSize; omega
  have hh : (header S).width ≤ δ := Nat.le_add_left _ _
  have hw : (header S).width ≤ 2 ^ 0 * (100 + δ) ^ 1 := by simp only [pow_zero, one_mul, pow_one]; omega
  have get := (Cheap.id F hw).fst
  have fl := get.comp (unary (F:=F) (A:=.addr 1) (δ:=δ) (by rw [Format.width_addr]; omega) flag)
  have sz := get.comp (unary (F:=F) (A:=.addr (S.e + t + 1)) (by rw [Format.width_addr]; exact he) (amount S t))
  have len := (Cheap.map _ fun _ : B (n S) => sz).comp ((cheap_total F (n S) (S.e + t + 1)).widen he)
  have σ := (Cheap.map _ fun _ : B (n S) => fl).comp ((cheap_order F (n S) 1).widen hn)
  have hd : (line S).width ≤ 2 ^ (n S) * (100 + δ) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have sorted := ((Cheap.id F hd).pair σ).comp (Cheap.lookup F (n S) δ (header S) (by omega) hh)
  exact (len.pair sorted).mono (by decide)

def localCost (S : Scheme F) (t : ℕ) :=
  4 * (2 ^ S.m * (2 ^ (n S) * (100 + scale S t) ^ 50) + 3 * (source S t).width)

theorem paired_net (hu : 3 ≤ u) (ha : arity S ≤ u) (hl : label S ∈ L) :
    Map F u L S.format (source S t) (paired S t) (rowCost S + localCost S t) := by
  let D := Format.vec S.m (.pair (.addr (wordSize S t)) (line S))
  have hw : D.width = (source S t).width := by simp [D, source, Redistribute.input, mul_add]
  have unzip : Circuit F D (source S t) (fun x => (fun i => (x i).1, fun i => (x i).2))
      (D.width + 2 * (source S t).width) := by
    apply Circuit.project (Sum.elim (fun p => (p.1, .inl p.2)) (fun p => (p.1, .inr p.2)))
    rintro x (i|i) <;> rfl
  obtain ⟨s, hs, hb⟩ := host (S:=S) (t:=t)
  have hc := (Circuit.map _ (fun _ : B S.m => hs)).comp unzip
  have hle : s ≤ 2 ^ (n S) * (100 + scale S t) ^ 50 := by omega
  have hm := Nat.mul_le_mul_left (2 ^ S.m) hle
  exact (rows_net hu ha hl).comp ((Map.circuit hu hc).mono (n:=localCost S t) (by unfold localCost; omega))

def cost (S : Scheme F) (V t v c : ℕ) := rowCost S + localCost S t +
    Redistribute.cost S.m (height S t) (wordSize S t) v c +
    4 * ((dest S V t).width + 2 * (headers S V t).width)

theorem realize (hu : 3 ≤ u) (ha : arity S ≤ u) (hl : label S ∈ L)
    (ht : Radix.Tag F S.m v c) (hv : (line S).width ≤ v) :
    Map F u L S.format (headers S V t) (eval S V t) (cost S V t v c) := by
  have a := paired_net (t:=t) hu ha hl
  have b := Redistribute.realize (L:=L) (w:=wordSize S t) (k:=height S t) (V:=V)
    hu ht (line S) hv (fun _ => pad S)
  have d : Circuit F (dest S V t) (headers S V t) (cut S V t)
      ((dest S V t).width + 2 * (headers S V t).width) :=
    Circuit.project (fun i => ⟨i.1.1, pick S V t i.1, i.2⟩) (fun _ _ => rfl)
  exact (a.comp b).comp (Map.circuit hu d)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header
open Coloring Dictionary

private theorem majorant (R x y H z d W : ℕ) (hR : 1000 ≤ R)
    (hx : x ≤ R) (hy : y ≤ R) (hh : H ≤ R) (hz : z ≤ R)
    (hd : d ≤ R) (hw : W + 1 ≤ R) :
    137 * x + 1 + 13 * y + 12 * z + 52 * H * y + 4 * d ^ 50 + 10000 * H * (W + 1) * (y + 1) ≤ R ^ 80 := by
  have hr : 0 < R := by omega
  have h₀ : 1 ≤ R ^ 50 := Nat.one_le_pow _ _ hr
  have h₁ : R ≤ R ^ 50 := Nat.le_pow (by decide)
  have h₂ : R ^ 2 ≤ R ^ 50 := Nat.pow_le_pow_right hr (by decide)
  have h₃ : R ^ 3 ≤ R ^ 50 := Nat.pow_le_pow_right hr (by decide)
  calc
    _ ≤ 137 * R + 1 + 13 * R + 12 * R + 52 * R * R + 4 * R ^ 50 + 10000 * R * R * (R + 1) := by gcongr
    _ = 1 + 162 * R + 10052 * R ^ 2 + 10000 * R ^ 3 + 4 * R ^ 50 := by ring
    _ ≤ 1000000 * R ^ 50 := by omega
    _ ≤ R ^ 2 * R ^ 50 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hR 2)
    _ = R ^ 52 := (pow_add R 2 50).symm
    _ ≤ R ^ 80 := Nat.pow_le_pow_right hr (by decide)

private theorem account (A M N H x y z d W P B V v c D E Y : ℕ)
    (hn : 0 < N) (hv : v ≤ N * y + P) (hc : c ≤ W * (M * v))
    (hD : D ≤ H * (M * (N * y))) (hE : E ≤ D) (hY : Y ≤ H * (2 * V)) :
    4 * (A + 34 * (M * (N * x))) + M * (N * (1 + x + y)) +
      4 * (M * (N * d ^ 50) + 3 * (M * z + M * (N * y))) +
      10000 * H * (c + M * (v + B)) + 4 * (D + 2 * E) + 40 * (E + Y) ≤
    4 * A + (M * (P + B) + M * N) * (137 * x + 1 + 13 * y + 12 * z + 52 * H * y + 4 * d ^ 50 + 10000 * H * (W + 1) * (y + 1)) + 80 * H * V := by
  have hm := Nat.le_mul_of_pos_right M hn
  have hg : c ≤ W * (M * (N * y + P + B)) := hc.trans (by gcongr; omega)
  have he := hE.trans hD
  calc
    _ ≤ 4 * (A + 34 * (M * (N * x))) + M * (N * (1 + x + y)) +
      4 * (M * (N * d ^ 50) + 3 * (M * N * z + M * (N * y))) +
      10000 * H * (W * (M * (N * y + P + B)) + M * (N * y + P + B)) +
      4 * (H * (M * (N * y)) + 2 * (H * (M * (N * y)))) + 40 * (H * (M * (N * y)) + H * (2 * V)) := by gcongr
    _ ≤ _ := by ring_nf; omega

variable {F : Type} {S : Scheme F} {V t v c P W : ℕ}

theorem cost_bound (hv : v ≤ (line S).width + P) (hc : c ≤ W * (2 ^ S.m * v)) :
    cost S V t v c + Dictionary.price S V t ≤
      4 * S.format.width + (2 ^ S.m * (P + (101 + S.m + wordSize S t) ^ 60) + 2 ^ (S.m + S.h + S.k))*
        (1000 + W + scale S t) ^ 80 + 80 * (height S t + 1) * V := by
  have hu := account S.format.width (2 ^ S.m) (2 ^ (n S)) (height S t + 1)
    (key S).width (header S).width (wordSize S t) (100 + scale S t) W P
    ((101 + S.m + wordSize S t) ^ 60) V v c (dest S V t).width (headers S V t).width
    (Fmt.payload S.m V (height S t)).width (Nat.two_pow_pos _) (by simpa only [line, Format.width_vec] using hv) hc
    (by simpa only [line, Format.width_vec] using width_dest S V t)
    (width_headers S V t) (Fmt.width_payload ..)
  have hb := majorant (1000 + W + scale S t) (key S).width (header S).width (height S t + 1)
    (wordSize S t) (100 + scale S t) W (by omega)
    (by simp only [scale, key, header, Format.width_pair]; omega)
    (by unfold scale; omega) (by unfold scale wordSize height n; omega)
    (by unfold scale; omega) (by omega) (by omega)
  have hn : 2 ^ (S.m + S.h + S.k) = 2 ^ S.m * 2 ^ (n S) := by rw [add_assoc, pow_add]
  rw [hn]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _) _)
  simpa only [cost, Dictionary.price, rowCost, localCost, names, source, Redistribute.input, Redistribute.cost,
    Redistribute.budget, line, Format.width_pair, Format.width_vec, Format.width_addr] using hu

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F)
abbrev LinkGrid := (Perm (S.m + (S.d + 1))).pair (Flags S)
def links (r : S.format.obj) : (LinkGrid S).obj := (perm S r, flags S r)

namespace Links

abbrev Rows := Neighborhood.Rows (S.m) ((S.d) + 1)
abbrev Mask := Neighborhood.Mask (S.m) ((S.d) + 1) ((S.d) + 1)
abbrev Query := Format.vec (S.m) (.vec ((S.d) + 1) (.vec (S.d) .bit))
abbrev Reply := Format.vec (S.m) (.vec ((S.d) + 1) (.addr ((S.d) + 1)))
abbrev Status := (Mask S).pair (Reply S)
abbrev Data := (Rows S).pair (Status S)

def query (x : (Mask S).obj) : (Query S).obj := fun v i j => x v i (hop (some j)) (hop none)
def reply (x : (Query S).obj) : (Reply S).obj := fun v i => reverseHop (S.d) (x v i)
def status (x : (Mask S).obj) : (Status S).obj := (x, reply S (query S x))
def data (x : (Rows S).obj) : (Data S).obj := (x, status S (Neighborhood.maskRows x x))
def self (x : (Data S).obj) (v : B (S.m)) (j : B ((S.d) + 1)) := x.2.1 v (hop none) j (hop none)

def finish (x : (Data S).obj) : (LinkGrid S).obj :=
  (fun i =>
    let j := (Match.rowIndex (S.m) ((S.d) + 1)) i
    ((Match.rowIndex (S.m) ((S.d) + 1))).symm (x.1 j.1 j.2, if self S x j.1 j.2 then j.2 else x.2.2 j.1 j.2),
   fun i j => self S x i (hop (some j)))

theorem correct : finish S ∘ data S ∘ extended S = links S := by
  funext r
  have a (i : B (S.m)) (j : B ((S.d) + 1)) : self S (data S (extended S r)) i j = decide (extended S r i j = i) := by
    simp only [self, data, status, Neighborhood.maskRows, extended_self]
  have b (i : B (S.m)) (j : B ((S.d) + 1)) :
      (data S (extended S r)).2.2 i j = reverseHop (S.d) (fun k => decide ((r (extended S r i j)).1 k = i)) := by
    apply congrArg (reverseHop (S.d))
    funext k
    simp only [query, Neighborhood.maskRows, extended_self, extended_peer]
  apply Prod.ext
  · funext i
    simp only [Function.comp_apply, finish, links, perm, a, b, decide_eq_true_eq]
    rfl
  · funext i j
    simp only [Function.comp_apply, finish, links, flags, a, extended_peer]

variable [Field F]

theorem extend_net : Circuit F S.format (Rows S) (extended S) (S.format.width + 34 * (Rows S).width) := by
  apply Window.Tile.project_const
  rintro ⟨v, i, k⟩
  by_cases h : (Match.rowIndex S.d 1 i).2 = 1
  · refine .inl ⟨(v, .inl ((Match.rowIndex S.d 1 i).1, k)), fun r => ?_⟩
    change (Format.addr (S.m)).code (extended S r v i) k = _
    rw [extended, ite_eq_left h]
    rfl
  · refine .inr ⟨(Format.addr (S.m)).code v k, fun r => ?_⟩
    change (Format.addr (S.m)).code (extended S r v i) k = _
    rw [extended, ite_eq_right h]

theorem query_net : Circuit F (Mask S) (Query S) (query S) ((Mask S).width + 2 * (Query S).width) :=
  Circuit.project (fun x => (x.1, x.2.1, hop (some x.2.2.1), hop none, x.2.2.2)) (fun _ _ => rfl)

theorem finish_net : Circuit F (Data S) (LinkGrid S) (finish S) ((Data S).width + 68 * (LinkGrid S).width) := by
  let A := Data S
  let C := LinkGrid S
  have he : Install.Depends (C.code ∘ finish S ∘ A.code.symm) 2 := by
    have pin (i : C.pins) (j : A.pins) (h : ∀ x, C.code (finish S x) i = A.code x j) :
        ∃ s : Finset A.pins, s.card ≤ 2 ∧ ∀ x y, (∀ l ∈ s, x l = y l) →
          (C.code ∘ finish S ∘ A.code.symm) x i = (C.code ∘ finish S ∘ A.code.symm) y i := by
      refine ⟨{j}, by simp, fun x y he => ?_⟩
      simp only [Function.comp_apply, h, Equiv.apply_symm_apply]
      exact he j (by simp)
    rintro (⟨i, t⟩|⟨j, k, ⟨⟩⟩)
    · let v := ((Match.rowIndex (S.m) ((S.d) + 1)) i).1
      let w := ((Match.rowIndex (S.m) ((S.d) + 1)) i).2
      obtain ⟨k, hk⟩ := Match.append_pin (S.m) ((S.d) + 1) t
      cases k with
      | inl k =>
        exact pin _ (.inl (v, w, k)) (fun x => hk _ _)
      | inr k =>
        let j : A.pins := .inr (.inl (v, hop none, w, hop none, ()))
        let l : A.pins := .inr (.inr (v, w, k))
        have eq (x : A.obj) : C.code (finish S x) (.inl (i, t)) =
            if A.code x j then (Format.addr ((S.d) + 1)).code w k else A.code x l := by
          change (Format.addr _).code (((Match.rowIndex (S.m) ((S.d) + 1))).symm (x.1 v w, if self S x v w then w else x.2.2 v w)) t = _
          rw [hk]
          change (Format.addr ((S.d) + 1)).code (if self S x v w then w else x.2.2 v w) k =
            if self S x v w then _ else _
          split <;> rfl
        refine ⟨{j, l}, Finset.card_le_two, fun x y h => ?_⟩
        simp only [Function.comp_apply, eq, Equiv.apply_symm_apply, h j (by simp), h l (by simp)]
    · exact pin _ (.inr (.inl (j, hop none, hop (some k), hop none, ()))) (fun _ => rfl)
  exact he.bnet F

end Links
end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring Links
open scoped Classical

variable {F : Type} (S : Scheme F)

def linkCost := S.format.width + 512 * ((2 ^ (S.m) * (100 + ((S.m + 2 ^ (S.d + 1)))) ^ 24))

private theorem product (x y z : ℕ) (hx : x ≤ 100 + ((S.m + 2 ^ (S.d + 1)))) (hy : y ≤ 100 + ((S.m + 2 ^ (S.d + 1)))) (hz : z ≤ 100 + ((S.m + 2 ^ (S.d + 1)))) :
    2 ^ (S.m) * (x * (y * z)) ≤ ((2 ^ (S.m) * (100 + ((S.m + 2 ^ (S.d + 1)))) ^ 24)) := by
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (100 + ((S.m + 2 ^ (S.d + 1)))) * ((100 + ((S.m + 2 ^ (S.d + 1)))) * (100 + ((S.m + 2 ^ (S.d + 1))))) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
    _ = (100 + ((S.m + 2 ^ (S.d + 1)))) ^ 3 := by rw [pow_succ' (100 + ((S.m + 2 ^ (S.d + 1)))) 2, pow_two]
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by decide)

private theorem bounds :
    (Query S).width ≤ ((2 ^ (S.m) * (100 + ((S.m + 2 ^ (S.d + 1)))) ^ 24)) ∧ (Reply S).width ≤ ((2 ^ (S.m) * (100 + ((S.m + 2 ^ (S.d + 1)))) ^ 24)) ∧ (LinkGrid S).width ≤ 2 * ((2 ^ (S.m) * (100 + ((S.m + 2 ^ (S.d + 1)))) ^ 24)) ∧
      2 ^ (S.m) * (2 ^ ((S.d) + 1) * (100 * (2 ^ (S.d)) ^ 2)) ≤ 100 * ((2 ^ (S.m) * (100 + ((S.m + 2 ^ (S.d + 1)))) ^ 24)) := by
  have hs : 2 ^ ((S.d) + 1) ≤ 100 + ((S.m + 2 ^ (S.d + 1))) := (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have hd : 2 ^ (S.d) ≤ 100 + ((S.m + 2 ^ (S.d + 1))) := (Nat.pow_le_pow_right (by decide) (Nat.le_succ (S.d))).trans hs
  have h₁ : 1 ≤ 100 + ((S.m + 2 ^ (S.d + 1))) := (by decide : 1 ≤ 100).trans (Nat.le_add_right ..)
  have ha : (S.m) + ((S.d) + 1) ≤ 100 + ((S.m + 2 ^ (S.d + 1))) :=
    (Nat.add_le_add_left Nat.lt_two_pow_self.le (S.m)).trans (Nat.le_add_left ..)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Query, Format.width_vec, Format.width_vec, Format.width_vec, Format.width_bit]
    exact product S _ _ _ hs hd h₁
  · rw [Reply, Format.width_vec, Format.width_vec, Format.width_addr]
    simpa only [mul_one] using product S _ _ 1 hs ((Nat.le_add_left _ _).trans ha) h₁
  · rw [LinkGrid, Format.width_pair, Perm, Flags, Format.width_vec, Format.width_addr, Format.width_vec,
      Format.width_vec, Format.width_bit, pow_add, mul_assoc, two_mul]
    have hP := product S _ _ 1 hs ha h₁
    have hQ := product S _ _ 1 hd h₁ h₁
    simp only [mul_one] at hP hQ ⊢
    exact Nat.add_le_add hP hQ
  · rw [mul_left_comm (2 ^ ((S.d) + 1)) 100, mul_left_comm (2 ^ (S.m)) 100, pow_two]
    exact Nat.mul_le_mul_left 100 (product S _ _ _ hs hd hd)

private theorem assemble [Field F] {A B C : Format} {f : (A.pair A).obj → B.obj}
    {g : B.obj → C.obj} {k l w : ℕ}
    (first : Circuit F (A.pair A) B f k) (next : Circuit F B C g l)
    (hk : (A.pair A).width + B.width + k ≤ w) (hl : l ≤ 104 * w) :
    Circuit F A (A.pair (B.pair C)) (fun x => (x, f (x, x), g (f (x, x)))) (200 * w) := by
  have h := Circuit.id F A
  refine (h.pair (((h.pair h).comp first).comp ((Circuit.id F B).pair next))).mono ?_
  rw [Format.width_pair] at hk
  omega

private theorem mask_net [Field F] : ∃ a,
    Circuit F ((Rows S).pair (Rows S)) (Mask S) (fun x => Neighborhood.maskRows x.1 x.2) a ∧
    ((Rows S).pair (Rows S)).width + (Mask S).width + a ≤ ((2 ^ (S.m) * (100 + ((S.m + 2 ^ (S.d + 1)))) ^ 24)) :=
  Neighborhood.cheap_maskRows F (Nat.le_add_right (S.m) (2 ^ ((S.d) + 1)))
    (Nat.le_add_left (2 ^ ((S.d) + 1)) (S.m)) (Nat.le_add_left (2 ^ ((S.d) + 1)) (S.m))

private theorem twice [Field F] {A B : Format} {f : A.obj → B.obj} {c : ℕ}
    (h : Circuit F A B f c) (i j : ℕ) :
    Circuit F (.vec i (.vec j A)) (.vec i (.vec j B)) (fun x v y => f (x v y)) (2 ^ i * (2 ^ j * c)) :=
  Circuit.map _ fun _ => Circuit.map _ fun _ => h

private theorem r_net [Field F] : Circuit F (Query S) (Reply S) (Links.reply S) (2 ^ (S.m) * (2 ^ ((S.d) + 1) * (100 * (2 ^ (S.d)) ^ 2))) := by
  unfold Links.reply Query Reply
  exact twice (reverseNet F (S.d)) (S.m) ((S.d) + 1)

private theorem data_net [Field F] : Circuit F (Rows S) (Links.Data S) (Links.data S) (200 * ((2 ^ (S.m) * (100 + ((S.m + 2 ^ (S.d + 1)))) ^ 24))) := by
  obtain ⟨a, k, h⟩ := mask_net S
  have hl : (Mask S).width + 2 * (Query S).width + 2 ^ (S.m) * (2 ^ ((S.d) + 1) * (100 * (2 ^ (S.d)) ^ 2)) ≤ 104 * ((2 ^ (S.m) * (100 + ((S.m + 2 ^ (S.d + 1)))) ^ 24)) := by
    obtain ⟨h₁, _, _, h₄⟩ := bounds S
    omega
  have h' := assemble k ((query_net S).comp (r_net S)) h hl
  simp only [Function.comp_apply] at h'
  unfold Links.data Links.status Links.Data Links.Status
  exact h'

theorem links_net [Field F] : Circuit F S.format (LinkGrid S) (links S) (linkCost S) := by
  rw [← correct]
  refine ((extend_net S).comp ((data_net S).comp (finish_net S))).mono ?_
  obtain ⟨_, _, h⟩ := mask_net S
  obtain ⟨_, h₂, h₃, _⟩ := bounds S
  rw [Format.width_pair] at h
  unfold linkCost
  rw [Links.Data, Format.width_pair, Links.Status, Format.width_pair]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
open BatchDescent.Phase Rounds.Contraction

structure Size where
  F : Type
  [field : Field F]
  S : Scheme F
  W : Prices F
  V : ℕ
  t : ℕ
  V' : ℕ
  k' : ℕ

instance proofInstance069_1 : ProjectionType (@Size.field) := @Size.field

namespace Size
variable (i : Size)

abbrev k := height i.S i.t
abbrev w := max i.k i.k' + 1
abbrev p := i.S.d + 1
abbrev n := i.S.spanRows
abbrev B := 1000 + i.W.W + i.k + i.k'
abbrev T := i.B + 2 ^ i.S.d + i.S.ℓ
abbrev M := i.T + i.S.m + i.W.w + i.W.w ^ i.W.power
abbrev hosts := 2 ^ i.S.m
abbrev spans := i.hosts * 2 ^ i.n
abbrev volume := i.V + i.V'
abbrev bound (K : ℕ) := i.hosts * i.M ^ K + i.spans * i.T ^ K + i.volume * i.B ^ K

theorem b_two : 2 ≤ i.B := by unfold B; omega
theorem bt : i.B ≤ i.T := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
theorem tm : i.T ≤ i.M := by unfold M; omega
theorem t_two : 2 ≤ i.T := i.b_two.trans i.bt
theorem m_two : 2 ≤ i.M := i.t_two.trans i.tm
end Size

abbrev Outer := Poly Size.B
abbrev Short := Poly Size.T
abbrev Long := Poly Size.M
def Work (f : Size → ℕ) := ∃ K, ∀ i, f i ≤ i.bound K

variable {f g : Size → ℕ}
theorem Outer.short (h : Outer f) : Short f := h.grow Size.bt
theorem Short.long (h : Short f) : Long f := h.grow Size.tm
theorem Outer.long (h : Outer f) : Long f := h.short.long

theorem num (a : ℕ) : Outer (fun _ => a) := Poly.const Size.b_two a
theorem k : Outer Size.k := Poly.of_le Size.b_two fun i => by unfold Size.B; omega
theorem k' : Outer Size.k' := Poly.of_le Size.b_two fun i => by unfold Size.B; omega
theorem w : Outer Size.w := Poly.of_le Size.b_two fun i => by unfold Size.B Size.w; omega
theorem rate : Outer (fun i => i.W.W) := Poly.of_le Size.b_two fun i => by unfold Size.B; omega
theorem n : Outer Size.n := k.mono fun i => by unfold Size.k Size.n height Scheme.spanRows; omega
theorem neighbors : Short (fun i => 2 ^ i.S.d) := Poly.of_le Size.t_two fun i => by unfold Size.T; omega
theorem d : Short (fun i => i.S.d) := neighbors.of_exp
theorem labels : Short (fun i => i.S.ℓ) := Poly.of_le Size.t_two fun _ => Nat.le_add_left ..
theorem p : Short Size.p := d.add (num 1).short
theorem links : Short (fun i => 2 ^ i.p) := by simpa only [Size.p, pow_succ] using neighbors.mul (num 2).short
theorem m : Long (fun i => i.S.m) := Poly.of_le Size.m_two fun i => by unfold Size.M; omega
theorem limit : Long (fun i => i.W.w) := Poly.of_le Size.m_two fun i => by unfold Size.M; omega
theorem threshold : Long (fun i => i.W.w ^ i.W.power) :=
  Poly.of_le Size.m_two fun i => by unfold Size.M; omega

namespace Work
theorem mono (hf : Work f) (h : ∀ i, g i ≤ f i) : Work g :=
  let ⟨s, hs⟩ := hf
  ⟨s, fun i => (h i).trans (hs i)⟩

theorem add (hf : Work f) (hg : Work g) : Work (fun i => f i + g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨max s t + 1, fun i => (Nat.add_le_add (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_add_add_comm, add_add_add_comm (i.hosts * _ ^ s), ← mul_add, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.m_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.t_two ..)))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.b_two ..))

theorem mul (hf : Work f) (hg : Outer g) : Work (fun i => f i * g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg.bound
  refine ⟨s + t, fun i => (Nat.mul_le_mul (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_mul, add_mul]
  simp only [mul_assoc, pow_add]
  gcongr
  · exact i.bt.trans i.tm
  · exact i.bt

theorem scale (hf : Work f) (hg : Outer g) : Work (fun i => g i * f i) :=
  (hf.mul hg).mono fun _ => (mul_comm ..).le

theorem hosts (hf : Long f) : Work (fun i => i.hosts * f i) :=
  let ⟨s, hs⟩ := hf.bound
  ⟨s, fun i => (Nat.mul_le_mul_left _ (hs i)).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))⟩

theorem spans (hf : Short f) : Work (fun i => i.spans * f i) :=
  let ⟨s, hs⟩ := hf.bound
  ⟨s, fun i => (Nat.mul_le_mul_left _ (hs i)).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))⟩

theorem volume (hf : Outer f) : Work (fun i => i.volume * f i) :=
  let ⟨s, hs⟩ := hf.bound
  ⟨s, fun i => (Nat.mul_le_mul_left _ (hs i)).trans (Nat.le_add_left ..)⟩
end Work

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
open Coloring

namespace Size
variable (i : Size)
abbrev v := (Header.line i.S).width + i.W.w ^ i.W.power
abbrev c := i.W.W * (2 ^ i.S.m * i.v)
abbrev header := Header.cost i.S i.V i.t i.v i.c
abbrev dictionary := Dictionary.price i.S i.V i.t
abbrev inner := (Fmt.payload i.S.m i.V i.k).width
abbrev outer := (Fmt.payload i.S.m i.V' i.k').width

theorem stations : 2 ^ (i.S.m + i.S.h + i.S.k) ≤ i.spans := by
  rw [add_assoc, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))

end Size

theorem format : Work (fun i => i.S.format.width) := by
  refine ((Work.hosts (neighbors.long.mul m)).add (Work.spans labels)).mono fun i => ?_
  rw [Scheme.format, Fmt.width_rows, Format.width_addr, mul_add, ← mul_assoc (2 ^ i.S.m) (2 ^ i.S.h)]
  have he : 2 ^ i.S.h ≤ 2 ^ i.n := Nat.pow_le_pow_right (by decide) (by unfold Size.n Scheme.spanRows; omega)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)) _

theorem inner : Work Size.inner := by
  refine (Work.volume ((k.add (num 1)).mul (num 2))).mono fun i => ?_
  refine (Fmt.width_payload ..).trans ?_
  rw [← mul_assoc, mul_comm _ i.V]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem outer : Work Size.outer := by
  refine (Work.volume ((k'.add (num 1)).mul (num 2))).mono fun i => ?_
  refine (Fmt.width_payload ..).trans ?_
  rw [← mul_assoc, mul_comm _ i.V']
  exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

private theorem word : Outer (fun i => Header.wordSize i.S i.t) :=
  (k.add (num 1)).mono fun i => by unfold Header.wordSize Header.n Size.k height; omega

private theorem scale : Short (fun i => Header.scale i.S i.t) := by
  have hk : Outer (fun i => i.S.k) := n.mono fun i => by unfold Size.n Scheme.spanRows; omega
  refine (word.short.add ((num 1).short.add (labels.add hk.short))).mono fun i => ?_
  simp only [Header.scale, Dictionary.header, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]

theorem both : Work (fun i => i.header + i.dictionary) := by
  have factor := ((((num 1000).short.add rate.short).add scale).pow 80)
  have total := threshold.add ((((num 101).long.add m).add word.long).pow 60)
  have names := Work.hosts (total.mul (Short.long factor))
  have rows := Work.spans factor
  have bits := Work.volume ((num 80).mul (k.add (num 1)))
  refine (((format.scale (num 4)).add (names.add rows)).add bits).mono fun i => ?_
  refine (Header.cost_bound (S:=i.S) (V:=i.V) (t:=i.t) (v:=i.v) (c:=i.c)
    (P:=i.W.w ^ i.W.power) (W:=i.W.W) le_rfl le_rfl).trans ?_
  rw [add_mul, mul_assoc (2 ^ i.S.m), mul_comm _ i.V]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ i.stations) _) _) (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

theorem header : Work Size.header := both.mono fun _ => Nat.le_add_right ..
theorem dictionary : Work Size.dictionary := both.mono fun _ => Nat.le_add_left ..
theorem headers : Work (fun i => (Dictionary.headers i.S i.V i.t).width) :=
  dictionary.mono fun i => by unfold Size.dictionary Dictionary.price; omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
open Coloring Rounds.Contraction

abbrev Size.instruction (i : Size) := Terminal.instruction i.S i.V i.t i.p i.w i.n
abbrev Size.price (i : Size) := Terminal.price i.W i.S i.V i.t i.V' i.k' i.p i.w i.n

private theorem script (a : Size → ℕ) (ha : Short a) (he : Short (fun i => 2 ^ a i)) :
    Work (fun i => (Payload.Script i.S.m i.S.m (a i) i.w i.n).width) := by
  have row := Work.hosts (Short.long (w.short.add (he.mul w.short)))
  have span := Work.spans (ha.add ((num 3).short.mul w.short))
  have peer := Work.hosts (he.long.mul (m.add ha.long))
  refine (((row.add span).scale (num 2)).add peer).mono fun i => ?_
  simp only [Payload.Script, PeerLayout.input, PeerLayout.lengths, Fragments.Entry, Intervals.span,
    Format.width_pair, Format.width_vec, Format.width_addr, Size.spans, Size.hosts, pow_add]
  rw [Format.width_addr]
  exact le_of_eq (by ring)

theorem instruction : Work (fun i => i.instruction.width) := by
  have h := script Size.p p links
  have e := script (fun _ => 0) (num 0).short (num 1).short
  refine ((h.add e).add headers).mono fun i => ?_
  rw [Size.instruction, Terminal.instruction, Format.width_pair, Format.width_pair]

private theorem shipping (X J a : Size → ℕ) (hx : ∀ i, X i ≤ i.volume)
    (hj : Outer J) (ha : Short a) (he : Short (fun i => 2 ^ a i)) :
    Work (fun i => i.W.shipment i.inner i.S.m i.V i.k i.S.m (X i) (J i) (a i) i.w i.n) := by
  obtain ⟨K, hK⟩ := Prices.shipment_le
  have b := (((num 1000).add rate).add k).add hj
  have s := (((Outer.short b).add ha).add w.short).add n.short
  have l := ((((Short.long s).add m).add m).add limit).add threshold
  have posts := (num 2).short.mul he
  have names := Work.hosts ((Short.long posts).mul (l.pow K))
  have rows := Work.spans (posts.mul (s.pow K))
  have bits := Work.volume ((num 2).mul (b.pow K))
  refine (((inner.scale (num 4)).add (names.add rows)).add bits).mono fun i => ?_
  refine (hK i.F i.W i.inner i.S.m i.V i.k i.S.m (X i) (J i) (a i) i.w i.n).trans ?_
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    unfold Size.spans Size.hosts
    exact le_of_eq (by ring)
  · have hv := Nat.add_le_add (show i.V ≤ i.volume from Nat.le_add_right ..) (hx i)
    rw [← Nat.mul_two] at hv
    exact (Nat.mul_le_mul_right _ hv).trans_eq (mul_assoc ..)

theorem price : Work Size.price := by
  have a := shipping Size.V Size.k Size.p (fun _ => Nat.le_add_right ..) k p links
  have b := shipping Size.V' Size.k' (fun _ => 0) (fun _ => Nat.le_add_left ..) k' (num 0).short (num 1).short
  exact (((a.add b).add dictionary).add (((instruction.add outer).add inner).scale (num 64)))

theorem total : ∃ K, ∀ i : Size, i.header + i.price ≤
    2 ^ i.S.m * (i.M ^ K + 2 ^ i.n * i.T ^ K) + (i.V + i.V') * i.B ^ K := by
  obtain ⟨K, hK⟩ := header.add price
  exact ⟨K, fun i => (hK i).trans_eq (by unfold Size.bound Size.spans Size.hosts Size.volume; ring)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Emit
open Coloring SpanPlan
variable (m p w n : ℕ)

abbrev source := ((Perm (m + p))).pair (Ports m m (entries w p n) (entries w p n))
def emit (z : (source m p w n).obj) : ((Payload.Script m m p w n)).obj := SpanPlan.emit z.1 z.2
def cost := ((Perm (m + p))).width + emitCost m m w p n + ((((Perm (m + p))).pair (Payload.Script m m p w n)).width + 2 * ((Payload.Script m m p w n)).width)

theorem circuit (F : Type) [Field F] : Circuit F (source m p w n) (Payload.Script m m p w n) (emit m p w n) (cost m p w n) := by
  let g : (((Perm (m + p))).pair (Payload.Script m m p w n)).obj → ((Payload.Script m m p w n)).obj := fun z => ((z.2.1.1, z.1), z.2.2)
  have patch : Circuit F (((Perm (m + p))).pair (Payload.Script m m p w n)) (Payload.Script m m p w n) g
      ((((Perm (m + p))).pair (Payload.Script m m p w n)).width + 2 * ((Payload.Script m m p w n)).width) := by
    let atBit : ((Payload.Script m m p w n)).pins → (((Perm (m + p))).pair (Payload.Script m m p w n)).pins
      | .inl (.inl i) => .inr (.inl (.inl i))
      | .inl (.inr i) => .inl i
      | .inr i => .inr (.inr i)
    exact Circuit.project atBit (by rintro _ ((i|i)|i) <;> rfl)
  have write := emit_net (m:=m) (m':=m) (w:=w) (p:=p) (n:=n) id F
  have eq : g ∘ Prod.map id (SpanPlan.emit (m:=m) (m':=m) (w:=w) (p:=p) (n:=n) id) =
      emit m p w n := by
    funext x
    simp only [g, emit, SpanPlan.emit, SpanPlan.assemble, Function.comp_apply, Prod.map, id_eq]
  rw [← eq]
  exact ((Circuit.id F (Perm (m + p))).par write).comp patch

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Emit
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer
open Coloring SpanPlan

abbrev input (m z w n : ℕ) :=
  Format.pair (.vec m (entries w z n)) (.vec m (entries w 0 n))

private abbrev middle (m z w n : ℕ) :=
  Format.pair (.vec m (SpanPlan.Row w z n)) (.vec m (SpanPlan.Row w 0 n))

variable {m z w n : ℕ}

def outgoing (a : (entries w z n).obj) (b : (entries w 0 n).obj) : (Input w 0 n).obj :=
  fun i => ((b i).1, (b i).2.1, (b i).2.2, (offsets a i).2.2.2)

def script (x : (input m z w n).obj) : (Payload.Script m m 0 w n).obj :=
  SpanPlan.assemble (SpanPlan.total ∘ x.1) (SpanPlan.total ∘ x.2) (fun i => outgoing (x.1 i) (x.2 i)) (offsets ∘ x.2) id

private def gather (x : (middle m z w n).obj) : (Payload.Script m m 0 w n).obj :=
  organize id (fun i => ((x.1 i).1, (x.2 i).2.1, fun j =>
    let u := (x.2 i).2.2 j
    (u.1, u.2.1, u.2.2.1, ((x.1 i).2.2 j).2.2.2)), x.2)

private def price (w p n : ℕ) := 2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140

def cost (m z w n : ℕ) :=
  2 ^ m * price w z n + 2 ^ m * price w 0 n +
    ((middle m z w n).width + 34 * (Payload.Script m m 0 w n).width)

private theorem gather_eq : gather ∘ Prod.map (fun (x : (Format.vec m (entries w z n)).obj) i => compile (x i))
    (fun (x : (Format.vec m (entries w 0 n)).obj) i => compile (x i)) = script := by
  rfl

private theorem final (F : Type) [Field F] : Circuit F (middle m z w n) (Payload.Script m m 0 w n) gather
    ((middle m z w n).width + 34 * (Payload.Script m m 0 w n).width) := by
  apply Window.Tile.project_const
  rintro ((((⟨i, j⟩|⟨i, j⟩)|(⟨i, j⟩|⟨i, j⟩))|⟨i, j⟩)|⟨i, k, j|j|j|j⟩|⟨i, j⟩)
  · exact .inl ⟨.inl (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr _).code i j, fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr (k, .inl j))), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr (k, .inr (.inl j)))), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr (k, .inr (.inr (.inl j))))), fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr (.inr (k, .inr (.inr (.inr j))))), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr j)), fun _ => rfl⟩

theorem circuit (F : Type) [Field F] (m z w n : ℕ) :
    Circuit F (input m z w n) (Payload.Script m m 0 w n) script (cost m z w n) := by
  have stage (p : ℕ) : Circuit F (entries w p n) (SpanPlan.Row w p n) compile (price w p n) := by
    obtain ⟨k, hk, he⟩ := cheap_entries F w p n
    exact hk.mono (by unfold price; omega)
  have out := ((Circuit.map _ (fun _ : B m => stage z)).par (Circuit.map _ (fun _ : B m => stage 0))).comp (final F)
  rw [gather_eq] at out
  exact out

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
open Coloring

private def effort (i : Size) (a : ℕ) := 2 ^ i.S.m * (2 ^ (i.n + a) * (100 + (2 * i.n + a + i.w)) ^ 140)

private theorem compile (a : Size → ℕ) (ha : Short a) (he : Short (fun i => 2 ^ a i)) :
    Work (fun i => effort i (a i)) := by
  have step := (num 100).short.add ((((num 2).short.mul n.short).add ha).add w.short)
  refine (Work.spans (he.mul (step.pow 140))).mono fun i => ?_
  simp only [effort, Size.spans, Size.hosts, pow_add, mul_assoc, le_refl]

private theorem rows {a : Size → ℕ} (h : Work (fun i => effort i (a i))) :
    Work (fun i => (Format.vec i.S.m (SpanPlan.Row i.w (a i) i.n)).width) := by
  refine h.mono fun i => ?_
  obtain ⟨s, _, hs⟩ := SpanPlan.cheap_entries i.F i.w (a i) i.n
  rw [Format.width_vec]
  exact Nat.mul_le_mul_left _ (le_trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) hs)

private theorem internal : Work (fun i => (Payload.Script i.S.m i.S.m i.p i.w i.n).width) := by
  refine instruction.mono fun i => ?_
  unfold Size.instruction Terminal.instruction
  simp only [Format.width_pair]
  omega

private theorem exposed : Work (fun i => (Payload.Script i.S.m i.S.m 0 i.w i.n).width) := by
  refine instruction.mono fun i => ?_
  unfold Size.instruction Terminal.instruction
  simp only [Format.width_pair]
  omega

theorem names : Work (fun i => (Perm (i.S.m + i.p)).width) := by
  refine internal.mono fun i => ?_
  unfold Payload.Script PeerLayout.input Perm
  simp only [Format.width_pair]
  omega

theorem emit : Work (fun i => Emit.cost i.S.m i.p i.w i.n) := by
  have h := compile Size.p p links
  have r := rows h
  have write := (h.add h).add ((r.add r).add (internal.scale (num 34)))
  have patch := (names.add internal).add (internal.scale (num 2))
  refine ((names.add write).add patch).mono fun i => ?_
  simp only [Emit.cost, SpanPlan.emitCost, SpanPlan.Ports, effort, Format.width_pair, add_mul, le_refl]

theorem project : Work (fun i => Terminal.Outer.cost i.S.m i.p i.w i.n) := by
  have a := compile Size.p p links
  have b := compile (fun _ => 0) (num 0).short (num 1).short
  refine ((a.add b).add (((rows a).add (rows b)).add (exposed.scale (num 34)))).mono fun i => ?_
  change effort i i.p + effort i 0 +
    ((Format.pair (.vec i.S.m (SpanPlan.Row i.w i.p i.n)) (.vec i.S.m (SpanPlan.Row i.w 0 i.n))).width +
      34 * (Payload.Script i.S.m i.S.m 0 i.w i.n).width) ≤ _
  rw [Format.width_pair]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer
open Finset Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {V k w : ℕ}
  {u : SpanPlan.Rows S.m w 0 S.spanRows}

structure Aligned (S : Scheme F) (r : S.format.obj) (u : SpanPlan.Rows S.m w 0 S.spanRows) : Prop where
  size : ∀ i j, SpanPlan.len (u i) j = S.extent r i j
  order : ∀ i j, SpanPlan.pos (u i) j = j

theorem zero (i : B 0) : i = 0 := Fin.eq_zero i

namespace Aligned
variable (ha : Aligned S r u) (h : S.Fits r V k) (hk : k < w)
include ha

theorem unique (v : B S.m) : SpanPlan.Unique (u v) := by
  intro i j _ _ _ he
  simpa only [ha.order] using he

include h hk

theorem small (v : B S.m) : (∑ j, SpanPlan.len (u v) j) < 2 ^ w := by
  simp_rw [ha.size, ← S.load_eq]
  exact (h.2 v).trans_lt (Nat.pow_lt_pow_right (by decide) hk)

theorem fits (v : B S.m) : SpanPlan.Fits (u v) :=
  fun _ => (sum_le_sum_of_subset (subset_univ _)).trans_lt (ha.small h hk v)

theorem length (v : B S.m) : (((SpanPlan.pack (u v)).1 0).val) = S.load r v := by
  rw [SpanPlan.lengths _ (ha.fits h hk _) 0, S.load_eq]
  change (∑ j with SpanPlan.port (u v) j = 0, SpanPlan.len (u v) j) = _
  simp [zero, ha.size]

theorem start (v : B S.m) (j : B S.spanRows) : SpanPlan.start (u v) j = S.start r v j := by
  rw [SpanPlan.start, SpanPlan.starts _ (ha.fits h hk _), Scheme.start]
  change (∑ i with SpanPlan.port (u v) i = SpanPlan.port (u v) j ∧
    SpanPlan.pos (u v) i < SpanPlan.pos (u v) j, SpanPlan.len (u v) i) = _
  simp only [zero, true_and, ha.order, ha.size]

theorem at_bit (i : S.exposed r) :
    let v := S.owner r i
    let j := S.spanIndex i.val.1
    Payload.Script.At (SpanPlan.pack (u v)).2 0 (S.index r h i).2.val
      (SpanPlan.offset (u v) j + i.val.2.val) := by
  intro v j
  apply SpanPlan.Hit.at_bit
  refine ⟨j, i.val.2.val, zero _, ?_, ?_, rfl⟩
  · rw [ha.size]
    simp [j, v, Scheme.extent, Scheme.owner, i.property]
  · rw [ha.start h hk, S.index_val]

end Aligned
end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper

namespace CoefficientTensor

variable {X Y Z U V W X' Y' Z' : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]

def Restricts (A : Tensor Coeff X Y Z) (B : Tensor Coeff U V W) : Prop :=
  ∃ (a : U → X → Coeff) (b : V → Y → Coeff) (c : W → Z → Coeff),
    B = Tensor.restrict a b c A

theorem Restricts.refl (A : Tensor Coeff X Y Z) : Restricts A A := by
  classical
  exact ⟨_, _, _, (Tensor.restrict_identity A).symm⟩

theorem Restricts.trans [Fintype U] [Fintype V] [Fintype W]
    {A : Tensor Coeff X Y Z} {B : Tensor Coeff U V W} {C : Tensor Coeff X' Y' Z'}
    (hAB : Restricts A B) (hBC : Restricts B C) : Restricts A C := by
  rcases hAB with ⟨a, b, c, rfl⟩
  rcases hBC with ⟨d, e, f, rfl⟩
  exact ⟨Tensor.composeRestrictionMatrix d a, Tensor.composeRestrictionMatrix e b,
    Tensor.composeRestrictionMatrix f c, Tensor.restrict_restrict a b c d e f A⟩

theorem Restricts.pullback (A : Tensor Coeff X Y Z)
    (f : U → X) (g : V → Y) (h : W → Z) :
    Restricts A (Tensor.pullback f g h A) := by
  classical
  exact ⟨_, _, _, Tensor.pullback_eq_restrict f g h A⟩

theorem Restricts.rankAtMost {A : Tensor Coeff X Y Z} {B : Tensor Coeff U V W}
    {r : ℕ} (hAB : Restricts A B) (hA : Tensor.RankAtMost A r) :
    Tensor.RankAtMost B r := by
  rcases hAB with ⟨a, b, c, rfl⟩
  exact hA.restrict a b c

end CoefficientTensor

structure TensorRep where
  xDim : ℕ
  yDim : ℕ
  zDim : ℕ
  coeff : Tensor Coeff (Fin xDim) (Fin yDim) (Fin zDim)

namespace TensorRep

noncomputable def ofTensor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) : TensorRep where
  xDim := Fintype.card X
  yDim := Fintype.card Y
  zDim := Fintype.card Z
  coeff := Tensor.pullback (Fintype.equivFin X).symm
    (Fintype.equivFin Y).symm (Fintype.equivFin Z).symm T

def Restricts (A B : TensorRep) : Prop := CoefficientTensor.Restricts A.coeff B.coeff

theorem Restricts.refl (A : TensorRep) : Restricts A A :=
  CoefficientTensor.Restricts.refl A.coeff

theorem Restricts.trans {A B C : TensorRep}
    (hAB : Restricts A B) (hBC : Restricts B C) : Restricts A C :=
  CoefficientTensor.Restricts.trans hAB hBC

theorem restricts_ofTensor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) :
    CoefficientTensor.Restricts T (ofTensor T).coeff :=
  CoefficientTensor.Restricts.pullback T _ _ _

theorem ofTensor_restricts {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) :
    CoefficientTensor.Restricts (ofTensor T).coeff T := by
  have h := CoefficientTensor.Restricts.pullback (ofTensor T).coeff
    (Fintype.equivFin X) (Fintype.equivFin Y) (Fintype.equivFin Z)
  have heq : Tensor.pullback (Fintype.equivFin X) (Fintype.equivFin Y)
      (Fintype.equivFin Z) (ofTensor T).coeff = T := by
    funext x y z
    simp only [ofTensor, Tensor.pullback, Equiv.symm_apply_apply]
  rcases h with ⟨a, b, c, hc⟩
  exact ⟨a, b, c, heq.symm.trans hc⟩

theorem Restricts.ofTensor {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor Coeff X Y Z} {U' : Tensor Coeff U V W}
    (h : CoefficientTensor.Restricts T U') : Restricts (ofTensor T) (ofTensor U') :=
  (ofTensor_restricts T).trans (h.trans (restricts_ofTensor U'))

def Equivalent (A B : TensorRep) : Prop := Restricts A B ∧ Restricts B A

instance mutualRestriction : Setoid TensorRep where
  r := Equivalent
  iseqv := ⟨fun A => ⟨.refl A, .refl A⟩,
    fun h => ⟨h.2, h.1⟩,
    fun hAB hBC => ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩⟩

theorem equivalent_ofTensor_coeff (A : TensorRep) : Equivalent (ofTensor A.coeff) A :=
  ⟨ofTensor_restricts A.coeff, restricts_ofTensor A.coeff⟩

end TensorRep

def TensorClass := Quotient TensorRep.mutualRestriction

namespace TensorClass

def ofRep (A : TensorRep) : TensorClass := Quotient.mk _ A

noncomputable def ofTensor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) : TensorClass := ofRep (TensorRep.ofTensor T)

theorem ofRep_eq {A B : TensorRep} (h : TensorRep.Equivalent A B) :
    ofRep A = ofRep B := Quotient.sound h

theorem ofTensor_coeff (A : TensorRep) : ofTensor A.coeff = ofRep A :=
  ofRep_eq (TensorRep.equivalent_ofTensor_coeff A)

theorem ofTensor_eq {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor Coeff X Y Z} {S : Tensor Coeff U V W}
    (hTS : CoefficientTensor.Restricts T S)
    (hST : CoefficientTensor.Restricts S T) : ofTensor T = ofTensor S :=
  ofRep_eq ⟨TensorRep.Restricts.ofTensor hTS, TensorRep.Restricts.ofTensor hST⟩

theorem ofTensor_pullback_equiv {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor Coeff X Y Z) (f : U ≃ X) (g : V ≃ Y) (h : W ≃ Z) :
    ofTensor (Tensor.pullback f g h T) = ofTensor T := by
  apply ofTensor_eq
  · have h' := CoefficientTensor.Restricts.pullback (Tensor.pullback f g h T)
      f.symm g.symm h.symm
    have heq : Tensor.pullback f.symm g.symm h.symm (Tensor.pullback f g h T) = T := by
      funext x y z
      simp only [Tensor.pullback, Equiv.apply_symm_apply]
    rw [heq] at h'
    exact h'
  · exact CoefficientTensor.Restricts.pullback T f g h

instance : LE TensorClass where
  le A B := Quotient.liftOn₂ A B (fun a b => TensorRep.Restricts b a) (by
    intro A B A' B' hA hB
    apply propext
    exact ⟨fun h => hB.2.trans (h.trans hA.1),
      fun h => hB.1.trans (h.trans hA.2)⟩)

instance : PartialOrder TensorClass where
  le := (· ≤ ·)
  le_refl := by
    intro A
    induction A using Quotient.inductionOn with | h a =>
      exact TensorRep.Restricts.refl a
  le_trans := by
    intro A B C
    induction A using Quotient.inductionOn with | h A =>
      induction B using Quotient.inductionOn with | h B =>
        induction C using Quotient.inductionOn with | h C =>
          exact fun hAB hBC => TensorRep.Restricts.trans hBC hAB
  le_antisymm := by
    intro A B
    induction A using Quotient.inductionOn with | h A =>
      induction B using Quotient.inductionOn with | h B =>
        exact fun hAB hBA => Quotient.sound ⟨hBA, hAB⟩

theorem ofTensor_le {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor Coeff X Y Z} {S : Tensor Coeff U V W}
    (h : CoefficientTensor.Restricts T S) : ofTensor S ≤ ofTensor T :=
  TensorRep.Restricts.ofTensor h

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Upper
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper.CoefficientTensor

section Algebra

variable {K X Y Z U V W X' Y' Z' U' V' W' : Type*} [CommSemiring K]

def blockSum (T : Tensor K X Y Z) (S : Tensor K U V W) :
    Tensor K (X ⊕ U) (Y ⊕ V) (Z ⊕ W)
  | .inl x, .inl y, .inl z => T x y z
  | .inr u, .inr v, .inr w => S u v w
  | _, _, _ => 0

def blockMatrix (A : X' → X → K) (D : U' → U → K) :
    (X' ⊕ U') → (X ⊕ U) → K
  | .inl x', .inl x => A x' x
  | .inr u', .inr u => D u' u
  | _, _ => 0

@[simp] theorem blockSum_inl (T : Tensor K X Y Z) (S : Tensor K U V W)
    (x : X) (y : Y) (z : Z) :
    blockSum T S (.inl x) (.inl y) (.inl z) = T x y z := rfl

@[simp] theorem blockSum_inr (T : Tensor K X Y Z) (S : Tensor K U V W)
    (u : U) (v : V) (w : W) :
    blockSum T S (.inr u) (.inr v) (.inr w) = S u v w := rfl

theorem restrict_blockSum
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (A : X' → X → K) (B : Y' → Y → K) (C : Z' → Z → K)
    (D : U' → U → K) (E : V' → V → K) (F : W' → W → K)
    (T : Tensor K X Y Z) (S : Tensor K U V W) :
    Tensor.restrict (blockMatrix A D) (blockMatrix B E) (blockMatrix C F)
      (blockSum T S) = blockSum (Tensor.restrict A B C T) (Tensor.restrict D E F S) := by
  funext x y z
  rcases x with x | u <;> rcases y with y | v <;> rcases z with z | w <;>
    simp [Tensor.restrict, blockSum, blockMatrix, Fintype.sum_sum_type]

theorem pullback_blockSum (T : Tensor K X Y Z) (S : Tensor K U V W)
    (a : X' → X) (b : Y' → Y) (c : Z' → Z)
    (d : U' → U) (e : V' → V) (f : W' → W) :
    Tensor.pullback (Sum.map a d) (Sum.map b e) (Sum.map c f) (blockSum T S) =
      blockSum (Tensor.pullback a b c T) (Tensor.pullback d e f S) := by
  funext x y z
  rcases x with x | u <;> rcases y with y | v <;> rcases z with z | w <;> rfl

end Algebra

section Restriction

variable {X Y Z U V W X' Y' Z' U' V' W' : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]
variable [Fintype U] [Fintype V] [Fintype W]

theorem Restricts.blockSum
    {T : Tensor Coeff X Y Z} {T' : Tensor Coeff X' Y' Z'}
    {S : Tensor Coeff U V W} {S' : Tensor Coeff U' V' W'}
    (hT : Restricts T T') (hS : Restricts S S') :
    Restricts (blockSum T S) (blockSum T' S') := by
  rcases hT with ⟨A, B, C, rfl⟩
  rcases hS with ⟨D, E, F, rfl⟩
  exact ⟨blockMatrix A D, blockMatrix B E, blockMatrix C F,
    (restrict_blockSum A B C D E F T S).symm⟩

theorem Restricts.product
    {T : Tensor Coeff X Y Z} {T' : Tensor Coeff X' Y' Z'}
    {S : Tensor Coeff U V W} {S' : Tensor Coeff U' V' W'}
    (hT : Restricts T T') (hS : Restricts S S') :
    Restricts (Tensor.product T S) (Tensor.product T' S') := by
  rcases hT with ⟨A, B, C, rfl⟩
  rcases hS with ⟨D, E, F, rfl⟩
  exact ⟨fun x u => A x.1 u.1 * D x.2 u.2,
    fun y v => B y.1 v.1 * E y.2 v.2,
    fun z w => C z.1 w.1 * F z.2 w.2,
    (Tensor.restrict_product A B C D E F T S).symm⟩

end Restriction

end OAI.LinearAlgebra.MatrixExponent.Upper.CoefficientTensor
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper
namespace CoefficientTensor

def natTensor (n : ℕ) : Tensor Coeff (Fin n) (Fin n) (Fin n) :=
  fun x y z => if x = y ∧ x = z then 1 else 0

theorem restrict_natTensor {X Y Z : Type*} (n : ℕ)
    (a : X → Fin n → Coeff) (b : Y → Fin n → Coeff) (c : Z → Fin n → Coeff) :
    Tensor.restrict a b c (natTensor n) =
      fun x y z => ∑ i, a x i * b y i * c z i := by
  classical
  funext x y z
  simp [Tensor.restrict, natTensor, mul_ite, ite_and]

theorem rankAtMost_natTensor (n : ℕ) : Tensor.RankAtMost (natTensor n) n := by
  classical
  refine ⟨fun i x => if i = x then 1 else 0,
    fun i y => if i = y then 1 else 0,
    fun i z => if i = z then 1 else 0, ?_⟩
  funext x y z
  by_cases hxy : x = y <;> by_cases hxz : x = z <;>
    simp_all [natTensor, Tensor.rankOne, mul_ite, eq_comm]

theorem rankAtMost_iff_natTensor_restricts {X Y Z : Type*}
    (T : Tensor Coeff X Y Z) (n : ℕ) :
    Tensor.RankAtMost T n ↔ Restricts (natTensor n) T := by
  constructor
  · rintro ⟨a, b, c, h⟩
    refine ⟨fun x i => a i x, fun y i => b i y, fun z i => c i z, ?_⟩
    simpa only [restrict_natTensor, Tensor.rankOne] using h
  · intro h
    exact h.rankAtMost (rankAtMost_natTensor n)

theorem natTensor_add_pullback (r s : ℕ) :
    Tensor.pullback (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s))
      finSumFinEquiv finSumFinEquiv (natTensor (r + s)) =
      blockSum (natTensor r) (natTensor s) := by
  funext x y z
  simp only [Tensor.pullback, natTensor, Equiv.apply_eq_iff_eq]
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp [blockSum, natTensor]

theorem natTensor_add_restricts (r s : ℕ) :
    Restricts (natTensor (r + s)) (blockSum (natTensor r) (natTensor s)) := by
  have h := Restricts.pullback (natTensor (r + s))
    (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)) finSumFinEquiv finSumFinEquiv
  rwa [natTensor_add_pullback] at h

theorem rankAtMost_blockSum {X Y Z U V W : Type*}
    {T : Tensor Coeff X Y Z} {S : Tensor Coeff U V W} {r s : ℕ}
    (hT : Tensor.RankAtMost T r) (hS : Tensor.RankAtMost S s) :
    Tensor.RankAtMost (blockSum T S) (r + s) := by
  apply (rankAtMost_iff_natTensor_restricts (blockSum T S) (r + s)).mpr
  exact (natTensor_add_restricts r s).trans
    (((rankAtMost_iff_natTensor_restricts T r).mp hT).blockSum
      ((rankAtMost_iff_natTensor_restricts S s).mp hS))

variable {X Y Z U V W : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]

theorem rankAtMost_card (T : Tensor Coeff X Y Z) :
    Tensor.RankAtMost T (Fintype.card (X × Y × Z)) := by
  classical
  let a : (X × Y × Z) → X → Coeff :=
    fun p x => if p.1 = x then T p.1 p.2.1 p.2.2 else 0
  let b : (X × Y × Z) → Y → Coeff := fun p y => if p.2.1 = y then 1 else 0
  let c : (X × Y × Z) → Z → Coeff := fun p z => if p.2.2 = z then 1 else 0
  have h := Tensor.rankAtMost_sum_rankOne a b c
  have heq : (fun x y z => ∑ p, Tensor.rankOne (a p) (b p) (c p) x y z) = T := by
    funext x y z
    simp [a, b, c, Tensor.rankOne, Fintype.sum_prod_type, mul_ite]
  rwa [heq] at h

theorem rankAtMost_finite (T : Tensor Coeff X Y Z) :
    ∃ n : ℕ, Tensor.RankAtMost T n :=
  ⟨_, rankAtMost_card T⟩

theorem natTensor_restricts_of_le {r s : ℕ} (h : r ≤ s) :
    Restricts (natTensor s) (natTensor r) := by
  have hp := Restricts.pullback (natTensor s) (Fin.castLE h) (Fin.castLE h) (Fin.castLE h)
  have heq : Tensor.pullback (Fin.castLE h) (Fin.castLE h) (Fin.castLE h)
      (natTensor s) = natTensor r := by
    funext x y z
    simp [Tensor.pullback, natTensor, Fin.ext_iff]
  rwa [heq] at hp

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem rankAtMost_mono {T : Tensor Coeff X Y Z} {r s : ℕ}
    (hT : Tensor.RankAtMost T r) (hrs : r ≤ s) : Tensor.RankAtMost T s := by
  apply (rankAtMost_iff_natTensor_restricts T s).mpr
  exact (natTensor_restricts_of_le hrs).trans
    ((rankAtMost_iff_natTensor_restricts T r).mp hT)

theorem nonzero_restricts_natTensor_one {T : Tensor Coeff X Y Z} (hT : T ≠ 0) :
    Restricts T (natTensor 1) := by
  classical
  have hex : ∃ x y z, T x y z ≠ 0 := by
    by_contra h
    apply hT
    funext x y z
    exact Classical.byContradiction (fun hn => h ⟨x, y, z, hn⟩)
  obtain ⟨x, y, z, hxyz⟩ := hex
  refine ⟨fun _ i => if i = x then (T x y z)⁻¹ else 0,
    fun _ j => if j = y then 1 else 0,
    fun _ k => if k = z then 1 else 0, ?_⟩
  funext i j k
  have hij : i = j := Subsingleton.elim _ _
  have hik : i = k := Subsingleton.elim _ _
  subst j
  subst k
  simp [Tensor.restrict, natTensor, ite_mul, mul_ite, hxyz]

noncomputable def rank (T : Tensor Coeff X Y Z) : ℕ := by
  classical
  exact Nat.find (rankAtMost_finite T)

theorem rank_spec (T : Tensor Coeff X Y Z) : Tensor.RankAtMost T (rank T) := by
  classical
  exact Nat.find_spec (rankAtMost_finite T)

theorem rank_le_iff (T : Tensor Coeff X Y Z) (n : ℕ) :
    rank T ≤ n ↔ Tensor.RankAtMost T n := by
  classical
  constructor
  · exact rankAtMost_mono (rank_spec T)
  · exact Nat.find_min' (rankAtMost_finite T)

theorem rank_mono [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor Coeff X Y Z} {S : Tensor Coeff U V W} (h : Restricts T S) :
    rank S ≤ rank T :=
  (rank_le_iff S _).mpr (h.rankAtMost (rank_spec T))

theorem rank_product_le [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor Coeff X Y Z) (S : Tensor Coeff U V W) :
    rank (Tensor.product T S) ≤ rank T * rank S :=
  (rank_le_iff _ _).mpr ((rank_spec T).product (rank_spec S))

theorem rank_blockSum_le [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor Coeff X Y Z) (S : Tensor Coeff U V W) :
    rank (blockSum T S) ≤ rank T + rank S :=
  (rank_le_iff _ _).mpr (rankAtMost_blockSum (rank_spec T) (rank_spec S))

theorem rank_eq_zero_iff (T : Tensor Coeff X Y Z) : rank T = 0 ↔ T = 0 := by
  constructor
  · intro h
    have hr := rank_spec T
    rw [h] at hr
    rcases hr with ⟨a, b, c, heq⟩
    funext x y z
    simpa using congrFun (congrFun (congrFun heq x) y) z
  · rintro rfl
    exact Nat.eq_zero_of_le_zero
      ((rank_le_iff (0 : Tensor Coeff X Y Z) 0).mpr Tensor.rankAtMost_zero)

end CoefficientTensor

namespace TensorRep

noncomputable def rank (T : TensorRep) : ℕ := CoefficientTensor.rank T.coeff

theorem Restricts.rank_le {A B : TensorRep} (h : Restricts A B) : rank B ≤ rank A :=
  CoefficientTensor.rank_mono h

theorem Equivalent.rank_eq {A B : TensorRep} (h : Equivalent A B) : rank A = rank B :=
  Nat.le_antisymm h.2.rank_le h.1.rank_le

end TensorRep

namespace TensorClass

theorem ofTensor_natTensor_add (r s : ℕ) :
    ofTensor (CoefficientTensor.natTensor (r + s)) =
      ofTensor (CoefficientTensor.blockSum
        (CoefficientTensor.natTensor r) (CoefficientTensor.natTensor s)) := by
  have h := ofTensor_pullback_equiv (CoefficientTensor.natTensor (r + s))
    (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)) finSumFinEquiv finSumFinEquiv
  rw [CoefficientTensor.natTensor_add_pullback] at h
  exact h.symm

theorem ofTensor_natTensor_one :
    ofTensor (CoefficientTensor.natTensor 1) =
      ofTensor (fun (_ _ _ : PUnit) => (1 : Coeff)) := by
  let e : PUnit ≃ Fin 1 := Equiv.ofUnique _ _
  have h := ofTensor_pullback_equiv (CoefficientTensor.natTensor 1) e e e
  have heq : Tensor.pullback e e e (CoefficientTensor.natTensor 1) =
      fun (_ _ _ : PUnit) => (1 : Coeff) := by
    funext x y z
    have hxy : x = y := Subsingleton.elim _ _
    have hxz : x = z := Subsingleton.elim _ _
    subst y
    subst z
    simp [Tensor.pullback, CoefficientTensor.natTensor]
  rw [heq] at h
  exact h.symm

theorem ofTensor_natTensor_zero :
    ofTensor (CoefficientTensor.natTensor 0) =
      ofTensor (0 : Tensor Coeff Empty Empty Empty) := by
  apply ofTensor_eq
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
    funext x
    exact Empty.elim x
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
    funext x
    exact Fin.elim0 x

noncomputable def rank : TensorClass → ℕ :=
  Quotient.lift TensorRep.rank (fun _ _ h => h.rank_eq)

@[simp] theorem rank_ofRep (T : TensorRep) : rank (ofRep T) = T.rank := rfl

theorem rank_mono {A B : TensorClass} (h : A ≤ B) : rank A ≤ rank B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      exact TensorRep.Restricts.rank_le h

theorem rank_ofTensor {X Y Z : Type*} (T : Tensor Coeff X Y Z) [Fintype X] [Fintype Y] [Fintype Z] :
    rank (ofTensor T) = CoefficientTensor.rank T := by
  apply Nat.le_antisymm
  · exact CoefficientTensor.rank_mono (TensorRep.restricts_ofTensor T)
  · exact CoefficientTensor.rank_mono (TensorRep.ofTensor_restricts T)

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Upper
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

open OAI.MatrixMultiplication.Foundation

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Upper

variable {X Y Z : Type*}

def weightedPolynomial (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ) :
    Tensor (Polynomial Coeff) X Y Z :=
  fun x y z => Polynomial.monomial (wx x + wy y + wz z).toNat (T x y z)

theorem weightedPolynomial_eval (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ) (t : Coeff) :
    (fun x y z => (weightedPolynomial T wx wy wz x y z).eval t) =
      weightedFamily T wx wy wz t := by
  funext x y z
  simp [weightedPolynomial, weightedFamily, Polynomial.eval_monomial, mul_comm]

theorem weightedPolynomial_coeff_zero (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ)
    (h : ∀ x y z, T x y z ≠ 0 → 0 ≤ wx x + wy y + wz z)
    (x : X) (y : Y) (z : Z) :
    (weightedPolynomial T wx wy wz x y z).coeff 0 =
      weightedLimit T wx wy wz x y z := by
  have heq := (weightedPolynomial_eval T wx wy wz 0).trans
    (weightedFamily_zero T wx wy wz h)
  simpa only [Polynomial.coeff_zero_eq_eval_zero] using
    congrFun (congrFun (congrFun heq x) y) z

theorem weightedPolynomial_natDegree_le (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ) {D : ℕ}
    (hD : ∀ x y z, T x y z ≠ 0 → (wx x + wy y + wz z).toNat ≤ D)
    (x : X) (y : Y) (z : Z) :
    (weightedPolynomial T wx wy wz x y z).natDegree ≤ D := by
  by_cases hT : T x y z = 0
  · simp [weightedPolynomial, hT]
  · exact (Polynomial.natDegree_monomial_le (T x y z)).trans (hD x y z hT)

theorem weightedPolynomial_degree_le (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ) {D : ℕ}
    (hD : ∀ x y z, T x y z ≠ 0 → (wx x + wy y + wz z).toNat ≤ D)
    (x : X) (y : Y) (z : Z) :
    (weightedPolynomial T wx wy wz x y z).degree ≤ D :=
  Polynomial.degree_le_of_natDegree_le
    (weightedPolynomial_natDegree_le T wx wy wz hD x y z)

theorem weightedPolynomial_degree_le_one (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ)
    (h : ∀ x y z, T x y z ≠ 0 →
      wx x + wy y + wz z = 0 ∨ wx x + wy y + wz z = 1)
    (x : X) (y : Y) (z : Z) :
    (weightedPolynomial T wx wy wz x y z).degree ≤ (1 : ℕ) := by
  apply weightedPolynomial_degree_le T wx wy wz
  intro u v w hT
  rcases h u v w hT with hw | hw <;> simp [hw]

theorem weightedPolynomial_eval_mem_restrictionOrbit
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ)
    (h : ∀ x y z, T x y z ≠ 0 → 0 ≤ wx x + wy y + wz z)
    {t : Coeff} (ht : t ≠ 0) :
    (fun x y z => (weightedPolynomial T wx wy wz x y z).eval t) ∈
      LocalTensor.orbit T := by
  rw [weightedPolynomial_eval]
  exact weightedFamily_mem_restrictionOrbit T wx wy wz h ht

theorem restrictionOrbit_trans
    {X' Y' Z' X'' Y'' Z'' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Tensor Coeff X Y Z} {U : Tensor Coeff X' Y' Z'} {V : Tensor Coeff X'' Y'' Z''}
    (hTU : U ∈ LocalTensor.orbit T)
    (hUV : V ∈ LocalTensor.orbit U) :
    V ∈ LocalTensor.orbit T := by
  rcases hTU with ⟨A, B, C, rfl⟩
  rcases hUV with ⟨D, E, F, rfl⟩
  exact ⟨Tensor.composeRestrictionMatrix D A, Tensor.composeRestrictionMatrix E B,
    Tensor.composeRestrictionMatrix F C, Tensor.restrict_restrict A B C D E F T⟩

end OAI.LinearAlgebra.MatrixExponent.Upper
end
end

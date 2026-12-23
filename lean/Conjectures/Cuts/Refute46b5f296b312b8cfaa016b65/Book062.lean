import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book051
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book059
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (D : Template F)

structure Binning (a H T R : ℕ) (θ : ℝ) : Prop where
  ha : a < D.scheme.h
  hH : (4 * 5) ^ 300 < H
  hT : 0 < T
  hR : 0 < R
  hRT : R * H ^ 2 ≤ T
  floor : 0 < θ

namespace Binning
variable {D} {a H T R : ℕ} {θ L : ℝ} (B : D.Binning a H T R θ)

omit [Field F] in
theorem pos (B : D.Binning a H T R θ) : 0 < H := (Nat.zero_le _).trans_lt B.hH

abbrev depth (_ : D.Binning a H T R θ) := Presents.Plan.depth H θ
abbrev raw := Parcel.scheme D.scheme (D.childM a) (D.childD a 5) a (Sheet.slots H) B.depth
abbrev target := B.raw.padded R
abbrev frame (r : D.format.obj) := D.childFrame a B.ha 5 H T r B.pos B.depth
abbrev data (r : D.format.obj) : B.target.format.obj := Parcel.encode D.scheme (B.frame r)

variable {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} (p : D.Presents r P)

structure Trial (L : ℝ) where
  ready : P.Ready 5 H T L θ
  slack : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a)
  ext : ((wd x + wd y : ℕ) : ℝ) * H ≤ L
  neutral : ∀ v, P.diagram.arity v = 0 → ∀ t, Transcript.sample (P.diagram.table v) t = 1
  loopless : ∀ i, P.diagram.source i ≠ P.diagram.target i
  plan : p.Plan B.ha 5 H T

namespace Trial
variable {B p} (t : B.Trial p L)

private theorem five : 0 < 5 := by decide
abbrev cells := t.plan.cells five B.pos B.hT t.ready t.slack
abbrev bin := t.plan.bin five B.pos B.hT t.ready t.slack

theorem sep : (Cells.before P).Separated (t.cells.seat t.bin) :=
  t.plan.separated five B.pos B.hT t.ready t.slack t.loopless
theorem room : t.plan.Room B.depth := t.plan.room five B.pos B.hT t.ready t.slack B.floor

abbrev layout := t.plan.manifest B.pos five B.hT t.ready t.slack t.room
abbrev input := t.plan.input five B.pos B.hT t.ready t.slack B.hH B.hR B.hRT t.ext
abbrev post : B.target.Presentation (B.data r) t.input.diagram :=
  t.layout.padded t.sep t.neutral p.directed R

theorem directed : t.post.Directed := t.layout.padded_directed t.sep t.neutral p.directed R

def chart : t.input.HostChart B.target (B.data r) where
  host := Child.host p.host (D.scheme.h - a)
  block := (cellIndex a).toEmbedding
  adjacent _ _ hij _ := ⟨_, Presents.Plan.reach (p := p) (ha := B.ha) five hij⟩
  reciprocal := (Presents.Plan.childPresent p B.ha).reciprocal five P.sym _ _

def mobile (B : D.Binning a H T R θ) (v : B.target.Vtx) := decide (v.2.2 ≠ 0)

theorem location (v : t.input.diagram.V) :
    ((t.post.vertex v).1, (t.post.vertex v).2.1) = t.chart.coord (t.input.grid.cell v) := rfl

theorem flag (v : t.input.diagram.V) : decide (t.input.mobile v) = mobile B (t.post.vertex v) := by
  unfold mobile
  apply decide_eq_decide.mpr
  change v.val.2 ≠ none ↔ Sheet.number H v.val.2 ≠ 0
  rw [← Sheet.number_none H, (Sheet.number H).injective.ne_iff]

abbrev normal (q : ℕ) := t.chart.normalized t.post t.directed q
abbrev order := t.post.toOrdered t.directed
abbrev atlas (q : ℕ) := t.chart.next t.post t.directed q

theorem placed (q : ℕ) : (t.normal q).Placed t.order (t.atlas q).coord
    (fun i => ((t.atlas q).tone q i).val) (mobile B) :=
  t.chart.normalized_placed t.post t.directed q (mobile B) t.location t.flag

theorem ranks (q : ℕ) (h : 2 ≤ q) : (t.normal q).LocalRanks :=
  t.chart.normalized_ranks t.post t.directed q h (mobile B) t.location t.flag

theorem eval (q : ℕ) : (t.normal q).diagram.eval = P.diagram.eval :=
  (t.input.normalize_eval _ _ _).trans
    (t.plan.input_eval five B.pos B.hT t.ready t.slack t.loopless B.hH B.hR B.hRT t.ext t.neutral)

theorem seats (q : ℕ) : Fintype.card (t.normal q).V * 2 ^ a ≤ 2 * P.seats := t.cells.seats

end Trial
end Binning
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)

theorem fields :
    b.target.ℓ = 2 ^ b.depth * (Sheet.slots H + (D.scheme.ℓ + 2 ^ D.scheme.e * (b.target.d + (Sheet.slots H + b.depth)))) :=
  Parcel.width D.scheme _ _ _

theorem shape : b.target.m = D.scheme.m + (D.scheme.h - a + 1) ∧ b.target.h = a ∧
    b.target.d = D.childD a 5 ∧ b.target.k = Sheet.slots H ∧ b.target.e = b.depth + D.scheme.e + 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem capacity : 2 ^ b.target.m * 2 ^ b.target.h = 2 * (2 ^ D.scheme.m * 2 ^ D.scheme.h) := by
  rw [b.shape.1, b.shape.2.1, ← pow_add, ← pow_add, ← pow_succ']
  have := b.ha
  congr 1; omega

private theorem clog_bound (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * (n + 1) := by
  cases h : Nat.clog 2 n with
  | zero => rw [pow_zero]; omega
  | succ i =>
    have he : ¬ n ≤ 2 ^ i := by
      intro hn
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
      omega
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (by omega)

private theorem large (n : ℕ) (h : 2 ≤ n) : 64 ≤ (4 * 5 : ℕ) ^ n :=
  (by decide : 64 ≤ (4 * 5 : ℕ) ^ 2).trans (Nat.pow_le_pow_right (by decide) h)

private theorem bounded_slots {N K : ℕ} (n : ℕ) (h : N < K) :
    2 ^ min n (Nat.clog 2 N) ≤ 2 * K :=
  (Nat.pow_le_pow_right (by decide) (min_le_right ..)).trans
    ((clog_bound N).trans (Nat.mul_le_mul_left 2 h))

theorem nav_bound (hd : D.scheme.d ≤ 4) : 2 ^ (b.target.d + 1) ≤ H ^ 10 := by
  have hH : 64 ≤ H := (large 300 (by decide)).trans b.hH.le
  have hw : 2 ^ Child.width (D.scheme.h - a) 5 ≤ 2 * H := bounded_slots _ b.hH
  have hs : 2 ^ (D.scheme.d + Child.width (D.scheme.h - a) 5 + 1) ≤ H ^ 2 := calc
    _ = (2 ^ D.scheme.d * 2 ^ Child.width (D.scheme.h - a) 5) * 2 := by rw [pow_succ, pow_add]
    _ ≤ (2 ^ 4 * (2 * H)) * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) hw)
    _ = 64 * H := by ring
    _ ≤ H ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right H hH
  change 2 ^ ((D.scheme.d + Child.width (D.scheme.h - a) 5 + 1) * 3 + 1) ≤ _
  rw [pow_succ, pow_mul]
  calc
    _ ≤ (H ^ 2) ^ 3 * H := Nat.mul_le_mul (Nat.pow_le_pow_left hs _) (by omega)
    _ = H ^ 7 := by rw [← pow_mul, ← pow_succ]
    _ ≤ _ := Nat.pow_le_pow_right b.pos (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring Packing Rounds BatchDescent
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {a H T R : ℕ} {θ L : ℝ}
    (b : D.Binning a H T R θ)

def pointer (q : (D.Sheet (D.scheme.h - a)).obj) (z : B ((D.scheme.h - a) + 1)) (l : B a) (e : B b.target.e) : Option (B 0 × Trail.Stub D.scheme) :=
  let u := (Parcel.index b.depth D.scheme.e).symm ((Pattern.tag b.raw.e).symm e).2
  (Sheet.find D q b.depth z u.2.1).map (fun j => (0, D.position a b.ha.le l j, 0, u.2.2))

def marked (q : (D.Sheet (D.scheme.h - a)).obj) (z : B ((D.scheme.h - a) + 1)) (l : B a) (s : B b.target.ℓ)
    (v : B b.target.k) (e : B b.target.e) :=
  if 0 < (b.target.decode s).width v e ∧ (b.target.decode s).peer v e = none
  then b.pointer q z l e else none

def move (r : D.format.obj) : Trail.Move D.scheme b.target 0 where
  nav i _ := ((Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1)) i).1
  read q :=
    let i := (Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1)) q.1.1
    b.marked (D.sheet a b.ha 5 H T r i.1 q.1.2.1) i.2 q.1.2.1 ((b.data r q.1.1).2 q.1.2.1)
      q.1.2.2 q.2

theorem read_eq (r : D.format.obj) (q : b.target.Span) :
    (b.move r).read q =
      if 0 < b.target.width (b.data r) q ∧ b.target.peer (b.data r) q = none then
        b.pointer (D.sheet a b.ha 5 H T r ((Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1)) q.1.1).1 q.1.2.1) ((Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1)) q.1.1).2 q.1.2.1 q.2
      else none := by
  simp only [move, marked, Scheme.width, Scheme.peer, Scheme.pattern, Option.map_eq_none_iff]

namespace Trial
variable {b} {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  (t : b.Trial p L)

private theorem outer_eq {S : Scheme F} {r : S.format.obj} {G : Diagram F x y} (p : S.Presentation r G)
    (i : slots x ⊕ slots y) : (p.boundary i).val = p.toSeating.ends (boundaryEnd G i) := by cases i <;> rfl

theorem outer (i : slots x ⊕ slots y) :
    (t.order.boundary i).val = b.raw.liftPad (b.data r) R false (t.layout.route (Parcel.copy P.diagram false i)) := by
  rw [outer_eq, order, Scheme.Presentation.ordered_ends]
  exact t.layout.padded_end t.sep t.neutral p.directed R i

def dest (v : P.diagram.V) (s : B D.scheme.e) :=
  b.raw.seatPad R false (t.layout.span (some false) v s)

theorem outer_span (i : slots x ⊕ slots y) :
    (t.order.boundary i).val.1 = t.dest (portEnd P.diagram i) (p.pres.boundary i).val.1.2 := by
  rw [t.outer, outer_eq]
  exact congrArg (b.raw.seatPad R false) (t.layout.copy_span false i)

private theorem dest_eq (v : P.diagram.V) (s : B D.scheme.e) :
    t.dest v s = (((t.plan.addr v).1, (t.plan.addr v).2, 0),
      Pattern.tag b.raw.e (false, Parcel.index b.depth D.scheme.e (false, t.plan.rank b.depth v, s))) := rfl

private theorem pointer_eq (v : P.diagram.V) (hv : 0 < P.diagram.arity v) (s : B D.scheme.e) :
    let q := t.dest v s
    b.pointer (D.sheet a b.ha 5 H T r ((Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1)) q.1.1).1 q.1.2.1) ((Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1)) q.1.1).2 q.1.2.1 q.2 =
      some (0, (p.pres.vertex v).2.1, 0, s) := by
  simp only [dest_eq, Presents.Plan.addr, Presents.Plan.cell_parts, Equiv.apply_symm_apply, pointer, Equiv.symm_apply_apply]
  rw [t.plan.found t.room v hv, Option.map_some, Presents.Plan.given (ha := b.ha)]

theorem follows : (b.move r).Agrees p.pres t.order where
  mapped i := by
    let v := portEnd P.diagram i
    let s := (p.pres.boundary i).val.1.2
    have he : (p.pres.boundary i).val.1 = (p.pres.vertex v, s) := by
      refine Prod.ext ?_ rfl
      rw [outer_eq, p.pres.end_station, station_boundary]
    have hp : 0 < P.diagram.arity v := Parcel.Manifest.positive (he ▸ (p.pres.boundary i).val.2.pos)
    have hz := (t.order.boundary i).property
    have hw := (t.order.boundary i).val.2.pos
    refine ⟨?_, ?_, ?_⟩
    · rw [Trail.Move.previous, read_eq, ite_eq_left ⟨hw, hz⟩, t.outer_span, t.pointer_eq v hp, Option.map_some, he]
      simp only [move, dest_eq, Presents.Plan.addr, Presents.Plan.cell_parts, Equiv.apply_symm_apply, Trail.locate]
      rw [p.vertex]
    · rw [t.outer_span, dest, Scheme.width_pad, he]
      exact t.layout.width_eq hp s (some false) (fun _ => he ▸ (p.pres.boundary i).property)
    · rw [t.outer, outer_eq]
      exact (t.layout.offset _).trans (by rw [Parcel.axis_copy])
  active s hs := by
    rw [read_eq] at hs
    split at hs
    · rename_i ht
      obtain ⟨q, hq⟩ := t.order.boundary.surjective ⟨⟨s, ⟨0, ht.1⟩⟩, ht.2⟩
      exact ⟨q, congrArg (fun x => x.val.1) hq⟩
    · contradiction

end Trial
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring Packing Rounds BatchDescent
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {a H T R : ℕ} {θ L : ℝ}
    (b : D.Binning a H T R θ)

abbrev parent (i : B b.target.m) := (Match.rowIndex D.scheme.m (D.scheme.h - a + 1) i).1

namespace Trial
variable {b} {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  (t : b.Trial p L)

theorem ancestor_owner (i : slots x ⊕ slots y) :
    b.parent (t.order.boundary i).val.1.1.1 = (p.pres.boundary i).val.1.1.1 := by
  have h := (t.follows.mapped i).1
  obtain ⟨s, _, he⟩ := Option.map_eq_some_iff.mp h
  exact congrArg (fun v : D.scheme.Span => v.1.1) he

include t in
theorem load_le (i : B b.target.m) :
    b.target.load (b.data r) i ≤ D.scheme.load r.1 (b.parent i) := by
  let f := t.order.boundary.symm.trans p.pres.boundary
  have he (j : b.target.exposed (b.data r)) :
      D.scheme.owner r.1 (f j) = b.parent (b.target.owner (b.data r) j) := by
    obtain ⟨s, rfl⟩ := t.order.boundary.surjective j
    rw [show f (t.order.boundary s) = p.pres.boundary s by simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]]
    exact (t.ancestor_owner s).symm
  let g (x : b.target.fiber (b.data r) i) : D.scheme.fiber r.1 (b.parent i) :=
    ⟨f x.val, by rw [he, x.property]⟩
  exact Fintype.card_le_of_injective g fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))

include t in
theorem fits {k v : ℕ} (h : D.scheme.Fits r.1 v k) :
    b.target.Fits (b.data r) (2 ^ b.target.m + wd x + wd y) k :=
  t.order.fits le_rfl (fun i => (t.load_le i).trans (h.2 _))

variable {h u : ℕ} {Q : Rounds.Board F (copies x (2 ^ h * u)) (copies y (2 ^ h * u)) D.scheme.h}
  {q : D.Presents r Q} (s : b.Trial q L)

theorem origins_le (i : B b.target.m) :
    Trail.origins s.order i ⊆ Trail.origins q.pres (b.parent i) := by
  intro j hj
  obtain ⟨_, u, v, he⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, (s.ancestor_owner _).symm.trans (congrArg b.parent he)⟩

theorem tracks {d e : ℕ} {name : Stack.Outer x y ↪ (Fin e → Bool)}
    {z : Trail.Record D.scheme h d e} (hu : 0 < u) (hd : 0 < d)
    (cap : ∀ i, (Trail.origins q.pres i).card ≤ d) (hT : Trail.Tracks q.pres name z) :
    Trail.Tracks s.order name ((b.move r).update d z) :=
  hT.update s.follows hu hd fun i => (Finset.card_le_card (s.origins_le i)).trans (cap _)

end Trial
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)

abbrev Flags := Format.vec (b.target.m) (.pair .bit (.vec (b.target.d) .bit))

abbrev step (r : D.format.obj) := Child.step (D.scheme.h - a) 5 (D.childInput a b.ha r)
def status (r : D.format.obj) : b.Flags.obj := fun v =>
  (D.childLive a r v, Child.coreFlags (D.binNav a b.ha 5 r) (b.step r) v)

namespace Trial
variable {b} {x y : Wire} {L : ℝ} {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h}
    {p : D.Presents r P} (t : b.Trial p L) (q : ℕ)

theorem nonempty (h : Nonempty P.V) : Nonempty (t.normal q).V :=
  ⟨(h.some, ⟨0, 0⟩)⟩

theorem live_status (i : B (b.target.m)) : (b.status r i).1 = true ↔ i ∈ Set.range ((Input.HostChart.host (t.atlas q))) := by
  change D.childLive a r i = true ↔ i ∈ Set.range (Child.host p.host (D.scheme.h - a))
  simp only [childLive, Bool.and_eq_true, decide_eq_true_eq, p.live]
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨s, hs⟩⟩
    refine ⟨(v, s), (Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1)).injective ?_⟩
    rw [Child.host_parts]
    exact Prod.ext hv hs
  · rintro ⟨v, rfl⟩
    rw [Child.host_parts]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem closed (v : (t.normal q).V) (k : B (b.target.d)) : ((Input.HostChart.graph (t.atlas q))) (((Input.HostChart.host (t.atlas q))) v) k ∈ Set.range ((Input.HostChart.host (t.atlas q))) := by
  obtain ⟨u, _, hu⟩ := ((Presents.Plan.childPresent p b.ha).mem (by decide : 0 < 5) v _).mp ⟨k, rfl⟩
  exact ⟨u, hu⟩

theorem edge_status (v w : (t.normal q).V) (hne : v ≠ w) :
    w ∈ (t.normal q).adj v ↔ ∃ k, ((Input.HostChart.graph (t.atlas q))) (((Input.HostChart.host (t.atlas q))) v) k = ((Input.HostChart.host (t.atlas q))) w ∧ (b.status r (((Input.HostChart.host (t.atlas q))) v)).2 k = true := by
  have h := (Presents.Plan.childPresent p b.ha).step_mem (by decide : 0 < 5) v (((Input.HostChart.host (t.atlas q))) w)
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := (t.atlas q).adjacent v w hw hne
    refine ⟨k, hk, ?_⟩
    unfold status Child.coreFlags; dsimp only
    apply decide_eq_true
    obtain ⟨j, hj⟩ := (h.mpr ⟨w, hw, rfl⟩).resolve_left ((((Input.HostChart.host (t.atlas q)))).injective.ne hne.symm)
    exact ⟨j, hj.trans hk.symm⟩
  · rintro ⟨k, hk, hf⟩
    unfold status Child.coreFlags at hf; dsimp only at hf
    obtain ⟨j, hj⟩ := of_decide_eq_true hf
    obtain ⟨u, hu, he⟩ := h.mp (.inr ⟨j, hj.trans hk⟩)
    exact (((Input.HostChart.host (t.atlas q)))).injective he ▸ hu

end Trial
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Finset Packing
open scoped Classical

structure Raw (F : Type) (x y : Wire) (h D T g : ℕ) (W : ℝ) where
  V : Type
  [fv : Fintype V]
  diagram : Diagram F x y
  place : diagram.V → V × Cell h
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  degree : ∀ v, (adj v).card ≤ g
  edge : ∀ e, let q := place (diagram.source e)
    let p := place (diagram.target e)
    p.2 = q.2 ∧ (p.1 = q.1 ∨ p.1 ∈ adj q.1)
  mobile : diagram.V → Prop
  ext : ∀ q, ¬mobile (portEnd diagram q)
  occupied : (univ.image place).card * D * T ≤ W
  immobile : Fintype.card {v // ¬mobile v} * D * T ≤ W
  count : ∀ p, Fintype.card {v // place v = p} ≤ 100 * D
  mass : ∀ p, push place (fun v => (diagram.arity v : ℝ)) p ≤ 100 * (D : ℝ) * T
  squares : (∑ v, (diagram.arity v : ℝ) ^ 2) ≤ W * T

instance proofInstance062_1 : ProjectionType (@Raw.fv) := @Raw.fv

namespace Raw

variable {F : Type} {x y : Wire} {h D T g : ℕ} {W : ℝ}
    (Q : Raw F x y h D T g W)

theorem arity (v : Q.diagram.V) : Q.diagram.arity v ≤ 100 * D * T := by
  have hb : (Q.diagram.arity v : ℝ) ≤ 100 * D * T := by
    refine le_trans ?_ (Q.mass (Q.place v))
    unfold Packing.push
    simpa using single_le_sum (s := univ)
      (f := fun w => if Q.place w = Q.place v then (Q.diagram.arity w : ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ v)
  exact_mod_cast hb

private theorem sum_subtype_bound {V : Type} [Fintype V] {p : V → Prop} [DecidablePred p]
    (f : Subtype p → ℝ) (g : V → ℝ) (h : ∀ i, f i ≤ g i.val) (hn : ∀ i, 0 ≤ g i) :
    ∑ i, f i ≤ ∑ i, g i := calc
  _ ≤ ∑ i : Subtype p, g i.val := sum_le_sum fun i _ => h i
  _ = ∑ i ∈ univ.filter p, g i := (sum_subtype _ (fun _ => mem_filter_univ _) _).symm
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hn i

variable [Field F]

def reduced : Input F x y h D T 1 g W where
  V := Q.V
  diagram := Q.diagram.removeLoops.prune
  place v := Q.place v.val
  adj := Q.adj
  sym := Q.sym
  degree := Q.degree
  edge e := Q.edge e.val
  loopless e he := Q.diagram.removeLoops_loopless e (congrArg Subtype.val he)
  positive v := v.property
  width _ _ := one_dvd _
  mobile v := Q.mobile v.val
  ext i := by
    have hi := Q.ext i
    cases i <;> exact hi
  occupied := by
    refine le_trans ?_ Q.occupied
    gcongr
    intro p hp
    obtain ⟨v, _, rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (mem_univ v.val)
  immobile := by
    refine le_trans ?_ Q.immobile
    gcongr
    apply Fintype.card_le_of_injective
      (fun v : {v : Q.diagram.removeLoops.prune.V // ¬Q.mobile v.val} =>
        (⟨v.val.val, v.property⟩ : {v // ¬Q.mobile v}))
    intro v w hw
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {v // ¬Q.mobile v} => z.val) hw))
  count p := by
    refine le_trans ?_ (Q.count p)
    apply Fintype.card_le_of_injective
      (fun v : {v : Q.diagram.removeLoops.prune.V // Q.place v.val = p} =>
        (⟨v.val.val, v.property⟩ : {v // Q.place v = p}))
    intro v w hw
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {v // Q.place v = p} => z.val) hw))
  mass p := by
    refine le_trans ?_ (Q.mass p)
    unfold push
    apply @sum_subtype_bound Q.diagram.V _ (fun v => 0 < Q.diagram.removeLoops.arity v)
      (fun v => Nat.decLt 0 (Q.diagram.removeLoops.arity v))
    · intro v
      by_cases hv : Q.place v.val = p
      · simp only [ite_eq_left hv]
        exact Nat.cast_le.mpr (Q.diagram.arity_removeLoops v.val)
      · simp only [ite_eq_right hv, le_refl]
    · intro v
      split_ifs <;> positivity
  squares := by
    refine le_trans ?_ Q.squares
    apply @sum_subtype_bound Q.diagram.V _ (fun v => 0 < Q.diagram.removeLoops.arity v)
      (fun v => Nat.decLt 0 (Q.diagram.removeLoops.arity v))
    · intro v
      exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Q.diagram.arity_removeLoops v.val)) _
    · intro v
      positivity

theorem portEnd_reduced (i : slots x ⊕ slots y) :
    (portEnd Q.reduced.diagram i).val = portEnd Q.diagram i := by
  cases i <;> rfl

theorem eval_reduced : ∃ c : F, ∀ a b,
    c * Q.reduced.diagram.eval a b = Q.diagram.eval a b := by
  obtain ⟨c, hc⟩ := Q.diagram.removeLoops.eval_prune
  exact ⟨c, fun a b => (hc a b).trans (congrFun (congrFun Q.diagram.eval_removeLoops a) b)⟩

end Raw

variable {F : Type} [Field F] {x y : Wire} {V : Type} [Fintype V]
  {h D T g : ℕ} {W : ℝ}

theorem input_of_diagram (G : Diagram F x y) (place : G.V → V × Cell h)
    (adj : V → Finset V) (sym : ∀ v w, w ∈ adj v → v ∈ adj w)
    (degree : ∀ v, (adj v).card ≤ g)
    (edge : ∀ e, let q := place (G.source e); let p := place (G.target e)
      p.2 = q.2 ∧ (p.1 = q.1 ∨ p.1 ∈ adj q.1))
    (mobile : G.V → Prop) (ext : ∀ q, ¬mobile (portEnd G q))
    (occupied : ((univ.image place).card : ℝ) * D * T ≤ W)
    (immobile : (Fintype.card {v // ¬mobile v} : ℝ) * D * T ≤ W)
    (count : ∀ p, Fintype.card {v // place v = p} ≤ 100 * D)
    (mass : ∀ p, push place (fun v => (G.arity v : ℝ)) p ≤ 100 * (D : ℝ) * T)
    (squares : (∑ v, (G.arity v : ℝ) ^ 2) ≤ W * T) :
    ∃ (P : Input F x y h D T 1 g W) (name : P.V ≃ V) (scalar : F),
      (∀ a b, scalar * P.diagram.eval a b = G.eval a b) ∧
      (∀ q, let r := P.place (portEnd P.diagram q)
        (name r.1, r.2) = place (portEnd G q)) := by
  let Q : Raw F x y h D T g W :=
    ⟨V, G, place, adj, sym, degree, edge, mobile, ext, occupied, immobile, count, mass, squares⟩
  obtain ⟨c, hc⟩ := Q.eval_reduced
  refine ⟨Q.reduced, Equiv.refl _, c, hc, ?_⟩
  intro i
  exact congrArg Q.place (Q.portEnd_reduced i)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g : ℕ} {W : ℝ}

private def residents (P : Input F x y h D T R g W) (p : P.V × Cell h) : Finset P.diagram.V :=
  univ.filter fun v => P.place v = p

private theorem resident_count (P : Input F x y h D T R g W) (p : P.V × Cell h) :
    (P.residents p).card ≤ 100 * D := by
  simpa only [residents, Fintype.card_subtype] using P.count p

private theorem station_count (P : Input F x y h D T R g W) :
    Fintype.card P.diagram.V ≤ (univ.image P.place).card * (100 * D) := by
  classical
  let cells := univ.image P.place
  have sub : (univ : Finset P.diagram.V) ⊆ cells.biUnion P.residents := fun v _ =>
    mem_biUnion.mpr ⟨P.place v, mem_image_of_mem _ (mem_univ _), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  calc
    _ = (univ : Finset P.diagram.V).card := (card_univ).symm
    _ ≤ (cells.biUnion P.residents).card := card_le_card sub
    _ ≤ ∑ p ∈ cells, (P.residents p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ cells, 100 * D := sum_le_sum fun p _ => P.resident_count p
    _ = _ := by simp [cells]

private theorem neighbors (P : Input F x y h D T R g W) (v : P.diagram.V) :
    Fintype.card {w // 0 < P.diagram.width v w ∨ 0 < P.diagram.width w v} ≤ (g + 1) * (100 * D) := by
  classical
  let sites := insert (P.place v).1 (P.adj (P.place v).1)
  let cells := sites.image (fun s => (s, (P.place v).2))
  let N := univ.filter fun w => 0 < P.diagram.width v w ∨ 0 < P.diagram.width w v
  have live (w) (hw : w ∈ N) : (P.place w).2 = (P.place v).2 ∧ (P.place w).1 ∈ sites := by
    rcases (mem_filter.mp hw).2 with hv | hv
    · obtain ⟨e⟩ := Fintype.card_pos_iff.mp hv
      have he := P.edge e.val
      dsimp only at he
      rw [e.2.1, e.2.2] at he
      exact ⟨he.1, mem_insert.mpr he.2⟩
    · obtain ⟨e⟩ := Fintype.card_pos_iff.mp hv
      have he := P.edge e.val
      dsimp only at he
      rw [e.2.1, e.2.2] at he
      exact ⟨he.1.symm, mem_insert.mpr (he.2.imp Eq.symm (fun hh => P.sym _ _ hh))⟩
  have sub : N ⊆ cells.biUnion P.residents := by
    intro w hw
    obtain ⟨h₁, h₂⟩ := live w hw
    refine mem_biUnion.mpr ⟨P.place w, ?_, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact mem_image.mpr ⟨(P.place w).1, h₂, Prod.ext rfl h₁.symm⟩
  have cnt : cells.card ≤ g + 1 :=
    card_image_le.trans ((card_insert_le _ _).trans (Nat.add_le_add_right (P.degree _) _))
  calc
    _ = N.card := Fintype.card_subtype _
    _ ≤ (cells.biUnion P.residents).card := card_le_card sub
    _ ≤ ∑ p ∈ cells, (P.residents p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ cells, 100 * D := sum_le_sum fun p _ => P.resident_count p
    _ = cells.card * (100 * D) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ cnt

variable [Field F]

private theorem packet_arity (P : Input F x y h D T R g W) (r : ℕ)
    (hD : 400 * (g + 1) ≤ D) (hr : r * D ^ 2 ≤ 2 * T) (v : P.diagram.V) :
    (P.diagram.pad r).arity v ≤ P.diagram.arity v + T := by
  have addBound : 2 * r * ((g + 1) * (100 * D)) ≤ T := by
    have hb : 2 * (2 * r * ((g + 1) * (100 * D))) ≤ 2 * T := calc
      _ = (400 * (g + 1)) * (r * D) := by ring
      _ ≤ D * (r * D) := Nat.mul_le_mul_right _ hD
      _ = r * D ^ 2 := by ring
      _ ≤ _ := hr
    exact Nat.le_of_mul_le_mul_left hb (by decide)
  exact (P.diagram.arity_pad r v).trans
    (Nat.add_le_add_left ((Nat.mul_le_mul_left _ (P.neighbors v)).trans addBound) _)

def packetize (P : Input F x y h D T R g W) (r : ℕ) (hr₀ : 0 < r)
    (hD : 400 * (g + 1) ≤ D) (hr : r * D ^ 2 ≤ 2 * T) :
    Input F x y h D (2 * T) r g (101 * W) := by
  classical
  have hW : 0 ≤ W := (by positivity : (0 : ℝ) ≤ (univ.image P.place).card * D * T).trans P.occupied
  have arity (v : P.diagram.V) : ((P.diagram.pad r).arity v : ℝ) ≤ (P.diagram.arity v : ℝ) + T := by
    exact_mod_cast P.packet_arity r hD hr v
  refine ⟨P.V, P.diagram.pad r, P.place, P.adj, P.sym, P.degree, ?_, ?_, ?_, ?_, P.mobile,
    ?_, ?_, ?_, P.count, ?_, ?_, P.ranks⟩
  · intro e
    obtain ⟨e', hs, ht⟩ := P.diagram.contact_pad r e
    simpa only [hs, ht] using P.edge e'
  · intro e
    obtain ⟨e', hs, ht⟩ := P.diagram.contact_pad r e
    simpa only [hs, ht] using P.loopless e'
  · intro v
    exact (P.positive v).trans_le (P.diagram.arity_le_pad r v)
  · exact fun v w => P.diagram.divisible_pad hr₀ v w
  · rintro (q|q)
    · exact P.ext (.inl q)
    · exact P.ext (.inr q)
  · push_cast
    nlinarith only [P.occupied, hW]
  · push_cast
    nlinarith only [P.immobile, hW]
  · intro p
    have hcount : ((P.residents p).card : ℝ) ≤ 100 * (D : ℝ) := by exact_mod_cast P.resident_count p
    calc
      _ ≤ push P.place (fun v => (P.diagram.arity v : ℝ) + T) p := push_le_push P.place arity _
      _ = push P.place (fun v => P.diagram.arity v) p + (P.residents p).card * (T : ℝ) := by
        simp only [push, residents, ← sum_filter, sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ 100 * (D : ℝ) * T + 100 * (D : ℝ) * T := add_le_add (P.mass p) (mul_le_mul_of_nonneg_right hcount (by positivity))
      _ = _ := by push_cast; ring
  · have hn : (Fintype.card P.diagram.V : ℝ) * T ≤ 100 * W := calc
      _ ≤ (((univ.image P.place).card : ℝ) * (100 * D)) * T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast P.station_count) (by positivity)
      _ = 100 * ((univ.image P.place).card * (D : ℝ) * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left P.occupied (by norm_num)
    have hs (v : P.diagram.V) :
        ((P.diagram.pad r).arity v : ℝ) ^ 2 ≤ 2 * (P.diagram.arity v : ℝ) ^ 2 + 2 * (T : ℝ) ^ 2 := calc
      _ ≤ ((P.diagram.arity v : ℝ) + T) ^ 2 := pow_le_pow_left₀ (by positivity) (arity v) _
      _ ≤ _ := by nlinarith only [sq_nonneg ((P.diagram.arity v : ℝ) - T)]
    have hw := sum_le_sum (s:=univ) fun v _ => hs v
    calc
      _ ≤ 2 * (∑ v, (P.diagram.arity v : ℝ) ^ 2)+
          (Fintype.card P.diagram.V : ℝ) * (2 * (T : ℝ) ^ 2) := by
        have hsums : (∑ v, ((P.diagram.pad r).arity v : ℝ) ^ 2) ≤
            2 * (∑ v, (P.diagram.arity v : ℝ) ^ 2) + 2 * ((Fintype.card P.diagram.V : ℝ) * (T : ℝ) ^ 2) := by
          simpa only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] using hw
        exact hsums.trans_eq (by ring)
      _ ≤ (101 * W) * ((2 * T : ℕ) : ℝ) := by
        push_cast
        nlinarith only [P.squares, mul_le_mul_of_nonneg_right hn (show (0 : ℝ) ≤ T by positivity)]

theorem packetize_eval (P : Input F x y h D T R g W) (r : ℕ) (hr₀ : 0 < r)
    (hD : 400 * (g + 1) ≤ D) (hr : r * D ^ 2 ≤ 2 * T) :
    (P.packetize r hr₀ hD hr).diagram.eval = P.diagram.eval :=
  P.diagram.eval_pad r

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Finset Filter Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u C ℓ : ℕ} {W : ℝ}

private theorem pad_bounds (hD : 0 < D) :
    D ≤ 2 ^ Nat.clog 2 D ∧ 2 ^ Nat.clog 2 D ≤ 2 * D :=
  ⟨Nat.le_pow_clog (by decide) D, Transcript.pow_clog_le_twice hD⟩

private theorem pad_power (hD : 2 ≤ D) (j : ℕ) :
    ((2 : ℕ) ^ Nat.clog 2 D) ^ j ≤ D ^ (2 * j) := by
  have hd : (2 : ℕ) ^ Nat.clog 2 D ≤ D ^ 2 := (pad_bounds (by omega : 0 < D)).2.trans
    (by rw [pow_two]; exact Nat.mul_le_mul_right _ hD)
  exact (Nat.pow_le_pow_left hd _).trans_eq (pow_mul ..).symm

def Input.round_up (P : Input F x y h D T R g W) (hD : 0 < D) :
    Input F x y h (2 ^ Nat.clog 2 D) T R g (2 * W) := by
  have low := (pad_bounds hD).1
  have high := (pad_bounds hD).2
  have low' : (D : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 D := by exact_mod_cast low
  have high' : (2 : ℝ) ^ Nat.clog 2 D ≤ 2 * (D : ℝ) := by exact_mod_cast high
  have hW : 0 ≤ W := (by positivity : (0 : ℝ) ≤ (univ.image P.place).card * D * T).trans P.occupied
  refine ⟨P.V, P.diagram, P.place, P.adj, P.sym, P.degree, P.edge, P.loopless, P.positive, P.width,
    P.mobile, P.ext, ?_, ?_, ?_, ?_, ?_, P.ranks⟩
  · have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high'
      (by positivity : (0 : ℝ) ≤ (univ.image P.place).card)) (show (0 : ℝ) ≤ T by positivity)
    calc
      _ ≤ ((univ.image P.place).card : ℝ) * (2 * D) * T := by exact_mod_cast hx
      _ = 2 * ((univ.image P.place).card * D * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left P.occupied (by norm_num)
  · have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high'
      (by positivity : (0 : ℝ) ≤ Fintype.card {v // ¬P.mobile v})) (show (0 : ℝ) ≤ T by positivity)
    calc
      _ ≤ (Fintype.card {v // ¬P.mobile v} : ℝ) * (2 * D) * T := by exact_mod_cast hx
      _ = 2 * (Fintype.card {v // ¬P.mobile v} * D * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left P.immobile (by norm_num)
  · exact fun p => (P.count p).trans (Nat.mul_le_mul_left _ low)
  · intro p
    refine (P.mass p).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low' (by norm_num)) (by positivity)
  · refine P.squares.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem Concentrated.of_round_up (P : Input F x y h D T R g W) {Q : LocalTerm F x y h u}
    (hD : 2 ≤ D) (hc : Concentrated (P.round_up (by omega)) Q C (Nat.clog 2 D) ℓ) :
    Concentrated P Q (2 * C) (Nat.clog 2 D) ℓ := by
  obtain ⟨low, high⟩ := pad_bounds (by omega : 0 < D)
  have low' : (D : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 D := by exact_mod_cast low
  have high' : (2 : ℝ) ^ Nat.clog 2 D ≤ 2 * (D : ℝ) := by exact_mod_cast high
  have powD := pad_power hD C
  refine ⟨hc.cells.trans (Nat.mul_le_mul_right _ powD), ?_, fun v => (hc.fullDegree v).trans powD,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v => (hc.coreDegree v).trans (by omega)
  · calc
      _ ≤ (Fintype.card Q.freeze.Fixed : ℝ) * (2 : ℝ) ^ Nat.clog 2 D * T := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low' (by positivity)) (by positivity)
      _ ≤ C * (2 * W) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc.frozenCount
      _ = _ := by push_cast; ring
  · intro v
    have hv := hc.frozenMax v
    push_cast at hv ⊢
    exact hv.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high'
      (by positivity)) (by positivity)).trans_eq (by ring))
  · exact hc.frozenSquare.trans_eq (by push_cast; ring)
  · intro v
    have nonneg : 0 ≤ Q.charge v.val := (Nat.cast_nonneg _).trans (Q.cover v.val)
    have hx : (D : ℝ) ^ ℓ ≤ ((2 : ℝ) ^ Nat.clog 2 D) ^ ℓ := pow_le_pow_left₀ (by positivity) low' _
    exact (mul_le_mul_of_nonneg_left hx nonneg).trans (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc.coreMax v)
  · exact hc.coreSum.trans_eq (by push_cast; ring)

theorem LocalExpansion.of_round_up [Field F] (P : Input F x y h D T R g W) {A : ℕ}
    (hD : 2 ≤ D) (hc : LocalExpansion (P.round_up (by omega)) u C (Nat.clog 2 D) ℓ A) :
    LocalExpansion P u (2 * C) (Nat.clog 2 D) ℓ A := by
  obtain ⟨I, _, Q, c, size, eval, geo⟩ := hc
  exact ⟨I, inferInstance, Q, c, size, eval, fun i => Concentrated.of_round_up P hD (geo i)⟩

theorem floor_units {B T : ℕ} (hB : 0 < B) (ht : B ≤ T) :
    let u := T / B
    0 < u ∧ u * B ≤ T ∧ T ≤ 2 * u * B := by
  let u := T / B
  have hu : 0 < u := by
    change 1 ≤ T / B
    exact (Nat.le_div_iff_mul_le hB).mpr (by simpa using ht)
  have hupper : T ≤ (u + 1) * B := calc
    _ = T % B + B * u := (Nat.mod_add_div ..).symm
    _ ≤ B + B * u := Nat.add_le_add_right (Nat.mod_lt _ hB).le _
    _ = _ := by ring
  refine ⟨hu, Nat.div_mul_le_self .., hupper.trans (Nat.mul_le_mul_right _ (by omega))⟩

private theorem unit_bound {D T C : ℕ} (hD : 2 ≤ D)
    (ht : ((2 : ℕ) ^ Nat.clog 2 D) ^ C ≤ T) :
    ∃ u : ℕ, 0 < u ∧ u * ((2 : ℕ) ^ Nat.clog 2 D) ^ C ≤ T ∧ T ≤ u * D ^ (2 * C + 1) := by
  let B := ((2 : ℕ) ^ Nat.clog 2 D) ^ C
  let u := T / B
  obtain ⟨hu, lower, upper⟩ := floor_units (B:=B) (by unfold B; positivity) ht
  have last : 2 * B ≤ D ^ (2 * C + 1) := by
    rw [pow_succ]
    exact (Nat.mul_le_mul hD (pad_power hD C)).trans_eq (mul_comm ..)
  refine ⟨u, hu, lower, upper.trans ?_⟩
  calc
    _ = u * (2 * B) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ last

theorem LocalLaw.arbitrary {k : Type} [Field k] {ℓ : ℕ} (law : LocalLaw k ℓ) (g : ℕ) (hg : 0 < g) :
    ∃ C : ℕ, ∀ᶠ D : ℕ in atTop, ∃ (A : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra k L),
      ∀ᶠ T : ℕ in atTop, ∃ R u : ℕ, 0 < R ∧ R * D ^ 2 ≤ T ∧ 0 < u ∧ T ≤ u * D ^ (2 * C + 1) ∧
        ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K),
          A * (1 + T) ^ A ≤ Fintype.card K →
          ∀ (x y : Wire) (h : ℕ) (W : ℝ) (P : Input K x y h D T R g W),
            LocalExpansion P u (2 * C) (Nat.clog 2 D) ℓ A := by
  obtain ⟨C, hC⟩ := law g hg
  obtain ⟨j, hj⟩ := eventually_atTop.mp hC
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((2 : ℕ) ^ j)] with D hD hd
  have hpos : 0 < D := by omega
  have hlog : j ≤ Nat.clog 2 D :=
    (Nat.pow_le_pow_iff_right (by decide)).mp (hd.trans (pad_bounds hpos).1)
  obtain ⟨A, L, _, _, _, hT⟩ := hj _ hlog
  refine ⟨A, L, inferInstance, inferInstance, inferInstance, ?_⟩
  filter_upwards [hT, eventually_ge_atTop (((2 : ℕ) ^ Nat.clog 2 D) ^ C)] with T choose ht
  obtain ⟨R, hR, hbudget, run⟩ := choose
  obtain ⟨u, hu, hw, low⟩ := unit_bound hD ht
  have hh : R * D ^ 2 ≤ T := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pad_bounds hpos).1 _)).trans hbudget
  refine ⟨R, u, hR, hh, hu, low, ?_⟩
  intro K _ _ _ hcard x y h W P
  exact LocalExpansion.of_round_up P hD (run K inferInstance inferInstance inferInstance hcard
    u hu hw x y h (2 * W) (P.round_up hpos))

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h D T R r g u C d ℓ A : ℕ} {W : ℝ}
  (P : Input F x y h D T R g W)
  (hr₀ : 0 < r) (hD : 400 * (g + 1) ≤ D) (hr : r * D ^ 2 ≤ 2 * T)

theorem Concentrated.of_packetize {Q : LocalTerm F x y h u}
    (hc : Concentrated (P.packetize r hr₀ hD hr) Q C d (ℓ + 1)) :
    Concentrated P Q (202 * C) d ℓ := by
  have hD₂ : 2 ≤ D := by omega
  have hD₀ : 0 < D := by omega
  have hd : (2 : ℝ) ≤ D := by exact_mod_cast hD₂
  have Wnonneg : 0 ≤ W := (by positivity : 0 ≤ ((univ.image P.place).card : ℝ) * D * T).trans P.occupied
  have hCW : 0 ≤ (C : ℝ) * W := by positivity
  have hPow : D ^ C ≤ D ^ (202 * C) := Nat.pow_le_pow_right hD₀ (by omega)
  refine ⟨hc.cells.trans (Nat.mul_le_mul_right _ hPow), fun v => (hc.coreDegree v).trans (by omega),
    fun v => (hc.fullDegree v).trans hPow, ?_, ?_, ?_, ?_, ?_⟩
  · have h₁ := hc.frozenCount
    have h₂ : 0 ≤ (Fintype.card Q.freeze.Fixed : ℝ) * D * T := by positivity
    push_cast at h₁ ⊢
    nlinarith only [h₁, h₂, hCW]
  · intro v
    have h₁ := hc.frozenMax v
    have h₂ : 0 ≤ (C : ℝ) * D * T := by positivity
    push_cast at h₁ ⊢
    nlinarith only [h₁, h₂]
  · exact hc.frozenSquare.trans_eq (by push_cast; ring)
  · intro v
    have h₁ := hc.coreMax v
    have h₂ : 0 ≤ Q.charge v.val := (Nat.cast_nonneg _).trans (Q.cover v.val)
    have h₃ := mul_le_mul_of_nonneg_left hd (show 0 ≤ Q.charge v.val * (D : ℝ) ^ ℓ by positivity)
    rw [pow_succ] at h₁
    push_cast at h₁
    linarith only [h₁, h₃]
  · refine hc.coreSum.trans ?_
    push_cast
    have h : (C : ℝ) * (101 * W) ≤ 202 * C * W := by nlinarith only [hCW]
    exact mul_le_mul_of_nonneg_right h (by positivity)

theorem LocalExpansion.of_packetize
    (hc : LocalExpansion (P.packetize r hr₀ hD hr) u C d (ℓ + 1) A) :
    LocalExpansion P u (202 * C) d ℓ (2 * A) := by
  obtain ⟨I, _, Q, c, hN, hEval, hGeo⟩ := hc
  refine ⟨I, inferInstance, Q, c, ?_, ?_, fun i => Concentrated.of_packetize P hr₀ hD hr (hGeo i)⟩
  · have hL : Nat.clog 2 (2 * T + 1) ≤ Nat.clog 2 (T + 1) + 1 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      have h := Nat.le_pow_clog (by decide : 1 < 2) (T + 1)
      omega
    have hA : A * (1 + Nat.clog 2 (2 * T + 1)) ≤ (2 * A) * (1 + Nat.clog 2 (T + 1)) := calc
      _ ≤ A * (2 * (1 + Nat.clog 2 (T + 1))) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
    exact hN.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hA))
  · intro a b
    exact (hEval a b).trans (congrFun (congrFun (P.packetize_eval r hr₀ hD hr) a) b)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u C d ℓ : ℕ} {W : ℝ}
  {P : Input F x y h D T R g W} {Q : LocalTerm F x y h u}

theorem Concentrated.frozen_total (hc : Concentrated P Q C d ℓ)
    (hD : 0 < D) (hT : 0 < T) :
    (∑ v : Q.freeze.Fixed, Q.charge v.val) ≤ (C : ℝ) * W / Real.sqrt D := by
  let r : ℝ := (C : ℝ) * W
  let a : Q.freeze.Fixed → ℝ := fun v => Q.charge v.val
  let n : ℝ := Fintype.card Q.freeze.Fixed
  let S := ∑ v, (a v) ^ 2
  have hW := (show (0 : ℝ) ≤ (univ.image P.place).card * D * T by positivity).trans P.occupied
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hc₁ : n ≤ r / ((D : ℝ) * T) := by
    apply (le_div_iff₀ (mul_pos hd ht)).mpr
    rw [← mul_assoc]
    exact hc.frozenCount
  have hc₂ : S ≤ r * T := hc.frozenSquare
  have hs : 0 ≤ S := by unfold S; positivity
  have hs' : 0 ≤ ∑ v, a v :=
    sum_nonneg fun v _ => (Nat.cast_nonneg _).trans (Q.cover v.val)
  apply (sq_le_sq₀ hs' (div_nonneg hr (Real.sqrt_nonneg _))).mp
  change (∑ v, a v) ^ 2 ≤ (r / Real.sqrt D) ^ 2
  calc
    _ ≤ n * S := by
      simpa only [card_univ] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := a))
    _ ≤ (r / ((D : ℝ) * T)) * (r * T) :=
      mul_le_mul hc₁ hc₂ hs (by positivity)
    _ = r ^ 2 / (D : ℝ) := by
      field_simp [ne_of_gt hd, ne_of_gt ht]
    _ = _ := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Assembly Coloring

structure Layer (F : Type) [Field F] (x y : Wire) where
  template : Template F
  volume : ℕ
  height : ℕ
  State : Type 1
  board : State → Board F x y template.scheme.h
  data : State → template.format.obj
  presents : ∀ i, template.Presents (data i) (board i)
  fits : ∀ i, template.scheme.Fits (data i).1 volume height

namespace Layer
variable {F : Type} [Field F] {x y : Wire} (P : Layer F x y)

abbrev graph (i : P.State) := (P.board i).diagram

abbrev encoding : Encoding P.graph where
  scheme := P.template.scheme
  volume := P.volume
  height := P.height
  extra := .vec P.template.scheme.m P.template.header
  data i := (P.data i).2
  rows i := (P.data i).1
  presents i := (P.presents i).pres
  fits := P.fits

abbrev snapshot := P.encoding.snapshot

theorem width : P.snapshot.port.width ≤ P.template.format.width + (P.height + 1) * (2 * P.volume) := by
  change (P.template.format.pair (Fmt.payload _ P.volume P.height)).width ≤ _
  rw [Format.width_pair]
  exact Nat.add_le_add_left (Fmt.width_payload _ _ _) _

def Neutral : Prop :=
  ∀ i v, (P.graph i).arity v = 0 → ∀ z, Transcript.sample ((P.graph i).table v) z = 1

def Loopless : Prop :=
  ∀ i (e : (P.graph i).E), (P.graph i).source e ≠ (P.graph i).target e

def Ready (D T : ℕ) (L θ : ℝ) : Prop :=
  P.template.scheme.k = 0 ∧ P.Neutral ∧ ∀ i, (P.board i).Ready 5 D T L θ

theorem installation {k : Val x → Val y → F} {d u n m : ℕ} {L : Finset (Table F)}
    (R Q : Layer F (copies x d) (copies y d)) (i : R.State)
    (z : F) (h : (fun x y => z * (R.graph i).eval x y) = power k d) (hu : 3 ≤ u)
    (run : Transforms F u L R.snapshot Q.snapshot n)
    (stop : Finishes F u L Q.snapshot m) :
    ∃ I : Installation k d, I.labels = L ∧ I.u = u ∧
      I.cost ≤ 140 * (R.snapshot.port.width + d * (wd x + wd y)) + n + m + 1 := by
  let v := 4 * (wd (copies x d) + wd (copies y d) + 34 * R.encoding.port.width)
  let A : Installation k d :=
    ⟨u, hu, L, R.snapshot, Q.snapshot, i, z, h, v, n, m, R.encoding.start hu i, run, stop⟩
  refine ⟨A, rfl, rfl, ?_⟩
  change v + (n + m) + 4 * (d * wd y) + 1 ≤ 140 * (R.encoding.port.width + d * (wd x + wd y)) + n + m + 1
  simp only [v, wd_copies, mul_add]
  omega

end Layer
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Packing

variable {F : Type} [Field F] {T : Template F} {x y : Wire}

structure Bound where
  load : ℝ
  width : ℝ
  mass : ℝ

structure Prices (F : Type) [Field F] where
  w : ℕ
  power : ℕ
  W : ℕ
  tag : ∀ j v, 1 ≤ j → j ≤ w → w ^ power ≤ v → ∃ s ≤ W * (2 ^ j * v), Radix.Tag F j v s

structure BorderLimit (F : Type) (x y : Wire) where
  denom : ℕ
  discount : ℕ
  cap : ℕ
  total : ℝ
  test : (C : Type) → [Fintype C] → (a b : Wire) → Fringe a b C → Border F C x y a b → Prop

variable {u v z : ℕ} (A : Attachment T) (L : BorderLimit F x y)

structure Ready (z Δ C : ℕ) (P : Bound) (s : Attachment.Data A x y u) : Prop where
  neutral : s.Neutral
  live : Nonempty s.G.V
  simple : Δ ≤ 3 → ∀ e, s.G.src e ≠ s.G.dst e
  span : ∀ j, u ≤ s.q.core.post.toPresentation.borderWidth j
  parallel : ∀ i, z ≤ s.G.parallelBits i
  scale : s.L.scale = 1 / (L.denom : ℝ)
  discount : s.L.discount = L.discount
  cap : s.L.cap = L.cap
  total : s.L.Z ≤ L.total
  charge : ∀ i, ∃ n : ℕ, z ≤ n ∧ s.L.charge i = n
  test : L.test s.T s.a s.b s.L s.Z
  bounded : s.G.Bounded Δ C P.load
  width : (s.G.X : ℝ) ≤ P.width
  mass : (s.G.mass : ℝ) ≤ P.mass

abbrev frame (u z payload Δ C : ℕ) (P : Bound) :=
  A.frame x y u payload (Ready A L z Δ C P)

def base (r z payload : ℕ) :=
  100 + 2 ^ r + T.scheme.h + Nat.clog 2 (1 + z) + 2 ^ A.k + 2 ^ A.e + 2 ^ T.scheme.e + payload +
    Nat.clog 2 (1 + T.scheme.ℓ + A.ℓ)

def short (r z payload : ℕ) := base A r z payload + T.scheme.ℓ + A.ℓ + T.count

def size (p : Prices F) (r z payload H : ℕ) :=
  let R := short A r z payload
  2 ^ T.scheme.m * (100 + p.w + p.w ^ p.power + p.W + R) ^ H +
    2 ^ (T.scheme.m + T.scheme.h) * (R + p.W) ^ H + (wd x + wd y) * (100 + payload + p.W) ^ H

def after (P : Bound) (K : ℕ) (ρ c σ : ℝ) : Bound :=
  ⟨K * P.load, ρ * P.width + c * (L.total + σ), P.mass + 2 * P.width⟩

structure Input (P : Bound) (p : Prices F) (r b u v z payload d B K H : ℕ)
    (σ : ℝ) : Prop where
  units : u = b * v
  zpos : 0 < z
  vpos : z ≤ v
  load : (u : ℝ) ≤ P.load
  ceiling : P.load ≤ B * z
  denom : 0 < L.denom
  scale : L.denom ≤ B
  discount : 2 ^ L.discount ≤ B
  total : 0 ≤ L.total
  group : r ≤ T.scheme.h
  room : K ≤ 2 ^ r
  degree : T.scheme.d ≤ d
  full : T.full = true
  single : T.scheme.k = 0
  positive : 0 < H
  alphabet : Nat.clog 2 (Nat.card F) ≤ 2 ^ r
  four : 4 * T.scheme.h ≤ T.scheme.m
  small : (short A r z payload) ^ H ≤ T.scheme.m
  upper : 2 * T.scheme.m ≤ p.w
  width : 0 ≤ P.width
  mass : 0 ≤ P.mass
  history : P.mass + 2 * P.width ≤ L.cap
  slack : (K : ℝ) * P.load * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) ≤ σ * (2 : ℝ) ^ r

structure Output (P : Bound) (p : Prices F) (r u v z payload Δ Δ' C C' K H : ℕ)
    (ρ c σ : ℝ) where
  next : Template F
  pack : Attachment next
  height : next.scheme.h + r = T.scheme.h
  lower : T.scheme.m ≤ next.scheme.m
  upper : next.scheme.m ≤ T.scheme.m + r + K
  degree : next.scheme.d ≤ H
  full : next.full = true
  single : next.scheme.k = 0
  spans : 2 ^ next.scheme.e ≤ H
  stations : pack.k ≤ A.k + r + K
  outer : 2 ^ pack.e ≤ 2 ^ A.e + H
  counters : next.count ≤ (base A r z payload) ^ H
  labels : next.scheme.ℓ + pack.ℓ ≤ H * (T.scheme.ℓ + A.ℓ) + (base A r z payload) ^ H
  keys : Finset (Table F)
  few : keys.card ≤ (short A r z payload) ^ H
  transfer : Transforms F ((short A r z payload) ^ H) keys
    (frame A L u z payload Δ C P) (frame pack L v z payload Δ' C' (after L P K ρ c σ))
    (size (x := x) (y := y) A p r z payload H)

def Phase (k : Type) [Field k] (Δ Δ' b e K : ℕ) (ρ c : ℝ) : Prop :=
  ∀ C d B, Δ ≤ C → ∃ H, 0 < H ∧ ∀ (F : Type) [Field F] [Fintype F] [Algebra k F]
    {x y : Wire} {T : Template F} (A : Attachment T) (L : BorderLimit F x y)
    (P : Bound) (p : Prices F) (r u v z payload : ℕ) (σ : ℝ),
    Input A L P p r b u v z payload d B K H σ →
    Nonempty (Output A L P p r u v z payload Δ Δ' C (C ^ e) K H ρ c σ)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
open Coloring Assembly

variable {F : Type} [Field F] (p : Prices F)

def fee (j v : ℕ) := 1000 * (1 + p.W) * 2 ^ j * (v + 1 + p.w ^ p.power)

theorem access {u j : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (hj : 1 ≤ j) (hw : j ≤ p.w) (v : ℕ) :
    Access F u L j v (p.fee j v) := by
  let x := v + p.w ^ p.power
  obtain ⟨s, hs, tag⟩ := p.tag j x hj hw (Nat.le_add_left ..)
  intro A ha
  have h := Access.tag (L := L) hu tag A (ha.trans (Nat.le_add_right ..))
  refine h.mono (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hs) _) ?_)
  have h' (x W j a v : ℕ) :
      4 * (W * (a * (v + x))) + 1000 * a * (j + (v + x) + 1) ≤
        4 * (1000 * (1 + W) * a * (v + 1 + x)) + 1000 * a * (j + v + 1) := by ring_nf; omega
  exact h' _ _ _ _ _

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)

def trial (hp : P.Ready H T L θ) (hn : P.Loopless)
    (hs : ∀ i, ((P.board i).seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (P.template.scheme.h - a))
    (he : ((wd x + wd y : ℕ) : ℝ) * H ≤ L) (i : P.State) : b.Trial (P.presents i) L where
  ready := hp.2.2 i
  slack := hs i
  ext := he
  neutral := hp.2.1 i
  loopless := hn i
  plan := ((P.presents i).plan b.ha (by decide) b.pos b.hT (hp.2.2 i)).some

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)
    (t : ∀ i, b.Trial (P.presents i) L)

abbrev groupedVolume := 2 ^ b.target.m + wd x + wd y

def grouped (q : ℕ) : Snapshot.{1} F x y where
  state := P.State
  eval i := ((t i).normal q).diagram.eval
  port := b.target.format.pair (Fmt.payload b.target.m (P.groupedVolume b) P.height)
  encode i a c := (b.data (P.data i), b.target.store _ ((t i).fits (P.fits i)) ((t i).order.exterior a c))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)
    (t : ∀ i, b.Trial (P.presents i) L)

def masked (q : ℕ) : Snapshot.{1} F x y where
  state := P.State
  eval i := ((t i).normal q).diagram.eval
  port := b.target.format.pair (b.Flags.pair (Fmt.payload b.target.m (P.groupedVolume b) P.height))
  encode i a c := (b.data (P.data i), b.status (P.data i), ((P.grouped b t q).encode i a c).2)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)

abbrev Elected (_ : (D.Binning a H T R θ)) := Format.vec ((D.scheme.m) + a) (Group.Labels (D.scheme.h - a))
abbrev stack (_ : (D.Binning a H T R θ)) := Format.vec a (D.Sheet (D.scheme.h - a))
abbrev Bank := Fmt.bank (D.scheme.m) (D.scheme.d) b.stack
abbrev Remote := Format.vec (D.scheme.m) (.vec (D.scheme.d) b.stack)
abbrev cutoff (_ : (D.Binning a H T R θ)) := (H : ℝ) * T / 2

def tagKeys := Group.keys F ((((D.scheme.d) + 1) * (D.scheme.h - a))) (D.scheme.h - a) D.count 5 5 (D.relative 1 b.cutoff)
abbrev tagArity (_ : (D.Binning a H T R θ)) := Group.arity ((((D.scheme.d) + 1) * (D.scheme.h - a))) (D.scheme.h - a) D.count
abbrev tagCap (_ : (D.Binning a H T R θ)) := (Group.Parcel (D.scheme.d) a (D.scheme.h - a) D.count).width
abbrev tagDepth (_ : (D.Binning a H T R θ)) := (D.scheme.m) + ((((D.scheme.d) + 1) * (D.scheme.h - a)))
abbrev sheetDepth (_ : (D.Binning a H T R θ)) := (D.scheme.m) + (D.scheme.d)

def preBank (s : (D.format.pair b.Elected).obj) : b.Bank.obj := fun i =>
  (D.nav s.1 i, fun l j =>
    let t := D.position a b.ha.le l j
    ((s.1.1 i).2 t, D.counter s.1 i t, s.2 ((Match.rowIndex (D.scheme.m) a).symm (i, l)) j))

private theorem preBank_net :
    Circuit F (D.format.pair b.Elected) b.Bank b.preBank ((D.format.pair b.Elected).width + 2 * b.Bank.width) := by
  let f : b.Bank.pins → (D.format.pair b.Elected).pins
    | (i, .inl h) => .inl (.inl (i, .inl h))
    | (i, .inr (l, j, .inl h)) => .inl (.inl (i, .inr (D.position a b.ha.le l j, h)))
    | (i, .inr (l, j, .inr (.inl h))) => .inl (.inr (i, .inr (.inr (D.position a b.ha.le l j, h))))
    | (i, .inr (l, j, .inr (.inr h))) => .inr ((Match.rowIndex (D.scheme.m) a).symm (i, l), j, h)
  apply Circuit.project f
  rintro x ⟨i, h|⟨l, j, h|h|h⟩⟩ <;> rfl

def bank (s : D.format.obj) : b.Bank.obj := fun i => (D.nav s i, D.sheet a b.ha 5 H T s i)
def banks (s : D.format.obj) : (b.Bank.pair b.Remote).obj := (b.bank s, Fmt.gather b.stack (b.bank s))

def bankCost (p t : ℕ) :=
  100 * (D.format.width + (D.groupInput a).width + b.Elected.width + b.Bank.width) +
  Group.patchCost (D.scheme.m) (D.scheme.d) a (D.scheme.h - a) D.count b.tagCap p + Group.cost ((D.scheme.m) + a) ((((D.scheme.d) + 1) * (D.scheme.h - a))) (D.scheme.h - a) D.count +
    gatherCost (D.scheme.m) (D.scheme.d) b.stack.width t

variable {u p t : ℕ} {L : Set (Table F)} {I : Type*}

theorem banks_net (hu : 3 ≤ u) (hg : Access F u L b.tagDepth b.tagCap p)
    (hs : Access F u L b.sheetDepth b.stack.width t)
    (ha : b.tagArity ≤ u) (hk : (b.tagKeys : Set _) ⊆ L) (X : I → D.format.obj)
    (recip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1) :
    Assembly.Computes F u L D.format (b.Bank.pair b.Remote) X (b.banks ∘ X) (fun _ => 1) (b.bankCost p t) := by
  let Y := D.groups a b.ha.le ∘ X
  have prep := Computes.of_map (x := X) (y := Y) (Map.circuit (L := L) hu (D.groups_circuit a b.ha.le))
    (fun _ => rfl)
  have elect := prep.comp (Group.labels_net hu (Nat.sub_pos_of_lt b.ha) hg le_rfl Y recip ha hk)
  let Z := b.bank ∘ X
  have keep := Computes.of_map (x := X) (y := X) (Map.circuit (L := L) hu (Circuit.id F D.format)) (fun _ => rfl)
  have get := (keep.pair hu elect).comp
    (Computes.of_map (y := Z) (Map.circuit hu b.preBank_net) (fun _ => rfl))
  have back := Computes.of_map (x := Z) (y := Z) (Map.circuit (L := L) hu (Circuit.id F b.Bank)) (fun _ => rfl)
  have all := get.comp (back.pair hu (gather_neighbors b.stack hu hs le_rfl Z recip))
  simp only [one_mul] at all
  refine all.mono ?_
  unfold bankCost
  rw [Format.width_pair D.format b.Elected]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)

abbrev Nav (_ : (D.Binning a H T R θ)) := Neighborhood.Rows (D.childM a) (D.childD a 5)
abbrev Prior (_ : (D.Binning a H T R θ)) := Neighborhood.Rows (D.scheme.m) ((D.scheme.d) + 1)
abbrev Mask (_ : (D.Binning a H T R θ)) := Neighborhood.Mask (D.scheme.m) (((D.scheme.d) + 1) + ((D.scheme.h - a) + 1)) (D.childD a 5)

def prior (s : D.format.obj) : b.Prior.obj := fun v j =>
  let q := (Pattern.tag (D.scheme.d)).symm j
  if q.1 then v else D.nav s v q.2

omit [Field F] in
theorem prior_self (s : D.format.obj) (v : B (D.scheme.m)) : b.prior s v (Pattern.tag (D.scheme.d) (true, 0)) = v := by
  simp [prior]

omit [Field F] in
theorem prior_peer (s : D.format.obj) (v : B (D.scheme.m)) (j : B (D.scheme.d)) :
    b.prior s v (Pattern.tag (D.scheme.d) (false, j)) = D.nav s v j := by simp [prior]

def mask (s : D.format.obj) : b.Mask.obj := Child.mask (b.prior s) (D.binNav a b.ha 5 s)
def links (s : D.format.obj) : (b.Nav.pair b.Mask).obj := (D.binNav a b.ha 5 s, b.mask s)

private theorem prior_net : Circuit F D.format b.Prior b.prior (D.format.width + 34 * b.Prior.width) := by
  have hd : Install.Depends (b.Prior.code ∘ b.prior ∘ D.format.code.symm) 1 := by
    rintro ⟨v, j, i⟩
    obtain ⟨⟨f, k⟩, rfl⟩ := (Pattern.tag (D.scheme.d)).surjective j
    cases f
    · let t : D.format.pins := .inl (v, .inl (k, i))
      refine ⟨{t}, by simp, fun x y he => ?_⟩
      change (Format.addr (D.scheme.m)).code (b.prior (D.format.code.symm x) v (Pattern.tag (D.scheme.d) (false, k))) i =
        (Format.addr (D.scheme.m)).code (b.prior (D.format.code.symm y) v (Pattern.tag (D.scheme.d) (false, k))) i
      rw [prior_peer, prior_peer]
      exact (congrFun (D.format.code.apply_symm_apply x) t).trans
        ((he t (by simp)).trans (congrFun (D.format.code.apply_symm_apply y) t).symm)
    · refine ⟨∅, by simp, fun x y _ => ?_⟩
      change (Format.addr (D.scheme.m)).code (b.prior (D.format.code.symm x) v (Pattern.tag (D.scheme.d) (true, k))) i =
        (Format.addr (D.scheme.m)).code (b.prior (D.format.code.symm y) v (Pattern.tag (D.scheme.d) (true, k))) i
      simp only [prior, Equiv.symm_apply_apply, ite_true]
  exact hd.bnet F

abbrev precision (_ : (D.Binning a H T R θ)) := (D.childM a) + 2 ^ (((D.scheme.d) + 1) + ((D.scheme.h - a) + 1)) + 2 ^ (D.childD a 5)
def linkCost := 12 * D.format.width + 34 * b.Prior.width + 2 * (D.navCost a (D.childD a 5)) + 2 ^ (D.childM a) * (100 + b.precision) ^ 40

theorem links_net : Circuit F D.format (b.Nav.pair b.Mask) b.links b.linkCost := by
  have nav : Circuit F D.format b.Nav (D.binNav a b.ha 5) (D.navCost a (D.childD a 5)) := D.nav_net a b.ha.le false 5
  have hm : (D.childM a) ≤ b.precision := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hp : 2 ^ (((D.scheme.d) + 1) + ((D.scheme.h - a) + 1)) ≤ b.precision := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hq : 2 ^ (D.childD a 5) ≤ b.precision := Nat.le_add_left _ _
  obtain ⟨k, hk, hc⟩ := Child.cheap_mask F (m := (D.scheme.m)) (e := (D.scheme.h - a) + 1) hm hp hq
  have h : k ≤ 2 ^ (D.childM a) * (100 + b.precision) ^ 40 := (Nat.le_add_left _ _).trans hc
  refine (nav.pair ((b.prior_net.pair nav).comp hk)).mono ?_
  unfold linkCost
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)

private theorem small : 2 ^ (D.scheme.d + Child.width (D.scheme.h - a) 5) ≤ 2 ^ (b.target.d) :=
  Nat.pow_le_pow_right (by decide) (by change (D.scheme.d + Child.width (D.scheme.h - a) 5) ≤ ((D.scheme.d + Child.width (D.scheme.h - a) 5) + 1) * 3; omega)

private theorem charge (x : ℕ) (hx : x ≤ (100 + (((b.target.m) + 2 ^ (b.target.d)))) ^ 201) : 2 ^ (b.target.m) * x ≤ (D.navCost a (b.target.d)) :=
  (Nat.mul_le_mul_left _ hx).trans (Nat.le_add_left _ _)

theorem flags_bound : b.Flags.width ≤ (D.navCost a (b.target.d)) := by
  rw [Flags, Format.width_vec, Format.width_pair, Format.width_vec, Format.width_bit, mul_one]
  refine b.charge _ ((show 1 + 2 ^ (b.target.d) ≤ 100 + (((b.target.m) + 2 ^ (b.target.d))) by omega).trans ?_)
  exact Nat.le_self_pow (by decide) _

private theorem step_bound : (Neighborhood.Rows (b.target.m) (D.scheme.d + Child.width (D.scheme.h - a) 5)).width ≤ (D.navCost a (b.target.d)) := by
  rw [Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr]
  have hp := Nat.zero_le (2 ^ (b.target.d))
  refine b.charge _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 201)))
  rw [pow_two]
  exact Nat.mul_le_mul (b.small.trans (by omega)) (by omega)

private theorem step_net : Circuit F D.format (Neighborhood.Rows (b.target.m) (D.scheme.d + Child.width (D.scheme.h - a) 5)) b.step (100 * (D.navCost a (b.target.d))) := by
  have start := (D.groups_circuit a b.ha.le).comp (Child.fromGroup_circuit F false)
  have walk : Circuit F (Child.Input D.scheme.m D.scheme.d) (Neighborhood.Rows (b.target.m) (D.scheme.d + Child.width (D.scheme.h - a) 5)) (Child.step (D.scheme.h - a) 5)
      ((Child.Input D.scheme.m D.scheme.d).width + 68 * (Neighborhood.Rows (b.target.m) (D.scheme.d + Child.width (D.scheme.h - a) 5)).width) :=
    Child.step_depends.bnet F
  refine (start.comp walk).mono ?_
  have h := b.step_bound
  unfold Template.navCost Template.groupInput at h ⊢
  omega

private abbrev Adj := Format.vec (b.target.m) (.vec (b.target.d) .bit)
private abbrev Raw := (D.Status a).pair b.Adj
private def pair (x : b.Raw.obj) : b.Flags.obj := fun v => (x.1 v, x.2 v)

private theorem pair_net : Circuit F b.Raw b.Flags b.pair (3 * b.Flags.width) := by
  have h : Circuit F b.Raw b.Flags b.pair (b.Raw.width + 2 * b.Flags.width) := by
    apply Circuit.project (fun (j : b.Flags.pins) => Sum.map (fun i => (j.1, i)) (fun i => (j.1, i)) j.2)
    rintro x ⟨i, j|j⟩ <;> rfl
  have he : b.Raw.width = b.Flags.width := by
    change (Format.pair (.vec (b.target.m) .bit) (.vec (b.target.m) (.vec (b.target.d) .bit))).width = _
    simp only [Flags, Format.width_pair, Format.width_vec, mul_add]
  exact h.mono (by omega)

theorem status_net : Circuit F D.format b.Flags b.status (200 * (D.navCost a (b.target.d))) := by
  have hnav : Circuit F D.format (Neighborhood.Rows (b.target.m) (b.target.d)) (D.binNav a b.ha 5) (D.navCost a (b.target.d)) :=
    D.nav_net a b.ha.le false 5
  obtain ⟨s, g, hg⟩ := Child.cheap_coreFlags F (Nat.le_add_right (b.target.m) (2 ^ (b.target.d))) (Nat.le_add_left (2 ^ (b.target.d)) (b.target.m))
    (b.small.trans (Nat.le_add_left _ _))
  have hb : s ≤ (D.navCost a (b.target.d)) := (le_trans (Nat.le_add_left _ _) hg).trans
    (b.charge _ (Nat.pow_le_pow_right (by positivity) (by decide)))
  have ha := (hnav.pair b.step_net).comp (g.mono hb)
  have hh := ((D.status_net a).pair ha).comp b.pair_net
  have h₁ : (D.Status a).width ≤ b.Flags.width := by
    change (Format.vec (b.target.m) .bit).width ≤ _
    simp only [Flags, Format.width_pair, Format.width_vec]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have h₂ := b.flags_bound
  have h₃ : D.format.width ≤ (D.navCost a (b.target.d)) := by unfold navCost; omega
  have eq : b.pair ∘ (fun i => (D.childLive a i,
      Child.coreFlags (D.binNav a b.ha 5 i) (b.step i))) = b.status := by
    funext i v; simp only [Function.comp_apply, pair, status]
  rw [← eq]
  simp only [Function.comp_def] at hh ⊢
  refine hh.mono ?_
  unfold Template.statusCost
  have same : (D.navCost a (b.target.d)) = D.navCost a (D.childD a 5) := rfl
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)

abbrev View := (b.Bank.pair b.Remote).pair (b.Nav.pair b.Mask)
abbrev Tile (_ : (D.Binning a H T R θ)) :=
  Format.pair (.addr ((D.scheme.h - a) + 1)) (.pair (.addr a) (.pair (D.Sheet (D.scheme.h - a))
    (.pair (.vec (D.scheme.d) (D.Sheet (D.scheme.h - a))) (.vec (D.scheme.d) (.vec ((D.scheme.h - a) + 1) (.vec (D.childD a 5) .bit))))))
abbrev Fields := Format.pair (.addr b.target.ℓ) (.vec b.target.k (.vec b.target.e (Trail.pointer D.scheme 0)))
abbrev Rows (_ : (D.Binning a H T R θ)) := Fmt.rows (D.childM a) (D.childD a 5) a
abbrev Output := b.target.format.pair (Trail.controls D.scheme b.target 0)

def view (r : D.format.obj) : b.View.obj := (b.banks r, b.links r)

def tiles (v : b.View.obj) : (b.Rows b.Tile).obj := fun i =>
  (v.2.1 i, fun l =>
    let j := ((Match.rowIndex (D.scheme.m) ((D.scheme.h - a) + 1)) i).1
    let z := ((Match.rowIndex (D.scheme.m) ((D.scheme.h - a) + 1)) i).2
    (z, l, (v.1.1 j).2 l, fun s => v.1.2 j s l,
      fun s t k => v.2.2 j ((Equiv.symm (Match.rowIndex ((D.scheme.d) + 1) ((D.scheme.h - a) + 1))) (Pattern.tag (D.scheme.d) (true, 0), z)) k ((Equiv.symm (Match.rowIndex ((D.scheme.d) + 1) ((D.scheme.h - a) + 1))) (Pattern.tag (D.scheme.d) (false, s), t))))

def label (v : b.Tile.obj) : B b.target.ℓ :=
  (Parcel.record D.scheme (D.childD a 5) (Sheet.slots H) b.depth).serial
    (Sheet.record D v.2.2.1 H T b.pos b.depth (D.childD a 5) v.2.2.2.1
      (fun _ s t => Child.select (v.2.2.2.2 s t)) v.1)

def issue (v : b.Tile.obj) : b.Fields.obj :=
  (b.label v, fun i j => Trail.point D.scheme (b.marked v.2.2.1 v.1 v.2.1 (b.label v) i j))

def deliver (s : (b.Rows b.Fields).obj) : b.Output.obj :=
  (fun i => ((s i).1, fun l => ((s i).2 l).1), fun i l => ((s i).2 l).2)

def result (s : D.format.obj) : b.Output.obj := (b.data s, (b.move s).commands)

omit [Field F] in
private theorem record_congr {v k : ℕ} (sheet : (D.Sheet v).obj) (u : ℕ) (hH : 0 < H)
    (near : B D.scheme.d → (D.Sheet v).obj) (x y : B (v + 1) → B D.scheme.d → B (v + 1) → B k)
    (z : B (v + 1)) (he : ∀ s t, x z s t = y z s t) :
    Sheet.record D sheet H T hH u k near x z = Sheet.record D sheet H T hH u k near y z := by
  funext i
  unfold Sheet.record
  cases h : Sheet.find D sheet u z i with
  | none => rfl
  | some j =>
    have ht := (Sheet.find_spec _ _ _ _ _ _ h).2.1
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change Sheet.target D sheet H T hH u k near x j = Sheet.target D sheet H T hH u k near y j
    funext s
    unfold Sheet.target
    cases (D.scheme.decode (sheet j).1).peer 0 s with
    | none => rfl
    | some t => simp only [ht, he]

private theorem label_eq (r : D.format.obj) (i : B (D.childM a)) (l : B a) :
    b.label ((b.tiles (b.view r) i).2 l) = (b.data r i).2 l := by
  let y := (Match.rowIndex (D.scheme.m) ((D.scheme.h - a) + 1)) i
  let page := D.sheet a b.ha 5 H T r
  let near := fun s => page (D.nav r y.1 s) l
  let nav := D.binNav a b.ha 5 r
  let raw := fun z s t => Child.index nav (((Match.rowIndex (D.scheme.m) ((D.scheme.h - a) + 1))).symm (y.1, z)) (((Match.rowIndex (D.scheme.m) ((D.scheme.h - a) + 1))).symm (D.nav r y.1 s, t))
  let short := fun (_ : B ((D.scheme.h - a) + 1)) s t => Child.select
    (fun k => b.mask r y.1 ((Equiv.symm (Match.rowIndex ((D.scheme.d) + 1) ((D.scheme.h - a) + 1))) (Pattern.tag (D.scheme.d) (true, 0), y.2)) k ((Equiv.symm (Match.rowIndex ((D.scheme.d) + 1) ((D.scheme.h - a) + 1))) (Pattern.tag (D.scheme.d) (false, s), t)))
  have he (s : B (D.scheme.d)) (t : B ((D.scheme.h - a) + 1)) : short y.2 s t = raw y.2 s t := by
    have h := Child.index_eq (b.prior r) nav y.1 (Pattern.tag (D.scheme.d) (true, 0)) (Pattern.tag (D.scheme.d) (false, s)) y.2 t
    rw [b.prior_self, b.prior_peer] at h
    exact h.symm
  let code := (Parcel.record D.scheme (D.childD a 5) (Sheet.slots H) b.depth).serial
  simp only [label, tiles, view, banks, links, bank, Fmt.gather, data, frame, Parcel.encode, childFrame]
  change code (Sheet.record D (page y.1 l) H T b.pos b.depth (D.childD a 5) near short y.2) =
    code (Sheet.record D (page y.1 l) H T b.pos b.depth (D.childD a 5) near raw y.2)
  exact congrArg code (record_congr _ _ b.pos _ _ _ _ he)

theorem issued (r : D.format.obj) :
    b.deliver (Fmt.update b.issue (b.tiles (b.view r))) = b.result r := by
  simp only [deliver, Fmt.update, issue, result]
  apply Prod.ext
  · funext i
    exact Prod.ext rfl (funext fun j => b.label_eq r i j)
  · funext i l j s
    let t := (b.tiles (b.view r) i).2 l
    change Trail.point _ (b.marked t.2.2.1 t.1 t.2.1 (b.label t) j s) = _
    rw [show b.label t = _ from b.label_eq r i l]
    simp only [move, Trail.Move.commands, t, tiles, view, banks, bank]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)

private theorem tiles_net :
    Circuit F b.View (b.Rows b.Tile) b.tiles (b.View.width + 34 * (b.Rows b.Tile).width) := by
  let X := b.View
  let Y := b.Rows b.Tile
  have h : Install.Depends (Y.code ∘ b.tiles ∘ X.code.symm) 1 := by
    have pin (i : Y.pins) (j : X.pins) (he : ∀ t, Y.code (b.tiles t) i = X.code t j) :
        ∃ s : Finset X.pins, s.card ≤ 1 ∧ ∀ x y, (∀ l ∈ s, x l = y l) →
          (Y.code ∘ b.tiles ∘ X.code.symm) x i = (Y.code ∘ b.tiles ∘ X.code.symm) y i := by
      refine ⟨{j}, by simp, fun x y h => ?_⟩
      simp only [Function.comp_apply, he, Equiv.apply_symm_apply]
      exact h j (by simp)
    rintro ⟨v, h|⟨l, i|j|k|⟨s, t⟩|⟨s, r, k, t⟩⟩⟩
    · exact pin _ (.inr (.inl (v, h))) fun _ => rfl
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact pin _ (.inl (.inl (((Match.rowIndex (D.scheme.m) ((D.scheme.h - a) + 1)) v).1, .inr (l, k)))) fun _ => rfl
    · exact pin _ (.inl (.inr (((Match.rowIndex (D.scheme.m) ((D.scheme.h - a) + 1)) v).1, s, l, t))) fun _ => rfl
    · exact pin _ (.inr (.inr (((Match.rowIndex (D.scheme.m) ((D.scheme.h - a) + 1)) v).1, (Equiv.symm (Match.rowIndex ((D.scheme.d) + 1) ((D.scheme.h - a) + 1))) (Pattern.tag (D.scheme.d) (true, 0), ((Match.rowIndex (D.scheme.m) ((D.scheme.h - a) + 1)) v).2),
        k, (Equiv.symm (Match.rowIndex ((D.scheme.d) + 1) ((D.scheme.h - a) + 1))) (Pattern.tag (D.scheme.d) (false, s), r), t))) fun _ => rfl
  exact h.bnet F

private theorem deliver_net : Circuit F (b.Rows b.Fields) b.Output b.deliver
    ((b.Rows b.Fields).width + 2 * b.Output.width) := by
  let f : b.Output.pins → (b.Rows b.Fields).pins
    | .inl (v, .inl i) => (v, .inl i)
    | .inl (v, .inr (l, j)) => (v, .inr (l, .inl j))
    | .inr (v, l, j) => (v, .inr (l, .inr j))
  apply Circuit.project f
  rintro x (⟨_, _|_⟩|_) <;> rfl

def gate : Table F := weightTable b.issue (fun _ => 1)
def keys := insert b.gate b.tagKeys
def arity := b.tagArity + b.Tile.width + b.Fields.width

theorem card_keys : b.keys.card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Group.card_keys F))

def cost (p t : ℕ) :=
  20 * D.format.width + b.bankCost p t + 4 * b.linkCost + 4 * (b.View.width + 34 * (b.Rows b.Tile).width)
    + updateCost (D.childM a) (D.childD a 5) a b.Tile b.Fields + 4 * ((b.Rows b.Fields).width + 2 * b.Output.width)

variable {u p t : ℕ} {L : Set (Table F)} {I : Type*}

theorem computes (hu : 3 ≤ u) (hg : Access F u L b.tagDepth b.tagCap p)
    (hs : Access F u L b.sheetDepth b.stack.width t)
    (ha : b.arity ≤ u) (hk : (b.keys : Set _) ⊆ L) (X : I → D.format.obj)
    (recip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1) :
    Assembly.Computes F u L D.format b.Output X (b.result ∘ X) (fun _ => 1) (b.cost p t) := by
  unfold arity at ha
  have hb := b.banks_net hu hg hs (by omega) (fun _ h => hk (Finset.mem_insert_of_mem h)) X recip
  have ht := Computes.of_map (L := L) (x := X) (y := b.links ∘ X) (Map.circuit hu b.links_net) (fun _ => rfl)
  let Y := b.tiles ∘ b.view ∘ X
  have hi := (hb.pair hu ht).comp
    (Computes.of_map (y := Y) (Map.circuit hu b.tiles_net) (fun _ => rfl))
  have update := computes_update b.issue (fun _ => (1 : F)) hu (by omega)
    (hk (Finset.mem_insert_self _ _)) Y
  have h := (hi.comp update).comp (Computes.of_map (y := b.result ∘ X) (Map.circuit hu b.deliver_net)
    (fun i => b.issued (X i)))
  simp only [Fmt.weight, Function.comp_apply, Finset.prod_const_one, one_mul] at h
  refine h.mono ?_
  unfold cost
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
open BatchDescent.Phase

structure Case where
  F : Type
  [field : Field F]
  D : Template F
  a : ℕ
  H : ℕ
  T : ℕ
  R : ℕ
  θ : ℝ
  b : D.Binning a H T R θ
  p : Rounds.Contraction.Prices F
  t : ℕ
  hd : D.scheme.d ≤ 4
  hk : D.scheme.k = 0

instance proofInstance062_2 : ProjectionType (@Case.field) := @Case.field

namespace Case
variable (i : Case)
abbrev m := i.D.scheme.m
abbrev h := i.D.scheme.h
abbrev n := i.h - i.a
abbrev d := i.D.scheme.d
abbrev q := (i.d + 1) * i.n
abbrev short := 1000000 + i.H + 2 ^ i.b.depth + i.D.scheme.ℓ + i.D.count +
  2 ^ i.D.scheme.e + i.h + 2 ^ i.n + i.p.W + i.t
abbrev long := i.short + i.m + i.p.w + i.p.w ^ i.p.power

theorem parts : 2 ≤ i.short ∧ i.H ≤ i.short ∧ 2 ^ i.b.depth ≤ i.short ∧
    i.D.scheme.ℓ ≤ i.short ∧ i.D.count ≤ i.short ∧ 2 ^ i.D.scheme.e ≤ i.short ∧
    i.h ≤ i.short ∧ 2 ^ i.n ≤ i.short ∧ i.p.W ≤ i.short ∧ i.t ≤ i.short := by
  unfold short
  generalize 2 ^ i.b.depth = x, 2 ^ i.D.scheme.e = y, 2 ^ i.n = z
  omega

theorem short_two : 2 ≤ i.short := i.parts.1
theorem short_long : i.short ≤ i.long := by unfold long; omega
theorem long_two : 2 ≤ i.long := i.short_two.trans i.short_long
end Case

abbrev Short := Poly Case.short
abbrev Long := Poly Case.long

def Mixed (j f : Case → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ 2 ^ (j i) * i.long ^ k + 2 ^ (j i + i.h) * i.short ^ k

abbrev Cost := Mixed Case.m
abbrev Row := Mixed (fun _ => 0)

variable {j f g n : Case → ℕ}

theorem Short.long (h : Short f) : Long f := h.grow Case.short_long
theorem short_const (k : ℕ) : Short (fun _ => k) := Poly.const Case.short_two k
theorem long_const (k : ℕ) : Long (fun _ => k) := Poly.const Case.long_two k

namespace Mixed
theorem mono (h : Mixed j f) (hg : ∀ i, g i ≤ f i) : Mixed j g :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hg i).trans (hk i)⟩

theorem add (h : Mixed j f) (h' : Mixed j g) : Mixed j (fun i => f i + g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨max l k + 1, fun i => (Nat.add_le_add (hl i) (hk i)).trans ?_⟩
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.long_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.short_two ..))

theorem mul (h : Mixed j f) (h' : Short g) : Mixed j (fun i => f i * g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'.bound
  refine ⟨l + k, fun i => (Nat.mul_le_mul (hl i) (hk i)).trans ?_⟩
  simp only [add_mul, mul_assoc, pow_add]
  gcongr
  exact i.short_long

theorem left (h : Mixed j f) (h' : Short g) : Mixed j (fun i => g i * f i) :=
  (h.mul h').mono fun _ => le_of_eq (mul_comm ..)

theorem scale (h : Mixed j f) (k : ℕ) : Mixed j (fun i => k * f i) := h.left (short_const k)

theorem long (j : Case → ℕ) (h : Long f) : Mixed j (fun i => 2 ^ (j i) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_right ..)⟩

theorem short (j : Case → ℕ) (h : Short f) : Mixed j (fun i => 2 ^ (j i + i.h) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_left ..)⟩
end Mixed

theorem Long.row (h : Long f) : Row f := by
  simpa only [pow_zero, one_mul] using Mixed.long (fun _ => 0) h

theorem Short.blocks (h : Short f) : Row (fun i => 2 ^ i.h * f i) := by
  simpa only [zero_add] using Mixed.short (fun _ => 0) h

theorem Short.groups (h : Short f) : Row (fun i => 2 ^ i.a * f i) :=
  h.blocks.mono (fun i => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) i.b.ha.le))

theorem Row.hosts (h : Row f) : Cost (fun i => 2 ^ i.m * f i) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun i => ?_⟩
  simpa only [pow_zero, one_mul, zero_add, mul_add, ← mul_assoc, ← pow_add] using Nat.mul_le_mul_left (2 ^ i.m) (hk i)

theorem Row.expand (h : Row f) (h' : Short (fun i => 2 ^ n i)) :
    Cost (fun i => 2 ^ (i.m + n i) * f i) := by
  simpa only [pow_add, mul_assoc] using Row.hosts (h.left h')

theorem Row.cost (h : Row f) : Cost f :=
  h.hosts.mono fun _ => Nat.le_mul_of_pos_left _ (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
open BatchDescent.Phase

theorem bins : Short (fun i => i.H) :=
  Poly.of_le Case.short_two fun i => i.parts.2.1

theorem depths : Short (fun i => 2 ^ i.b.depth) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.1

theorem labels : Short (fun i => i.D.scheme.ℓ) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.1

theorem counters : Short (fun i => i.D.count) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.1

theorem spans : Short (fun i => 2 ^ i.D.scheme.e) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.1

theorem height : Short (fun i => i.h) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.2.1

theorem tiles : Short (fun i => 2 ^ i.n) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.2.2.1

theorem weights : Short (fun i => i.p.W) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.2.2.2.1

theorem payload : Short (fun i => i.t) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.2.2.2.2

theorem hosts : Long Case.m := Poly.of_le Case.long_two fun i => by unfold Case.long; omega

theorem threshold : Long (fun i => i.p.w ^ i.p.power) :=
  Poly.of_le Case.long_two fun _ => Nat.le_add_left ..

theorem groupHeight : Short Case.a := height.mono fun i => i.b.ha.le

theorem slots : Short (fun i => 2 ^ i.d) :=
  (short_const (2 ^ 4)).mono fun i => Nat.pow_le_pow_right (by decide) i.hd

theorem stations : Short (fun i => 2 ^ i.D.scheme.k) := by
  refine (short_const 1).mono fun i => ?_
  simp only [i.hk, pow_zero, le_refl]

theorem suffix : Short (fun i => 2 ^ (i.n + 1)) :=
  Poly.exp_add tiles (short_const 2)

theorem path : Short (fun i => 2 ^ i.q) := by
  refine (tiles.pow 5).mono fun i => ?_
  rw [← pow_mul, mul_comm i.n]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.succ_le_succ i.hd))

theorem childSlots : Short (fun i => 2 ^ i.b.target.d) := by
  have hw : Short (fun i => 2 ^ Child.width i.n 5) :=
    suffix.mono (fun i => Nat.pow_le_pow_right (by decide) (min_le_left ..))
  refine (((slots.exp_add hw).exp_add (g := fun _ => 1) (short_const 2)).pow 3).mono fun i => ?_
  rw [← pow_mul]

theorem childHosts : Long (fun i => i.b.target.m) := hosts.add (Short.long suffix.of_exp)

theorem childStations : Short (fun i => 2 ^ i.b.target.k) :=
  (bins.add (short_const 1)).exp_clog

theorem childSpans : Short (fun i => 2 ^ i.b.target.e) :=
  ((depths.exp_add spans).exp_add (short_const 2)).exp_add (short_const 2)

theorem childLabels : Short (fun i => i.b.target.ℓ) := by
  have hk := childStations.of_exp
  have hd := childSlots.of_exp
  have hu := depths.of_exp
  refine (depths.mul (hk.add (labels.add (spans.mul (hd.add (hk.add hu)))))).mono fun i => ?_
  change (Parcel.record i.D.scheme (i.D.childD i.a 5) (Sheet.slots i.H) i.b.depth).width ≤ _
  rw [Parcel.width]

variable {f : Case → ℕ}
theorem Row.children (h : Row f) : Cost (fun i => 2 ^ i.b.target.m * f i) :=
  h.expand suffix

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
open BatchDescent Coloring

theorem sheet : Short (fun i => (i.D.Sheet i.n).width) := by
  refine (tiles.mul (labels.add (counters.add suffix.of_exp))).mono fun i => ?_
  rw [Template.sheet_width]

theorem stack : Row (fun i => i.b.stack.width) :=
  sheet.groups.mono fun i => by rw [Binning.stack, Format.width_vec]

theorem parcel : Row (fun i => i.b.tagCap) := by
  have h := Short.groups (tiles.mul counters)
  refine ((long_const 1).row.add ((Long.row (slots.long.mul (long_const 2))).add h)).mono fun i => ?_
  simp only [Binning.tagCap, Group.Parcel, Group.Flags, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]

theorem patch : Short (fun i => (Group.Patch i.q i.n i.D.count).width) := by
  refine ((short_const 1).add (path.mul ((path.mul (short_const 2)).add (tiles.mul counters)))).mono fun i => ?_
  rw [Group.width_patch]

theorem groupLabels : Short (fun i => (Group.Labels i.n).width) := by
  refine (tiles.mul suffix.of_exp).mono fun i => ?_
  rw [Group.Labels, Format.width_vec, Format.width_addr]

theorem tagArity : Short (fun i => i.b.tagArity) := by
  have hs : Short (fun i => (Group.Summary i.n).width) :=
    (tiles.mul (tiles.of_exp.add (tiles.mul suffix.of_exp))).mono fun i => by rw [Group.width_summary]
  exact ((patch.add hs).add tiles.of_exp).add groupLabels

theorem pointer : Short (fun i => (Trail.pointer i.D.scheme 0).width) := by
  refine ((short_const 1).add ((short_const 0).add (height.add
    (stations.of_exp.add spans.of_exp)))).mono fun i => ?_
  simp only [Trail.pointer, Format.width_pair, Format.width_addr]
  rfl

theorem fields : Short (fun i => i.b.Fields.width) := by
  refine (childLabels.add (childStations.mul (childSpans.mul pointer))).mono fun i => ?_
  rw [Fields, Format.width_pair, Format.width_addr, Format.width_vec, Format.width_vec]

theorem tile : Short (fun i => i.b.Tile.width) := by
  have hf := slots.mul (suffix.mul (childSlots.mul (short_const 1)))
  refine (suffix.of_exp.add (groupHeight.add (sheet.add ((slots.mul sheet).add hf)))).mono fun i => ?_
  simp only [Tile, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_addr (i.D.scheme.h - i.a + 1), Format.width_bit]

theorem arity : Short (fun i => i.b.arity) := (tagArity.add tile).add fields

variable {A B : Case → Format} {f : Case → ℕ}

theorem pair_cost (h : Cost (fun i => (A i).width)) (h' : Cost (fun i => (B i).width)) :
    Cost (fun i => ((A i).pair (B i)).width) :=
  (h.add h').mono fun _ => (Format.width_pair _ _).le

theorem rows (h : Short (fun i => (A i).width)) : Cost (fun i => (i.b.Rows (A i)).width) :=
  (Row.children ((Long.row (childSlots.long.mul childHosts)).add h.groups)).mono
    fun _ => (Fmt.width_rows ..).le

theorem targetFormat : Cost (fun i => i.b.target.format.width) :=
  rows (A := fun i => .addr i.b.target.ℓ) (childLabels.mono fun _ => (Format.width_addr _).le)

theorem format : Cost (fun i => i.D.format.width) := by
  have h : Cost (fun i => i.D.scheme.format.width) := by
    refine (Row.hosts ((Long.row (slots.long.mul hosts)).add labels.blocks)).mono fun i => ?_
    rw [Scheme.format, Fmt.width_rows, Format.width_addr]
  apply pair_cost h
  have flags := Long.row (slots.long.mul (long_const 2))
  refine (Row.hosts ((long_const 2).row.add (flags.add counters.blocks))).mono fun i => ?_
  simp only [Template.header, Group.Flags, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]

theorem bankFmt (h : Row (fun i => (A i).width)) :
    Cost (fun i => (Fmt.bank i.m i.d (A i)).width) := by
  refine (Row.hosts ((Long.row (slots.long.mul hosts)).add h)).mono fun i => ?_
  rw [Fmt.bank, Format.width_vec, Format.width_pair, Format.width_vec, Format.width_addr]

theorem bank : Cost (fun i => i.b.Bank.width) := bankFmt stack

theorem groupInput : Cost (fun i => (i.D.groupInput i.a).width) := bankFmt parcel

theorem remote : Cost (fun i => i.b.Remote.width) :=
  (Row.hosts (stack.left slots)).mono fun i => by rw [Remote, Format.width_vec, Format.width_vec]

theorem output : Cost (fun i => i.b.Output.width) := by
  apply pair_cost targetFormat
  refine (Short.groups (childStations.mul (childSpans.mul pointer))).children.mono fun i => ?_
  rw [Trail.controls, Format.width_vec, Trail.localCommands, Format.width_vec, Format.width_vec, Format.width_vec]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
open Coloring

abbrev Case.tagFee (i : Case) := i.p.fee i.b.tagDepth i.b.tagCap
abbrev Case.sheetFee (i : Case) := i.p.fee i.b.sheetDepth i.b.stack.width

variable {j v : Case → ℕ}

theorem fee (hj : Short (fun i => 2 ^ j i)) (hv : Row v) :
    Cost (fun i => i.p.fee (i.m + j i) (v i)) := by
  have h := (Row.expand ((hv.add (long_const 1).row).add threshold.row) hj).left
    ((short_const 1000).mul ((short_const 1).add weights))
  exact h.mono fun i => by rw [Rounds.Contraction.Prices.fee, mul_assoc]

theorem gather (hj : Short (fun i => 2 ^ j i)) (hv : Row v) :
    Cost (fun i => gatherCost i.m (j i) (v i) (i.p.fee (i.m + j i) (v i))) := by
  have hm : Long (fun i => i.m + j i) := hosts.add (Short.long hj.of_exp)
  have hc := ((long_const 100).add ((hm.add ((long_const 3).mul hosts)).add (long_const 1))).pow 200
  have hw := Row.expand ((hm.row.add hv).add (long_const 1).row) hj
  refine ((((fee hj hv).scale 4).add ((Long.row hc).expand hj |>.scale 4)).add
    (hw.scale 1100)).mono fun i => ?_
  rw [gatherCost, mul_assoc 1100]

theorem Short.hostGroups {f : Case → ℕ} (h : Short f) : Cost (fun i => 2 ^ (i.m + i.a) * f i) :=
  h.groups.hosts.mono fun i => by rw [pow_add, mul_assoc]

private theorem patchCost :
    Cost (fun i => Group.patchCost i.m i.d i.a i.n i.D.count i.b.tagCap i.tagFee) := by
  have patches : Cost (fun i => (Group.Patches i.m i.d i.a i.n i.D.count).width) :=
    patch.hostGroups.mono fun i => by rw [Group.Patches, Format.width_vec]
  have loads : Cost (fun i => (Format.vec i.m (.vec i.q (Group.Parcel i.d i.a i.n i.D.count))).width) :=
    (Row.hosts (parcel.left path)).mono fun i => by rw [Format.width_vec, Format.width_vec]
  have cost := Mixed.long Case.m (((long_const 100).add (hosts.add path.long)).pow 220)
  exact (((((groupInput.add patches).add loads).add cost).scale 1000).add (gather path parcel))

private theorem election : Cost (fun i => Group.electionCost (i.m + i.a) i.n) := by
  have hr := Short.hostGroups (((short_const 100).add tiles.of_exp).pow 5)
  have hl : Long Case.n := Short.long tiles.of_exp
  have hc := ((long_const 100).add (hl.add (hl.add (hosts.add groupHeight.long)))).pow 42
  exact (hr.add (Long.row hc).cost).left tiles

private theorem groupCost : Cost (fun i => Group.cost (i.m + i.a) i.q i.n i.D.count) :=
  ((Short.hostGroups ((short_const 1).add tagArity)).scale 100).add (election.scale 4)

theorem bankCost : Cost (fun i => i.b.bankCost i.tagFee i.sheetFee) := by
  have he : Cost (fun i => i.b.Elected.width) :=
    groupLabels.hostGroups.mono fun i => by rw [Elected, Format.width_vec]
  exact ((((((format.add groupInput).add he).add bank).scale 100).add patchCost).add
    groupCost).add (gather slots stack)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
open Coloring

private theorem priorSlots : Short (fun i => 2 ^ (i.d + 1)) := slots.exp_add (short_const 2)

private theorem maskSlots : Short (fun i => 2 ^ ((i.d + 1) + (i.n + 1))) := priorSlots.exp_add suffix

theorem prior : Cost (fun i => i.b.Prior.width) :=
  (Mixed.long Case.m (priorSlots.long.mul hosts)).mono (fun i => by
    rw [Prior, Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr])

theorem nav : Cost (fun i => i.b.Nav.width) :=
  (Long.row (childSlots.long.mul childHosts)).children.mono (fun i => by
    rw [Nav, Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr])

theorem mask : Cost (fun i => i.b.Mask.width) := by
  have h := maskSlots.mul (childSlots.mul (maskSlots.mul (short_const 1)))
  refine (Mixed.long Case.m (Short.long h)).mono fun i => ?_
  rw [Mask, Neighborhood.Mask, Format.width_vec, Format.width_vec, Format.width_vec,
    Format.width_vec, Format.width_bit]

theorem view : Cost (fun i => i.b.View.width) :=
  pair_cost (pair_cost bank remote) (pair_cost nav mask)

private theorem childInput : Cost (fun i => (Child.Input i.m i.d).width) := by
  refine (Mixed.long Case.m (slots.long.mul ((long_const 1).add hosts))).mono fun i => ?_
  rw [Child.Input, Format.width_vec, Format.width_vec, Format.width_pair, Format.width_bit, Format.width_addr]

private theorem navCost : Cost (fun i => i.D.navCost i.a i.b.target.d) := by
  have h := ((long_const 100).add (childHosts.add childSlots.long)).pow 201
  exact ((format.add (groupInput.scale 3)).add (childInput.scale 68)).add (Long.row h).children

theorem linkCost : Cost (fun i => i.b.linkCost) := by
  have h := ((long_const 100).add ((childHosts.add maskSlots.long).add childSlots.long)).pow 40
  exact (((format.scale 12).add (prior.scale 34)).add (navCost.scale 2)).add (Long.row h).children

private theorem update : Cost (fun i => updateCost i.b.target.m i.b.target.d i.a i.b.Tile i.b.Fields) :=
  Row.children (((Long.row (childSlots.long.mul childHosts)).scale 4).add
    (Short.groups (((short_const 1).add tile).add fields)))

theorem charge : Cost (fun i => i.b.cost i.tagFee i.sheetFee) := by
  have send := (view.add ((rows tile).scale 34)).scale 4
  have recv := ((rows fields).add (output.scale 2)).scale 4
  exact (((((format.scale 20).add bankCost).add (linkCost.scale 4)).add send).add update).add recv

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end
end

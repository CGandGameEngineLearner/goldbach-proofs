import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book056
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
open Assembly Coloring Packing
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {G H : Diagram F x y}
  {S U : Scheme F} {r : S.format.obj} {t : U.format.obj}
  (p : S.Presentation r G) (q : U.Presentation t H) {z : ℕ}
  (child : B U.m ≃ B S.m × B z) (outer : Bool ↪ B U.e)

structure Carrier (v : G.V) (w : H.V) : Prop where
  parent : (child (q.vertex w).1).1 = (p.vertex v).1
  block : (q.vertex w).2.1.val = (p.vertex v).2.1.val
  seat : (q.vertex w).2.2 = 0
  left : ∀ j : Fin (G.extLeft v).length, let a := (q.boundary (.inl ((G.extLeft v).get j))).val
    a.1 = (q.vertex w, outer false) ∧ a.2.val = j.val
  right : ∀ j : Fin (G.extRight v).length, let a := (q.boundary (.inr ((G.extRight v).get j))).val
    a.1 = (q.vertex w, outer true) ∧ a.2.val = j.val

def Retains := ∀ i : slots x ⊕ slots y, ∃ w, Carrier p q child outer (portEnd G i) w

theorem owner (i : slots x ⊕ slots y) : (p.boundary i).val.1.1 = p.vertex (portEnd G i) := by
  cases i <;> exact p.end_station _

variable {p q child outer} {v : G.V} {w : H.V}

theorem Carrier.owns (c : Carrier p q child outer v w) (i : slots x ⊕ slots y) (h : portEnd G i = v) :
    (q.boundary i).val.1 = (q.vertex w, outer i.isRight) := by
  cases i with
  | inl i =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((G.mem_extLeft v i).mpr h)
    exact (c.left _).1
  | inr i =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((G.mem_extRight v i).mpr h)
    exact (c.right _).1

namespace Retains
variable (f : Retains p q child outer)
include f

theorem parent (i : slots x ⊕ slots y) :
    (child (q.boundary i).val.1.1.1).1 = (p.boundary i).val.1.1.1 := by
  obtain ⟨w, c⟩ := f i
  rw [c.owns i rfl, owner]
  exact c.parent

theorem load_le (i : B U.m) : U.load t i ≤ S.load r (child i).1 := by
  let e := q.boundary.symm.trans p.boundary
  have he (j : U.exposed t) : S.owner r (e j) = (child (U.owner t j)).1 := by
    obtain ⟨s, rfl⟩ := q.boundary.surjective j
    rw [show e (q.boundary s) = p.boundary s by simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]]
    exact (f.parent s).symm
  let g (x : U.fiber t i) : S.fiber r (child i).1 := ⟨e x.val, by rw [he, x.property]⟩
  exact Fintype.card_le_of_injective g fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))

theorem fits {k V : ℕ} (h : S.Fits r V k) : U.Fits t (2 ^ U.m + wd x + wd y) k :=
  q.fits le_rfl (fun i => (f.load_le i).trans (h.2 _))

end Retains
end OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Surface Surface.Local Routing.Private SphereScale
open scoped Classical
variable {F K A B : Type} [Field F] [Field K] [Algebra K F]
  {x y : Wire} {q h ℓ D T b d g m : ℕ} {W : ℝ}

def seamName (color : ℕ → Fin q) (k : ℕ) := (color k.unpair.1, color k.unpair.2)

namespace Seed

private def drawRow (s : Seed F) (names : ℕ → A) (n i : ℕ) (pos : F) (e : ℕ) :
    Entry F (d * b) d B A :=
  let row := s.rows.getD i (0, ⟨⟨.unit, .unit, fun _ _ => 0⟩, false, []⟩)
  ⟨pos, e, 0, if row.2.mobile then .active 0 else .collector,
    if row.2.mobile then none else some (names row.1), [],
    row.2.label (d * b) d n (Nat.pair s.color row.1)⟩

private def draw (s : Seed F) (p : Pattern K D g (probes ℓ D)) (hK : Ready K ℓ D g m b d)
    (name : ℕ → A) (color : ℕ → Fin q) (stamp : B) (shape : Shape (probes ℓ D) b d) :
    Tile F (d * b) d q B A :=
  let u := p.template F (d * b)
  let w := p.patch (F := F) hK
  let head : Entry F (d * b) d B A :=
    ⟨w.pos (.inr none), 0, 0, .collector, none, [stamp], auxLabel w.program shape none⟩
  let aux : Fin (probes ℓ D) → Entry F (d * b) d B A := fun j =>
    ⟨w.pos (.inr (some j)), (shape.1 j).val, (shape.2 j).val, .residue, none, [stamp], auxLabel w.program shape (some j)⟩
  let rows := List.ofFn fun i : Fin u.stations =>
    s.drawRow name (probes ℓ D) i.val (w.pos (.inl (u.old i))) (u.level (u.old i))
  let ports := List.ofFn fun i : Fin u.ports =>
    (seamName color ((s.ordered (d * b)).getD i.val 0), w.pos (.inl (u.edge i)), u.level (u.edge i))
  ⟨⟨head :: (List.ofFn aux ++ rows), ports, {stamp}⟩, {(stamp, .inl w.program.labels)}⟩

def tile (s : Seed F) (hK : Ready K ℓ D g m b d)
    (name : ℕ → A) (color : ℕ → Fin q) (stamp : B) (shape : Shape (probes ℓ D) b d) :
    Tile F (d * b) d q B A :=
  if h : ∃ p : Pattern K D g (probes ℓ D), s.Identifies (d * b) p then
    s.draw h.choose hK name color stamp shape
  else ⟨⟨[], [], ∅⟩, ∅⟩

end Seed

variable (P : Input F x y h D T (d * b) g W) (sc : Scales g ℓ D T m b d) (hK : Ready K ℓ D g m b d)
  (H : P.LocalRanks) (name : ℕ → A) (color : ℕ → Fin q) (stamp : P.Occupied → B)
  (shape : P.Occupied → Shape (probes ℓ D) b d) (c : P.Occupied)
include H

private theorem row_eq (i : Fin (P.grid.stations c).card) :
    let p := P.kit sc hK
    let a := Template.originalAt p P.tag c i
    (P.seed c).drawRow (B := B) name (probes ℓ D) i.val a.pos a.a =
      P.initialCopy p (P.maxPackets sc) (name ∘ P.stationRank) c i := by
  intro p a
  let v := P.grid.label c i
  have key : Nat.pair (P.seed c).color (P.stationRank v) = P.nodeRank v := by
    have h := congrArg (fun c : P.Occupied => c.val.1) (P.grid.label_cell c i)
    unfold nodeRank
    exact congrArg (fun x => Nat.pair (P.hostRank x) _) h.symm
  have hrow (w) : (P.seed c).rows.getD i.val w = P.entry v := by
    simp [seed, List.getD_eq_getElem?_getD, v]
  unfold Seed.drawRow
  rw [hrow]
  simp only [entry, key, P.inspect_label H sc.Rpos (P.maxPackets sc)]
  have hr : a.label = P.tag (n := probes ℓ D) c (.inl v) := rfl
  change _ = (⟨a.pos, a.a, 0, a.label.role, a.label.name.map _, [], _⟩ : Entry F (d * b) d B A)
  rw [hr]
  by_cases h : P.mobile v <;> simp [inspect, tag, h, v]

def initialTile : Tile F (d * b) d q B A :=
  let p := P.kit sc hK
  let row := P.originRecord p (P.maxPackets sc) (name ∘ P.stationRank) stamp shape
  ⟨row.body (seamName color ∘ P.grid.seamRank) c, {(stamp c, .inl (p c).program.labels)}⟩

theorem initial_tile :
    (P.seed c).tile hK name color (stamp c) (shape c) = P.initialTile sc hK name color stamp shape c := by
  let p := P.kit sc hK
  let u := P.grid.template K P.weight c
  let a := P.planAt sc K c
  have ha := P.seed_identifies (K := K) sc H c
  have he : ∃ q : Pattern K D g (probes ℓ D), (P.seed c).Identifies (d * b) q := ⟨a, ha⟩
  rw [Seed.tile, dite_eq_left he, he.choose_spec.unique ha]
  have rows (i : Fin (P.grid.stations c).card) :
      (P.seed c).drawRow (B := B) name (probes ℓ D) i.val ((p c).pos (.inl (u.old i))) (u.level (u.old i)) =
      P.initialCopy p (P.maxPackets sc) (name ∘ P.stationRank) c i := P.row_eq sc hK H name c i
  have ports (i : Fin (P.grid.ports c).card) :
      (seamName color (((P.seed c).ordered (d * b)).getD i.val 0), (p c).pos (.inl (u.edge i)), u.level (u.edge i)) =
      (seamName color (P.grid.seamRank (P.grid.seam c i)), (p c).pos (.inl (u.edge i)), P.grid.energy (d * b) (P.grid.seam c i)) := by
    rw [P.ordered_seams H sc.Rpos, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
    change (_, _, (d * b) * (8 * (P.grid.mark c (Fin.natAdd _ i)).card ^ 2)) = _
    rw [Grid.mark_seam]
    rfl
  dsimp only [Seed.draw, initialTile, Record.body, originRecord]
  congr 2
  · change P.initialAux p stamp shape c none :: (List.ofFn (fun i => P.initialAux p stamp shape c (some i)) ++
      List.ofFn (fun i : Fin (P.grid.stations c).card => (P.seed c).drawRow name (probes ℓ D) i.val
        ((p c).pos (.inl (u.old i))) (u.level (u.old i)))) = _
    rw [funext rows]
  · change List.ofFn (fun i : Fin (P.grid.ports c).card =>
      (seamName color (((P.seed c).ordered (d * b)).getD i.val 0), (p c).pos (.inl (u.edge i)), u.level (u.edge i))) =
      (List.ofFn (fun i => (P.grid.seam c i, (p c).pos (.inl (u.edge i))))).map _
    rw [funext ports, List.map_ofFn]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Assembly Coloring Sphere
open scoped Classical

variable {F : Type} [Field F] {m d k e : ℕ}

def localView (p : Assembly.Pattern F d k e) (near : B d → Assembly.Pattern F d k e) (tone : B d → ℕ)
    (mobile : B k → Bool) (j : B k) : StationView F :=
  ⟨p.orderedTable j, mobile j, Scheme.Presentation.route p j near (fun i j => Nat.pair (tone i) j.val)⟩

def localSeed (p : Assembly.Pattern F d k e) (color : ℕ) (near : B d → Assembly.Pattern F d k e) (tone : B d → ℕ)
    (mobile : B k → Bool) : Seed F :=
  arrange color ((univ.filter fun j => Nonempty (p.Pin j)).image fun j =>
    (j.val, localView p near tone mobile j))

variable {x y : Wire} {h D T r g : ℕ} {W : ℝ} (P : Input F x y h D T r g W)
    {S : Scheme F} {s : S.format.obj} (p : S.Presentation s P.diagram)

structure Placed (addr : P.Occupied ↪ B S.m × B S.h) (tone : B S.m → ℕ)
    (mobile : S.Vtx → Bool) : Prop where
  standard : p.Canonical
  location : ∀ v, ((p.vertex v).1, (p.vertex v).2.1) = addr (P.grid.cell v)
  color : ∀ c, P.hostRank c.val.1 = tone (addr c).1
  name : ∀ v, P.stationRank v = (p.vertex v).2.2.val
  flag : ∀ v, decide (P.mobile v) = mobile (p.vertex v)

theorem occupied_slot (v : S.Vtx) : Nonempty (S.LocalPin s v) ↔ v ∈ Set.range p.vertex := by
  constructor
  · rintro ⟨x⟩
    exact p.cover (S.port s v x)
  · rintro ⟨i, rfl⟩
    let l := P.diagram.table i
    let j := (Transcript.positions (.pair l.1 l.2.1)).symm ⟨0, P.positive i⟩
    exact ⟨p.pin i j⟩

variable {P p} {addr : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ}
  {mobile : S.Vtx → Bool} (H : P.Placed p addr tone mobile)
include H

theorem Placed.inspect (v : P.diagram.V) :
    let i := p.vertex v
    P.inspect v = localView (S.pattern s i) (fun j => S.pattern s ((s i.1).1 j, i.2.1, i.2.2))
      (fun j => tone ((s i.1).1 j)) (fun j => mobile (i.1, i.2.1, j)) i.2.2 := by
  intro i
  let f (j : S.Vtx) := Nat.pair (tone j.1) j.2.2.val
  have key : P.nodeRank = f ∘ p.vertex := by
    funext v
    unfold nodeRank
    have := H.color (P.grid.cell v)
    rw [← H.location] at this
    change P.hostRank (P.place v).1 = tone (p.vertex v).1 at this
    rw [this, H.name]; rfl
  unfold Input.inspect localView
  rw [key, (H.standard v).2 f, H.flag]
  congr 1
  exact (H.standard v).1

theorem Placed.seed_eq (hr : P.LocalRanks) (c : P.Occupied) :
    let i := addr c
    P.seed c = localSeed (S.decode ((s i.1).2 i.2)) (tone i.1)
      (fun j => S.decode ((s ((s i.1).1 j)).2 i.2)) (fun j => tone ((s i.1).1 j))
      (fun j => mobile (i.1, i.2, j)) := by
  intro i
  let A := S.decode ((s i.1).2 i.2)
  let row := localView A (fun j => S.decode ((s ((s i.1).1 j)).2 i.2))
    (fun j => tone ((s i.1).1 j)) (fun j => mobile (i.1, i.2, j))
  have e (v : P.diagram.V) (k : B S.k) (h : p.vertex v = (i.1, i.2, k)) :
      P.entry v = (k.val, row k) := by
    rw [entry, H.name, H.inspect, h]
    rfl
  have eq : (P.grid.stations c).image P.entry =
      (univ.filter fun j => Nonempty (A.Pin j)).image (fun k => (k.val, row k)) := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : P.grid.cell v = c := by simpa [Grid.stations] using hv
      let k := (p.vertex v).2.2
      have he : p.vertex v = (i.1, i.2, k) := by
        have := H.location v
        rw [hv'] at this
        change ((p.vertex v).1, (p.vertex v).2.1) = (i.1, i.2) at this
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj this
        exact Prod.ext h₁ (Prod.ext h₂ rfl)
      exact ⟨k, (P.occupied_slot p _).mpr ⟨v, he⟩, (e v k he).symm⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨v, hv⟩ := (P.occupied_slot p (i.1, i.2, k)).mp hk
      have he : P.grid.cell v = c := by
        apply addr.injective
        rw [← H.location v, hv]
      exact ⟨v, by simp [Grid.stations, he], e v k hv⟩
  rw [P.seed_arrange hr, H.color, eq]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {s : S.format.obj} {G : Diagram F x y}
  (p : S.Presentation s G) (h : p.Directed)

theorem ordered_source : (p.ordered h).source = G.source := rfl
theorem ordered_target : (p.ordered h).target = G.target := rfl
theorem ordered_portEnd : Packing.portEnd (p.ordered h) = Packing.portEnd G := rfl

theorem ordered_arity : (p.ordered h).arity = G.arity := by
  funext v
  have e := Fintype.card_congr ((p.stationPin v).trans (p.pin v).symm)
  simp only [Transcript.Ports, Fintype.card_sum, card_slots] at e
  exact e

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Assembly Coloring Sphere
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {s : S.format.obj}
  {x y : Wire} {h D T r g : ℕ} {W : ℝ} (P : Input F x y h D T r g W)
  (p : S.Presentation s P.diagram) (direct : p.Directed) (host : P.V → ℕ)

def normalize : Input F x y h D T r g W where
  V := P.V
  diagram := p.ordered direct
  place := P.place
  adj := P.adj
  sym := P.sym
  degree := P.degree
  edge := P.edge
  loopless := P.loopless
  positive := by rw [p.ordered_arity direct]; exact P.positive
  width := P.width
  mobile := P.mobile
  ext := P.ext
  occupied := P.occupied
  immobile := P.immobile
  count := P.count
  mass := by rw [p.ordered_arity direct]; exact P.mass
  squares := by rw [p.ordered_arity direct]; exact P.squares
  ranks := some (fun v => (p.vertex v).2.2.val, host)

theorem normalize_eval : (P.normalize p direct host).diagram.eval = P.diagram.eval :=
  funext fun x => funext fun y => p.ordered_eval direct x y

theorem normalize_order : (P.normalize p direct host).diagram.PortOrder (2 ^ (S.e + 1)) :=
  p.ordered_order direct

theorem normalize_placed (addr : P.Occupied ↪ B S.m × B S.h) (tone : B S.m → ℕ)
    (mobile : S.Vtx → Bool)
    (loc : ∀ v, ((p.vertex v).1, (p.vertex v).2.1) = addr (P.grid.cell v))
    (color : ∀ c, host c.val.1 = tone (addr c).1)
    (mob : ∀ v, decide (P.mobile v) = mobile (p.vertex v)) :
    (P.normalize p direct host).Placed (p.toOrdered direct) addr tone mobile :=
  ⟨p.canonical_ordered direct, loc, color, fun _ => rfl, mob⟩

variable {P p}
theorem Placed.ranks {addr : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ}
    {mobile : S.Vtx → Bool} (hp : P.Placed p addr tone mobile)
    (supplied : P.ranks.isSome) (inj : ∀ u, Set.InjOn P.hostRank (insert u (P.adj u) : Finset P.V)) :
    P.LocalRanks := by
  refine ⟨supplied, ?_, inj⟩
  intro u v h₁ h₂
  have cell : P.grid.cell u = P.grid.cell v := Subtype.ext h₁
  have eq := (hp.location u).trans ((congrArg addr cell).trans (hp.location v).symm)
  obtain ⟨ha, hb⟩ := Prod.mk.inj eq
  rw [hp.name, hp.name] at h₂
  exact p.vertex.injective (Prod.ext ha (Prod.ext hb (Fin.ext h₂)))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Assembly Coloring Sphere.Surface.Local
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W) (S : Scheme F) (s : S.format.obj)

structure HostChart where
  host : P.V ↪ B S.m
  block : Packing.Cell h ↪ B S.h
  adjacent : ∀ i j, j ∈ P.adj i → i ≠ j → ∃ k, (s (host i)).1 k = host j
  reciprocal : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) s

namespace HostChart
variable {P S s} (A : P.HostChart S s)

def coord : P.Occupied ↪ B S.m × B S.h :=
  ⟨fun c => (A.host c.val.1, A.block c.val.2), fun _ _ e =>
    Subtype.ext (Prod.ext (A.host.injective (congrArg Prod.fst e)) (A.block.injective (congrArg Prod.snd e)))⟩

def graph (_ : P.HostChart S s) (v : B S.m) := (s v).1

theorem sym : ∀ i j, A.graph i j ≠ i → ∃ k, A.graph (A.graph i j) k = i :=
  fun i j h => (A.reciprocal i j h).exists

def atlas (hr : 0 < r) : Atlas P.Occupied P.grid.Seam S.m S.d S.h where
  coord := A.coord
  graph := A.graph
  reciprocal := A.sym
  src j := j.val.1
  dst j := j.val.2
  links := Subtype.val_injective
  adjacent j := by
    obtain ⟨n, hn, hm⟩ := j.property.2
    have ne := j.property.1
    rw [← hn, ← hm] at ne ⊢
    obtain ⟨eq, hadj⟩ := P.contact hr n
    have dif : (P.place (P.grid.src n)).1 ≠ (P.place (P.grid.dst n)).1 :=
      fun he => ne (Subtype.ext (Prod.ext he eq.symm))
    exact ⟨congrArg A.block eq.symm, A.adjacent _ _ (hadj.resolve_left dif.symm) dif⟩

def tone (R : ℕ) := Neighborhood.tone A.graph R

def palette (hr : 0 < r) (R : ℕ) : Palette (A.atlas hr) R (Neighborhood.paletteSize S.d R) :=
  ⟨A.tone R, Neighborhood.tone_separates _ R A.sym⟩

def rank (R : ℕ) (v : P.V) := (A.tone R (A.host v)).val

theorem distinguishes (R : ℕ) (hR : 2 ≤ R) (v : P.V) :
    Set.InjOn (A.rank R) (insert v (P.adj v) : Finset P.V) := by
  have one (w : P.V) (h : w ∈ insert v (P.adj v)) : Neighborhood.Reach A.graph 1 (A.host v) (A.host w) := by
    by_cases e : w = v
    · subst w; exact .refl ..
    exact ⟨_, .inr (A.adjacent _ _ ((mem_insert.mp h).resolve_left e) (Ne.symm e)), rfl⟩
  intro i hi j hj he
  have two := ((one i hi).symm A.sym).join (one j hj)
  have e := two.join (Neighborhood.Reach.refl A.graph (R - 2) (A.host j))
  rw [show 1 + 1 + (R - 2) = R by omega] at e
  exact A.host.injective (Neighborhood.tone_separates _ _ A.sym _ _ e (Fin.ext he))

variable [Field F] (p : S.Presentation s P.diagram) (dir : p.Directed) (R : ℕ)

def normalized := P.normalize p dir (A.rank R)

def next : (A.normalized p dir R).HostChart S s :=
  ⟨A.host, A.block, A.adjacent, A.reciprocal⟩

theorem normalized_placed (mobile : S.Vtx → Bool)
    (loc : ∀ v, ((p.vertex v).1, (p.vertex v).2.1) = A.coord (P.grid.cell v))
    (mob : ∀ v, decide (P.mobile v) = mobile (p.vertex v)) :
    (A.normalized p dir R).Placed (p.toOrdered dir) (A.next p dir R).coord (fun i => (A.tone R i).val) mobile :=
  P.normalize_placed p dir (A.rank R) A.coord _ mobile loc (fun _ => rfl) mob

theorem normalized_ranks (hR : 2 ≤ R) (mobile : S.Vtx → Bool)
    (loc : ∀ v, ((p.vertex v).1, (p.vertex v).2.1) = A.coord (P.grid.cell v))
    (mob : ∀ v, decide (P.mobile v) = mobile (p.vertex v)) : (A.normalized p dir R).LocalRanks :=
  (A.normalized_placed p dir R mobile loc mob).ranks rfl (A.distinguishes R hR)

end HostChart
end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Finset Sphere Surface Surface.Local Assembly Coloring Routing.Private SphereScale
open scoped Classical

variable {F K : Type}

abbrev design (S : Scheme F) (g ℓ D b d p l : ℕ) : Surface.Local.Design :=
  let U := D ^ 5
  let M := room ℓ D g
  let R := Neighborhood.paletteSize S.d (2 * U + 2)
  let Q := Neighborhood.paletteSize S.d (horizon U (R * M) 0)
  ⟨d * b, d, S.m, S.d, S.h, U, R, Q, M, 2 * g, SphereScale.energy ℓ D (d * b), depth ℓ D g (p ^ l) (d * b), p, l⟩

abbrev finiteName (j : ℕ) (v : ℕ) : B j := Fin.ofNat _ v

variable [Field F] [Field K] [Algebra K F] {x y : Wire} {h g ℓ D T b d p l : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) {S : Scheme F} {z : S.format.obj}
  (A : P.HostChart S z) (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
  (s : P.Occupied → Shape (probes ℓ D) b d)

def scheduling := A.palette sc.Rpos (2 * ((design S g ℓ D b d p l)).U + 2)
def aliases := A.palette sc.Rpos (horizon ((design S g ℓ D b d p l)).U ((design S g ℓ D b d p l)).waves 0)

def bootMark (v : P.Occupied) : Stamp ((design S g ℓ D b d p l)).Q ((design S g ℓ D b d p l)).waves ((design S g ℓ D b d p l)).U :=
  ((P.aliases A sc).mark v, none)

def bootRecord := P.originRecord (P.kit sc hK) (P.maxPackets sc) (finiteName S.k ∘ P.stationRank)
  (P.bootMark A sc) s

def localWorld : Scenario F (B S.k) (B S.ℓ) (design S g ℓ D b d p l) x y where
  V := P.Occupied
  E := P.grid.Seam
  T := P.diagram.V
  X := P.Parameters (P.kit sc hK)
  J := P.Occupied
  L := P.grid.Seam
  atlas := A.atlas sc.Rpos
  π := P.scheduling A sc
  c := P.aliases A sc
  ref := P.reference (P.kit sc hK) (finiteName S.k ∘ P.stationRank)
  origin := P.plant (P.kit sc hK) s
  pos := (P.bootRecord A sc hK s).positions
  size v := ((P.kit sc hK) v).program.labels
  header j := (z j.1).2 j.2
  controls := ⟨_, _, P.plant_controls (P.kit sc hK) s⟩
  room _ reach := P.moved_room (P.kit sc hK) s sc reach
  close a b :=
    { toFun := fun f => ∑ k, f ((a, b), k)
      map_add' := by intros; simp [sum_add_distrib]
      map_smul' := by intros; simp [mul_sum] }

def start : (P.localWorld A sc hK s).At 0 := by
  have : NeZero ((design S g ℓ D b d p l)).Q := ⟨by unfold design Neighborhood.paletteSize; positivity⟩
  have mat := P.matches_origin (P.kit sc hK) (P.maxPackets sc) (finiteName S.k ∘ P.stationRank)
    (P.bootMark A sc) s (startName (P.aliases A sc)) (fun _ => rfl)
  refine Frame.initial (P.scheduling A sc) (P.aliases A sc) mat (fun _ => rfl)
    ?_ (P.plant_layout (P.kit sc hK) s sc.Rpos) (P.plant_valid (P.kit sc hK) s _) (P.plant_clock (P.kit sc hK) s)
  intro v
  exact ((P.moved_room (P.kit sc hK) s sc (U := D ^ 5) .refl).length v)

theorem start_sum (a : Val x) (b : Val y) :
    P.diagram.eval a b = ∑ s, (P.localWorld A sc hK s).eval (P.start A sc hK s) a b :=
  (P.eval_plant (P.kit sc hK) a b).symm

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Surface Surface.Local Assembly Coloring Routing.Private SphereScale
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h g ℓ D T b d p l : ℕ} {W : ℝ}

def live (S : Scheme F) (own : B S.ℓ) : Prop := ∃ j, Nonempty ((S.decode own).Pin j)

theorem Placed.live_iff {r : ℕ} {P : Input F x y h D T r g W}
    {S : Scheme F} {z : S.format.obj} {t : S.Presentation z P.diagram}
    {addr : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ} {mobile : S.Vtx → Bool}
    (H : P.Placed t addr tone mobile) (w : B S.m × B S.h) :
    live S ((z w.1).2 w.2) ↔ w ∈ Set.range addr := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨v, hv⟩ := (P.occupied_slot t (w.1, w.2, j)).mp hj
    exact ⟨P.grid.cell v, by rw [← H.location v, hv]⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨v, _, hv⟩ := mem_image.mp c.property
    have he : P.grid.cell v = c := Subtype.ext hv
    rw [← he, ← H.location v]
    exact ⟨(t.vertex v).2.2, (P.occupied_slot t _).mpr ⟨v, rfl⟩⟩

variable (S : Scheme F)

def viewStart (hK : Ready K ℓ D g (p ^ l) b d) (own : B S.ℓ)
    (tone : Fin ((design S g ℓ D b d p l)).R) (keyTone : Fin ((design S g ℓ D b d p l)).Q) (near : B S.d → B S.ℓ)
    (colors : B S.d → Fin ((design S g ℓ D b d p l)).R) (mobile : B S.k → Bool)
    (shape : Shape (probes ℓ D) b d) : B S.ℓ × ((design S g ℓ D b d p l)).row F (B S.k) :=
  let v := localSeed (S.decode own) tone.val (fun j => S.decode (near j))
    (fun j => (colors j).val) mobile
  let stamp : Stamp ((design S g ℓ D b d p l)).Q ((design S g ℓ D b d p l)).waves ((design S g ℓ D b d p l)).U := (keyTone, none)
  let tile := v.tile hK (finiteName S.k) (finiteName ((S.d + 1) * (2 * (Surface.Local.Design.U (design S g ℓ D b d p l)) + 2) + 1)) stamp shape
  (own, some (tone, keyTone, (fun i : Fin ((design S g ℓ D b d p l)).M => (tile.rows[i.val]?.map Entry.pos).getD 0), tile))

variable {S} (P : Input F x y h D T (d * b) g W) {z : S.format.obj}
  (A : P.HostChart S z) (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
  (s : P.Occupied → Shape (probes ℓ D) b d)

theorem start_away (w : B S.m × B S.h) (hw : w ∉ Set.range A.coord) :
    ((P.localWorld A sc hK s)).stored (P.start A sc hK s) w = ((z w.1).2 w.2, none) := by
  unfold Scenario.stored
  rw [Palette.records_away _ _ _ _ _ hw]
  rfl

variable {t : S.Presentation z P.diagram} {mobile : S.Vtx → Bool}
  (H : P.Placed t A.coord (fun i => (A.tone (2 * D ^ 5 + 2) i).val) mobile)
include H

private theorem edge_start :
    seamName (finiteName ((S.d + 1) * (2 * (Surface.Local.Design.U (design S g ℓ D b d p l)) + 2) + 1)) ∘ P.grid.seamRank = (P.scheduling A sc).edge := by
  have h (v : P.Occupied) : (finiteName ((S.d + 1) * (2 * (Surface.Local.Design.U (design S g ℓ D b d p l)) + 2) + 1)) (P.grid.cellRank v) = (P.scheduling A sc).mark v := by
    change (finiteName ((S.d + 1) * (2 * (Surface.Local.Design.U (design S g ℓ D b d p l)) + 2) + 1)) (P.hostRank v.val.1) = (A.tone (2 * (Surface.Local.Design.U (design S g ℓ D b d p l)) + 2)) (A.coord v).1
    rw [H.color]
    exact Fin.ext (Nat.mod_eq_of_lt ((A.tone (2 * (Surface.Local.Design.U (design S g ℓ D b d p l)) + 2)) (A.coord v).1).isLt)
  funext j
  simp only [Function.comp_apply, Grid.seamRank, seamName, Nat.unpair_pair, h]
  rfl

theorem start_at (hr : P.LocalRanks) (c : P.Occupied) :
    let i := A.coord c
    ((P.localWorld A sc hK s)).stored (P.start A sc hK s) i = viewStart S hK ((z i.1).2 i.2)
      ((A.tone (2 * (Surface.Local.Design.U (design S g ℓ D b d p l)) + 2)) i.1) ((A.tone (horizon (Surface.Local.Design.U (design S g ℓ D b d p l)) (Surface.Local.Design.waves (design S g ℓ D b d p l)) 0)) i.1) (fun j => (z ((z i.1).1 j)).2 i.2)
      (fun j => (A.tone (2 * (Surface.Local.Design.U (design S g ℓ D b d p l)) + 2)) ((z i.1).1 j)) (fun j => mobile (i.1, i.2, j)) (s c) := by
  intro i
  have info : ((P.start A sc hK s)).info ((P.localWorld A sc hK s)).size c = {(P.bootMark A sc c, .inl ((P.kit sc hK c).program.labels))} := by
    unfold Frame.info catalog
    rw [show ((P.start A sc hK s)).stage.footprint c = {.inl c} from rfl, image_singleton]
    rfl
  have tile := P.initial_tile sc hK hr (finiteName S.k) (finiteName ((S.d + 1) * (2 * (Surface.Local.Design.U (design S g ℓ D b d p l)) + 2) + 1)) (P.bootMark A sc) s c
  rw [H.seed_eq hr c, initialTile, P.edge_start A sc H] at tile
  unfold Scenario.stored
  erw [((P.localWorld A sc hK s)).π.records_at ((P.localWorld A sc hK s)).c ((P.localWorld A sc hK s)).pos ((P.start A sc hK s)).record (((P.start A sc hK s)).info ((P.localWorld A sc hK s)).size) c]
  unfold Record.tile
  rw [info]
  dsimp only [viewStart]
  erw [tile]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Coloring Assembly Sphere
open scoped Classical

namespace Assembly.Scheme
variable {F : Type} (S : Scheme F)

def extWidth (own : B S.ℓ) (slot : Option (B S.k)) (b : Bool) :=
  slot.elim 0 fun j => Fintype.card {i : (S.decode own).Pin j //
    (S.decode own).peer j i.1 = none ∧ (S.decode own).direction j i.1 = b}

private abbrev Outside (r : S.format.obj) (v : S.Vtx) (b : Bool) :=
  {w : S.exposed r // w.val.1.1 = v ∧ S.direction r w.val.1 = b}

private theorem extWidth_eq (r : S.format.obj) (v : S.Vtx) (b : Bool) :
    S.extWidth ((r v.1).2 v.2.1) (some v.2.2) b = Fintype.card (S.Outside r v b) := by
  let Y := {i : S.LocalPin r v // (S.pattern r v).peer v.2.2 i.1 = none ∧
      (S.pattern r v).direction v.2.2 i.1 = b}
  let f (i : Y) : S.Outside r v b :=
    ⟨⟨S.port r v i.val, by simp [port, peer, i.property.1]⟩, rfl, i.property.2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      have h₁ : i.val.1 = j.val.1 := congrArg (fun w : S.Outside r v b => w.val.val.1.2) he
      have h₂ : i.val.2.val = j.val.2.val := congrArg (fun w : S.Outside r v b => w.val.val.2.val) he
      exact Subtype.ext (Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg _ h₁)).mpr h₂))
    · rintro ⟨⟨⟨⟨u, i⟩, j⟩, he⟩, hv, hd⟩
      change u = v at hv
      subst u
      have hp : (S.pattern r v).peer v.2.2 i = none := by simpa [peer] using he
      exact ⟨⟨⟨i, j⟩, hp, hd⟩, rfl⟩
  exact Fintype.card_congr (Equiv.ofBijective f bij)

namespace Presentation
variable {S} [Field F] {x y : Wire} {G : Diagram F x y} {r : S.format.obj}
  (p : S.Presentation r G) (hd : p.Directed)
include hd

private theorem side_length {α : Type} (v : G.V) (b : Bool) (lift : α → slots x ⊕ slots y)
    (l : List α) (hi : Function.Injective lift) (side : ∀ a, (lift a).isRight = b)
    (onto : ∀ j, j.isRight = b → ∃ a, lift a = j)
    (hn : l.Nodup) (hm : ∀ a, a ∈ l ↔ Packing.portEnd G (lift a) = v) :
    l.length = Fintype.card (S.Outside r (p.vertex v) b) := by
  have dir (i : slots x ⊕ slots y) : S.direction r (p.boundary i).val.1 = i.isRight := by
    cases i <;> exact hd _
  let f (i : Fin l.length) : S.Outside r (p.vertex v) b :=
    ⟨p.boundary (lift (l.get i)), by rw [Sphere.Payload.owner, (hm _).mp (l.get_mem i)], (dir _).trans (side _)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      have eq : l.get i = l.get j := hi (p.boundary.injective (congrArg Subtype.val he))
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact ((List.pairwise_iff_get.mp hn) i j lt eq).elim
      · rfl
      · exact ((List.pairwise_iff_get.mp hn) j i gt eq.symm).elim
    · rintro ⟨w, hv, hb⟩
      obtain ⟨j, rfl⟩ := p.boundary.surjective w
      obtain ⟨a, rfl⟩ := onto j ((dir j).symm.trans hb)
      rw [Sphere.Payload.owner] at hv
      obtain ⟨i, rfl⟩ := List.get_of_mem ((hm a).mpr (p.vertex.injective hv))
      exact ⟨i, rfl⟩
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr (Equiv.ofBijective f bij))

theorem exterior_width (v : G.V) (b : Bool) :
    cond b (G.extRight v).length (G.extLeft v).length =
      S.extWidth ((r (p.vertex v).1).2 (p.vertex v).2.1) (some (p.vertex v).2.2) b := by
  rw [S.extWidth_eq]
  cases b
  · exact p.side_length hd v false Sum.inl _ Sum.inl_injective (fun _ => rfl)
      (by rintro (a|b) <;> simp) (G.extLeft_nodup v) (G.mem_extLeft v)
  · exact p.side_length hd v true Sum.inr _ Sum.inr_injective (fun _ => rfl)
      (by rintro (a|b) <;> simp) (G.extRight_nodup v) (G.mem_extRight v)

end Presentation
end Assembly.Scheme

namespace Rounds.Input
open Surface Routing.Private
open Sphere.Layout (Place item)

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (s : P.Occupied → Shape (SphereScale.probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)
  {S : Scheme F} {r : S.format.obj} {portal : S.Presentation r P.diagram}
  {loc : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ} {mobile : S.Vtx → Bool}
  (placed : P.Placed portal loc tone mobile)
include placed

theorem keeps (e : slots x ⊕ slots y) :
    let v := Packing.portEnd P.diagram e
    ∃ i : Place z.scene.cell, loc i.1 = ((portal.vertex v).1, (portal.vertex v).2.1) ∧
      (P.inputPorts p s hz).ports i = P.diagram.extLeft v ∧
      (P.outputPorts p s hz).ports i = P.diagram.extRight v := by
  intro v
  let i := P.draw p s hz e
  have name : (item z.scene.cell i).label.name = some v := P.draw_name p s hz e
  have pos : P.grid.cell v = i.1 := (P.reached_name p s hz (List.get_mem _ i.2) name).2
  refine ⟨i, by rw [← pos, placed.location], ?_⟩
  change (item z.scene.cell i).label.name.elim [] P.diagram.extLeft = _ ∧
    (item z.scene.cell i).label.name.elim [] P.diagram.extRight = _
  simp only [name, Option.elim_some, and_self]

theorem portsWidth (hd : portal.Directed) (i : Place z.scene.cell) (bit : Bool) :
    cond bit ((P.outputPorts p s hz).ports i).length ((P.inputPorts p s hz).ports i).length =
      S.extWidth ((r (loc i.1).1).2 (loc i.1).2)
        ((item z.scene.cell i).label.name.map (finiteName S.k ∘ P.stationRank)) bit := by
  let n := (item z.scene.cell i).label.name
  change cond bit (n.elim [] P.diagram.extRight).length (n.elim [] P.diagram.extLeft).length =
    S.extWidth _ (n.map _) bit
  cases he : n with
  | none => cases bit <;> rfl
  | some v =>
    have pos : P.grid.cell v = i.1 := (P.reached_name p s hz (List.get_mem _ i.2) he).2
    have name : finiteName S.k (P.stationRank v) = (portal.vertex v).2.2 := by
      rw [placed.name]
      exact Fin.ext (Nat.mod_eq_of_lt (portal.vertex v).2.2.isLt)
    simp only [Option.elim_some, Option.map_some, Function.comp_apply, name, ← pos, ← placed.location]
    exact portal.exterior_width hd v bit

end Rounds.Input
end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {h g ℓ D T b d p l j : ℕ} {W : ℝ} (S : Scheme F)

abbrev panelKeys (a : Surface.Local.Design) := Stamp a.Q a.waves a.U

def panelFaces (menu : ((design S g ℓ D b d p l)).Menu F (B S.k) (B S.ℓ) j) (i : B j) :
    Option (Print.Face F (d * b) d ((design S g ℓ D b d p l)).R (panelKeys (design S g ℓ D b d p l)) (B S.k)) :=
  (menu i).2.map fun v => ⟨S.extWidth (menu i).1, v.1, v.2.2.2⟩

def printMenu (menu : ((design S g ℓ D b d p l)).Menu F (B S.k) (B S.ℓ) j) {M r t : ℕ}
    (ha : d * b = M * r) (hb : d = M * t) (i : B j) :
    Option (Print.Face F (M * r) (M * t) ((design S g ℓ D b d p l)).R (panelKeys (design S g ℓ D b d p l)) (B S.k)) :=
  cast (congrArg₂ (fun v w => Option (Print.Face F v w ((design S g ℓ D b d p l)).R (panelKeys (design S g ℓ D b d p l)) (B S.k))) ha hb)
    (panelFaces S menu i)

variable {S} (P : Input F x y h D T (d * b) g W)
    {z : S.format.obj} (A : P.HostChart S z)
    (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
    (s : P.Occupied → Shape (probes ℓ D) b d)

abbrev finalSource (f : ((P.localWorld A sc hK s)).At ((design S g ℓ D b d p l)).waves) := P.shared (P.kit sc hK) s f.reach sc.Rpos

theorem panelBounds (f : ((P.localWorld A sc hK s)).At ((design S g ℓ D b d p l)).waves) :
    P.FinalBounds (P.finalSource A sc hK s f) ℓ (p ^ l) :=
  P.final_bounds (P.kit sc hK) sc s f.stage f.reach f.stopped

def panelExt (i : P.Occupied) := S.extWidth ((z (A.coord i).1).2 (A.coord i).2)

def panelIndex (v : P.Occupied) : (P.selectors (P.kit sc hK)).state v ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

def panelFace (f : ((P.localWorld A sc hK s)).At ((design S g ℓ D b d p l)).waves) (i : ((P.localWorld A sc hK s)).V) :
    Print.Face F (d * b) d ((design S g ℓ D b d p l)).R (panelKeys (design S g ℓ D b d p l)) (B S.k) :=
  ⟨P.panelExt A i, ((P.localWorld A sc hK s)).π.mark i, f.record.tile ((P.localWorld A sc hK s)).π.edge (f.info ((P.localWorld A sc hK s)).size) i⟩

theorem panel_read {menu : ((design S g ℓ D b d p l)).Menu F (B S.k) (B S.ℓ) j}
    (f : ((P.localWorld A sc hK s)).Code ((design S g ℓ D b d p l)).waves menu) (i : B S.m × B S.h) :
    panelFaces S menu ((f.tape i.1).2 i.2) = ((P.localWorld A sc hK s)).atlas.fill (P.panelFace A sc hK s f.frame) i := by
  unfold panelFaces
  rw [f.read]
  unfold Scenario.stored
  by_cases hi : i ∈ Set.range ((P.localWorld A sc hK s)).atlas.coord
  · obtain ⟨v, rfl⟩ := hi
    erw [Palette.records_at, Atlas.fill_at]
    rfl
  · erw [Palette.records_away _ _ _ _ _ hi, Atlas.fill_away _ _ hi]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Finset
open scoped Classical

inductive BitFormula (X : Type)
  | const (v : Bool)
  | pin (i : X)
  | not (a : BitFormula X)
  | and (a b : BitFormula X)
  | or (a b : BitFormula X)

variable {X S : Type}

def BitFormula.eval : BitFormula X → (X → Bool) → Bool
  | .const b, _ => b
  | .pin i, x => x i
  | .not a, x => !(a.eval x)
  | .and a b, x => a.eval x && b.eval x
  | .or a b, x => a.eval x || b.eval x

def BitFormula.cost : BitFormula X → ℕ
  | .const _ | .pin _ => 1
  | .not a => a.cost + 1
  | .and a b | .or a b => a.cost + b.cost + 1

private theorem pattern (x : X → Bool) (t : Finset X) : ∃ a : BitFormula X,
    (∀ y, a.eval y = true ↔ ∀ i ∈ t, y i = x i) ∧ a.cost ≤ 3 * t.card + 1 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨.const true, by simp [BitFormula.eval], by simp [BitFormula.cost]⟩
  | @insert i t hi ih =>
    obtain ⟨a, ha, hc⟩ := ih
    let b : BitFormula X := if x i then .pin i else .not (.pin i)
    have hb (y : X → Bool) : b.eval y = true ↔ y i = x i := by
      cases h : x i <;> simp [b, h, BitFormula.eval]
    have hk : b.cost ≤ 2 := by unfold b; split <;> simp [BitFormula.cost]
    refine ⟨.and b a, ?_, ?_⟩
    · simp [BitFormula.eval, ha, hb]
    · rw [BitFormula.cost, card_insert_of_notMem hi]
      omega

variable [Fintype X]

theorem finite_formula [Fintype S] (emb : S ↪ (X → Bool)) (f : S → Bool) :
    ∃ a : BitFormula X, (∀ s, a.eval (emb s) = f s) ∧
      a.cost ≤ (3 * Fintype.card X + 2) * Fintype.card S + 1 := by
  have go (t : Finset S) : ∃ a : BitFormula X, (∀ s, a.eval (emb s) = true ↔ s ∈ t) ∧
      a.cost ≤ (3 * Fintype.card X + 2) * t.card + 1 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨.const false, by simp [BitFormula.eval], by simp [BitFormula.cost]⟩
    | @insert i t hi ih =>
      obtain ⟨a, ha, hc⟩ := ih
      obtain ⟨b, hb, hk⟩ := pattern (emb i) univ
      refine ⟨.or b a, ?_, ?_⟩
      · simp [BitFormula.eval, ha, hb, ← funext_iff, emb.injective.eq_iff]
      · rw [card_univ] at hk
        rw [BitFormula.cost, card_insert_of_notMem hi, Nat.mul_succ]
        omega
  let t : Finset S := {s | f s = true}
  obtain ⟨a, ha, hc⟩ := go t
  refine ⟨a, fun s => ?_, hc.trans (by gcongr; exact card_le_univ _)⟩
  exact Bool.eq_iff_iff.mpr (by simpa [t] using ha s)

theorem bool_formula (f : (X → Bool) → Bool) : ∃ a : BitFormula X,
    a.eval = f ∧ a.cost ≤ (3 * Fintype.card X + 2) * 2 ^ Fintype.card X + 1 := by
  obtain ⟨a, ha, hc⟩ := finite_formula (Function.Embedding.refl _) f
  exact ⟨a, funext ha, by simpa using hc⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Assembly Coloring Finset
open scoped Classical

structure Outline (d e k : ℕ) where
  live : Bool
  peer : B e → Option (B d × B 0 × B e)
  direction : B e → Bool
  name : Option (B k)
  deriving Fintype

abbrev Blueprint (w d e k : ℕ) := B w → Outline d e k

variable {F : Type} {d e k w : ℕ}

namespace Outline
variable (a : Outline d e k) (u : ℕ) (outer : Bool ↪ B e) (size : Option (B k) → Bool → ℕ)

def empty : Outline d e k := ⟨false, fun _ => none, fun _ => false, none⟩

def links := #{i : B e | (a.peer i).isSome}

def toll := if a.live then 1 + a.links else 0

def width (i : B e) :=
  if (a.peer i).isSome then u else
    if i = outer false then size a.name false else if i = outer true then size a.name true else 0

structure Matches (x : Assembly.Pattern F d 0 e) : Prop where
  peer : a.peer = x.peer 0
  direction : a.direction = x.direction 0
  width : a.width u outer size = x.width 0

def read (live : Bool) (name : Option (B k)) (x : Assembly.Pattern F d 0 e) : Outline d e k :=
  ⟨live, x.peer 0, x.direction 0, name⟩

end Outline
namespace Blueprint
variable (a : Blueprint w d e k) (fixed : B w → Bool)

def count := #{i | (a i).live = true ∧ fixed i = true}
def square := ∑ i, if fixed i then (a i).toll ^ 2 else 0
def mobile := ∑ i, if fixed i then 0 else (a i).toll

end Blueprint
end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry.BitFormula
variable {X Y : Type}

def rename (a : BitFormula X) (f : X → Y) : BitFormula Y :=
  match a with
  | .const b => .const b
  | .pin i => .pin (f i)
  | .not b => .not (b.rename f)
  | .and b c => .and (b.rename f) (c.rename f)
  | .or b c => .or (b.rename f) (c.rename f)

@[simp] theorem eval_rename (a : BitFormula X) (f : X → Y) (v : Y → Bool) :
    (a.rename f).eval v = a.eval (v ∘ f) := by
  induction a <;> simp_all [rename, eval]

@[simp] theorem cost_rename (a : BitFormula X) (f : X → Y) :
    (a.rename f).cost = a.cost := by
  induction a <;> simp_all [rename, cost]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry.BitFormula
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
open scoped Classical

variable {F T E V X : Type} {r t : ℕ} [Fintype V]

abbrev collectorUnit (r : Role) (_ : ℕ) := r.collected 1

def energyCre (s : Stage F r t T V E X) (P H g : ℕ) (v : V) :=
  (s.ledger P H).cost g v

def timeCre (s : Stage F r t T V E X) (P H U : ℕ) (v : V) :=
  U * s.tally P collectorUnit v + s.tally P (fun c _ => c.clock) v +
    ∑ e ∈ s.edges v, (s.ledger P H).seam e / (2 * P * H)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
open Finset
open scoped Classical

variable {F T E V X : Type} {r t P H U g : ℕ} {s s' : Stage F r t T V E X}
  {src dst : E → V}

private theorem hits_mono [Field F] (h : s.Reach P g H U s') (e : E) :
    s.hits e ≤ s'.hits e := by
  induction h with
  | refl => rfl
  | tail _ a ih =>
    apply ih.trans
    cases a with
    | perm | expire | merge => rfl
    | cross v w j => by_cases he : e = j <;> simp [advance, he]

variable [Fintype V] [Fintype E]

private theorem endpoints (hl : s.Layout src dst g) (c : E → ℕ) :
    (∑ v, ∑ e ∈ s.edges v, c e) = 2 * ∑ e, c e := by
  calc
    _ = ∑ e, ∑ _ ∈ {src e, dst e}, c e := sum_comm' (by
      intro v e
      simp only [mem_univ, true_and, and_true, mem_insert, mem_singleton, edges, List.mem_toFinset]
      simpa only [eq_comm, ports] using hl.incident v e)
    _ = _ := by simp [hl.loopless, mul_sum]

theorem Reach.timeCre [Field F] (h : s.Reach P g H U s') (hP : 0 < P) (hH : 0 < H)
    (hl : s.Layout src dst g) : (∑ v, s'.timeCre P H U v) ≤ ∑ v, s.timeCre P H U v := by
  let M := 2 * P * H
  have hm : 0 < M := by unfold M; positivity
  let A := s.ledger P H
  let B := s'.ledger P H
  have edge (e : E) : B.seam e / M + B.hits e ≤ A.seam e / M + A.hits e := by
    rw [← Nat.add_mul_div_left _ _ hm, ← Nat.add_mul_div_left _ _ hm]
    exact Nat.div_le_div_right (h.budget.edge e)
  have seam := sum_le_sum (fun e (_ : e ∈ univ) => edge e)
  rw [sum_add_distrib, sum_add_distrib] at seam
  have hits : (∑ e, A.hits e) ≤ ∑ e, B.hits e := sum_le_sum fun e _ => hits_mono h e
  have time : U * s'.expired + B.clock + (∑ e, A.hits e) ≤
      U * s.expired + A.clock + ∑ e, B.hits e := h.budget.time
  have count := congrArg (U * ·) h.collectors
  rw [mul_add, mul_add] at count
  simp only [Stage.timeCre, sum_add_distrib, ← mul_sum, h.edges_eq, endpoints hl]
  change U * s'.collectors + B.clock + 2 * (∑ e, B.seam e / M) ≤
    U * s.collectors + A.clock + 2 * (∑ e, A.seam e / M)
  omega

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Finset
open scoped Classical

variable {F T V E X K N : Type} [Field F] [Fintype V] [Fintype E] {r t P g H U M D n : ℕ}
  {key : V → X → ℕ} {src dst : E → V}

def Command.affected (c : (Command F r t T V E X K N P g H U M D key)) (src dst : E → V) (v : V) : Prop :=
  v ∈ Set.range c.ref.vertex ∨ ∃ e ∈ Set.range c.ref.edge, src e = v ∨ dst e = v

omit [Fintype E] in
private theorem off {s q : (Stage F r t T V E X)} {β γ : V ⊕ ℕ → K} {c : (Command F r t T V E X K N P g H U M D key)}
    {G : Record F r t c.vertices c.edges K N} {fresh : List (K × ℕ)}
    (h : Update P g H U c.ref β γ s q G fresh) (hL : s.Layout src dst g) {v : V}
    (hv : ¬ c.affected src dst v) :
    q.energyCre P H g v = s.energyCre P H g v ∧ q.timeCre P H U v = s.timeCre P H U v := by
  obtain ⟨π, _, _, hp⟩ := h.outside.project
  have he := hp v (fun hi => hv (.inl hi))
  have ht (f : Role → ℕ → ℕ) : q.tally P f v = s.tally P f v := by
    simp [Stage.tally, he, Cell.pull, Station.pull, energyOf, Function.comp_def]
  simp only [Stage.energyCre, Stage.timeCre, Ledger.cost, Stage.ledger, ht, h.reach.edges_eq, true_and]
  congr 1
  apply sum_congr rfl
  intro e hi
  rw [h.outside.level e (fun hj => hv (.inr ⟨e, hj, (hL.incident v e).mp (List.mem_toFinset.mp hi)⟩))]

private theorem localize {a b : V → ℕ} (p : V → V) (j : V)
    (h : ∑ v, b v ≤ ∑ v, a v) (fixed : ∀ v, p v ≠ j → b v = a v) (i : V) :
    (∑ v ∈ univ.filter (fun v => p v = i), b v) ≤ ∑ v ∈ univ.filter (fun v => p v = i), a v := by
  let S := univ.filter (fun v => p v = i)
  by_cases hi : i = j
  · have he : ∑ v ∈ univ \ S, b v = ∑ v ∈ univ \ S, a v :=
      sum_congr rfl (fun v hv => fixed v (by simpa [S, hi] using (mem_sdiff.mp hv).2))
    rw [← sum_sdiff (subset_univ S) (f := a), ← sum_sdiff (subset_univ S) (f := b), he] at h
    exact Nat.le_of_add_le_add_left h
  · exact sum_le_sum (fun v hv => (fixed v ((mem_filter.mp hv).2.trans_ne hi)).le)

theorem Wave.Execution.regional {C : Fin n → (Command F r t T V E X K N P g H U M D key)} {i : Wave.Index C}
    {s q : (Stage F r t T V E X)} {β γ : V ⊕ ℕ → K} (h : Wave.Execution C i s q β γ)
    (hP : 0 < P) (hH : 0 < H) (hL : s.Layout src dst g) (p : V → V)
    (hpart : ∀ a, ∃ u, ∀ v, (C a).affected src dst v → p v = u) :
    (∀ a, (∑ v ∈ univ.filter (fun v => p v = a), q.energyCre P H g v) ≤
      ∑ v ∈ univ.filter (fun v => p v = a), s.energyCre P H g v) ∧
    (∀ a, (∑ v ∈ univ.filter (fun v => p v = a), q.timeCre P H U v) ≤
      ∑ v ∈ univ.filter (fun v => p v = a), s.timeCre P H U v) ∧
    (∀ v, (∀ a, ¬ (C a).affected src dst v) →
      q.energyCre P H g v = s.energyCre P H g v ∧ q.timeCre P H U v = s.timeCre P H U v) := by
  induction n generalizing s β with
  | zero => rw [h.1]; simp
  | succ n ih =>
    obtain ⟨m, δ, hm, ht⟩ := h
    have hL' : m.Layout src dst g := ⟨hL.loopless, hm.reach.ports_eq.symm ▸ hL.incident,
      hm.reach.ports_eq.symm ▸ hL.unique, hm.reach.ports_eq.symm ▸ hL.degree⟩
    obtain ⟨he, hc, ho⟩ := ih ht hL' (fun a => hpart a.succ)
    obtain ⟨u, hu⟩ := hpart 0
    have hfix v (hv : p v ≠ u) := off hm hL (fun h => hv (hu v h))
    refine ⟨fun a => (he a).trans ?_, fun a => (hc a).trans ?_, fun v hv => ?_⟩
    · exact localize p u hm.reach.budget.total (fun v h => (hfix v h).1) a
    · exact localize p u (hm.reach.timeCre hP hH hL) (fun v h => (hfix v h).2) a
    · have h₁ := off hm hL (hv 0)
      have h₂ := ho v (fun a => hv a.succ)
      exact ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Transcript
open scoped Classical

variable {F : Type} [Field F]

structure Realization (S : Scheme F) (r : S.format.obj) (x y : Wire) where
  proper : S.Proper r
  active : S.Vtx → Prop
  vacant : ∀ v, ¬active v → (∀ i, S.width r (v, i) = 0) ∧ ∀ t, S.table r v t = 1
  boundary : slots x ⊕ slots y ≃ S.exposed r
  side : ∀ i, S.direction r (boundary i).val.1 = i.isRight

namespace Realization
variable {S : Scheme F} {r : S.format.obj} {x y : Wire} (R : S.Realization r x y)

abbrev V := {v // R.active v}
abbrev E (_ : S.Realization r x y) := {p : S.Pin r // S.peer r p.1 ≠ none ∧ S.direction r p.1 = false}
private abbrev End := (slots x ⊕ R.E) ⊕ slots y ⊕ R.E

include R in
private theorem paired (p : S.Pin r) (h : S.peer r p.1 ≠ none) : ∃ q, S.Joins r p q := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp h
  exact ⟨⟨t, p.2.cast (R.proper _ _ ht).2.1⟩, ht, rfl⟩

private def mate (e : R.E) := (R.paired e.val e.property.1).choose

private theorem paired_mate (e : R.E) : S.Joins r e.val (R.mate e) :=
  (R.paired e.val e.property.1).choose_spec

private def dest : R.End → S.Pin r
  | .inl (.inl v) => (R.boundary (.inl v)).val
  | .inl (.inr e) => e.val
  | .inr (.inl v) => (R.boundary (.inr v)).val
  | .inr (.inr e) => R.mate e

private theorem dest_side (i : R.End) : S.direction r (R.dest i).1 = i.isRight := by
  rcases i with (i|e)|(i|e)
  · exact R.side _
  · exact e.property.2
  · exact R.side _
  · have h := (R.proper _ _ (R.paired_mate e).1).2.2
    rw [e.property.2] at h
    cases hd : S.direction r (R.mate e).1 <;> simp_all [dest]

private theorem dest_inner (i : R.End) :
    (S.peer r (R.dest i).1).isSome = Sum.elim Sum.isRight Sum.isRight i := by
  rcases i with (i|e)|(i|e)
  · simp [dest, (R.boundary (.inl i)).property]
  · exact Option.isSome_iff_exists.mpr ⟨_, (R.paired_mate e).1⟩
  · simp [dest, (R.boundary (.inr i)).property]
  · exact Option.isSome_iff_exists.mpr ⟨_, ((R.paired_mate e).symm R.proper).1⟩

private theorem dest_bijective : Function.Bijective R.dest := by
  constructor
  · intro i j h
    have hs : i.isRight = j.isRight := by rw [← R.dest_side, ← R.dest_side, h]
    have ht : Sum.elim Sum.isRight Sum.isRight i = Sum.elim Sum.isRight Sum.isRight j := by
      rw [← R.dest_inner, ← R.dest_inner, h]
    rcases i with (i|e)|(i|e) <;> rcases j with (j|f)|(j|f) <;> try contradiction
    · rw [Sum.inl.inj (R.boundary.injective (Subtype.ext h))]
    · rw [show e = f from Subtype.ext h]
    · rw [Sum.inr.inj (R.boundary.injective (Subtype.ext h))]
    · change R.mate e = R.mate f at h
      have he := (R.paired_mate e).symm R.proper
      rw [h] at he
      rw [show e = f from Subtype.ext (he.unique ((R.paired_mate f).symm R.proper))]
  · intro p
    by_cases hp : S.peer r p.1 = none
    · obtain ⟨i|i, hi⟩ := R.boundary.surjective ⟨p, hp⟩
      · exact ⟨.inl (.inl i), congrArg Subtype.val hi⟩
      · exact ⟨.inr (.inl i), congrArg Subtype.val hi⟩
    cases hd : S.direction r p.1
    · exact ⟨.inl (.inr ⟨p, hp, hd⟩), rfl⟩
    · obtain ⟨w, hw⟩ := R.paired p hp
      have hj := hw.symm R.proper
      have hd' := (R.proper _ _ hw.1).2.2
      rw [hd] at hd'
      let e : R.E := ⟨w, by simp [hj.1], by cases h : S.direction r w.1 <;> simp_all⟩
      exact ⟨.inr (.inr e), (R.paired_mate e).unique hj⟩

private theorem active_at (p : S.Pin r) : R.active p.1.1 := by
  by_contra h
  have he : S.width r p.1 = 0 := (R.vacant _ h).1 p.1.2
  exact (Nat.ne_of_gt (Nat.zero_lt_of_lt p.2.isLt)) he

def table (v : R.V) := (S.pattern r v.val).orderedTable v.val.2.2
def pin (v : R.V) : Ports (R.table v) ≃ S.LocalPin r v.val :=
  (S.pattern r v.val).orderedPin v.val.2.2

private def attach (i : Σ v, Ports (R.table v)) := S.port r i.1.val (R.pin i.1 i.2)

private theorem attach_bijective : Function.Bijective R.attach := by
  constructor
  · rintro ⟨v, i⟩ ⟨w, j⟩ h
    have hv : v = w := Subtype.ext (congrArg (fun p => p.1.1) h)
    subst w
    have hs : (R.pin v i).1 = (R.pin v j).1 := congrArg (fun p => p.1.2) h
    have hn : (R.pin v i).2.val = (R.pin v j).2.val := congrArg (fun p => p.2.val) h
    have ht := Sigma.ext hs ((Fin.heq_ext_iff (congrArg (fun z => S.width r (v.val, z)) hs)).mpr hn)
    rw [(R.pin v).injective ht]
  · rintro ⟨⟨v, j⟩, i⟩
    let u : R.V := ⟨v, R.active_at ⟨(v, j), i⟩⟩
    refine ⟨⟨u, (R.pin u).symm ⟨j, i⟩⟩, ?_⟩
    simp only [attach, Equiv.apply_symm_apply]
    rfl

private abbrev Left := Σ v, slots (R.table v).1
private abbrev Right := Σ v, slots (R.table v).2.1

private def ends : R.Left ⊕ R.Right ≃ R.End :=
  ((Equiv.sigmaSumDistrib _ _).symm.trans (Equiv.ofBijective R.attach R.attach_bijective)).trans
    (Equiv.ofBijective R.dest R.dest_bijective).symm

private theorem ends_spec (z : R.Left ⊕ R.Right) :
    R.dest (R.ends z) = R.attach ((Equiv.sigmaSumDistrib _ _).symm z) :=
  (Equiv.ofBijective R.dest R.dest_bijective).apply_symm_apply _

private theorem ends_side (z : R.Left ⊕ R.Right) : (R.ends z).isRight = z.isRight := by
  rw [← R.dest_side, R.ends_spec]
  rcases z with ⟨v, i⟩|⟨v, i⟩
  · exact (S.pattern r v.val).pin_side _ (.inl i)
  · exact (S.pattern r v.val).pin_side _ (.inr i)

private theorem wiring :
    ∃ f : R.Left ≃ slots x ⊕ R.E, ∃ g : R.Right ≃ slots y ⊕ R.E, f.sumCongr g = R.ends := by
  have l (a : R.Left) : ∃ c, R.ends (.inl a) = .inl c := by
    have hi := R.ends_side (.inl a)
    cases he : R.ends (.inl a) <;> simp_all
  have t (b : R.Right) : ∃ d, R.ends (.inr b) = .inr d := by
    have hi := R.ends_side (.inr b)
    cases he : R.ends (.inr b) <;> simp_all
  choose f hf using l
  choose g hg using t
  have he : Sum.map f g = R.ends := by funext i; cases i <;> simp [hf, hg]
  obtain ⟨h₁, h₂⟩ := Sum.map_bijective.mp (he.symm ▸ R.ends.bijective)
  exact ⟨Equiv.ofBijective f h₁, Equiv.ofBijective g h₂, Equiv.ext (congrFun he)⟩

abbrev diagram : Diagram F x y where
  V := R.V
  E := R.E
  table := R.table
  src := R.wiring.choose
  dst := R.wiring.choose_spec.choose

private def seat : S.Seating r R.diagram where
  vertex := Function.Embedding.subtype _
  pin := R.pin
  cover q := ⟨⟨_, R.active_at q⟩, rfl⟩
  sample v t := ((S.pattern r v.val).sample_ordered v.val.2.2 t).symm
  vacant v hv := (R.vacant v (fun h => hv ⟨⟨v, h⟩, rfl⟩)).2

private theorem seat_ends (e : R.diagram.End) : R.seat.ends e = R.dest e := by
  obtain ⟨⟨v, i⟩, rfl⟩ := R.diagram.portEquiv.surjective e
  rw [Seating.ends_at]
  change R.attach ⟨v, i⟩ = R.dest ((R.diagram.src.sumCongr R.diagram.dst) ((Equiv.sigmaSumDistrib _ _) ⟨v, i⟩))
  rw [show R.diagram.src.sumCongr R.diagram.dst = R.ends from R.wiring.choose_spec.choose_spec,
    R.ends_spec, Equiv.symm_apply_apply]

def pres : S.Presentation r R.diagram where
  toSeating := R.seat
  proper := R.proper
  internal e := by rw [R.seat_ends, R.seat_ends]; exact R.paired_mate e
  input i := by rw [R.seat_ends]; exact (R.boundary (.inl i)).property
  output i := by rw [R.seat_ends]; exact (R.boundary (.inr i)).property

theorem vertex_eq (v : R.V) : R.pres.vertex v = v.val := rfl

theorem boundary_eq : R.pres.boundary = R.boundary := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  cases i <;> exact R.seat_ends _

theorem directed : R.pres.Directed := by
  intro i
  change S.direction r (R.seat.ends i).1 = i.isRight
  rw [R.seat_ends, R.dest_side]

end Realization
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry

open Assembly Coloring Packing Rounds
open scoped Classical
variable {F : Type} [Field F]

structure Board (D : Assembly.Template F) (r : D.format.obj) (x y : Wire) (u : ℕ) where
  realization : D.scheme.Realization r.1 x y
  single : D.scheme.k = 0
  V : Type
  [finite : Fintype V]
  host : V ↪ B D.scheme.m
  adj : V → Finset V
  frozen : V → Prop
  index : V → V → B D.scheme.d
  owner : realization.V → V
  owns : ∀ v, host (owner v) = v.val.1
  sym : ∀ v w, w ∈ adj v → v ∈ adj w
  exterior : ∀ p : D.scheme.exposed r.1, D.frozen r p.val.1.1.1 = true
  linked : ∀ (v w : realization.V) i j, D.scheme.peer r.1 (v.val, i) = some (w.val, j) →
    0 < D.scheme.width r.1 (v.val, i) →
    owner w ∈ adj (owner v) ∧ ¬(frozen (owner v) ∧ frozen (owner w)) ∧
    D.scheme.width r.1 (v.val, i) = u
  neighbor : ∀ (v w : realization.V) i j, D.scheme.peer r.1 (v.val, i) = some (w.val, j) →
    (D.scheme.pattern r.1 v.val).peer 0 i = some (index (owner v) (owner w), 0, j)
  live : ∀ i, D.live r i = true ↔ i ∈ Set.range host
  fixed : ∀ v, D.frozen r (host v) = true ↔ frozen v
  closed : ∀ v j, D.nav r (host v) j ∈ Set.range host
  reciprocal : Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) r.1
  edge : ∀ v w, w ∈ adj v ↔ ∃ j, D.nav r (host v) j = host w ∧ (D.flags r (host v) j).1 = true
  core : ∀ v w, (w ∈ adj v ∧ ¬frozen v ∧ ¬frozen w) ↔
    ∃ j, D.nav r (host v) j = host w ∧ (D.flags r (host v) j).2 = true
  load : ∀ i j, D.load (D.counter r i j) = if realization.active (i, j, 0) then
    ((∑ t, D.scheme.width r.1 ((i, j, 0), t) : ℕ) : ℝ) + u else 0

instance proofInstance059_1 : ProjectionType (@Board.finite) := @Board.finite

namespace Board
variable {D : Assembly.Template F} {r : D.format.obj} {x y : Wire} {u : ℕ} (A : Board D r x y u)

abbrev place (v : ((A.realization.diagram)).V) := (A.owner v, (cellIndex _).symm v.val.2.1)
abbrev mobileAdj (v : A.V) := (A.adj v).filter (fun w => ¬A.frozen v ∧ ¬A.frozen w)

include A in
private theorem lane (i : B D.scheme.k) : i = 0 := by
  apply Fin.ext
  have hi : i.val < 1 := lt_of_lt_of_le i.isLt (by simp [A.single])
  simpa using Nat.lt_one_iff.mp hi

theorem vertex (v : ((A.realization.diagram)).V) :
    ((A.realization.pres)).vertex v = (A.host (A.place v).1, cellIndex _ (A.place v).2, 0) := by
  simp only [A.owns, Equiv.apply_symm_apply]
  exact Prod.ext rfl (Prod.ext rfl (A.lane _))

private theorem link (e : ((A.realization.diagram)).E) :
    let v := ((A.realization.diagram)).source e
    let w := ((A.realization.diagram)).target e
    A.owner w ∈ A.adj (A.owner v) ∧ ¬(A.frozen (A.owner v) ∧ A.frozen (A.owner w)) ∧
      D.scheme.width r.1 (((A.realization.pres)).wirePin e false).1 = u ∧ (A.place v).2 = (A.place w).2 := by
  let v := ((A.realization.diagram)).source e
  let w := ((A.realization.diagram)).target e
  let a := ((A.realization.pres)).wirePin e false
  let b := ((A.realization.pres)).wirePin e true
  have ha : a.1 = (v.val, a.1.2) := Prod.ext (((A.realization.pres)).wirePin_at e false) rfl
  have hb : b.1 = (w.val, b.1.2) := Prod.ext (((A.realization.pres)).wirePin_at e true) rfl
  have hp : D.scheme.peer r.1 a.1 = some b.1 := ((A.realization.pres)).wirePin_peer e false
  rw [ha, hb] at hp
  have ht : 0 < D.scheme.width r.1 a.1 := Nat.zero_lt_of_lt a.2.isLt
  obtain ⟨had, hfr, hwd⟩ := A.linked v w _ _ hp (ha ▸ ht)
  refine ⟨had, hfr, (congrArg (D.scheme.width r.1) ha).trans hwd, ?_⟩
  unfold Scheme.peer at hp
  obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hp
  exact congrArg (fun t : D.scheme.Span => (cellIndex _).symm t.1.2.1) he

theorem uniform : ((A.realization.pres)).Uniform u := fun e => (A.link e).2.2.1

abbrev freeze : Freeze (A.realization.diagram) where
  frozen v := A.frozen (A.owner v)
  exterior i := by
    apply (A.fixed _).mp
    rw [A.owns]
    have he : (((A.realization.pres)).boundary i).val.1.1 = ((A.realization.pres)).vertex (portEnd (A.realization.diagram) i) := by
      cases i <;> exact ((A.realization.pres)).end_station _
    have hh := A.exterior (((A.realization.pres)).boundary i)
    rw [he] at hh
    exact hh
  separate e := (A.link e).2.1

abbrev frame : A.freeze.Frame A.V D.scheme.h where
  place := A.place
  frozen := A.frozen
  keep _ := Iff.rfl
  N := A.adj
  C := A.mobileAdj
  ns := A.sym
  cs v w h := by
    obtain ⟨he, h₁, h₂⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨A.sym v w he, h₂, h₁⟩
  sub _ := Finset.filter_subset _ _
  group e := (A.link e).2.2.2
  edge e := Finset.mem_filter.mpr ⟨(A.link e.val).1, e.property⟩
  full e := (A.link e).1

omit [Field F] in
private theorem divisible {X : Diagram F x y} (q : Packets X u) (v w : X.V) :
    u ∣ Fintype.card {e // X.source e = v ∧ X.target e = w} := by
  let J := {i // q.src i = v ∧ q.dst i = w}
  let eq : {e // X.source e = v ∧ X.target e = w} ≃ J × Fin u :=
    (q.bits.subtypeEquiv (q := fun z => q.src z.1 = v ∧ q.dst z.1 = w)
      (by intro z; rw [q.left, q.right])).trans
      { toFun := fun z => (⟨z.val.1, z.property⟩, z.val.2)
        invFun := fun z => ⟨(z.1.val, z.2), z.1.property⟩
        left_inv _ := rfl, right_inv _ := rfl }
  rw [Fintype.card_congr eq, Fintype.card_prod, Fintype.card_fin]
  exact dvd_mul_left _ _

abbrev term : LocalTerm F x y D.scheme.h u where
  V := A.V
  diagram := (A.realization.diagram)
  freeze := A.freeze
  frame := A.frame
  one v w he := by
    apply ((A.realization.pres)).vertex.injective
    change A.place v = A.place w at he
    rw [A.vertex, A.vertex, he]
  width := divisible (((A.realization.pres)).packets A.realization.directed A.uniform)
  charge v := ((A.realization.diagram)).arity v + (u : ℝ)
  cover _ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  floor _ := le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem arity (v : ((A.realization.diagram)).V) : ((A.realization.diagram)).arity v = ∑ t, D.scheme.width r.1 (v.val, t) := by
  have hc := Fintype.card_congr (((A.realization.pres)).pin v)
  simp only [Diagram.Port, Scheme.LocalPin, Fintype.card_sigma, Fintype.card_sum, card_slots,
    Fintype.card_fin] at hc
  exact hc

private theorem amount (i j) : D.load (D.counter r i j) =
    ∑ v : ((A.realization.diagram)).V, if v.val.1 = i ∧ v.val.2.1 = j then A.term.charge v else 0 := by
  have he (v : ((A.realization.diagram)).V) (h : v.val.1 = i ∧ v.val.2.1 = j) : v.val = (i, j, 0) :=
    Prod.ext h.1 (Prod.ext h.2 (A.lane _))
  rw [A.load]
  by_cases h : A.realization.active (i, j, 0)
  · let v : ((A.realization.diagram)).V := ⟨(i, j, 0), h⟩
    rw [ite_eq_left h, Finset.sum_eq_single v]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
      exact congrArg (fun n : ℕ => (n : ℝ) + u) (A.arity v).symm
    · intro w _ hw
      exact ite_eq_right (fun hh => hw (Subtype.ext (he w hh)))
    · simp
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun w _ => ite_eq_right fun hh => ?_
    exact h (he w hh ▸ w.property)

def shows : D.Shows r A.term where
  pres := (A.realization.pres)
  host := A.host
  vertex := A.vertex
  directed := A.realization.directed
  uniform := A.uniform
  index := A.index
  neighbor := A.neighbor
  live := A.live
  frozen := A.fixed
  closed := A.closed
  reciprocal := A.reciprocal
  edge := A.edge
  core v w := Finset.mem_filter.trans (A.core v w)
  charge _ := rfl
  amount := A.amount

theorem boundary : A.shows.pres.boundary = A.realization.boundary := A.realization.boundary_eq

end Board
end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
end

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} {x y : Wire}

theorem Assembly.Scheme.Presentation.extWidth_ne_zero [Field F] {S : Scheme F} {G : Diagram F x y}
    {r : S.format.obj} (p : S.Presentation r G) (hd : p.Directed) (v : S.Vtx) (b : Bool) :
    S.extWidth ((r v.1).2 v.2.1) (some v.2.2) b ≠ 0 ↔
      ∃ i, (p.boundary i).val.1.1 = v ∧ i.isRight = b := by
  have dir (i : slots x ⊕ slots y) : S.direction r (p.boundary i).val.1 = i.isRight := by
    cases i <;> exact hd _
  change Fintype.card {j : S.LocalPin r v // (S.pattern r v).peer v.2.2 j.1 = none ∧
    (S.pattern r v).direction v.2.2 j.1 = b} ≠ 0 ↔ _
  rw [← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨j, hp, hb⟩⟩
    obtain ⟨i, he⟩ := p.boundary.surjective ⟨S.port r v j, by simp [Scheme.peer, Scheme.port, hp]⟩
    refine ⟨i, ?_, ?_⟩
    · rw [he]; rfl
    · rw [← dir, he]; exact hb
  · rintro ⟨i, rfl, hb⟩
    let j := (p.boundary i).val
    refine ⟨⟨⟨j.1.2, j.2⟩, ?_, (dir i).trans hb⟩⟩
    simpa [Scheme.peer] using (p.boundary i).property

namespace Sphere.Geometry
variable (G : Diagram F x y) (S : Scheme F) (r : S.format.obj)
  (owner : G.V → S.Vtx) (outer : Bool ↪ B S.e)

def Widths := ∀ v s, S.borderLen r (v, s) = ∑ i : G.V, if owner i = v then
  if s = outer false then (G.extLeft i).length else
    if s = outer true then (G.extRight i).length else 0 else 0

def Separate := ∀ i j, owner (portEnd G i) = owner (portEnd G j) → portEnd G i = portEnd G j

private def len (v : G.V) (b : Bool) := cond b (G.extRight v).length (G.extLeft v).length
private abbrev Addr := Σ v : G.V, Σ b : Bool, Fin (len G v b)

private def wire : Addr G → slots x ⊕ slots y
  | ⟨v, false, i⟩ => .inl ((G.extLeft v).get i)
  | ⟨v, true, i⟩ => .inr ((G.extRight v).get i)

private theorem wire_end (a : Addr G) : portEnd G (wire G a) = a.1 := by
  rcases a with ⟨v, _|_, i⟩
  · exact (G.mem_extLeft v _).mp (List.get_mem _ i)
  · exact (G.mem_extRight v _).mp (List.get_mem _ i)

private theorem wire_side (a : Addr G) : (wire G a).isRight = a.2.1 := by
  rcases a with ⟨v, _|_, i⟩ <;> rfl

private def wires : Addr G ≃ slots x ⊕ slots y := Equiv.ofBijective (wire G) (by
  constructor
  · rintro ⟨u, b, i⟩ ⟨v, c, j⟩ he
    have ha : u = v := (wire_end G _).symm.trans ((congrArg (portEnd G) he).trans (wire_end G _))
    have hb : b = c := (wire_side G _).symm.trans ((congrArg Sum.isRight he).trans (wire_side G _))
    subst v
    subst c
    have h : i = j := by
      cases b
      · exact (G.extLeft_nodup u).get_inj_iff.mp (Sum.inl.inj he)
      · exact (G.extRight_nodup u).get_inj_iff.mp (Sum.inr.inj he)
    rw [h]
  · rintro (i|j)
    · obtain ⟨k, hk⟩ := List.get_of_mem ((G.mem_extLeft _ i).mpr rfl)
      exact ⟨⟨_, false, k⟩, congrArg Sum.inl hk⟩
    · obtain ⟨k, hk⟩ := List.get_of_mem ((G.mem_extRight _ j).mpr rfl)
      exact ⟨⟨_, true, k⟩, congrArg Sum.inr hk⟩)

private def dest (a : Addr G) : S.Span := (owner a.1, outer a.2.1)

private theorem width_sum (v : S.Vtx) (s : B S.e) :
    (∑ a : Addr G, if dest G S owner outer a = (v, s) then 1 else 0) =
      ∑ i : G.V, if owner i = v then if s = outer false then (G.extLeft i).length else
        if s = outer true then (G.extRight i).length else 0 else 0 := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma, Fintype.sum_bool]
  have he : outer false ≠ outer true := outer.injective.ne Bool.false_ne_true
  by_cases hv : owner i = v
  · by_cases hl : s = outer false
    · simp [dest, hv, hl, he.symm]; rfl
    · by_cases hr : s = outer true
      · simp [dest, hv, hr, he, he.symm]; rfl
      · simp [dest, hv, hl, hr, Ne.symm hl, Ne.symm hr]
  · simp [dest, hv]

private def place (t : S.Span) (i : Fin (S.borderLen r t)) : S.exposed r :=
  have hp : S.peer r t = none := by
    by_contra h
    simpa [Scheme.borderLen, h] using i.isLt
  ⟨⟨t, ⟨i.val, by simpa [Scheme.borderLen, hp] using i.isLt⟩⟩, hp⟩

theorem border_sum (t : S.Span) :
    S.borderLen r t = ∑ a : S.exposed r, if a.val.1 = t then 1 else 0 := by
  let f (i : Fin (S.borderLen r t)) : {a : S.exposed r // a.val.1 = t} := ⟨place S r t i, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => Fin.ext (congrArg (fun a => a.val.val.2.val) h)
    · rintro ⟨⟨⟨t', j⟩, hp⟩, h⟩
      change t' = t at h
      subst t'
      change S.peer r t = none at hp
      exact ⟨⟨j.val, by simpa only [Scheme.borderLen, ite_eq_left hp] using j.isLt⟩, rfl⟩
  rw [← Fintype.card_fin (S.borderLen r t), Fintype.card_congr (Equiv.ofBijective f hf),
    Fintype.card_subtype, Finset.card_filter]

variable {G S r owner outer} (hw : Widths G S r owner outer) (hi : Separate G S owner)

private def image (a : Addr G) : S.exposed r := place S r (dest G S owner outer a) ⟨a.2.2.val, by
  refine lt_of_lt_of_le a.2.2.isLt ?_
  change len G a.1 a.2.1 ≤ S.borderLen r (owner a.1, outer a.2.1)
  rw [hw]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a.1))
  cases a.2.1 <;> simp [len, outer.injective.eq_iff]⟩

include hi in
private theorem bijective : Function.Bijective (image hw) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b he
    have ht : dest G S owner outer a = dest G S owner outer b :=
      congrArg (fun z : S.exposed r => z.val.1) he
    have hv : a.1 = b.1 := by
      rw [← wire_end G a, ← wire_end G b]
      apply hi
      simpa only [wire_end] using (Prod.mk.inj ht).1
    have hb := outer.injective (Prod.mk.inj ht).2
    have hj : a.2.2.val = b.2.2.val := congrArg (fun z : S.exposed r => z.val.2.val) he
    rcases a with ⟨u, p, i⟩
    rcases b with ⟨v, q, j⟩
    change u = v at hv
    change p = q at hb
    subst v
    subst q
    rw [show i = j from Fin.ext hj]
  · have count (T : Type) [Fintype T] (f : T → S.Span) :
        (∑ t, ∑ a, if f a = t then 1 else 0) = Fintype.card T := by
      rw [Finset.sum_comm]
      simp
    rw [← count _ (dest G S owner outer), ← count _ (fun a : S.exposed r => a.val.1)]
    apply Finset.sum_congr rfl
    rintro ⟨v, s⟩ _
    rw [width_sum, ← hw, border_sum]

def boundary : slots x ⊕ slots y ≃ S.exposed r :=
  (wires G).symm.trans (Equiv.ofBijective (image hw) (bijective hw hi))

private theorem boundary_wire (a : Addr G) : boundary hw hi (wire G a) = image hw a := by
  change image hw ((wires G).symm (wires G a)) = _
  rw [Equiv.symm_apply_apply]

theorem boundary_span (i : slots x ⊕ slots y) :
    (boundary hw hi i).val.1 = (owner (portEnd G i), outer i.isRight) := by
  obtain ⟨a, rfl⟩ := (wires G).surjective i
  change (boundary hw hi (wire G a)).val.1 = (owner (portEnd G (wire G a)), outer (wire G a).isRight)
  rw [boundary_wire, wire_end, wire_side]
  rfl

theorem boundary_left (v : G.V) (j : Fin (G.extLeft v).length) :
    let a := (boundary hw hi (.inl ((G.extLeft v).get j))).val
    a.1 = (owner v, outer false) ∧ a.2.val = j.val := by
  rw [show Sum.inl ((G.extLeft v).get j) = wire G ⟨v, false, j⟩ from rfl, boundary_wire]
  exact ⟨rfl, rfl⟩

theorem boundary_right (v : G.V) (j : Fin (G.extRight v).length) :
    let a := (boundary hw hi (.inr ((G.extRight v).get j))).val
    a.1 = (owner v, outer true) ∧ a.2.val = j.val := by
  rw [show Sum.inr ((G.extRight v).get j) = wire G ⟨v, true, j⟩ from rfl, boundary_wire]
  exact ⟨rfl, rfl⟩

theorem widths_of_retains [Field F] {T : Scheme F} {a : T.format.obj} {p : T.Presentation a G}
    {H : Diagram F x y} {q : S.Presentation r H} {z : ℕ} {child : B S.m ≃ B T.m × B z}
    (f : Payload.Retains p q child outer)
    (he : ∀ i, (q.boundary i).val.1.1 = owner (portEnd G i)) : Widths G S r owner outer := by
  intro v s
  rw [border_sum, ← width_sum G S owner outer, ← Equiv.sum_comp ((wires G).trans q.boundary)]
  apply Finset.sum_congr rfl
  intro a _
  have hl : (q.boundary (wire G a)).val.1 = dest G S owner outer a := by
    obtain ⟨w, c⟩ := f (wire G a)
    exact Prod.ext ((he _).trans (congrArg owner (wire_end G a)))
      ((congrArg Prod.snd (c.owns _ rfl)).trans (congrArg outer (wire_side G a)))
  change (if (q.boundary (wire G a)).val.1 = (v, s) then 1 else 0) = _
  rw [hl]

end Sphere.Geometry
end OAI.LinearAlgebra.MatrixExponent
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Finset
open scoped Classical

variable {V : Type} [Fintype V]

def region (p : V → V) (v : V) := univ.filter fun w => p w = v

def Balanced (p : V → V) (loss : ℕ) (a b : V → ℕ) :=
  ∀ v, (∑ w ∈ region p v, b w) ≤ ∑ w ∈ region p v, (a w + loss)

theorem Balanced.total {p : V → V} {loss : ℕ} {a b : V → ℕ} (h : Balanced p loss a b) :
    (∑ v, b v) ≤ (∑ v, a v) + Fintype.card V * loss := by
  have he (f : V → ℕ) : (∑ v, ∑ w ∈ region p v, f w) = ∑ w, f w := by
    simp only [region, sum_filter]
    rw [sum_comm]
    simp
  have hr := sum_le_sum (fun v (_ : v ∈ univ) => h v)
  rw [he, he, sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul] at hr
  exact hr

def clip (n unit x : ℕ) := (n + 1) * x / unit

theorem clip_low (n u a : ℕ) : clip n u a * u ≤ (n + 1) * a := Nat.div_mul_le_self ..

theorem clip_high (n a : ℕ) {u : ℕ} (hu : 0 < u) : (n + 1) * a ≤ (clip n u a + 1) * u :=
  (Nat.lt_mul_div_succ _ hu).le.trans_eq (mul_comm ..)

theorem clip_mono (n u : ℕ) {a b : ℕ} (h : a ≤ b) : clip n u a ≤ clip n u b :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

theorem clip_bound (n u x B : ℕ) (hu : 0 < u) (hx : x ≤ B * u) : clip n u x ≤ (n + 1) * B := by
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [mul_assoc]
  exact (clip_low n u x).trans (Nat.mul_le_mul_left _ hx)

theorem Balanced.clip {p : V → V} {a b : V → ℕ} (h : Balanced p 0 a b)
    (n : ℕ) {u : ℕ} (hu : 0 < u) : Balanced p 1 (clip n u ∘ a) (clip n u ∘ b) := by
  intro v
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [sum_mul, sum_mul]
  calc
    _ ≤ ∑ w ∈ region p v, (n + 1) * b w := sum_le_sum (fun i _ => clip_low n u (b i))
    _ ≤ ∑ w ∈ region p v, (n + 1) * a w := by
      rw [←mul_sum, ←mul_sum]
      exact Nat.mul_le_mul_left _ (h v)
    _ ≤ _ := sum_le_sum (fun i _ => clip_high n (a i) hu)

def Admitted {n : ℕ} (p : Fin n → V → V) (loss : ℕ) (f : Fin (n + 1) → V → ℕ) :=
  ∀ i : Fin n, Balanced (p i) loss (f i.castSucc) (f i.succ)

theorem Admitted.total {n : ℕ} {p : Fin n → V → V} {loss : ℕ} {f : Fin (n + 1) → V → ℕ}
    (h : Admitted p loss f) :
    (∑ v, f (Fin.last n) v) ≤ (∑ v, f 0 v) + n * (Fintype.card V * loss) := by
  suffices ∀ i : Fin (n + 1), (∑ v, f i v) ≤ (∑ v, f 0 v) + i.val * (Fintype.card V * loss) from this _
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.val_succ, Nat.succ_mul, ←add_assoc]
    exact (h i).total.trans (Nat.add_le_add_right ih _)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Finset Transcript
open scoped Classical
variable {I J V C F : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype C]

abbrev Candidate (ok : J → (V → C) → Prop) := Σ j, {c // ok j c}

variable (s : Selector I J) (actual : J → V → C) (ok : J → (V → C) → Prop)
    (valid : ∀ i, ok (s.write i) (actual (s.write i)))

def genuine (i : I) : Candidate ok := ⟨s.write i, actual (s.write i), valid i⟩

def checkedSelector : Selector I (Candidate ok) where
  write := genuine s actual ok valid
  read v := if v.2.val = actual v.1 then s.read v.1 else none
  valid v i := by
    obtain ⟨j, c, h⟩ := v
    constructor
    · split_ifs with he
      · intro h'
        change c = actual j at he
        have eq : j = s.write i := (s.valid _ _).mp h'
        subst j c
        rfl
      · simp
    · intro eq
      have hj := congrArg Sigma.fst eq
      have hc := congrArg (fun x : Candidate ok => x.2.val) eq
      change j = s.write i at hj
      change c = actual (s.write i) at hc
      subst j c
      exact (ite_eq_left rfl).trans ((s.valid _ i).mpr rfl)

variable [CommSemiring F] (weight : J → V → F) (coeff : I → F)
    (hw : ∀ j, ∏ v, weight j v = (s.read j).elim 0 coeff)

def factor (x : Candidate ok) (v : V) := if x.2.val v = actual x.1 v then weight x.1 v else 0

omit [Fintype I] [Fintype J] [Fintype C] in
include hw in
theorem checked_weight (x : Candidate ok) :
    (∏ v, factor actual ok weight x v) = ((checkedSelector s actual ok valid).read x).elim 0 coeff := by
  by_cases he : x.2.val = actual x.1
  · simp only [factor, checkedSelector, he, ↓reduceIte, hw]
  · simp only [checkedSelector, ite_eq_right he, Option.elim_none]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

include hw in
theorem checked_sum (eval : Candidate ok → F) (src : I → F)
    (he : ∀ i, eval (genuine s actual ok valid i) = src i) :
    ∑ x : Candidate ok, (∏ v, factor actual ok weight x v) * eval x = ∑ i, coeff i * src i := by
  let t := checkedSelector s actual ok valid
  rw [←t.sum (fun i => coeff i * src i)]
  apply sum_congr rfl
  intro x _
  rw [checked_weight s actual ok valid weight coeff hw x]
  change (t.read x).elim 0 coeff * eval x = _
  cases h : t.read x with
  | none => simp
  | some i =>
    have hx : x = genuine s actual ok valid i := (t.valid x i).mp h
    rw [hx, he]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset SphereScale Routing.Private
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F]
    {x y : Wire} {h D T b d g ℓ m : ℕ} {W ε : ℝ} (P : Input F x y h D T (d * b) g W)
    (p : P.Kits K m (probes ℓ D) ε) (s : P.Occupied → Shape (probes ℓ D) b d)
    (sc : Scales g ℓ D T m b d)
    {z : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam (P.Parameters p)}
    (hz : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z)

include sc hz in
theorem credit_site (v : P.Occupied) :
    z.energyCre m (SphereScale.energy ℓ D (d * b)) (2 * g) v + (∑ e ∈ z.edges v, (z.ledger m (SphereScale.energy ℓ D (d * b))).seam e) ≤ (depth ℓ D g m (d * b)) := by
  have h := hz.budget.site v
  have hi := (mul_le_mul_of_nonneg_left (P.plant_local_energy p s sc.Rpos (SphereScale.energy ℓ D (d * b)) v)
    (Nat.cast_nonneg (1 + 4 * g))).trans sc.initial_bound
  let I := (P.plant p s).ledger m (SphereScale.energy ℓ D (d * b))
  have ht : (1 + 4 * g) * (I.mobile v + I.collected v + ∑ e ∈ (P.plant p s).edges v, I.seam e) ≤ (depth ℓ D g m (d * b)) :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_mul]; exact hi)
  have aux (a b c k : ℕ) : (1 + k) * a + b + (1 + k) * c ≤ (1 + k) * (a + b + c) := by ring_nf; omega
  rw [show 4 * g = 2 * (2 * g) by omega] at ht
  rw [hz.edges_eq]
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega : 0 < 1 + 2 * (2 * g))) _).trans
    (h.trans ((aux ..).trans ht))

include sc hz in
theorem seam_credit (v : P.Occupied) :
    (∑ e ∈ z.edges v, (z.ledger m (SphereScale.energy ℓ D (d * b))).seam e / (2 * m * (SphereScale.energy ℓ D (d * b)))) ≤ budget g * D ^ 2 := by
  have hm := sc.pos
  have hH := sc.Hpos
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 * m * (SphereScale.energy ℓ D (d * b)))
  rw [sum_mul]
  refine (sum_le_sum (fun i _ => Nat.div_mul_le_self ..)).trans ?_
  have h := P.credit_site p s sc hz v
  refine (Nat.le_add_left ..).trans (h.trans ?_)
  unfold depth
  rw [mul_assoc (budget g * D ^ 2)]
  gcongr
  omega

private theorem tally_limit {α : Type} (ls : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ v ∈ ls, f v ≤ b) : (ls.map f).sum ≤ ls.length * b := by
  induction ls with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h _ (by simp)) (ih (by intro v hv; exact h v (.tail _ hv)))).trans_eq (add_comm ..)

def energyLimit (g D n : ℕ) := (n + 1) * (budget g * D ^ 2)
def timeLimit (g ℓ D : ℕ) := 2 * room ℓ D g * D ^ 5 + budget g * D ^ 2

include sc hz in
theorem credit_limits (hv : z.Valid (D ^ 5)) (n : ℕ) (v : P.Occupied) :
    Geometry.clip n (m * (SphereScale.energy ℓ D (d * b))) (z.energyCre m (SphereScale.energy ℓ D (d * b)) (2 * g) v) ≤ energyLimit g D n ∧
      z.timeCre m (SphereScale.energy ℓ D (d * b)) (D ^ 5) v ≤ timeLimit g ℓ D := by
  have he := P.credit_site p s sc hz v
  have hlen := (P.moved_room p s sc hz).length v
  refine ⟨Geometry.clip_bound _ _ _ _ (Nat.mul_pos sc.pos sc.Hpos) ?_, ?_⟩
  · rw [←mul_assoc]
    exact (Nat.le_add_right ..).trans he
  · have ht : z.tally m (fun c _ => c.clock) v ≤ (room ℓ D g) * D ^ 5 :=
      (tally_limit _ _ _ (hv.bound v)).trans (Nat.mul_le_mul_right _ hlen)
    have hc : z.tally m Stage.collectorUnit v ≤ (room ℓ D g) := by
      have h : ∀ a : Role, a.collected 1 ≤ 1 := by intro a; cases a <;> simp [Role.collected]
      exact (tally_limit _ _ 1 (fun i _ => h i.label.role)).trans ((mul_one _).le.trans hlen)
    unfold Stage.timeCre timeLimit
    rw [two_mul (room ℓ D g), add_mul (room ℓ D g) (room ℓ D g), mul_comm (D ^ 5)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hc) ht) (P.seam_credit p s sc hz v)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Rounds Finset
open scoped Classical
variable {V : Type} [Fintype V] {g ℓ D n : ℕ}

abbrev Credits (g ℓ D n : ℕ) :=
  Fin (n + 1) → Fin (Input.energyLimit g D n + 1) × Fin (Input.timeLimit g ℓ D + 1)

namespace Credits

def power (z : Credits g ℓ D n) (i : Fin (n + 1)) := (z i).1.val
def time (z : Credits g ℓ D n) (i : Fin (n + 1)) := (z i).2.val

def issue (g ℓ D n : ℕ) (unit : ℕ) (a b : Fin (n + 1) → ℕ) : Credits g ℓ D n := fun i =>
  (Fin.ofNat _ (clip n unit (a i)), Fin.ofNat _ (b i))

theorem issue_power (unit : ℕ) (a b : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (h : clip n unit (a i) ≤ Input.energyLimit g D n) :
    (issue g ℓ D n unit a b).power i = clip n unit (a i) := Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

theorem issue_time (unit : ℕ) (a b : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (h : b i ≤ Input.timeLimit g ℓ D) :
    (issue g ℓ D n unit a b).time i = b i := Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

structure Check (p : Fin n → V → V) (z : V → Credits g ℓ D n) (E M : V → ℕ) : Prop where
  initial : ∀ v, (z v).power 0 ≤ E v ∧ (z v).time 0 ≤ M v
  power : Admitted p 1 (fun i v => (z v).power i)
  time : Admitted p 0 (fun i v => (z v).time i)

theorem check_issue {p : Fin n → V → V} {a b : V → Fin (n + 1) → ℕ} {E M : V → ℕ}
    (unit : ℕ) (hu : 0 < unit) (start : ∀ v, clip n unit (a v 0) ≤ E v ∧ b v 0 ≤ M v)
    (ha : Admitted p 0 fun i v => a v i) (hb : Admitted p 0 fun i v => b v i)
    (h : ∀ v i, clip n unit (a v i) ≤ Input.energyLimit g D n ∧ b v i ≤ Input.timeLimit g ℓ D) :
    Check p (fun v => issue g ℓ D n unit (a v) (b v)) E M := by
  have hx v i := issue_power (ℓ := ℓ) unit (a v) (b v) i (h v i).1
  have hy v i := issue_time unit (a v) (b v) i (h v i).2
  constructor
  · simpa only [hx, hy] using start
  · simp only [hx]
    exact fun i => (ha i).clip n hu
  · simpa only [hy] using hb

theorem Check.final {p : Fin n → V → V} {z : V → Credits g ℓ D n} {E M : V → ℕ}
    (h : Check p z E M) :
    (∑ v, (z v).power (Fin.last n)) ≤ (∑ v, E v) + n * Fintype.card V ∧
      (∑ v, (z v).time (Fin.last n)) ≤ ∑ v, M v := by
  have ha := h.power.total
  have hb := h.time.total
  simp only [mul_one, mul_zero, add_zero] at ha hb
  exact ⟨ha.trans (Nat.add_le_add_right (sum_le_sum fun i _ => (h.initial i).1) _),
    hb.trans (sum_le_sum fun i _ => (h.initial i).2)⟩

end Credits
end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface SphereScale Finset Routing.Private
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F]
    {x y : Wire} {h D T b d g ℓ m : ℕ} {W ε : ℝ}
    (P : Input F x y h D T (d * b) g W)

private def packetEnergy (v : P.Occupied) :=
  ∑ j : Fin (P.grid.stations v).card, (d * b) * (8 * P.grid.width v (Fin.castAdd _ j) ^ 2)

private def initialPacketCredit (ℓ m : ℕ) (v : P.Occupied) :=
  (1 + 4 * g) * (reserve D b d (probes ℓ D) m (SphereScale.energy ℓ D (d * b)) + m * P.packetEnergy v)

def initialEnergyTokens (ℓ m n : ℕ) (v : P.Occupied) :=
  Geometry.clip n (m * SphereScale.energy ℓ D (d * b)) (P.initialPacketCredit ℓ m v)

def initialTimeTokens (v : P.Occupied) :=
  D ^ 5 * P.collectorCount v + budget g * D ^ 2

variable (p : P.Kits K m (probes ℓ D) ε) (s : P.Occupied → Shape (probes ℓ D) b d)
    (sc : Scales g ℓ D T m b d)

theorem initial_energy_fits (n : ℕ) (v : P.Occupied) :
    Geometry.clip n (m * (SphereScale.energy ℓ D (d * b))) ((P.plant p s).energyCre m (SphereScale.energy ℓ D (d * b)) (2 * g) v) ≤
      P.initialEnergyTokens ℓ m n v := by
  let z := (P.plant p s).ledger m (SphereScale.energy ℓ D (d * b))
  have hsum : z.mobile v + z.collected v ≤ reserve D b d (probes ℓ D) m (SphereScale.energy ℓ D (d * b)) + m * P.packetEnergy v :=
    P.initial_sum p s (SphereScale.energy ℓ D (d * b)) v
  have h : (P.plant p s).energyCre m (SphereScale.energy ℓ D (d * b)) (2 * g) v ≤ P.initialPacketCredit ℓ m v := calc
    _ = (1 + 4 * g) * z.mobile v + z.collected v := by
      unfold Stage.energyCre Ledger.cost z
      ring_nf
    _ ≤ (1 + 4 * g) * (z.mobile v + z.collected v) := by
      rw [mul_add]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
    _ ≤ _ := Nat.mul_le_mul_left _ hsum
  unfold initialEnergyTokens Geometry.clip
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

include sc in
theorem initial_time_fits (v : P.Occupied) :
    (P.plant p s).timeCre m (SphereScale.energy ℓ D (d * b)) (D ^ 5) v ≤ P.initialTimeTokens v := by
  let z := P.plant p s
  have hz : z.tally m (fun c _ => c.clock) v = 0 := by
    apply Nat.eq_zero_of_le_zero
    calc
      _ ≤ (z.ledger m (SphereScale.energy ℓ D (d * b))).clock := single_le_sum (fun a _ => Nat.zero_le _) (mem_univ v)
      _ = 0 := P.plant_zero p s (SphereScale.energy ℓ D (d * b))
  have hs : (∑ e ∈ z.edges v, (z.ledger m (SphereScale.energy ℓ D (d * b))).seam e) ≤ budget g * D ^ 2 * m * (SphereScale.energy ℓ D (d * b)) := by
    have h := P.plant_local_energy p s sc.Rpos (SphereScale.energy ℓ D (d * b)) v
    have hr := sc.initial_bound
    have ha : ((∑ e ∈ z.edges v, (z.ledger m (SphereScale.energy ℓ D (d * b))).seam e : ℕ) : ℝ) ≤
        Input.initialEnergy D T b d (probes ℓ D) m (SphereScale.energy ℓ D (d * b)) := by
      exact (Nat.cast_le.mpr (Nat.le_add_left ..)).trans h
    have hb : (1 : ℝ) ≤ (1 + 4 * g : ℕ) := by exact_mod_cast (show 1 ≤ 1 + 4 * g by omega)
    have hb' := le_mul_of_one_le_left
      (show 0 ≤ Input.initialEnergy D T b d (probes ℓ D) m (SphereScale.energy ℓ D (d * b)) by unfold Input.initialEnergy; positivity) hb
    exact_mod_cast ha.trans (hb'.trans hr)
  have hm : 0 < m * (SphereScale.energy ℓ D (d * b)) := Nat.mul_pos sc.pos sc.Hpos
  have he : (∑ e ∈ z.edges v, (z.ledger m (SphereScale.energy ℓ D (d * b))).seam e / (2 * m * (SphereScale.energy ℓ D (d * b)))) ≤ budget g * D ^ 2 := by
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [sum_mul]
    have aux (e : P.grid.Seam) :
        (z.ledger m (SphereScale.energy ℓ D (d * b))).seam e / (2 * m * (SphereScale.energy ℓ D (d * b))) * (m * (SphereScale.energy ℓ D (d * b))) ≤ (z.ledger m (SphereScale.energy ℓ D (d * b))).seam e :=
      (Nat.mul_le_mul_left _ (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide))).trans
        (Nat.div_mul_le_self ..)
    exact (sum_le_sum fun e _ => aux e).trans (hs.trans_eq (mul_assoc ..))
  unfold Stage.timeCre initialTimeTokens
  change D ^ 5 * z.tally m (fun c _ => c.collected 1) v + z.tally m (fun c _ => c.clock) v +
    (∑ e ∈ z.edges v, (z.ledger m (SphereScale.energy ℓ D (d * b))).seam e / (2 * m * (SphereScale.energy ℓ D (d * b)))) ≤ _
  rw [P.plant_collector_cell p s m, hz, add_zero]
  exact Nat.add_le_add_left he _

include sc in
omit [Field F] in
theorem initial_energy_total (n : ℕ) :
    ((∑ v, P.initialEnergyTokens ℓ m n v : ℕ) : ℝ) * T ≤ 2 * budget g * ((n : ℝ) + 1) * W := by
  let E := P.initialEnergyTokens ℓ m n
  let raw := P.initialPacketCredit ℓ m
  have hn : (Fintype.card P.Occupied : ℝ) * D * T ≤ W := by
    simpa only [Occupied, Fintype.card_coe] using P.occupied
  have hW := (by positivity : (0 : ℝ) ≤ (Fintype.card P.Occupied : ℝ) * D * T).trans hn
  have hsum : (∑ v, raw v) =
      (1 + 4 * g) * (Fintype.card P.Occupied * reserve D b d (probes ℓ D) m (SphereScale.energy ℓ D (d * b)) + m*∑ v, P.packetEnergy v) := by
    simp only [raw, initialPacketCredit, ←mul_sum, sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul]
  have hraw : ((∑ v, raw v : ℕ) : ℝ) ≤ budget g * (m : ℝ) * (SphereScale.size ℓ D) * W := calc
    _ = ((1 + 4 * g : ℕ) : ℝ) * ((Fintype.card P.Occupied : ℝ) * reserve D b d (probes ℓ D) m (SphereScale.energy ℓ D (d * b)) +
        (m : ℝ) * (∑ v, (P.packetEnergy v : ℝ))) := by rw [hsum]; push_cast; ring
    _ ≤ ((1 + 4 * g : ℕ) : ℝ) * ((Fintype.card P.Occupied : ℝ) * reserve D b d (probes ℓ D) m (SphereScale.energy ℓ D (d * b)) +
        (m : ℝ) * (8 * W * T / (d * b : ℕ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [packetEnergy, Nat.cast_sum] using P.station_energy sc.Rpos
    _ ≤ _ := sc.global_bound _ W hn
  have round : (∑ v, E v) * (m * (SphereScale.energy ℓ D (d * b))) ≤ (n + 1) * (∑ v, raw v) := by
    rw [sum_mul, mul_sum]
    exact sum_le_sum fun v _ => Nat.div_mul_le_self ..
  have hdv : ((∑ v, E v : ℕ) : ℝ) * ((m : ℝ) * (SphereScale.energy ℓ D (d * b))) ≤ ((n : ℝ) + 1) * ((∑ v, raw v : ℕ) : ℝ) := by
    exact_mod_cast round
  have hclip := hdv.trans (mul_le_mul_of_nonneg_left hraw (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity))
  have ht : ((SphereScale.size ℓ D) : ℝ) * T ≤ 2 * ((SphereScale.energy ℓ D (d * b)) : ℝ) := calc
    _ ≤ ((SphereScale.size ℓ D) : ℝ) * (2 * (d * b * (SphereScale.size ℓ D)) : ℕ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sc.upper) (by positivity)
    _ = _ := by unfold SphereScale.energy; push_cast; ring
  apply le_of_mul_le_mul_right _ (mul_pos (Nat.cast_pos.mpr sc.pos) (Nat.cast_pos.mpr sc.Hpos))
  calc
    _ = (((∑ v, E v : ℕ) : ℝ) * ((m : ℝ) * (SphereScale.energy ℓ D (d * b)))) * T := by ring
    _ ≤ (((n : ℝ) + 1) * (budget g * (m : ℝ) * (SphereScale.size ℓ D) * W)) * T :=
      mul_le_mul_of_nonneg_right hclip (by positivity)
    _ = (budget g * ((n : ℝ) + 1) * W * (m : ℝ)) * (((SphereScale.size ℓ D) : ℝ) * T) := by ring
    _ ≤ (budget g * ((n : ℝ) + 1) * W * (m : ℝ)) * (2 * (SphereScale.energy ℓ D (d * b))) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

include p s sc in
theorem initial_time_total :
    ((∑ v, P.initialTimeTokens v : ℕ) : ℝ) * D * T ≤ 3 * (D : ℝ) ^ 5 * W := by
  have ht : budget g * D ^ 2 ≤ D ^ 5 := calc
    _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ (by have := sc.large; omega)
    _ = D ^ 3 := (pow_succ' D 2).symm
    _ ≤ _ := Nat.pow_le_pow_right sc.Dpos (by decide)
  have hn : (Fintype.card P.Occupied : ℝ) * D * T ≤ W := by
    simpa only [Occupied, Fintype.card_coe] using P.occupied
  have hc : (∑ v, P.collectorCount v) = (P.plant p s).collectors := by
    unfold Stage.collectors
    apply sum_congr rfl
    intro v _
    exact (P.plant_collector_cell p s 0 v).symm
  have htotal : (∑ v, P.initialTimeTokens v) ≤
      D ^ 5 * (2 * Fintype.card P.Occupied + Fintype.card {v // ¬P.mobile v}) := calc
    _ ≤ ∑ v : P.Occupied, (D ^ 5 * P.collectorCount v + D ^ 5) := by
      unfold initialTimeTokens
      exact sum_le_sum fun v _ => Nat.add_le_add_left ht _
    _ = _ := by
      rw [sum_add_distrib, ←mul_sum, hc, P.plant_collectors]
      simp only [sum_const, card_univ, Nat.nsmul_eq_mul]
      ring
  calc
    _ ≤ ((D ^ 5 * (2 * Fintype.card P.Occupied + Fintype.card {v // ¬P.mobile v}) : ℕ) : ℝ) * D * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htotal) (by positivity)) (by positivity)
    _ = (D : ℝ) ^ 5 * (2 * ((Fintype.card P.Occupied : ℝ) * D * T)+
        (Fintype.card {v // ¬P.mobile v} : ℝ) * D * T) := by push_cast; ring
    _ ≤ (D : ℝ) ^ 5 * (2 * W + W) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num)) P.immobile) (by positivity)
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Rounds Coloring Finset
open scoped Classical

variable {g ℓ D n w d e k : ℕ}

structure Quota (C h K : ℕ) (fixed : B w → Bool) (a : Blueprint w d e k) (c : Credits g ℓ D n) : Prop where
  count : D ^ 5 * a.count fixed ≤ c.time (Fin.last n)
  square : (n + 1) * a.square fixed ≤ 512 * (D * (n + 1) + c.power (Fin.last n) + 1) * K ^ 2
  mobile : a.mobile fixed ≤ 2 * C * (1 + a.count fixed) * D * (1 + h) ^ 2 * K
  large : ∀ i, fixed i = true → (a i).toll ≤ 2 * C * D * K
  small : ∀ i, fixed i = false → (a i).toll * D ^ ℓ ≤ K

private theorem scale_le (u T : ℕ) (hu : 0 < u) (h : u ≤ T) : T ≤ 2 * (T / u) * u := by
  have pos : 0 < T / u := Nat.div_pos h hu
  have he := Nat.lt_mul_div_succ T hu
  exact he.le.trans ((Nat.mul_le_mul_left u (show T / u + 1 ≤ 2 * (T / u) by omega)).trans_eq (mul_comm ..))

private theorem square_high (R f u K T n D y E : ℝ)
    (hf : 0 < f) (hT : 0 ≤ T) (hu : 0 < u) (hn : 0 ≤ n) (hD : 0 ≤ D) (hy : 0 ≤ y)
    (hK : T ≤ 2 * K * u) (he : (n + 1) * E ≤ (y + 1) * (f * T))
    (hs : R * u ^ 2 ≤ 128 * (T * E / f + D * T ^ 2)) :
    (n + 1) * R ≤ 512 * (D * (n + 1) + y + 1) * K ^ 2 := by
  have ha : (n + 1) * (T * E / f) ≤ (y + 1) * T ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hf]
    convert mul_le_mul_of_nonneg_left he hT using 1 <;> ring
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
  calc
    _ ≤ (n + 1) * (128 * (T * E / f + D * T ^ 2)) := by rw [mul_assoc]; gcongr
    _ ≤ 128 * (D * (n + 1) + y + 1) * T ^ 2 := by linarith only [ha]
    _ ≤ 128 * (D * (n + 1) + y + 1) * (2 * K * u) ^ 2 := by gcongr
    _ = _ := by ring

theorem Quota.make {T b l m u C h E : ℕ} (sc : SphereScale.Scales g ℓ D T m b l)
    (fixed : B w → Bool) (a : Blueprint w d e k) (c : Credits g ℓ D n)
    (hu : 0 < u) (ht : u ≤ T) (hE : clip n (m * SphereScale.energy ℓ D (l * b)) E ≤ c.power (Fin.last n))
    (count : D ^ 5 * a.count fixed ≤ c.time (Fin.last n))
    (square : (a.square fixed : ℝ) * u ^ 2 ≤ 128 * ((T : ℝ) * E / ((m : ℝ) * SphereScale.size ℓ D) + D * (T : ℝ) ^ 2))
    (mobile : a.mobile fixed * u ≤ C * (1 + a.count fixed) * D * T * (1 + h) ^ 2)
    (large : ∀ i, fixed i = true → (a i).toll * u ≤ C * D * T)
    (small : ∀ i, fixed i = false → (a i).toll * u * D ^ ℓ ≤ T) :
    Quota C h (T / u) fixed a c := by
  let K := T / u
  have hh : T ≤ 2 * K * u := scale_le u T hu ht
  have he : (n + 1) * E ≤ (c.power (Fin.last n) + 1) * ((m * SphereScale.size ℓ D) * T) := by
    refine (clip_high n E (Nat.mul_pos sc.pos sc.Hpos)).trans (Nat.mul_le_mul (Nat.succ_le_succ hE) ?_)
    rw [mul_assoc, mul_comm (SphereScale.size ℓ D)]
    exact Nat.mul_le_mul_left _ sc.smallH
  refine ⟨count, ?_, ?_, ?_, ?_⟩
  · have hf : 0 < (m : ℝ) * SphereScale.size ℓ D := mul_pos (Nat.cast_pos.mpr sc.pos) (Nat.cast_pos.mpr sc.apos)
    change (n + 1) * a.square fixed ≤ 512 * (D * (n + 1) + c.power (Fin.last n) + 1) * K ^ 2
    exact_mod_cast square_high (a.square fixed) _ u K T n D (c.power (Fin.last n)) E
      hf (by positivity) (Nat.cast_pos.mpr hu) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hh) (by exact_mod_cast he) square
  · apply Nat.le_of_mul_le_mul_right _ hu
    exact mobile.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)).trans_eq (by unfold K; ring))
  · intro i hi
    apply Nat.le_of_mul_le_mul_right _ hu
    exact (large i hi).trans ((Nat.mul_le_mul_left _ hh).trans_eq (by unfold K; ring))
  · intro i hi
    rw [Nat.le_div_iff_mul_le hu, mul_right_comm]
    exact small i hi

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Rounds Coloring Packing
open scoped Classical
variable {F : Type} {x y : Wire} {h w d e k u : ℕ}

structure Support (V : Type) (a : V → Blueprint w d e k) (fixed : V → B w → Bool)
    (Q : LocalTerm F x y h u) where
  addr : Q.diagram.V ↪ V × B w
  live : ∀ i, (a (addr i).1 (addr i).2).live = true
  frozen : ∀ i, Q.freeze.frozen i ↔ fixed (addr i).1 (addr i).2 = true
  charge : ∀ i, Q.charge i = ((a (addr i).1 (addr i).2).toll : ℝ) * u +
    Fintype.card {q // portEnd Q.diagram q = i}

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry.Support
open Rounds Coloring Packing Finset
open scoped Classical

private theorem sum_injection {A B : Type} [Fintype A] [Fintype B]
    (f : A ↪ B) (g : B → ℝ) (h : ∀ i, 0 ≤ g i) :
    (∑ i, g (f i)) ≤ ∑ j, g j := by
  rw [← sum_map univ f g]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h i)

variable {F V : Type} [Fintype V] {x y : Wire} {h w d e k u : ℕ}
  {a : V → Blueprint w d e k} {fixed : V → B w → Bool} {Q : LocalTerm F x y h u}
  (H : Support V a fixed Q)

abbrev cellTag (v : Q.diagram.V) := a (H.addr v).1 (H.addr v).2

private theorem lift (p : Q.diagram.V → Prop) [DecidablePred p] (b : Bool)
    (h : ∀ i, p i → fixed (H.addr i).1 (H.addr i).2 = b)
    (f : Outline d e k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i : {v // p v}, f (H.cellTag i.val)) ≤
      ∑ v, ∑ j, if fixed v j = b then f (a v j) else 0 := by
  let e := (Function.Embedding.subtype p).trans H.addr
  let r (i : V × B w) := if fixed i.1 i.2 = b then f (a i.1 i.2) else 0
  have h' (i : {v // p v}) : r (e i) = f (H.cellTag i.val) := ite_eq_left (h _ i.property)
  have ht := sum_injection e r (fun i => by unfold r; split; exact hf _; exact le_rfl)
  simp only [h', Fintype.sum_prod_type] at ht
  exact ht

include H in
theorem count : (Fintype.card Q.freeze.Fixed : ℝ) ≤ ∑ v, ((a v).count (fixed v) : ℝ) := by
  have h := H.lift Q.freeze.frozen true (fun i => (H.frozen i).mp)
    (fun i => if i.live then 1 else 0) (by intro i; positivity)
  have ha (i : Q.freeze.Fixed) : (H.cellTag i.val).live = true := H.live _
  simp only [ha, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  refine h.trans_eq (sum_congr rfl fun v _ => ?_)
  unfold Blueprint.count
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  cases (a v j).live <;> cases fixed v j <;> simp

theorem square : (∑ i : Q.freeze.Fixed, ((H.cellTag i.val).toll : ℝ) ^ 2) ≤
    ∑ v, ((a v).square (fixed v) : ℝ) := by
  have h := H.lift Q.freeze.frozen true (fun i => (H.frozen i).mp)
    (fun i => (i.toll : ℝ) ^ 2) (fun _ => sq_nonneg _)
  simpa only [Blueprint.square, Nat.cast_sum, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero] using h

theorem mobile : (∑ i : Q.freeze.Core, ((H.cellTag i.val).toll : ℝ)) ≤
    ∑ v, ((a v).mobile (fixed v) : ℝ) := by
  have h := H.lift (fun v => ¬ Q.freeze.frozen v) false
    (fun i hi => Bool.eq_false_iff.mpr (mt (H.frozen i).mpr hi))
    (fun i => (i.toll : ℝ)) (fun _ => Nat.cast_nonneg _)
  refine h.trans_eq (sum_congr rfl fun v _ => ?_)
  simp only [Blueprint.mobile, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  apply sum_congr rfl
  intro j _
  cases fixed v j <;> simp

theorem partial_square (f : Q.diagram.V → ℝ) :
    (∑ i : Q.freeze.Fixed, f i.val ^ 2) ≤ ∑ i, f i ^ 2 :=
  sum_injection (Function.Embedding.subtype _) (fun i => f i ^ 2) (fun _ => sq_nonneg _)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry.Support
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
open Coloring Finset Rounds
open scoped Classical
variable {V : Type} [Fintype V] {g ℓ D n w d e k C h T u : ℕ} {W : ℝ}

private theorem square_sum (T u W D b n K x y s r : ℝ)
    (ht : 0 ≤ T) (hu : 0 ≤ u) (hn : 0 ≤ n) (hd : 1 ≤ D) (hk : 0 ≤ K)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hT : K * u ≤ T)
    (hocc : x * D * T ≤ W) (hp : r * T ≤ 2 * b * (n + 1) * W) (hterm : y ≤ r + n * x)
    (hc : (n + 1) * s ≤ 512 * (x * (D * (n + 1)) + y + x) * K ^ 2) :
    s * u ^ 2 ≤ 512 * (2 * b + 2) * W * T := by
  have hsimple : x * T ≤ W := by
    simpa using (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hx) ht).trans hocc
  have hs : (x * (D * (n + 1)) + y + x) * T ≤ (n + 1) * (2 * b + 2) * W := by
    linarith only [mul_le_mul_of_nonneg_right hterm ht, hp,
      mul_le_mul_of_nonneg_left hocc (show 0 ≤ n + 1 by linarith),
      mul_le_mul_of_nonneg_left hsimple (show 0 ≤ n + 1 by linarith)]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < n + 1)
  calc
    _ ≤ 512 * (x * (D * (n + 1)) + y + x) * (K * u) ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg u)]
    _ ≤ 512 * (x * (D * (n + 1)) + y + x) * T ^ 2 := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hs ht]

private theorem count_sum (x y t D T W : ℝ) (hD : 0 < D) (hT : 0 ≤ T)
    (h : D ^ 5 * x ≤ y) (ht : y ≤ t) (hw : t * D * T ≤ 3 * D ^ 5 * W) : x * D * T ≤ 3 * W := by
  apply le_of_mul_le_mul_left _ (pow_pos hD 5)
  linarith only [mul_le_mul_of_nonneg_right (h.trans ht) (mul_nonneg hD.le hT), hw]

private theorem mobile_sum (m u c n k x y D T W : ℝ) (hD : 0 ≤ D) (hu : 0 ≤ u)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : k * u ≤ T)
    (h₁ : x * D * T ≤ W) (h₂ : y * D * T ≤ 3 * W) (h₃ : m ≤ 2 * c * (x + y) * D * (1 + n) ^ 2 * k) :
    m * u ≤ 8 * c * W * (1 + n) ^ 2 := calc
  _ ≤ 2 * c * (x + y) * D * (1 + n) ^ 2 * k * u := mul_le_mul_of_nonneg_right h₃ hu
  _ = 2 * c * (1 + n) ^ 2 * ((x + y) * D * (k * u)) := by ring
  _ ≤ 2 * c * (1 + n) ^ 2 * ((x + y) * D * T) := by gcongr
  _ ≤ 2 * c * (1 + n) ^ 2 * (4 * W) := by
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂]) (by positivity)
  _ = _ := by ring

def squareConstant (g : ℕ) := 512 * (2 * SphereScale.budget g + 2)

variable (a : V → Blueprint w d e k) (fixed : V → B w → Bool)

structure Totals (D T u C h g : ℕ) (W : ℝ) : Prop where
  count : (∑ v, ((a v).count (fixed v) : ℝ)) * D * T ≤ 3 * W
  square : (∑ v, ((a v).square (fixed v) : ℝ)) * u ^ 2 ≤ squareConstant g * W * T
  mobile : (∑ v, ((a v).mobile (fixed v) : ℝ)) * u ≤ 8 * C * W * (1 + (h : ℝ)) ^ 2

theorem totals {p : Fin n → V → V} {z : V → Credits g ℓ D n} {E M : V → ℕ}
    (hD : 0 < D) (hv : (Fintype.card V : ℝ) * D * T ≤ W)
    (hE : (∑ v, (E v : ℝ)) * T ≤ 2 * SphereScale.budget g * ((n : ℝ) + 1) * W)
    (hM : (∑ v, (M v : ℝ)) * D * T ≤ 3 * (D : ℝ) ^ 5 * W)
    (hcheck : Credits.Check p z E M) (hq : ∀ v, Quota C h (T / u) (fixed v) (a v) (z v)) :
    Totals a fixed D T u C h g W := by
  let K := T / u
  have ht : (K : ℝ) * u ≤ T := by exact_mod_cast Nat.div_mul_le_self T u
  let c v := (a v).count (fixed v)
  let s v := (a v).square (fixed v)
  let m v := (a v).mobile (fixed v)
  let t v := (z v).time (Fin.last n)
  let b v := (z v).power (Fin.last n)
  have hx : D ^ 5 * (∑ v, c v) ≤ ∑ v, t v := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => (hq i).count
  have hy : (n + 1) * (∑ v, s v) ≤ 512 * (Fintype.card V * (D * (n + 1)) + (∑ v, b v) + Fintype.card V) * K ^ 2 := by
    rw [←mul_assoc (Fintype.card V)]
    have hh := sum_le_sum fun v (_ : v ∈ univ) => (hq v).square
    simpa only [←sum_mul, ←mul_sum, sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one] using hh
  have hm : (∑ v, m v) ≤ 2 * C * (Fintype.card V+∑ v, c v) * D * (1 + h) ^ 2 * K := by
    have hh := sum_le_sum fun v (_ : v ∈ univ) => (hq v).mobile
    simpa only [←sum_mul, ←mul_sum, sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one] using hh
  have hc : (∑ v, (c v : ℝ)) * D * T ≤ 3 * W :=
    count_sum _ (∑ v, (t v : ℝ)) _ _ _ _ (Nat.cast_pos.mpr hD) (by positivity)
      (by exact_mod_cast hx) (by exact_mod_cast hcheck.final.2) hM
  refine ⟨hc, ?_, ?_⟩
  · unfold squareConstant
    push_cast
    apply square_sum T u W D _ n K (Fintype.card V) (∑ v, (b v : ℝ)) _ (∑ v, (E v : ℝ))
      (by positivity) (by positivity) (by positivity) (by exact_mod_cast hD) (by positivity)
      (by positivity) (by positivity) ht hv hE
    · exact_mod_cast hcheck.final.1
    · exact_mod_cast hy
  · apply mobile_sum _ _ _ _ K _ _ _ _ _ (Nat.cast_nonneg D) (by positivity)
      (by positivity) (by positivity) (by positivity) ht hv hc
    exact_mod_cast hm

end OAI.LinearAlgebra.MatrixExponent.Sphere.Geometry
end
end

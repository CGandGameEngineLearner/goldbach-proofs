import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book049
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book051
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}

namespace Scheme.Posting
variable {S : Scheme F} {w : S.format.obj} (p : S.Posting w G)

theorem end_zero (j : G.diagram.End) : (p.toSeating.ends j).1.1.2.2 = 0 := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.diagram.portEquiv.surjective j
  rw [p.toSeating.ends_at]
  exact congrArg (fun x => x.2.2) (p.vertex_eq v)

theorem boundary_zero (j : slots x ⊕ slots y) : (p.toPresentation.boundary j).val.1.1.2.2 = 0 := by
  cases j <;> exact p.end_zero _

end Scheme.Posting

namespace Attachment.Relocation.Moves
variable [Fintype T] {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

include h move in
private theorem previous_cases {j : (Scheme.Span (scheme (A.transport Y k)))} {w : A.scheme.Span} (he : R.previous r M j = some w) :
    (∃ i, j = ((A.transport Y k)).fromCore ((p.post.toPresentation.boundary) i).val.1 ∧ w = A.fromCore ((q.core.post.toPresentation.boundary) i).val.1) ∨
    (∃ t l, j = (frozen p slot t, A.outer Y l) ∧ w = (q.pres.vertex (.inr t), l)) := by
  rcases j with ⟨⟨v, c, d⟩, z⟩
  by_cases hd : d = 0
  · subst d
    simp only [previous, ↓reduceIte] at he
    by_cases hz : z ∈ Set.range (A.inner Y)
    · obtain ⟨l, rfl⟩ := hz
      rw [(A.inner Y).injective.extend_apply] at he
      let x : Y.scheme.Span := ((v, c, 0), l)
      have hx : (M.read x).isSome := by
        by_contra! hn
        have he' : (M.previous x).map A.fromCore = some w := he
        cases hm : M.read x <;> simp [Trail.Move.previous, hm] at he' hn
      obtain ⟨i, hi⟩ := move.active _ hx
      change (M.previous x).map A.fromCore = some w at he
      rw [← hi, (move.mapped i).1] at he
      exact .inl ⟨i, congrArg ((A.transport Y k)).fromCore hi.symm, (Option.some.inj he).symm⟩
    · rw [Function.extend_apply' _ _ _ hz] at he
      cases he
  · simp only [previous, ite_eq_right hd] at he
    by_cases hz : z ∈ Set.range (A.outer Y)
    · obtain ⟨l, rfl⟩ := hz
      rw [(A.outer Y).injective.extend_apply] at he
      obtain ⟨i, hi, hw⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨t, rfl⟩ := R.active q _ _ hi
      exact .inr ⟨t, l, Prod.ext ((R.kept_iff q p slot h _ t).mp hi) rfl, hw.symm⟩
    · rw [Function.extend_apply' _ _ _ hz] at he
      cases he

private theorem separate (t : T) (l : B A.e) (x : D.scheme.Span) :
    (q.pres.vertex (.inr t), l) ≠ A.fromCore x := by
  rw [q.frozen]
  exact fun he => q.positive t (congrArg (fun y => y.1.2.2) he)

include h move in
theorem previous_inner (i : slots x ⊕ slots y) (j : (Scheme.Span (scheme (A.transport Y k)))) :
    R.previous r M j = some (A.fromCore ((q.core.post.toPresentation.boundary) i).val.1) ↔ j = ((A.transport Y k)).fromCore ((p.post.toPresentation.boundary) i).val.1 := by
  constructor
  · intro he
    rcases h.previous_cases move he with ⟨u, rfl, hu⟩ | ⟨t, l, _, ht⟩
    · have hs : ((q.core.post.toPresentation.boundary) i).val.1 = ((q.core.post.toPresentation.boundary) u).val.1 := by
        have h₁ := congrArg (fun t => t.1.1) hu
        have h₂ := congrArg (fun t => t.1.2.1) hu
        have h₃ := (q.core.post.boundary_zero i).trans (q.core.post.boundary_zero u).symm
        exact Prod.ext (Prod.ext h₁ (Prod.ext h₂ h₃)) (A.coreSpan.injective (congrArg Prod.snd hu))
      exact congrArg ((A.transport Y k)).fromCore (move.same hs).symm
    · exact (separate t l _ ht.symm).elim
  · rintro rfl
    rw [R.previous_core _ _ _ (p.post.boundary_zero i), (move.mapped i).1]
    rfl

include h move in
theorem previous_outer (t : T) (l : B A.e) (j : (Scheme.Span (scheme (A.transport Y k)))) :
    R.previous r M j = some (q.pres.vertex (.inr t), l) ↔ j = (frozen p slot t, A.outer Y l) := by
  constructor
  · intro he
    rcases h.previous_cases move he with ⟨i, _, hi⟩ | ⟨w, z, rfl, eqw⟩
    · exact (separate t l _ hi).elim
    · obtain ⟨hv, rfl⟩ := Prod.mk.inj eqw
      rw [Sum.inr.inj (q.pres.vertex.injective hv)]
  · rintro rfl
    rw [R.previous_frozen r M (frozen p slot t) l (h.positive t), h.kept_at]
    rfl

end Attachment.Relocation.Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}

namespace Relocation
variable {live : B Y.scheme.m → B Y.scheme.h → Bool} {M : Trail.Move D.scheme Y.scheme m}

theorem peer_pin (j : ((scheme (A.transport Y k))).Pin (rows (A.transport Y k) (R.write r s live (R.links r s M)))) :
    ((scheme (A.transport Y k))).peer (rows (A.transport Y k) (R.write r s live (R.links r s M))) j.1 = ((R.links r s M) j.1).2.map (resolve s j.1.1) := by
  rw [peer_at, ite_eq_left (Nat.zero_lt_of_lt j.2.isLt)]

def Hops (s : Y.format.obj) (j l : ((scheme (A.transport Y k))).Span) : Prop := ∃ i, resolve s j.1 i = l

private theorem hops (full : Y.full = true) (c t : H.V × Cell Y.scheme.h) (ht : t.1 ∈ H.N c.1)
    (eq : c.2 = t.2) {j l : ((scheme (A.transport Y k))).Span}
    (hj : (j.1.1, j.1.2.1) = (p.post.host c.1, p.post.block c.2))
    (hl : (l.1.1, l.1.2.1) = (p.post.host t.1, p.post.block t.2)) : Hops s j l := by
  have hn : t.1 ∈ Y.adj H c.1 := by simpa only [Template.adj, full, ↓reduceIte] using ht
  obtain ⟨n, he, _⟩ := (p.edge _ _).mp hn
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hj
  obtain ⟨h₃, h₄⟩ := Prod.mk.inj hl
  refine ⟨(n, l.1.2.2, l.2), ?_⟩
  simp only [resolve, h₁, h₂, eq, he, ← h₃, ← h₄, Prod.mk.eta]

namespace Moves
variable (h : R.Moves q p slot) (ok : WriteActive p live)
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

include move in
theorem old_outer (i : Border.Ends a b x y) (j : ((scheme (A.transport Y k))).Span) :
    R.previous r M j = some ((q.pres.toSeating.ends) (Z.outerEnd G.diagram i)).1 ↔ j = ((Scheme.Seating.ends (h.seating ok (R.links r s M))) (Z.outerEnd H.diagram i)).1 := by
  rw [(h.outer_end ok (R.links r s M) i).1]
  have hw := q.outer_end i
  conv_lhs => rhs; arg 1; rw [← Prod.mk.eta (p := ((q.pres.toSeating.ends) (Z.outerEnd G.diagram i)).1), hw]
  exact h.previous_outer move _ _ _

include move in
theorem old_inner (i : slots x ⊕ slots y) (j : ((scheme (A.transport Y k))).Span) :
    R.previous r M j = some ((q.pres.toSeating.ends) (Z.coreEnd G.diagram (boundaryEnd G.diagram i))).1 ↔
      j = ((Scheme.Seating.ends (h.seating ok (R.links r s M))) (Z.coreEnd H.diagram (boundaryEnd H.diagram i))).1 := by
  rw [(q.core_end _).1, (h.core_end ok (R.links r s M) _).1]
  have hh := h.previous_inner move i j
  cases i <;> exact hh

theorem tether_hops (full : Y.full = true) (i : slots x ⊕ slots y) :
    let c := ((Scheme.Seating.ends (h.seating ok (R.links r s M))) (Z.coreEnd H.diagram (boundaryEnd H.diagram i))).1
    let t := ((Scheme.Seating.ends (h.seating ok (R.links r s M))) (Z.outerEnd H.diagram (Border.other i))).1
    Hops s c t ∧ Hops s t c := by
  intro c t
  let v := H.units.place (portEnd H.diagram i)
  let w := H.park (L.tensor i)
  have hv : (c.1.1, c.1.2.1) = (p.post.host v.1, p.post.block v.2) := by
    have ht (j : H.diagram.End) : (p.post.toSeating.ends j).1.1 = p.post.vertex (H.diagram.station j) := by
      obtain ⟨⟨u, z⟩, rfl⟩ := H.diagram.portEquiv.surjective j
      rw [p.post.toSeating.ends_at, H.diagram.station_port]
      rfl
    unfold c
    rw [(h.core_end ok (R.links r s M) _).1]
    simp only [fromCore, ht, station_boundary, p.post.vertex_eq]
    rfl
  have hw : (t.1.1, t.1.2.1) = (p.post.host w.1, p.post.block w.2) := by
    unfold t
    rw [(h.outer_end ok (R.links r s M) _).1, Z.owner_other, ← q.tether]
    rfl
  obtain ⟨_, he, hn⟩ := H.tether i
  exact ⟨hops full v w hn he hv hw, hops full w v (H.ns _ _ hn) he.symm hw hv⟩

end Moves
end Relocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation.Moves
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

include move in
private theorem forward {i j : H.diagram.End}
    (hp : Y.scheme.Joins s.1 ((p.post.toSeating.ends) i) ((p.post.toSeating.ends) j)) :
    ((scheme (A.transport Y k))).Joins (rows (A.transport Y k) (R.write r s live (R.links r s M))) ((Scheme.Seating.ends (h.seating ok (R.links r s M))) (Z.coreEnd H.diagram i)) ((Scheme.Seating.ends (h.seating ok (R.links r s M))) (Z.coreEnd H.diagram j)) ∧
      ((scheme (A.transport Y k))).direction (rows (A.transport Y k) (R.write r s live (R.links r s M))) ((Scheme.Seating.ends (h.seating ok (R.links r s M))) (Z.coreEnd H.diagram i)).1 = Y.scheme.direction s.1 ((p.post.toSeating.ends) i).1 := by
  have hn : M.previous ((p.post.toSeating.ends) i).1 = none := by
    cases he : M.read ((p.post.toSeating.ends) i).1 with
    | none => rw [Trail.Move.previous, he]; rfl
    | some x =>
      obtain ⟨t, ht⟩ := move.active _ (show (M.read ((p.post.toSeating.ends) i).1).isSome = true by rw [he]; rfl)
      have hh := (p.post.toPresentation.boundary t).property
      rw [ht, hp.1] at hh
      cases hh
  obtain ⟨hd, he⟩ := R.firstStage r s M _ (p.post.end_zero i) hn
  have hi := h.core_end ok (R.links r s M) i
  have hj := h.core_end ok (R.links r s M) j
  refine ⟨⟨?_, hi.2.trans (hp.2.trans hj.2.symm)⟩, ?_⟩
  · rw [peer_pin, hi.1, hj.1, he, hp.1]
    rfl
  · rw [R.direction_at, hi.1]
    exact hd

include move in
theorem core_bond (j : H.diagram.E) :
    ((h.seating ok (R.links r s M))).Bond (.inl (.inr (.inl j))) (.inr (.inr (.inl j))) := by
  have hp := p.post.internal j
  have a := h.forward ok move hp
  have b := h.forward ok move (hp.symm p.post.proper)
  have hd (t : Bool) : Y.scheme.direction s.1 ((p.post.toSeating.ends) (cond t (.inr (.inr j)) (.inl (.inr j)))).1 = t := by
    obtain ⟨⟨i, l⟩, rfl⟩ := H.units.bits.symm.surjective j
    change Y.scheme.direction s.1 ((p.post.toSeating.ends) (Scheme.endBit H i t l)).1 = t
    rw [(p.post.ordered i t l).1, p.post.dir]
  exact ⟨a.1, b.1, a.2.trans (hd false), b.2.trans (hd true)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation.Moves
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment

open Coloring Packing
open scoped Classical

variable {k N ℓ : ℕ}

private def seats (s : Finset (B k)) (h : s.card ≤ N) : s ↪ Fin N :=
  s.equivFin.toEmbedding.trans (Fin.castLEEmb h)

private def save (N : ℕ) (s : Finset (B k)) (f : B k → B ℓ) : Fin N → B ℓ :=
  if h : s.card ≤ N then Function.extend (seats s h) (fun i => f i.val) (fun _ => 0) else fun _ => 0

private def loadSeats (s : Finset (B k)) (f : Fin N → B ℓ) (i : B k) : B ℓ :=
  if h : s.card ≤ N ∧ i ∈ s then f (seats s h.1 ⟨i, h.2⟩) else 0

private theorem load_save (s : Finset (B k)) (f : B k → B ℓ) (h : s.card ≤ N)
    (hz : ∀ i ∉ s, f i = 0) (i : B k) : loadSeats s (save N s f) i = f i := by
  by_cases hi : i ∈ s
  · simp only [loadSeats, dite_eq_left (And.intro h hi), save, dite_eq_left h]
    exact (seats s h).injective.extend_apply _ _ _
  · simp [loadSeats, hi, hz i hi]

variable {F : Type} {D : Template F} (A : Attachment D) (Y : Template F) (k N : ℕ)

abbrev shortRecord :=
  Format.pair (.addr Y.scheme.ℓ) (.pair (Fmt.pi (fun _ : Fin N => Format.addr A.ℓ))
    (.vec k (.pair (.pair .bit (.addr A.k)) (.vec (A.spanBits Y) (A.contact Y k)))))

theorem short_width :
    (A.shortRecord Y k N).width = Y.scheme.ℓ + N * A.ℓ +
      2 ^ k * (1 + A.k + 2 ^ (A.spanBits Y) * (2 + Y.scheme.d + k + A.spanBits Y)) := by
  simp only [shortRecord, contact, endpoint, Format.width_pair, Format.width_addr,
    Format.width_vec, Fmt.width_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Format.width_bit]
  ring

private def storeRow (r : (A.record Y k).obj) : (A.shortRecord Y k N).obj :=
  (r.1, save N (occupiedSeats fun j => (r.2 j).1.1) (fun j => (r.2 j).1.2.1),
   fun j => (((r.2 j).1.1, (r.2 j).1.2.2), (r.2 j).2))

private def readRow (r : (A.shortRecord Y k N).obj) : (A.record Y k).obj :=
  (r.1, fun j => (((r.2.2 j).1.1, loadSeats (occupiedSeats fun j => (r.2.2 j).1.1) r.2.1 j,
    (r.2.2 j).1.2), (r.2.2 j).2))

def fitsRow (r : (A.record Y k).obj) : Prop :=
  let s := occupiedSeats fun j => (r.2 j).1.1
  s.card ≤ N ∧ ∀ j ∉ s, (r.2 j).1.2.1 = 0

private theorem read_store (r : (A.record Y k).obj) (h : A.fitsRow Y k N r) :
    A.readRow Y k N (A.storeRow Y k N r) = r := by
  refine Prod.ext rfl (funext fun j => Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl)
  exact load_save _ _ h.1 h.2 j

def writeShort :=
  (A.shortRecord Y k N).serial ∘ A.storeRow Y k N ∘ (A.record Y k).serial.symm

def readShort :=
  (A.record Y k).serial ∘ A.readRow Y k N ∘ (A.shortRecord Y k N).serial.symm

variable [Field F]

abbrev shrink : Attachment Y := (A.transport Y k).recode (A.shortRecord Y k N).width (A.readShort Y k N)

def shorten (r : (A.transport Y k).format.obj) : (A.shrink Y k N).format.obj :=
  (r.1, fun i j => A.writeShort Y k N (r.2 i j))

def Sparse (r : (A.transport Y k).format.obj) : Prop :=
  ∀ i j, A.fitsRow Y k N ((A.record Y k).serial.symm (r.2 i j))

variable {A Y k N} {r : (A.transport Y k).format.obj}

theorem Sparse.restore (h : A.Sparse Y k N r) :
    r.2 = fun i j => A.readShort Y k N ((A.shorten Y k N r).2 i j) := by
  funext i j
  simp only [shorten, readShort, writeShort, Function.comp_apply, Equiv.symm_apply_apply,
    read_store _ _ _ _ _ (h i j), Equiv.apply_symm_apply]

variable {T : Type} [Fintype T] {x y a b : Wire} {u : ℕ} {L : Fringe x y T}
  {G : HostNet F L Y.scheme.h u} {Z : Border F T a b x y}

def Encloses.shrink (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (A.shrink Y k N).Encloses (A.shorten Y k N r) G Z := q.recode h.restore

@[simp] theorem Encloses.shrink_core (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (q.shrink h).core = q.core := q.recode_core h.restore

@[simp] theorem Encloses.shrink_vertex (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (q.shrink h).pres.vertex = q.pres.vertex := q.recode_vertex h.restore

@[simp] theorem Encloses.shrink_slot (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (q.shrink h).slot = q.slot := q.recode_slot h.restore

theorem Relocation.sparse (R : A.Relocation Y k) {src : A.format.obj} {s : Y.format.obj}
    {live : B Y.scheme.m → B Y.scheme.h → Bool} {links : A.Links Y k}
    (q : (A.transport Y k).Encloses (R.write src s live links) G Z)
    {δ : ℝ} (hd : 0 < δ) (charge : ∀ t, δ ≤ L.scale * L.charge t)
    (bound : ∀ v i, G.load v i ≤ (N : ℝ) * δ) :
    A.Sparse Y k N (R.write src s live links) := by
  intro i j
  refine ⟨q.slot_count hd charge bound i j, ?_⟩
  simp only [write, Equiv.symm_apply_apply, localRecord]
  intro t ht
  change (R.origin src live (i, j, t)).2.1 = 0
  by_cases hzero : t = 0
  · simp [origin, hzero]
  have hoff : (R.origin src live (i, j, t)).1 ≠ true := by
    intro h
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero, h⟩)
  unfold origin at hoff ⊢
  cases he : R.kept src (i, j, t) <;> simp [hzero, he] at hoff ⊢

namespace Data
variable (s : (A.transport Y k).Data a b u) (h : A.Sparse Y k N s.raw)

def shrink : (A.shrink Y k N).Data a b u :=
  ⟨s.T, s.a, s.b, s.L, s.G, s.Z, A.shorten Y k N s.raw, s.q.shrink h⟩

theorem shrink_fits {t : ℕ} (fit : s.Fits t) : (s.shrink h).Fits t :=
  recode_fits h.restore fit

theorem shrink_data {t : ℕ} (fit : s.Fits t) (i : Val a) (j : Val b) :
    (s.shrink h).data (s.shrink_fits h fit) i j = s.data fit i j :=
  s.q.recode_store h.restore fit i j

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment

open Coloring

variable {F : Type} [Field F] {D : Template F}
  (A : Attachment D) (Y : Template F) (k N : ℕ)

def shrinkWidth := (A.transport Y k).ℓ + (A.shrink Y k N).ℓ

def shrinkGate :=
  weightTable (A := .addr (A.transport Y k).ℓ) (D := .addr (A.shrink Y k N).ℓ)
    (A.writeShort Y k N) (fun _ => (1 : F))

theorem shrink_arity : wd (A.shrinkGate Y k N).1 + wd (A.shrinkGate Y k N).2.1 = A.shrinkWidth Y k N := by
  simp only [shrinkGate, shrinkWidth, weightTable, lookup, wd_word, Format.width_addr]

def shortenCost :=
  4 * Y.format.width + 2 ^ Y.scheme.m * (2 ^ Y.scheme.h * (1 + A.shrinkWidth Y k N))

def shrinkCost (x y : Wire) (height : ℕ) :=
  A.shortenCost Y k N + 4 * (payload x y height Y.scheme.m).width

variable {A Y k N} {u v : ℕ} {L : Set (Table F)}
  (hu : 3 ≤ u) (hf : A.shrinkWidth Y k N ≤ u) (hl : A.shrinkGate Y k N ∈ L)

include hu hf hl

theorem shorten_net : Map F u L (A.transport Y k).format (A.shrink Y k N).format
    (A.shorten Y k N) (A.shortenCost Y k N) := by
  let X := Format.addr (A.transport Y k).ℓ
  let W := Format.addr (A.shrink Y k N).ℓ
  have he : X.width + W.width = A.shrinkWidth Y k N := by
    rw [Format.width_addr, Format.width_addr]
    rfl
  have row : Map F u L X W (A.writeShort Y k N) (1 + A.shrinkWidth Y k N) := by
    rw [← he, ← add_assoc]
    exact Kernel.lookup (he.le.trans hf) hl
  have codes := Map.vec (t := Y.scheme.m) _ (fun _ => Map.vec (t := Y.scheme.h) _ (fun _ => row))
  exact (Map.circuit hu (Circuit.id F Y.format)).par codes

theorem shrink_frames {x y : Wire} {height : ℕ}
    {P : (A.transport Y k).Data x y v → Prop} {Q : (A.shrink Y k N).Data x y v → Prop}
    (hs : ∀ s, P s → A.Sparse Y k N s.raw)
    (hq : ∀ s (h : P s), Q (s.shrink (hs s h))) :
    Transforms F u L ((A.transport Y k).frame x y v height P) ((A.shrink Y k N).frame x y v height Q)
      (A.shrinkCost Y k N x y height) := by
  let X := (A.transport Y k).frame x y v height P
  let W := (A.shrink Y k N).frame x y v height Q
  let send (s : X.state) : W.state :=
    ⟨s.val.shrink (hs s.val s.property.1), hq s.val s.property.1,
      s.val.shrink_fits (hs s.val s.property.1) s.property.2⟩
  have net := (shorten_net hu hf hl).par (Map.circuit hu (Circuit.id F (payload x y height Y.scheme.m)))
  refine Transforms.of_map _ send net (fun _ => rfl) (fun s i j => Prod.ext rfl ?_)
  exact (s.val.shrink_data (hs s.val s.property.1) s.property.2 i j).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) {k p : ℕ}

structure Source (p : ℕ) where
  hop : B p
  block : B D.scheme.h
  seat : B A.k
  label : B A.ℓ

abbrev Key (p : ℕ) := A.Source p × B A.e

variable (self : B p) (x : (A.bundle Y k p).obj)

def frozen (j : B k) : Option (A.Source p) :=
  let w := x.1.2.2.2 j
  let z := x.2 (request Y k (.inr j))
  if w.1 = true ∧ A.live z w.2.2 = true ∧ w.2.2 ≠ 0 then some ⟨self, w.2.1, w.2.2, z⟩ else none

def coreKey (j : B Y.scheme.e) : Option (A.Key p) :=
  let w := x.1.2.2.1 j
  let z := x.2 (request Y k (.inl j))
  if w.1 then some (⟨w.2.1, w.2.2.1, 0, z⟩, A.coreSpan w.2.2.2.2) else none

def key (i : B k) (j : B (A.spanBits Y)) : Option (A.Key p) :=
  if i = 0 then Function.extend (A.inner Y) (A.coreKey x) (fun _ => none) j
  else Function.extend (A.outer Y) (fun t => (A.frozen self x i).map (fun s => (s, t))) (fun _ => none) j

def memberAt (i : B k) : A.member.obj :=
  if i = 0 then (x.1.2.1, 0, 0)
  else (A.frozen self x i).elim (false, 0, 0) (fun t => (true, t.label, t.seat))

namespace Query
variable {A} (q : Query A Y k p) (self : B p) (i : B Y.scheme.m) (j : B Y.scheme.h)

def relocate (o : A.Source p) : A.scheme.Vtx := (q.M.nav i o.hop, o.block, o.seat)

def name (w : A.Key p) : A.scheme.Span := (q.relocate i w.1, w.2)

def letter (j : A.scheme.Vtx) := q.old.2 j.1 j.2.1

theorem frozen_eq (hs : q.M.nav i self = q.R.parent i) (l : B k) :
    (A.frozen self (q.received self i j) l).map (fun w => (q.relocate i w, w.label)) =
      (q.R.kept q.old (i, j, l)).map (fun v => (v, q.letter v)) := by
  have key : ((q.received self i j)).1.2.2.2 l = A.tag (q.R.prev i j l) := rfl
  unfold frozen Relocation.kept Relocation.back
  rw [key]
  cases hw : q.R.prev i j l with
  | none => simp [tag]
  | some w =>
    rw [q.answer_slot self i j hs l w hw]
    simp only [tag, true_and, Option.map_some]
    by_cases h : A.live (q.old.2 (q.R.parent i) w.1) w.2 = true ∧ w.2 ≠ 0
    · simp [h.1, h.2, hs, relocate, letter]
      exact ⟨w.1, w.2, ⟨rfl, h⟩, rfl, rfl⟩
    · simp [h]
      exact fun u => not_ne_iff.mp (fun v => h ⟨u, v⟩)

theorem core_eq (l : B Y.scheme.e) :
    (A.coreKey (q.received self i j) l).map (fun w => (q.name i w, w.1.label)) =
      ((q.M.previous ((i, j, 0), l)).map A.fromCore).map (fun w => (w, q.letter w.1)) := by
  have key : ((q.received self i j)).1.2.2.1 l = Trail.point D.scheme (q.M.read ((i, j, 0), l)) := rfl
  unfold coreKey Trail.Move.previous
  rw [key]
  cases hw : q.M.read ((i, j, 0), l) with
  | none => rfl
  | some w => rw [q.answer_core self i j l w hw]; rfl

variable [Field F] (hs : q.M.nav i self = q.R.parent i)

include hs in
theorem key_eq (t : B k) (l : B (A.spanBits Y)) :
    (A.key self (q.received self i j) t l).map (fun w => (q.name i w, w.1.label)) =
      (q.R.previous q.old q.M ((i, j, t), l)).map (fun w => (w, q.letter w.1)) := by
  unfold key Relocation.previous
  by_cases ht : t = 0
  · simp only [ht, ite_true]
    by_cases h : l ∈ Set.range (A.inner Y)
    · obtain ⟨v, rfl⟩ := h
      erw [(A.inner Y).injective.extend_apply, (A.inner Y).injective.extend_apply]
      exact q.core_eq self i j v
    · erw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]; rfl
  · simp only [ht, ite_false]
    by_cases h : l ∈ Set.range (A.outer Y)
    · obtain ⟨v, rfl⟩ := h
      erw [(A.outer Y).injective.extend_apply, (A.outer Y).injective.extend_apply]
      have hh := congrArg (Option.map (fun z : A.scheme.Vtx × B A.ℓ => ((z.1, v), z.2)))
        (q.frozen_eq self i j hs t)
      simp only [Option.map_map] at hh ⊢
      exact hh
    · erw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]; rfl

omit [Field F] in
include hs in
theorem member_eq (t : B k) : A.memberAt self (q.received self i j) t = q.R.origin q.old q.active (i, j, t) := by
  unfold memberAt Relocation.origin
  by_cases ht : t = 0
  · rw [ite_eq_left ht, ite_eq_left ht]; rfl
  · rw [ite_eq_right ht, ite_eq_right ht]
    have hh := q.frozen_eq self i j hs t
    cases h : A.frozen self (q.received self i j) t <;> cases h' : q.R.kept q.old (i, j, t)
    all_goals simp only [h, h', Option.map_none, Option.map_some, Option.some.injEq] at hh
    · rfl
    · cases hh
    · cases hh
    · exact congrArg (fun z : A.scheme.Vtx × B A.ℓ => (true, z.2, z.1.2.2)) hh

end Query
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

abbrev Review := Inspect.Row D.scheme.d Y.scheme.d p (A.bundle Y k p)

variable {A Y k p}

def Query.review (q : A.Query Y k p) (self : B p) (i : B Y.scheme.m) (j : B Y.scheme.h) : (A.Review Y k p).obj :=
  (Alias.mask ((fun t => D.nav q.old.1 (q.M.nav i t)), (fun t => q.M.nav (Y.nav q.fresh i t))),
    q.received self i j, fun t => q.received self (Y.nav q.fresh i t) j)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing Coloring BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p : ℕ}
    (self : B p) (x : (A.Review Y k p).obj)

abbrev OldEnd (A : Attachment D) := B D.scheme.d × B A.k × B A.e

def detect (w : A.Source p) (dst : A.OldEnd) (t : (A.endpoint Y k).obj) : Bool :=
  match A.key self (x.2.2 t.1) t.2.1 t.2.2 with
  | none => false
  | some u => x.1 w.hop dst.1 t.1 u.1.hop && decide ((u.1.block, u.1.seat, u.2) = (w.block, dst.2))

def contactAt (v : B k) (j : B (A.spanBits Y)) : Bool × Option (A.endpoint Y k).obj :=
  match A.key self x.2.1 v j with
  | none =>
    let r := Y.scheme.decode x.2.1.1.1
    Function.extend (A.inner Y) (fun t =>
      (r.direction 0 t, (r.peer 0 t).map (fun p => (p.1, 0, A.inner Y p.2.2)))) (fun _ => (false, none)) j
  | some w =>
    let r := A.decode w.1.label
    (r.direction w.1.seat w.2, (r.peer w.1.seat w.2).bind (fun dst => Relocation.seek (detect self x w.1 dst)))

def rebuild : (A.record Y k).obj :=
  (x.2.1.1.1, fun j => (A.memberAt self x.2.1 j, fun l => A.point Y k (contactAt self x j l)))

namespace Query
variable (q : Query A Y k p) (self : B p) (hs : ∀ i, q.M.nav i self = q.R.parent i)
    (i : B Y.scheme.m) (j : B Y.scheme.h)

include hs in
theorem previous_eq (v : B k) (l : B (A.spanBits Y)) :
    q.R.previous q.old q.M ((i, j, v), l) = (A.key self (q.received self i j) v l).map (q.name i) := by
  have h := congrArg (Option.map Prod.fst) (q.key_eq self i j (hs i) v l)
  simpa only [Option.map_map, Function.comp_def, Option.map_id'] using h.symm

def remote (w : A.Source p) (dst : A.OldEnd) : A.scheme.Span :=
  ((D.nav q.old.1 (q.M.nav i w.hop) dst.1, w.block, dst.2.1), dst.2.2)

include hs in
theorem detect_eq (w : A.Source p) (dst : A.OldEnd) (v : B k) (t : (A.endpoint Y k).obj) :
    detect self (q.review self i j) w dst t =
      decide (q.R.previous q.old q.M (Relocation.resolve q.fresh (i, j, v) t) = some (q.remote i w dst)) := by
  unfold Relocation.resolve
  rw [q.previous_eq self hs]
  unfold detect review
  dsimp only
  cases A.key self (q.received self (Y.nav q.fresh i t.1) j) t.2.1 t.2.2 with
  | none => simp
  | some u =>
    obtain ⟨h, s, l⟩ := dst
    apply Bool.eq_iff_iff.mpr
    simp only [Alias.mask, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, Option.map_some,
      Option.some.injEq, name, relocate, remote]
    tauto

include hs in
theorem contact_eq (v : B k) (l : B (A.spanBits Y)) :
    contactAt self (q.review self i j) v l = q.R.links q.old q.fresh q.M ((i, j, v), l) := by
  unfold contactAt Relocation.links
  have hk := q.key_eq self i j (hs i) v l
  have hr := q.previous_eq self hs i j v l
  rw [hr] at hk ⊢
  change (match A.key self (q.received self i j) v l with | none => _ | some t => _) = _
  cases h : A.key self (q.received self i j) v l with
  | none => rfl
  | some w =>
    simp only [h, Option.map_some, Option.some.injEq] at hk
    have hv : w.1.label = q.letter (q.name i w).1 := congrArg Prod.snd hk
    let r := A.decode w.1.label
    have hd : A.scheme.direction (A.rows q.old) (q.name i w) = r.direction w.1.seat w.2 :=
      congrArg (fun t => (A.decode t).direction w.1.seat w.2) hv.symm
    have hp : A.scheme.peer (A.rows q.old) (q.name i w) =
        (r.peer w.1.seat w.2).map (q.remote i w.1) :=
      congrArg (fun t => ((A.decode t).peer w.1.seat w.2).map (q.remote i w.1)) hv.symm
    simp only [Option.map_some, hd, hp]
    refine Prod.ext ?_ ?_
    · rfl
    change (r.peer w.1.seat w.2).bind _ = ((r.peer w.1.seat w.2).map _).bind _
    cases r.peer w.1.seat w.2 with
    | none => rfl
    | some dst => exact congrArg Relocation.seek (funext fun t => q.detect_eq self hs i j w.1 dst v t)

include hs in
theorem rebuild_eq :
    rebuild self (q.review self i j) = q.R.localRecord q.old q.fresh q.active (q.R.links q.old q.fresh q.M) i j := by
  unfold rebuild Relocation.localRecord
  refine Prod.ext rfl (funext fun v => Prod.ext (q.member_eq self i j (hs i) v) ?_)
  exact funext fun l => congrArg (A.point Y k) (q.contact_eq self hs i j v l)

end Query
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}

private theorem Encloses.bond (q : A.Encloses r G Z) (j : (Z.attach G.diagram).E) :
    q.pres.toSeating.Bond (.inl (.inr j)) (.inr (.inr j)) :=
  ⟨q.pres.internal j, (q.pres.internal j).symm q.pres.proper, q.directed _, q.directed _⟩

private theorem Encloses.tether_bond (q : A.Encloses r G Z) (i : slots x ⊕ slots y) :
    q.pres.toSeating.Bond (Z.coreEnd G.diagram (boundaryEnd G.diagram i)) (Z.outerEnd G.diagram (Border.other i)) := by
  cases i with
  | inl i => exact q.bond (.inr (.inl i))
  | inr i => exact (q.bond (.inr (.inr i))).swap

namespace Relocation.Moves
variable (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

private theorem transfer {j l : (Z.attach H.diagram).End} {w t : (Z.attach G.diagram).End}
    (bond : q.pres.toSeating.Bond w t)
    (hj : ∀ z, R.previous r M z = some ((q.pres.toSeating.ends) w).1 ↔ z = ((Scheme.Seating.ends (h.seating ok (R.links r s M))) j).1)
    (hl : ∀ z, R.previous r M z = some ((q.pres.toSeating.ends) t).1 ↔ z = ((Scheme.Seating.ends (h.seating ok (R.links r s M))) l).1)
    (ej : ((Scheme.Seating.ends (h.seating ok (R.links r s M))) j).2.val = ((q.pres.toSeating.ends) w).2.val) (el : ((Scheme.Seating.ends (h.seating ok (R.links r s M))) l).2.val = ((q.pres.toSeating.ends) t).2.val)
    (dj : w.isRight = j.isRight) (dl : t.isRight = l.isRight)
    (hop : Hops s ((Scheme.Seating.ends (h.seating ok (R.links r s M))) j).1 ((Scheme.Seating.ends (h.seating ok (R.links r s M))) l).1 ∧ Hops s ((Scheme.Seating.ends (h.seating ok (R.links r s M))) l).1 ((Scheme.Seating.ends (h.seating ok (R.links r s M))) j).1) : ((h.seating ok (R.links r s M))).Bond j l := by
  have a := R.linked r s M ((hj _).mpr rfl) bond.1.1 hl hop.1
  have b := R.linked r s M ((hl _).mpr rfl) bond.2.1.1 hj hop.2
  have offset := ej.trans (bond.1.2.trans el.symm)
  exact ⟨⟨(peer_pin _).trans a.2, offset⟩, ⟨(peer_pin _).trans b.2, offset.symm⟩,
    (R.direction_at _ _ _ _ _).trans (a.1.trans (bond.2.2.1.trans dj)),
    (R.direction_at _ _ _ _ _).trans (b.1.trans (bond.2.2.2.trans dl))⟩

include move in
theorem tether_bond (full : Y.full = true) (i : slots x ⊕ slots y) :
    ((h.seating ok (R.links r s M))).Bond (Z.coreEnd H.diagram (boundaryEnd H.diagram i)) (Z.outerEnd H.diagram (Border.other i)) := by
  apply h.transfer ok (q.tether_bond i) (h.old_inner ok move i) (h.old_outer ok move (Border.other i)) _
    (h.outer_end ok (R.links r s M) _).2 (by cases i <;> rfl) (by cases i <;> rfl) (h.tether_hops ok full i)
  rw [(h.core_end ok (R.links r s M) _).2, (q.core_end _).2]
  have eq := (move.mapped i).2.2
  cases i <;> exact eq

include move in
theorem outer_free (i : Border.Ends a b x y)
    (hi : A.scheme.peer (A.rows r) ((q.pres.toSeating.ends) (Z.outerEnd G.diagram i)).1 = none) :
    ((h.seating ok (R.links r s M))).Free (Z.outerEnd H.diagram i) := by
  have he := R.detached r s M ((h.old_outer ok move i _).mpr rfl) hi
  constructor
  · rw [peer_pin, he]
    rfl
  · rw [R.direction_at, he, q.directed]
    rcases i with (i|i)|(i|i) <;> rfl

end Relocation.Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation.Moves
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation) (full : Y.full = true)

include move full in
theorem connected : (h.seating ok (R.links r s M)).Connected where
  used j he := by
    rw [R.peer_at] at he
    by_contra! hn
    exact he (ite_eq_right (not_lt.mpr hn))
  bond
    | .inl e => h.core_bond ok move e
    | .inr (.inl i) => h.tether_bond ok move full (.inl i)
    | .inr (.inr i) => (h.tether_bond ok move full (.inr i)).swap
  input i := h.outer_free ok move (.inl (.inl i)) (q.pres.input i)
  output i := h.outer_free ok move (.inr (.inl i)) (q.pres.output i)

def enclose : (A.transport Y k).Encloses (R.write r s live (R.links r s M)) H Z where
  full := full
  tether := q.tether
  core := p
  pres := (h.connected ok move full).presentation
  directed := (h.connected ok move full).directed
  occupied j := by rw [R.live_at]; exact h.in_range ok j
  slot := slot
  positive := h.positive
  internal _ := rfl
  frozen _ := rfl
  charge := h.charge (R.links r s M)
  ordered := h.core_pin ok (R.links r s M)

theorem exterior_pin (i : slots a ⊕ slots b) :
    let j := ((h.enclose ok move full).pres.boundary i).val
    let z := (q.pres.boundary i).val
    R.kept r j.1.1 = some z.1.1 ∧ j.1.2 = A.outer Y z.1.2 ∧ j.2.val = z.2.val := by
  have aux (i : Border.Ends a b x y) :
      let j := (h.seating ok (R.links r s M)).ends (Z.outerEnd H.diagram i)
      let z := q.pres.toSeating.ends (Z.outerEnd G.diagram i)
      R.kept r j.1.1 = some z.1.1 ∧ j.1.2 = A.outer Y z.1.2 ∧ j.2.val = z.2.val := by
    have ht := h.outer_end ok (R.links r s M) i
    refine ⟨?_, congrArg Prod.snd ht.1, ht.2⟩
    rw [ht.1, q.outer_end, h.kept_at]
  cases i with
  | inl i => exact aux (.inl (.inl i))
  | inr i => exact aux (.inr (.inl i))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation.Moves
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation) (full : Y.full = true)

omit [Field F] in
theorem parent_of_kept (j : Place Y k) (w : A.scheme.Vtx) (hw : R.kept r j = some w) :
    R.parent j.1 = w.1 := by
  have hh := (Option.filter_eq_some_iff.mp hw).1
  obtain ⟨t, _, ht⟩ := Option.map_eq_some_iff.mp hh
  exact congrArg Prod.fst ht

namespace Moves

include h ok move full in
theorem volume_le (i : B Y.scheme.m) :
    ((A.transport Y k)).scheme.load (((A.transport Y k)).rows (R.write r s live (R.links r s M))) i ≤ A.scheme.load (A.rows r) (R.parent i) := by
  let p' := (h.enclose ok move full).pres
  let e := p'.boundary.symm.trans q.pres.boundary
  have he (j : ((A.transport Y k)).scheme.exposed (((A.transport Y k)).rows (R.write r s live (R.links r s M)))) :
      R.parent (((A.transport Y k)).scheme.owner _ j) = A.scheme.owner _ (e j) := by
    obtain ⟨x, rfl⟩ := p'.boundary.surjective j
    rw [show e (p'.boundary x) = q.pres.boundary x from congrArg q.pres.boundary (p'.boundary.symm_apply_apply x)]
    exact parent_of_kept _ _ (h.exterior_pin ok move full x).1
  let f (j : ((A.transport Y k)).scheme.fiber (((A.transport Y k)).rows (R.write r s live (R.links r s M))) i) : A.scheme.fiber (A.rows r) (R.parent i) :=
    ⟨e j.val, (he j.val).symm.trans (congrArg R.parent j.property)⟩
  exact Fintype.card_le_of_injective f (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))

include h ok move full in
theorem fits {V height : ℕ} (fit : A.scheme.Fits (A.rows r) V height) :
    ((A.transport Y k)).scheme.Fits (((A.transport Y k)).rows (R.write r s live (R.links r s M))) (volume a b Y.scheme.m) height :=
  (h.enclose ok move full).pres.fits le_rfl (fun i => (h.volume_le ok move full i).trans (fit.2 _))

end Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Binary

open Spectral Classical

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]

private theorem representAt (R : Raw K S) (d : ℕ)
    (h : ∀ s, Fintype.card (R.leg s) ≤ 2 ^ d) :
    ∃ f : (S → Fin d → Bool) → K, (of f).tensor = Tensor.ofRaw R := by
  by_cases e : ∀ s, Nonempty (R.leg s)
  · let := e
    have hem (s : S) : Nonempty (R.leg s ↪ (Fin d → Bool)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h s)
    let enc s := Classical.choice (hem s)
    let dec s := Function.invFun (enc s)
    let f (x : S → Fin d → Bool) := R.coeff (fun s => dec s (x s))
    refine ⟨f, Tensor.ofRaw_eq ⟨?_, ?_⟩⟩
    · refine Raw.Restricts.pullback (fun s => enc s) fun x => ?_
      calc
        _ = R.coeff (fun s => dec s (enc s (x s))) :=
          congrArg R.coeff (funext fun s => (Function.leftInverse_invFun (enc s).injective _).symm)
        _ = _ := (raw_coeff (of f) (fun s => enc s (x s))).symm
    · exact Raw.Restricts.pullback dec (raw_coeff (of f))
  · have z : Tensor.ofRaw R = 0 :=
      (Tensor.ofRaw_eq_zero _).mpr fun x => (e (fun s => ⟨x s⟩)).elim
    refine ⟨fun _ => 0, ?_⟩
    rw [z]
    exact (Tensor.ofRaw_eq_zero _).mpr (raw_coeff (of (fun _ : S → Fin d → Bool => (0 : K))))

theorem represent {I : Type} [Fintype I] (T : I → Tensor K S) :
    ∃ d : ℕ, ∃ A : I → (S → Fin d → Bool) → K, ∀ i, (of (A i)).tensor = T i := by
  let R (i : I) : Raw K S := Quotient.out (T i)
  let size (j : I × S) := Fintype.card ((R j.1).leg j.2)
  let d := Finset.univ.sup size
  have each (i : I) : ∃ f : (S → Fin d → Bool) → K, (of f).tensor = T i := by
    have h (s : S) : Fintype.card ((R i).leg s) ≤ 2 ^ d :=
      (Finset.le_sup (f := size) (Finset.mem_univ (i, s))).trans Nat.lt_two_pow_self.le
    obtain ⟨f, hf⟩ := representAt (R i) d h
    exact ⟨f, hf.trans (Quotient.out_eq _)⟩
  choose A hA using each
  exact ⟨d, A, hA⟩

end OAI.LinearAlgebra.MatrixExponent.Protocol.Binary
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Binary

open Spectral Install Classical

variable {K S : Type} [Field K] [Fintype S] {D V W : Binary K S}

def compose (k : Action D V) (l : Action V W) : Action D W :=
  fun s x y => ∑ z, k s x z * l s z y

theorem compose_act (k : Action D V) (l : Action V W) (x : D.Assign) :
    act D W (compose k l) x = ∑ z : V.Assign, (∏ s, k s (x s) (z s)) * act V W l z := by
  simp only [act, compose, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem Cheap.compose {k : Action D V} {l : Action V W} {b c : ℕ}
    (hk : Cheap D V k b) (hl : Cheap V W l c) :
    Cheap D W (compose k l) (12 * (D.size + V.size + W.size) + b + c) := by
  intro s
  let i : D.port s ⊕ V.port s → (D.port s ⊕ W.port s) ⊕ V.port s :=
    Sum.map Sum.inl id
  let j : V.port s ⊕ W.port s → (D.port s ⊕ W.port s) ⊕ V.port s :=
    Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  have ht := (((hk s).pull i).mul ((hl s).pull j)).sum_out
  refine ht.mono ?_
  simp only [Fintype.card_sum]
  have := D.card_le s
  have := V.card_le s
  have := W.card_le s
  omega

theorem batch_size_le (D : Binary K S) (h : ℕ) : (batch (2 ^ h) D).size ≤ D.size * scale h := by
  have hcard (s : S) : Fintype.card ((batch (2 ^ h) D).port s) = 2 ^ h * Fintype.card (D.port s) :=
    (Fintype.card_prod _ _).trans (by simp)
  simp only [size, hcard, ← Finset.mul_sum]
  rw [mul_comm (2 ^ h)]
  unfold scale
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))

theorem cheap_batch_compose {h b c : ℕ} {k : Action (batch (2 ^ h) D) (batch (2 ^ h) V)}
    {l : Action (batch (2 ^ h) V) (batch (2 ^ h) W)}
    (hk : Cheap _ _ k (b * scale h)) (hl : Cheap _ _ l (c * scale h)) :
    Cheap _ _ (compose k l) ((12 * (D.size + V.size + W.size) + b + c) * scale h) := by
  apply (hk.compose hl).mono
  nlinarith only [batch_size_le D h, batch_size_le V h, batch_size_le W h]

variable [Nonempty S] {A : Type} [Fintype A] {U : A → Binary K S}

theorem Scalable.left (h : Scalable V U) (he : D.tensor ≤ V.tensor) : Scalable D U := by
  obtain ⟨l, hl⟩ := (single_action D V).mp he
  obtain ⟨c, h⟩ := h
  let b := 8 * 2 ^ (D.size + V.size)
  let size := ∑ i, (U i).size
  refine ⟨12 * (D.size + V.size + size) + b + c, fun n => ?_⟩
  obtain ⟨k, hk, he⟩ := h n
  let L := diagonalAction D V l (2 ^ n)
  refine ⟨fun i => compose L (k i), fun i => ?_, fun x => ?_⟩
  · have hs : (U i).size ≤ size :=
      Finset.single_le_sum (f := fun i => (U i).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    apply (cheap_batch_compose (diagonal_cheap D V l n) (hk i)).mono
    apply Nat.mul_le_mul_right
    unfold b
    omega
  · simp_rw [compose_act]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← he]
    change _ = act _ _ L x
    rw [show act _ _ L x = _ from diagonal_act D V l (2 ^ n) x]
    change (∏ i, D.value (rows D (2 ^ n) x i)) = _
    exact Finset.prod_congr rfl fun i _ => hl (rows D (2 ^ n) x i)

theorem Scalable.right {V : A → Binary K S} (h : Scalable D U)
    (he : ∀ i, (U i).tensor ≤ (V i).tensor) : Scalable D V := by
  choose l hl using fun i => (single_action _ _).mp (he i)
  obtain ⟨b, h⟩ := h
  let c i := 12 * (D.size + (U i).size + (V i).size) + b + 8 * 2 ^ ((U i).size + (V i).size)
  refine ⟨∑ i, c i, fun n => ?_⟩
  obtain ⟨k, hk, he⟩ := h n
  let L i := diagonalAction (U i) (V i) (l i) (2 ^ n)
  refine ⟨fun i => compose (k i) (L i), fun i => ?_, fun x => ?_⟩
  · apply (cheap_batch_compose (hk i) (diagonal_cheap _ _ (l i) n)).mono
    exact Nat.mul_le_mul_right _ (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  · rw [he]
    apply Finset.sum_congr rfl
    intro i _
    rw [compose_act]
    apply Finset.sum_congr rfl
    intro y _
    refine congrArg _ ?_
    rw [show act _ _ (L i) y = _ from diagonal_act _ _ (l i) (2 ^ n) y]
    change (∏ j, (U i).value (rows (U i) (2 ^ n) y j)) = _
    exact Finset.prod_congr rfl fun j _ => hl i (rows (U i) (2 ^ n) y j)

end OAI.LinearAlgebra.MatrixExponent.Protocol.Binary
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol.Board

open Spectral Routing Classical

variable {K S T I : Type} [Field K] [Fintype S] [Nonempty S]

private def binPorts (A : Binary K S) (s : S) :
    A.port s ≃ (ofBinary A).localPort s where
  toFun i := ⟨⟨s, i⟩, rfl⟩
  invFun i := i.property ▸ i.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨t, i⟩, rfl⟩; rfl

theorem tensor_ofBinary (A : Binary K S) : (ofBinary A).tensor = A.tensor :=
  Binary.tensor_relabel (binPorts A) (fun _ => rfl)

private def unionPorts [Fintype I] (A : I → Board K S) (s : S) :
    (Σ i, (A i).localPort s) ≃ (union A).localPort s where
  toFun j := ⟨⟨j.1, j.2.1⟩, j.2.2⟩
  invFun j := ⟨j.val.1, ⟨j.val.2, j.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem tensor_union [Fintype I] (A : I → Board K S) :
    (union A).tensor = ∏ i, (A i).tensor := by
  unfold tensor
  rw [← Binary.tensor_of_product]
  exact Binary.tensor_relabel (unionPorts A) (fun _ => rfl)

theorem tensor_orders [Fintype I] (A : I → Board K S) (z : I → ℕ) :
    (orders A z).tensor = Stock.bundle (fun i => (A i).tensor) z := by
  rw [orders, tensor_union, Fintype.prod_sigma]
  simp [Stock.bundle]

theorem tensor_move [Fintype T] [Nonempty T] [DecidableEq S] [DecidableEq T]
    (D : Board K S) (f : S → T) :
    (D.move f).tensor = Tensor.place f D.tensor := by
  apply Tensor.ofRaw_eq
  constructor
  · refine .pullback (fun t x i => x ⟨D.owner i.val, i.property⟩ ⟨i.val, rfl⟩) fun x => ?_
    erw [Raw.coeff_group, Binary.raw_coeff, Binary.raw_coeff]
    rfl
  · refine .pullback (fun t x s i => x ⟨i.val, (congrArg f i.property).trans s.property⟩)
      fun x => ?_
    erw [Raw.coeff_group, Binary.raw_coeff, Binary.raw_coeff]
    rfl

private def baseLink (K : Type) [Field K] : Board K Bool where
  slot := Bool
  owner := id
  value x := if x false = x true then 1 else 0

private def oneBit (K : Type) [Field K] (s : Bool) :
    ((baseLink K).localPort s → Bool) ≃ Bool where
  toFun x := x ⟨s, rfl⟩
  invFun b _ := b
  left_inv x := by funext ⟨i, h⟩; change i = s at h; subst i; rfl
  right_inv _ := rfl

private theorem tensor_baseLink (K : Type) [Field K] :
    (baseLink K).tensor = Tensor.wire K false true 2 := by
  rw [Tensor.wire, show ({false, true} : Finset Bool) = Finset.univ by decide,
    Tensor.shared_all, ← Fintype.card_bool, ← Tensor.diag_eq_natCast]
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (oneBit K) fun x => ?_
  rw [Binary.raw_coeff]
  let v (s : Bool) := oneBit K s (x s)
  change (if v false = v true then (1 : K) else 0) =
    ∑ j : Bool, ∏ s : Bool, if v s = j then 1 else 0
  simp [mul_ite]
  simp only [eq_comm (a := v true)]

theorem tensor_link [DecidableEq S] (K : Type) [Field K] (a b : S) :
    (link K a b).tensor = Tensor.wire K a b 2 := by
  let f (i : Bool) := if i then b else a
  change ((baseLink K).move f).tensor = _
  rw [tensor_move, tensor_baseLink, Tensor.place_wire]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol.Board
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Classical
variable {K S : Type} [Field K] [Fintype S] [Nonempty S]

theorem Binary.single_scalable (D V : Binary K S) (he : D.tensor ≤ V.tensor) :
    D.Scalable (fun _ : Unit => V) := by
  obtain ⟨k, hk⟩ := (Binary.single_action D V).mp he
  refine ⟨8 * 2 ^ (D.size + V.size), fun h =>
    ⟨fun _ => Binary.diagonalAction D V k (2 ^ h), fun _ => D.diagonal_cheap V k h, fun x => ?_⟩⟩
  rw [Fintype.sum_unique, Binary.diagonal_act]
  change (∏ i : Fin (2 ^ h), D.value (D.rows _ x i)) = ∏ i, D.act V k (D.rows _ x i)
  exact Finset.prod_congr rfl fun i _ => hk (D.rows _ x i)

def Board.single (D V : Board K S) (he : D.tensor ≤ V.tensor) :
    D.Expansion (fun _ : Unit => V) :=
  Board.realize D _ (Binary.single_scalable D.binary V.binary he)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing Classical

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] {N : ℕ}

def commodity (A : Finset (Tensor K S)) (i : Fin A.card) : Board K S :=
  Board.ofBinary (Binary.of ((Binary.represent (fun j => (A.equivFin.symm j).val)).choose_spec.choose i))

theorem tensor_commodity (A : Finset (Tensor K S)) (i : Fin A.card) :
    (commodity A i).tensor = (A.equivFin.symm i).val := by
  rw [commodity, Board.tensor_ofBinary]
  exact (Binary.represent (fun j => (A.equivFin.symm j).val)).choose_spec.choose_spec i

variable (s : Shape N) (b : Market I N) (A : Finset (Tensor K S))

def localRequest : s.Req A → Board K (Fin s.1.val)
  | none => Board.link K s.2.src s.2.dst
  | some (z, j) => (commodity A j).move z

def localEdge (K : Type) [Field K] (s : Shape N) (e : s.2.edges) : Board K (Fin s.1.val) :=
  Board.link K e.val.1 e.val.2

def goods : s.2.Goods A → Board K (Fin s.1.val) :=
  Sum.elim (localRequest s A) (localEdge K s)

def request : b.Request A → Board K I
  | .inl i => Board.link K i (b.name i (b.shape i).dst)
  | .inr (z, j) => (commodity A j).move z.val

def edge (K : Type) [Field K] (b : Market I N) (e : b.Edge) : Board K I :=
  Board.link K (b.name e.1 e.2.val.1) (b.name e.1 e.2.val.2)

def request_move (i : I) (j : (b.code i).Req A) :
    Board.Rename ((localRequest (b.code i) A j).move (b.name i)) (request b A (b.request A i j)) := by
  cases j with
  | none =>
    refine ⟨Equiv.refl Bool, ?_, fun _ => rfl⟩
    intro x
    cases x
    · exact (b.origin i).symm
    · rfl
  | some z => exact .refl _

def edge_move (K : Type) [Field K] (b : Market I N) (i : I) (e : (b.shape i).edges) :
    Board.Rename ((localEdge K (b.code i) e).move (b.name i)) (edge K b ⟨i, e⟩) :=
  ⟨Equiv.refl Bool, by intro x; cases x <;> rfl, fun _ => rfl⟩

variable [DecidableEq S] [Nonempty (Fin s.1.val)]

theorem tensor_goods (j : s.2.Goods A) : (goods s A j).tensor = s.2.tensor A j := by
  rcases j with (_ | ⟨z, i⟩) | e
  · exact Board.tensor_link K _ _
  · change ((commodity A i).move z).tensor = _
    rw [Board.tensor_move, tensor_commodity]
    rfl
  · exact Board.tensor_link K _ _

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Spectral Routing
open scoped Classical

variable {K I S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype I] [DecidableEq I] {N t : ℕ} (A : Finset (Tensor K S)) (d M : ℕ)

def localSupply (s : Shape N) (x : s.Req A)
    (h : s.2.Direct K (s.2.tensor A (.inl x)) (s.priceCap A d M x)) :
    (localRequest s A x).Expansion (fun _ : Unit => Board.orders (localEdge K s) (s.route A d M x)) := by
  let _ : Nonempty (Fin s.1.val) := ⟨s.2.src⟩
  apply Board.single
  rw [Board.tensor_orders]
  have he : (fun i => (localEdge K s i).tensor) = s.2.wire K :=
    funext fun i => tensor_goods s A (.inr i)
  rw [he, show (localRequest s A x).tensor = s.2.tensor A (.inl x) from tensor_goods s A (.inl x)]
  exact (s.route_spec A d M x h).2

variable (b : Market I N) (g : b.Ports t) (hr : b.ready A d) (hc : UniformCap N A M)

def fromTally (u : b.Source A) : b.Edge → ℕ :=
  Stock.collect (fun e => ⟨u.1, e⟩) ((b.code u.1).route A d M u.2)

include hr hc in
def supplyFrom (x : b.Request A) (u : b.Source A) (he : b.request A u.1 u.2 = x) :
    (request b A x).Expansion (fun _ : Unit => Board.orders (edge K b) (fromTally A d M b u)) := by
  let z := (b.code u.1).route A d M u.2
  let f (e : (b.shape u.1).edges) : b.Edge := ⟨u.1, e⟩
  have hf : Function.Injective f := fun _ _ e => eq_of_heq (Sigma.mk.inj e).2
  let v := localSupply A d M (b.code u.1) u.2 (b.local_route A d M hr hc _ _)
  let h₁ : Board.Rename ((localRequest (b.code u.1) A u.2).move (b.name u.1)) (request b A x) :=
    he ▸ request_move b A u.1 u.2
  let h₂ : Board.Rename ((Board.orders (localEdge K (b.code u.1)) z).move (b.name u.1))
      (Board.orders (edge K b ∘ f) z) :=
    Board.Rename.union fun p : Σ e, Fin (z e) => edge_move K b u.1 p.1
  exact (v.place (b.name u.1)).rename h₁ fun _ =>
    h₂.trans (Board.orders_collect (edge K b) f hf z).symm

include hr hc in
def supplyAt (x : b.Request A) :
    (request b A x).Expansion (fun _ : Unit => Board.orders (edge K b) (b.tally A d M g x)) :=
  supplyFrom A d M b hr hc x (b.depot A g x) (b.depot_spec A g x).1

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Spectral Routing
open scoped Classical

variable {K I S : Type} [Field K] [Fintype S]

def Board.Expansion.singly [Fintype I] {D V : I → Board K S}
    (r : ∀ i, (D i).Expansion (fun _ : Unit => V i)) :
    (Board.union D).Expansion (fun _ : Unit => Board.union V) := by
  let a := Board.Expansion.parallel r
  exact ⟨fun _ => a.kernel default, fun _ => a.fast default, fun h x => by
    rw [a.identity]
    simp only [Fintype.sum_unique]⟩

variable [DecidableEq S] [Nonempty S] [Fintype I] [DecidableEq I] {N t : ℕ}
  (A : Finset (Tensor K S)) (d M : ℕ) (b : Market I N) (g : b.Ports t)

theorem tally_origin (x : b.Request A) (e : b.Edge) (h : b.tally A d M g x e ≠ 0) :
    (b.depot A g x).1 = e.1 := by
  obtain ⟨j, hj, _⟩ := Stock.collect_nonzero h
  exact congrArg Sigma.fst hj

def supplyIndex (x : b.Source A) := (Fintype.equivFin ((b.code x.1).Req A) x.2).val

omit [Fintype I] [DecidableEq I] [Nonempty S] in
private theorem supplyIndex_inj (x y : b.Source A) (he : x.1 = y.1)
    (h : supplyIndex A b x = supplyIndex A b y) : x = y := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  change i = j at he
  subst j
  have e : x = y := (Fintype.equivFin ((b.code i).Req A)).injective (Fin.ext h)
  rw [e]

variable (z : b.Request A → ℕ)
abbrev Units := Σ i, Fin (z i)

def supplyKey (x : Units A b z) :=
  Encodable.encode (supplyIndex A b (b.depot A g x.1), x.2.val)

theorem supplyOrdered (e : b.Edge) :
    Ordered (fun x : Units A b z => b.tally A d M g x.1 e) (supplyKey A b g z) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ hx hy hh
  have h := Encodable.encode_injective hh
  have hs := supplyIndex_inj A b _ _
    ((tally_origin A d M b g x e hx).trans (tally_origin A d M b g y e hy).symm)
    (congrArg Prod.fst h)
  have he : x = y := (b.depot_spec A g x).1.symm.trans
    ((congrArg (b.requestOf A) hs).trans (b.depot_spec A g y).1)
  subst y
  have hij : i = j := Fin.ext (congrArg Prod.snd h)
  rw [hij]

def terminal (hr : b.ready A d) (hc : UniformCap N A M) :
    (Board.orders (request b A) z).Expansion
      (fun _ : Unit => Board.orders (edge K b) (fun e => ∑ i, b.tally A d M g i e * z i)) := by
  let Y (i : Units A b z) := b.tally A d M g i.1
  let r := Board.Expansion.singly (fun j : Units A b z => supplyAt A d M b g hr hc j.1)
  let u := Board.orders_sum (edge K b) Y (fun e => (pack _ _ (supplyOrdered A d M b g z e)).symm)
  have he : (fun e => ∑ j, Y j e) = (fun e => ∑ i, b.tally A d M g i e * z i) := by
    funext e
    simp only [Y, Units, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact r.rename (.refl _) fun _ => u.symm.trans (Board.orders_eq (edge K b) he)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Board Routing

variable {K S I E : Type} [Field K] [Fintype S] [Fintype I] [DecidableEq I] [Fintype E]
  (T : I → Board K S) (V : E → Board K S)
  (L : Finset I) (Q : (I → ℕ) → Intervention I E) (Y : I → E → ℕ)

abbrev Settlement := ∀ z : I → ℕ, Expansion (orders T z)
  (fun _ : Unit => orders V (fun e => ∑ i, Y i e * z i))

variable (close : Settlement T V Y) (run : ∀ z, Executes T V (Q z))

def execute {a : I → ℝ} {budget : ℝ} (k : ℕ) (z : I → ℕ) (v : ℝ)
    (h : Runs L a Q budget k z v) :
    Expansion (orders T (z + Stock.copies L k))
      (fun j : Branch L Q k z => orders V (edges L Q Y k z j)) := by
  cases k with
  | zero =>
    have he : z = z + Stock.copies L 0 := by ext i; simp [Stock.copies]
    exact (close z).rename (orders_eq T he) (fun _ => .refl _)
  | succ k =>
    let q := Q z
    let Z := z + Stock.copies L (k + 1)
    let z' j := q.next z j + Stock.copies L 1
    have hq : q.take ≤ Z := fun i => (h.1 i).trans (Nat.le_add_right _ _)
    have he (j : q.choice) : z' j + Stock.copies L k = q.next Z j := by
      funext i
      have hh : q.take i ≤ z i := h.1 i
      by_cases hi : i ∈ L <;> simp [Intervention.next, Stock.copies, z', Z, hi]
      omega
    let first := (run z).takeStep Z hq
    let rest (j : q.choice) := execute k (z' j) (v + q.cost j) (h.2 j)
    let finish (j : q.choice) : Expansion ((orders T (q.next Z j)).join (orders V (q.core j)))
        (fun i : Branch L Q k (z' j) => orders V (q.core j + edges L Q Y k (z' j) i)) :=
      ((rest j).keep _).rename ((orders_eq T (he j)).join (.refl _)) fun i =>
        (swap _ _).trans (orders_add V _ _).symm
    exact first.comp finish

def execute_start {a : I → ℝ} {budget : ℝ} {k : ℕ} (h : Runs L a Q budget k 0 0) :
    Expansion (orders T (Stock.copies L k))
      (fun j : Branch L Q k 0 => orders V (edges L Q Y k 0 j)) :=
  (execute T V L Q Y close run k 0 0 h).rename (orders_eq T (zero_add _)) (fun _ => .refl _)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing Routing.Stock Finset

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] [Fintype I] [DecidableEq I]
  {T : I → Tensor K S} {H : ℝ}

theorem flex_scalable
    (q : Proposal T H) (u : Finset I)
    (hu : (2 : Tensor K S) ≤ ∏ i ∈ u, T i) (hT : ∀ i, 1 ≤ T i)
    (b : ℕ) (hb : Fintype.card q.move.letter ≤ 2 ^ b) (D : Binary K S)
    (V : ↥(histograms q.move.letter (2 ^ b + Fintype.card q.move.letter)) → Binary K S)
    (hd : D.tensor ≤ bundle T (Stock.copies q.demand (q.move.block * 2 ^ b)))
    (hv : ∀ t, bundle T (q.output u (2 ^ b + Fintype.card q.move.letter) t.val) ≤ (V t).tensor) :
    Binary.Scalable D V := by
  classical
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left _ _ _ h⟩
  have lo (s : Finset I) (n : ℕ) : 1 ≤ (∏ i ∈ s, T i) ^ n := by
    exact one_le_pow_of_one_le' (one_le_prod fun i _ => hT i) _
  have hn : Nonempty q.move.letter := by
    by_contra! h
    have h₁ := (lo q.demand q.move.block).trans q.move.covers
    rw [sum_of_isEmpty] at h₁
    exact one_ne_zero (le_antisymm h₁ (Tensor.zero_le _))
  obtain ⟨_, F, hF⟩ := Binary.represent (fun _ : Unit => (∏ i ∈ q.demand, T i) ^ q.move.block)
  obtain ⟨_, G, hG⟩ := Binary.represent (fun j => bundle T (q.orders j))
  have cover : (Binary.of (F ())).tensor ≤ ∑ j, (Binary.of (G j)).tensor := by
    simp only [hF, hG, Proposal.orders, bundle_collect]
    exact q.move.covers
  have goods (j) : 1 ≤ (Binary.of (G j)).tensor := by
    rw [hG]
    exact one_le_prod fun i _ => one_le_pow_of_one_le' (hT i) _
  have cost : (Fintype.card q.move.letter : Tensor K S) ≤ (∏ i ∈ u, T i) ^ q.move.bits := by
    refine (Tensor.natCast_le q.move.fits).trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_left' hu _
  have h := word_scalable (F ()) G hn.some cover goods b hb
  refine (h.left ?_).right fun t => (offer_bound G _ _).trans (le_trans ?_ (hv t))
  · rw [Binary.tensor_of_batch, hF, ← pow_mul, ← bundle_copies]
    exact hd
  · simp only [hG]
    unfold Proposal.output
    rw [bundle_add, bundle_copies, bundle_sum, pow_mul]
    apply mul_le_mul_left
    exact (pow_le_pow_left' cost _).trans
      (pow_le_pow_right' (lo u q.move.bits) (Nat.le_add_right _ _))

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing Board Stock Classical

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  {N : ℕ} (s : Shape N) (A : Finset (Tensor K S))

def localAction (q : s.Move A) (h : ℕ) (ha : 0 ∉ A) (hb : Fintype.card q.move.letter ≤ 2 ^ h) :
    Expansion (orders (goods s A) (Stock.copies q.demand (q.move.block * 2 ^ h)))
      (fun t : ↥(histograms q.move.letter (2 ^ h + Fintype.card q.move.letter)) =>
        orders (goods s A) (q.output (s.2.links A) (2 ^ h + Fintype.card q.move.letter) t.val)) := by
  let _ : Nonempty (Fin s.1.val) := ⟨s.2.src⟩
  apply Board.realize
  have eq (z : s.2.Goods A → ℕ) :
      (orders (goods s A) z).binary.tensor = bundle (s.2.tensor A) z := by
    change (orders (goods s A) z).tensor = _
    rw [tensor_orders, show (fun i => (goods s A i).tensor) = s.2.tensor A from
      funext (tensor_goods s A)]
  exact flex_scalable q _ (s.2.broadcast A) (fun j => Tensor.one_le _ (s.2.nonzero A ha j))
    h hb _ _ (eq _).le (fun t => (eq _).ge)

variable [Fintype I] [DecidableEq I] (b : Market I N) (i : I)

def globalBoard : b.Good A → Board K I := Sum.elim (request b A) (edge K b)

def goods_move (j : (b.shape i).Goods A) :
    Rename ((goods (b.code i) A j).move (b.name i)) (globalBoard A b (b.assign A i j)) :=
  match j with
  | .inl r => request_move b A i r
  | .inr e => edge_move K b i e

local instance : DecidableEq (b.Good A) := @instDecidableEqSum (b.Request A) b.Edge inferInstance inferInstance

def post (z : (b.shape i).Goods A → ℕ) :
    Rename ((orders (goods (b.code i) A) z).move (b.name i))
      ((orders (request b A) (collect (b.assign A i) z ∘ Sum.inl)).join
        (orders (edge K b) (collect (b.assign A i) z ∘ Sum.inr))) :=
  (Rename.union (fun r : Σ j, Fin (z j) => goods_move A b i r.1)).trans <|
    (orders_collect (globalBoard A b) (b.assign A i) (b.assign_injective A i) z).symm.trans
      (orders_split (globalBoard A b) _)

def Board.dropEmpty {E : Type} [Fintype E] (D : Board K I) (V : E → Board K I)
    (z : E → ℕ) (hz : ∀ e, z e = 0) : Rename (D.join (orders V z)) D := by
  letI : IsEmpty (Σ i, Fin (z i)) := ⟨fun p => Fin.elim0 (Fin.cast (hz _) p.2)⟩
  letI : IsEmpty (orders V z).slot := ⟨fun p => isEmptyElim p.1⟩
  refine ⟨Equiv.sumEmpty _ _, ?_, fun x => ?_⟩
  · rintro (j|j)
    · rfl
    · exact isEmptyElim j
  · change D.value x * (∏ r : Σ j, Fin (z j), _) = _
    rw [Finset.prod_of_isEmpty, mul_one]

def applyMove (q : (b.code i).Move A) (h : ℕ) (ha : 0 ∉ A)
    (hb : Fintype.card q.move.letter ≤ 2 ^ h)
    (hd : ∀ j ∈ q.demand, ∃ l, b.assign A i j = .inl l) :
    Executes (request b A) (edge K b) (q.flex (b.assign A i) ((b.shape i).links A) (2 ^ h)) := by
  let r := (localAction (b.code i) A q h ha hb).place (b.name i)
  let d := Stock.copies q.demand (q.move.block * 2 ^ h)
  let e := (post A b i d).trans (Board.dropEmpty _ _ _ (q.take_core (b.assign A i) (2 ^ h) hd))
  exact r.rename e (fun _ => post A b i _)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Spectral Routing Board Classical

variable {F S : Type} [Field F] [Fintype S] [Nonempty S] [DecidableEq S] {h N : ℕ}

local instance : DecidableEq (Transport.Site h) := Classical.decEq _

def demandRename (b : Market (Transport.Site h) N) (A : Finset (Tensor F S))
    (σ : Coloring.B h → Coloring.B h) (W : ℕ)
    (hσ : ∀ i, b.name i (b.shape i).dst = inflate h σ i) :
    Rename (orders (request b A) (Stock.copies (b.payload A) W)) (Demand F σ W) := by
  let m := Stock.copies (b.payload A) W
  have hl : m ∘ Sum.inl = fun _ : Transport.Site h => W := by
    funext i
    simp [m, Stock.copies, Market.payload]
  have hr : ∀ i, (m ∘ Sum.inr) i = 0 := by
    intro i
    simp [m, Stock.copies, Market.payload]
  let first := (orders_split (request b A) m).trans (dropEmpty _ _ _ hr)
  let name (i : Transport.Site h) : Rename (request b A (.inl i)) (Board.link F i (inflate h σ i)) :=
    ⟨Equiv.refl Bool, fun v => by cases v <;> first | rfl | exact (hσ i).symm, fun _ => rfl⟩
  exact (first.trans (orders_eq _ hl)).trans (Rename.union (fun j : Σ _ : Transport.Site h, Fin W =>
    name j.1))

theorem demandRename_apply (b : Market (Transport.Site h) N) (A : Finset (Tensor F S))
    (σ : Coloring.B h → Coloring.B h) (W : ℕ)
    (hσ : ∀ i, b.name i (b.shape i).dst = inflate h σ i)
    (i : Transport.Site h) (u : Fin (Stock.copies (b.payload A) W (.inl i)))
    (j : Fin W) (he : u.val = j.val) (v : Bool) :
    (demandRename b A σ W hσ).eqv ⟨⟨.inl i, u⟩, v⟩ = ⟨⟨i, j⟩, v⟩ := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨j, hj⟩ := j
  change u = j at he
  subst j
  rfl

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol

open Spectral Routing
open scoped Classical

variable {K I S : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N M t : ℕ} {ρ : ℝ} (b : Market I N)
  {A : Finset (Tensor K S)} (a : Atlas N A M ρ) (g : b.Ports t)
  (h : ℕ) (ha : 0 ∉ A) (hh : a.Room (2 ^ h))

def perform (p : b.Request A → ℝ) :
    Executes (request b A) (edge K b) (b.policy a p (2 ^ h)) :=
  Executes.parallel (b.allocation a p (2 ^ h) g) fun i =>
    applyMove A b i (b.moveAt a p i) h ha (hh _ _ (b.moving a p i).1).1 (b.demand_slot a p i)

variable (μ d W : ℕ) (hr : b.ready A d) (hc : UniformCap N A M)
  (hw : Runs (b.payload A) (b.cap A d M) (b.decision a μ d (2 ^ h))
    (1203 * Fintype.card I * W) W 0 0)

def program :
    (Board.orders (request b A) (Stock.copies (b.payload A) W)).Expansion
      (fun j : Branch (b.payload A) (b.decision a μ d (2 ^ h)) W 0 =>
        Board.orders (edge K b)
          (edges (b.payload A) (b.decision a μ d (2 ^ h)) (b.tally A d M g) W 0 j)) :=
  execute_start _ _ _ _ _ (fun z => terminal A d M b g z hr hc)
    (fun z => perform b a g h ha hh (fun i => price μ (b.cap A d M i) (z i))) hw

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Classical

variable {K S I I' : Type} [Field K] [Fintype S] [Nonempty S] [DecidableEq S]
  {N : ℕ} (A : Finset (Tensor K S))

abbrev Near (b : Market I N) (s : I) := Σ i : I, {u : Fin (b.size i).val // b.name i u = s}

def placeReq {b : Market I N} {s : I} (j : Near b s)
    (l : Pin (localRequest (b.code j.1) A) j.2.1) : Pin (request b A) s :=
  ⟨b.request A j.1 l.1, (request_move b A j.1 l.1).local s
    (Board.movePort _ (b.name j.1) j.2 l.2)⟩

def placeEdge (K : Type) [Field K] {b : Market I N} {s : I} (j : Near b s)
    (l : Pin (localEdge K (b.code j.1)) j.2.1) : Pin (edge K b) s :=
  ⟨⟨j.1, l.1⟩, (edge_move K b j.1 l.1).local s
    (Board.movePort _ (b.name j.1) j.2 l.2)⟩

structure Match (b : Market I N) (c : Market I' N) (s : I) (v : I') where
  req : Pin (request b A) s ≃ Pin (request c A) v
  core : Pin (edge K b) s ≃ Pin (edge K c) v
  near : Near b s ≃ Near c v
  same : ∀ j, b.code j.1 = c.code (near j).1
  focus : ∀ j, j.2.1.val = (near j).2.1.val
  req_eq : ∀ j l l', HEq l l' → req (placeReq A j l) = placeReq A (near j) l'
  core_eq : ∀ j l l', HEq l l' → core (placeEdge K j l) = placeEdge K (near j) l'

variable [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  {A} {b : Market I N} {c : Market I' N} {s : I} {v : I'}
  {t t' : ℕ} (r : Match A b c s v) (g : b.Ports t) (g' : c.Ports t')

def Match.keys : Prop :=
  ∀ (j : Near b s) (x : Pin (request b A) s),
    g.key (b.home A x.1) j.1 = g'.key (c.home A (r.req x).1) (r.near j).1

def Match.depots : Prop :=
  ∀ (j : Near b s) (x : (b.code j.1).Req A) (x' : (c.code (r.near j).1).Req A),
    HEq x x' →
    ((b.depot A g (b.request A j.1 x)).1 = j.1 ↔
      (c.depot A g' (c.request A (r.near j).1 x')).1 = (r.near j).1)

end OAI.LinearAlgebra.MatrixExponent.Protocol
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Protocol
open Routing Spectral Classical

namespace Board

variable {K S T I : Type} [Field K] [Fintype S] [Fintype T] [Fintype I]
  {D : Board K S} {V : I → Board K S} (r : Expansion D V) (f : S ↪ T) {s : T}

theorem Expansion.placed (j : {i // f i = s}) (t : I) :
    (r.place f).kernel t s = (r.kernel t j.val).pull (movePort D f j) (movePort (V t) f j) := by
  funext h x y
  apply Fintype.prod_eq_single j
  intro i hi
  exact (hi (Subtype.ext (f.injective (i.property.trans j.property.symm)))).elim

theorem Expansion.absent (hj : ∀ i, f i ≠ s) (t : I) :
    (r.place f).kernel t s = (fun _ _ _ => 1) := by
  funext h x y
  exact Finset.prod_eq_one fun i _ => (hj i i.property).elim

omit [Field K] [Fintype S] [Fintype T] in
theorem Rename.find_source {Q : Board K T} (e : Rename (D.move f) Q) (x : Q.localPort s) :
    ∃ (i : {i // f i = s}) (p : D.localPort i.val), e.local s (movePort D f i p) = x := by
  let y := e.symm.local s x
  refine ⟨⟨D.owner y.val, y.property⟩, ⟨y.val, rfl⟩, ?_⟩
  exact Subtype.ext (e.eqv.apply_symm_apply x.val)

end Board

variable {K S I I' : Type} [Field K] [Fintype S] [Nonempty S]
  {N : ℕ} {b : Market I N} {c : Market I' N} {s : I} {v : I'} {A : Finset (Tensor K S)}

abbrev Spot (N : ℕ) := Σ x : Shape N, Fin x.1.val
def spot (j : Near b s) : Spot N := ⟨b.code j.1, j.2.1⟩

theorem Match.spot_eq (r : Match A b c s v) (j : Near b s) :
    spot j = spot (r.near j) :=
  Sigma.ext (r.same j) ((Fin.heq_ext_iff (congrArg (fun x : Shape N => x.1.val) (r.same j))).mpr
    (r.focus j))

def Match.symm (r : Match A b c s v) : Match A c b v s where
  req := r.req.symm
  core := r.core.symm
  near := r.near.symm
  same j := by simpa using (r.same (r.near.symm j)).symm
  focus j := (congrArg (fun v : Near c _ => v.2.1.val) (r.near.apply_symm_apply j)).symm.trans
    (r.focus (r.near.symm j)).symm
  req_eq j x y he := by
    apply r.req.symm_apply_eq.mpr
    have h := r.req_eq (r.near.symm j)
    rw [r.near.apply_symm_apply] at h
    exact (h _ _ he.symm).symm
  core_eq j x y he := by
    apply r.core.symm_apply_eq.mpr
    have h := r.core_eq (r.near.symm j)
    rw [r.near.apply_symm_apply] at h
    exact (h _ _ he.symm).symm

theorem placeReq_surj (x : Pin (request b A) s) (i : I) (j : (b.code i).Req A)
    (h : b.request A i j = x.1) :
    ∃ (u : {u // b.name i u = s}) (p : (localRequest (b.code i) A j).localPort u.val),
      placeReq A (⟨i, u⟩ : Near b s) ⟨j, p⟩ = x := by
  obtain ⟨k, x⟩ := x
  change _ = k at h
  subst k
  obtain ⟨u, p, hp⟩ := Board.Rename.find_source (b.name i) (request_move b A i j) x
  exact ⟨u, p, congrArg (Sigma.mk _) hp⟩

theorem placeEdge_surj (x : Pin (edge K b) s) (i : I) (j : (b.shape i).edges)
    (h : ⟨i, j⟩ = x.1) :
    ∃ (u : {u // b.name i u = s}) (p : (localEdge K (b.code i) j).localPort u.val),
      placeEdge K (⟨i, u⟩ : Near b s) ⟨j, p⟩ = x := by
  obtain ⟨k, x⟩ := x
  change _ = k at h
  subst k
  obtain ⟨u, p, hp⟩ := Board.Rename.find_source (b.name i) (edge_move K b i j) x
  exact ⟨u, p, congrArg (Sigma.mk _) hp⟩

end OAI.LinearAlgebra.MatrixExponent.Protocol
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transport

open Coloring
variable {F : Type} [Field F] {h n W z : ℕ}

private abbrev Row (h n : ℕ) := Tagged.row h (word n)
private abbrev Rows (h n : ℕ) := tree h (Row h n)
private abbrev Both (h n : ℕ) := Wire.pair (Rows h n) (Rows h n)
private abbrev Array (h n : ℕ) := B h → Val (Row h n)
private abbrev Table (h n : ℕ) := Layout (Row h n) (Rows h n) (B h)

private def names (y : Array h n) (i : B h) := Control.index h (y i).1

private theorem names_iff (y : Array h n) :
    ((List.ofFn y).map Prod.fst).Nodup ↔ Function.Bijective (names y) := by
  rw [List.map_ofFn, List.nodup_ofFn, ← Finite.injective_iff_bijective]
  constructor
  · exact fun hy => (Control.index h).injective.comp hy
  · exact fun hy i j he => hy (congrArg (Control.index h) he)

private theorem indexed_perm (x y : Array h n) (π : Equiv.Perm (B h)) (hx : names x = π) :
    (List.ofFn y).Perm (List.ofFn x) ↔
      ((List.ofFn y).map Prod.fst).Nodup ∧ ∀ i, (y i).2 = (x (π.symm (names y i))).2 := by
  have ident (i j) : (y i).1 = (x j).1 ↔ π.symm (names y i) = j := by
    rw [Equiv.symm_apply_eq, ← hx]
    exact (Control.index h).injective.eq_iff.symm
  constructor
  · intro he
    have hn := (names_iff x).mpr (hx.symm ▸ π.bijective)
    refine ⟨(he.symm.map _).nodup hn, fun i => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (he.subset (List.mem_ofFn.mpr ⟨i, rfl⟩))
    rw [(ident i j).mp (congrArg Prod.fst hj.symm), hj]
  · rintro ⟨hn, hm⟩
    apply ((hn.of_map Prod.fst).subperm ?_).perm_of_length_le (by simp)
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact List.mem_ofFn.mpr ⟨_, Prod.ext ((ident i _).mpr rfl).symm (hm i).symm⟩

private theorem source_perm (L : Table h n) (hL : ∀ x, List.ofFn (L.read x) = flatten h x) :
    ∃ π : Equiv.Perm (B h), ∀ x : Val (tree h (word n)), names (L.read (Tagged.label h x)) = π := by
  have he (x : Val (tree h (word n))) :
      (List.ofFn (L.read (Tagged.label h x))).map Prod.fst = flatten h (Tagged.indices h) := by
    rw [hL, Tagged.label_tags]
  let x₀ := (bits (tree h (word n))).symm (fun _ => false)
  have hn := (names_iff (L.read (Tagged.label h x₀))).mp (by rw [he]; exact Tagged.indices_nodup _)
  refine ⟨Equiv.ofBijective _ hn, fun x => ?_⟩
  have hh := (he x).trans (he x₀).symm
  simp only [List.map_ofFn] at hh
  exact congrArg (fun f => Control.index h ∘ f) (List.ofFn_injective hh)

private abbrev Embed (W z n : ℕ) := slots (word n) ↪ Fin W × Fin z

private def pad (e : Embed W z n) (x : Val (word n)) (j : Fin W × Fin z) :=
  if h : ∃ i, e i = j then bits (word n) x h.choose else false

private theorem pad_injective (e : Embed W z n) : Function.Injective (pad e) := by
  have atIndex (x : Val (word n)) (i : slots (word n)) : pad e x (e i) = bits (word n) x i := by
    have hp : ∃ j, e j = e i := ⟨i, rfl⟩
    rw [pad, dite_eq_left hp, e.injective hp.choose_spec]
  intro x y he
  apply (bits (word n)).injective
  funext i
  rw [← atIndex, ← atIndex, he]

private def packets (e : Embed W z n) (x : B h → Val (word n)) (i : Site h) : Data W z :=
  if hi : i.val < 2 ^ h then pad e (x ⟨i.val, hi⟩) else fun _ => false

private theorem compare_packets (e : Embed W z n) (x y : B h → Val (word n)) (σ : B h → B h) :
    (∀ i, packets e x i = packets e y (Routing.inflate h σ i)) ↔ ∀ i, x i = y (σ i) := by
  have lo (x : B h → Val (word n)) (i : B h) : packets e x (Routing.lowerHalf h i) = pad e (x i) := by
    simp [packets, Routing.lowerHalf, i.isLt]
  have lower (i : B h) : Routing.inflate h σ (Routing.lowerHalf h i) = Routing.lowerHalf h (σ i) := by
    simp [Routing.inflate, Routing.lowerHalf, i.isLt]
  constructor
  · intro he i
    apply pad_injective e
    simpa only [lower, lo] using he (Routing.lowerHalf h i)
  · intro he i
    by_cases hi : i.val < 2 ^ h
    · rw [show i = Routing.lowerHalf h ⟨i.val, hi⟩ from rfl, lower, lo, lo, he]
    · simp [Routing.inflate, packets, hi]

private abbrev Payload (h W z : ℕ) := Format.pair (Perm h) (.pair (Packet h W z) (Packet h W z))

private def routeData (e : Embed W z n) (L : Table h n) (π : Equiv.Perm (B h))
    (x : Val (Both h n)) : (Payload h W z).obj :=
  (names (L.read x.2), packets e (fun i => (L.read x.2 i).2),
    packets e (fun i => (L.read x.1 (π.symm i)).2))

private theorem read_bit (L : Table h n) (x : slots (Rows h n) → Bool)
    (i : B h) (j : slots (Row h n)) :
    bits (Row h n) (L.read ((bits (Rows h n)).symm x) i) j = x (L.positions (i, j)) := by
  simp [Layout.read]

private theorem packets_depend (e : Embed W z n) (L : Table h n)
    (f : slots (Rows h n) → slots (Both h n)) (r : B h → B h) :
    Install.Depends (fun x (ij : Site h × (Fin W × Fin z)) =>
      packets e (fun i => (L.read ((bits (Rows h n)).symm (x ∘ f)) (r i)).2) ij.1 ij.2) 1 := by
  rintro ⟨i, j⟩
  by_cases hi : i.val < 2 ^ h
  · by_cases hj : ∃ k, e k = j
    · let k := f (L.positions (r ⟨i.val, hi⟩, .inr hj.choose))
      refine ⟨{k}, by simp, fun x y he => ?_⟩
      simp only [packets, dite_eq_left hi, pad, dite_eq_left hj]
      have eq (x : slots (Both h n) → Bool) :
          bits (word n) (L.read ((bits (Rows h n)).symm (x ∘ f)) (r ⟨i.val, hi⟩)).2 hj.choose = x k :=
        read_bit L _ _ (.inr hj.choose)
      rw [eq, eq, he k (by simp)]
    · exact ⟨∅, by simp, fun _ _ _ => by simp [packets, hi, pad, hj]⟩
  · exact ⟨∅, by simp, fun _ _ _ => by simp [packets, hi]⟩

private theorem data_circuit (e : Embed W z n) (L : Table h n) (π : Equiv.Perm (B h)) :
    Circuit F (.wire (Both h n)) (Payload h W z) (routeData e L π)
      (wd (Both h n) + Install.localCost 1 * (Payload h W z).width) := by
  have hc : Install.Depends ((Payload h W z).code ∘ routeData e L π ∘ (bits (Both h n)).symm) 1 := by
    rintro (⟨i, j⟩ | ij | ij)
    · let k : slots (Both h n) := .inr (L.positions (i, .inl j))
      refine ⟨{k}, by simp, fun x y he => ?_⟩
      have eq (x : slots (Both h n) → Bool) :
          (Format.addr h).code (names (L.read ((bits (Rows h n)).symm (x ∘ Sum.inr))) i) j = x k := by
        change ((Control.decode h).symm (Control.index h
          (L.read ((bits (Rows h n)).symm (x ∘ Sum.inr)) i).1)) j = x k
        simp only [Control.decode, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
        exact read_bit L _ _ (.inl j)
      exact (eq x).trans ((he k (by simp)).trans (eq y).symm)
    · exact packets_depend e L Sum.inr id ij
    · exact packets_depend e L Sum.inl π.symm ij
  have hn := hc.bnet F
  rw [card_slots] at hn
  exact hn

private theorem wire_circuit {a b : Wire} {f : Val a → Val b} {m : ℕ} (hf : DNet F a b f m) :
    Circuit F (.wire a) (.wire b) f m := by
  apply Circuit.of_dnet (.refl _) (.refl _) hf
  intro x
  simp [Format.wire]

private def labels (h n : ℕ) (x : Val (input h n)) : Val (Both h n) :=
  (Tagged.label h x.1, x.2)

private def check (h n : ℕ) (x : Val (Both h n)) := decide (((flatten h x.2).map Prod.fst).Nodup)

private theorem check_circuit (F : Type) [Field F] (h n : ℕ) :
    Circuit F (.wire (Both h n)) .bit (check h n)
      (wd (Both h n) + 2 ^ h * wd (Row h n) + 400 * 2 ^ h * (h + 1) ^ 2 * (h + 1)) := by
  have tags := Tagged.mapRows_net (DNet.fst F (word h) (word n)) h
  have readTags := (DNet.snd F (Rows h n) (Rows h n)).comp tags
  have hc := readTags.comp (nodup_net F h h)
  simp only [Tagged.flatten_mapRows] at hc
  exact wire_circuit hc

private theorem compiled (e : Embed W z n) (L : Table h n) (π : Equiv.Perm (B h)) (hv : n ≤ W * z) :
    Circuit F (.wire (input h n)) (Exterior h W z)
      (fun x => (check h n (labels h n x), routeData e L π (labels h n x)))
      (1000000 * 2 ^ h * ((h + 1) ^ 4 + W * z)) := by
  have src := wire_circuit ((Tagged.label_net F h (word n)).par (DNet.id F (Rows h n)))
  have out := (check_circuit F h n).pair (data_circuit (F := F) e L π)
  apply (src.comp out).mono
  have hw : (Format.wire (Both h n)).width = wd (Both h n) := card_slots _
  have hp : (Payload h W z).width = 2 ^ h * h + 2 ^ (h + 1) * (W * z) + 2 ^ (h + 1) * (W * z) := by
    simp only [Format.width_pair, Format.width_vec, Format.width_addr]
    change 2 ^ h * h + (2 ^ (h + 1) * Fintype.card (Fin W × Fin z) +
      2 ^ (h + 1) * Fintype.card (Fin W × Fin z)) = _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, add_assoc]
  have size := Nat.mul_le_mul_left (2 ^ h) hv
  simp only [hw, hp, wd_tree, wd, wd_word, Install.localCost]
  ring_nf at size ⊢
  omega

theorem prepare (F : Type) [Field F] (h n W z : ℕ) (hv : n ≤ W * z) :
    ∃ f, Circuit F (.wire (input h n)) (Exterior h W z) f
      (1000000 * 2 ^ h * ((h + 1) ^ 4 + W * z)) ∧ Prepared F f := by
  classical
  let e : Embed W z n :=
    ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simpa using hv))).trans
      finProdFinEquiv.symm.toEmbedding
  obtain ⟨L, hL⟩ := Layout.exists_tree (Row h n) h
  obtain ⟨π, hπ⟩ := source_perm L hL
  refine ⟨_, compiled e L π hv, fun x => ?_⟩
  let y := L.read x.2
  let v := L.read (Tagged.label h x.1)
  have hcheck : check h n (labels h n x) = true ↔ ((List.ofFn y).map Prod.fst).Nodup := by
    simp only [check, labels, y, hL]
    exact decide_eq_true_iff
  constructor
  · exact fun hc => (names_iff y).mp (hcheck.mp hc)
  · have eq : (flatten h x.2).Perm (flatten h (Tagged.label h x.1)) ↔
        check h n (labels h n x) = true ∧
          ∀ i, packets e (fun j => (y j).2) i =
            packets e (fun j => (v (π.symm j)).2) (Routing.inflate h (names y) i) := by
      rw [compare_packets, hcheck, ← hL, ← hL]
      exact indexed_perm v y π (hπ _)
    unfold Tagged.tag Tagged.permuted
    congr 1
    exact propext eq

end OAI.LinearAlgebra.MatrixExponent.Transport
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transport
open Install

structure Book (h p z : ℕ) where
  g : ℕ
  b : ℕ
  pos : Port h p ↪ Idx g × Idx b

namespace Book

variable {h p z : ℕ} (B : Book h p z)

def field : Unit ⊕ slots (word B.b) ⊕ Fin z ≃ Fin (1 + B.b + z) :=
  Fintype.equivOfCardEq (by simp [Nat.add_assoc])

abbrev grid : Grid where
  g := B.g
  b := B.b
  r := 1 + B.b + z
  orientation := B.field (.inl ())
  ids i := B.field (.inr (.inl i))
  disjoint _ he := Sum.inr_ne_inl (B.field.injective he)

def atSlot (v : Idx B.g × Idx B.b) : Option (Port h p) :=
  if hit : ∃ i, B.pos i = v then some hit.choose else none

def src (a : Orders h p) (i : Port h p) : Idx B.b :=
  (B.pos (if (a i).2.1 then (a i).2.2 else i)).2

def data (a : Orders h p) (c : Site h → Channels p z) (i : Port h p) :
    Fin (1 + B.b + z) → Bool :=
  Sum.elim (fun _ => (a i).2.1)
    (Sum.elim ((Control.decode B.b).symm (B.src a i)) (fun t => c i.1 (i.2, t))) ∘ B.field.symm

def render (a : Orders h p) (c : Site h → Channels p z) : B.grid.Ports → Bool
  | (j, .inl k) => (B.atSlot (j, k)).elim false (fun i => (a i).1)
  | (j, .inr (k, v)) => (B.atSlot (j, k)).elim false (fun i => B.data a c i v)

def compatible (f : Port h p → ℕ) : Prop :=
  ∀ i j, f i = f j → (B.pos i).1 = (B.pos j).1

end Book
end OAI.LinearAlgebra.MatrixExponent.Transport
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transport.Book
open Install

variable {h p z : ℕ} (B : Book h p z) {g : Port h p → ℕ} {a : Orders h p}
variable (c : Site h → Channels p z)

private theorem at_pos (i : Port h p) : B.atSlot (B.pos i) = some i := by
  have hn : ∃ j, B.pos j = B.pos i := ⟨i, rfl⟩
  rw [atSlot, dite_eq_left hn, B.pos.injective hn.choose_spec]

private theorem marked_iff (j : Idx B.g) (k : Idx B.b) :
    k ∈ marked (B.grid.block (B.render a c) j) ↔ ∃ i ∈ Enabled a, B.pos i = (j, k) := by
  rw [mem_marked]
  change (B.atSlot (j, k)).elim false (fun i => (a i).1) = true ↔ _
  constructor
  · unfold atSlot
    split
    · rename_i hk
      exact fun hi => ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hk.choose_spec⟩
    · simp
  · rintro ⟨i, hi, he⟩
    rw [← he, at_pos]
    exact (Finset.mem_filter.mp hi).2

private theorem payload_eq {i : Port h p} {j : Idx B.g} {k : Idx B.b} (he : B.pos i = (j, k)) :
    payload (B.grid.block (B.render a c) j) k = B.data a c i := by
  funext t
  change (B.atSlot (j, k)).elim false (fun i => B.data a c i t) = _
  rw [← he, at_pos]
  rfl

private theorem data_id (i : Port h p) : B.grid.idOf (B.data a c i) = B.src a i := by
  have he : B.data a c i ∘ B.grid.ids = (Control.decode B.b).symm (B.src a i) := by
    funext t
    simp [grid, data, Function.comp_def]
  unfold Grid.idOf
  rw [he]
  exact Equiv.apply_symm_apply _ _

private theorem data_orientation (i : Port h p) :
    B.data a c i B.grid.orientation = (a i).2.1 := by simp [data]

private theorem same_src (hv : Valid g a) {i : Port h p} (hi : i ∈ Enabled a) :
    B.src a (a i).2.2 = B.src a i := by
  obtain ⟨_, he, ht, _⟩ := hv i hi
  simp only [src, ht, he]
  cases (a i).2.1 <;> rfl

private theorem unique_end (hc : B.compatible g) (hv : Valid g a) {i j : Port h p}
    (hi : i ∈ Enabled a) (hj : j ∈ Enabled a) (he : (B.pos i).1 = (B.pos j).1)
    (hd : B.src a i = B.src a j) (ho : (a i).2.1 = (a j).2.1) : i = j := by
  obtain ⟨_, hi', _, hgi⟩ := hv i hi
  obtain ⟨_, hj', _, hgj⟩ := hv j hj
  unfold src at hd
  rw [ho] at hd
  cases hjf : (a j).2.1
  · simp [hjf] at hd
    exact B.pos.injective (Prod.ext he hd)
  · simp [hjf] at hd
    have hh := (hc _ _ hgi).trans (he.trans (hc _ _ hgj).symm)
    rw [← hi', ← hj', B.pos.injective (Prod.ext hh hd)]

private theorem total :
    ∑ j, (marked (B.grid.block (B.render a c) j)).card = (Enabled a).card := by
  have he (j) : (marked (B.grid.block (B.render a c) j)).card =
      ((Enabled a).filter fun i => (B.pos i).1 = j).card := by
    symm
    refine Finset.card_bij (fun i _ => (B.pos i).2) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi, hh⟩ := Finset.mem_filter.mp hi
      exact (B.marked_iff c _ _).mpr ⟨i, hi, Prod.ext hh rfl⟩
    · intro i hi k hk e
      exact B.pos.injective (Prod.ext ((Finset.mem_filter.mp hi).2.trans
        (Finset.mem_filter.mp hk).2.symm) e)
    · intro k hk
      obtain ⟨i, hi, eq⟩ := (B.marked_iff c _ _).mp hk
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, congrArg Prod.fst eq⟩, congrArg Prod.snd eq⟩
  simp only [he]
  exact (Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ ((B.pos i).1))).symm

private theorem aligned (hc : B.compatible g) (hv : Valid g a) (j : Idx B.g) :
    Aligned B.grid.orientation B.grid.idOf (B.grid.block (B.render a c) j) := by
  constructor
  · intro k hk
    obtain ⟨i, hi, he⟩ := (B.marked_iff c _ _).mp hk
    rw [B.payload_eq c he, data_id]
    have ep : (B.pos i).1 = j := congrArg Prod.fst he
    apply (B.marked_iff c _ _).mpr
    unfold src
    split
    · obtain ⟨hm, _, _, hg⟩ := hv i hi
      exact ⟨_, hm, Prod.ext ((hc _ _ hg).trans ep) rfl⟩
    · exact ⟨i, hi, Prod.ext ep rfl⟩
  · intro k hk l hl he
    obtain ⟨u, hu, eu⟩ := (B.marked_iff c _ _).mp hk
    obtain ⟨v, hv', ev⟩ := (B.marked_iff c _ _).mp hl
    dsimp only at he
    rw [B.payload_eq c eu, B.payload_eq c ev, data_id, data_id, data_orientation,
      data_orientation] at he
    have eq := B.unique_end hc hv hu hv' ((congrArg Prod.fst eu).trans (congrArg Prod.fst ev).symm)
      (Prod.mk.inj he).1 (Prod.mk.inj he).2
    rw [eq, ev] at eu
    exact (congrArg Prod.snd eu).symm

private theorem data_flip (i j : Port h p) :
    B.data a c j = flip B.grid.orientation (B.data a c i) ↔
      (a j).2.1 = !(a i).2.1 ∧ B.src a j = B.src a i ∧
        ∀ t, c i.1 (i.2, t) = c j.1 (j.2, t) := by
  constructor
  · intro hd
    refine ⟨?_, (Control.decode B.b).symm.injective ?_, fun t => ?_⟩
    · simpa [data, Install.flip, grid] using congrFun hd (B.field (.inl ()))
    · funext k
      simpa [data, Install.flip, grid] using congrFun hd (B.field (.inr (.inl k)))
    · simpa [data, Install.flip, grid] using (congrFun hd (B.field (.inr (.inr t)))).symm
  · rintro ⟨ho, he, hc⟩
    funext k
    obtain ⟨_ | _ | _, rfl⟩ := B.field.surjective k <;> simp [data, Install.flip, grid, ho, he, hc]

private theorem joined (hc : B.compatible g) (hv : Valid g a) :
    (∀ j, Closed B.grid.orientation (B.grid.block (B.render a c) j)) ↔ Joins a c := by
  constructor
  · intro hs i hi
    have hm := (B.marked_iff c (B.pos i).1 (B.pos i).2).mpr ⟨i, hi, rfl⟩
    obtain ⟨k, hk, hh⟩ := hs _ _ hm
    obtain ⟨j, hj, ej⟩ := (B.marked_iff c _ _).mp hk
    rw [B.payload_eq c ej, B.payload_eq c (show B.pos i = ((B.pos i).1, (B.pos i).2) from rfl)] at hh
    obtain ⟨ho, he, hd⟩ := (B.data_flip c i j).mp hh
    obtain ⟨hm, _, ho', hg⟩ := hv i hi
    have eq := B.unique_end hc hv hj hm ((congrArg Prod.fst ej).trans (hc _ _ hg).symm)
      (he.trans (B.same_src hv hi).symm) (ho.trans ho'.symm)
    exact eq ▸ hd
  · intro hs j k hk
    obtain ⟨i, hi, he⟩ := (B.marked_iff c _ _).mp hk
    obtain ⟨hm, _, ho, hg⟩ := hv i hi
    have ep : (B.pos i).1 = j := congrArg Prod.fst he
    have eq : B.pos (a i).2.2 = (j, (B.pos (a i).2.2).2) :=
      Prod.ext ((hc _ _ hg).trans ep) rfl
    refine ⟨_, (B.marked_iff c _ _).mpr ⟨_, hm, eq⟩, ?_⟩
    rw [B.payload_eq c eq, B.payload_eq c he]
    exact (B.data_flip c _ _).mpr ⟨ho, B.same_src hv hi, hs i hi⟩

open Classical in
theorem rendered (B : Book h p z) (F : Type) [Field F] {g : Port h p → ℕ} {a : Orders h p}
    (hc : B.compatible g) (hv : Valid g a) (c : Site h → Channels p z) :
    B.grid.Valid (Enabled a).card (B.render a c) ∧
      B.grid.close F (B.render a c) = if Joins a c then 1 else 0 := by
  refine ⟨⟨B.aligned c hc hv, (B.total c).le⟩, ?_⟩
  unfold Grid.close
  congr 1
  exact propext (B.joined c hc hv)

end OAI.LinearAlgebra.MatrixExponent.Transport.Book
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transport.Book
open Coloring Install

variable {h p z : ℕ} (B : Book h p z) (A : Format)

private abbrev Input (h p z : ℕ) (A : Format) := (Controls h p A).pair (Buffer h p z)
private abbrev Dest (h p : ℕ) := Format.pair (.addr (h + 1)) (.addr p)
private abbrev Work := (Input h p z A).pins ⊕ (Port h p × slots (word B.b))

private def pin (u : Port h p × (Dest h p).pins) : (Input h p z A).pins :=
  .inl (u.1.1, .inr (u.1.2, .inr (.inr u.2)))

private def number (i : Port h p) := (Control.decode B.b).symm (B.pos i).2

private def mark (i : Port h p) : Work B A := .inl (.inl (i.1, .inr (i.2, .inl ())))
private def dir (i : Port h p) : Work B A := .inl (.inl (i.1, .inr (i.2, .inr (.inl ()))))
private def channel (i : Port h p) (t : Fin z) : Work B A := .inl (.inr (i.1, i.2, t))

private def emit (x : Work B A → Bool) : B.grid.Ports → Bool
  | (j, .inl k) => (B.atSlot (j, k)).elim false (fun i => x (mark B A i))
  | (j, .inr (k, v)) => (B.atSlot (j, k)).elim false fun i =>
    Sum.elim (fun _ => x (dir B A i))
      (Sum.elim (fun t => if x (dir B A i) then x (.inr (i, t)) else number B i t)
        (fun t => x (channel B A i t))) (B.field.symm v)

private theorem emit_local : Depends (emit B A) 2 := by
  classical
  rintro ⟨j, k | ⟨k, v⟩⟩ <;> simp only [emit] <;> cases B.atSlot (j, k)
  · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  · rename_i i
    exact ⟨{mark B A i}, by simp, fun _ _ he => he _ (by simp)⟩
  · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  · rename_i i
    rcases B.field.symm v with _ | t | t
    · exact ⟨{dir B A i}, by simp, fun _ _ he => he _ (by simp)⟩
    · refine ⟨{dir B A i, .inr (i, t)}, Finset.card_le_two, fun x y he => ?_⟩
      simp only [Option.elim_some, Sum.elim_inr, Sum.elim_inl]
      rw [he (dir B A i) (by simp), he (.inr (i, t)) (by simp)]
    · exact ⟨{channel B A i t}, by simp, fun _ _ he => he _ (by simp)⟩

private def prepare (x : (Input h p z A).pins → Bool) : Work B A → Bool :=
  Sum.elim x (fun u => number B ((Dest h p).code.symm (fun k => x (pin A (u.1, k)))) u.2)

private theorem emit_eq (x : (Input h p z A).pins → Bool) :
    emit B A (prepare B A x) =
      B.render (commands ((Input h p z A).code.symm x).1) ((Input h p z A).code.symm x).2 := by
  let a := commands ((Input h p z A).code.symm x).1
  let c := ((Input h p z A).code.symm x).2
  change emit B A (prepare B A x) = B.render a c
  funext u
  rcases u with ⟨j, k | ⟨k, v⟩⟩
  · rfl
  · simp only [emit, render]
    cases B.atSlot (j, k) with
    | none => rfl
    | some i =>
      simp only [Option.elim_some, data, Function.comp_apply]
      rcases B.field.symm v with _ | t | t
      · rfl
      · change (if (a i).2.1 then number B (a i).2.2 t else number B i t) =
          number B (if (a i).2.1 then (a i).2.2 else i) t
        split <;> rfl
      · rfl

theorem render_net (F : Type) [Field F] :
    Circuit F ((Controls h p A).pair (Buffer h p z)) (raw B.grid.Ports)
      (fun x => B.render (commands x.1) x.2)
      (1000000 * (2 ^ (h + 1 + p) * (1 + h + 1 + p) ^ 3 * (1 + B.b) +
        ((Controls h p A).pair (Buffer h p z)).width + Fintype.card B.grid.Ports)) := by
  have hi : Fintype.card (Port h p) = 2 ^ (h + 1 + p) := by simp [Fintype.card_prod, pow_add]
  have hk : Fintype.card (Dest h p).pins = h + 1 + p := by
    change (Dest h p).width = _
    rw [Format.width_pair, Format.width_addr, Format.width_addr]
  have hj : Fintype.card (slots (word B.b)) = B.b := by simp
  have get := BNet.table F (Port h p) (Dest h p).pins (slots (word B.b)) (h + 1 + p)
    hi hk (fun x => number B ((Dest h p).code.symm x))
  have left := (BNet.id F (Input h p z A).pins).pair (get.pull (pin (z := z) A))
  have net := left.comp ((emit_local B A).bnet F)
  unfold Circuit
  convert net.mono (n := 1000000 * (2 ^ (h + 1 + p) * (1 + h + 1 + p) ^ 3 * (1 + B.b) +
    (Input h p z A).width + Fintype.card B.grid.Ports)) (by
      simp only [Fintype.card_sum, Fintype.card_prod, hi, hk, hj, localCost, Format.width]
      ring_nf
      omega) using 1
  funext x
  exact (emit_eq B A x).symm

end OAI.LinearAlgebra.MatrixExponent.Transport.Book
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transport

open Coloring

noncomputable def NetworkModel.bill {F : Type} {h p W z : ℕ} (S : NetworkModel F h p W z) (B : Book h p z)
    (n m r : ℕ) : ℕ :=
  10000000 * (m + wd (input h n) + S.frame.width + S.latent.width +
    ((Perm h).pair S.selector).width + 2 ^ (h + 1 + p) * (1 + h + 1 + p) ^ 3 * (1 + B.b) +
    Fintype.card B.grid.Ports + 2 ^ (h + 1) * (r + (h + 1) ^ 4 + W * z) + 1)

end OAI.LinearAlgebra.MatrixExponent.Transport
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transport

open Coloring Install Classical

variable {F : Type} [Field F] {h p W z C n m r : ℕ}
    (S : NetworkModel F h p W z) (B : Book h p z)

private noncomputable def output (x : S.frame.obj) : B.grid.Ports → Bool :=
  B.render (commands x.2.1) x.2.2

private theorem semantics (hc : B.compatible S.group) (hs : S.Correct C)
    {prep : Val (input h n) → (Exterior h W z).obj} (hp : Prepared F prep)
    (x : Val (input h n)) :
    (∀ l, S.coeff (S.configure prep (x, l)) ≠ 0 →
      B.grid.Valid (C * W * 2 ^ h) (output S B (S.configure prep (x, l)))) ∧
    Tagged.tag F h (word n) x () =
      ∑ l : S.latent.obj, S.coeff (S.configure prep (x, l)) *
        B.grid.close F (output S B (S.configure prep (x, l))) := by
  obtain ⟨hb, he⟩ := hp x
  by_cases hv : (prep x).1 = true
  swap
  · simp only [NetworkModel.coeff, NetworkModel.configure]
    simp [he, hv]
  let σ := Equiv.ofBijective (prep x).2.1 (hb hv)
  let a := (prep x).2.2.1
  let b := (prep x).2.2.2
  obtain ⟨valid, value⟩ := hs σ a b
  let run (l : S.latent.obj) := S.dispatch (σ, S.selector.code.symm l.1)
  have score (l : S.latent.obj) :
      S.coeff (S.configure prep (x, l)) = S.value (run l) a b l.2 := by
    exact ite_eq_left hv
  have showPorts (l : S.latent.obj) :
      output S B (S.configure prep (x, l)) = B.render (commands (run l)) l.2 := rfl
  have ok (l : S.latent.obj) (hl : S.value (run l) a b l.2 ≠ 0) :
      B.grid.Valid (C * W * 2 ^ h) (B.render (commands (run l)) l.2) ∧
      B.grid.close F (B.render (commands (run l)) l.2) =
        if Joins (commands (run l)) l.2 then 1 else 0 := by
    obtain ⟨ht, hw⟩ := valid _ _ hl
    obtain ⟨⟨hg, hs⟩, he⟩ := B.rendered F hc ht l.2
    exact ⟨⟨hg, hs.trans hw⟩, he⟩
  simp only [score, showPorts]
  refine ⟨fun l hl => (ok l hl).1, ?_⟩
  simp only [hv, true_and] at he
  rw [he]
  trans ∑ l : S.latent.obj, S.value (run l) a b l.2 * (if Joins (commands (run l)) l.2 then 1 else 0)
  · rw [Fintype.sum_prod_type]
    exact value
  · apply Finset.sum_congr rfl
    intro l _
    by_cases hl : S.value (run l) a b l.2 = 0
    · simp [hl]
    · rw [(ok l hl).2]

theorem assemble (hc : B.compatible S.group) (hv : n ≤ W * z) (hs : S.Correct C)
    (hq : Circuit F ((Perm h).pair S.selector) (Controls h p S.config) S.dispatch m)
    (hk : Weight F S.localWeight r) :
    ∃ t ≤ S.bill B n m r, B.grid.Open F h n t (C * W * 2 ^ h) := by
  obtain ⟨f, hf, hp⟩ := prepare F h n W z hv
  have compute := S.configure_net hf hq
  have weight := (S.coeff_net hk).pre compute
  have proj := Circuit.project (F := F) (A := S.frame) (D := S.terminals)
    (f := Prod.snd) Sum.inr (fun _ _ => rfl)
  have output := (compute.comp proj).comp (B.render_net S.config F)
  obtain ⟨t, ht, net⟩ := emit B.grid S.latent weight output
    (fun x => (semantics S B hc hs hp x).1) (fun x => (semantics S B hc hs hp x).2)
  refine ⟨t, ht.trans ?_, net⟩
  simp only [NetworkModel.bill, Format.width_pair, pow_succ]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Transport
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transport
open Coloring Install

variable {F : Type} {h p W z n b m r : ℕ}

private theorem book (f : Port h p → ℕ) (hb : 1 ≤ b) (hb' : b ≤ h)
    (hs : ∀ i, (Finset.univ.filter (fun k => f k = i)).card ≤ 2 ^ (b - 1)) :
    ∃ B : Book h p z, B.compatible f ∧ B.g = h + p + 2 - b ∧ B.b = b := by
  have hcard : Fintype.card (Port h p) ≤ 2 ^ (h + p + 2 - b) * 2 ^ (b - 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add]
    rw [show h + p + 2 - b + (b - 1) = h + 1 + p by omega]
  have hh := exists_bins f _ _ hs (Nat.two_pow_pos _) hcard
  rw [← pow_succ', Nat.sub_add_cancel hb] at hh
  obtain ⟨e, he⟩ := hh
  exact ⟨⟨_, _, e⟩, he, rfl, rfl⟩

private theorem boundary (S : NetworkModel F h p W z) :
    S.frame.width + S.latent.width = (Controls h p S.config).width +
      ((Perm h).pair S.selector).width + 1 + 2 * 2 ^ (h + 1) * (W * z + 2 ^ p * z) := by
  unfold NetworkModel.frame NetworkModel.terminals NetworkModel.latent Exterior
  rw [Format.width_pair, Format.width_pair, Format.width_pair, Format.width_pair,
    Format.width_pair, Format.width_pair, Format.width_pair, Format.width_bit,
    Format.width_vec (h + 1) (raw _), Format.width_vec (h + 1) (raw _)]
  simp only [Format.width, raw, Fintype.card_prod, Fintype.card_fin]
  ring

private theorem grid_bound (B : Book h p z) (hg : B.g + B.b = h + p + 2) :
    Fintype.card B.grid.Ports = 2 ^ h * (4 * 2 ^ p) * (2 + B.b + z) := by
  simp only [Book.grid, Grid.Ports, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  rw [show 2 ^ B.b + 2 ^ B.b * (1 + B.b + z) = 2 ^ B.b * (2 + B.b + z) by ring, ← mul_assoc, ← pow_add, hg]
  ring

private def factor (p W : ℕ) := 10000000 * (100 + 100 * W + 100 * 2 ^ p * (2 + p) ^ 3)

private theorem bill_le (S : NetworkModel F h p W z) (B : Book h p z) (hg : B.g + B.b = h + p + 2)
    (hb : B.b ≤ h) (hn : n ≤ W * z) {T : ℕ}
    (hT : (100 + h) ^ 4 ≤ T) (hz : z ≤ T) (hr : r ≤ T)
    (hm : ((Perm h).pair S.selector).width + (Controls h p S.config).width + m ≤ 2 ^ (h + 1) * T) :
    S.bill B n m r ≤ 2 ^ h * factor p W * T := by
  have hp := Nat.one_le_pow h 2 (by decide)
  have hu : 2 + h ≤ T := by
    have := Nat.pow_le_pow_right (show 0 < 100 + h by omega) (by decide : 1 ≤ 4)
    simp only [pow_one] at this
    omega
  have hu' : (h + 1) ^ 4 ≤ T := (Nat.pow_le_pow_left (by omega) _).trans hT
  have he : wd (input h n) ≤ 2 ^ h * (2 * W + 1) * T := by
    simp only [wd, wd_tree, wd_word]
    calc
      _ ≤ 2 ^ h * (W * T) + 2 ^ h * (T + W * T) := by
        have := hn.trans (Nat.mul_le_mul_left W hz)
        gcongr; omega
      _ = _ := by ring
  have hh : (1 + h + 1 + p) ^ 3 * (1 + B.b) ≤ (2 + p) ^ 3 * T := calc
    _ ≤ ((2 + p) * (100 + h)) ^ 3 * (100 + h) := by gcongr <;> nlinarith only [hb]
    _ = (2 + p) ^ 3 * (100 + h) ^ 4 := by ring
    _ ≤ _ := by gcongr
  have hwide := Nat.mul_le_mul_left (2 ^ (h + 1 + p)) hh
  have hgrid : Fintype.card B.grid.Ports ≤ 2 ^ h * (4 * 2 ^ p) * (2 * T) := by
    rw [grid_bound B hg]; gcongr; omega
  have ht := Nat.mul_le_mul_left (2 * 2 ^ (h + 1)) (Nat.add_le_add
    (Nat.mul_le_mul_left W hz) (Nat.mul_le_mul_left (2 ^ p) hz))
  have endpt := Nat.mul_le_mul_left (2 ^ (h + 1))
    (Nat.add_le_add (Nat.add_le_add hr hu') (Nat.mul_le_mul_left W hz))
  have hone : 1 ≤ 2 ^ h * T := Nat.mul_pos (by omega) (by omega)
  have hframe := boundary S
  rw [← mul_assoc] at hwide
  calc
    _ ≤ 10000000 * (2 * (2 ^ (h + 1) * T) + 2 * (2 ^ h * T) + 2 * 2 ^ (h + 1) * (W * T + 2 ^ p * T) +
        2 ^ h * (2 * W + 1) * T + 2 ^ (h + 1 + p) * ((2 + p) ^ 3 * T) + 2 ^ h * (4 * 2 ^ p) * (2 * T) +
        2 ^ (h + 1) * (T + T + W * T)) := by unfold NetworkModel.bill; apply Nat.mul_le_mul_left; omega
    _ ≤ _ := by unfold factor; ring_nf; omega

private theorem absorb (K a j : ℕ) :
    K * (100 + j) ^ a ≤ (100 + j) ^ (Nat.clog 2 K + a) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.le_pow_clog (by decide : 1 < 2) K).trans
    (Nat.pow_le_pow_left (by omega) _))

theorem realize (F : Type) [Field F] (p W D : ℕ) :
    ∃ E : ℕ, ∀ (h n b j C : ℕ) (S : NetworkModel F h p W (2 ^ j)),
      1 ≤ b → b ≤ h → n ≤ W * 2 ^ j → S.Correct C →
      (∀ i, (Finset.univ.filter (fun k => S.group k = i)).card ≤ 2 ^ (b - 1)) →
      Cheap F (h + 1) (h + 1) ((Perm h).pair S.selector) (Controls h p S.config) S.dispatch D →
      Weight F S.localWeight (2 ^ j * (100 + j) ^ D) →
      ∃ (G : Grid) (m : ℕ), G.g = h + p + 2 - b ∧ G.b = b ∧ G.r = 1 + b + 2 ^ j ∧
        G.Open F h n m (C * W * 2 ^ h) ∧ m ≤ 2 ^ h * ((100 + h) ^ E + 2 ^ j * (100 + j) ^ E) := by
  let a := 2 * D + 4
  let K := factor p W
  refine ⟨Nat.clog 2 K + a, ?_⟩
  rintro h n b j C S hb hb' hn hcor hgrp ⟨m, hm, hc⟩ hw
  obtain ⟨B, hv, hg, hB⟩ := book (z := 2 ^ j) S.group hb hb' hgrp
  obtain ⟨t, ht, hopen⟩ := assemble S B hv hn hcor hm hw
  refine ⟨B.grid, t, hg, hB, congrArg (fun x => 1 + x + 2 ^ j) hB, hopen, ?_⟩
  let T := (100 + h) ^ a + 2 ^ j * (100 + j) ^ a
  have hh : (100 + h) ^ a ≤ T := Nat.le_add_right _ _
  have hj : 2 ^ j * (100 + j) ^ a ≤ T := Nat.le_add_left _ _
  have hd : (100 + (h + 1)) ^ D ≤ T := calc
    _ ≤ ((100 + h) ^ 2) ^ D := Nat.pow_le_pow_left (by nlinarith) _
    _ = (100 + h) ^ (2 * D) := (pow_mul ..).symm
    _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans hh
  have h4 : (100 + h) ^ 4 ≤ T := (Nat.pow_le_pow_right (by omega) (by omega)).trans hh
  have hz : 2 ^ j ≤ T := (Nat.le_mul_of_pos_right _ (by positivity)).trans hj
  have hr : 2 ^ j * (100 + j) ^ D ≤ T := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    (by omega))).trans hj
  have hcost := bill_le S B (by omega) (by omega) hn h4 hz hr (hc.trans (Nat.mul_le_mul_left _ hd))
  calc
    _ ≤ 2 ^ h * K * T := ht.trans hcost
    _ = 2 ^ h * (K * (100 + h) ^ a + 2 ^ j * (K * (100 + j) ^ a)) := by unfold T; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add (absorb K a h)
      (Nat.mul_le_mul_left _ (absorb K a j)))

end OAI.LinearAlgebra.MatrixExponent.Transport
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transport
open Filter

private theorem eventual_exp (E : ℕ) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ E ≤ r ^ j := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt E hr).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with j hj
  exact ((div_lt_one (pow_pos (by linarith) j)).mp hj).le

private theorem polynomial {j E A : ℕ} (hj : 100 ≤ j) (hA : 2 * E ≤ A) :
    (100 + j) ^ E ≤ j ^ A := by
  calc
    _ ≤ (j ^ 2) ^ E := Nat.pow_le_pow_left (by nlinarith) _
    _ = j ^ (2 * E) := (pow_mul ..).symm
    _ ≤ j ^ A := Nat.pow_le_pow_right (by omega) hA

private theorem dyadic {W A : ℕ} (hw : 4 ≤ W) (ha : 2 ≤ A) :
    ∀ᶠ h : ℕ in atTop, ∃ j ≤ h, h ^ A ≤ W * 2 ^ j ∧ W * 2 ^ j ≤ 2 * h ^ A ∧ 1 + h ≤ 2 ^ j := by
  filter_upwards [eventual_exp A (by norm_num : (1 : ℝ) < 2), eventually_ge_atTop (2 * W)]
    with h he hh
  have hh' : h ^ A ≤ 2 ^ h := by exact_mod_cast he
  have lb : W * (1 + h) ≤ h ^ A := calc
    _ ≤ h ^ 2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) ha
  have ub : h ^ A ≤ W * 2 ^ h := hh'.trans (Nat.le_mul_of_pos_left _ (by omega))
  have ex : ∃ j : ℕ, h ^ A ≤ W * 2 ^ j := ⟨h, ub⟩
  have hj := Nat.find_spec ex
  refine ⟨Nat.find ex, Nat.find_min' ex ub, hj, ?_, Nat.le_of_mul_le_mul_left (lb.trans hj) (by omega)⟩
  cases e : Nat.find ex with
  | zero => simp only [pow_zero, mul_one]; nlinarith
  | succ j =>
    have small := Nat.find_min ex (show j < Nat.find ex by omega)
    rw [pow_succ, ← mul_assoc]
    omega

private theorem scales {W E A : ℕ} (hw : 4 ≤ W) (ha : max 2 (2 * E) ≤ A)
    {ζ : ℝ} (hz : 0 < ζ) :
    ∀ᶠ h : ℕ in atTop, ∃ j ≤ h, h ^ A ≤ W * 2 ^ j ∧ W * 2 ^ j ≤ 2 * h ^ A ∧ 1 + h ≤ 2 ^ j ∧
      (((100 + h) ^ E + 2 ^ j * (100 + j) ^ E : ℕ) : ℝ) ≤ (h : ℝ) ^ A * (h : ℝ) ^ ζ := by
  have ha' : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  let r := ζ / A
  have hr : 0 < r := div_pos hz ha'
  have hex := eventual_exp (2 * E) (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hr)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hex.and (eventually_ge_atTop 100))
  have ht := (tendsto_rpow_atTop hz).comp tendsto_natCast_atTop_atTop
  filter_upwards [dyadic hw (le_trans (le_max_left ..) ha), eventually_ge_atTop (2 ^ n),
    ht.eventually_ge_atTop 2] with h hh hbig hζ
  change 2 ≤ (h : ℝ) ^ ζ at hζ
  obtain ⟨j, hj, hl, hu, hlarge⟩ := hh
  have hn' : n ≤ j := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h'.le
    omega
  obtain ⟨hsmall, h100⟩ := hn j hn'
  have hhalf : 2 * 2 ^ j ≤ h ^ A := by
    have := Nat.mul_le_mul_right (2 ^ j) hw
    omega
  have hhalf' : 2 * (2 : ℝ) ^ j ≤ (h : ℝ) ^ A := by exact_mod_cast hhalf
  have hpay : ((100 + j : ℕ) : ℝ) ^ E ≤ (h : ℝ) ^ ζ := calc
    _ ≤ (j : ℝ) ^ (2 * E) := by exact_mod_cast polynomial h100 (le_refl (2 * E))
    _ ≤ ((2 : ℝ) ^ r) ^ j := hsmall
    _ = ((2 : ℝ) ^ j) ^ r := by
      rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num)]
    _ ≤ ((h : ℝ) ^ A) ^ r := Real.rpow_le_rpow (by positivity)
      (by linarith [show 0 < (2 : ℝ) ^ j by positivity]) hr.le
    _ = _ := by rw [← Real.rpow_natCast_mul (by positivity), show (A : ℝ) * r = ζ from mul_div_cancel₀ _ ha'.ne']
  have hctrl : ((100 + h : ℕ) : ℝ) ^ E ≤ (h : ℝ) ^ A := by
    exact_mod_cast polynomial (h100.trans hj) (le_trans (le_max_right ..) ha)
  refine ⟨j, hj, hl, hu, hlarge, ?_⟩
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hpay hctrl ⊢
  nlinarith only [hctrl, mul_le_mul_of_nonneg_left hpay (by positivity : 0 ≤ (2 : ℝ) ^ j),
    mul_le_mul_of_nonneg_right hhalf' (by positivity : 0 ≤ (h : ℝ) ^ ζ),
    mul_le_mul_of_nonneg_left hζ (by positivity : 0 ≤ (h : ℝ) ^ A)]

theorem groups_of_local {F : Type} [Field F] (ht : LocalProtocol F) :
    Install.GroupProtocol F := by
  obtain ⟨C, hC⟩ := ht
  refine ⟨4 * C + 1, by exact_mod_cast (show 1 ≤ 4 * C + 1 by omega), fun τ hτ => ?_⟩
  obtain ⟨p, W, D, hW, hsite⟩ := hC τ hτ
  obtain ⟨E, hE⟩ := realize F p W D
  have hW' : 0 < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  refine ⟨(W : ℝ)⁻¹, inv_pos.mpr hW', p + 2, max 2 (2 * E), fun A hA ζ hζ => ?_⟩
  filter_upwards [hsite, scales hW hA hζ] with h hs hj
  obtain ⟨b, hpb, hbh, hb, hS⟩ := hs
  obtain ⟨j, hjh, hl, hu, he, hcost⟩ := hj
  obtain ⟨S, hcor, hgrp, hd, hw⟩ := hS j hjh
  obtain ⟨G, m, hg, hb', hr, hopen, hm⟩ :=
    hE h (h ^ A) b j C S (by omega) hbh hl hcor hgrp hd hw
  have hwidth : W * G.r ≤ 4 * h ^ A := calc
    _ ≤ W * (2 * 2 ^ j) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (W * 2 ^ j) := by ring
    _ ≤ _ := by omega
  refine ⟨G, m, C * W * 2 ^ h, by rwa [hb'], by omega, by omega, ?_, by omega, ?_, ?_, ?_, hopen⟩
  · apply (inv_mul_le_iff₀ hW').mpr
    exact_mod_cast hl.trans (Nat.mul_le_mul_left W (show 2 ^ j ≤ G.r by omega))
  · have := Nat.mul_le_mul_right G.r hW
    omega
  · have hv : C * W * 2 ^ h * G.r ≤ (4 * C + 1) * 2 ^ h * h ^ A := calc
      _ = C * 2 ^ h * (W * G.r) := by ring
      _ ≤ C * 2 ^ h * (4 * h ^ A) := Nat.mul_le_mul_left _ hwidth
      _ ≤ _ := by ring_nf; omega
    exact_mod_cast hv
  · calc
      (m : ℝ) ≤ (2 : ℝ) ^ h * (((100 + h) ^ E + 2 ^ j * (100 + j) ^ E : ℕ) : ℝ) := by exact_mod_cast hm
      _ ≤ (2 : ℝ) ^ h * ((h : ℝ) ^ A * (h : ℝ) ^ ζ) := mul_le_mul_of_nonneg_left hcost (by positivity)
      _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Transport
end
end

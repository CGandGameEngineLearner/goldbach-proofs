import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book091
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book095
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Packing Assembly Assembly.History
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F}
    (Q : Gadget F) (A : Attachment T) (L : BorderLimit F x y)
    (v : ℕ) (hv : 0 < v) (z Δ C B r : ℕ)

abbrev k := BatchDescent.Beat.k Δ
abbrev b := BatchDescent.Beat.b Q
abbrev gain := BatchDescent.Beat.gain Δ
def e := Nat.clog 2 (gain Δ * B)
def copies := B * gain Δ * B
def c := Nat.clog 2 (copies Δ B * z + 1)

abbrev meter := Template.Meter.bounded (c z Δ B) (1 / (L.denom : ℝ)) (1 / (2 : ℝ) ^ L.discount)

abbrev book (Q : Gadget F) (_A : Attachment T) (v : ℕ) (hv : 0 < v) (z B : ℕ) :=
  Book.make T.scheme Q v hv T.order (Finset.range (B * z + 1))
abbrev cap := (book Q A v hv z B).overhead (e Δ B) + 2 ^ (e Δ B) * T.scheme.ℓ
abbrev raw := T.after (T.scheme.h - r) Δ C (book Q A v hv z B) (e Δ B)
  (cap Q A v hv z Δ B) (meter L z Δ B)
abbrev next := (raw Q A L v hv z Δ C B r).sweep
abbrev slots := T.scheme.h - (T.scheme.h - r) + A.k
abbrev out := A.transport (next Q A L v hv z Δ C B r) (slots A r)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Packing Assembly Assembly.History Coloring
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {T : Template F}
    (Q : Gadget F) (A : Attachment T) (L : BorderLimit F x y)
    (v : ℕ) (hv : 0 < v) (z Δ C B r : ℕ) (p : Prices F)

abbrev target := A.shrink (next Q A L v hv z Δ C B r) (slots A r) (copies Δ B)
abbrev input := A.format.pair (T.Candidate ((T.scheme.h - r)) (b Q))
abbrev headed := A.format.pair (T.Headed ((T.scheme.h - r)) (b Q) Δ C)
abbrev requests := A.Requests (next Q A L v hv z Δ C B r) (slots A r) ((T.scheme.d) + 1)
def precision (T : Template F) (Δ C r : ℕ) :=
  let g := T.scheme.h - r
  T.size g + 2 ^ (Window.Tile.radius T.scheme.d + (T.scheme.h - g + 1)) + 2 ^ (T.degree g Δ C)

def prepareCost (Q : Gadget F) (T : Template F) (r : ℕ) (p : Prices F) :=
  let g := T.scheme.h - r
  let u := BatchDescent.Beat.parcel T r
  let v := BatchDescent.Beat.labels T r
  T.prepareCost g (b Q) u (p.fee (T.scheme.m + (T.scheme.d + 1) * (T.scheme.h - g)) u)
    v (p.fee (T.scheme.m + T.scheme.d) v)

def firstCost := 1000 * ((input Q A r).width + (headed Q A Δ C r).width) +
  prepareCost Q T r p + T.headedCost ((T.scheme.h - r)) (b Q) Δ C (BatchDescent.Beat.profile Q)
def secondCost :=
  let t := BatchDescent.Beat.walk Q T r
  A.groupedCost ((T.scheme.h - r)) (b Q) Δ C (book Q A v hv z B) (e Δ B) (cap Q A v hv z Δ B) (meter L z Δ B) t (p.fee ((T.scheme.m) + (T.scheme.d)) t) (precision T Δ C r)
def rebuildCost :=
  let u := 2 ^ (T.scheme.d) * (T.scheme.m) + 2 ^ T.scheme.h * A.ℓ
  let t := (Attachment.Inspect.Packet (T.scheme.m) (T.scheme.d) ((T.scheme.d) + 1) ((T.scheme.h - r)) (A.bundle (next Q A L v hv z Δ C B r) (slots A r) ((T.scheme.d) + 1))).width
  A.rebuildCost (next Q A L v hv z Δ C B r) (slots A r) ((T.scheme.d) + 1) u (p.fee ((T.scheme.m) + (T.scheme.d)) u) t (p.fee (((next Q A L v hv z Δ C B r)).scheme.m + ((next Q A L v hv z Δ C B r)).scheme.d) t)

def issueWidth := T.issueWidth ((T.scheme.h - r)) (b Q) Δ C (book Q A v hv z B) (e Δ B) (cap Q A v hv z Δ B) (meter L z Δ B) (A.Supplement ((T.scheme.h - r)) (e Δ B))
def arity := T.arity ((T.scheme.h - r)) (b Q) + BatchDescent.Beat.markWidth Q T r +
  issueWidth Q A L v hv z Δ C B r + 2 * ((next Q A L v hv z Δ C B r)).scheme.ℓ + A.rebuildWidth (next Q A L v hv z Δ C B r) (slots A r) ((T.scheme.d) + 1)
def range := ((T.scheme.d) + 1) * ((T.scheme.h - ((T.scheme.h - r)))) + T.degree ((T.scheme.h - r)) Δ C + ((T.scheme.h - ((T.scheme.h - r)))) + 1

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)

include h in
theorem pos : 0 < v := h.zpos.trans_le h.vpos

include h in
theorem cost_pos : 0 < P.load :=
  (Nat.cast_pos.mpr (Nat.mul_pos Q.pos (pos h))).trans_le h.load

include h in
theorem slack_pos : 0 ≤ σ := by
  have := cost_pos h
  exact nonneg_of_mul_nonneg_left (le_trans (by positivity) h.slack) (by positivity)

include h in
theorem enough (hK : 2 ^ (k Δ) ≤ K) : k Δ ≤ T.scheme.h - ((T.scheme.h - r)) := by
  rw [Nat.sub_sub_self h.group]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hK.trans h.room)

include h in
theorem slack (hK : 2 ^ (k Δ) ≤ K) (v : ℕ) (hv : v ≤ 2 ^ T.scheme.m) :
    (2 : ℝ) ^ (k Δ) * P.load * (v * 2 ^ ((T.scheme.h - r)) : ℕ) ≤ σ := by
  have := cost_pos h
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ r by positivity)
  apply le_trans _ h.slack
  push_cast
  rw [mul_assoc, mul_assoc (v : ℝ), ← pow_add, Nat.sub_add_cancel h.group, pow_add]
  gcongr
  · exact_mod_cast hK
  · exact_mod_cast hv

variable (q : (frame A L (Q.b * v) z payload Δ C P).state)

abbrev Poll := T.Selection ((T.scheme.h - r)) (Nat.sub_le _ _) (b Q) (k Δ) P.load Δ C q.val.q.core σ
  (Nat.mul_pos Q.pos (pos h))

theorem elect (hd : 0 < Δ) (hc : Δ ≤ C) (hk : 2 ^ (k Δ) ≤ K) : Nonempty (Poll h q) := by
  have hv : Fintype.card q.val.G.V ≤ 2 ^ T.scheme.m := by
    simpa using Fintype.card_le_of_injective _ q.val.q.core.post.host.injective
  exact T.selection ((T.scheme.h - r)) (Nat.sub_le _ _) (b Q) (k Δ) P.load Δ C q.val.q.core σ _
    hd (hd.trans_le hc) (BatchDescent.Beat.positive Δ) (enough h hk)
    (cost_pos h) q.property.1.bounded (BatchDescent.Beat.bins Δ) (slack h hk _ hv) (by simp [h.full])

abbrev Ticket := T.Branch Q ((T.scheme.h - r)) (Nat.sub_le _ _) (b Q) (k Δ) P.load Δ C v σ (Nat.mul_pos Q.pos (pos h))

def ticket (s : Poll h q) (i : s.choices) : Ticket (Δ := Δ) (C := C) h where
  T := q.val.T
  x := q.val.a
  y := q.val.b
  L := q.val.L
  G := q.val.G
  r := q.val.raw.1
  p := q.val.q.core
  s := s
  i := i
  v := ((Classical.choice q.property.1.live, 0), ⟨0, 0⟩)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)
  (q : (frame A L (Q.b * v) z payload Δ C P).state) (s : Poll h q) (i : s.choices)
  (hd : 0 < Δ) (hc : Δ ≤ C)

include hd in
theorem estimates :
    ((Template.Branch.layout (ticket h q s i) hc)).Bounded ((4 * Δ) ^ 900) ((4 * C) ^ 900) (gain Δ * P.load) ∧
    (((Template.Branch.layout (ticket h q s i) hc)).X : ℝ) ≤ Q.ratio * P.width + (L.total + σ) ∧
    q.val.G.Preserves (Template.Branch.layout (ticket h q s i) hc) ∧ (((Template.Branch.layout (ticket h q s i) hc)).mass : ℝ) ≤ P.mass + 2 * P.width := by
  obtain ⟨bounds, width, preserve, mass, _⟩ :=
    ((ticket h q s i)).estimates hc hd (slack_pos h) (cost_pos h).le q.property.1.bounded
  refine ⟨⟨bounds.1, bounds.2.1, ?_⟩, ?_, preserve, ?_⟩
  · intro u j
    refine (bounds.2.2 u j).trans ?_
    simp only [gain, BatchDescent.Beat.gain, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    have := cost_pos h
    gcongr; norm_num
  · exact width.trans (add_le_add (mul_le_mul_of_nonneg_left q.property.1.width Q.ratio_bounds.1)
      (add_le_add_left q.property.1.total _))
  · rw [mass, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add q.property.1.mass (mul_le_mul_of_nonneg_left q.property.1.width (by norm_num))

include hd in
theorem mass : ((Template.Branch.layout (ticket h q s i) hc)).mass ≤ q.val.L.cap := by
  rw [q.property.1.cap]
  exact Nat.cast_le.mp ((estimates h q s i hd hc).2.2.2.trans h.history)

include hd in
theorem room : ((Template.Branch.state (ticket h q s i) (BatchDescent.Beat.choices Q))).Room (e Δ B) := by
  apply ((ticket h q s i)).room (BatchDescent.Beat.choices Q) hd (cost_pos h).le q.property.1.bounded _ q.property.1.span
  have hh := Nat.le_pow_clog (by decide : 1 < 2) (gain Δ * B)
  have hv : gain Δ * B * z ≤ 2 ^ (e Δ B) * v := Nat.mul_le_mul hh h.vpos
  calc
    _ = (gain Δ : ℝ) * P.load := by simp only [gain, BatchDescent.Beat.gain, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (gain Δ : ℝ) * (B * z) := mul_le_mul_of_nonneg_left h.ceiling (Nat.cast_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact_mod_cast hv

theorem ready : ((ticket h q s i)).Ready (BatchDescent.Beat.choices Q) hc (book Q A v (pos h) z B) (room h q s i hd) (cap Q A v (pos h) z Δ B) := by
  apply ((ticket h q s i)).direct (BatchDescent.Beat.choices Q) hc hd (book Q A v (pos h) z B) (room h q s i hd) q.property.1.neutral
  intro j
  exact History.Book.represent T.scheme Q v (pos h) T.order (Finset.range (B * z + 1))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (size_bound h q j)))

include hd in
theorem valid : (meter L z Δ B).Valid (Template.Branch.layout (ticket h q s i) hc) :=
  valid_of_charge h q (gain Δ) (Template.Branch.layout (ticket h q s i) hc) (mass h q s i hd hc) (estimates h q s i hd hc).1.2.2

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)
  (q : (frame A L (Q.b * v) z payload Δ C P).state) (s : Poll h q) (i : s.choices)
  (hd : 0 < Δ) (hc : Δ ≤ C)

abbrev query : A.Query (raw Q A L v (pos h) z Δ C B r) (slots A r) (T.scheme.d + 1) := A.query (book Q A v (pos h) z B) (cap Q A v (pos h) z Δ B) (meter L z Δ B) (BatchDescent.Beat.choices Q) hc (ticket h q s i) (room h q s i hd) q.val.raw.2
abbrev posted : ((raw Q A L v (pos h) z Δ C B r)).Encodes (query h q s i hd hc).fresh (Template.Branch.layout (ticket h q s i) hc) := ((ticket h q s i)).encodes (BatchDescent.Beat.choices Q) hc (book Q A v (pos h) z B) (room h q s i hd) (cap Q A v (pos h) z Δ B) (meter L z Δ B) hd (ready h q s i hd hc) (valid h q s i hd hc)

theorem active : Attachment.Relocation.WriteActive (posted h q s i hd hc) ((query h q s i hd hc)).active := by
  intro x j
  exact (((ticket h q s i)).board (BatchDescent.Beat.choices Q)).live_at (book Q A v (pos h) z B) (room h q s i hd) (cap Q A v (pos h) z Δ B) hc (((ticket h q s i)).s.canonical_live (BatchDescent.Beat.choices Q) ((ticket h q s i)).i ((ticket h q s i)).v) x j

theorem moves : ((query h q s i hd hc)).R.Moves q.val.q (posted h q s i hd hc) (A.newSlot (ticket h q s i) q.val.q.slot) :=
  A.grouped_moves (ticket h q s i) (book Q A v (pos h) z B) _ (cap Q A v (pos h) z Δ B) (meter L z Δ B) hc (BatchDescent.Beat.choices Q) hd (room h q s i hd) (ready h q s i hd hc) (valid h q s i hd hc) q.val.q rfl

theorem agrees : ((query h q s i hd hc)).M.Agrees q.val.q.core.post.toPresentation ((posted h q s i hd hc)).post.toPresentation :=
  ((ticket h q s i)).move_agrees (BatchDescent.Beat.choices Q) hc (book Q A v (pos h) z B) (room h q s i hd) (cap Q A v (pos h) z Δ B) (ready h q s i hd hc)

def result := ((query h q s i hd hc)).apply (moves h q s i hd hc) (active h q s i hd hc) (agrees h q s i hd hc) (show ((raw Q A L v (pos h) z Δ C B r)).full = true from h.full)

theorem fits : (result h q s i hd hc).Fits payload := ((query h q s i hd hc)).fits (moves h q s i hd hc) (active h q s i hd hc) (agrees h q s i hd hc) (show ((raw Q A L v (pos h) z Δ C B r)).full = true from h.full) q.property.2

theorem spare : A.Sparse ((raw Q A L v (pos h) z Δ C B r)).sweep (slots A r) (copies Δ B) (result h q s i hd hc).raw := by
  obtain ⟨δ, hδ, hl, hb'⟩ := charges h q (gain Δ) (Template.Branch.layout (ticket h q s i) hc) (estimates h q s i hd hc).1.2.2
  exact ((query h q s i hd hc)).spare (moves h q s i hd hc) (active h q s i hd hc) (agrees h q s i hd hc) (show ((raw Q A L v (pos h) z Δ C B r)).full = true from h.full) hδ hl hb'

theorem exterior (l : MatrixExponent.slots x ⊕ MatrixExponent.slots y) :
    let a := ((result h q s i hd hc).q.pres.boundary l).val
    let b := (q.val.q.pres.boundary l).val
    ((query h q s i hd hc)).sweep.R.kept q.val.raw a.1.1 = some b.1.1 ∧ a.1.2 = A.outer ((raw Q A L v (pos h) z Δ C B r)).sweep b.1.2 ∧ a.2.val = b.2.val :=
  ((query h q s i hd hc)).exterior (moves h q s i hd hc) (active h q s i hd hc) (agrees h q s i hd hc) (show ((raw Q A L v (pos h) z Δ C B r)).full = true from h.full) l

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)

variable (hd : 0 < Δ) (hc : Δ ≤ C) (hk : 2 ^ (k Δ) ≤ K)
    (hs : range (T := T) Δ C r ≤ T.scheme.m)

include h hk hs in
theorem address (j : ℕ) (lo : T.scheme.m ≤ j) (hi : j ≤ T.scheme.m + range (T := T) Δ C r) :
    1 ≤ j ∧ j ≤ p.w := by
  have hh := h.upper
  have := (BatchDescent.Beat.positive Δ).trans (enough h hk)
  unfold range at *
  omega

variable (s : ∀ q : (frame A L (Q.b * v) z payload Δ C P).state, Poll h q)

def start (i : ((frame A L (Q.b * v) z payload Δ C P)).state) (l : ((T.Candidate ((T.scheme.h - r)) (b Q))).obj) (u : Val x) (w : Val y) : ((Format.pair (headed Q A Δ C r) (Attachment.payload x y payload T.scheme.m))).obj :=
  ((i.val.raw, T.headed ((T.scheme.h - r)) (Nat.sub_le ..) (b Q) Δ C Q
    (T.prepared ((T.scheme.h - r)) (Nat.sub_le ..) (b Q) (k Δ) P.load Δ C (i.val.raw.1, l))), i.val.data i.property.2 u w)

include hk hs in
theorem first {u : ℕ} {W : Set (Table F)} (hu : 3 ≤ u)
    (fit : arity Q A L v (pos h) z Δ C B r ≤ u)
    (keys : (T.keys ((T.scheme.h - r)) (b Q) (k Δ) P.load Δ C : Set _) ⊆ W) (mark : T.markTable ((T.scheme.h - r)) (b Q) ∈ W) :
    Assembly.Computes F u W (((frame A L (Q.b * v) z payload Δ C P)).port.pair (T.Candidate ((T.scheme.h - r)) (b Q))) (Format.pair (headed Q A Δ C r) (Attachment.payload x y payload T.scheme.m))
      (fun t : (((frame A L (Q.b * v) z payload Δ C P)).state × ((T.Candidate ((T.scheme.h - r)) (b Q))).obj) × Val x × Val y => (((frame A L (Q.b * v) z payload Δ C P)).encode t.1.1 t.2.1 t.2.2, t.1.2))
      (fun t => start (Q := Q) (r := r) t.1.1 t.1.2 t.2.1 t.2.2)
      (fun t => if (((s t.1.1).selector (BatchDescent.Beat.choices Q)).read t.1.2).isSome then 1 else 0)
      (firstCost Q A Δ C r p + 200 * ((Attachment.payload x y payload T.scheme.m)).width) := by
  let A₀ := (A.port x y payload).pair (T.Candidate ((T.scheme.h - r)) (b Q))
  let A₁ := (T.format.pair (A.port x y payload)).pair (T.Candidate ((T.scheme.h - r)) (b Q))
  let A₂ := (T.Headed ((T.scheme.h - r)) (b Q) Δ C).pair (T.scheme.format.pair (A.port x y payload))
  let I := (((frame A L (Q.b * v) z payload Δ C P)).state × ((T.Candidate ((T.scheme.h - r)) (b Q))).obj) × Val x × Val y
  let load : A₀.obj → A₁.obj := fun x => ((x.1.1.1, x.1), x.2)
  let save : A₂.obj → ((Format.pair (headed Q A Δ C r) (Attachment.payload x y payload T.scheme.m))).obj := fun x => ((x.2.2.1, x.1), x.2.2.2)
  have hload : Circuit F A₀ A₁ load (A₀.width + 2 * A₁.width) :=
    Circuit.project (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inl) Sum.inr)
      (by rintro x ((i|i)|i) <;> rfl)
  have hsave : Circuit F A₂ (Format.pair (headed Q A Δ C r) (Attachment.payload x y payload T.scheme.m)) save (A₂.width + 2 * ((Format.pair (headed Q A Δ C r) (Attachment.payload x y payload T.scheme.m))).width) :=
    Circuit.project (Sum.elim (Sum.elim (Sum.inr ∘ Sum.inr ∘ Sum.inl) Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr))
      (by rintro x ((i|i)|i) <;> rfl)
  let E (t : I) : A₀.obj := (((frame A L (Q.b * v) z payload Δ C P)).encode t.1.1 t.2.1 t.2.2, t.1.2)
  have h₁ := Assembly.Computes.of_map (L := W) (x := E) (Map.circuit hu hload) (fun _ => rfl)
  have hpos := (BatchDescent.Beat.positive Δ).trans (enough h hk)
  have hb := address h hk hs (T.scheme.m + (T.scheme.d + 1) * ((T.scheme.h - ((T.scheme.h - r))))) (Nat.le_add_right ..) (by unfold range; omega)
  have hj : T.scheme.m + T.scheme.d ≤ T.scheme.m + (T.scheme.d + 1) * ((T.scheme.h - ((T.scheme.h - r)))) :=
    Nat.add_le_add_left ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpos)) _
  have hm := address h hk hs (T.scheme.m + T.scheme.d) (Nat.le_add_right ..) (by unfold range; omega)
  unfold arity at fit
  have ar : BatchDescent.Beat.markWidth Q T r ≤ u := by omega
  have hp : 4 * Q.b ≤ 2 ^ (BatchDescent.Beat.profile Q) := (Nat.le_add_left ..).trans Nat.lt_two_pow_self.le
  have hs' := T.start_net Q ((T.scheme.h - r)) (Nat.sub_le ..) (b Q) (k Δ) P.load Δ C (A.port x y payload)
    hu hpos (p.access hu hb.1 hb.2 (BatchDescent.Beat.parcel T r)) le_rfl
    (p.access hu hm.1 hm.2 (BatchDescent.Beat.labels T r)) le_rfl (by omega) keys ar mark
    (BatchDescent.Beat.profile Q) (Nat.le_add_right ..) hp (load ∘ E) (fun i => i.1.1.val.q.core.reciprocal)
  have all := (h₁.comp hs').comp (Assembly.Computes.of_map (Map.circuit hu hsave) (fun _ => rfl))
  simp only [one_mul, mul_one] at all
  obtain ⟨f, hf, he⟩ := all
  refine ⟨f, hf.mono ?_, fun i t => (he i t).trans ?_⟩
  · unfold firstCost prepareCost
    simp only [A₀, A₁, A₂, input, headed, Attachment.port, Attachment.format, Format.width_pair, Template.format]
    omega
  · have hw := (s i.1.1).valid_eq (BatchDescent.Beat.choices Q) i.1.2
    change (@ite F (start (Q := Q) (r := r) i.1.1 i.1.2 i.2.1 i.2.2 = t) (Classical.propDecidable _) (T.valid ((T.scheme.h - r)) (b Q) Q
      (T.prepared ((T.scheme.h - r)) (Nat.sub_le ..) (b Q) (k Δ) P.load Δ C (i.1.1.val.raw.1, i.1.2))) 0) = _
    rw [hw]
    dsimp only
    cases ((s i.1.1).selector (BatchDescent.Beat.choices Q)).read i.1.2 <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)
  (q : (frame A L (Q.b * v) z payload Δ C P).state) (s : Poll h q)
  (hd : 0 < Δ) (hc : Δ ≤ C)

theorem expands (x' : Val x) (y' : Val y) :
    ∑ i : s.choices, (query h q s i hd hc).sweep_weight * (result h q s i hd hc).diagram.eval x' y' =
      q.val.diagram.eval x' y' := by
  let G (i : s.choices) : Diagram F q.val.a q.val.b := ((ticket h q s i).layout hc).diagram
  have he (a b) : ∑ i, (G i).eval a b = q.val.G.diagram.eval a b :=
    s.group.eval_contract s.matching Q (q.val.G.regroup _ (Nat.sub_le _ _)).units (pos h) a b
  refine Eq.trans ?_ (q.val.Z.attach_sum q.val.G.diagram G he x' y')
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (q.val.Z.attach_factor (posted h q s i hd hc).post.toPresentation x' y').symm

variable (i : s.choices)

theorem preserved (hΔ : 3 ≤ Δ) (hg : gain Δ ≤ K) :
    Ready (A.transport (raw Q A L v (pos h) z Δ C B r).sweep (slots A r)) L z (Δ ^ degreePower) (C ^ degreePower) (after L P K Q.ratio 1 σ) (result h q s i hd hc) := by
  have env := estimates h q s i hd hc
  have bounds := env.1
  have width := env.2.1
  have stayed := env.2.2.1
  have mass := env.2.2.2
  have ha := q.property.1
  let post := posted h q s i hd hc
  let root := query h q s i hd hc
  have live : Nonempty ((Template.Branch.layout (ticket h q s i) hc)).V := ⟨(((ticket h q s i)).v.1.1, ((ticket h q s i)).v.2)⟩
  have low : ∀ j, v ≤ post.post.toPresentation.borderWidth j :=
    (ready h q s i hd hc).floor (fun j => (Nat.le_mul_of_pos_left _ Q.pos).trans (ha.span j))
  refine moved_ready q.val root (Template.Branch.layout (ticket h q s i) hc) q.val.q post _ (moves h q s i hd hc) (active h q s i hd hc)
    (agrees h q s i hd hc) (show (raw Q A L v (pos h) z Δ C B r).full = true from h.full)
    ha live ?_ low stayed ⟨?_, ?_, ?_⟩ ?_ mass
  · intro he
    have hit : Δ ^ 1 < Δ ^ degreePower := Nat.pow_lt_pow_right (by omega) (by decide)
    exact (not_lt_of_ge he (hΔ.trans_lt (by rw [pow_one] at hit; exact hit))).elim
  · exact fun j => (bounds.1 j).trans (Reduction.power_growth hΔ 900 degreePower rfl)
  · exact fun j => (bounds.2.1 j).trans (Reduction.power_growth (hΔ.trans hc) 900 degreePower rfl)
  · intro u j
    change ((Template.Branch.layout (ticket h q s i) hc)).load u j ≤ (K : ℝ) * P.load
    exact (bounds.2.2 u j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (cost_pos h).le)
  · change (((Template.Branch.layout (ticket h q s i) hc)).X : ℝ) ≤ Q.ratio * P.width + 1 * (L.total + σ)
    rw [one_mul]
    exact width

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)
  (s : ∀ q : (frame A L (Q.b * v) z payload Δ C P).state, Poll h q)
  (hd : 0 < Δ) (hc : Δ ≤ C) (hk : 2 ^ (k Δ) ≤ K) (hs : range (T := T) Δ C r ≤ T.scheme.m)

abbrev Path := Σ q : (frame A L (Q.b * v) z payload Δ C P).state, (s q).choices

def mid (i : Path h s) : (headed Q A Δ C r).obj := (i.1.val.raw, (ticket h i.1 (s i.1) i.2).head (BatchDescent.Beat.choices Q))

abbrev issued (i : Path h s) := query h i.1 (s i.1) i.2 hd hc

include hk hs in
theorem second : ∃ gate : Table F, Processor.arity gate = issueWidth Q A L v (pos h) z Δ C B r ∧
    ∀ {u : ℕ} {W : Set (Table F)}, 3 ≤ u → arity Q A L v (pos h) z Δ C B r ≤ u →
    gate ∈ W → BatchDescent.Snapshot.sweepTable (raw Q A L v (pos h) z Δ C B r) ∈ W →
    Assembly.Computes F u W (headed Q A Δ C r) (requests Q A L v (pos h) z Δ C B r)
      (mid h s) (fun i => (issued h s hd hc i).sweep.requests)
      (fun i => (issued h s hd hc i).sweep_weight)
      (secondCost Q A L v (pos h) z Δ C B r p + A.sweepCost (raw Q A L v (pos h) z Δ C B r) (slots A r) ((T.scheme.d + 1))) := by
  let q (i : Path h s) := ticket h i.1 (s i.1) i.2
  let rm (i : Path h s) := room h i.1 (s i.1) i.2 hd
  obtain ⟨gate, hw, hnet⟩ := A.grouped_net (book Q A v (pos h) z B) (cap Q A v (pos h) z Δ B) (meter L z Δ B) (BatchDescent.Beat.choices Q) hc q rm (fun i => i.1.val.raw.2)
    (fun i => ready h i.1 (s i.1) i.2 hd hc)
  refine ⟨gate, hw, ?_⟩
  intro u W hu fit hg hgate
  let l := precision T Δ C r
  have hl : T.size ((T.scheme.h - r)) ≤ l := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hh : 2 ^ (Window.Tile.radius T.scheme.d + (((T.scheme.h - ((T.scheme.h - r)))) + 1)) ≤ l :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hq : 2 ^ (T.degree ((T.scheme.h - r)) Δ C) ≤ l := Nat.le_add_left ..
  unfold arity at fit
  have hi : issueWidth Q A L v (pos h) z Δ C B r ≤ u := by omega
  have he : 2 * ((next Q A L v (pos h) z Δ C B r)).scheme.ℓ ≤ u := by omega
  have hn := (BatchDescent.Beat.positive Δ).trans (enough h hk)
  have hd' : T.scheme.d ≤ (T.scheme.d + 1) * ((T.scheme.h - ((T.scheme.h - r)))) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hn)
  have ha := address h hk hs (T.scheme.m + T.scheme.d) (Nat.le_add_right ..) (by unfold range; omega)
  have out := hnet hu hg hi (p.access hu ha.1 ha.2 (BatchDescent.Beat.walk Q T r)) le_rfl hl hh hq
  have run := out.comp (Attachment.Query.sweep_net (issued h s hd hc) hu he hgate)
  simp only [one_mul] at run
  exact run

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Packing Assembly Coloring BatchDescent.Trail
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)
  (s : ∀ q : (frame A L (Q.b * v) z payload Δ C P).state, Poll h q)
  (hd : 0 < Δ) (hc : Δ ≤ C) (hk : 2 ^ (k Δ) ≤ K) (hs : range (T := T) Δ C r ≤ T.scheme.m)

abbrev swept (i : Path h s) := (issued h s hd hc i).sweep
abbrev moved (i : Path h s) := result h i.1 (s i.1) i.2 hd hc

private def step (d : ℕ) (i : Coloring.B (d + 1)) : Option (Coloring.B d) :=
  if h : i.val < 2 ^ d then some ⟨i.val, h⟩ else none

private theorem nav (i : Path h s) (j : Coloring.B ((next Q A L v (pos h) z Δ C B r)).scheme.m) (l : Coloring.B ((T.scheme.d + 1))) :
    (swept h s hd hc i).M.nav j l =
      (step T.scheme.d l).elim (T.parent ((T.scheme.h - r)) j) (T.nav (swept h s hd hc i).old.1 (T.parent ((T.scheme.h - r)) j)) := by
  change subroundNav (U := ((next Q A L v (pos h) z Δ C B r)).scheme) (T.parent ((T.scheme.h - r))) i.1.val.raw.1.1 j l = _
  unfold subroundNav step
  split <;> rfl

private theorem parent (i : Path h s) (j : Coloring.B ((next Q A L v (pos h) z Δ C B r)).scheme.m) :
    (swept h s hd hc i).M.nav j (hop T.scheme.d none) = (swept h s hd hc i).R.parent j :=
  nav_hop (U := ((next Q A L v (pos h) z Δ C B r)).scheme) (T.parent ((T.scheme.h - r))) i.1.val.raw.1.1 j none

include hk hs in
theorem rebuild {u : ℕ} {W : Set (Table F)} (hu : 3 ≤ u)
    (fit : arity Q A L v (pos h) z Δ C B r ≤ u)
    (allow : A.rebuildGate (next Q A L v (pos h) z Δ C B r) (slots A r) ((T.scheme.d + 1)) (hop T.scheme.d none) ∈ W) :
    Assembly.Computes F u W (requests Q A L v (pos h) z Δ C B r) (A.transport (next Q A L v (pos h) z Δ C B r) (slots A r)).format
      (fun i => (swept h s hd hc i).requests) (fun i => (swept h s hd hc i).result)
      (fun _ => 1) (rebuildCost Q A L v (pos h) z Δ C B r p) := by
  have hn := (BatchDescent.Beat.positive Δ).trans (enough h hk)
  have hd' : T.scheme.d ≤ (T.scheme.d + 1) * ((T.scheme.h - ((T.scheme.h - r)))) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hn)
  have old := address h hk hs (T.scheme.m + T.scheme.d) (Nat.le_add_right ..) (by unfold range; omega)
  have fresh := address h hk hs (T.scheme.m + (((T.scheme.h - ((T.scheme.h - r)))) + 1) + T.degree ((T.scheme.h - r)) Δ C) (by omega) (by unfold range; omega)
  have hf : A.rebuildWidth (next Q A L v (pos h) z Δ C B r) (slots A r) ((T.scheme.d + 1)) ≤ u := (Nat.le_add_left ..).trans fit
  exact Attachment.Query.rebuild_net hu (Nat.sub_le ..) (p.access hu old.1 old.2 _) le_rfl
    (p.access hu fresh.1 fresh.2 _) le_rfl (T.parent ((T.scheme.h - r))) (step T.scheme.d) (swept h s hd hc) (hop T.scheme.d none)
    (nav h s hd hc) (fun i => i.1.val.q.core.reciprocal)
    (fun i => (posted h i.1 (s i.1) i.2 hd hc).reciprocal)
    (parent h s hd hc) hf allow

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)

abbrev stage (Δ C : ℕ) :=
  interim A (raw Q A L v (pos h) z Δ C B r).sweep (slots A r) (copies Δ B) L v z payload
    (Δ ^ degreePower) (C ^ degreePower) (after L P K Q.ratio 1 σ)

variable (s : ∀ q : (frame A L (Q.b * v) z payload Δ C P).state, Poll h q)
  (hd : 0 < Δ) (hc : Δ ≤ C) (hΔ : 3 ≤ Δ) (hg : gain Δ ≤ K)

def selected : Selected (frame A L (Q.b * v) z payload Δ C P) (stage h Δ C) (T.Candidate ((T.scheme.h - r)) (b Q)) where
  choice q := (s q).choices
  index q := (s q).selector (BatchDescent.Beat.choices Q)
  next q i := ⟨result h q (s q) i hd hc, ⟨preserved h q (s q) hd hc i hΔ hg, spare h q (s q) i hd hc⟩,
    fits h q (s q) i hd hc⟩
  scalar q i := (query h q (s q) i hd hc).sweep_weight
  expands q x y := (expands h q (s q) hd hc x y).symm

abbrev CaseBit := Path h s × Val x × Val y

def oldBits (i : CaseBit h s) := i.1.1.val.data i.1.1.property.2 i.2.1 i.2.2

def output (i : CaseBit h s) :=
  let j := i.1
  let q := result h j.1 (s j.1) j.2 hd hc
  (q.raw, q.data (fits h j.1 (s j.1) j.2 hd hc) i.2.1 i.2.2)

theorem start_at (i : CaseBit h s) :
    start (Q := Q) (r := r) i.1.1 (((s i.1.1).selector (BatchDescent.Beat.choices Q)).write i.1.2) i.2.1 i.2.2 =
      (mid h s i.1, oldBits h s i) :=
  Prod.ext (Prod.ext rfl ((ticket h i.1.1 (s i.1.1) i.1.2).headed_eq (BatchDescent.Beat.choices Q))) rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Assembly History Packing Case Coloring
open scoped Classical

variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)

abbrev plan (i : (Case κ Q.b d B)) := raw (Q.extend i.F) i.A i.L i.v i.positive i.z Δ C B i.r
abbrev fresh (i : (Case κ Q.b d B)) := (plan Q Δ C d B i).sweep
abbrev pack (i : (Case κ Q.b d B)) := target (Q.extend i.F) i.A i.L i.v i.positive i.z Δ C B i.r
abbrev menu (i : (Case κ Q.b d B)) := book (Q.extend i.F) i.A i.v i.positive i.z B
abbrev added (i : (Case κ Q.b d B)) := (Post.headerFmt (i.T.degree i.a Δ C) (e Δ B) (menu Q d B i).d).width +
  (menu Q d B i).overhead (e Δ B)

private theorem log_bound (x y z : ℕ) (h : z ≤ (x + 1) * (1 + y)) :
    Nat.clog 2 z ≤ x + Nat.clog 2 (1 + y) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul Nat.lt_two_pow_self (Nat.le_pow_clog (by decide) _))

theorem meter_bound : Base (fun i : (Case κ Q.b d B) => (meter i.L i.z Δ B).count) := by
  refine (base_const 3).mul (((base_const (copies Δ B)).add units).mono fun i => ?_)
  exact log_bound _ _ _ (by simp only [add_mul, mul_add, one_mul, mul_one]; omega)

def maxDegree := (d + Nat.clog 2 ((4 * C) ^ 300) + 1) * 3

theorem child_degree (i : (Case κ Q.b d B)) : i.T.degree i.a Δ C ≤ maxDegree C d := by
  simp only [Template.degree, Template.bound, i.h.full, ↓reduceIte]
  exact Nat.mul_le_mul_right 3 (Nat.add_le_add_right (Nat.add_le_add i.h.degree (min_le_right ..)) 1)

theorem child_slots : Base (fun i : (Case κ Q.b d B) => 2 ^ i.T.degree i.a Δ C) :=
  (base_const (2 ^ maxDegree C d)).mono fun i => Nat.pow_le_pow_right (by decide) (child_degree Q Δ C d B i)

theorem child_factor : Base (fun i : (Case κ Q.b d B) => 2 ^ (i.n + 1)) := tiles.exp_add (base_const (2 ^ 1))
theorem place_factor : Base (fun i : (Case κ Q.b d B) => 2 ^ slots i.A i.r) := tiles.exp_add stations
theorem hop_factor : Base (fun i : (Case κ Q.b d B) => 2 ^ (i.T.scheme.d + 1)) := Case.slots.exp_add (base_const (2 ^ 1))

private theorem length_bound : Base (fun i : (Case κ Q.b d B) => (menu Q d B i).d) := by
  refine ((base_const (B + 4)).add units).mono fun i => ?_
  change Nat.clog 2 ((Finset.range (B * i.z + 1)).card + 3) ≤ _
  rw [Finset.card_range]
  exact log_bound _ _ _ (by simp only [add_mul, mul_add, one_mul, mul_one]; omega)

private theorem role_bound : Base (fun i : (Case κ Q.b d B) => Kind.width i.T.scheme (Q.extend i.F) (i.T.scheme.e + 2)) := by
  have h : Base (fun i : (Case κ Q.b d B) => 1 + (Fintype.card (Role Q) + 2 ^ (i.T.scheme.e + 2))) :=
    (base_const 1).add ((base_const _).add (spans.exp_add (base_const (2 ^ 2))))
  refine ((h.add (base_const 1)).clog).mono fun i => ?_
  simp only [Kind.width, Kind.Small, Fintype.card_sum, Fintype.card_fin, Dense.used, i.h.single, pow_zero]
  rfl

private theorem overhead_bound : Base (fun i : (Case κ Q.b d B) => (menu Q d B i).overhead (e Δ B)) := by
  have he : Base (fun _ : (Case κ Q.b d B) => 2 ^ (e Δ B)) := base_const _
  have hs : Base (fun i : (Case κ Q.b d B) => 2 ^ (menu Q d B i).s) :=
    (spans.exp_add (base_const (2 ^ 2))).exp_add (base_const (2 ^ Nat.clog 2 (Q.b + 1)))
  have hd := length_bound Q d B
  have hr := role_bound Q d B
  have hl : Base (fun i : (Case κ Q.b d B) => Dense.used (i.T.scheme.ℓ + Kind.width i.T.scheme (Q.extend i.F) (i.T.scheme.e + 2))) := by
    refine (hr.add lengths).mono fun i => ?_
    rw [add_assoc 1]
    exact log_bound _ _ _ (by simp only [add_mul, mul_add, one_mul, mul_one]; omega)
  have hw := (he.mul hd).add (he.mul ((base_const 1).add
    ((base_const 0).add (hs.mul ((base_const 1).add ((base_const (e Δ B)).add hd))))))
  refine ((hw.add (he.mul hl)).add (he.mul hr)).mono fun i => ?_
  rw [Book.overhead, Post.bookkeeping, Dense.overhead, width_code]

theorem added_bound : Base (added Q Δ C d B) := by
  have hd := (child_slots Q Δ C d B).of_exp
  have core := Width.pair (Width.addr hd) (Width.addr (base_const (e Δ B)))
  have bit : Base (fun _ : (Case κ Q.b d B) => Format.bit.width) := base_const _
  have row := Width.pair (Width.addr (length_bound Q d B)) (Width.pair bit (Width.pair bit core))
  exact (Width.pair bit (Width.vec (base_const (2 ^ (e Δ B))) row)).add (overhead_bound Q Δ d B)

theorem bits_eq (i : (Case κ Q.b d B)) : (plan Q Δ C d B i).scheme.ℓ = added Q Δ C d B i + 2 ^ (e Δ B) * i.T.scheme.ℓ := by
  change (Post.record _ _ _ (.addr _)).width = _
  simp only [added, cap, Post.record, Post.headerFmt, Format.width_pair, Format.width_addr, add_assoc]

theorem child_bound : Child (plan Q Δ C d B) (fun i => i.n + 1) where
  extent _ := Nat.sub_le ..
  allocation _ := le_rfl
  growth := (child_factor Q d B).short
  single _ := rfl
  spans := short_const (2 ^ (e Δ B))
  neighbors := (child_slots Q Δ C d B).short
  bits := ((added_bound Q Δ C d B).short.add ((short_const (2 ^ (e Δ B))).mul Case.bits)).mono
    fun i => (bits_eq Q Δ C d B i).le
  count := (meter_bound Q Δ d B).short

theorem fresh_bound : Child (fresh Q Δ C d B) (fun i => i.n + 1) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := child_bound Q Δ C d B
  exact ⟨a, b, c, d, e, f, g, h⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Packing
variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)

theorem carryWidth_bound : Case.Short (fun i : Case κ Q.b d B =>
    i.A.carryWidth (fresh Q Δ C d B i) (slots i.A i.r) (i.n + 1) i.payload) :=
  (fresh_bound Q Δ C d B).carryWidth (place_factor Q d B).short (child_factor Q d B).short

theorem carrySize_bound : Case.Total (fun i : Case κ Q.b d B =>
    i.A.carryCost (fresh Q Δ C d B i) (slots i.A i.r) (i.T.scheme.d + 1) (i.n + 1)
      i.x i.y i.payload i.p) :=
  (fresh_bound Q Δ C d B).carryCost (place_factor Q d B).short (hop_factor Q d B).short
    (child_factor Q d B).short

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Assembly Packing Case

variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)

private def links (i : (Case κ Q.b d B)) :=
  2 ^ (slots i.A i.r) * (1 + i.A.k + 2 ^ max i.A.e (e Δ B) * (2 + i.T.degree i.a Δ C + slots i.A i.r + max i.A.e (e Δ B)))

private theorem links_bound : Base (links Q Δ C d B) := by
  have q := place_factor Q d B
  have t := Width.expMax (ports : Base (fun i : (Case κ Q.b d B) => _)) (base_const (2 ^ (e Δ B)))
  have d := (child_slots Q Δ C d B).of_exp
  exact q.mul (((base_const 1).add stations.of_exp).add
    (t.mul ((((base_const 2).add d).add q.of_exp).add t.of_exp)))

theorem labels_bound : ∃ H : ℕ, ∀ i : (Case κ Q.b d B),
    ((fresh Q Δ C d B) i).scheme.ℓ + (pack Q Δ C d B i).ℓ ≤ H * (i.T.scheme.ℓ + i.A.ℓ) + i.base ^ H := by
  obtain ⟨j, hj⟩ := (((base_const 2).mul (added_bound Q Δ C d B)).add (links_bound Q Δ C d B)).bound
  let H := j + 2 * 2 ^ (e Δ B) + (copies Δ B)
  refine ⟨H, fun i => ?_⟩
  have h₁ : 2 * 2 ^ (e Δ B) * i.T.scheme.ℓ + (copies Δ B) * i.A.ℓ ≤ H * (i.T.scheme.ℓ + i.A.ℓ) := by
    rw [mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans (Nat.le_add_right ..)))
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  have h₂ : 2 * added Q Δ C d B i + links Q Δ C d B i ≤ i.base ^ H :=
    (hj i).trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) i.base_two)
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  have he : (pack Q Δ C d B i).ℓ = ((fresh Q Δ C d B) i).scheme.ℓ + (copies Δ B) * i.A.ℓ + links Q Δ C d B i :=
    i.A.short_width ((fresh Q Δ C d B) i) _ (copies Δ B)
  have hh : ((fresh Q Δ C d B) i).scheme.ℓ = _ := bits_eq Q Δ C d B i
  rw [he, hh]
  rw [mul_assoc] at h₁
  omega

theorem range_bound : Short (fun i : (Case κ Q.b d B) => range (T := i.T) Δ C i.r) :=
  (((hop_factor Q d B).short.of_exp.mul tiles.short.of_exp).add
    (child_slots Q Δ C d B).short.of_exp |>.add tiles.short.of_exp).add (short_const 1)

theorem shrinkWidth_bound : Short (fun i : (Case κ Q.b d B) => i.A.shrinkWidth ((fresh Q Δ C d B) i) (slots i.A i.r) (copies Δ B)) :=
  (fresh_bound Q Δ C d B).shrinkWidth (place_factor Q d B).short (copies Δ B)

theorem rebuildCost_bound : Cost (fun i : (Case κ Q.b d B) =>
    rebuildCost (Q.extend i.F) i.A i.L i.v i.positive i.z Δ C B i.r i.p) := by
  have hcost := (fresh_bound Q Δ C d B).rebuildCost (place_factor Q d B).short (hop_factor Q d B).short
  refine hcost.mono fun i => ?_
  dsimp only [rebuildCost, next, fresh, plan, Child.incoming, Child.packet, Case.m, Case.a, Case.height]
  exact Nat.le_refl _

theorem sweepCost_bound : Cost (fun i : (Case κ Q.b d B) =>
    i.A.sweepCost (plan Q Δ C d B i) (slots i.A i.r) (i.T.scheme.d + 1)) :=
  (child_bound Q Δ C d B).sweepCost (place_factor Q d B).short (hop_factor Q d B).short

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
open Assembly Coloring Packing
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {G H : Diagram F x y}
  {S U : Scheme F} {r : S.format.obj} {t : U.format.obj}
  (p : S.Presentation r G) (q : U.Presentation t H) {z : ℕ}
  (child : B U.m ≃ B S.m × B z) (outer : Bool ↪ B U.e)

def border (S : Scheme F) (a : B S.ℓ) (j : B S.k) (s : B S.e) :=
  if (S.decode a).peer j s = none then (S.decode a).width j s else 0

omit [Field F] in
theorem border_eq (S : Scheme F) (r : S.format.obj) (s : S.Span) :
    border S ((r s.1.1).2 s.1.2.1) s.1.2.2 s.2 = S.borderLen r s := by
  simp only [border, Scheme.borderLen, Scheme.width, Scheme.pattern, Scheme.peer, Option.map_eq_none_iff]

def Centered := ∀ i : slots x ⊕ slots y, (p.vertex (portEnd G i)).2.2 = 0

structure Family (S U : Scheme F) (z : ℕ) where
  child : B U.m ≃ B S.m × B z
  outer : Bool ↪ B U.e
  height : S.h = U.h

namespace Family
variable (A : Family S U z)

abbrev block (i : B S.h) : B U.h := Fin.cast (congrArg (2^·) A.height) i

def labels (t : U.format.obj) (v : B S.m) (i : B S.h) (j : B z) : B U.ℓ :=
  (t (A.child.symm (v, j))).2 (A.block i)

def pick (b : B z → B U.ℓ) : B z :=
  if h : ∃ j s, 0 < border U (b j) 0 (A.outer s) then h.choose else 0

def shift (r : S.format.obj) (t : U.format.obj) (i : S.Span) : U.Span :=
  ((A.child.symm (i.1.1, A.pick (A.labels t i.1.1 i.1.2.1)), A.block i.1.2.1, 0), A.outer (S.direction r i))

end Family

variable {p q child outer} {A : Family S U z} (f : Retains p q A.child A.outer) (hc : Centered p)

include f

theorem Retains.block (i : slots x ⊕ slots y) :
    (q.boundary i).val.1.1.2.1 = A.block (p.boundary i).val.1.1.2.1 := by
  obtain ⟨w, c⟩ := f i
  rw [c.owns i rfl, owner]
  exact Fin.ext c.block

include hc

theorem Retains.station (i j : slots x ⊕ slots y)
    (hm : (A.child (q.boundary i).val.1.1.1).1 = (A.child (q.boundary j).val.1.1.1).1)
    (hb : (q.boundary i).val.1.1.2.1 = (q.boundary j).val.1.1.2.1) :
    (q.boundary i).val.1.1 = (q.boundary j).val.1.1 := by
  rw [f.parent, f.parent, owner, owner] at hm
  rw [f.block, f.block, owner, owner] at hb
  have he : portEnd G i = portEnd G j :=
    p.vertex.injective (Prod.ext hm (Prod.ext (Fin.ext (congrArg (fun j : B U.h => j.val) hb)) ((hc i).trans (hc j).symm)))
  obtain ⟨w, c⟩ := f j
  rw [c.owns j rfl, c.owns i he]

theorem Retains.channel (i : slots x ⊕ slots y) :
    let u := (p.boundary i).val.1.1
    A.pick (A.labels t u.1 u.2.1) = (A.child (q.boundary i).val.1.1.1).2 := by
  intro u
  let I := (q.boundary i).val.1
  let v := I.1.1
  let J (j : B z) (s : Bool) : U.Span := ((A.child.symm (u.1, j), A.block u.2.1, 0), A.outer s)
  have hit : J (A.child v).2 i.isRight = I := by
    have eq : (u.1, (A.child v).2) = A.child v := Prod.ext (f.parent i).symm rfl
    obtain ⟨w, c⟩ := f i
    unfold J
    rw [eq, Equiv.symm_apply_apply]
    change ((I.1.1, A.block u.2.1, 0), _) = I
    have ht := c.owns i rfl
    change I = _ at ht
    have hb : I.1.2.1 = A.block u.2.1 := f.block i
    rw [← hb, ht, ← c.seat]
  have len (j s) : border U (A.labels t u.1 u.2.1 j) 0 (A.outer s) = U.borderLen t (J j s) :=
    border_eq U t (J j s)
  have any : ∃ j s, 0 < border U (A.labels t u.1 u.2.1 j) 0 (A.outer s) :=
    ⟨_, _, by rw [len, hit]; exact (q.border_pos _).mpr ⟨i, rfl⟩⟩
  rw [Family.pick, dite_eq_left any]
  obtain ⟨s, hs⟩ := any.choose_spec
  rw [len] at hs
  obtain ⟨j, hj⟩ := (q.border_pos _).mp hs
  have eq := f.station hc j i (by rw [hj, f.parent i]; exact congrArg Prod.fst (A.child.apply_symm_apply _))
    (by rw [hj, f.block i])
  have h := congrArg (fun v : U.Vtx => (A.child v.1).2) eq
  rw [hj] at h
  simpa only [J, Equiv.apply_symm_apply] using h

end OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
open Assembly Coloring Rounds

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {U : Assembly.Template F}
    {c e : ℕ} (A : Family S U.scheme c) (old : B e → B S.ℓ)
    (s : Plan) (T : ℕ) (L : ℝ) (z height : ℕ)

structure Pending where
  out : Contraction.Publication (x := x) (y := y) U s T L z height
  G : Diagram F x y
  data : S.format.obj
  initial : S.Presentation data G
  dir : initial.Directed
  tape : (Fmt.rows S.m S.d S.h (.addr e)).obj
  read : ∀ v j, old ((tape v).2 j) = (data v).2 j
  fits : S.Fits data (2 ^ S.m + wd x + wd y) height
  center : Centered (initial.toOrdered dir)
  retains : Retains (initial.toOrdered dir) out.showing.pres A.child A.outer

abbrev sourcePort (S : Scheme F) (U : Assembly.Template F) (e : ℕ) := (Fmt.rows S.m S.d S.h (.addr e)).pair U.format

def pending : Snapshot.{1} F x y where
  state := Pending (x := x) (y := y) A old s T L z height
  eval i := i.out.Q.diagram.eval
  port := (sourcePort S U e).pair (Fmt.payload S.m (2 ^ S.m + wd x + wd y) height)
  encode i a b := ((i.tape, i.out.r), S.store _ i.fits ((i.initial.toOrdered i.dir).exterior a b))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Payload.Family
open Assembly Coloring
open scoped Classical
variable {F : Type} {S U : Scheme F} {z : ℕ} (A : Family S U z)

abbrev depth (_ : Family S U z) := S.h + (U.e + S.e)

def positions : B A.depth ≃ B S.h × B U.e × B S.e :=
  (Match.rowIndex S.h (U.e + S.e)).trans ((Equiv.refl _).prodCongr (Match.rowIndex U.e S.e))

def rank (b : B S.h) (a : B U.e) (s : B S.e) := A.positions.symm (b, a, s)
def left (s : S.Span) := A.rank s.1.2.1 0 s.2
def right (r : S.format.obj) (s : S.Span) := A.rank s.1.2.1 (A.outer (S.direction r s)) s.2

def line (v : B S.m) (i : B A.depth) : S.Span := ((v, (A.positions i).1, 0), (A.positions i).2.2)

def put (w x : ℕ) : B w := ⟨x % 2 ^ w, Nat.mod_lt _ (by positivity)⟩

abbrev Question (e : ℕ) := Format.pair (.addr e) (.pair (.vec z (.addr U.ℓ)) (.pair (.addr A.depth) (.pair .bit (.addr z))))
abbrev Reply (w : ℕ) := SpanPlan.header w z A.depth

def respond (w : ℕ) {e : ℕ} (old : B e → B S.ℓ) (v : (A.Question e).obj) : (A.Reply w).obj :=
  let i := A.positions v.2.2.1
  let j := A.pick v.2.1
  let l := old v.1
  let size := put w (border S l 0 i.2.2)
  let key := A.rank i.1 0 i.2.2
  if v.2.2.2.1 then
    if v.2.2.2.2 = j ∧ i.2.1 = A.outer ((S.decode l).direction 0 i.2.2) then (0, size, key) else (0, 0, 0)
  else if i.2.1 = 0 then (j, size, key) else (0, 0, 0)

variable (r : S.format.obj) (t : U.format.obj) (w : ℕ)

def channel (s : S.Span) := A.pick (A.labels t s.1.1 s.1.2.1)
def send : SpanPlan.Entries S.m w z A.depth := fun v i =>
  let s := A.line v i
  if (A.positions i).2.1 = 0 then (A.channel t s, put w (S.borderLen r s), A.left s) else (0, 0, 0)
def take : SpanPlan.Entries U.m w z A.depth := fun v i =>
  let s := A.line (A.child v).1 i
  if (A.child v).2 = A.channel t s ∧ (A.positions i).2.1 = A.outer (S.direction r s)
    then (0, put w (S.borderLen r s), A.left s) else (0, 0, 0)

theorem line_rank (s : S.Span) (a : B U.e) (h : s.1.2.2 = 0) :
    A.line s.1.1 (A.rank s.1.2.1 a s.2) = s := by
  simp only [line, rank, Equiv.apply_symm_apply, ←h]

theorem send_at (s : S.Span) (hs : s.1.2.2 = 0) :
    A.send r t w s.1.1 (A.left s) = (A.channel t s, put w (S.borderLen r s), A.left s) := by
  unfold send
  rw [show A.line s.1.1 (A.left s) = s from A.line_rank s 0 hs]
  simp only [left, rank, Equiv.apply_symm_apply, ↓reduceIte]

theorem take_at (s : S.Span) (hs : s.1.2.2 = 0) :
    A.take r t w (A.shift r t s).1.1 (A.right r s) = (0, put w (S.borderLen r s), A.left s) := by
  have he : A.child (A.shift r t s).1.1 = (s.1.1, A.channel t s) := A.child.apply_symm_apply _
  unfold take
  rw [he, show A.line s.1.1 (A.right r s) = s from A.line_rank s _ hs]
  simp only [right, rank, Equiv.apply_symm_apply, and_self, ↓reduceIte]

theorem put_pos {w n : ℕ} (h : 0 < (put w n).val) : 0 < n :=
  h.trans_le (Nat.mod_le ..)

theorem send_cover (v : B S.m) (i : B A.depth) (hi : 0 < (A.send r t w v i).2.1.val) :
    ∃ s, 0 < S.borderLen r s ∧ s.1.1 = v ∧ A.left s = i := by
  dsimp only [send] at hi
  split_ifs at hi with hp
  · refine ⟨_, put_pos hi, rfl, ?_⟩
    apply A.positions.injective
    simp only [left, line, rank, Equiv.apply_symm_apply, ←hp]
  · exact (Nat.lt_irrefl _ hi).elim

theorem take_cover (v : B U.m) (i : B A.depth) (hi : 0 < (A.take r t w v i).2.1.val) :
    ∃ s, 0 < S.borderLen r s ∧ (A.shift r t s).1.1 = v ∧ A.right r s = i := by
  dsimp only [take] at hi
  split_ifs at hi with hp
  · let s := A.line (A.child v).1 i
    refine ⟨s, put_pos hi, ?_, ?_⟩
    · change A.child.symm ((A.child v).1, A.channel t s) = v
      rw [←hp.1, Equiv.symm_apply_apply]
    · apply A.positions.injective
      simp only [right, rank, Equiv.apply_symm_apply]
      rw [←hp.2]
      rfl
  · exact (Nat.lt_irrefl _ hi).elim

end OAI.LinearAlgebra.MatrixExponent.Sphere.Payload.Family
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
open Assembly Coloring
open scoped Classical
variable {F : Type} {S U : Scheme F} {r : S.format.obj} {t : U.format.obj}
  {z : ℕ} (A : Family S U z)

private theorem span_lt (i j : S.Span) :
    S.spanOrd i < S.spanOrd j ↔
      i.1.2.1 < j.1.2.1 ∨ i.1.2.1 = j.1.2.1 ∧
        (i.1.2.2 < j.1.2.2 ∨ i.1.2.2 = j.1.2.2 ∧ i.2 < j.2) := by
  simp [Scheme.spanOrd, Scheme.row, Scheme.rowIndex_lt]

namespace Family
theorem rank_lt (a b : B S.h) (u v : B U.e) (i j : B S.e) :
    A.rank a u i < A.rank b v j ↔ a < b ∨ a = b ∧ (u < v ∨ u = v ∧ i < j) := by
  unfold rank positions
  simp [Scheme.rowIndex_lt]

theorem ordered (i j : S.Span) (hi : i.1.2.2 = 0) (hj : j.1.2.2 = 0) (h : S.spanOrd i < S.spanOrd j) :
    A.left i < A.left j := by
  rw [span_lt, hi, hj] at h
  simpa [left, rank_lt] using h

theorem route (i : S.Span) : A.child (A.shift r t i).1.1 = (i.1.1, A.channel t i) :=
  A.child.apply_symm_apply _

theorem merged (i j : S.Span) (hi : i.1.2.2 = 0) (hj : j.1.2.2 = 0)
    (hs : (A.shift r t i).1.1 = (A.shift r t j).1.1) (hr : A.right r i < A.right r j) :
    U.spanOrd (A.shift r t i) < U.spanOrd (A.shift r t j) ∨
      (A.shift r t i = A.shift r t j ∧ S.skip r i + S.borderLen r i ≤ S.skip r j) := by
  rw [right, right, rank_lt] at hr
  rcases hr with hb|⟨hb, hd|⟨hd, hlt⟩⟩
  · exact .inl ((span_lt ..).mpr (.inl hb))
  · exact .inl ((span_lt ..).mpr (.inr ⟨congrArg A.block hb, .inr ⟨rfl, hd⟩⟩))
  · have hh := congrArg (fun a => (A.child a).1) hs
    simp only [route] at hh
    have hv : i.1 = j.1 := Prod.ext hh (Prod.ext hb (hi.trans hj.symm))
    exact .inr ⟨Prod.ext (Prod.ext hs (Prod.ext (congrArg A.block hb) rfl)) hd,
      S.skip_gap r hv (A.outer.injective hd) hlt⟩

end Family
variable [Field F] {x y : Wire} {G H : Diagram F x y} {p : S.Presentation r G}
  {q : U.Presentation t H} (hc : Centered p)

include hc in
theorem Centered.seat (i : S.Span) (hi : 0 < S.borderLen r i) : i.1.2.2 = 0 := by
  obtain ⟨k, rfl⟩ := (p.border_pos _).mp hi
  rw [owner]
  exact hc _

theorem Family.spec {V k w : ℕ} (hf : S.Fits r V k) (hw : k < w)
    (hb : ∀ i, let a := (p.boundary i).val; let b := (q.boundary i).val
      b.1 = A.shift r t a.1 ∧ b.2.val = S.skip r a.1 + a.2.val)
    (hc : Centered p) :
    SpanPlan.Spec p q A.child (A.shift r t) (S.skip r) A.left (A.right r) (A.send r t w) (A.take r t w) := by
  have he (i : S.Span) : (Family.put w (S.borderLen r i)).val = S.borderLen r i :=
    Nat.mod_eq_of_lt (((S.border_le ..).trans (hf.2 _)).trans_lt (Nat.pow_lt_pow_right (by decide) hw))
  refine ⟨fun i _ => congrArg Prod.fst (A.route i), hb, fun i j hi hj _ => A.ordered i j (hc.seat i hi) (hc.seat j hj),
    fun i j hi hj => A.merged i j (hc.seat i hi) (hc.seat j hj), ?_, ?_, A.send_cover r t w, A.take_cover r t w⟩
  · intro i hi
    rw [A.send_at _ _ _ i (hc.seat i hi), A.route]
    exact ⟨rfl, he i, rfl⟩
  · intro i hi
    rw [A.take_at _ _ _ i (hc.seat i hi)]
    exact ⟨rfl, he i, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Payload.Family
open Assembly Coloring
open scoped Classical
variable {F : Type} {S U : Scheme F} {z e : ℕ} (A : Family S U z) (w : ℕ)
  (old : B e → B S.ℓ)

abbrev StageRows (_ : Family S U z) (e : ℕ) := Fmt.rows S.m S.d S.h (.addr e)
abbrev Data (e : ℕ) := (A.StageRows e).pair U.format

def peer (i : B (S.m + z)) : B (U.m + z) :=
  (Match.rowIndex U.m z).symm (A.child.symm (Match.rowIndex S.m z i), 0)

abbrev Script := Assembly.Payload.Script S.m U.m z w A.depth

def script (r : S.format.obj) (t : U.format.obj) : (A.Script w).obj :=
  SpanPlan.emit A.peer (A.send r t w, A.take r t w)

def ask (x : (A.Data e).obj) (v : B S.m) (i : B A.depth) (b : Bool) (c : B z) :
    (A.Question e).obj :=
  ((x.1 v).2 (A.positions i).1, A.labels x.2 v (A.positions i).1, i, b, c)

abbrev Grid (C : Format) := SpanPlan.Ports S.m U.m (.vec A.depth C) (.vec A.depth C)
abbrev Jobs (e : ℕ) := A.Grid (A.Question e)
abbrev Results := A.Grid (A.Reply w)

def jobs (x : (A.Data e).obj) : (A.Jobs e).obj :=
  (fun v i => A.ask x v i false 0, fun v i => A.ask x (A.child v).1 i true (A.child v).2)

def answers (x : (A.Jobs e).obj) : (A.Results w).obj :=
  (fun v i => A.respond w old (x.1 v i), fun v i => A.respond w old (x.2 v i))

def issue : (A.Data e).obj → (A.Script w).obj := SpanPlan.emit A.peer ∘ A.answers w old ∘ A.jobs

theorem issue_eq (r : S.format.obj) (x : (A.Data e).obj) (hr : ∀ v j, old ((x.1 v).2 j) = (r v).2 j) :
    A.issue w old x = A.script w r x.2 := by
  have hf (v : B S.m) (i : B A.depth) :
      border S ((r v).2 (A.positions i).1) 0 (A.positions i).2.2 = S.borderLen r (A.line v i) :=
    border_eq S r (A.line v i)
  unfold issue script Function.comp
  apply congrArg (SpanPlan.emit A.peer)
  refine Prod.ext ?_ ?_ <;> funext v i
  · simp only [answers, jobs, ask, respond, Bool.false_eq_true, ↓reduceIte, hr, hf]
    rfl
  · simp only [answers, jobs, ask, respond, ↓reduceIte, hr, hf]
    rfl

private theorem bit_ask (v : B S.m) (i : B A.depth) (b : Bool) (c : B z) (j : (A.Question e).pins) :
    (∃ l, ∀ x, (A.Question e).code (A.ask x v i b c) j = (A.Data e).code x l) ∨
    ∃ u, ∀ x, (A.Question e).code (A.ask x v i b c) j = u := by
  rcases j with j | ⟨k, j⟩ | j
  · exact .inl ⟨.inl (v, .inr ((A.positions i).1, j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (A.child.symm (v, k), .inr (A.block (A.positions i).1, j)), fun _ => rfl⟩
  · exact .inr ⟨((Format.addr A.depth).pair (.pair .bit (.addr z))).code (i, b, c) j, fun _ => rfl⟩

variable [Field F]

private theorem jobs_net : Circuit F (A.Data e) (A.Jobs e) A.jobs ((A.Data e).width + 34 * (A.Jobs e).width) := by
  apply Window.Tile.project_const
  rintro (⟨v, i, j⟩|⟨v, i, j⟩)
  · exact A.bit_ask v i false 0 j
  · exact A.bit_ask (A.child v).1 i true (A.child v).2 j

def gate : Table F := weightTable (A.respond w old) (fun _ => 1)
def arity (e : ℕ) := (A.Question e).width + (A.Reply w).width

def issueCost (e : ℕ) :=
  4 * ((A.Data e).width + 34 * (A.Jobs e).width) + (2 ^ S.m + 2 ^ U.m) * (2 ^ A.depth * (1 + A.arity w e)) +
    4 * SpanPlan.emitCost S.m U.m w z A.depth

theorem program {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (ha : A.arity w e ≤ u) (ht : A.gate w old ∈ L) :
    Map F u L (A.Data e) (A.Script w) (A.issue w old) (A.issueCost w e) := by
  have one : Map F u L (A.Question e) (A.Reply w) (A.respond w old) (1 + A.arity w e) := by
    rw [arity, ←add_assoc]
    exact Kernel.lookup ha ht
  have many (m : ℕ) := Map.vec _ fun _ : B m => Map.vec _ fun _ : B A.depth => one
  unfold issueCost
  rw [add_mul (2 ^ S.m)]
  exact ((Map.circuit hu A.jobs_net).comp ((many S.m).par (many U.m))).comp (Map.circuit hu (SpanPlan.emit_net A.peer F))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Payload.Family
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
open Assembly Coloring Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {U : Assembly.Template F}
    {c e : ℕ} (A : Family S U.scheme c) (old : B e → B S.ℓ)
    (s : Plan) (T : ℕ) (L : ℝ) (z height : ℕ)

def controlCost (e : ℕ) := 28 * (sourcePort S U e).width + 8 * U.format.width +
  8 * (A.Data e).width + A.issueCost (height + 1) e

theorem commands {u : ℕ} {labels : Set (Table F)} (hu : 3 ≤ u) (ha : A.arity (height + 1) e ≤ u)
    (ht : A.gate (height + 1) old ∈ labels) :
    Assembly.Computes F u labels (sourcePort S U e) (U.format.pair (A.Script (height + 1))) (fun i : (Pending (x := x) (y := y) A old s T L z height) => (i.tape, i.out.r))
      (fun i => (i.out.r, A.script (height + 1) i.data i.out.r.1)) (fun _ => 1) (controlCost A height e) := by
  let y (i : (Pending (x := x) (y := y) A old s T L z height)) : ((sourcePort S U e)).obj := (i.tape, i.out.r)
  let pr : ((sourcePort S U e)).obj → (A.Data e).obj := fun i => (i.1, i.2.1)
  have keep : Circuit F (sourcePort S U e) U.format Prod.snd (((sourcePort S U e)).width + 2 * U.format.width) :=
    Circuit.project Sum.inr (fun _ _ => rfl)
  have pick : Circuit F (sourcePort S U e) (A.Data e) pr (((sourcePort S U e)).width + 2 * (A.Data e).width) :=
    Circuit.project (Sum.map id Sum.inl) (by rintro _ (i|j) <;> rfl)
  have hold := Assembly.Computes.of_map (L := labels) (x := y) (y := fun i => i.out.r) (Map.circuit hu keep)
    (fun _ => rfl)
  have send := Assembly.Computes.of_map (x := y) (y := fun i => A.script (height + 1) i.data i.out.r.1)
    ((Map.circuit hu pick).comp (A.program (height + 1) old hu ha ht))
    (fun i => A.issue_eq (height + 1) old i.data (pr (y i)) i.read)
  have h := hold.pair hu send
  simp only [one_mul] at h
  exact h.mono (by unfold controlCost; omega)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Payload.Family
open Assembly Coloring
open Surface.Local (Rates)
variable {F : Type} {S U : Scheme F} {c : ℕ} (A : Family S U c) (w e : ℕ)

include A in
theorem dimensions : 2 ^ U.m = 2 ^ S.m * 2 ^ c := by
  simpa only [B, Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr A.child

include A in
theorem host : U.m = S.m + c := by
  have h := A.dimensions
  rw [← pow_add] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) h

theorem questionWidth : (A.Question e).width = e + 2 ^ c * U.ℓ + A.depth + 1 + c := by
  simp only [Question, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]
  ring

theorem width : A.arity w e = e + 2 ^ c * U.ℓ + 2 * A.depth + 1 + 2 * c + w := by
  rw [arity, questionWidth]
  simp only [Reply, SpanPlan.header, Format.width_pair, Format.width_addr]
  ring

theorem jobWidth : (A.Jobs e).width = (2 ^ S.m + 2 ^ U.m) * (2 ^ A.depth * (A.Question e).width) := by
  rw [Jobs, Grid, SpanPlan.Ports, Format.width_pair, Format.width_vec, Format.width_vec, Format.width_vec, Format.width_vec]
  ring

end OAI.LinearAlgebra.MatrixExponent.Sphere.Payload.Family
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
open Assembly Coloring Packing
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {G H : Diagram F x y}
  {S U : Scheme F} {r : S.format.obj} {t : U.format.obj}
  {p : S.Presentation r G} {q : U.Presentation t H} {z : ℕ}
  {A : Family S U z} {h : p.Directed}

private theorem offset {v : ((p.ordered h)).V} {w : H.V} (c : Carrier (p.toOrdered h) q A.child A.outer v w)
    (i : slots x ⊕ slots y) (hi : portEnd (p.ordered h) i = v) :
    S.direction r (((p.toOrdered h)).boundary i).val.1 = i.isRight ∧
    (q.boundary i).val.2.val = S.skip r (((p.toOrdered h)).boundary i).val.1 + (((p.toOrdered h)).boundary i).val.2.val := by
  cases i with
  | inl i =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((((p.ordered h)).mem_extLeft v i).mpr hi)
    exact ⟨(p.skipLeft h v j).2.1, (c.left j).2.trans (p.skipLeft h v j).2.2⟩
  | inr i =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((((p.ordered h)).mem_extRight v i).mpr hi)
    exact ⟨(p.skipRight h v j).2.1, (c.right j).2.trans (p.skipRight h v j).2.2⟩

private theorem captured (f : Retains p q A.child A.outer) (hc : Centered p) (i : slots x ⊕ slots y)
    (hd : S.direction r (p.boundary i).val.1 = i.isRight) :
    (q.boundary i).val.1 = A.shift r t (p.boundary i).val.1 := by
  obtain ⟨w, c⟩ := f i
  have hb := Retains.block (A := A) f i
  have hu := Retains.channel (A := A) f hc i
  have hv : (q.boundary i).val.1.1.1 = (A.shift r t (p.boundary i).val.1).1.1 := by
    apply A.child.injective
    rw [A.route]
    exact Prod.ext (f.parent i) hu.symm
  have hz : (q.boundary i).val.1.1.2.2 = 0 := by rw [c.owns i rfl]; exact c.seat
  have hs : (q.boundary i).val.1.2 = A.outer (S.direction r (p.boundary i).val.1) := by
    rw [hd, c.owns i rfl]
  exact Prod.ext (Prod.ext hv (Prod.ext hb hz)) hs

variable (f : Retains (p.toOrdered h) q A.child A.outer) (hc : Centered (p.toOrdered h))
include f hc

theorem Retains.bits (i : slots x ⊕ slots y) :
    let a := (((p.toOrdered h)).boundary i).val
    let b := (q.boundary i).val
    b.1 = A.shift r t a.1 ∧ b.2.val = S.skip r a.1 + a.2.val := by
  obtain ⟨w, c⟩ := f i
  have he := offset (p := p) (h := h) (q := q) (A := A) c i rfl
  exact ⟨captured (p := (p.toOrdered h)) (q := q) (A := A) f hc i he.1, he.2⟩

theorem Retains.supplies {V V' k w : ℕ} (hx : S.Fits r V k) (hy : U.Fits t V' k) (hw : k < w) :
    ((p.toOrdered h)).Supplies q hx hy (A.script w r t) :=
  by
    have t := A.spec (p := p.toOrdered h) (q := q) hx hw (Retains.bits (p := p) (q := q) (h := h) (A := A) f hc) hc
    exact t.supplies hx hy hw hw

end OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
open Assembly Coloring Rounds

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {U : Assembly.Template F}
    {c e : ℕ} (A : Family S U.scheme c) (old : B e → B S.ℓ)
    (s : Plan) (T : ℕ) (L : ℝ) (z height : ℕ) (q : Contraction.Prices F)

def price (e N : ℕ) :=
  controlCost A height e + q.shipment U.format.width (S.m) (2 ^ (S.m) + N) height (U.scheme.m) (2 ^ (U.scheme.m) + N) height c (height + 1) A.depth

private theorem room (h : (S.m) ≤ (U.scheme.m)) (hw : (U.scheme.m) + c + height + 2 ≤ q.w) :
    2 ^ c * ((max height height + 1) * (2 ^ (S.m) + 2 ^ (U.scheme.m))) < 2 ^ q.w := by
  rw [max_self]
  have hp : height + 1 ≤ 2 ^ height := Nat.lt_two_pow_self
  calc
    _ ≤ 2 ^ c * (2 ^ height * (2 ^ (U.scheme.m) + 2 ^ (U.scheme.m))) := by gcongr
    _ = 2 ^ (c + height + ((U.scheme.m) + 1)) := by rw [pow_add, pow_add, pow_succ]; ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem transfer {u : ℕ} {labels : Set (Table F)} (hu : 3 ≤ u) (ha : A.arity (height + 1) e ≤ u)
    (ht : A.gate (height + 1) old ∈ labels) (hm : 1 ≤ (S.m)) (hn : (S.m) ≤ (U.scheme.m)) (hw : (U.scheme.m) + c + height + 2 ≤ q.w) :
    Transforms F u labels (pending (x := x) (y := y) A old s T L z height)
      (Contraction.publication U s T L z height) (price A height q e (wd x + wd y)) := by
  let X := (Pending (x := x) (y := y) A old s T L z height) × Val x × Val y
  let src (i : X) := ((pending A old s T L z height).encode i.1 i.2.1 i.2.2).2
  let dst (i : X) := ((Contraction.publication U s T L z height).encode i.1.out i.2.1 i.2.2).2
  have ok (i : (Pending (x := x) (y := y) A old s T L z height)) : (i.initial.toOrdered i.dir).Supplies i.out.showing.pres i.fits i.out.fits
      (A.script (height + 1) i.data i.out.r.1) :=
    Retains.supplies (p := i.initial) (h := i.dir) (A := A) i.retains i.center i.fits i.out.fits (Nat.lt_succ_self _)
  have h := commands (x := x) (y := y) A old s T L z height hu ha ht
  have run := q.ship (f := src) (g := dst) hu hm (hm.trans hn) (room height q hn hw)
    (h.restrict (fun i : X => i.1)) (fun i v => (ok i.1).carries _ _ v)
  unfold price
  rw [← add_assoc (2 ^ (S.m)), ← add_assoc (2 ^ (U.scheme.m))]
  exact Transforms.deterministic (fun i => i.out) (fun _ => rfl) run

end OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
open Assembly
variable {F : Type} [Field F]

def portBase (S : Scheme F) (q : Contraction.Prices F) (height : ℕ) :=
  1000 + S.h + S.e + height + q.W

def rowBase (S : Scheme F) (q : Contraction.Prices F) (height f : ℕ) :=
  portBase S q height + 2 ^ S.e + S.ℓ + f

def hostBase (S : Scheme F) (q : Contraction.Prices F) (height f : ℕ) :=
  rowBase S q height f + S.m + q.w + q.w ^ q.power

def fullCost (S : Scheme F) (q : Contraction.Prices F) (height f N J : ℕ) :=
  2 ^ S.m * (hostBase S q height f) ^ J + 2 ^ (S.m + S.h) * (rowBase S q height f) ^ J +
    N * (portBase S q height) ^ J

def fullArity (S : Scheme F) (height f J : ℕ) := J * (1 + S.ℓ + S.e + S.h + height + f)

def Controlled (K : Type) [Field K] (s : Plan) (p l b A J : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra K F] [ExpChar F p]
    (T d f z : ℕ), Scales ((4 * 5) ^ 300) 10 s.D T (p ^ l) b d → Ready K 10 s.D ((4 * 5) ^ 300) (p ^ l) b d →
    A * (1 + T) ^ A ≤ Fintype.card F → T ≤ 2 ^ f → Fintype.card F ≤ 2 ^ f →
    0 < s.b * z → (s.b * z) * s.D ^ s.C ≤ T → T ≤ (s.b * z) * s.M →
    ∀ (x y : Wire) (P : Layer F x y) (a : ℕ) (θ L : ℝ) (B : P.template.Binning a s.D T (d * b) θ)
      (t : ∀ i, B.Trial (P.presents i) L) (q : Contraction.Prices F),
      (∀ i, Nonempty (P.board i).V) → P.template.scheme.d ≤ 4 → B.target.m + P.height + J ≤ q.w →
      ∃ (U : Assembly.Template F) (labels : Finset (Table F)),
        U.scheme.h = a ∧ B.target.m ≤ U.scheme.m ∧ U.scheme.m ≤ B.target.m + J ∧ U.scheme.k = 0 ∧
        U.scheme.d ≤ J ∧ 2 ^ U.scheme.e ≤ J ∧ U.scheme.ℓ + U.count ≤ J * (B.target.ℓ + 1 + f) ∧ labels.card ≤ J ∧
        Transforms F (fullArity B.target P.height f J) (↑labels)
          (P.masked B t (Layer.panelRadius s.D)) (Contraction.publication U s T L z P.height)
          (fullCost B.target q P.height f (wd x + wd y) J)

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer

open Assembly Coloring Sphere.Surface.Local SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F] {x y : Wire}
    {a D T b d ℓ p l : ℕ} [ExpChar F p] {θ L : ℝ}
    (P : Layer F x y) (B : P.template.Binning a D T (d * b) θ)
    (t : ∀ i, B.Trial (P.presents i) L)

variable (sc : Scales (((4 * 5) ^ 300 : ℕ)) ℓ D T (p ^ l) b d) (hK : SphereScale.Ready K ℓ D (((4 * 5) ^ 300 : ℕ)) (p ^ l) b d)
    (hF : room ℓ D (((4 * 5) ^ 300 : ℕ)) *(2 * depth ℓ D (((4 * 5) ^ 300 : ℕ)) (p ^ l) (d * b) + 1) < Fintype.card F) (k : ℕ)

variable {k} (q : Contraction.Prices F) {u : ℕ} {labels : Set (Table F)}

omit [Fintype F] [ExpChar F p] in
private theorem pricesEq (S : Scheme F) (n i j r t p l k : ℕ) (Z : Format) :
    let C := Input.design S n i j r t p l
    let v := C.entryCap S.ℓ k
    2 ^ S.h * (Boot.own S.d (panelRadius j) (horizon (j ^ 5) C.waves 0) S.ℓ k).width ≤ v ∧
      Boot.cost S.m S.d S.h (panelRadius j) (horizon (j ^ 5) C.waves 0) S.ℓ k v (q.fee (S.m + S.d) v) Z +
        C.price q (Input.panelQuery S n i j r t p l k).width k Z ≤ C.work q S.ℓ k Z :=
  ⟨le_rfl, le_rfl⟩

theorem moveLayer (ha : initialChoices ℓ D b d ≤ 2 ^ k)
    (hk : Frame.budget F ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).chart ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).g ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).H ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).M ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).D ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).U ≤ 2 ^ k)
    (hw : B.target.m + ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).hops ≤ q.w) (hu : ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).arity B.target.ℓ k ≤ u)
    (ht : ↑(P.motionCalls B sc hK hF k) ⊆ labels) :
    Transforms F u labels (P.masked B t (panelRadius D)) (P.moved B t sc hK hF k)
      (((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).work q B.target.ℓ k (P.panelPort B)) := by
  have small : 3 ≤ u := (Nat.le_add_right ..).trans hu
  have hm : 1 ≤ B.target.m + B.target.d := by
    change 1 ≤ P.template.scheme.m + (P.template.scheme.h - a + 1) + _
    omega
  have hd : B.target.d ≤ ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).hops := ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).degree_le_hops
  have tag := q.access (L := labels) small hm ((Nat.add_le_add_left hd _).trans hw)
    (((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).entryCap B.target.ℓ k)
  have fits : 2 * (Input.panelQuery B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l k).width ≤ u := by
    rw [panelWidth_eq]
    exact (((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).entry_fits _ _).trans hu
  have he := pricesEq q B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l k (P.panelPort B)
  have h₀ := P.installPanel B t sc hK ha small tag he.1 fits (ht (Finset.mem_insert_self ..))
  have h₁ := P.movePanel B t sc hK hF q hk hw hu ht
  exact (h₀.comp h₁).mono he.2

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
open Assembly Rounds Coloring BatchDescent.Phase

namespace Price

structure Input (J : ℕ) where
  F : Type
  [field : Field F]
  S : Scheme F
  U : Assembly.Template F
  c : ℕ
  e : ℕ
  f : ℕ
  k : ℕ
  A : Family S U.scheme c
  q : Contraction.Prices F
  src : 2 ^ S.d ≤ J
  dst : 2 ^ U.scheme.d ≤ J
  fan : 2 ^ c ≤ J
  spans : 2 ^ U.scheme.e ≤ J
  labels : U.scheme.ℓ + U.count + e ≤ J * (1 + S.ℓ + f)

instance proofInstance099_1 : ProjectionType (@Input.field) := @Input.field

namespace Input
variable {J : ℕ} (i : Input J)
abbrev w := i.k + 1
abbrev d := i.A.depth
abbrev links := 2 ^ i.c
abbrev hosts := 1 + i.links
abbrev slots := 2 ^ (i.U.scheme.e + i.S.e)
abbrev bits := 1000 + i.q.W + i.k + i.k
abbrev short := i.bits + i.c + i.w + i.d
abbrev long := i.short + i.S.m + i.U.scheme.m + i.q.w + i.q.w ^ i.q.power

def hostCharge (K : ℕ) :=
  40 * (2 ^ i.S.d * i.S.m) + 52 * i.links * (2 ^ i.U.scheme.d * (i.U.scheme.m + 2) + 2) +
    4 * (i.hosts * 35 * (i.w + i.links * i.w) + 34 * i.links * (i.U.scheme.m + i.c)) +
    i.hosts * i.links * i.long ^ K + i.hosts * i.bits ^ K

def rowCharge (K : ℕ) :=
  40 * i.e + 52 * i.links * (i.U.scheme.ℓ + i.U.count) +
    i.hosts * i.slots * (136 * (i.A.Question i.e).width + 1 + i.A.arity i.w i.e+
      4 * (i.links * (100 + (2 * i.d + i.c + i.w)) ^ 140 + 35 * (i.c + 3 * i.w)) + i.links * i.short ^ K)

private theorem format_bound : i.U.scheme.format.width ≤ i.U.format.width := by
  rw [Assembly.Template.format, Format.width_pair]
  exact Nat.le_add_right ..

theorem price_split : ∃ K : ℕ, ∀ (J : ℕ) (i : Input J) (N : ℕ),
    price i.A i.k i.q i.e N ≤ 2 ^ i.S.m * i.hostCharge K +
      2 ^ (i.S.m + i.S.h) * i.rowCharge K + N * (2 * i.bits ^ K) := by
  obtain ⟨K, h⟩ := Contraction.Prices.shipment_le
  refine ⟨K, fun J i N => ?_⟩
  have h₁ := h i.F i.q i.U.format.width i.S.m (2 ^ i.S.m + N) i.k
    i.U.scheme.m (2 ^ i.U.scheme.m + N) i.k i.c i.w i.d
  have h₂ : (i.A.Data i.e).width ≤ (sourcePort i.S i.U i.e).width := by
    rw [Family.Data, sourcePort, Format.width_pair, Format.width_pair]
    exact Nat.add_le_add_left i.format_bound _
  have h₃ : controlCost i.A i.k i.e ≤
      40 * (sourcePort i.S i.U i.e).width + 8 * i.U.format.width + 136 * (i.A.Jobs i.e).width+
      (2 ^ i.S.m + 2 ^ i.U.scheme.m) * (2 ^ i.d * (1 + i.A.arity i.w i.e))+
      4 * SpanPlan.emitCost i.S.m i.U.scheme.m i.w i.c i.d := by
    unfold controlCost Family.issueCost w d
    omega
  refine (Nat.add_le_add h₃ h₁).trans_eq ?_
  unfold hostCharge rowCharge
  rw [sourcePort, Format.width_pair, Fmt.width_rows, Format.width_addr, Assembly.Template.width,
    i.A.jobWidth, SpanPlan.emit_price]
  simp only [w, d, short, long, bits, hosts, links, slots, Family.depth, ← i.A.height, pow_add, i.A.dimensions]
  generalize (100 + (2 * (i.S.h + (i.U.scheme.e + i.S.e)) + i.c + (i.k + 1))) ^ 140 = a
  ring

abbrev port := SphereScale.portBase i.S i.q i.k
abbrev row := SphereScale.rowBase i.S i.q i.k i.f
abbrev host := SphereScale.hostBase i.S i.q i.k i.f

theorem port_two : 2 ≤ i.port := by unfold port SphereScale.portBase; omega
theorem port_row : i.port ≤ i.row := le_trans (le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)) (Nat.le_add_right ..)
theorem row_host : i.row ≤ i.host := by unfold row host SphereScale.hostBase; omega
theorem row_two : 2 ≤ i.row := i.port_two.trans i.port_row
theorem host_two : 2 ≤ i.host := i.row_two.trans i.row_host

end Input
variable {J : ℕ}

private theorem bits : (Poly (Input.port (J := J))) (fun i => i.bits) :=
  ((Poly.const Input.port_two 2).mul (Poly.of_le Input.port_two (fun _ => le_rfl))).mono
    (fun i => by unfold Input.bits Input.port SphereScale.portBase; omega)

private theorem row_num (a : ℕ) : (Poly (Input.row (J := J))) (fun _ => a) := Poly.const Input.row_two a
private theorem host_num (a : ℕ) : (Poly (Input.host (J := J))) (fun _ => a) := Poly.const Input.host_two a

private theorem fan : (Poly (Input.row (J := J))) (fun i => 2 ^ i.c) := (row_num J).mono Input.fan
private theorem spans : (Poly (Input.row (J := J))) (fun i => 2 ^ i.U.scheme.e) := (row_num J).mono Input.spans

private theorem old : (Poly (Input.row (J := J))) (fun i => 2 ^ i.S.e) :=
  Poly.of_le Input.row_two (fun i => by unfold Input.row SphereScale.rowBase; omega)

private theorem labels : (Poly (Input.row (J := J))) (fun i => i.U.scheme.ℓ + i.U.count + i.e) := by
  refine ((row_num J).mul (Poly.of_le Input.row_two fun _ => le_rfl)).mono fun i => ?_
  refine i.labels.trans (Nat.mul_le_mul_left _ ?_)
  change _ ≤ i.port + 2 ^ i.S.e + i.S.ℓ + i.f
  have := i.port_two
  generalize 2 ^ i.S.e = n
  omega

private theorem depth : (Poly (Input.row (J := J))) (fun i => i.d) := by
  have h : (Poly (Input.port (J := J))) (fun i => i.S.h) := Poly.of_le Input.port_two
    (fun i => by unfold Input.port SphereScale.portBase; omega)
  exact (h.grow Input.port_row).add (spans.of_exp.add old.of_exp)

private theorem length : (Poly (Input.row (J := J))) (fun i => i.w) := by
  have h : (Poly (Input.port (J := J))) (fun i => i.w) := Poly.of_le Input.port_two
    (fun i => by unfold Input.w Input.port SphereScale.portBase; omega)
  exact h.grow Input.port_row

private theorem short : (Poly (Input.row (J := J))) (fun i => i.short) :=
  (((bits.grow Input.port_row).add fan.of_exp).add length).add depth

private theorem rowCharge (K : ℕ) : (Poly (Input.row (J := J))) (fun i => i.rowCharge K) := by
  have hl : (Poly (Input.row (J := J))) (fun i => i.U.scheme.ℓ + i.U.count) := labels.mono (fun _ => Nat.le_add_right ..)
  have hd : (Poly (Input.row (J := J))) (fun i => i.U.scheme.ℓ) := hl.mono (fun _ => Nat.le_add_right ..)
  have he : (Poly (Input.row (J := J))) (fun i => i.e) := labels.mono (fun _ => Nat.le_add_left ..)
  have hh : (Poly (Input.row (J := J))) (fun i => (i.A.Question i.e).width) :=
    ((((he.add (fan.mul hd)).add depth).add (row_num 1)).add fan.of_exp).mono
      (fun i => (i.A.questionWidth i.e).le)
  have ha : (Poly (Input.row (J := J))) (fun i => i.A.arity i.w i.e) :=
    (((((he.add (fan.mul hd)).add ((row_num 2).mul depth)).add (row_num 1)).add
      ((row_num 2).mul fan.of_exp)).add length).mono (fun i => (i.A.width i.w i.e).le)
  have hpow := ((row_num (J := J) 100).add ((((row_num 2).mul depth).add fan.of_exp).add length)).pow 140
  have htail := (row_num 4).mul ((fan.mul hpow).add
    ((row_num 35).mul (fan.of_exp.add ((row_num 3).mul length))))
  have hctrl := ((((row_num 136).mul hh).add (row_num 1)).add ha).add htail
  have htotal := ((row_num (J := J) 1).add fan).mul (spans.exp_add old)
  exact (((row_num 40).mul he).add (((row_num 52).mul fan).mul hl)).add
    (htotal.mul (hctrl.add (fan.mul (short.pow K))))

private theorem hostCharge (K : ℕ) : (Poly (Input.host (J := J))) (fun i => i.hostCharge K) := by
  have hm : (Poly (Input.host (J := J))) (fun i => i.S.m) :=
    Poly.of_le Input.host_two (fun i => by unfold Input.host SphereScale.hostBase; omega)
  have hw : (Poly (Input.host (J := J))) (fun i => i.q.w) :=
    Poly.of_le Input.host_two (fun i => by unfold Input.host SphereScale.hostBase; omega)
  have hv : (Poly (Input.host (J := J))) (fun i => i.q.w ^ i.q.power) :=
    Poly.of_le Input.host_two (fun _ => Nat.le_add_left ..)
  have hL : (Poly (Input.host (J := J))) (fun i => 2 ^ i.c) := fan.grow Input.row_host
  have hc := hL.of_exp
  have hH := (host_num 1).add hL
  have hM : (Poly (Input.host (J := J))) (fun i => i.U.scheme.m) := (hm.add hc).mono (fun i => i.A.host.le)
  have hl : (Poly (Input.host (J := J))) (fun i => i.long) := ((((short.grow Input.row_host).add hm).add hM).add hw).add hv
  have h₁ : (Poly (Input.host (J := J))) (fun i => 2 ^ i.S.d) := (host_num J).mono Input.src
  have h₂ : (Poly (Input.host (J := J))) (fun i => 2 ^ i.U.scheme.d) := (host_num J).mono Input.dst
  have hu := (host_num 40).mul (h₁.mul hm)
  have ht := ((host_num 52).mul hL).mul ((h₂.mul (hM.add (host_num 2))).add (host_num 2))
  have ha := (length (J := J)).grow Input.row_host
  have hd := ((hH.mul (host_num 35)).mul (ha.add (hL.mul ha))).add
    (((host_num 34).mul hL).mul (hM.add hc))
  exact (((hu.add ht).add ((host_num 4).mul hd)).add ((hH.mul hL).mul (hl.pow K))).add
    (hH.mul (((bits.grow Input.port_row).grow Input.row_host).pow K))

theorem uniform (J : ℕ) : ∃ k : ℕ, ∀ (i : Input J) (N : ℕ),
    price i.A i.k i.q i.e N ≤ SphereScale.fullCost i.S i.q i.k i.f N k := by
  obtain ⟨K, hK⟩ := Input.price_split
  obtain ⟨a, ha⟩ := (hostCharge (J := J) K).bound
  obtain ⟨b, hb⟩ := (rowCharge (J := J) K).bound
  obtain ⟨c, hc⟩ := ((Poly.const Input.port_two 2).mul ((bits (J := J)).pow K)).bound
  let n := max a (max b c)
  refine ⟨n, fun i N => (hK J i N).trans ?_⟩
  have inc {z k : ℕ} (hz : 2 ≤ z) (hk : k ≤ n) : z ^ k ≤ z ^ n :=
    Nat.pow_le_pow_right (by omega) hk
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ ((ha i).trans (inc i.host_two (le_max_left ..))))
    (Nat.mul_le_mul_left _ ((hb i).trans (inc i.row_two ((le_max_left ..).trans (le_max_right ..))))))
    (Nat.mul_le_mul_left _ ((hc i).trans (inc i.port_two ((le_max_right ..).trans (le_max_right ..)))))

end Price

theorem price_bound (J : ℕ) : ∃ K : ℕ, ∀ (F : Type) [Field F]
    (S : Scheme F) (U : Assembly.Template F) (c e f height N : ℕ)
    (A : Family S U.scheme c) (q : Contraction.Prices F),
    2 ^ S.d ≤ J → 2 ^ U.scheme.d ≤ J → 2 ^ c ≤ J → 2 ^ U.scheme.e ≤ J →
    U.scheme.ℓ + U.count + e ≤ J * (1 + S.ℓ + f) →
    price A height q e N ≤ SphereScale.fullCost S q height f N K := by
  obtain ⟨k, hk⟩ := Price.uniform J
  exact ⟨k, fun F _ S U c e f h N A q hd hd' hc he hl =>
    hk ⟨F, S, U, c, e, f, h, A, q, hd, hd', hc, he, hl⟩ N⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Sphere Assembly Coloring Rounds
open scoped Classical

namespace Assembly.Template.Binning.Trial
variable {F : Type} [Field F] {x y : Wire} {D : Template F} {a H T R : ℕ} {θ L : ℝ}
  {b : D.Binning a H T R θ} {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h}
  {p : D.Presents r P}

theorem centered (t : b.Trial p L) : Payload.Centered t.order := by
  intro i
  let v := Packing.portEnd t.input.diagram i
  have he := t.flag v
  have hv : ¬t.input.mobile v := t.input.ext i
  simp only [mobile, decide_eq_decide] at he
  exact not_not.mp (mt he.mpr hv)

end Assembly.Template.Binning.Trial

namespace Sphere.Print.Printer
variable {F K N : Type} [Field F] [Finite K] {x y : Wire} {S : Scheme F}
  {d ℓ M r t q D k n u j z' : ℕ}

def family (U : Printer F K N S.m d S.h ℓ M r t q D k n u j z') :
    Payload.Family S U.template.scheme U.childBits := ⟨U.split, U.outer, rfl⟩

variable {s : Rounds.Plan} {T R g e z height : ℕ} {L : ℝ}
  (U : Printer F K N S.m d S.h ℓ M r t q s.D k s.d (s.b * z) j z')
  {P : Input F x y S.h s.D T R g (10000 * L)} {tape : S.format.obj}
  {pres : S.Presentation tape P.diagram} {dir : pres.Directed}
  {data : U.rows.obj} {status : (Children.Header S.m d).obj} {f : Val x → Val y → F}

def publish (A : P.HostChart S tape) (radius : ℕ) (hC : Input.terminalExponent g 10 = s.C)
    (center : Payload.Centered (pres.toOrdered dir)) (old : B e → B S.ℓ)
    (metadata : (Fmt.rows S.m S.d S.h (.addr e)).obj)
    (read : ∀ v j, old ((metadata v).2 j) = (tape v).2 j)
    (fits : S.Fits tape (2 ^ S.m + wd x + wd y) height)
    (out : U.Release (P := A.normalized pres dir radius) (pres.toOrdered dir) data status f 10)
    (i : out.I) : Payload.Pending (x := x) (y := y) (U.family (S := S)) old s T L z height where
  out := {
    R := R, g := g, P := A.normalized pres dir radius, Q := out.term i
    ready := by rw [← hC]; exact out.bound i
    live := out.populated i
    r := U.advance data status (out.select.write i)
    showing := out.shows i
    fits := (out.retains i).fits fits }
  G := P.diagram
  data := tape
  initial := pres
  dir := dir
  tape := metadata
  read := read
  fits := fits
  center := center
  retains := out.retains i

end Sphere.Print.Printer
end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
open Assembly
open BatchDescent.Phase.Poly (pow_sum)
variable {F : Type} [Field F] (S : Scheme F) (q : Contraction.Prices F) (h f N : ℕ)

theorem layers : 1000 + h + q.W ≤ (portBase S q h) ∧ (portBase S q h) + S.ℓ + f ≤ (rowBase S q h f) ∧ (rowBase S q h f) + S.m + q.w ^ q.power ≤ (hostBase S q h f) := by
  unfold hostBase rowBase portBase
  have := Nat.zero_le (2 ^ S.e)
  omega

theorem cost_mono {i j : ℕ} (he : i ≤ j) : (fullCost S q h f N) i ≤ (fullCost S q h f N) j := by
  have hb := layers S q h f
  have ht := Nat.zero_le (q.w ^ q.power)
  unfold fullCost
  gcongr <;> omega

theorem cost_add (i j : ℕ) : (fullCost S q h f N) i + (fullCost S q h f N) j ≤ (fullCost S q h f N) (max i j + 1) := by
  have hb := layers S q h f
  have ht := Nat.zero_le (q.w ^ q.power)
  have aux (x y : ℕ) (hy : 2 ≤ y) := Nat.mul_le_mul_left x (pow_sum hy i j)
  have a := aux (2 ^ S.m) (hostBase S q h f) (by omega)
  have b := aux (2 ^ (S.m + S.h)) (rowBase S q h f) (by omega)
  have c := aux N (portBase S q h) (by omega)
  simp only [mul_add] at a b c
  unfold fullCost
  omega

def shortRate (J : ℕ) := J * (rowBase S q h f)
def longRate (J : ℕ) := (20 * (J + 1)) * (hostBase S q h f)

theorem rates_fit (J : ℕ) :
    1000 + 10 * S.m + 10 * shortRate S q h f J ≤ longRate S q h f J ∧
      1 + q.w ^ q.power ≤ longRate S q h f J := by
  have hb := layers S q h f
  have ht := Nat.zero_le (q.w ^ q.power)
  have hi := Nat.mul_le_mul_left J (show (rowBase S q h f) ≤ (hostBase S q h f) by omega)
  unfold shortRate longRate
  rw [mul_assoc 20, add_mul, one_mul]
  omega

private theorem inflate {n : ℕ} (h : 2 ≤ n) (c i : ℕ) : (c * n) ^ i ≤ n ^ ((c + 1) * i) := by
  rw [pow_mul n, pow_succ n c]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right n
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h c))) _

def exponent (J i : ℕ) := max ((20 * (J + 1) + 1) * i) (J * (J + 2) + 1) + 1

theorem price_into_cost (J i : ℕ) (v : ℕ)
    (hv : v ≤ 2 ^ S.m * J + (h + 1) * (2 * (2 ^ S.m + N))) :
    2 ^ S.m * (longRate S q h f J) ^ i + 2 ^ (S.m + S.h) * (shortRate S q h f J) ^ i + J * v ≤
      (fullCost S q h f N) (exponent J i) := by
  have hb := layers S q h f
  have ht := Nat.zero_le (q.w ^ q.power)
  let k := (20 * (J + 1) + 1) * i
  let j := J * (J + 2) + 1
  have hw : 2 ^ S.m * (longRate S q h f J) ^ i + 2 ^ (S.m + S.h) * (shortRate S q h f J) ^ i ≤ (fullCost S q h f N) k := by
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ (inflate (by omega : 2 ≤ (hostBase S q h f)) _ i))
      (Nat.mul_le_mul_left _ ((inflate (by omega : 2 ≤ (rowBase S q h f)) J i).trans ?_))).trans (Nat.le_add_right ..)
    apply Nat.pow_le_pow_right (by omega)
    exact Nat.mul_le_mul_right i (by omega)
  have hc (n : ℕ) (hn : (portBase S q h) ≤ n) : J * (J + 2 * (h + 1)) ≤ n ^ j := by
    have hy : h + 1 ≤ n := by omega
    have he : J + 2 * (h + 1) ≤ (J + 2) * n := by
      rw [add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_left _ hy)
    have hj : J * (J + 2) * n ≤ n ^ (J * (J + 2) + 1) := by
      simpa only [pow_one, mul_one] using inflate (by omega : 2 ≤ n) (J * (J + 2)) 1
    rw [mul_assoc] at hj
    exact (Nat.mul_le_mul_left J he).trans hj
  have he : J * v ≤ (fullCost S q h f N) j := calc
    _ ≤ J * (2 ^ S.m * J + (h + 1) * (2 * (2 ^ S.m + N))) := Nat.mul_le_mul_left _ hv
    _ = 2 ^ S.m * (J * (J + 2 * (h + 1))) + N * (J * (2 * (h + 1))) := by ring
    _ ≤ 2 ^ S.m * (hostBase S q h f) ^ j + N * (portBase S q h) ^ j := Nat.add_le_add (Nat.mul_le_mul_left _ (hc (hostBase S q h f) (by omega)))
      (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.le_add_left ..)).trans (hc (portBase S q h) le_rfl)))
    _ ≤ _ := Nat.add_le_add_right (Nat.le_add_right ..) _
  exact (Nat.add_le_add hw he).trans (cost_add S q h f N k j)

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Sphere SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {s : Rounds.Plan} {a T b d : ℕ} {θ L : ℝ}
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)

section

private abbrev Flexible (p l k r t z f : ℕ) :=
  let cfg := Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l
  Print.Printer F (Input.panelKeys cfg) (Coloring.B B.target.k) B.target.m B.target.d B.target.h
    k (chunks 10 s.D) r t cfg.R s.D
    (Sphere.Layout.Sharing.allocation (((4 * 5) ^ 300 : ℕ)) 10) s.d (s.b * z) (p ^ l) f

variable {p l k r t z f : ℕ}
    (trials : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales (((4 * 5) ^ 300 : ℕ)) 10 s.D T (p ^ l) b d) (hK : SphereScale.Ready K 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) b d)
    (U : P.Flexible B p l k r t z f)

variable (menu : (Input.design B.target ((4 * 5) ^ 300) 10 s.D b d p l).Menu F (Coloring.B B.target.k) (Coloring.B B.target.ℓ) k)
private abbrev finished := Sphere.Surface.Local.snapshot (P.panelWorld B trials sc hK) (P.panelPort B)
  (P.panelPayload B trials) (Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l).waves menu

private abbrev Emissions := ∀ i : (P.finished B trials sc hK menu).state,
  U.Release (P := (trials i.1.1).normal (panelRadius s.D)) (trials i.1.1).order
    i.2.tape (B.status (P.data i.1.1)) ((P.finished B trials sc hK menu).eval i) 10

variable
    (releases : P.Emissions B trials sc hK U menu)
    (hC : Input.terminalExponent (((4 * 5) ^ 300 : ℕ)) 10 = s.C)

private def chosen : Selected ((P.finished B trials sc hK menu)) ((Payload.pending (x := x) (y := y) (U.family (S := B.target)) ((fun i => Prod.fst (menu i))) s T L z P.height)) U.selectors where
  choice i := (releases i).I
  finite i := (releases i).finite
  index i := (releases i).select
  next i j := U.publish (s := s) (S := B.target) (trials i.1.1).chart (panelRadius s.D)
    hC (trials i.1.1).centered ((fun i => Prod.fst (menu i))) i.2.tape
    (fun v w => congrArg Prod.fst (i.2.read (v, w))) ((trials i.1.1).fits (P.fits i.1.1))
    (releases i) j
  scalar i := (releases i).coeff
  expands i v w := ((releases i).value v w).symm

include releases hC in
private theorem printFin (q : Contraction.Prices F) {u : ℕ} {labels : Set (Table F)}
    (hu : 3 ≤ u) (hw : 2 * U.window.width ≤ u) (hm : B.target.m + (B.target.d + 1) * 1 ≤ q.w)
    (hk : U.gate ∈ labels) :
    Transforms F u labels ((P.finished B trials sc hK menu)) ((Payload.pending (x := x) (y := y) (U.family (S := B.target)) ((fun i => Prod.fst (menu i))) s T L z P.height)) (U.price q (Fmt.payload B.target.m (P.groupedVolume B) P.height)) := by
  let sel := P.chosen B trials sc hK U menu releases hC
  refine U.transfer q (Z := (Fmt.payload B.target.m (P.groupedVolume B) P.height)) (I := ((P.finished B trials sc hK menu)).state) (J := ((Payload.pending (x := x) (y := y) (U.family (S := B.target)) ((fun i => Prod.fst (menu i))) s T L z P.height)).state)
    (f := ((P.finished B trials sc hK menu)).eval) (g := ((Payload.pending (x := x) (y := y) (U.family (S := B.target)) ((fun i => Prod.fst (menu i))) s T L z P.height)).eval) (X := ((P.finished B trials sc hK menu)).encode) (Y := ((Payload.pending (x := x) (y := y) (U.family (S := B.target)) ((fun i => Prod.fst (menu i))) s T L z P.height)).encode) sel hu hw hm hk ?_ ?_ ?_
  · intro i a b
    exact (releases i).reciprocal
  · intro i a b
    exact (releases i).valid
  · intro i a b j
    rfl

end

variable [Fintype F] {p l k r t z f : ℕ} [ExpChar F p]
    (trials : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales (((4 * 5) ^ 300 : ℕ)) 10 s.D T (p ^ l) b d) (hK : SphereScale.Ready K 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) b d)
    (hF : room 10 s.D (((4 * 5) ^ 300 : ℕ)) *(2 * depth 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) (d * b) + 1) < Fintype.card F)
    (U : P.Printer B p l k r t z f)
    (releases : P.Releases B trials sc hK hF U)
    (hC : Input.terminalExponent (((4 * 5) ^ 300 : ℕ)) 10 = s.C)

include releases hC in
theorem printReleases (q : Contraction.Prices F) {u : ℕ} {labels : Set (Table F)}
    (hu : 3 ≤ u) (hw : 2 * U.window.width ≤ u) (hm : B.target.m + (B.target.d + 1) * 1 ≤ q.w)
    (hk : U.gate ∈ labels) :
    Transforms F u labels ((P.moved B trials sc hK hF k)) ((Payload.pending (x := x) (y := y) (U.family (S := B.target)) ((fun i => Prod.fst (P.movedMenu B hK hF k i))) s T L z P.height)) (U.price q (Fmt.payload B.target.m (P.groupedVolume B) P.height)) :=
  P.printFin B trials sc hK U (P.movedMenu B hK hF k) releases hC q hu hw hm hk

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {g ℓ D T b d p l j : ℕ} {W : ℝ} {S : Scheme F}
    (P : Input F x y S.h D T (d * b) g W)
    {z : S.format.obj} (A : P.HostChart S z)
    (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
    (s : P.Occupied → Shape (probes ℓ D) b d)

private def releaseCode (pres : S.Presentation z P.diagram) {tone : B S.m → ℕ} {mobile : S.Vtx → Bool}
    (h : P.Placed pres A.coord tone mobile) (hd : pres.Directed)
    {menu : ((design S g ℓ D b d p l)).Menu F (B S.k) (B S.ℓ) j} (c : ((P.localWorld A sc hK s)).Code ((design S g ℓ D b d p l)).waves menu)
    {M r t k n u e : ℕ}
    (U : Print.Printer F (panelKeys (design S g ℓ D b d p l)) (B S.k) S.m S.d S.h j M r t ((design S g ℓ D b d p l)).R D k n u (p ^ l) e)
    (ha : d * b = M * r) (hb : d = M * t) (hm : U.menu = printMenu S menu ha hb)
    (status : (Print.Children.Header S.m S.d).obj)
    (loc : ∀ v, A.coord v = (A.host v.val.1, cellIndex S.h v.val.2))
    (parents : Print.Children.Shows P.adj A.host (A.graph, status)) (hn : Nonempty P.V)
    (hM : M = chunks ℓ D) (hk : k = Sphere.Layout.Sharing.allocation g ℓ)
    (hu : u * D ^ (terminalExponent g ℓ) ≤ T)
    (hc : terminalExponent g ℓ * D * T ≤ u * U.cap) (hz : depth ℓ D g (p ^ l) (d * b) < 2 ^ e) :
    U.Release pres c.tape status (((P.localWorld A sc hK s)).eval c.frame) ℓ := by
  have sig := P.printSignal A sc hK s pres h hd c U ha hb hm status loc parents
  have bd := P.panelBounds A sc hK s c.frame
  exact sig.1.release sig.2 hn bd sc ha hb rfl rfl hM hk hu hc hz

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Sphere SphereScale
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F] {x y : Wire}
    {s : Rounds.Plan} {a T b d : ℕ} {θ L : ℝ} {p l k r t z f : ℕ} [ExpChar F p]
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)

variable (trials : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales (((4 * 5) ^ 300 : ℕ)) 10 s.D T (p ^ l) b d) (hK : SphereScale.Ready K 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) b d)
    (hF : room 10 s.D (((4 * 5) ^ 300 : ℕ)) *(2 * depth 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) (d * b) + 1) < Fintype.card F)
    (U : P.Printer B p l k r t z f)
    (ha : d * b = chunks 10 s.D * r) (hb : d = chunks 10 s.D * t)
    (hm : U.menu = Input.printMenu B.target (P.movedMenu B hK hF k) ha hb)
    (hC : Input.terminalExponent (((4 * 5) ^ 300 : ℕ)) 10 = s.C)
    (hLive : ∀ i, Nonempty (P.board i).V)
    (hUnits : (s.b * z) * s.D ^ s.C ≤ T)
    (hCap : s.C * s.D * T ≤ (s.b * z) * U.cap)
    (hDepth : depth 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) (d * b) < 2 ^ f)

include ha hb hm hC hLive hUnits hCap hDepth

private def releases : P.Releases B trials sc hK hF U := by
  rintro ⟨⟨i, shape⟩, code⟩
  let rad := panelRadius s.D
  let tr := trials i
  let A := tr.atlas rad
  let input := tr.normal rad
  rw [← hC] at hUnits hCap
  exact input.releaseCode A sc hK shape tr.order (tr.placed rad) tr.directed_order code U ha hb hm
    (B.status (P.data i)) (fun _ => rfl) (tr.parents rad) (tr.nonempty rad (hLive i))
    rfl rfl hUnits hCap hDepth

theorem printLayer (q : Contraction.Prices F) {u : ℕ} {labels : Set (Table F)}
    (hu : 3 ≤ u) (hw : 2 * U.window.width ≤ u) (hm' : B.target.m + (B.target.d + 1) * 1 ≤ q.w)
    (hk : U.gate ∈ labels) :
    Transforms F u labels (P.moved B trials sc hK hF k)
      (Payload.pending (U.family (S := B.target)) (fun i => (P.movedMenu B hK hF k i).1) s T L z P.height)
      (U.price q (Fmt.payload B.target.m (P.groupedVolume B) P.height)) := by
  let out := P.releases B trials sc hK hF U ha hb hm hC hLive hUnits hCap hDepth
  exact P.printReleases B trials sc hK hF U out hC q hu hw hm' hk

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Assembly Coloring SphereScale

def SphereScale.costExponent (J : ℕ) := max (exponent (J + 1) 218) (exponent (J + 1) 225) + 1

namespace Layer
variable {F : Type} [Field F] {x y : Wire} {s : Plan} {a T b d p l k r t z f J : ℕ} {θ : ℝ}
  (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)
  (q : Contraction.Prices F) (U : P.Printer B p l k r t z f)

theorem programCost_bound (hJ : 10001 + 4 * ((Input.design ((B.target)) ((4 * 5) ^ 300) 10 s.D b d p l)).waves + 2 ^ ((B.target)).d ≤ J)
    (hC : ((Input.design ((B.target)) ((4 * 5) ^ 300) 10 s.D b d p l)).inflation * (1 + ((B.target)).ℓ + k) ≤ J * (1 + ((B.target)).ℓ + f))
    (hU : 10000 + 1 + U.window.width + U.labelBits + 2 ^ (((B.target)).d + 1) + 2 ^ U.childBits+
      2 ^ U.template.scheme.d + 2 ^ (1 + 2 ^ ((B.target)).d + 12 * (2 ^ ((B.target)).d) ^ 3 + 2 ^ U.childBits) ≤ J * (1 + ((B.target)).ℓ + f)) :
    ((Input.design ((B.target)) ((4 * 5) ^ 300) 10 s.D b d p l)).work q ((B.target)).ℓ k (P.panelPort B) + U.price q (Fmt.payload B.target.m (P.groupedVolume B) P.height) ≤
      fullCost ((B.target)) q P.height f (wd x + wd y) (costExponent J) := by
  let n := J + 1
  let X := longRate ((B.target)) q P.height f n
  let Y := shortRate ((B.target)) q P.height f n
  obtain ⟨hx, hw⟩ := rates_fit ((B.target)) q P.height f n
  obtain ⟨hp, hr, _⟩ := layers ((B.target)) q P.height f
  have hy : 1 + q.W + J * (1 + ((B.target)).ℓ + f) ≤ Y := by
    have he := Nat.mul_le_mul_left J (show 1 + ((B.target)).ℓ + f ≤ rowBase ((B.target)) q P.height f by omega)
    unfold Y shortRate n
    rw [add_mul, one_mul]
    omega
  have hb : 8 + 4 * ((Input.design ((B.target)) ((4 * 5) ^ 300) 10 s.D b d p l)).waves ≤ n ∧ 1 + 2 ^ ((B.target)).d ≤ n ∧ 100 ≤ n := by
    generalize 2 ^ ((B.target)).d = v at hJ ⊢
    unfold n
    omega
  let w := (P.height + 1) * (2 * (2 ^ ((B.target)).m + (wd x + wd y)))
  have hz : ((Fmt.payload B.target.m (P.groupedVolume B) P.height)).width ≤ w := by
    unfold w groupedVolume
    rw [← add_assoc (2 ^ ((B.target)).m)]
    exact Fmt.width_payload ..
  have hp' : (P.panelPort B).width ≤ 2 ^ ((B.target)).m * n + w := by
    rw [panelPort, Format.width_pair, Template.Binning.Flags, Format.width_vec,
      Format.width_pair, Format.width_vec, Format.width_bit, mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hb.2.1) hz
  have hmove := ((Input.design ((B.target)) ((4 * 5) ^ 300) 10 s.D b d p l)).work_bound q ((B.target)).ℓ k (P.panelPort B) X Y hx
    ((Nat.le_add_right ..).trans hy) hw (hC.trans ((Nat.le_add_left ..).trans hy))
  have hprint := U.work_bound q (Fmt.payload B.target.m (P.groupedVolume B) P.height) X Y hx hw (by omega)
  have hh (i v c) (hv : v ≤ 2 ^ ((B.target)).m * n + w) (hc : c ≤ n) :
      2 ^ ((B.target)).m * X ^ i + 2 ^ (((B.target)).m + ((B.target)).h) * Y ^ i + c * v ≤
        fullCost ((B.target)) q P.height f (wd x + wd y) (exponent n i) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans
      (price_into_cost ((B.target)) q P.height f (wd x + wd y) n i v hv)
  exact (Nat.add_le_add (hmove.trans (hh 218 _ _ hp' hb.1))
    (hprint.trans (hh 225 _ _ (hz.trans (Nat.le_add_left ..)) hb.2.2))).trans
      (cost_add ((B.target)) q P.height f (wd x + wd y) _ _)

end Layer
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Sphere SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F] {x y : Wire}
    {s : Rounds.Plan} {a T b d : ℕ} {θ L : ℝ} {p l k r t z f : ℕ} [ExpChar F p]
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)

variable (trials : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales (((4 * 5) ^ 300 : ℕ)) 10 s.D T (p ^ l) b d) (hK : SphereScale.Ready K 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) b d)
    (hF : room 10 s.D (((4 * 5) ^ 300 : ℕ)) *(2 * depth 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) (d * b) + 1) < Fintype.card F)
    (U : P.Printer B p l k r t z f) (q : Contraction.Prices F)

def sphereCalls := insert (((U.family (S := B.target))).gate (P.height + 1) (fun i => (P.movedMenu B hK hF k i).1))
  (insert U.gate (P.motionCalls B sc hK hF k))

theorem card_sphereCalls : (P.sphereCalls B sc hK hF U).card ≤ ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).waves + 3 :=
  (Finset.card_insert_le ..).trans (Nat.succ_le_succ
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ (P.card_motionCalls B sc hK hF k))))

def sphereCost := ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).work q B.target.ℓ k (P.panelPort B) +
  U.price q (Fmt.payload B.target.m (P.groupedVolume B) P.height) +
    Payload.price (U.family (S := B.target)) P.height q (P.motionWidth B p l k) (wd x + wd y)

theorem executeSphere (ha : d * b = chunks 10 s.D * r) (hb : d = chunks 10 s.D * t)
    (hm : U.menu = Input.printMenu B.target (P.movedMenu B hK hF k) ha hb)
    (hC : Input.terminalExponent (((4 * 5) ^ 300 : ℕ)) 10 = s.C)
    (hLive : ∀ i, Nonempty (P.board i).V)
    (hUnits : (s.b * z) * s.D ^ s.C ≤ T)
    (hCap : s.C * s.D * T ≤ (s.b * z) * U.cap)
    (hDepth : depth 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) (d * b) < 2 ^ f)
    (hi : initialChoices 10 s.D b d ≤ 2 ^ k)
    (hk : Surface.Local.Frame.budget F ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).chart ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).g ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).H ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).M ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).D ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).U ≤ 2 ^ k)
    (w : ℕ) (hw : ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).arity B.target.ℓ k ≤ w) (hw' : 2 * U.window.width ≤ w)
    (hw'' : ((U.family (S := B.target))).arity (P.height + 1) (P.motionWidth B p l k) ≤ w)
    (hp : B.target.m + ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).hops ≤ q.w)
    (hp' : U.template.scheme.m + U.childBits + P.height + 2 ≤ q.w) :
    Transforms F w (↑(P.sphereCalls B sc hK hF U)) (P.masked B trials (panelRadius s.D))
      (Contraction.publication U.template s T L z P.height) (P.sphereCost B U q) := by
  let W : Set (Table F) := P.sphereCalls B sc hK hF U
  have hu : 3 ≤ w := (Nat.le_add_right ..).trans hw
  have hq : B.target.m + (B.target.d + 1) * 1 ≤ q.w :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))) _).trans hp
  have pos : 1 ≤ B.target.m := by
    change 1 ≤ P.template.scheme.m + (P.template.scheme.h - a + 1)
    omega
  have h₀ := P.moveLayer B trials sc hK hF q (labels := W) hi hk hp hw
    (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have h₁ := P.printLayer B trials sc hK hF U ha hb hm hC hLive hUnits hCap hDepth q (labels := W)
    hu hw' hq (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have h₂ := Payload.transfer (x := x) (y := y) (U.family (S := B.target)) (fun i => (P.movedMenu B hK hF k i).1) s T L z P.height q
    (labels := W) hu hw'' (Finset.mem_insert_self ..) pos (Nat.le_add_right ..) hp'
  exact (h₀.comp h₁).comp h₂

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Sphere SphereScale
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {s : Rounds.Plan} {a T b d : ℕ} {θ : ℝ}
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)
    {p l k r t z f : ℕ} (U : P.Printer B p l k r t z f)

structure Limits (J : ℕ) : Prop where
  common : 10001 + 4 * ((Input.design B.target ((4 * 5) ^ 300 : ℕ) 10 s.D b d p l)).waves + 2 ^ ((B.target)).d ≤ J
  hops : ((Input.design B.target ((4 * 5) ^ 300 : ℕ) 10 s.D b d p l)).hops ≤ J
  child : 2 * U.childBits + 2 ≤ J
  parent : 2 ^ ((B.target)).d ≤ J
  contacts : 2 ^ U.childBits ≤ J
  degree : 2 ^ U.template.scheme.d ≤ J
  span : 2 ^ U.template.scheme.e ≤ J
  labels : U.template.scheme.ℓ + U.template.count + (P.motionWidth B p l k) ≤ J * (1 + ((B.target)).ℓ + f)
  move : ((Input.design B.target ((4 * 5) ^ 300 : ℕ) 10 s.D b d p l)).inflation * (1 + ((B.target)).ℓ + k) ≤ J * (1 + ((B.target)).ℓ + f)
  print : 10000 + 1 + U.window.width + U.labelBits + 2 ^ (((B.target)).d + 1) + 2 ^ U.childBits+
    2 ^ U.template.scheme.d + 2 ^ (1 + 2 ^ ((B.target)).d + 12 * (2 ^ ((B.target)).d) ^ 3 + 2 ^ U.childBits) ≤ J * (1 + ((B.target)).ℓ + f)
  ship : (U.family (S := (B.target))).arity (P.height + 1) (P.motionWidth B p l k) ≤ fullArity (B.target) P.height f J

private theorem budgeted (cfg : Sphere.Surface.Local.Design) (label sel start finish : ℕ)
    (begin : start = cfg.entryWidth label sel)
    (fits : cfg.inflation * (1 + label + sel) ≤ finish) :
    cfg.widthAt start sel cfg.waves ≤ finish := by
  rw [begin]
  exact (cfg.last_fits label sel).trans ((cfg.arity_bound label sel).trans fits)

theorem limits {A J : ℕ} (hd : P.template.scheme.d ≤ 4) (hJ : upper s A ≤ J)
    (hc : U.cap = cap s) (hk : k ≤ slope A s.D ((Input.design B.target ((4 * 5) ^ 300 : ℕ) 10 s.D b d p l)).M * (1 + f)) : P.Limits B U J := by
  let R := reserve s A (Input.design B.target ((4 * 5) ^ 300 : ℕ) 10 s.D b d p l)
  have hres := reserve_le B.target s A b d p l (B.nav_bound hd)
  unfold groupedDegree at hres
  have h := R.fits (hres.trans hJ)
  let X := 1 + ((B.target)).ℓ + f
  have hX : 0 < X := by unfold X; omega
  have hm : ((Input.design B.target ((4 * 5) ^ 300 : ℕ) 10 s.D b d p l)).inflation * (1 + ((B.target)).ℓ + k) ≤ R.motion * X := R.motion_bound hk
  have hw : (P.motionWidth B p l k) ≤ R.motion * X :=
    budgeted (Input.design B.target ((4 * 5) ^ 300 : ℕ) 10 s.D b d p l) ((B.target)).ℓ k (Input.panelQuery (B.target) ((4 * 5) ^ 300 : ℕ) 10 s.D b d p l k).width (R.motion * X)
      (panelWidth_eq (B.target) _ _ _ _ _ _ _ _) hm
  have hw' : U.window.width ≤ R.window * X := by
    rw [U.window_width, mul_one]
    have he : U.digits = f * R.digits := mul_assoc ..
    rw [he]
    exact R.window_bound hw (by unfold X; omega)
  obtain ⟨hlabel, hprice⟩ := h.priced hX hw hw'
  have hspan : U.template.scheme.e = R.span := by
    change Print.indexBits (Print.Band U.lane U.cap) = _
    rw [hc]
    rfl
  refine ⟨h.common, h.hops, h.child, h.parent, h.contacts, h.degree, hspan.symm ▸ h.span,
    ?_, hm.trans (Nat.mul_le_mul_right X h.motion), ?_, ?_⟩
  · change U.labelBits + U.labelBits + (P.motionWidth B p l k) ≤ J * X
    rw [←two_mul, add_comm]
    exact hlabel
  · have rearrange (v w x y g h i : ℕ) :
        10000 + 1 + v + w + x + y + g + h ≤ i ↔ 10001 + x + y + g + h + v + w ≤ i := by omega
    rw [rearrange]
    exact hprice
  · rw [Payload.Family.width]
    have hs := h.transferred (h := ((B.target)).h) (e := ((B.target)).e) (w := P.height) hX hw hw'
    unfold Payload.Family.depth
    rw [hspan, fullArity, show 1 + ((B.target)).ℓ + ((B.target)).e + ((B.target)).h + P.height + f = X + ((B.target)).h + ((B.target)).e + P.height by unfold X; omega]
    exact hs

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Sphere SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F] {x y : Wire}
    {s : Rounds.Plan} {a T b d : ℕ} {θ L : ℝ} {p l k r t z f : ℕ} [ExpChar F p]
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)

variable (trials : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales (((4 * 5) ^ 300 : ℕ)) 10 s.D T (p ^ l) b d) (hK : SphereScale.Ready K 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) b d)
    (hF : room 10 s.D (((4 * 5) ^ 300 : ℕ)) *(2 * depth 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) (d * b) + 1) < Fintype.card F)
    (U : P.Printer B p l k r t z f) (q : Contraction.Prices F)

theorem executePriced (ha : d * b = chunks 10 s.D * r) (hb : d = chunks 10 s.D * t)
    (hm : U.menu = Input.printMenu B.target (P.movedMenu B hK hF k) ha hb)
    (hC : Input.terminalExponent (((4 * 5) ^ 300 : ℕ)) 10 = s.C)
    (hLive : ∀ i, Nonempty (P.board i).V)
    (hUnits : (s.b * z) * s.D ^ s.C ≤ T)
    (hCap : s.C * s.D * T ≤ (s.b * z) * U.cap)
    (hDepth : depth 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) (d * b) < 2 ^ f)
    (hi : initialChoices 10 s.D b d ≤ 2 ^ k)
    (hk : Surface.Local.Frame.budget F ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).chart ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).g ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).H ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).M ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).D ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).U ≤ 2 ^ k)
    {J J' E : ℕ} (h : P.Limits B U J)
    (hp : Payload.price (U.family (S := B.target)) P.height q (P.motionWidth B p l k) (wd x + wd y) ≤ (fullCost B.target q P.height f (wd x + wd y)) E)
    (hsize : max (costExponent J) E + 1 ≤ J') (hJ : J ≤ J') (hw : B.target.m + P.height + J' ≤ q.w) :
    Transforms F (fullArity B.target P.height f J') (↑(P.sphereCalls B sc hK hF U))
      (P.masked B trials (panelRadius s.D)) (Contraction.publication U.template s T L z P.height) ((fullCost B.target q P.height f (wd x + wd y)) J') := by
  let w := fullArity B.target P.height f J'
  have ht : J * (1 + B.target.ℓ + f) ≤ w := Nat.mul_le_mul hJ (by omega)
  have h₀ := (((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).arity_bound B.target.ℓ k).trans (h.move.trans ht)
  have h₁ : 2 * U.window.width ≤ w := by
    have he := h.labels.trans ht
    change U.window.width + U.childBits + (U.window.width + U.childBits) + P.motionWidth B p l k ≤ w at he
    omega
  have h₂ := h.ship.trans (show fullArity B.target P.height f J ≤ w from Nat.mul_le_mul_right _ hJ)
  have hg : B.target.m + ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l)).hops ≤ q.w :=
    (Nat.add_le_add (Nat.le_add_right ..) (h.hops.trans hJ)).trans hw
  have hf : U.template.scheme.m + U.childBits + P.height + 2 ≤ q.w := by
    have := h.child
    change B.target.m + U.childBits + U.childBits + P.height + 2 ≤ q.w
    omega
  have exec := P.executeSphere B trials sc hK hF U q ha hb hm hC hLive hUnits hCap hDepth hi hk w h₀ h₁ h₂ hg hf
  have hc := P.programCost_bound B q U h.common h.move h.print
  exact exec.mono ((Nat.add_le_add hc hp).trans ((cost_add ..).trans (cost_mono _ _ _ _ _ hsize)))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Sphere SphereScale
variable {F K : Type} [Field F] [Field K] [Fintype F] [Algebra K F] {x y : Wire}
    {s : Rounds.Plan} {a T b d p l k r t z f : ℕ} [ExpChar F p] {θ : ℝ}
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)
    (sc : Scales ((4 * 5) ^ 300) 10 s.D T (p ^ l) b d)
    (hK : SphereScale.Ready K 10 s.D ((4 * 5) ^ 300) (p ^ l) b d)
    (hF : room 10 s.D ((4 * 5) ^ 300) *(2 * depth 10 s.D ((4 * 5) ^ 300) (p ^ l) (d * b) + 1) < Fintype.card F)

include sc in
theorem setupPrinter (ha : d * b = chunks 10 s.D * r) (hb : d = chunks 10 s.D * t)
    (hd : P.template.scheme.d ≤ 4) (hz : 0 < s.b * z) :
    ∃ U : P.Printer B p l k r t z f, U.cap = cap s ∧
      U.menu = Input.printMenu B.target (P.movedMenu B hK hF k) ha hb := by
  have hlarge : 4 ≤ s.D := (by decide : 4 ≤ 10000000).trans sc.bound
  have aux (g S : ℕ) : 10 ≤ Layout.Sharing.allocation g S := by as_aux_lemma => exact Nat.le_add_left ..
  have he : 10 ≤ allot := aux _ _
  have hn : 2 ^ ((B.target.d + 1) * 1) ≤ s.D ^ allot + 1 := by
    rw [mul_one]
    exact ((B.nav_bound hd).trans (Nat.pow_le_pow_right sc.Dpos he)).trans (Nat.le_succ _)
  exact ⟨⟨Input.printMenu B.target (P.movedMenu B hK hF k) ha hb, rfl, hlarge, sc.chunks_le, hn, cap s, hz⟩, rfl, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
open Assembly Sphere
open scoped Classical

private theorem depth_le (ℓ D n t : ℕ) : t ≤ room ℓ D n * (2 * t + 1) := by
  have hr : 0 < room ℓ D n := by unfold room slots; positivity
  exact (show t ≤ 2 * t + 1 by omega).trans (Nat.le_mul_of_pos_left _ hr)

private theorem card_capacity (n d : ℕ) : n + 3 ≤ 10001 + 4 * n + d := by omega

theorem controlled (K : Type) [Field K] (s : Plan)
    (hC : s.C = Input.terminalExponent (((4 * 5) ^ 300 : ℕ)) 10) (p l b : ℕ) :
    ∃ A J, Controlled K s p l b A J := by
  obtain ⟨A, hA⟩ := selector_bound (((4 * 5) ^ 300 : ℕ)) 10 s.D (p ^ l) b
  let M := upper s A
  obtain ⟨E, hE⟩ := Payload.price_bound M
  let J := max M (max (costExponent M) E + 1)
  have hJ : M ≤ J := le_max_left ..
  refine ⟨A, J, ?_⟩
  intro F _ _ _ _ T d f z sc hK hF₀ hT hF₁ hz hUnits hT' x y P a θ L B trials q hLive hd hw
  obtain ⟨hr, hi, hk, _⟩ := hA sc F
  let k := selectorBits A s.D (room 10 s.D (((4 * 5) ^ 300 : ℕ))) T (Nat.card F)
  have hF := hr.trans_le hF₀
  have hDepth : depth 10 s.D (((4 * 5) ^ 300 : ℕ)) (p ^ l) (d * b) < 2 ^ f :=
    (depth_le _ _ _ _).trans_lt (hF.trans_le hF₁)
  have slopeBound : k ≤ slope A s.D (room 10 s.D (((4 * 5) ^ 300 : ℕ))) * (1 + f) :=
    selector_width _ _ _ _ _ _ hT (Nat.card_eq_fintype_card.trans_le hF₁)
  obtain ⟨t, hb⟩ := sc.divides
  have ha : d * b = chunks 10 s.D * (t * b) := by rw [hb, mul_assoc]
  obtain ⟨U, hcap, hm⟩ := P.setupPrinter B sc hK hF (k := k) (f := f) ha hb hd hz
  have hc : s.C * s.D * T ≤ (s.b * z) * U.cap := by
    rw [hcap, cap, mul_left_comm (s.b * z)]
    exact Nat.mul_le_mul_left _ hT'
  have bounds := P.limits B U hd (le_refl M) hcap slopeBound
  let names := P.sphereCalls B sc hK hF U
  have priced := hE F B.target U.template U.childBits (P.motionWidth B p l k) f P.height (wd x + wd y)
    (U.family (S := B.target)) q bounds.parent bounds.degree bounds.contacts bounds.span bounds.labels
  have exec := P.executePriced B trials sc hK hF U q ha hb hm hC.symm hLive hUnits hc hDepth
    hi hk bounds priced (le_max_right ..) hJ hw
  refine ⟨U.template, names, rfl, Nat.le_add_right B.target.m U.childBits, ?_, rfl, ?_, bounds.span.trans hJ, ?_, ?_, exec⟩
  · exact Nat.add_le_add_left ((Nat.lt_two_pow_self.le.trans bounds.contacts).trans hJ) _
  · exact (Nat.lt_two_pow_self.le.trans bounds.degree).trans hJ
  · rw [add_comm B.target.ℓ 1]
    exact ((Nat.le_add_right ..).trans bounds.labels).trans (Nat.mul_le_mul_right _ hJ)
  · have ht := card_capacity (Input.design B.target (((4 * 5) ^ 300 : ℕ)) 10 s.D b d p l).waves (2 ^ B.target.d)
    exact ((P.card_sphereCalls B sc hK hF U).trans (ht.trans bounds.common)).trans hJ

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end
end

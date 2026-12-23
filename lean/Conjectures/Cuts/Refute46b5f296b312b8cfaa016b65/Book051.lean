import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book038
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book045
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} (p : D.Presents r P)
  {g H T a : ℕ} {L θ : ℝ} (ha : a < D.scheme.h)

theorem group_load (v : P.V) (i : Cell a) (j : Cell (D.scheme.h - a)) :
    D.load (D.counter r (p.host v) (D.position a ha.le (cellIndex a i) (cellIndex (D.scheme.h - a) j))) =
      P.groupLoad a ha.le (v, i) j := by
  let q := (splitCell a ha.le).symm (i, j)
  have he : splitAddr P.V a ha.le (v, q) = ((v, i), j) := by simp [splitAddr, q]
  rw [show D.position a ha.le _ _ = cellIndex _ q by simp [position, q], p.load]
  unfold Rounds.Board.groupLoad push
  simp only [Function.comp_apply, ← he, (splitAddr P.V a ha.le).injective.eq_iff]
  congr! 3

structure Plan (g H T : ℕ) where
  group : P.Plan a ha.le g H T
  tag : ∀ v i, D.intervals a ha.le 1 ((H : ℝ) * T / 2) g g r (Group.embed p.host a v) (cellIndex (D.scheme.h - a) i) =
    intervalCode (D.scheme.h - a) (group.here v i).2

theorem plan (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ) :
    Nonempty (p.Plan ha g H T) := by
  have h : Group.Presents (D.groups a ha.le r) p.host P.adj P.adj
      (Packing.relative 1 (((H : ℝ) * T / 2)) (P.groupLoad a ha.le)) (D.relative 1 (((H : ℝ) * T / 2))) :=
    ⟨p.live, p.closed, p.edge, p.core, fun v i j =>
      congrArg (· / ((2 : ℝ) ^ 1 * (((H : ℝ) * T / 2)))) (p.group_load ha v i j)⟩
  obtain ⟨G, hG⟩ := h.grouping hg hg le_rfl (by omega) (by positivity)
    P.sym P.sym (fun _ => Finset.Subset.rfl) ok.1 ok.1 (P.groupBound ha.le ok)
  exact ⟨⟨G, hG⟩⟩

namespace Plan
variable {p ha} (G : p.Plan ha g H T)

def occurrence (i : P.diagram.V) := splitAddr P.V a ha.le (P.place i)
def col (i : P.diagram.V) := G.group.loc (occurrence (ha := ha) i).1 (occurrence (ha := ha) i).2
def row (i : P.diagram.V) := cellIndex (D.scheme.h - a) (occurrence (ha := ha) i).2

theorem one : Function.Injective (fun i => (G.col i, ((row (P := P) (ha := ha))) i)) := by
  intro i j he
  apply P.one
  apply (splitAddr P.V a ha.le).injective
  exact Prod.ext (congrArg (fun x => x.1.1) he) ((cellIndex (D.scheme.h - a)).injective (congrArg Prod.snd he))

variable (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ)
  (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))

abbrev cells := P.withCells hg hH hT ha ok hs G.group
abbrev bin := (G.cells hg hH hT ok hs).bin ((row (P := P) (ha := ha))) hH

variable {R : ℕ} (hd : (4 * g) ^ 300 < H) (hR : 0 < R) (hRT : R * H ^ 2 ≤ T)
  (hx : ((wd x + wd y : ℕ) : ℝ) * H ≤ L)

abbrev input := (G.cells hg hH hT ok hs).input hd hR hRT
  ((Finset.sum_nonneg fun v _ => P.charge_nonneg v).trans ok.2.1) hx (G.bin hg hH hT ok hs)
  ((G.cells hg hH hT ok hs).bin_sq ((row (P := P) (ha := ha))) hH G.one ok.2.1 ok.2.2.1)

end Plan
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
open Coloring Packing Rounds Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  {g H T a : ℕ} {L θ : ℝ} {ha : a < D.scheme.h} (G : p.Plan ha g H T)

abbrev weight (c : (G.group.Colony)) (j : B (D.scheme.h - a)) := push (fun v => (G.col v, ((row (P := P) (ha := ha))) v)) P.charge (c, j)

theorem weight_at (v : P.diagram.V) : G.weight (G.col v) (((row (P := P) (ha := ha))) v) = P.charge v := by
  simp only [weight, push, G.one.eq_iff, sum_ite_eq', mem_univ, ite_true]

theorem weight_pos {c : (G.group.Colony)} {j : B (D.scheme.h - a)} (h : 0 < G.weight c j) :
    ∃ i : P.diagram.V, G.col i = c ∧ ((row (P := P) (ha := ha))) i = j ∧ 0 < P.charge i := by
  by_contra! hn
  refine h.not_ge (sum_nonpos fun i _ => ?_)
  split_ifs with hi
  · exact hn i (Prod.mk.inj hi).1 (Prod.mk.inj hi).2
  · rfl

theorem weight_eq (c : (G.group.Colony)) (j : Cell (D.scheme.h - a)) :
    G.weight c (cellIndex (D.scheme.h - a) j) = if G.group.loc c.1 j = c then P.groupLoad a ha.le c.1 j else 0 := by
  have test (i : P.diagram.V) : (G.col i, ((row (P := P) (ha := ha))) i) = (c, cellIndex (D.scheme.h - a) j) ↔
      G.group.loc c.1 j = c ∧ occurrence (ha := ha) i = (c.1, j) := by
    constructor
    · intro h
      have he := Prod.mk.inj h
      have eq : occurrence (ha := ha) i = (c.1, j) :=
        Prod.ext (congrArg Sigma.fst he.1) ((cellIndex (D.scheme.h - a)).injective he.2)
      exact ⟨by simpa only [col, eq] using he.1, eq⟩
    · rintro ⟨h, he⟩
      simp only [col, row, he, h]
  unfold weight push
  simp only [test, ite_and, sum_ite_irrel, sum_const_zero]
  split_ifs
  · apply sum_congr rfl
    intro i _
    unfold occurrence
    by_cases h : splitAddr P.V a ha.le (P.place i) = (c.1, j)
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  · rfl

def interval (c : (G.group.Colony)) := intervalCode (D.scheme.h - a) (G.group.site c).2
def labels (v : B D.scheme.m) (i : B a) :=
  D.intervals a ha.le 1 ((H : ℝ) * T / 2) g g r ((Match.rowIndex _ _).symm (v, i))

def profile (v : B D.scheme.m) (i : B a) (k : B ((D.scheme.h - a) + 1)) (j : B (D.scheme.h - a)) :=
  if labels (D := D) (r := r) (ha := ha) (H := H) (T := T) (g := g) v i j = k
  then D.load (D.counter r v (D.position a ha.le i j)) else 0

theorem profile_eq (c : (G.group.Colony)) :
    profile (D := D) (r := r) (ha := ha) (H := H) (T := T) (g := g)
      (p.host c.1.1) (cellIndex _ c.1.2) (G.interval c) = G.weight c := by
  funext j
  obtain ⟨j, rfl⟩ := (cellIndex (D.scheme.h - a)).surjective j
  rw [weight_eq, profile, p.group_load ha]
  have ht := G.tag c.1 j
  change labels (D := D) (r := r) (ha := ha) (H := H) (T := T) (g := g)
    (p.host c.1.1) (cellIndex _ c.1.2) (cellIndex (D.scheme.h - a) j) = _ at ht
  rw [ht]
  have eq : intervalCode (D.scheme.h - a) (G.group.here c.1 j).2 = G.interval c ↔ G.group.loc c.1 j = c :=
    ⟨fun h => G.group.site_injective (Prod.ext rfl ((intervalCode (D.scheme.h - a)).injective h)),
      fun h => congrArg G.interval h⟩
  simp only [eq]

def active {q : ℕ} (f : B q → ℝ) := univ.filter (fun j => 0 < f j)

theorem active_card (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ)
    (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a)) (hθ : 0 < θ) (c : (G.group.Colony)) :
    (active (G.weight c)).card ≤ ⌈(H : ℝ) / θ⌉₊ := by
  let s := active (G.weight c)
  have low j (hj : j ∈ s) : θ * T ≤ G.weight c j := by
    obtain ⟨v, rfl, rfl, hv⟩ := G.weight_pos (mem_filter.mp hj).2
    rw [G.weight_at]
    exact (ok.2.2.2 v).2.resolve_left hv.ne'
  have h : (s.card : ℝ) * θ * T ≤ (H : ℝ) * T := calc
    _ = ∑ _ ∈ s, θ * T := by simp [mul_assoc]
    _ ≤ ∑ j ∈ s, G.weight c j := sum_le_sum low
    _ ≤ ∑ j, G.weight c j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      push_nonneg _ _ P.charge_nonneg _
    _ ≤ _ := by
      unfold weight
      rw [← push_fst, push_comp]
      exact (G.cells hg hH hT ok hs).mass c
  exact Nat.cast_le.mp (((le_div_iff₀ hθ).mpr
    (le_of_mul_le_mul_right h (Nat.cast_pos.mpr hT))).trans (Nat.le_ceil _))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  {g H T a R : ℕ} {L θ : ℝ} {ha : a < D.scheme.h} (G : p.Plan ha g H T)
  (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ)
  (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))
  (hn : ∀ i, P.diagram.source i ≠ P.diagram.target i)

include hn in
theorem separated : ((Cells.before P)).Separated (((G.cells hg hH hT ok hs)).seat (G.bin hg hH hT ok hs)) := by
  rintro (i|j|k) e
  · have hc : G.col (P.diagram.source i) = G.col (P.diagram.target i) := congrArg Prod.fst e
    have hr : row (ha := ha) (P.diagram.source i) = row (ha := ha) (P.diagram.target i) :=
      congrArg (fun t => cellIndex _ (suffix a t)) (P.edge i).1.symm
    exact hn i (G.one (Prod.ext hc hr))
  · exact Option.some_ne_none _ (congrArg Prod.snd e)
  · exact Option.some_ne_none _ (congrArg Prod.snd e.symm)

variable (hd : (4 * g) ^ 300 < H) (hR : 0 < R) (hRT : R * H ^ 2 ≤ T) (hx : ((wd x + wd y : ℕ) : ℝ) * H ≤ L)

include hn in
theorem input_eval (neutral : ∀ v, P.diagram.arity v = 0 → ∀ t, Transcript.sample (P.diagram.table v) t = 1) :
    (G.input hg hH hT ok hs hd hR hRT hx).diagram.eval = P.diagram.eval := by
  have ne (v : ((Cells.before P)).V) (h : ((Cells.before P)).arity v = 0) (t : Transcript.Ports (((Cells.before P)).table v) → Bool) :
      Transcript.sample (((Cells.before P)).table v) t = 1 := by
    rcases v with i|j
    · exact neutral i h t
    · exact ((by decide : 2 ≠ 0) h).elim
  exact (Diagram.eval_pad (((G.cells hg hH hT ok hs)).stations (G.bin hg hH hT ok hs)) R).trans
    (((G.separated hg hH hT ok hs hn).prune_eval ne).trans (eval_ident P.diagram))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
open Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (G : Diagram F x y)

def axis : (((Border.attach (ident F x y) G))).End → Option Bool × G.End
  | .inl (.inl i) => (some false, .inl (.inl i))
  | .inl (.inr (.inl e)) => (none, .inl (.inr e))
  | .inl (.inr (.inr (.inl i))) => (none, .inl (.inl i))
  | .inl (.inr (.inr (.inr j))) => (some true, .inr (.inl j))
  | .inr (.inl j) => (some false, .inr (.inl j))
  | .inr (.inr (.inl e)) => (none, .inr (.inr e))
  | .inr (.inr (.inr (.inl i))) => (some true, .inl (.inl i))
  | .inr (.inr (.inr (.inr j))) => (none, .inr (.inl j))

def real : G.End → (((Border.attach (ident F x y) G))).End
  | .inl (.inl i) => .inl (.inr (.inr (.inl i)))
  | .inl (.inr e) => .inl (.inr (.inl e))
  | .inr (.inl i) => .inr (.inr (.inr (.inr i)))
  | .inr (.inr e) => .inr (.inr (.inl e))

def copy : Bool → slots x ⊕ slots y → (((Border.attach (ident F x y) G))).End
  | false, i => boundaryEnd ((Border.attach (ident F x y) G)) i
  | true, .inl i => .inr (.inr (.inr (.inl i)))
  | true, .inr j => .inl (.inr (.inr (.inr j)))

theorem axis_real (q : G.End) : axis G (real G q) = (none, q) := by rcases q with (_|_)|(_|_) <;> rfl
theorem axis_copy (b : Bool) (i : slots x ⊕ slots y) :
    axis G (copy G b i) = (some b, boundaryEnd G i) := by cases b <;> cases i <;> rfl

theorem covered (t : (((Border.attach (ident F x y) G))).End) : (∃ q, t = real G q) ∨ (∃ b i, t = copy G b i) := by
  rcases t with (i|e|i|j)|(j|e|i|j)
  · exact .inr ⟨false, .inl i, rfl⟩
  · exact .inl ⟨.inl (.inr e), rfl⟩
  · exact .inl ⟨.inl (.inl i), rfl⟩
  · exact .inr ⟨true, .inr j, rfl⟩
  · exact .inr ⟨false, .inr j, rfl⟩
  · exact .inl ⟨.inr (.inr e), rfl⟩
  · exact .inr ⟨true, .inl i, rfl⟩
  · exact .inl ⟨.inr (.inl j), rfl⟩

theorem axis_inj : Function.Injective (axis G) := by
  intro i j h
  rcases covered G i with ⟨_, rfl⟩|⟨_, _, rfl⟩ <;> rcases covered G j with ⟨_, rfl⟩|⟨_, _, rfl⟩ <;>
    simp only [axis_real, axis_copy, Prod.mk.injEq, reduceCtorEq, Option.some.injEq,
      (boundaryEnd G).injective.eq_iff, true_and, false_and] at h
  · rw [h]
  · rw [h.1, h.2]

theorem station_real (q : G.End) : (((Border.attach (ident F x y) G))).station (real G q) = Sum.inl (G.station q) := by
  rcases q with (_|_)|(_|_) <;> rfl

theorem station_copy (b : Bool) (i : slots x ⊕ slots y) : (((Border.attach (ident F x y) G))).station (copy G b i) = Sum.inr i := by
  cases b <;> cases i <;> rfl

theorem factor_real (v : G.V) (w : (((Border.attach (ident F x y) G))).End → Bool) :
    (((Border.attach (ident F x y) G))).weight (.inl v) (w ∘ .inl) (w ∘ .inr) =
      G.weight v (w ∘ real G ∘ .inl) (w ∘ real G ∘ .inr) := by
  unfold Diagram.weight
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext i
  · change w (.inl (Border.merge _ _ _ _ (.inl (G.src ⟨v, i⟩)))) = w (real G (.inl (G.src ⟨v, i⟩)))
    cases G.src ⟨v, i⟩ <;> rfl
  · change w (.inr (((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)))
      (Border.merge _ _ _ _ (.inl (G.dst ⟨v, i⟩))))) = w (real G (.inr (G.dst ⟨v, i⟩)))
    cases G.dst ⟨v, i⟩ <;> rfl

theorem factor_copy (i : slots x ⊕ slots y) (w : (((Border.attach (ident F x y) G))).End → Bool) :
    (((Border.attach (ident F x y) G))).weight (.inr i) (w ∘ .inl) (w ∘ .inr) =
      if w (copy G false i) = w (copy G true i) then 1 else 0 := by
  cases i
  · rfl
  · simp only [eq_comm (a := w (copy G false _))]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} (C : Cells P a g H T L)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r P.diagram)
  {m d k u : ℕ} (bin : P.diagram.V → Fin H) (w : (Frame S m d a k u).obj)

abbrev rowAt (w : (Frame S m d a k u).obj) (t : B m × B a) := (w t.1).2 t.2

structure Manifest where
  cell : C.A ↪ B m × B a
  number : Option (Fin H) ↪ B k
  zero : number none = 0
  rank : P.diagram.V → B u
  one : ∀ i j, 0 < P.diagram.arity i → 0 < P.diagram.arity j → C.cell i = C.cell j → rank i = rank j → i = j
  first : ∀ i, (p.vertex i).2.2 = 0
  slot_eq : ∀ i, 0 < P.diagram.arity i → slot S (rowAt w (cell (C.cell i))) (rank i) = number (some (bin i))
  pattern_eq : ∀ i, 0 < P.diagram.arity i →
    label S (rowAt w (cell (C.cell i))) (rank i) = S.pattern r (p.vertex i)
  appears : ∀ t j, slot S (rowAt w t) j ≠ 0 → ∃ i, 0 < P.diagram.arity i ∧ cell (C.cell i) = t ∧ rank i = j
  index : B m → B m → B d
  stay : ∀ v, index v v = 0
  self : ∀ v, (w v).1 0 = v
  peer : ∀ i s j t, 0 < S.width r (p.vertex i, s) → S.peer r (p.vertex i, s) = some (p.vertex j, t) →
    let v := cell (C.cell i)
    let v' := cell (C.cell j)
    ((rowAt w v (rank i)).2.2 s = (index v.1 v'.1, number (some (bin j)), rank j)) ∧
      (w v.1).1 (index v.1 v'.1) = v'.1 ∧ v.2 = v'.2

namespace Manifest
variable {C p bin w} (A : Manifest C p bin w)

abbrev address (v : P.diagram.V) := A.cell (C.cell v)
abbrev row (v : P.diagram.V) := rowAt w (A.address v)
abbrev mobile (v : P.diagram.V) := A.number (some (bin v))

theorem mobile_ne (v : P.diagram.V) : A.mobile v ≠ 0 :=
  fun h => Option.some_ne_none _ (A.number.injective (h.trans A.zero.symm))

def seat : C.Slot ↪ ((scheme S m d a k u)).Vtx :=
  (A.cell.prodMap A.number).trans (Equiv.prodAssoc _ _ _).toEmbedding

abbrev vertex : (C.stations bin).V ↪ ((scheme S m d a k u)).Vtx := (Function.Embedding.subtype _).trans A.seat
abbrev idSlot (f : Option Bool) (v : P.diagram.V) := f.elim (A.mobile v) (fun _ => 0)
def place (f : Option Bool) (v : P.diagram.V) : ((scheme S m d a k u)).Vtx := ((A.address v).1, (A.address v).2, A.idSlot f v)
def span (f : Option Bool) (v : P.diagram.V) (s : B S.e) : ((scheme S m d a k u)).Span :=
  (A.place f v, Parcel.index _ _ (f.getD false, A.rank v, s))

theorem positive {v : P.diagram.V} {s : B S.e} (hw : 0 < S.width r (p.vertex v, s)) :
    0 < P.diagram.arity v := by
  have ht : Nonempty (P.diagram.Port v) := ⟨(p.pin v).symm ⟨s, ⟨0, hw⟩⟩⟩
  simpa [Diagram.Port, Diagram.arity] using Fintype.card_pos_iff.mpr ht

theorem raw_length {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) :
    (label S (A.row v) (A.rank v)).width 0 s = S.width r (p.vertex v, s) := by
  rw [A.pattern_eq v hv, Scheme.width, A.first]

theorem raw_exposed {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) :
    exposed S (A.row v) (A.rank v) s ↔ S.peer r (p.vertex v, s) = none := by
  unfold exposed Scheme.peer
  rw [A.pattern_eq v hv, A.first]
  exact Option.map_eq_none_iff.symm

theorem accept {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) (f : Option Bool)
    (hf : f ≠ none → S.peer r (p.vertex v, s) = none) :
    accepts S (A.row v) (A.idSlot f v) (f.getD false) (A.rank v) s := by
  unfold accepts
  rw [A.slot_eq v hv]
  refine ⟨A.mobile_ne v, ?_⟩
  cases f with
  | none => exact .inr ⟨rfl, rfl⟩
  | some b => exact .inl ⟨rfl, (A.raw_exposed hv s).mpr (hf (Option.some_ne_none _))⟩

theorem length_eq {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) (f : Option Bool)
    (hf : f ≠ none → S.peer r (p.vertex v, s) = none) :
    length S (A.row v) (A.idSlot f v) (f.getD false, A.rank v, s) = S.width r (p.vertex v, s) := by
  rw [length, ite_eq_left (A.accept hv s f hf), A.raw_length hv s]

theorem width_eq {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) (f : Option Bool)
    (hf : f ≠ none → S.peer r (p.vertex v, s) = none) :
    ((scheme S m d a k u)).width (encode S w) (A.span f v s) = S.width r (p.vertex v, s) := by
  rw [Scheme.width, pattern_encode]
  simpa only [span, place, pattern, size, Equiv.symm_apply_apply] using A.length_eq hv s f hf

theorem dir_eq {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) (f : Option Bool) :
    ((scheme S m d a k u)).direction (encode S w) (A.span f v s) =
      cond (f.getD false) (!(S.direction r (p.vertex v, s))) (S.direction r (p.vertex v, s)) := by
  rw [Scheme.direction, pattern_encode]
  simp only [span, place, pattern, Equiv.symm_apply_apply, side]
  rw [Scheme.direction, A.first]
  exact congrArg (fun l : Assembly.Pattern F _ _ _ => cond (f.getD false) (!(l.direction 0 s)) (l.direction 0 s))
    (A.pattern_eq v hv)

theorem span_inj {v v' : P.diagram.V} {s s' : B S.e} {f f' : Option Bool}
    (hv : 0 < P.diagram.arity v) (hv' : 0 < P.diagram.arity v')
    (he : A.span f v s = A.span f' v' s') : f = f' ∧ v = v' ∧ s = s' := by
  have hl : A.address v = A.address v' := congrArg (fun t : ((scheme S m d a k u)).Span => (t.1.1, t.1.2.1)) he
  have ht : A.idSlot f v = A.idSlot f' v' := congrArg (fun t : ((scheme S m d a k u)).Span => t.1.2.2) he
  obtain ⟨hb, hr⟩ := Prod.mk.inj ((Parcel.index u S.e).injective (congrArg Prod.snd he))
  have hvv := A.one _ _ hv hv' (A.cell.injective hl) (Prod.mk.inj hr).1
  refine ⟨?_, hvv, (Prod.mk.inj hr).2⟩
  cases f <;> cases f'
  · rfl
  · exact ((A.mobile_ne v) ht).elim
  · exact ((A.mobile_ne v') ht.symm).elim
  · exact congrArg some hb

private theorem split_span (i : B m) (l : B a) (j : B k) (b : Bool) (x : B u) (s : B S.e)
    (ht : 0 < ((scheme S m d a k u)).width (encode S w) ((i, l, j), Parcel.index _ _ (b, x, s))) :
    accepts S (rowAt w (i, l)) j b x s ∧ 0 < (label S (rowAt w (i, l)) x).width 0 s := by
  have e : ((scheme S m d a k u)).width (encode S w) ((i, l, j), Parcel.index _ _ (b, x, s)) = length S (rowAt w (i, l)) j (b, x, s) := by
    rw [Scheme.width, pattern_encode]
    simp only [pattern, size, Equiv.symm_apply_apply, rowAt]
  have h := ht.trans_eq e
  unfold length at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact (lt_irrefl _ h).elim

theorem used (t : ((scheme S m d a k u)).Span) (ht : 0 < ((scheme S m d a k u)).width (encode S w) t) :
    ∃ f v s, A.span f v s = t ∧ 0 < S.width r (p.vertex v, s) ∧
      (f ≠ none → S.peer r (p.vertex v, s) = none) := by
  obtain ⟨⟨i, l, j⟩, q⟩ := t
  obtain ⟨⟨b, x, s⟩, rfl⟩ := (Parcel.index u S.e).surjective q
  obtain ⟨ha, ht'⟩ := split_span i l j b x s ht
  clear ht
  obtain ⟨v, hv, he, hr⟩ := A.appears (i, l) x ha.1
  have hw : 0 < S.width r (p.vertex v, s) := by
    rw [← A.raw_length hv, hr]
    unfold row address
    rw [he]; exact ht'
  have e : A.row v = rowAt w (i, l) := congrArg (rowAt w) he
  obtain ⟨rfl, hp⟩|⟨hj, rfl⟩ := ha.2
  · refine ⟨some b, v, s, ?_, hw, fun _ => (A.raw_exposed hv s).mp ?_⟩
    · simp only [span, place, address, he, hr]; rfl
    · rw [e, hr]; exact hp
  · have hm : A.mobile v = j := by
      rw [show A.mobile v = slot S (A.row v) (A.rank v) from (A.slot_eq v hv).symm, e, hr]
      exact hj.symm
    refine ⟨none, v, s, ?_, hw, by simp⟩
    simp only [span, place, address, he, hr, idSlot, Option.elim_none, hm]; rfl

end Manifest
end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

abbrev stub (p : S.Presentation r P.diagram) (q : ((P.diagram)).End) := (p.toSeating.ends q).1.2

theorem old (p : S.Presentation r P.diagram) (q : ((P.diagram)).End) :
    (p.toSeating.ends q).1 = (p.vertex (((P.diagram)).station q), stub p q) := Prod.ext (p.end_station q) rfl

theorem live (p : S.Presentation r P.diagram) (q : ((P.diagram)).End) : 0 < ((P.diagram)).arity (((P.diagram)).station q) :=
  positive ((old p q) ▸ (p.toSeating.ends q).2.pos)

def destination (t : ((Cells.before P)).End) : ((scheme S m d a k u)).Span :=
  let z := axis (P.diagram) t
  A.span z.1 (((P.diagram)).station z.2) (stub p z.2)

theorem is_exposed (p : S.Presentation r P.diagram) (t : ((Cells.before P)).End) :
    (axis (P.diagram) t).1 ≠ none → S.peer r (p.toSeating.ends (axis (P.diagram) t).2).1 = none := by
  rcases covered (P.diagram) t with ⟨q, rfl⟩|⟨b, i, rfl⟩
  · simp only [axis_real]; exact fun he => (he rfl).elim
  · rw [axis_copy]; exact fun _ => (p.no_peer _).mpr ⟨i, rfl⟩

theorem destination_size (t : ((Cells.before P)).End) :
    ((scheme S m d a k u)).width (encode S w) (A.destination t) = S.width r (p.toSeating.ends (axis (P.diagram) t).2).1 := by
  have h := is_exposed p t
  rw [old p] at h ⊢
  exact A.width_eq (live p _) _ _ h

def route (t : ((Cells.before P)).End) : ((scheme S m d a k u)).Pin (encode S w) :=
  ⟨A.destination t, (p.toSeating.ends (axis (P.diagram) t).2).2.cast (A.destination_size t).symm⟩

theorem route_inj : Function.Injective A.route := by
  intro i j h
  have he : A.destination i = A.destination j := congrArg Sigma.fst h
  have hi := live p (axis (P.diagram) i).2
  have hj := live p (axis (P.diagram) j).2
  obtain ⟨hd, hv, hs⟩ := A.span_inj hi hj he
  apply axis_inj (P.diagram)
  refine Prod.ext hd (p.toSeating.ends.injective ?_)
  have ht : (p.toSeating.ends (axis (P.diagram) i).2).1 = (p.toSeating.ends (axis (P.diagram) j).2).1 :=
    by rw [old p (axis (P.diagram) i).2, old p (axis (P.diagram) j).2, hv, hs]
  exact Sigma.ext ht ((Fin.heq_ext_iff (congrArg (S.width r) ht)).mpr
    (congrArg (fun t : ((scheme S m d a k u)).Pin (encode S w) => t.2.val) h))

theorem route_surj : Function.Surjective A.route := by
  rintro ⟨s, j⟩
  obtain ⟨f, v, b, rfl, hw, hb⟩ := A.used s j.pos
  let q : S.Pin r := ⟨(p.vertex v, b), j.cast (A.width_eq (positive hw) b f hb)⟩
  let i := p.toSeating.ends.symm q
  have hi : p.toSeating.ends i = q := p.toSeating.ends.apply_symm_apply q
  have hv : ((P.diagram)).station i = v :=
    p.vertex.injective ((p.end_station i).symm.trans (congrArg (fun z : S.Pin r => z.1.1) hi))
  have hq : ∃ t, axis (P.diagram) t = (f, i) := by
    cases f with
    | none => exact ⟨real (P.diagram) i, axis_real (P.diagram) _⟩
    | some c =>
      obtain ⟨l, hl⟩ := (p.no_peer i).mp (by rw [hi]; exact hb (Option.some_ne_none _))
      exact ⟨copy (P.diagram) c l, (axis_copy (P.diagram) _ _).trans (Prod.ext rfl hl)⟩
  obtain ⟨t, ht⟩ := hq
  have hd : A.destination t = A.span f v b := by
    unfold destination
    rw [ht]
    dsimp only
    rw [hv, show stub p i = b from congrArg (fun z : S.Pin r => z.1.2) hi]
  refine ⟨t, Sigma.ext hd ((Fin.heq_ext_iff (congrArg (((scheme S m d a k u)).width (encode S w)) hd)).mpr ?_)⟩
  change (p.toSeating.ends (axis (P.diagram) t).2).2.val = j.val
  rw [ht, hi]; rfl

theorem location (t : ((Cells.before P)).End) : (A.route t).1.1 = A.seat (C.seat bin (((Cells.before P)).station t)) := by
  change A.place _ _ = _
  rcases covered (P.diagram) t with ⟨i, rfl⟩|⟨b, j, rfl⟩
  · rw [axis_real, station_real]
    rfl
  · rw [axis_copy, station_copy, station_boundary]
    exact congrArg (fun k => ((A.address (portEnd (P.diagram) j)).1, (A.address (portEnd (P.diagram) j)).2, k)) A.zero.symm

theorem direction (hd : p.Directed) (t : ((Cells.before P)).End) : ((scheme S m d a k u)).direction (encode S w) (A.route t).1 = t.isRight := by
  rw [show (A.route t).1 = A.destination t from rfl, destination, A.dir_eq (live p _), ← old, hd]
  rcases t with (_|_|_|_)|(_|_|_|_) <;> rfl

variable (sep : (Cells.before P).Separated (C.seat bin))

def ends : (C.stations bin).End ≃ ((scheme S m d a k u)).Pin (encode S w) :=
  sep.ends.symm.trans (Equiv.ofBijective A.route ⟨A.route_inj, A.route_surj⟩)

theorem ends_at (t : ((Cells.before P)).End) : A.ends sep (sep.ends t) = A.route t :=
  congrArg A.route (sep.ends.symm_apply_apply t)

theorem station (t : (C.stations bin).End) :
    (A.ends sep t).1.1 = A.vertex ((C.stations bin).station t) := by
  obtain ⟨q, rfl⟩ := sep.ends.surjective t
  rw [ends_at, location, ← sep.station]
  rcases q with (_|_)|(_|_) <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

def Leads (q t : ((scheme S m d a k u)).Span) : Prop :=
  ((scheme S m d a k u)).peer (encode S w) q = some t ∧ ((scheme S m d a k u)).arc (encode S w) q = some (A.index q.1.1 t.1.1, t.1.2.2)

abbrev localLink (q : ((scheme S m d a k u)).Span) := (((scheme S m d a k u)).pattern (encode S w) q.1).peer q.1.2.2 q.2

private theorem leads_of {q t : ((scheme S m d a k u)).Span}
    (h : localLink (w := w) q = some (A.index q.1.1 t.1.1, t.1.2.2, t.2))
    (hn : (w q.1.1).1 (A.index q.1.1 t.1.1) = t.1.1) (hb : q.1.2.1 = t.1.2.1) :
    A.Leads q t := by
  unfold localLink at h
  unfold Leads Scheme.peer Scheme.arc Pattern.target
  rw [h]
  simp only [Option.map_some, Parcel.encode, hn, hb, and_self]

theorem local_link (f : Option Bool) (v : ((P.diagram)).V) (s : B S.e) :
    localLink (w := w) (A.span f v s) =
      Parcel.link S (A.row v) (A.idSlot f v) (f.getD false, A.rank v, s) := by
  unfold localLink
  rw [pattern_encode]
  simp only [span, place, pattern, Equiv.symm_apply_apply, row, rowAt]

variable {i j : P.diagram.V} {s t : B S.e}

theorem joined (hw : 0 < S.width r (p.vertex i, s)) (he : S.peer r (p.vertex i, s) = some (p.vertex j, t)) :
    A.Leads (A.span none i s) (A.span none j t) := by
  obtain ⟨hp, hn, hb⟩ := A.peer i s j t hw he
  apply A.leads_of _ hn hb
  have hi := positive hw
  have ht : ∃ d k, (label S (A.row i) (A.rank i)).peer 0 s = some (d, k, t) := by
    rw [A.pattern_eq _ hi, ← A.first i]
    obtain ⟨⟨d, k, e⟩, h₁, h₂⟩ := Option.map_eq_some_iff.mp he
    have : e = t := congrArg Prod.snd h₂
    subst e
    exact ⟨_, _, h₁⟩
  obtain ⟨l, k, hk⟩ := ht
  rw [A.local_link, Parcel.link, A.length_eq hi s none (by simp), ite_eq_left hw]
  change (if A.mobile i = 0 then _ else _) = _
  rw [ite_eq_right (A.mobile_ne i), hk]
  dsimp only
  rw [show (A.row i (A.rank i)).2.2 s = _ from hp]
  rfl

theorem exposed (hw : 0 < S.width r (p.vertex i, s)) (he : S.peer r (p.vertex i, s) = none) :
    ((scheme S m d a k u)).peer (encode S w) (A.span (some false) i s) = none ∧
      A.Leads (A.span none i s) (A.span (some true) i s) ∧
      A.Leads (A.span (some true) i s) (A.span none i s) := by
  have hi := positive hw
  have hg := (A.raw_exposed hi s).mpr he
  have hn : (w (A.address i).1).1 (A.index (A.address i).1 (A.address i).1) = (A.address i).1 := by
    rw [A.stay, A.self]
  have hl (b : Option Bool) := A.length_eq hi s b (fun _ => he)
  constructor
  · change (localLink (w := w) _).map _ = _
    rw [A.local_link, Parcel.link, hl, ite_eq_left hw]
    simp [idSlot]
  constructor
  · refine A.leads_of ?_ hn rfl
    rw [A.local_link, Parcel.link, hl, ite_eq_left hw]
    change (if A.mobile i = 0 then _ else _) = _
    rw [ite_eq_right (A.mobile_ne i), hg]
    simp only [span, place, A.stay]
    rfl
  · refine A.leads_of ?_ hn rfl
    rw [A.local_link, Parcel.link, hl, ite_eq_left hw]
    simp only [idSlot, Option.elim_some, ite_true, Option.getD_some, span, place, A.stay]
    rw [show slot S (A.row i) (A.rank i) = A.mobile i from A.slot_eq i hi]
    rfl

theorem unused {q : ((scheme S m d a k u)).Span} (h : ¬0 < ((scheme S m d a k u)).width (encode S w) q) : ((scheme S m d a k u)).peer (encode S w) q = none := by
  rw [Scheme.width, pattern_encode] at h
  simp only [pattern, size] at h
  rw [Scheme.peer, pattern_encode]
  change (Parcel.link _ _ _ _).map _ = none
  unfold Parcel.link
  rw [ite_eq_right h]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

def Bond (i j : ((Cells.before P)).End) : Prop :=
  A.Leads (A.route i).1 (A.route j).1 ∧ A.Leads (A.route j).1 (A.route i).1 ∧
    ((scheme S m d a k u)).width (encode S w) (A.route i).1 = ((scheme S m d a k u)).width (encode S w) (A.route j).1 ∧
    (A.route i).2.val = (A.route j).2.val

theorem Bond.swap {i j : ((Cells.before P)).End} (e : A.Bond i j) : A.Bond j i :=
  ⟨e.2.1, e.1, e.2.2.1.symm, e.2.2.2.symm⟩

theorem real_span (i : ((P.diagram)).End) :
    (A.route (real (P.diagram) i)).1 = A.span none (((P.diagram)).station i) (stub p i) := by
  simp only [route, destination, axis_real]

theorem copy_span (b : Bool) (i : slots x ⊕ slots y) :
    (A.route (copy (P.diagram) b i)).1 = A.span (some b) (portEnd (P.diagram) i) (stub p (boundaryEnd (P.diagram) i)) := by
  simp only [route, destination, axis_copy, station_boundary]

theorem routed_width (i : ((Cells.before P)).End) :
    ((scheme S m d a k u)).width (encode S w) (A.route i).1 = S.width r (p.toSeating.ends (axis (P.diagram) i).2).1 :=
  A.destination_size i

theorem offset (i : ((Cells.before P)).End) : (A.route i).2.val = (p.toSeating.ends (axis (P.diagram) i).2).2.val := rfl

private theorem bond_old (z : ((P.diagram)).E) :
    A.Bond (real (P.diagram) (.inl (.inr z))) (real (P.diagram) (.inr (.inr z))) := by
  have h := p.internal z
  have b := p.proper _ _ h.1
  have go {i j : ((P.diagram)).End} (he : S.peer r (p.toSeating.ends i).1 = some (p.toSeating.ends j).1) :
      A.Leads (A.route (real (P.diagram) i)).1 (A.route (real (P.diagram) j)).1 := by
    rw [old p i, old p j] at he
    rw [real_span, real_span]
    exact A.joined ((old p i) ▸ (p.toSeating.ends i).2.pos) he
  refine ⟨go h.1, go b.1, ?_, ?_⟩
  · rw [routed_width, routed_width, axis_real, axis_real]; exact b.2.1
  · rw [offset, offset, axis_real, axis_real]; exact h.2

private theorem bond_copy (i : slots x ⊕ slots y) :
    ((scheme S m d a k u)).peer (encode S w) (A.route (copy (P.diagram) false i)).1 = none ∧
      A.Bond (real (P.diagram) (boundaryEnd (P.diagram) i)) (copy (P.diagram) true i) := by
  let q := boundaryEnd (P.diagram) i
  have he := (p.no_peer q).mpr ⟨i, rfl⟩
  have hw := (p.toSeating.ends q).2.pos
  rw [old p q] at he hw
  obtain ⟨h₁, h₂, h₃⟩ := A.exposed hw he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [copy_span, ← station_boundary]; exact h₁
  · rw [real_span, copy_span, ← station_boundary]; exact h₂
  · rw [real_span, copy_span, ← station_boundary]; exact h₃
  · rw [routed_width, routed_width, axis_real, axis_copy]
  · rw [offset, offset, axis_real, axis_copy]

theorem internal (i : ((Cells.before P)).E) : A.Bond (.inl (.inr i)) (.inr (.inr i)) := by
  rcases i with z|i|j
  · exact A.bond_old z
  · exact (A.bond_copy (.inl i)).2
  · exact ((A.bond_copy (.inr j)).2.swap A)

theorem outside (i : slots x ⊕ slots y) :
    ((scheme S m d a k u)).peer (encode S w) (A.route (boundaryEnd (Cells.before P) i)).1 = none := (A.bond_copy i).1

private theorem reciprocal {q t : ((scheme S m d a k u)).Span} (he : ((scheme S m d a k u)).peer (encode S w) q = some t) :
    ∃ i j : ((Cells.before P)).End, (A.route i).1 = q ∧ (A.route j).1 = t ∧ A.Bond i j ∧ i.isRight ≠ j.isRight := by
  have hq : 0 < ((scheme S m d a k u)).width (encode S w) q := by
    by_contra hn
    rw [unused hn] at he
    contradiction
  obtain ⟨i, hi⟩ := A.route_surj ⟨q, ⟨0, hq⟩⟩
  have hw : (A.route i).1 = q := congrArg Sigma.fst hi
  rw [← hw] at he
  rcases i with (i|i)|(i|i)
  · exact (Option.some_ne_none t (he.symm.trans (A.outside (.inl i)))).elim
  · have e := A.internal i
    exact ⟨_, _, hw, Option.some.inj (e.1.1.symm.trans he), e, Bool.false_ne_true⟩
  · exact (Option.some_ne_none t (he.symm.trans (A.outside (.inr i)))).elim
  · have e := (A.internal i).swap A
    exact ⟨_, _, hw, Option.some.inj (e.1.1.symm.trans he), e, Ne.symm Bool.false_ne_true⟩

include A in
theorem proper (hd : p.Directed) : ((scheme S m d a k u)).Proper (encode S w) := by
  intro i j he
  obtain ⟨s, t, rfl, rfl, b, hn⟩ := A.reciprocal he
  exact ⟨b.2.1.1, b.2.2.1, by rwa [A.direction hd, A.direction hd]⟩

theorem arc_eq (i : ((scheme S m d a k u)).Span) :
    ((scheme S m d a k u)).arc (encode S w) i = (((scheme S m d a k u)).peer (encode S w) i).map (fun q => (A.index i.1.1 q.1.1, q.1.2.2)) := by
  cases h : ((scheme S m d a k u)).peer (encode S w) i with
  | none =>
    have he := Scheme.destination (r := (encode S w)) i
    rw [h, Option.map_none] at he
    exact Option.map_eq_none_iff.mp he.symm
  | some t =>
    obtain ⟨s, u, rfl, rfl, b, _⟩ := A.reciprocal h
    exact b.1.2

include A in
theorem resolved : ((scheme S m d a k u)).Resolved (encode S w) := by
  intro v i j _ _ h
  rw [A.arc_eq, A.arc_eq]
  simpa only [Option.map_map, Function.comp_def] using
    congrArg (Option.map (fun y : ((scheme S m d a k u)).Vtx => (A.index v.1 y.1, y.2.2))) h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} (D : Template F) (n : ℕ)

abbrev Sheet := Format.vec n (.pair (.addr D.scheme.ℓ) (.pair (.addr D.count) (.addr (n + 1))))

theorem sheet_width : (D.Sheet n).width = 2 ^ n * (D.scheme.ℓ + (D.count + (n + 1))) := by
  simp only [Sheet, Format.width_vec, Format.width_pair, Format.width_addr]
  exact congrArg (fun x => 2 ^ n * (D.scheme.ℓ + (D.count + x))) (Format.width_addr (n + 1))

namespace Sheet

variable {n} (c : (D.Sheet n).obj)

def weights (j : B n) (i : B n) := if (c i).2.2 = (c j).2.2 then D.load (c i).2.1 else 0

def list (u : ℕ) (l : B n → ℝ) (i : B n) : B u :=
  let s := Presents.Plan.active l
  if h : i ∈ s ∧ s.card ≤ 2 ^ u then Fin.castLE h.2 (s.equivFin ⟨i, h.1⟩) else 0

theorem list_inj (u : ℕ) (l : B n → ℝ) (hl : (Presents.Plan.active l).card ≤ 2 ^ u) :
    Set.InjOn (list u l) (Presents.Plan.active l) := by
  intro i hi j hj h
  let s := Presents.Plan.active l
  have he (x : B n) (hx : x ∈ s) : list u l x = Fin.castLE hl (s.equivFin ⟨x, hx⟩) :=
    dite_eq_left (show x ∈ s ∧ s.card ≤ 2 ^ u from ⟨hx, hl⟩)
  rw [he i hi, he j hj] at h
  exact congrArg Subtype.val (s.equivFin.injective ((Fin.castLE_injective hl) h))

abbrev rank (u : ℕ) (j : B n) := list u (weights D c j) j
abbrev bins (H T : ℕ) (hH : 0 < H) (j : B n) := Cells.chooseBin H T hH (weights D c j) j
abbrev slots (H : ℕ) := Nat.clog 2 (H + 1)

def number (H : ℕ) : Option (Fin H) ↪ B (slots H) :=
  ((finSuccEquiv H).symm.toEmbedding).trans (Fin.castLEEmb (Nat.le_pow_clog (by decide) _))

theorem number_none (H : ℕ) : number H none = 0 := by apply Fin.ext; rfl

def live (j : B n) := Nonempty ((D.scheme.decode (c j).1).Pin 0)

def eligible (u : ℕ) (z : B (n + 1)) (b : B u) (j : B n) : Prop :=
  live D c j ∧ (c j).2.2 = z ∧ rank D c u j = b

def find (u : ℕ) (z : B (n + 1)) (b : B u) : Option (B n) :=
  if h : ∃ j, eligible D c u z b j then some h.choose else none

theorem find_spec (u : ℕ) (z : B (n + 1)) (b : B u) (j : B n) (he : find D c u z b = some j) :
    eligible D c u z b j := by
  unfold find at he
  split at he
  · rename_i h
    rw [← Option.some.inj he]
    exact h.choose_spec
  · contradiction

variable (H T : ℕ) (hH : 0 < H) (u d : ℕ)
  (neigh : B D.scheme.d → (D.Sheet n).obj)
  (nav : B (n + 1) → B D.scheme.d → B (n + 1) → B d)

def target (j : B n) (s : B D.scheme.e) : (Parcel.destination d (slots H) u).obj :=
  match (D.scheme.decode (c j).1).peer 0 s with
  | none => (0, 0, 0)
  | some t =>
    let w := neigh t.1
    (nav (c j).2.2 t.1 (w j).2.2, number H (some (bins D w H T hH j)), rank D w u j)

def record (z : B (n + 1)) : (Parcel.record D.scheme d (slots H) u).obj := fun i =>
  match find D c u z i with
  | none => (0, 0, fun _ => (0, 0, 0))
  | some j => (number H (some (bins D c H T hH j)), (c j).1, target D c H T hH u d neigh nav j)

end Sheet

variable [Field F] (a : ℕ) (ha : a < D.scheme.h) (g H T : ℕ) (r : D.format.obj)

def sheet (v : B D.scheme.m) (x : B a) : (D.Sheet (D.scheme.h - a)).obj := fun j =>
  let i := D.position a ha.le x j
  ((r.1 v).2 i, D.counter r v i, Presents.Plan.labels (D := D) (r := r) (ha := ha)
    (g := g) (H := H) (T := T) v x j)

abbrev childInput := Child.fromGroup (D.groups a ha.le r) false
abbrev binNav := Child.neighbors (D.scheme.h - a) g (D.childInput a ha r)
abbrev childM := D.scheme.m + ((D.scheme.h - a) + 1)
abbrev childD := Child.nextWidth (D.scheme.h - a) g D.scheme.d

def childFrame (hH : 0 < H) (u : ℕ) : (Parcel.Frame D.scheme (D.childM a) (D.childD a g) a (Sheet.slots H) u).obj :=
  let Z := D.binNav a ha g r
  let y := Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1)
  let f := D.sheet a ha g H T r
  fun i => (Z i, fun j => Sheet.record D (f (y i).1 j) H T hH u _
    (fun s => f (D.nav r (y i).1 s) j)
    (fun l s l' => Child.index Z (y.symm ((y i).1, l)) (y.symm (D.nav r (y i).1 s, l')))
    (y i).2)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
open Coloring Packing Rounds Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  {g H T a u : ℕ} {L θ : ℝ} {ha : a < D.scheme.h} (G : p.Plan ha g H T)

abbrev parent (i : ((P.diagram)).V) := p.host (P.place i).1
abbrev prefixOf (i : ((P.diagram)).V) := cellIndex _ (ancestor ha.le (P.place i).2)
abbrev sheetAt (i : ((P.diagram)).V) := (D.sheet a ha g H T r) (parent (p := p) i) (prefixOf (ha := ha) i)
abbrev rank (u : ℕ) (i : ((P.diagram)).V) := Sheet.list u (G.weight (G.col i)) (((row (P := P) (ha := ha))) i)

def cellAddr : (G.group.Colony) ↪ B (D.childM a) × B a :=
  ((⟨G.group.site, G.group.site_injective⟩ : (G.group.Colony) ↪ _).trans splitSite.toEmbedding).trans
    ((Child.host p.host (D.scheme.h - a)).prodMap (cellIndex _).toEmbedding)

theorem cell_parts (i : ((P.diagram)).V) :
    G.cellAddr (G.col i) = ((Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1)).symm (((parent (p := p))) i, G.interval (G.col i)), ((prefixOf (P := P) (ha := ha))) i) := rfl

omit [Field F] in
private theorem position_inj : Function.Injective
    (fun t : B a × B (D.scheme.h - a) => D.position a ha.le t.1 t.2) :=
  ((cellIndex _).injective.comp (splitCell a ha.le).symm.injective).comp
    (((cellIndex a).symm.prodCongr (cellIndex (D.scheme.h - a)).symm).injective)

theorem given (i : ((P.diagram)).V) : p.pres.vertex i = (((parent (p := p))) i, D.position a ha.le (((prefixOf (P := P) (ha := ha))) i) (((row (P := P) (ha := ha))) i), 0) := by
  rw [p.vertex]
  have ht : D.position a ha.le (((prefixOf (P := P) (ha := ha))) i) (((row (P := P) (ha := ha))) i) = cellIndex _ (P.place i).2 := by
    unfold position prefixOf row
    simp only [Equiv.symm_apply_apply]
    exact congrArg (cellIndex _) ((splitCell a ha.le).symm_apply_apply (P.place i).2)
  rw [ht]

theorem row_label (i : ((P.diagram)).V) : D.scheme.decode (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) i (((row (P := P) (ha := ha))) i)).1 =
    D.scheme.pattern r.1 (p.pres.vertex i) := by rw [given (ha := ha)]; rfl

theorem row_interval (i : ((P.diagram)).V) :
    (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) i (((row (P := P) (ha := ha))) i)).2.2 = G.interval (G.col i) :=
  G.tag (occurrence (ha := ha) i).1 (occurrence (ha := ha) i).2

theorem row_weights (i : ((P.diagram)).V) :
    Sheet.weights D (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) i) (((row (P := P) (ha := ha))) i) = G.weight (G.col i) := by
  rw [← G.profile_eq]
  funext j
  unfold Sheet.weights
  rw [G.row_interval]
  rfl

theorem row_rank (i : ((P.diagram)).V) :
    Sheet.rank D (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) i) u (((row (P := P) (ha := ha))) i) = G.rank u i := congrArg (fun l => Sheet.list _ l _) (G.row_weights i)

theorem row_live (i : ((P.diagram)).V) (hi : 0 < ((P.diagram)).arity i) : Sheet.live D (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) i) (((row (P := P) (ha := ha))) i) := by
  have h : Nonempty (((P.diagram)).Port i) := Fintype.card_pos_iff.mp (by simpa [Diagram.Port, Diagram.arity] using hi)
  have h' : Nonempty (D.scheme.LocalPin r.1 (p.pres.vertex i)) := h.map (p.pres.pin i)
  rw [given (ha := ha)] at h'
  exact h'

theorem live_row (v : B D.scheme.m) (l : B a) (j : B (D.scheme.h - a)) (hw : Sheet.live D ((D.sheet a ha g H T r) v l) j) :
    ∃ i, 0 < ((P.diagram)).arity i ∧ ((parent (p := p))) i = v ∧ ((prefixOf (P := P) (ha := ha))) i = l ∧ ((row (P := P) (ha := ha))) i = j := by
  let v' : D.scheme.Vtx := (v, D.position a ha.le l j, 0)
  have hv : Nonempty (D.scheme.LocalPin r.1 v') := hw
  obtain ⟨z⟩ := hv
  obtain ⟨i, hi⟩ := p.pres.cover (D.scheme.port r.1 v' z)
  change p.pres.vertex i = v' at hi
  have h₁ : 0 < ((P.diagram)).arity i := Parcel.Manifest.positive (s := z.1) (by rw [hi]; exact z.2.pos)
  rw [given (ha := ha)] at hi
  have he := Prod.mk.inj hi
  have h₂ : (((prefixOf (P := P) (ha := ha))) i, ((row (P := P) (ha := ha))) i) = (l, j) := position_inj (ha := ha) (Prod.mk.inj he.2).1
  exact ⟨i, h₁, he.1, Prod.mk.inj h₂⟩

variable (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ)
  (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))

theorem row_bin (i : ((P.diagram)).V) :
    Sheet.bins D (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) i) H T hH (((row (P := P) (ha := ha))) i) = G.bin hg hH hT ok hs i :=
  congrArg (fun l => Cells.chooseBin H T hH l (((row (P := P) (ha := ha))) i)) (G.row_weights i)

abbrev depth (H : ℕ) (θ : ℝ) := Nat.clog 2 ⌈(H : ℝ) / θ⌉₊

def Room (u : ℕ) : Prop := ∀ c, (active (G.weight c)).card ≤ 2 ^ u

include hg hH hT ok hs in
theorem room (hθ : 0 < θ) : G.Room (depth H θ) := fun c =>
  (G.active_card hg hH hT ok hs hθ c).trans (Nat.le_pow_clog (by decide) _)

theorem unique_rank (hw : G.Room u) (i j : ((P.diagram)).V) (hi : 0 < ((P.diagram)).arity i) (hj : 0 < ((P.diagram)).arity j)
    (he : G.col i = G.col j) (hr : G.rank u i = G.rank u j) : i = j := by
  have mem i (h : 0 < ((P.diagram)).arity i) : ((row (P := P) (ha := ha))) i ∈ active (G.weight (G.col i)) :=
    mem_filter.mpr ⟨mem_univ _, (G.weight_at i).symm ▸ (Nat.cast_pos.mpr h).trans_le (P.cover i)⟩
  unfold rank at hr
  rw [he] at hr
  exact G.one (Prod.ext he (Sheet.list_inj u _ (hw _) (he ▸ mem i hi) (mem j hj) hr))

theorem eligible (v : B D.scheme.m) (l : B a) (z : B ((D.scheme.h - a) + 1)) (b : B u) (j : B (D.scheme.h - a)) :
    Sheet.eligible D ((D.sheet a ha g H T r) v l) u z b j ↔
      ∃ i, 0 < ((P.diagram)).arity i ∧ G.cellAddr (G.col i) = ((Match.rowIndex _ _).symm (v, z), l) ∧
        G.rank u i = b ∧ ((row (P := P) (ha := ha))) i = j := by
  constructor
  · rintro ⟨hl, hz, hr⟩
    obtain ⟨i, hi, rfl, rfl, rfl⟩ := live_row (p := p) _ _ _ hl
    refine ⟨i, hi, ?_, (G.row_rank i).symm.trans hr, rfl⟩
    rw [G.cell_parts, ← G.row_interval]
    exact congrArg (fun z => ((Match.rowIndex _ _).symm (((parent (p := p))) i, z), ((prefixOf (P := P) (ha := ha))) i)) hz
  · rintro ⟨i, hi, he, rfl, rfl⟩
    rw [G.cell_parts] at he
    obtain ⟨hp, rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((Match.rowIndex _ _).symm.injective hp)
    exact ⟨row_live i hi, G.row_interval i, G.row_rank i⟩

theorem found (hw : G.Room u) (i : ((P.diagram)).V) (hi : 0 < ((P.diagram)).arity i) :
    Sheet.find D (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) i) u (G.interval (G.col i)) (G.rank u i) = some (((row (P := P) (ha := ha))) i) := by
  have ht := G.eligible (((parent (p := p))) i) (((prefixOf (P := P) (ha := ha))) i) (G.interval (G.col i)) (G.rank u i)
  have ex : ∃ j, Sheet.eligible D (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) i) u (G.interval (G.col i)) (G.rank u i) j :=
    ⟨((row (P := P) (ha := ha))) i, (ht _).mpr ⟨i, hi, rfl, rfl, rfl⟩⟩
  rw [Sheet.find, dite_eq_left ex]
  obtain ⟨v, hv, he, hr, hl⟩ := (ht _).mp ex.choose_spec
  have hh := G.unique_rank hw v i hv hi (G.cellAddr.injective he) hr
  subst v
  exact congrArg some hl.symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

def bit {F : Type} (S : Scheme F) (s : S.format.obj) (t : S.Pin s → Bool) (p : S.Span) (i : ℕ) :=
  if h : i < S.width s p then t ⟨p, ⟨i, h⟩⟩ else false

theorem bit_at {F : Type} (S : Scheme F) (s : S.format.obj) (t : S.Pin s → Bool) (p : S.Pin s) :
    bit S s t p.1 p.2.val = t p := by rw [bit, dite_eq_left p.2.isLt]

private def value {d k e : ℕ} (A : Assembly.Pattern F d k e) (j : B k) (w : B e → ℕ → Bool) :=
  A.value j (fun s l => w s l.val)

omit [Field F] in
private theorem table_bit {S : Scheme F} (r : S.format.obj) (t : S.Pin r → Bool) (v : S.Vtx) :
    S.table r v (t ∘ S.port r v) = value (S.pattern r v) v.2.2 (fun s => bit S r t (v, s)) := by
  apply congrArg ((S.pattern r v).value v.2.2)
  funext j i
  exact (bit_at S r t ⟨(v, j), i⟩).symm

abbrev atRow (v : ((scheme S m d a k u)).Vtx) := rowAt w (v.1, v.2.1)
def bitsAt (v : ((scheme S m d a k u)).Vtx) (t : ((scheme S m d a k u)).Pin (encode S w) → Bool) (b : Bool) (i : B u) (s : B S.e) :=
  bit ((scheme S m d a k u)) (encode S w) t (v, Parcel.index _ _ (b, i, s))

theorem table_factor (v : ((scheme S m d a k u)).Vtx) (t : ((scheme S m d a k u)).Pin (encode S w) → Bool) :
    ((scheme S m d a k u)).table (encode S w) v (t ∘ ((scheme S m d a k u)).port (encode S w) v) =
      ∏ i, factor S (atRow (w := w) v) v.2.2 (bitsAt v t) i := by
  rw [table_bit, pattern_encode]
  let R := atRow (w := w) v
  let f := fun s (i : Fin (size S R v.2.2 s)) => bit ((scheme S m d a k u)) (encode S w) t (v, s) i.val
  change (∏ i, factor S R v.2.2 (read S R v.2.2 f) i) = _
  have h : read S R v.2.2 f = bitsAt v t := by
    funext b i s j
    let q := Parcel.index _ _ (b, i, s)
    have he : ((scheme S m d a k u)).width (encode S w) (v, q) = size S R v.2.2 q := by rw [Scheme.width, pattern_encode]; rfl
    change (if h : j < size S R v.2.2 q then f q ⟨j, h⟩ else false) = bit ((scheme S m d a k u)) (encode S w) t (v, q) j
    split
    · rfl
    · rename_i hh
      unfold bit
      rw [dite_eq_right (fun hj => hh (hj.trans_eq he))]
  rw [h]

variable (t : (scheme S m d a k u).Pin (encode S w) → Bool)

theorem real_at (q : ((P.diagram)).End) :
    bitsAt (A.place none (((P.diagram)).station q)) t false (A.rank (((P.diagram)).station q)) (stub p q) (p.toSeating.ends q).2.val =
      t (A.route (real (P.diagram) q)) := by
  have h := bit_at ((scheme S m d a k u)) (encode S w) t (A.route (real (P.diagram) q))
  rw [offset, axis_real, real_span] at h
  exact h

theorem copy_at (q : slots x ⊕ slots y) (b : Bool) :
    bitsAt (A.place (some false) (portEnd (P.diagram) q)) t b (A.rank (portEnd (P.diagram) q))
       (stub p (boundaryEnd (P.diagram) q)) (p.toSeating.ends (boundaryEnd (P.diagram) q)).2.val =
      t (A.route (copy (P.diagram) b q)) := by
  have h := bit_at ((scheme S m d a k u)) (encode S w) t (A.route (copy (P.diagram) b q))
  rw [offset, axis_copy, copy_span] at h
  exact h

def contribution (i : ((Cells.before P)).V) := ((Cells.before P)).weight i (t ∘ A.route ∘ .inl) (t ∘ A.route ∘ .inr)

theorem row_value (i : ((P.diagram)).V) (hi : 0 < ((P.diagram)).arity i) :
    factor S (A.row i) (A.mobile i) (bitsAt (A.place none i) t) (A.rank i) =
      A.contribution t (.inl i) := by
  have hn : slot S (A.row i) (A.rank i) = A.mobile i := A.slot_eq i hi
  rw [factor, hn, ite_eq_right (A.mobile_ne i), ite_eq_right (A.mobile_ne i), ite_eq_left rfl]
  change value (label S (A.row i) (A.rank i)) 0 (bitsAt (A.place none i) t false (A.rank i)) =
    ((Cells.before P)).weight (.inl i) ((t ∘ A.route) ∘ .inl) ((t ∘ A.route) ∘ .inr)
  rw [A.pattern_eq _ hi, ← A.first i, factor_real]
  let w' := t ∘ A.route ∘ real (P.diagram) ∘ p.toSeating.ends.symm
  have eq : w' ∘ p.toSeating.ends = t ∘ A.route ∘ real (P.diagram) :=
    funext fun j => congrArg (t ∘ A.route ∘ real (P.diagram)) (p.toSeating.ends.symm_apply_apply j)
  have he := p.weight_at w' i
  rw [← Function.comp_assoc w', ← Function.comp_assoc w', eq] at he
  refine Eq.trans ?_ he
  apply congrArg ((S.pattern r (p.vertex i)).value (p.vertex i).2.2)
  funext s l
  let q := p.toSeating.ends.symm ⟨(p.vertex i, s), l⟩
  have hp : p.toSeating.ends q = ⟨(p.vertex i, s), l⟩ := p.toSeating.ends.apply_symm_apply _
  have hs : ((P.diagram)).station q = i := p.vertex.injective ((p.end_station q).symm.trans
    (congrArg (fun z : S.Pin r => z.1.1) hp))
  have h := A.real_at t q
  rw [hs, stub, hp] at h
  exact h

def equal (i : slots x ⊕ slots y) : Prop := t (A.route (copy (P.diagram) false i)) = t (A.route (copy (P.diagram) true i))

theorem copy_value (q : slots x ⊕ slots y) :
    A.contribution t (.inr q) = if A.equal t q then 1 else 0 := by
  have he := factor_copy (P.diagram) q (t ∘ A.route)
  change A.contribution t (.inr q) = _ at he
  rw [he]
  by_cases h : A.equal t q
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans (ite_eq_right h).symm

theorem check_value (i : ((P.diagram)).V) (hi : 0 < ((P.diagram)).arity i) :
    factor S (A.row i) 0 (bitsAt (A.place (some false) i) t) (A.rank i) =
      if ∀ q, portEnd (P.diagram) q = i → A.equal t q then 1 else 0 := by
  let w' := bitsAt (A.place (some false) i) t
  have h : (∀ s, Parcel.exposed S (A.row i) (A.rank i) s →
      ∀ l : Fin ((label S (A.row i) (A.rank i)).width 0 s), w' false (A.rank i) s l = w' true (A.rank i) s l) ↔
      ∀ q, portEnd (P.diagram) q = i → A.equal t q := by
    have read' (q : slots x ⊕ slots y) (hq : portEnd (P.diagram) q = i) (b : Bool) :
        w' b (A.rank i) (stub p (boundaryEnd (P.diagram) q)) (p.toSeating.ends (boundaryEnd (P.diagram) q)).2.val =
          t (A.route (copy (P.diagram) b q)) := by
      unfold w'
      rw [← hq]
      exact A.copy_at t q b
    constructor
    · intro hc q hq
      let s := stub p (boundaryEnd (P.diagram) q)
      have hs : (p.toSeating.ends (boundaryEnd (P.diagram) q)).1 = (p.vertex i, s) := by
        rw [old, station_boundary, hq]
      have hn : Parcel.exposed S (A.row i) (A.rank i) s := (A.raw_exposed hi s).mpr (by
        rw [← hs]; exact (p.no_peer _).mpr ⟨q, rfl⟩)
      let j := (p.toSeating.ends (boundaryEnd (P.diagram) q)).2.cast
        ((congrArg (S.width r) hs).trans (A.raw_length hi s).symm)
      exact (read' q hq false).symm.trans ((hc s hn j).trans (read' q hq true))
    · intro hc s hs j
      let z : S.Pin r := ⟨(p.vertex i, s), j.cast (A.raw_length hi s)⟩
      obtain ⟨q, hq⟩ := (p.no_peer (p.toSeating.ends.symm z)).mp (by
        rw [Equiv.apply_symm_apply]; exact (A.raw_exposed hi s).mp hs)
      have he := p.toSeating.ends.eq_symm_apply.mp hq
      have hiq : portEnd (P.diagram) q = i := by
        apply p.vertex.injective
        rw [← station_boundary, ← p.end_station, he]
      have eq := (read' q hiq false).trans ((hc q hiq).trans (read' q hiq true).symm)
      rw [stub, he] at eq
      exact eq
  have hn : slot S (A.row i) (A.rank i) ≠ 0 := (A.slot_eq i hi).trans_ne (A.mobile_ne i)
  unfold factor
  simp only [ite_eq_right hn, ite_true]
  exact if_congr h rfl rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

open Finset

variable (t : (scheme S m d a k u).Pin (encode S w) → Bool)
  (hn : ∀ v, P.diagram.arity v = 0 → ∀ z, Transcript.sample (P.diagram.table v) z = 1)

private theorem copy_prod (i : ((P.diagram)).V) :
    (∏ q : {q // portEnd (P.diagram) q = i}, A.contribution t (.inr q.val)) =
      if ∀ q, portEnd (P.diagram) q = i → A.equal t q then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one fun q _ => (A.copy_value t _).trans (ite_eq_left (h _ q.2))
  · rename_i h
    push Not at h
    obtain ⟨q, hq, he⟩ := h
    refine prod_eq_zero (mem_univ (⟨q, hq⟩ : {q // portEnd (P.diagram) q = i})) ?_
    exact (A.copy_value t q).trans (ite_eq_right he)

abbrev position (q : ((Cells.before P)).V) := A.seat (C.seat bin q)

theorem pos_real (i : ((P.diagram)).V) : A.position (.inl i) = A.place none i := rfl
theorem pos_copy (q : slots x ⊕ slots y) : A.position (.inr q) = A.place (some false) (portEnd (P.diagram) q) :=
  congrArg (fun k => ((A.address (portEnd (P.diagram) q)).1, (A.address (portEnd (P.diagram) q)).2, k)) A.zero

def piece (v : ((scheme S m d a k u)).Vtx) (q : ((Cells.before P)).V) : F := if A.position q = v then A.contribution t q else 1
def block (v : ((scheme S m d a k u)).Vtx) (i : ((P.diagram)).V) : F :=
  A.piece t v (.inl i) * ∏ q : {q // portEnd (P.diagram) q = i}, A.piece t v (.inr q.val)

private theorem pieces (v : ((scheme S m d a k u)).Vtx) :
    (∏ i, A.block t v i) = ∏ q, A.piece t v q := by
  unfold block
  rw [prod_mul_distrib, Fintype.prod_fiberwise (portEnd (P.diagram)) (fun q => A.piece t v (.inr q))]
  exact (Fintype.prod_sum_type (A.piece t v)).symm

private theorem block_eq (v : ((scheme S m d a k u)).Vtx) (i : ((P.diagram)).V) : A.block t v i =
    (if A.place none i = v then A.contribution t (.inl i) else 1) *
    (if A.place (some false) i = v then if ∀ q, portEnd (P.diagram) q = i → A.equal t q then 1 else 0 else 1) := by
  unfold block piece
  rw [pos_real]
  congr 1
  have he (q : {q // portEnd (P.diagram) q = i}) : A.position (.inr q.val) = A.place (some false) i := by
    rw [pos_copy, q.property]
  simp only [he, prod_ite_irrel, prod_const_one, A.copy_prod]

include hn in
theorem neutral {q : ((Cells.before P)).V} (h : ((Cells.before P)).arity q = 0) : A.contribution t q = 1 := by
  rcases q with i|q
  · unfold contribution
    rw [← Function.comp_assoc t, ← Function.comp_assoc t, factor_real]
    exact hn i h (fun u => t (A.route (real (P.diagram) (((P.diagram)).portEquiv ⟨i, u⟩))))
  · exact ((by decide : 2 ≠ 0) h).elim

private theorem eq_place {v : ((scheme S m d a k u)).Vtx} {i : ((P.diagram)).V} {b : Option Bool}
    (ha : A.address i = (v.1, v.2.1)) : A.place b i = v ↔ A.idSlot b i = v.2.2 :=
  ⟨fun h => congrArg (fun q : ((scheme S m d a k u)).Vtx => q.2.2) h, fun h =>
    Prod.ext (Prod.mk.inj ha).1 (Prod.ext (Prod.mk.inj ha).2 h)⟩

include hn in
private theorem active {v : ((scheme S m d a k u)).Vtx} {i : ((P.diagram)).V} (hi : A.block t v i ≠ 1) :
    0 < ((P.diagram)).arity i ∧ A.address i = (v.1, v.2.1) := by
  constructor
  · by_contra! h
    have hz : ((P.diagram)).arity i = 0 := Nat.eq_zero_of_le_zero h
    have he : ∀ q, portEnd (P.diagram) q = i → A.equal t q := by
      intro q hq
      have hpos := live p (boundaryEnd (P.diagram) q)
      rw [station_boundary, hq, hz] at hpos
      exact (lt_irrefl _ hpos).elim
    rw [A.block_eq, A.neutral t hn (q := .inl i) hz, ite_eq_left he, ite_self, ite_self, one_mul] at hi
    exact hi rfl
  · by_contra h
    have hv b : A.place b i ≠ v := fun e => h (congrArg (fun q : ((scheme S m d a k u)).Vtx => (q.1, q.2.1)) e)
    exact hi (by rw [A.block_eq, ite_eq_right (hv _), ite_eq_right (hv _), one_mul])

private theorem block_factor {v : ((scheme S m d a k u)).Vtx} {i : ((P.diagram)).V} (hi : 0 < ((P.diagram)).arity i)
    (ha : A.address i = (v.1, v.2.1)) :
    A.block t v i = factor S (atRow (w := w) v) v.2.2 (bitsAt v t) (A.rank i) := by
  rw [block_eq]
  have h : A.place none i ≠ A.place (some false) i := fun h =>
    A.mobile_ne i (congrArg (fun v : ((scheme S m d a k u)).Vtx => v.2.2) h)
  by_cases hf : A.place (some false) i = v
  · subst v
    rw [ite_eq_right h, ite_eq_left rfl, one_mul]
    exact (A.check_value t i hi).symm
  rw [ite_eq_right hf, mul_one]
  by_cases he : A.place none i = v
  · subst v
    rw [ite_eq_left rfl]
    exact (A.row_value t i hi).symm
  rw [ite_eq_right he]
  have h₁ : v.2.2 ≠ 0 := fun e => hf ((A.eq_place ha).mpr e.symm)
  have h₂ : v.2.2 ≠ A.mobile i := fun e => he ((A.eq_place ha).mpr e.symm)
  have h₃ : slot S (atRow (w := w) v) (A.rank i) = A.mobile i := by
    unfold atRow
    rw [← ha]
    exact A.slot_eq i hi
  simp only [factor, h₃, ite_eq_right (A.mobile_ne i), ite_eq_right h₁, ite_eq_right h₂]

include hn in
theorem product (v : ((scheme S m d a k u)).Vtx) : ((scheme S m d a k u)).table (encode S w) v (t ∘ ((scheme S m d a k u)).port (encode S w) v) = ∏ q, A.piece t v q := by
  rw [table_factor, ← pieces]
  symm
  refine prod_bij_ne_one (fun i _ _ => A.rank i) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro i _ hi j _ hj he
    obtain ⟨h₁, h₂⟩ := A.active t hn hi
    obtain ⟨k₁, k₂⟩ := A.active t hn hj
    exact A.one i j h₁ k₁ (A.cell.injective (h₂.trans k₂.symm)) he
  · intro j _ hj
    have h : slot S (atRow (w := w) v) j ≠ 0 := fun h => hj (ite_eq_left h)
    obtain ⟨i, hi, hv, rfl⟩ := A.appears _ _ h
    exact ⟨i, mem_univ _, (A.block_factor t hi hv).trans_ne hj, rfl⟩
  · intro i _ hi
    obtain ⟨h₁, h₂⟩ := A.active t hn hi
    exact A.block_factor t h₁ h₂

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

open Finset

variable (sep : (Cells.before P).Separated (C.seat bin))
  (hn : ∀ v, P.diagram.arity v = 0 → ∀ z, Transcript.sample (P.diagram.table v) z = 1)

include hn in
private theorem occupied (v : (C.stations bin).V) (t : ((scheme S m d a k u)).Pin (encode S w) → Bool) :
    ((scheme S m d a k u)).table (encode S w) (A.vertex v) (t ∘ ((scheme S m d a k u)).port (encode S w) (A.vertex v)) =
      (C.stations bin).weight v (t ∘ A.ends sep ∘ .inl) (t ∘ A.ends sep ∘ .inr) := by
  rw [A.product t hn]
  let l : (C.grouped bin).End → Bool := t ∘ A.ends sep
  have he : l ∘ sep.ends = t ∘ A.route := funext fun q => congrArg t (A.ends_at sep q)
  have h := sep.weight v.val l
  simp only [← Function.comp_assoc l, he] at h
  refine Eq.trans ?_ h.symm
  unfold piece
  rw [← prod_filter]
  refine prod_subtype _ (fun q => ?_) (A.contribution t)
  simp only [mem_filter, mem_univ, true_and]
  exact A.seat.injective.eq_iff

include hn sep in
private theorem vacant (v : ((scheme S m d a k u)).Vtx) (hv : v ∉ Set.range A.vertex) (t : ((scheme S m d a k u)).LocalPin (encode S w) v → Bool) :
    ((scheme S m d a k u)).table (encode S w) v t = 1 := by
  let z : ((scheme S m d a k u)).Pin (encode S w) → Bool := fun _ => false
  have ht : t = z ∘ ((scheme S m d a k u)).port (encode S w) v := by
    funext i
    obtain ⟨j, hj⟩ := (A.ends sep).surjective (((scheme S m d a k u)).port (encode S w) v i)
    exact (hv ⟨_, (A.station sep j).symm.trans (congrArg (fun q : ((scheme S m d a k u)).Pin (encode S w) => q.1.1) hj)⟩).elim
  rw [ht, A.product z hn]
  refine prod_eq_one fun q _ => ?_
  unfold piece
  split
  · rename_i he
    apply A.neutral z hn
    apply sep.zero
    by_contra! hc
    exact hv ⟨⟨_, Nat.pos_of_ne_zero hc⟩, he⟩
  · rfl

def seating : Sphere.Print.Seating ((scheme S m d a k u)) (encode S w) (C.stations bin) where
  vertex := A.vertex
  ends := A.ends sep
  station := A.station sep
  value t v := A.occupied sep hn v t
  empty v hv t := A.vacant sep hn v hv t

variable (hd : p.Directed)

private theorem at_ends (q : ((Cells.before P)).End) :
    (A.seating sep hn).seat.ends (sep.ends q) = A.route q := by
  rw [Sphere.Print.Seating.ends_eq]
  exact A.ends_at sep q

def present : ((scheme S m d a k u)).Presentation (encode S w) (C.stations bin) where
  toSeating := (A.seating sep hn).seat
  proper := A.proper hd
  input i := by
    change ((scheme S m d a k u)).peer (encode S w) ((A.seating sep hn).seat.ends (sep.ends (boundaryEnd (Cells.before P) (.inl i)))).1 = none
    rw [at_ends]
    exact A.outside (.inl i)
  output i := by
    change ((scheme S m d a k u)).peer (encode S w) ((A.seating sep hn).seat.ends (sep.ends (boundaryEnd (Cells.before P) (.inr i)))).1 = none
    rw [at_ends]
    exact A.outside (.inr i)
  internal i := by
    obtain ⟨e, rfl⟩ := sep.edges.surjective i
    change ((scheme S m d a k u)).Joins (encode S w) ((A.seating sep hn).seat.ends (sep.ends (.inl (.inr e))))
      ((A.seating sep hn).seat.ends (sep.ends (.inr (.inr e))))
    rw [at_ends, at_ends]
    exact ⟨(A.internal e).1.1, (A.internal e).2.2.2⟩

theorem directed : (A.present sep hn hd).Directed := by
  intro i
  obtain ⟨q, rfl⟩ := sep.ends.surjective i
  rw [show (A.present sep hn hd).toSeating.ends (sep.ends q) = A.route q from A.at_ends sep hn q, A.direction hd]
  cases q <;> rfl

variable (R : ℕ)
def padded := (A.present sep hn hd).pad (A.directed sep hn hd) A.resolved R (C.loopless bin)

theorem padded_directed : (A.padded sep hn hd R).Directed :=
  (A.present sep hn hd).pad_directed (A.directed sep hn hd) A.resolved R (C.loopless bin)

theorem padded_end (i : slots x ⊕ slots y) :
    (A.padded sep hn hd R).toSeating.ends (boundaryEnd _ i) = ((scheme S m d a k u)).liftPad (encode S w) R false (A.route (copy (P.diagram) false i)) := by
  have he : boundaryEnd ((C.stations bin).pad R) i = (C.stations bin).insertEnds R (sep.ends (copy (P.diagram) false i)) := by
    cases i <;> rfl
  rw [he, padded, Scheme.Presentation.pad_ends, Scheme.Presentation.pad_old]
  exact congrArg _ (A.at_ends sep hn (copy (P.diagram) false i))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
open Coloring Packing Rounds Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  {g H T a u : ℕ} {L θ : ℝ} {ha : a < D.scheme.h} (G : p.Plan ha g H T)

theorem childPresent (p : D.Presents r P) (ha : a < D.scheme.h) :
    Child.Presents P.adj p.host (D.childInput a ha r) := by
  have h : Group.Presents (D.groups a ha.le r) p.host P.adj P.adj (P.groupLoad a ha.le) D.load :=
    ⟨p.live, p.closed, p.edge, p.core, p.group_load ha⟩
  exact Child.presents h false

theorem reach (hg : 0 < g) {v w : Site P.V (D.scheme.h - a)} (hw : w ∈ near P.adj g v) :
    (D.binNav a ha g r) ((Child.host p.host (D.scheme.h - a)) v) (Child.index (D.binNav a ha g r) ((Child.host p.host (D.scheme.h - a)) v) ((Child.host p.host (D.scheme.h - a)) w)) = (Child.host p.host (D.scheme.h - a)) w :=
  (childPresent p ha).nav hg v w ((mem_cube ..).mpr ⟨v, near_self .., v, near_self .., hw⟩)

variable (hH : 0 < H)

abbrev addr (v : ((P.diagram)).V) := G.cellAddr (G.col v)

abbrev rewriteTarget (v : ((P.diagram)).V) : B D.scheme.e → (Parcel.destination (D.childD a g) (Sheet.slots H) u).obj :=
  Sheet.target D (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) v) H T hH u _ (fun s => (D.sheet a ha g H T r) (D.nav r (((parent (p := p))) v) s) (((prefixOf (P := P) (ha := ha))) v))
    (fun l s l' => Child.index (D.binNav a ha g r) ((Equiv.symm (Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1))) (((parent (p := p))) v, l)) ((Equiv.symm (Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1))) (D.nav r (((parent (p := p))) v) s, l'))) (((row (P := P) (ha := ha))) v)

theorem entry (hroom : G.Room u) (i : ((P.diagram)).V) (hi : 0 < ((P.diagram)).arity i) :
    Parcel.rowAt (D.childFrame a ha g H T r hH u) (G.addr i) (G.rank u i) =
      (Sheet.number H (some (Sheet.bins D (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) i) H T hH (((row (P := P) (ha := ha))) i))),
        (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) i (((row (P := P) (ha := ha))) i)).1, rewriteTarget (p := p) (ha := ha) (g := g) (T := T) hH i) := by
  simp only [addr, cell_parts, Parcel.rowAt, childFrame, Equiv.apply_symm_apply, Sheet.record]
  rw [G.found hroom i hi]

theorem appears (v : B (D.childM a) × B a) (b : B u)
    (hb : Parcel.slot D.scheme (Parcel.rowAt (D.childFrame a ha g H T r hH u) v) b ≠ 0) :
    ∃ i, 0 < ((P.diagram)).arity i ∧ G.addr i = v ∧ G.rank u i = b := by
  obtain ⟨v, l⟩ := v
  obtain ⟨⟨v, z⟩, rfl⟩ := ((Equiv.symm (Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1)))).surjective v
  simp only [Parcel.slot, Parcel.rowAt, childFrame, Equiv.apply_symm_apply, Sheet.record] at hb
  cases h : Sheet.find D ((D.sheet a ha g H T r) v l) u z b with
  | none => rw [h] at hb; exact (hb rfl).elim
  | some j =>
    obtain ⟨i, hi, he, hr, _⟩ := (G.eligible v l z b j).mp (Sheet.find_spec _ _ _ _ _ _ h)
    exact ⟨i, hi, he, hr⟩

variable {i j : P.diagram.V} {s t : B D.scheme.e}

theorem adjacency (hp : 0 < D.scheme.width r.1 (p.pres.vertex i, s))
    (he : D.scheme.peer r.1 (p.pres.vertex i, s) = some (p.pres.vertex j, t)) :
    (∃ e, ((P.diagram)).source e = i ∧ ((P.diagram)).target e = j) ∨ (∃ e, ((P.diagram)).source e = j ∧ ((P.diagram)).target e = i) := by
  obtain ⟨e, b, hb⟩ := p.pres.linked (q := ⟨(p.pres.vertex i, s), ⟨0, hp⟩⟩) (by simp [he])
  have h : (p.pres.tip e b).1 = (p.pres.vertex i, s) := congrArg Sigma.fst hb
  have h' : (p.pres.tip e (!b)).1 = (p.pres.vertex j, t) :=
    Option.some.inj ((p.pres.link_tip e b).1.symm.trans (h ▸ he))
  have h₁ := p.pres.vertex.injective ((p.pres.at_tip e b).symm.trans (congrArg Prod.fst h))
  have h₂ := p.pres.vertex.injective ((p.pres.at_tip e (!b)).symm.trans (congrArg Prod.fst h'))
  cases b
  · exact .inl ⟨e, h₁, h₂⟩
  · exact .inr ⟨e, h₂, h₁⟩

private theorem old_target (he : D.scheme.peer r.1 (p.pres.vertex i, s) = some (p.pres.vertex j, t)) :
    ∃ b, (D.scheme.decode (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) i (((row (P := P) (ha := ha))) i)).1).peer 0 s = some (b, 0, t) ∧
      D.nav r (((parent (p := p))) i) b = ((parent (p := p))) j ∧ ((prefixOf (P := P) (ha := ha))) i = ((prefixOf (P := P) (ha := ha))) j ∧ ((row (P := P) (ha := ha))) i = ((row (P := P) (ha := ha))) j := by
  rw [p.vertex i, p.vertex j] at he
  obtain ⟨⟨b, c, l⟩, h₁, h₂⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨hv, hl⟩ := Prod.mk.inj h₂
  have hc := (Prod.mk.inj (Prod.mk.inj hv).2).2
  have hp := (cellIndex D.scheme.h).injective ((Prod.mk.inj (Prod.mk.inj hv).2).1)
  change c = 0 at hc
  change l = t at hl
  subst c; subst l
  refine ⟨b, ?_, (Prod.mk.inj hv).1, congrArg (fun j => cellIndex _ (ancestor ha.le j)) hp,
    congrArg (fun j => cellIndex _ (suffix a j)) hp⟩
  rw [row_label, p.vertex i]
  exact h₁

variable (hg : 0 < g) (hT : 0 < T) (ok : P.Ready g H T L θ)
  (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))

theorem target_eq (he : D.scheme.peer r.1 (p.pres.vertex i, s) = some (p.pres.vertex j, t)) :
    rewriteTarget (p := p) (ha := ha) (g := g) (T := T) hH i s =
      (Child.index (D.binNav a ha g r) (G.addr i).1 (G.addr j).1, Sheet.number H (some ((G.bin hg hH hT ok hs) j)), G.rank u j) := by
  obtain ⟨b, h₁, h₂, h₃, h₄⟩ := old_target (ha := ha) (g := g) (H := H) (T := T) he
  unfold rewriteTarget Sheet.target
  rw [h₁]
  dsimp only
  rw [G.row_interval i, h₂, h₃, h₄]
  change (Child.index (D.binNav a ha g r) (G.addr i).1 ((Equiv.symm (Match.rowIndex D.scheme.m ((D.scheme.h - a) + 1))) (((parent (p := p))) j, (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) j (((row (P := P) (ha := ha))) j)).2.2)),
    Sheet.number H (some (Sheet.bins D (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) j) H T hH (((row (P := P) (ha := ha))) j))), Sheet.rank D (((sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))) j) u (((row (P := P) (ha := ha))) j)) = _
  rw [G.row_interval j, G.row_rank j, G.row_bin hg hH hT ok hs j]
  rfl

def manifest (hroom : G.Room u) : Parcel.Manifest ((G.cells hg hH hT ok hs)) p.pres (G.bin hg hH hT ok hs) (D.childFrame a ha g H T r hH u) where
  cell := G.cellAddr
  number := Sheet.number H
  zero := Sheet.number_none H
  rank := G.rank u
  one := G.unique_rank hroom
  first i := by rw [p.vertex]
  slot_eq i hi := by
    change (Parcel.rowAt (D.childFrame a ha g H T r hH u) (G.addr i) (G.rank u i)).1 = _
    rw [G.entry hH hroom i hi, G.row_bin hg hH hT ok hs]
  pattern_eq i hi := by
    change D.scheme.decode (Parcel.rowAt (D.childFrame a ha g H T r hH u) (G.addr i) (G.rank u i)).2.1 = _
    rw [G.entry hH hroom i hi]
    exact row_label (g := g) (H := H) (T := T) i
  appears := G.appears hH
  index := Child.index (D.binNav a ha g r)
  stay i := by
    have h : (D.binNav a ha g r) i 0 = i := Neighborhood.origin
    simp only [Child.index, Child.select, h, decide_true, ite_true]
  self _ := Neighborhood.origin
  peer i s j t hp he := by
    change (Parcel.rowAt (D.childFrame a ha g H T r hH u) (G.addr i) (G.rank u i)).2.2 s = _ ∧ _
    rw [G.entry hH hroom i (Parcel.Manifest.positive hp)]
    refine ⟨G.target_eq hH hg hT ok hs he, ?_⟩
    have hloc : (((G.cells hg hH hT ok hs)).site (((G.cells hg hH hT ok hs)).cell j)).1 ∈ near P.adj g (((G.cells hg hH hT ok hs)).site (((G.cells hg hH hT ok hs)).cell i)).1 ∧
        (((G.cells hg hH hT ok hs)).site (((G.cells hg hH hT ok hs)).cell i)).2 = (((G.cells hg hH hT ok hs)).site (((G.cells hg hH hT ok hs)).cell j)).2 := by
      rcases adjacency hp he with ⟨e, rfl, rfl⟩|⟨e, rfl, rfl⟩
      · exact ⟨(((G.cells hg hH hT ok hs)).edge e).2, (((G.cells hg hH hT ok hs)).edge e).1.symm⟩
      · exact ⟨((G.cells hg hH hT ok hs)).sym _ _ (((G.cells hg hH hT ok hs)).edge e).2, (((G.cells hg hH hT ok hs)).edge e).1⟩
    exact ⟨reach (p := p) (ha := ha) hg hloc.1, congrArg (cellIndex a) hloc.2⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Border

variable {F T : Type} [Field F] [Fintype T] {a b x y : Wire}
  (Z : Border F T x y a b) {G : Diagram F a b}
  {S : Assembly.Scheme F} {r : S.format.obj}

theorem attach_factor (q : S.Presentation r G) (v : Val x) (w : Val y) :
    (Z.attach G).eval v w = Assembly.Fmt.weight S.scalar r * (Z.attach G.sweep).eval v w := by
  rw [Z.eval_attach, Z.eval_attach]
  simp only [q.sweep_eval, Finset.mul_sum, mul_assoc]

end OAI.LinearAlgebra.MatrixExponent.Packing.Border
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing Coloring
open scoped Classical

variable {F T : Type} {D : Template F} (A : Attachment D) (Y : Template F) (k : ℕ)

abbrev Place (Y : Template F) (k : ℕ) := B Y.scheme.m × B Y.scheme.h × B k

abbrev pointer := Format.pair .bit (.pair (.addr D.scheme.h) (.addr A.k))

def tag : Option (B D.scheme.h × B A.k) → A.pointer.obj
  | none => (false, 0, 0)
  | some t => (true, t)

def untag (x : A.pointer.obj) := if x.1 then some x.2 else none

theorem untag_tag (x : Option (B D.scheme.h × B A.k)) : A.untag (A.tag x) = x := by
  cases x <;> rfl

structure Relocation where
  parent : B Y.scheme.m → B D.scheme.m
  prev : B Y.scheme.m → B Y.scheme.h → B k → Option (B D.scheme.h × B A.k)

namespace Relocation
variable {A Y k} (R : A.Relocation Y k)

def flags : (Format.vec Y.scheme.m (.vec Y.scheme.h (.vec k A.pointer))).obj :=
  fun i j l => A.tag (R.prev i j l)

def back (j : Place Y k) : Option A.scheme.Vtx :=
  (R.prev j.1 j.2.1 j.2.2).map (Prod.mk (R.parent j.1))

def kept (r : A.format.obj) (j : Place Y k) :=
  (R.back j).filter (fun u => A.live (r.2 u.1 u.2.1) u.2.2 && decide (u.2.2 ≠ 0))

variable [Field F] [Fintype T] {x y a b : Wire} {u v : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y}
  {r : A.format.obj} {s : Y.format.obj}
  (q : A.Encloses r G Z) (p : Y.Encodes s H) (slot : T → B k)

structure Moves : Prop where
  positive : ∀ t, slot t ≠ 0
  iff : ∀ j t, R.back j = some (q.pres.vertex (.inr t)) ↔
    j = (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t)

theorem active (j : Place Y k) (w : A.scheme.Vtx) (h : R.kept r j = some w) :
    ∃ t, w = q.pres.vertex (.inr t) := by
  simp only [kept, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨t|t, ht⟩ := (q.occupied w).mp h.2.1
  · exact (h.2.2 (by rw [← ht, q.internal])).elim
  · exact ⟨t, ht.symm⟩

theorem kept_iff (h : R.Moves q p slot) (j : Place Y k) (t : T) :
    R.kept r j = some (q.pres.vertex (.inr t)) ↔
      j = (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t) := by
  have he := (q.occupied _).mpr ⟨.inr t, rfl⟩
  have hn : (q.pres.vertex (.inr t)).2.2 ≠ 0 := by rw [q.frozen]; exact q.positive t
  simp only [kept, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq, he, true_and, h.iff]
  exact and_iff_left hn

end Relocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment

open Coloring Packing Finset
open scoped Classical

def occupiedSeats {k : ℕ} (live : B k → Bool) : Finset (B k) :=
  univ.filter fun j => j ≠ 0 ∧ live j = true

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D : Template F}
  {A : Attachment D} {r : A.format.obj} {u N : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {Z : Border F T a b x y} {δ : ℝ}

theorem Encloses.slot_count (q : A.Encloses r G Z) (hd : 0 < δ)
    (charge : ∀ t, δ ≤ L.scale * L.charge t)
    (bound : ∀ v i, G.load v i ≤ (N : ℝ) * δ) (v : B D.scheme.m) (i : B D.scheme.h) :
    (occupiedSeats (A.live (r.2 v i))).card ≤ N := by
  let seats := occupiedSeats (A.live (r.2 v i))
  have image (j) (hj : j ∈ seats) :
      ∃ t, q.core.post.host (G.park t).1 = v ∧ q.core.post.block (G.park t).2 = i ∧ q.slot t = j := by
    obtain ⟨hn, hl⟩ := (mem_filter.mp hj).2
    obtain ⟨t | t, ht⟩ := (q.occupied (v, i, j)).mp hl
    · rw [q.internal] at ht
      exact (hn (congrArg (fun p => p.2.2) ht).symm).elim
    · rw [q.frozen] at ht
      exact ⟨t, (Prod.mk.inj ht).1, Prod.mk.inj (Prod.mk.inj ht).2⟩
  change seats.card ≤ N
  by_cases he : seats.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨j, hj⟩ := he
  obtain ⟨t, ht, ht', _⟩ := image j hj
  let p := G.park t
  let s := univ.filter fun y => G.park y = p
  have hsub : seats ⊆ s.image q.slot := by
    intro k hk
    obtain ⟨y, hy, hy', hslot⟩ := image k hk
    have hp : G.park y = p := Prod.ext (q.core.post.host.injective (hy.trans ht.symm))
      (q.core.post.block.injective (hy'.trans ht'.symm))
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hp⟩, hslot⟩
  refine ((card_le_card hsub).trans card_image_le).trans ?_
  have hcost : (s.card : ℝ) * δ ≤ (N : ℝ) * δ := calc
    _ = ∑ _ ∈ s, δ := by simp
    _ ≤ ∑ y ∈ s, L.scale * L.charge y := sum_le_sum fun y _ => charge y
    _ = L.scale * push G.park L.charge p := by
      rw [← mul_sum, push]
      simp only [s, sum_filter]
      congr 1
      apply sum_congr rfl
      intro i _
      split <;> rfl
    _ ≤ G.load p.1 p.2 := by
      unfold HostNet.load
      have := G.rate_nonneg
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := bound _ _
  exact_mod_cast le_of_mul_le_mul_right hcost hd

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment

open Coloring Packing

variable {F T : Type} {D : Template F} (A : Attachment D) (n : ℕ) (read : B n → B A.ℓ)

abbrev recode : Attachment D where
  k := A.k
  e := A.e
  ℓ := n
  decode := A.decode ∘ read
  live := A.live ∘ read
  charge := A.charge ∘ read
  coreSpan := A.coreSpan

variable [Field F] [Fintype T] {x y a b : Wire} {u : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {Z : Border F T a b x y} {A n read}
  {core : D.format.obj} {old : A.label.obj} {fresh : (A.recode n read).label.obj}

def Encloses.recode (q : A.Encloses (core, old) G Z) (h : old = fun i j => read (fresh i j)) :
    (A.recode n read).Encloses (core, fresh) G Z := by
  subst old
  exact {
    full := q.full
    tether := q.tether
    core := q.core
    pres := {
      vertex := q.pres.vertex
      pin := q.pres.pin
      cover := q.pres.cover
      sample := q.pres.sample
      vacant := q.pres.vacant
      proper := q.pres.proper
      internal := q.pres.internal
      input := q.pres.input
      output := q.pres.output }
    directed := q.directed
    occupied := q.occupied
    slot := q.slot
    positive := q.positive
    internal := q.internal
    frozen := q.frozen
    charge := q.charge
    ordered := q.ordered }

variable (q : A.Encloses (core, old) G Z) (h : old = fun i j => read (fresh i j))

@[simp] theorem Encloses.recode_core : (q.recode h).core = q.core := by subst old; rfl
@[simp] theorem Encloses.recode_slot : (q.recode h).slot = q.slot := by subst old; rfl
@[simp] theorem Encloses.recode_vertex : (q.recode h).pres.vertex = q.pres.vertex := by subst old; rfl

variable {width height : ℕ}

omit [Field F] in
include h in
theorem recode_fits (fit : A.scheme.Fits (A.rows (core, old)) width height) :
    (A.recode n read).scheme.Fits ((A.recode n read).rows (core, fresh)) width height := by
  subst old
  exact fit

theorem Encloses.recode_store (fit : A.scheme.Fits (A.rows (core, old)) width height)
    (i : Val a) (j : Val b) :
    (A.recode n read).scheme.store _ (recode_fits h fit) ((q.recode h).pres.exterior i j) =
      A.scheme.store _ fit (q.pres.exterior i j) := by
  subst old
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open scoped Classical

structure Station (F : Type) (e : ℕ) where
  width : B e → ℕ
  value : ((Σ j, Fin (width j)) → Bool) → F

namespace Station
variable {F : Type} {d k e f : ℕ}

def ofPattern (p : Assembly.Pattern F d k e) (t : B k) : Station F e :=
  ⟨p.width t, fun x => p.value t (fun s i => x ⟨s, i⟩)⟩

def blank [One F] : Station F e := ⟨fun _ => 0, fun _ => 1⟩

abbrev Pins (s : Station F e) := Σ j, Fin (s.width j)

variable (s : Station F e) (index : B e ↪ B f)

private def size := Function.extend index s.width (fun _ => 0)

private theorem size_at (i : B e) : s.size index (index i) = s.width i :=
  index.injective.extend_apply _ _ _

private def embed : s.Pins ≃ (Σ j, Fin (s.size index j)) := by
  let g : s.Pins ↪ (Σ j, Fin (s.size index j)) :=
    Function.Embedding.sigmaMap index (fun i => (finCongr (s.size_at index i).symm).toEmbedding)
  refine Equiv.ofBijective g ⟨g.injective, ?_⟩
  rintro ⟨j, i⟩
  by_cases h : j ∈ Set.range index
  · obtain ⟨t, rfl⟩ := h
    exact ⟨⟨t, i.cast (s.size_at index t)⟩, rfl⟩
  · have hz : s.size index j = 0 := Function.extend_apply' _ _ _ h
    exact Fin.elim0 (i.cast hz)

def enlarge : Station F f := ⟨s.size index, fun x => s.value (x ∘ s.embed index)⟩

variable {s index} {t : Station F f} (h : t = s.enlarge index)

def ports : s.Pins ≃ t.Pins := h.symm ▸ s.embed index

theorem ports_at (j : s.Pins) :
    (ports h j).1 = index j.1 ∧ (ports h j).2.val = j.2.val := by
  subst t
  exact ⟨rfl, rfl⟩

theorem eval_at (x : t.Pins → Bool) : t.value x = s.value (x ∘ ports h) := by
  subst t
  rfl

include h in
theorem width_at (j : B e) : t.width (index j) = s.width j := by rw [h]; exact s.size_at index j

end Station
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing
open scoped Classical

variable {F : Type} {D : Template F} (A : Attachment D) (Y : Template F) (k : ℕ)

abbrev spanBits := max A.e Y.scheme.e
def inner : B Y.scheme.e ↪ B (A.spanBits Y) := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (le_max_right ..))
def outer : B A.e ↪ B (A.spanBits Y) := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (le_max_left ..))

abbrev member := Format.pair .bit (.pair (.addr A.ℓ) (.addr A.k))
abbrev endpoint := Format.pair (.addr Y.scheme.d) (.pair (.addr k) (.addr (A.spanBits Y)))
abbrev contact := Format.pair .bit (.pair .bit (A.endpoint Y k))
abbrev record := Format.pair (.addr Y.scheme.ℓ) (.vec k (A.member.pair (.vec (A.spanBits Y) (A.contact Y k))))

abbrev Links := Place Y k × B (A.spanBits Y) → Bool × Option (A.endpoint Y k).obj

def point (p : Bool × Option (A.endpoint Y k).obj) : (A.contact Y k).obj :=
  (p.1, p.2.isSome, p.2.getD (0, 0, 0))

variable [Field F]

def station (r : (A.record Y k).obj) (j : B k) : Station F (A.spanBits Y) :=
  let t := (r.2 j).1
  if t.1 then
    if j = 0 then (Station.ofPattern (Y.scheme.decode r.1) 0).enlarge (A.inner Y)
    else (Station.ofPattern (A.decode t.2.1) t.2.2).enlarge (A.outer Y)
  else Station.blank

def pattern (r : (A.record Y k).obj) : Assembly.Pattern F Y.scheme.d k (A.spanBits Y) where
  width j := (A.station Y k r j).width
  direction j l := ((r.2 j).2 l).1
  peer j l :=
    let p := (r.2 j).2 l
    if p.2.1 ∧ 0 < (A.station Y k r j).width l then some p.2.2 else none
  value j x := (A.station Y k r j).value (fun p => x p.1 p.2)

abbrev transport : Attachment Y where
  k := k
  e := A.spanBits Y
  ℓ := (A.record Y k).width
  decode := A.pattern Y k ∘ (A.record Y k).serial.symm
  live i j := (((A.record Y k).serial.symm i).2 j).1.1
  charge i j :=
    let t := (((A.record Y k).serial.symm i).2 j).1
    if j ≠ 0 ∧ t.1 then A.charge t.2.1 t.2.2 else 0
  coreSpan := A.inner Y

namespace Relocation
variable {A Y k} (R : A.Relocation Y k) (r : A.format.obj) (s : Y.format.obj)
    (active : B Y.scheme.m → B Y.scheme.h → Bool) (links : A.Links Y k)

def origin (j : Place Y k) : A.member.obj :=
  if j.2.2 = 0 then (active j.1 j.2.1, 0, 0) else
    (R.kept r j).elim (false, 0, 0) (fun v => (true, r.2 v.1 v.2.1, v.2.2))

def localRecord (i : B Y.scheme.m) (t : B Y.scheme.h) : (A.record Y k).obj :=
  ((s.1 i).2 t, fun j => (R.origin r active (i, t, j), fun l => A.point Y k (links ((i, t, j), l))))

def write : (A.transport Y k).format.obj :=
  (s, fun i t => (A.record Y k).serial (R.localRecord r s active links i t))

theorem shape (j : Place Y k) :
    Station.ofPattern (((A.transport Y k)).scheme.pattern (rows (A.transport Y k) (R.write r s active links)) j) j.2.2 =
      A.station Y k (R.localRecord r s active links j.1 j.2.1) j.2.2 := by
  change Station.ofPattern (A.pattern Y k ((A.record Y k).serial.symm ((A.record Y k).serial _))) _ = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem live_at (j : Place Y k) :
    ((A.transport Y k)).live (((R.write r s active links)).2 j.1 j.2.1) j.2.2 = (R.origin r active j).1 := by
  simp only [transport, write, Equiv.symm_apply_apply]
  rfl

theorem direction_at (j : ((A.transport Y k)).scheme.Span) : ((A.transport Y k)).scheme.direction (rows (A.transport Y k) (R.write r s active links)) j = (links j).1 := by
  simp only [Scheme.direction, Scheme.pattern, scheme, rows, transport, write, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

def resolve (j : Place Y k) (p : (A.endpoint Y k).obj) : ((A.transport Y k)).scheme.Span :=
  ((Y.nav s j.1 p.1, j.2.1, p.2.1), p.2.2)

theorem peer_at (j : ((A.transport Y k)).scheme.Span) : ((A.transport Y k)).scheme.peer (rows (A.transport Y k) (R.write r s active links)) j =
    if 0 < ((A.transport Y k)).scheme.width (rows (A.transport Y k) (R.write r s active links)) j then (links j).2.map (resolve s j.1) else none := by
  simp only [Scheme.peer, Scheme.width, Scheme.pattern, scheme, rows, transport, write, Function.comp_apply, Equiv.symm_apply_apply]
  let u := A.station Y k (R.localRecord r s active links j.1.1 j.1.2.1) j.1.2.2
  change (if (links j).2.isSome ∧ 0 < u.width j.2 then some ((links j).2.getD (0, 0, 0)) else none).map
    (resolve s j.1) = if 0 < u.width j.2 then (links j).2.map (resolve s j.1) else none
  cases (links j).2 <;> by_cases h : 0 < u.width j.2 <;> simp [h]

end Relocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) {k m : ℕ}

def fromCore (j : D.scheme.Span) : A.scheme.Span :=
  ((j.1.1, j.1.2.1, 0), A.coreSpan j.2)

namespace Relocation
variable [Field F] {A} (R : A.Relocation Y k) (r : A.format.obj) (s : Y.format.obj)
    (M : Trail.Move D.scheme Y.scheme m)

def previous (j : (Scheme.Span (scheme (A.transport Y k)))) : Option A.scheme.Span :=
  if j.1.2.2 = 0 then
    Function.extend (A.inner Y) (fun t => (M.previous ((j.1.1, j.1.2.1, 0), t)).map A.fromCore)
      (fun _ => none) j.2
  else Function.extend (A.outer Y) (fun t => (R.kept r j.1).map (fun z => (z, t))) (fun _ => none) j.2

def seek {X : Type} (test : X → Bool) : Option X :=
  if h : ∃ i, test i = true then some h.choose else none

def internal (j : (Scheme.Span (scheme (A.transport Y k)))) : Bool × Option (A.endpoint Y k).obj :=
  let p := Y.scheme.decode ((s.1 j.1.1).2 j.1.2.1)
  Function.extend (A.inner Y) (fun t =>
    (p.direction 0 t, (p.peer 0 t).map (fun x => (x.1, 0, A.inner Y x.2.2)))) (fun _ => (false, none)) j.2

def links : A.Links Y k := fun j =>
  match R.previous r M j with
  | none => internal s j
  | some w => (A.scheme.direction (A.rows r) w, (A.scheme.peer (A.rows r) w).bind fun v =>
      seek (fun i => decide (R.previous r M (resolve s j.1 i) = some v)))

theorem previous_core (j : Y.scheme.Span) (h : j.1.2.2 = 0) :
    R.previous r M (((A.transport Y k)).fromCore j) = (M.previous j).map A.fromCore := by
  rcases j with ⟨⟨x, y, z⟩, t⟩
  change z = 0 at h
  subst z
  simp only [previous, fromCore, ↓reduceIte, transport, (A.inner Y).injective.extend_apply]

theorem previous_frozen (j : Place Y k) (t : B A.e) (h : j.2.2 ≠ 0) :
    R.previous r M (j, A.outer Y t) = (R.kept r j).map (fun z => (z, t)) := by
  unfold previous
  rw [ite_eq_right h, (A.outer Y).injective.extend_apply]

theorem firstStage (j : Y.scheme.Span) (hz : j.1.2.2 = 0) (he : M.previous j = none) :
    let p := ((A.transport Y k)).fromCore j
    (R.links r s M p).1 = Y.scheme.direction s.1 j ∧
      (R.links r s M p).2.map (resolve s p.1) = (Y.scheme.peer s.1 j).map ((A.transport Y k)).fromCore := by
  intro p
  have hp : R.previous r M p = none := by rw [show p = ((A.transport Y k)).fromCore j from rfl, previous_core _ _ _ _ hz, he]; rfl
  simp only [links, hp, internal]
  rcases j with ⟨⟨x, y, z⟩, t⟩
  change z = 0 at hz
  subst z
  simp only [p, fromCore, transport, (A.inner Y).injective.extend_apply, Scheme.direction, Scheme.pattern, Scheme.peer]
  cases (Y.scheme.decode ((s.1 x).2 y)).peer 0 t <;> exact ⟨True.intro, rfl⟩

theorem detached {j : (Scheme.Span (scheme (A.transport Y k)))} {w : A.scheme.Span} (hj : R.previous r M j = some w)
    (he : A.scheme.peer (A.rows r) w = none) :
    R.links r s M j = (A.scheme.direction (A.rows r) w, none) := by
  simp only [links, hj, he, Option.bind_none]

theorem linked {j l : (Scheme.Span (scheme (A.transport Y k)))} {w v : A.scheme.Span} (hj : R.previous r M j = some w)
    (he : A.scheme.peer (A.rows r) w = some v)
    (hl : ∀ x, R.previous r M x = some v ↔ x = l)
    (reach : ∃ i, resolve s j.1 i = l) :
    (R.links r s M j).1 = A.scheme.direction (A.rows r) w ∧
      (R.links r s M j).2.map (resolve s j.1) = some l := by
  simp only [links, hj, he, Option.bind_some, true_and]
  have hit : ∃ i, decide (R.previous r M (resolve s j.1 i) = some v) = true := by
    simpa only [decide_eq_true_eq, hl] using reach
  rw [seek, dite_eq_left hit, Option.map_some]
  exact congrArg some ((hl _).mp (of_decide_eq_true hit.choose_spec))

end Relocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {D Y : Template F} {A : Attachment D} {k : ℕ}
  {x y a b : Wire} {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} (p : Y.Encodes s H) (slot : T → B k)

def WriteActive (live : B Y.scheme.m → B Y.scheme.h → Bool) : Prop :=
  ∀ i j, live i j = true ↔ (i, j, 0) ∈ Set.range p.post.vertex

def core (i : H.diagram.V) : Place Y k := (p.post.host (H.units.place i).1, p.post.block (H.units.place i).2, 0)
def frozen (t : T) : Place Y k := (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t)

namespace Moves
variable {p slot} (h : R.Moves q p slot)

include h in
theorem kept_at (t : T) : R.kept r (frozen p slot t) = some (q.pres.vertex (.inr t)) :=
  (R.kept_iff q p slot h _ t).mpr rfl

def vertex : (Z.attach H.diagram).V ↪ Place Y k where
  toFun := Sum.elim (core p) (frozen p slot)
  inj' := by
    rintro (i|t) (j|w) he
    · have hi := congrArg (fun x : Place Y k => (x.1, x.2.1, (0 : B Y.scheme.k))) he
      exact congrArg Sum.inl (p.post.vertex.injective ((p.post.vertex_eq i).trans (hi.trans (p.post.vertex_eq j).symm)))
    · exact (h.positive w (congrArg (fun x => x.2.2) he).symm).elim
    · exact (h.positive t (congrArg (fun x => x.2.2) he)).elim
    · exact congrArg Sum.inr (Sum.inr.inj (q.pres.vertex.injective (Option.some.inj
        ((h.kept_at t).symm.trans ((congrArg (R.kept r) he).trans (h.kept_at w))))))

variable {live : B Y.scheme.m → B Y.scheme.h → Bool} (ok : WriteActive p live)
  (links : A.Links Y k)

include ok in
theorem core_origin (i : H.diagram.V) : R.origin r live (h.vertex (.inl i)) = (true, 0, 0) := by
  have he := (ok _ _).mpr ⟨i, p.post.vertex_eq i⟩
  change R.origin r live (core p i) = _
  simp only [origin, core, ↓reduceIte, he]

theorem frozen_origin (t : T) :
    R.origin r live (h.vertex (.inr t)) =
      (true, r.2 (q.pres.vertex (.inr t)).1 (q.pres.vertex (.inr t)).2.1, (q.pres.vertex (.inr t)).2.2) := by
  change R.origin r live (frozen p slot t) = _
  rw [origin, ite_eq_right (show (frozen p slot t).2.2 ≠ 0 from h.positive t), h.kept_at]
  rfl

include ok in
theorem in_range (j : Place Y k) : (R.origin r live j).1 = true ↔ j ∈ Set.range h.vertex := by
  constructor
  · intro hj
    by_cases hz : j.2.2 = 0
    · rw [origin, ite_eq_left hz] at hj
      obtain ⟨i, hi⟩ := (ok _ _).mp hj
      rw [p.post.vertex_eq] at hi
      have hi₁ := congrArg Prod.fst hi
      have hi₂ := congrArg (fun x => x.2.1) hi
      exact ⟨.inl i, Prod.ext hi₁ (Prod.ext hi₂ hz.symm)⟩
    · rw [origin, ite_eq_right hz] at hj
      cases he : R.kept r j with
      | none => rw [he] at hj; cases hj
      | some z =>
        obtain ⟨t, rfl⟩ := R.active q j z he
        exact ⟨.inr t, ((R.kept_iff q p slot h j t).mp he).symm⟩
  · rintro ⟨i|t, rfl⟩
    · rw [h.core_origin ok]
    · rw [h.frozen_origin]

include h in
theorem charge (t : T) : (A.transport Y k).charge ((R.write r s live links).2
    (p.post.host (H.park t).1) (p.post.block (H.park t).2)) (slot t) = L.charge t := by
  simp only [transport, write, Equiv.symm_apply_apply, localRecord]
  have he := h.frozen_origin (live := live) t
  rw [q.frozen] at he
  change R.origin r live (_, _, _) = _ at he
  rw [he, ite_eq_left ⟨h.positive t, rfl⟩]
  exact q.charge t

end Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

abbrev depth := max Y.scheme.e k + 1
abbrev Item := B Y.scheme.e ⊕ B k

def request : Item Y k ↪ B (depth Y k) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum, Fintype.card_fin, depth, pow_succ]
    rw [Nat.mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left ..))
      (Nat.pow_le_pow_right (by decide) (le_max_right ..))))

abbrev orders := Format.pair (.vec Y.scheme.e (Trail.pointer D.scheme p)) (.vec k A.pointer)
abbrev ticket := Format.pair (.addr Y.scheme.ℓ) (.pair .bit (A.orders Y k p))
abbrev ask := Format.vec (depth Y k) (.pair (.addr p) (.addr D.scheme.h))
abbrev bundle := (A.ticket Y k p).pair (.vec (depth Y k) (.addr A.ℓ))

variable {Y k p}

def question (self : B p) (x : (A.ticket Y k p).obj) : (ask (D := D) Y k p).obj :=
  Function.extend (request Y k) (Sum.elim
    (fun i => ((x.2.2.1 i).2.1, (x.2.2.1 i).2.2.1))
    (fun j => (self, (x.2.2.2 j).2.1))) (fun _ => (self, 0))

variable {A}

structure Query (A : Attachment D) (Y : Template F) (k p : ℕ) where
  R : A.Relocation Y k
  M : Trail.Move D.scheme Y.scheme p
  old : A.format.obj
  fresh : Y.format.obj
  active : B Y.scheme.m → B Y.scheme.h → Bool

namespace Query
variable (q : Query A Y k p) (self : B p) (i : B Y.scheme.m) (j : B Y.scheme.h)

def ticketAt : (A.ticket Y k p).obj :=
  ((q.fresh.1 i).2 j, q.active i j, q.M.commands i j 0, q.R.flags i j)

def received : (A.bundle Y k p).obj :=
  (q.ticketAt i j, fun a =>
    let b := A.question self (q.ticketAt i j) a
    q.old.2 (q.M.nav i b.1) b.2)

theorem answer_core (l : B Y.scheme.e) (w : B p × Trail.Stub D.scheme)
    (hw : q.M.read ((i, j, 0), l) = some w) :
    (q.received self i j).2 (request Y k (.inl l)) = q.old.2 (q.M.nav i w.1) w.2.1 := by
  simp only [received, question, (request Y k).injective.extend_apply, Sum.elim_inl, ticketAt, Trail.Move.commands, hw]
  rfl

theorem answer_slot (hl : q.M.nav i self = q.R.parent i) (l : B k) (w : B D.scheme.h × B A.k)
    (hw : q.R.prev i j l = some w) :
    (q.received self i j).2 (request Y k (.inr l)) = q.old.2 (q.R.parent i) w.1 := by
  simp only [received, question, (request Y k).injective.extend_apply, Sum.elim_inr, ticketAt, Relocation.flags, hw, hl]
  rfl

end Query
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing
open scoped Classical

def atVertex {F : Type} (S : Scheme F) (s : S.format.obj) (i : S.Vtx) :=
  Station.ofPattern (S.pattern s i) i.2.2

namespace Relocation.Moves
variable {F T : Type} [Field F] [Fintype T] {D Y : Template F} {A : Attachment D} {k : ℕ}
  {x y a b : Wire} {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) (links : A.Links Y k)

include ok in
theorem core_shape (i : H.diagram.V) :
    atVertex (scheme (A.transport Y k)) (rows (A.transport Y k) (R.write r s live links)) (h.vertex (.inl i)) =
      (atVertex Y.scheme s.1 (p.post.vertex i)).enlarge (A.inner Y) := by
  unfold atVertex
  rw [R.shape, p.post.vertex_eq]
  simp only [station, localRecord, Prod.mk.eta, h.core_origin ok, ↓reduceIte]
  rfl

theorem outer_shape (i : T) :
    atVertex (scheme (A.transport Y k)) (rows (A.transport Y k) (R.write r s live links)) (h.vertex (.inr i)) =
      (atVertex A.scheme (A.rows r) (q.pres.vertex (.inr i))).enlarge (A.outer Y) := by
  unfold atVertex
  rw [R.shape]
  have hi : (h.vertex (.inr i)).2.2 ≠ 0 := h.positive i
  simp only [station, localRecord, Prod.mk.eta, h.frozen_origin, ite_eq_right hi, ↓reduceIte]
  rfl

include ok in
theorem blank_shape (j : Place Y k) (hj : j ∉ Set.range h.vertex) :
    atVertex (scheme (A.transport Y k)) (rows (A.transport Y k) (R.write r s live links)) j = Station.blank := by
  unfold atVertex
  rw [R.shape]
  have hf := mt (h.in_range ok j).mp hj
  simp only [station, localRecord, Prod.mk.eta, ite_eq_right hf]

def seating : ((scheme (A.transport Y k))).Seating (rows (A.transport Y k) (R.write r s live links)) (Z.attach H.diagram) where
  vertex := h.vertex
  pin
    | .inl i => (p.post.pin i).trans (Station.ports (h.core_shape ok links i))
    | .inr i => (q.pres.pin (.inr i)).trans (Station.ports (h.outer_shape links i))
  cover j := by
    by_contra! he
    have ht := h.blank_shape ok links j.1.1 (by rintro ⟨a, ha⟩; exact he a ha)
    have hw : ((scheme (A.transport Y k))).width (rows (A.transport Y k) (R.write r s live links)) j.1 = 0 := congrArg (fun c => c.width j.1.2) ht
    exact Fin.elim0 (j.2.cast hw)
  sample := by
    rintro (v|t) q'
    · exact (Station.eval_at (h.core_shape ok links v) q').trans (p.post.sample v _)
    · exact (Station.eval_at (h.outer_shape links t) q').trans (q.pres.sample (.inr t) _)
  vacant j hj := by
    change ∀ t, (atVertex (scheme (A.transport Y k)) (rows (A.transport Y k) (R.write r s live links)) j).value t = 1
    rw [h.blank_shape ok links j hj]
    exact fun _ => rfl

theorem core_pin (i : H.diagram.V) (j : H.diagram.Port i) :
    ((h.seating ok links).pin (.inl i) j).1 = A.inner Y (p.post.pin i j).1 ∧
    ((h.seating ok links).pin (.inl i) j).2.val = (p.post.pin i j).2.val :=
  Station.ports_at (h.core_shape ok links i) (p.post.pin i j)

theorem outer_pin (i : T) (j : (Z.attach G.diagram).Port (.inr i)) :
    ((h.seating ok links).pin (.inr i) j).1 = A.outer Y (q.pres.pin (.inr i) j).1 ∧
    ((h.seating ok links).pin (.inr i) j).2.val = (q.pres.pin (.inr i) j).2.val :=
  Station.ports_at (h.outer_shape links i) (q.pres.pin (.inr i) j)

end Relocation.Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Coloring Packing
open scoped Classical

variable {F T : Type} [Fintype T] {x y a b : Wire}

namespace Packing.Border
variable (Z : Border F T a b x y) (G : Diagram F x y)

def coreEnd : G.End → (Z.attach G).End
  | .inl (.inl i) => .inl (.inr (.inr (.inl i)))
  | .inr (.inl i) => .inr (.inr (.inr (.inr i)))
  | .inl (.inr e) => .inl (.inr (.inl e))
  | .inr (.inr e) => .inr (.inr (.inl e))

theorem core_port (i : G.V) (j : G.Port i) :
    Z.coreEnd G (G.portEquiv ⟨i, j⟩) = (Z.attach G).portEquiv ⟨.inl i, j⟩ := by
  rcases j with j|j
  · change Z.coreEnd G (.inl (G.src ⟨i, j⟩)) = .inl (merge _ _ _ _ (.inl (G.src ⟨i, j⟩)))
    cases G.src ⟨i, j⟩ <;> rfl
  · change Z.coreEnd G (.inr (G.dst ⟨i, j⟩)) =
      .inr (Sum.map id (Sum.map id Sum.swap) (merge _ _ _ _ (.inl (G.dst ⟨i, j⟩))))
    cases G.dst ⟨i, j⟩ <;> rfl

abbrev Ends (a b x y : Wire) := (slots a ⊕ slots y) ⊕ (slots b ⊕ slots x)

def outerEnd : Ends a b x y → (Z.attach G).End
  | .inl (.inl i) => .inl (.inl i)
  | .inr (.inl i) => .inr (.inl i)
  | .inl (.inr i) => .inl (.inr (.inr (.inr i)))
  | .inr (.inr i) => .inr (.inr (.inr (.inl i)))

def ports : (Σ i, Transcript.Ports (Z.table i)) ≃ Ends a b x y :=
  (Equiv.sigmaSumDistrib _ _).trans (Z.src.sumCongr Z.dst)

def owner (i : Ends a b x y) := (Z.ports.symm i).1

theorem outer_port (i : T) (j : Transcript.Ports (Z.table i)) :
    Z.outerEnd G (Z.ports ⟨i, j⟩) = (Z.attach G).portEquiv ⟨.inr i, j⟩ := by
  rcases j with j|j
  · change Z.outerEnd G (.inl (Z.src ⟨i, j⟩)) = .inl (merge _ _ _ _ (.inr (Z.src ⟨i, j⟩)))
    cases Z.src ⟨i, j⟩ <;> rfl
  · change Z.outerEnd G (.inr (Z.dst ⟨i, j⟩)) =
      .inr (Sum.map id (Sum.map id Sum.swap) (merge _ _ _ _ (.inr (Z.dst ⟨i, j⟩))))
    cases Z.dst ⟨i, j⟩ <;> rfl

def other : slots x ⊕ slots y → Ends a b x y
  | .inl i => .inr (.inr i)
  | .inr i => .inl (.inr i)

omit [Fintype T] in
theorem owner_other (i : slots x ⊕ slots y) : Z.owner (other i) = Z.tensor i := by cases i <;> rfl

end Packing.Border

namespace Assembly.Attachment
variable [Field F] {D Y : Template F} {A : Attachment D} {k : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} (q : A.Encloses r G Z) {p : Y.Encodes s H} {slot : T → B k}

theorem Encloses.core_end (i : G.diagram.End) :
    let e := q.pres.toSeating.ends (Z.coreEnd G.diagram i)
    let f := q.core.post.toSeating.ends i
    e.1 = A.fromCore f.1 ∧ e.2.val = f.2.val := by
  obtain ⟨⟨w, j⟩, rfl⟩ := G.diagram.portEquiv.surjective i
  erw [Z.core_port, q.pres.toSeating.ends_at, q.core.post.toSeating.ends_at]
  have hv := q.internal w
  have hp := q.core.post.vertex_eq w
  exact ⟨Prod.ext (hv.trans (congrArg (fun z => (z.1, z.2.1, (0 : B A.k))) hp.symm))
    (q.ordered w j).1, (q.ordered w j).2⟩

theorem Encloses.outer_end (i : Border.Ends a b x y) :
    (q.pres.toSeating.ends (Z.outerEnd G.diagram i)).1.1 = q.pres.vertex (.inr (Z.owner i)) := by
  obtain ⟨⟨w, j⟩, rfl⟩ := Z.ports.surjective i
  erw [Z.outer_port, q.pres.toSeating.ends_at, Border.owner, Equiv.symm_apply_apply]
  rfl

namespace Relocation.Moves
variable {q} (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) (links : A.Links Y k)

theorem core_end (i : H.diagram.End) :
    let e := (h.seating ok links).ends (Z.coreEnd H.diagram i)
    let f := p.post.toSeating.ends i
    e.1 = (A.transport Y k).fromCore f.1 ∧ e.2.val = f.2.val := by
  obtain ⟨⟨w, j⟩, rfl⟩ := H.diagram.portEquiv.surjective i
  erw [Z.core_port, (h.seating ok links).ends_at, p.post.toSeating.ends_at]
  have hv := congrArg (fun z => (z.1, z.2.1, (0 : B k))) (p.post.vertex_eq w).symm
  exact ⟨Prod.ext hv (h.core_pin ok links w j).1, (h.core_pin ok links w j).2⟩

theorem outer_end (i : Border.Ends a b x y) :
    let e := (h.seating ok links).ends (Z.outerEnd H.diagram i)
    let f := q.pres.toSeating.ends (Z.outerEnd G.diagram i)
    e.1 = (frozen p slot (Z.owner i), A.outer Y f.1.2) ∧ e.2.val = f.2.val := by
  obtain ⟨⟨w, j⟩, rfl⟩ := Z.ports.surjective i
  erw [Z.outer_port, Z.outer_port, (h.seating ok links).ends_at, q.pres.toSeating.ends_at, Border.owner, Equiv.symm_apply_apply]
  exact ⟨Prod.ext rfl (h.outer_pin ok links w j).1, (h.outer_pin ok links w j).2⟩

end Relocation.Moves
end Assembly.Attachment
end OAI.LinearAlgebra.MatrixExponent
end
end

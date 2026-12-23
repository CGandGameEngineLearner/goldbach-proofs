import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book046
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book047
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book054
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
open Assembly Coloring Transcript Classical

variable {F X : Type} [Field F] {S : Scheme F} {r : S.format.obj}
    {u v K p d a : ℕ} {l : Inventory (2 ^ S.m) (2 ^ S.h) d}

namespace Wires
variable (T : Wires S u v K p a (X ⊕ Tape u v K p))

def correctPacket (A : Pieces S r l v p) (L : PackRows.Layout l u v K)
    (π : PacketPlan (Address v K) a) : Prop :=
  ∀ y : Tape u v K p → Bool, Links.pad (A.inside L) y →
    ((∀ i, (π.head i).1 = true → Function.curry y (π.peer i) = Function.curry y i) ↔
      ∀ i j, S.Joins r i j → y (A.inside L i) = y (A.inside L j))

def correctExterior (A : Pieces S r l v p) (L : PackRows.Layout l u v K) (z : S.exposed r → Bool)
    (g : (X ⊕ Tape u v K p → Bool) → F) (x : X → Bool) : Prop :=
  ∀ y, Links.pad (A.inside L) y →
    g (Sum.elim x y) = if ∀ i, y (A.inside L i.val) = z i then 1 else 0

local instance : DecidableEq (Tape u v K p) := Classical.decEq _

omit [Field F] in
private theorem condition (p q : Prop) [Decidable p] [Decidable q] {d : Decidable (p ∧ q)} (a b : F) :
    @ite F (p ∧ q) d a b = if p then if q then a else b else b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem sum_tape (x : X → Bool) (A : Pieces S r l v p) (L : PackRows.Layout l u v K)
    (π : PacketPlan (Address v K) a) (z : S.exposed r → Bool)
    (g : (X ⊕ Tape u v K p → Bool) → F)
    (hr : ∀ y, T.read (Sum.elim x y) = y)
    (hp : correctPacket A L π) (he : correctExterior A L z g x) :
    (∑ y, T.test A L π (Sum.elim x y) * g (Sum.elim x y)) = S.eval r z := by
  let e := A.inside L
  have hi : Function.Injective (Links.put e) := by
    intro a b eq
    rw [← Links.read_put e a, eq, Links.read_put]
  symm
  unfold Scheme.eval
  refine Fintype.sum_of_injective (Links.put e) hi _ _ ?_ ?_
  · intro y hy
    have hn : ¬ Links.pad e y := fun h => hy ⟨_, Links.put_read _ h⟩
    simp [test, hr, hn, e]
  · intro y
    have h := Links.padded e y
    have hy := Links.read_put e y
    have hj (i) : Links.put e y (e i) = y i := congrFun hy i
    unfold test
    rw [hr, he _ h]
    simp only [hp _ h, hj, Scheme.Agrees, ← Function.comp_assoc, show A.inside L = e from rfl,
      h, true_and, hy, mul_ite, mul_one, mul_zero]
    exact condition (∀ i : S.exposed r, y i.val = z i) (∀ i j, S.Joins r i j → y i = y j) _ _

theorem evaluator [Fintype X] {w j cap m : ℕ} {U : Set (Table F)}
    (ok : Fits S u v K p a w j cap) (hU : SortTables F w ⊆ U)
    (g : (X ⊕ Tape u v K p → Bool) → F) (hg : WideWeight F cap U g m) :
    ∃ f : (X → Bool) → F, WideWeight F cap U f
        (10000000 * (Fintype.card X + 2 ^ j * (1 + w) + m)) ∧
      ∀ (r : S.format.obj) (d : ℕ) (l : Inventory (2 ^ S.m) (2 ^ S.h) d)
        (A : Pieces S r l v p) (ha : Pieces.Room (l := l) (u := u))
        (L : PackRows.Layout l u v K) (π : PacketPlan (Address v K) a)
        (z : S.exposed r → Bool) (x : X → Bool),
        (∀ y, T.Supplied A ha L π.head (Sum.elim x y)) → (∀ y, T.read (Sum.elim x y) = y) →
        correctPacket A L π → correctExterior A L z g x → f x = S.eval r z := by
  obtain ⟨f, hf, he⟩ := T.service ok
  let Y := Tape u v K p
  let cost := 500000 * (Fintype.card (X ⊕ Y) + 2 ^ j * (1 + w))
  let job (b : Bool) := if b then f else g
  let charge (b : Bool) := if b then cost else m
  have H (b : Bool) : WideWeight F cap U (job b) (charge b) := by
    cases b
    · exact hg
    · intro v i
      obtain ⟨k, hk, h⟩ := hf v i
      exact ⟨k, hk, h.mono le_rfl hU⟩
  have net := wide_sum job (fun _ => id) charge ok.gates H
  have hY : Fintype.card Y ≤ 2 ^ j * w := by
    simp only [Y, Fintype.card_prod, Fintype.card_fin]
    apply Nat.mul_le_mul ok.slots
    have := ok.move
    have := ok.upper
    change 2 * u * bundleSize v p ≤ w
    omega
  refine ⟨fun x => ∑ y : Y → Bool, f (Sum.elim x y) * g (Sum.elim x y), ?_, ?_⟩
  · intro v i
    obtain ⟨k, hk, hn⟩ := net v i
    refine ⟨k, ?_, ?_⟩
    · simp only [Fintype.sum_bool, charge, Bool.false_eq_true, ite_true, ite_false, cost,
        Fintype.card_sum] at hk
      have small : Fintype.card Y ≤ 2 ^ j * (1 + w) := hY.trans (Nat.mul_le_mul_left _ (by omega))
      dsimp only [Y] at small hk; omega
    · simpa [weightedSum, job] using hn
  · intro r d l A ha L π z x hs hr hp hg
    trans ∑ y, T.test A L π (Sum.elim x y) * g (Sum.elim x y)
    · exact Finset.sum_congr rfl (fun y _ => congrArg (· * _) (he _ _ _ _ _ _ _ _ (hs y)))
    · exact T.sum_tape x A L π z g hr hp hg

end Wires
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Packing Finset
open scoped Classical

variable (D : Dimensions) {J : Type} {H k : ℕ}

def listed (l : D.Source) (c : Fin D.d) :=
  univ.filter fun s : Cell D.h => ∃ i t, l i = some (c, s, t)

def countAt (l : D.Source) (c : Fin D.d) := (listed D l c).card * D.b

def prior (l : D.Source) (c : Fin D.d) (s : Cell D.h) :=
  ((listed D l c).filter fun t => Fintype.equivFin (Cell D.h) t < Fintype.equivFin _ s).card

def ordinal (l : Fin k → D.Source) (c : Fin D.d) (t : Fin k) (s : Cell D.h) :=
  PackRows.start (fun x => (listed D (l x) c).card) t + prior D (l t) c s

def occupied (l : Fin k → D.Source) (c : Fin D.d) (r : Fin D.v) (i : Fin D.q) (s : Cell D.h) : Prop :=
  ∃ t, s ∈ listed D (l t) c ∧
    ordinal D l c t s / D.q = r.val ∧ ordinal D l c t s % D.q = i.val

def readAddr (l : Fin k → D.Source) (c : Fin D.d) (r : Fin D.v) (i : Fin D.q) : Option (Cell D.h) :=
  if h : ∃ s, occupied D l c r i s then some h.choose else none

def program (rows : Fin k → D.Source) (channel : Fin D.d) (ord : Fin D.v) : D.ExteriorBits → Bool
  | .inl _ => decide (∃ i s, occupied D rows channel ord i s)
  | .inr (i, j) => encode ((readAddr D rows channel ord i).map D.cellCode) j

variable (loc : J → Cell D.h → Fin H × Fin k) (χ : Fin H → J → Fin D.d)
  (rows : Fin H → Fin k → D.Source)

def Accurate : Prop := ∀ i j c s, s ∈ listed D (rows i j) c ↔ ∃ t, loc t s = (i, j) ∧ χ i t = c

def Separate : Prop :=
  ∀ i j a b, (loc i a).1 = (loc j b).1 → χ (loc i a).1 i = χ (loc j b).1 j → i = j

namespace Accurate
variable {D loc χ rows} (a : Accurate D loc χ rows) (sep : Separate D loc χ)
include a sep

theorem listed_eq (i : J) (s : Cell D.h) (t : Fin k) :
    let v := (loc i s).1
    listed D (rows v t) (χ v i) = univ.filter (fun j => loc i j = (v, t)) := by
  intro v
  ext j
  rw [a, mem_filter_univ]
  refine ⟨?_, fun h => ⟨i, h, rfl⟩⟩
  rintro ⟨l, hl, hc⟩
  have hv : (loc l j).1 = (loc i s).1 := by rw [hl]
  have e := sep l i j s hv (by rwa [hv])
  subst l; exact hl

theorem prior_eq (i : J) (s : Cell D.h) :
    prior D (rows (loc i s).1 (loc i s).2) (χ (loc i s).1 i) s =
      (univ.filter fun t => loc i t = loc i s ∧
        Fintype.equivFin (Cell D.h) t < Fintype.equivFin _ s).card := by
  rw [prior, a.listed_eq sep i s, filter_filter]

variable [Fintype J]

theorem counts_eq (v : Fin H) (t : Fin k) (c : Fin D.d) :
    counts loc χ v t c = (listed D (rows v t) c).card := by
  have hf := lengths_eq loc χ 1 v t c
  simp only [lengths, mul_one] at hf
  rw [hf]
  apply card_bij (fun x _ => x.2)
  · intro x hx
    obtain ⟨hl, hc⟩ := (mem_filter.mp hx).2
    exact (a _ _ _ _).mpr ⟨x.1, hl, by simpa only [hl] using hc⟩
  · intro x hx y hy he
    obtain ⟨hl, hc⟩ := (mem_filter.mp hx).2
    obtain ⟨hl', hc'⟩ := (mem_filter.mp hy).2
    exact Prod.ext (sep _ _ _ _ (congrArg Prod.fst (hl.trans hl'.symm)) (hc.trans hc'.symm)) he
  · intro i hi
    obtain ⟨j, hj, hc⟩ := (a _ _ _ _).mp hi
    exact ⟨(j, i), mem_filter.mpr ⟨mem_univ _, hj, by simpa only [hj] using hc⟩, rfl⟩

theorem countAt (v : Fin H) (t : Fin k) (c : Fin D.d) :
    Exterior.countAt D (rows v t) c = lengths loc χ D.b v t c := by
  rw [lengths, Exterior.countAt, a.counts_eq sep]

theorem point_slot (i : J) (s : Cell D.h) (q : Fin D.b) :
    (point loc χ D.b ((i, s), q)).2.2.2.val =
      prior D (rows (loc i s).1 (loc i s).2) (χ (loc i s).1 i) s * D.b + q.val := by
  rw [Exterior.point_slot, stack_slot loc χ sep, a.prior_eq sep]

theorem rank (i : J) (s : Cell D.h) : PackRows.rank _ (stack loc χ (i, s)) =
    ordinal D (rows (loc i s).1) (χ (loc i s).1 i) (loc i s).2 s := by
  unfold PackRows.rank ordinal
  rw [stack_slot loc χ sep, a.prior_eq sep]
  congr 2
  funext t
  exact a.counts_eq sep _ _ _

end Accurate
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
open Packing Coloring PackRows Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F} {G : Diagram F x y}
  (t : Assignment D S G) (hw : t.Fits)

theorem accurate {rows : B S.m → B S.h → D.Source} (h : t.Registered hw rows) :
    Exterior.Accurate D t.loc t.lane rows := by
  intro i j c s
  simp only [Exterior.listed, Finset.mem_filter_univ]
  constructor
  · rintro ⟨k, b, hh⟩
    obtain ⟨a, h₁, h₂, _⟩ := (h _ _ _ _ _ _).mp hh
    exact ⟨a, h₁, h₂⟩
  · rintro ⟨a, h₁, h₂⟩
    let b : Fin D.b := ⟨0, D.bpos⟩
    exact ⟨t.coordinate hw (t.endpoint a s b), b, (h _ _ _ _ _ _).mpr ⟨a, h₁, h₂, rfl⟩⟩

def descriptor : Exterior.Descriptor (Stack.Outer x y) (Cell D.h) D.Addr (Fin D.q) D.n :=
  (Exterior.make_descriptor t.loc t.lane t.inject_names D.bpos D.qpos t.cap
    (by simpa using D.cover) D.width _ (t.layout hw)).choose

theorem placement (i : Stack.Outer x y) (s : Cell D.h) (k : Fin D.b) :
    let slot := (t.layout hw).portSlots (t.endpoint i s k)
    slot.1 = ((t.descriptor hw).place (i, s)).1 ∧
      slot.2.val = ((t.descriptor hw).place (i, s)).2.val * D.b + k.val :=
  (Exterior.make_descriptor t.loc t.lane t.inject_names D.bpos D.qpos t.cap
    (by simpa using D.cover) D.width _ (t.layout hw)).choose_spec i s k

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
open Packing Coloring PackRows Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F} {G : Diagram F x y}
  (t : Assignment D S G) (hw : t.Fits)

private theorem portrow_iff {H m d u : ℕ} {l : Inventory H m d} (s : Endpoints l) (r : PortRows l u) :
    portRow l u s = r ↔ s.1 = r.1 ∧ s.2.2.1 = r.2.1 ∧ rank l s / (2 * u) = r.2.2.val := by
  constructor
  · intro h; subst r; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨v, c, k⟩ := r
    rintro ⟨rfl, rfl, he⟩
    exact congrArg (fun z => (⟨s.1, s.2.2.1, z⟩ : PortRows l u)) (Fin.ext he)

theorem placed_iff (r : PortRows t.inventory D.u) (q : Fin D.q) (i : Stack.Outer x y) (s : Cell D.h) :
    let n := rank _ (Exterior.stack t.loc t.lane (i, s))
    (t.descriptor hw).place (i, s) = ((t.layout hw).portLoc r, q) ↔
      (t.loc i s).1 = r.1 ∧ Fin.natAdd (2 * 2 ^ S.d) (t.lane (t.loc i s).1 i) = r.2.1 ∧
        n / D.q = r.2.2.val ∧ n % D.q = q.val := by
  intro n
  let j : Fin D.b := ⟨0, D.bpos⟩
  have h := t.placement hw i s j
  have eq : rank t.inventory (t.endpoint i s j) = n * D.b := by
    unfold endpoint inventory outerCount
    rw [rank_extendR, Exterior.point_rank]; rfl
  have col : ((t.descriptor hw).place (i, s)).2.val = n % D.q := by
    have hh := h.2
    rw [(t.layout hw).ordinal, eq, ← D.width, Nat.mul_mod_mul_right] at hh
    exact Nat.mul_right_cancel D.bpos hh.symm
  rw [Prod.ext_iff, ← h.1, (t.layout hw).locate, (t.layout hw).portLoc.injective.eq_iff,
    portrow_iff, eq, ← D.width, Nat.mul_div_mul_right _ _ D.bpos]
  simp only [Fin.ext_iff, col, and_assoc]
  rfl

variable {rows : B S.m → B S.h → D.Source} (ok : t.Registered hw rows)
  (r : PortRows t.inventory D.u) (c : Fin D.d) (o : Fin D.v)
  (hc : r.2.1 = Fin.natAdd (2 * 2 ^ S.d) c) (hr : r.2.2.val = o.val)
include ok hc hr

theorem occupied_iff (q : Fin D.q) (s : Cell D.h) :
    Exterior.occupied D (rows r.1) c o q s ↔
      ∃ i, (t.descriptor hw).place (i, s) = ((t.layout hw).portLoc r, q) := by
  have ac := t.accurate hw ok
  constructor
  · rintro ⟨j, hj, h₁, h₂⟩
    obtain ⟨i, hi, he⟩ := (ac _ _ _ _).mp hj
    refine ⟨i, (t.placed_iff hw r q i s).mpr ?_⟩
    simp only [ac.rank t.inject_names, hi, he, hc, hr, h₁, h₂, and_self]
  · rintro ⟨i, h⟩
    obtain ⟨hi, he, h₁, h₂⟩ := (t.placed_iff hw r q i s).mp h
    rw [hc, Fin.natAdd_inj, hi] at he
    rw [ac.rank t.inject_names, hi, he] at h₁ h₂
    exact ⟨(t.loc i s).2, (ac _ _ _ _).mpr ⟨i, Prod.ext hi rfl, he⟩, h₁.trans hr, h₂⟩

theorem program_active :
    Exterior.program D (rows r.1) c o (.inl ()) = ((t.descriptor hw).owner ((t.layout hw).portLoc r)).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [Exterior.program, decide_eq_true_eq, Option.isSome_iff_exists]
  constructor
  · rintro ⟨q, s, h⟩
    obtain ⟨i, hi⟩ := (t.occupied_iff hw ok r c o hc hr q s).mp h
    exact ⟨i, ((t.descriptor hw).addr_eq _ _ _ _).mpr hi |>.1⟩
  · rintro ⟨i, hi⟩
    obtain ⟨s, hs⟩ := ((t.descriptor hw).owner_eq _ _).mp hi
    exact ⟨_, s, (t.occupied_iff hw ok r c o hc hr _ s).mpr ⟨i, Prod.ext hs rfl⟩⟩

theorem program_addr (q : Fin D.q) {i : Stack.Outer x y}
    (hi : (t.descriptor hw).owner ((t.layout hw).portLoc r) = some i) :
    (fun j => Exterior.program D (rows r.1) c o (.inr (q, j))) =
      Exterior.encode (((t.descriptor hw).addr ((t.layout hw).portLoc r) q).map D.cellCode) := by
  have eq s : Exterior.occupied D (rows r.1) c o q s ↔
      (t.descriptor hw).addr ((t.layout hw).portLoc r) q = some s := by
    rw [t.occupied_iff hw ok r c o hc hr]
    simp only [← (t.descriptor hw).addr_eq, hi, Option.some.injEq, exists_eq_left']
  have he : Exterior.readAddr D (rows r.1) c o q =
      (t.descriptor hw).addr ((t.layout hw).portLoc r) q := by
    unfold Exterior.readAddr
    split
    · rename_i h
      exact ((eq _).mp h.choose_spec).symm
    · rename_i h
      cases hx : (t.descriptor hw).addr _ q with
      | none => rfl
      | some s => exact (h ⟨s, (eq s).mpr hx⟩).elim
  simp only [Exterior.program, he]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Coloring PackRows Classical

variable {F X : Type} {x y : Wire} {S : Scheme F} {D : Dimensions}

abbrev Dimensions.Tape (D : Dimensions) := PackRows.Tape D.u D.v D.K D.p

def Dimensions.userBit (D : Dimensions) (S : Scheme F) (i : D.Addr) (k : D.ExteriorBits) :
    D.Decisions S := .inl (i.1, .inr (i.2, .inr (.inr (.inr k))))

def Dimensions.offset (D : Dimensions) (j : Fin D.q) (p : D.StackBits) : Body D.u D.v D.p :=
  ((finProdFinEquiv (j, p.1)).cast D.width, finProdFinEquiv.symm p.2)

structure Screen (D : Dimensions) (S : Scheme F) (x y : Wire) (X : Type) where
  source : D.Originals x y → X
  tape : D.Decisions S → X
  names : Stack.Outer x y ↪ (D.Names → Bool)

namespace Screen
variable (Q : Screen D S x y X)

def int : Wires S D.u D.v D.K D.p D.a (X ⊕ D.Tape) where
  control i k := .inl (.inl (Q.tape (.inl (i, .inl k))))
  format i k := .inl (.inl (Q.tape (.inl (i.1, .inr (i.2, .inl k)))))
  head i k := .inl (.inl (Q.tape (.inr (i, .inl k))))
  body i := .inl (.inr i)

def ext : Exterior.Input (X ⊕ D.Tape) D.Addr (Stack.Outer x y) (Packing.Cell D.h)
    (Fin D.q) D.Names (Fin D.h) D.StackBits where
  names := Q.names
  keys := D.cellCode
  header i
    | none => .inl (.inl (Q.tape (D.userBit S i (.inl ()))))
    | some k => .inl (.inl (Q.tape (.inr (i, .inr k))))
  body i
    | (j, .inl k) => .inl (.inl (Q.tape (D.userBit S i (.inr (j, k)))))
    | (j, .inr p) => .inl (.inr (i, D.offset j p))
  source i s k := .inl (Q.source ((i, s), k))

variable [Field F] {G : Diagram F x y} (t : Assignment D S G) (hw : t.Fits)

def Flags (hn : 2 * S.m + D.r ≤ D.a) (z : X → Bool) : Prop :=
  let L := t.layout hw
  let c := z ∘ Q.tape
  (∀ i b, c (.inl (i, .inl b)) = L.moves i b) ∧
  (∀ i b, c (.inl (i.1, .inr (i.2, .inl b))) = L.format (t.index hw) (labels S t.rows) i b) ∧
  (∀ i b, c (.inr (i, .inl b)) =
    bits (word (D.a + 2)) (t.inner.header L hw.position (Channels.code hn) i) b) ∧
  (∀ i, Exterior.flag (c (D.userBit S i (.inl ()))) (fun b => c (.inr (i, .inr b))) =
    ((t.descriptor hw).owner i).map Q.names) ∧
  ∀ i j, (t.descriptor hw).owner i = some j → ∀ k,
    Exterior.decode (fun b => c (D.userBit S i (.inr (k, b)))) =
      ((t.descriptor hw).addr i k).map D.cellCode

def supplied (z : X → Bool) (i : S.exposed t.rows) : Bool :=
  let a := (Exterior.ports t.post).symm i
  z (Q.source (a.1.1, a.1.2, a.2))

theorem supplied_at (z : X → Bool) (i : Stack.Outer x y) (s : Packing.Cell D.h)
    (j : Fin D.b) (k : Fin D.z) :
    Q.supplied t z (Exterior.ports t.post (((i, s), j), k)) = z (Q.source ((i, s), j, k)) := by
  simp [supplied]

theorem inside_at (i : Stack.Outer x y) (s : Packing.Cell D.h) (j : Fin D.b) (k : Fin D.z) :
    t.pieces.inside (t.layout hw) (Exterior.ports t.post (((i, s), j), k)).val =
      (((t.descriptor hw).place (i, s)).1, D.offset ((t.descriptor hw).place (i, s)).2 (j, k)) := by
  unfold Pieces.inside
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, t.end_bit]
  obtain ⟨ha, hb⟩ := t.placement hw i s j
  refine Prod.ext ha (Prod.ext (Fin.ext ?_) rfl)
  change _ = j.val + D.b * ((t.descriptor hw).place (i, s)).2.val
  exact hb.trans (by ring)

theorem correct_ext (z : X → Bool) (v : D.Tape → Bool) :
    Q.ext.Supplied (Sum.elim z v) (t.descriptor hw).owner (t.descriptor hw).addr ↔
      ∀ i, v (t.pieces.inside (t.layout hw) i.val) = Q.supplied t z i := by
  rw [Exterior.Descriptor.supplied]
  constructor
  · intro h i
    obtain ⟨⟨⟨⟨j, s⟩, u⟩, k⟩, rfl⟩ := (Exterior.ports t.post).surjective i
    rw [inside_at, Q.supplied_at]
    exact h j s (u, k)
  · rintro h j s ⟨u, k⟩
    specialize h (Exterior.ports t.post (((j, s), u), k))
    rw [inside_at, Q.supplied_at] at h
    exact h

end Screen
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
open PackRows

variable {F : Type} (D : Dimensions) (S : Assembly.Scheme F)

abbrev recordWidth := D.h + 1 + D.b * D.z

structure FitsScreen (x y : Wire) (w j cap : ℕ) : Prop where
  core : Wires.Fits S D.u D.v D.K D.p D.a w j cap
  code : 2 * S.m + D.r ≤ D.a
  wide : w ≤ D.e + D.q * D.recordWidth + 2
  narrow : D.e + D.q * D.recordWidth + 2 ≤ 4 * w
  small : 2 * (D.q * D.recordWidth + 1) < j
  slots : D.K * (2 * D.v) + (wd x + wd y) * D.n ≤ 2 ^ j
  arity : 2 * 2 ^ (D.h + 2) * (D.recordWidth + 1) ≤ min cap (min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)))

variable {D S} {x y : Wire} {w j cap : ℕ}

theorem FitsScreen.tape (f : D.FitsScreen S x y w j cap) :
    Fintype.card D.Tape ≤ 2 ^ j * w := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  apply Nat.mul_le_mul f.core.slots
  change 2 * D.u * D.z ≤ w
  have hm := f.core.move
  have := f.core.upper
  change (4 * D.v * D.u) ^ 2 + 2 * (2 * D.u * D.z) < j at hm
  omega

theorem FitsScreen.supply (f : D.FitsScreen S x y w j cap) :
    (wd x + wd y) * 2 ^ (D.h + 2) * (D.h + D.b * D.z + 3) ≤ 6 * 2 ^ j * w := by
  have h := f.small
  have := f.core.upper
  have hw : D.q * D.recordWidth ≤ w := by omega
  have hr : D.h + D.b * D.z + 3 ≤ 3 * D.recordWidth := by unfold recordWidth; omega
  have hs : (wd x + wd y) * D.n ≤ 2 ^ j := (Nat.le_add_left ..).trans f.slots
  calc
    _ ≤ (wd x + wd y) * 2 ^ (D.h + 2) * (3 * D.recordWidth) := Nat.mul_le_mul_left _ hr
    _ = 6 * ((wd x + wd y) * D.n) * (D.q * D.recordWidth) := by
      rw [show 2 ^ (D.h + 2) = 2 * (D.n * D.q) by rw [D.cover, pow_add]; ring]
      ring
    _ ≤ 6 * 2 ^ j * w := Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hw

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Screen
open Assembly PackRows Transcript Classical

variable {F X : Type} [Field F] {x y : Wire} {S : Scheme F} {D : Dimensions}
    (Q : Screen D S x y X) {w j cap : ℕ}

private theorem valid {G : Diagram F x y} (t : Assignment D S G) (hw : t.Fits)
    (hn : 2 * S.m + D.r ≤ D.a) (x : X → Bool) (hx : Q.Flags t hw hn x) (y : D.Tape → Bool) :
    Q.ext.Valid D.n (Sum.elim x y) (t.descriptor hw).owner (t.descriptor hw).addr :=
  (t.descriptor hw).valid _ _ hx.2.2.2.1 hx.2.2.2.2

variable [Fintype X]

private theorem exterior (h : D.FitsScreen S x y w j cap) :
    ∃ g : (X ⊕ D.Tape → Bool) → F,
      WideWeight F cap (Allowed F w) g (10000000 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (G : Diagram F x y) (t : Assignment D S G) (hw : t.Fits) b,
        Q.Flags t hw h.code b →
        Wires.correctExterior t.pieces (t.layout hw) (Q.supplied t b) g b := by
  have hc : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap := by
    apply le_trans _ h.core.large
    have := h.core.upper
    gcongr; omega
  have hcard : Fintype.card (Exterior.Body (Fin D.q) (Fin D.h) D.StackBits) = D.q * D.recordWidth := by
    simp [Dimensions.recordWidth]
  have hsrc : Fintype.card (Stack.Outer x y) = wd x + wd y := by simp
  have room : Fintype.card (Packing.Cell D.h) + D.n * Fintype.card (Fin D.q) ≤ 2 ^ (D.h + 2) := by
    rw [Packing.card_cell, Fintype.card_fin, D.cover, pow_add]
    omega
  obtain ⟨g, hg, he⟩ := Q.ext.supply (F := F) h.core.gates h.core.lower h.core.upper hc
    (by rw [hcard, Fintype.card_fin]; exact h.wide)
    (by rw [hcard, Fintype.card_fin]; exact h.narrow)
    (by rw [hcard]; exact h.small)
    (by rw [hsrc, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact h.slots) room
    (by
      simp only [Fintype.card_fin, Fintype.card_prod]
      have hr := h.arity
      rw [show D.recordWidth + 1 = D.h + D.b * D.z + 2 by unfold Dimensions.recordWidth; omega] at hr
      exact hr)
  refine ⟨g, ?_, fun G t hw b hb y _ => ?_⟩
  · intro a i
    obtain ⟨v, hv, hnet⟩ := hg a i
    refine ⟨v, ?_, hnet⟩
    rw [hsrc, Fintype.card_sum, Fintype.card_fin,
      show Fintype.card D.StackBits = D.b * D.z by simp] at hv
    have ht := h.tape
    have hS := h.supply
    rw [mul_assoc 6] at hS
    have := Nat.mul_le_mul_left (2 ^ j) (Nat.le_add_left w 1)
    omega
  · rw [he _ _ _ (Q.valid t hw h.code b hb y), Q.correct_ext]
    split <;> rfl

theorem run (h : D.FitsScreen S x y w j cap) :
    ∃ g : (X → Bool) → F, WideWeight F cap (Allowed F w) g
        (10 ^ 15 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (G : Diagram F x y) (t : Assignment D S G) (hw : t.Fits) b,
        Q.Flags t hw h.code b → g b = S.eval t.rows (Q.supplied t b) := by
  obtain ⟨f, hf, ef⟩ := Q.exterior h
  obtain ⟨g, hg, eg⟩ := Q.int.evaluator h.core sort_allowed f hf
  refine ⟨g, ?_, fun G t hw b hb => ?_⟩
  · intro a i
    obtain ⟨v, hv, hnet⟩ := hg a i
    exact ⟨v, by omega, hnet⟩
  · obtain ⟨π, hπ, hlinks⟩ := t.post.core_plan D.zpos (t.strips.uniform D.zpos) t.exposed
      t.ext_location (t.layout hw) hw.position (Channels.code h.code)
    apply eg _ _ _ t.pieces hw.room (t.layout hw) π (Q.supplied t b) b _
      (fun _ => rfl) hlinks (ef _ _ _ _ hb)
    intro y
    rw [hπ]
    exact ⟨fun i => funext (hb.1 i), fun i => funext (hb.2.1 i),
      fun i => funext fun k => (hb.2.2.1 i k).symm⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Screen
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Filter

def Compilation (F : Type) [Field F] : Prop :=
  ∃ K : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ κ : ℝ, 0 < κ →
    ∀ᶠ w : ℕ in atTop, ∀ (x y : Wire) (k : Val x → Val y → F) (v M : ℕ),
      Net F x y k v → v + wd x + wd y ≤ M → 2 ^ w ≤ M →
      (M : ℝ) ≤ (2 ^ w : ℕ) ^ (21 / 20 : ℝ) →
      ∃ d u s : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (2 ^ w : ℕ) ^ κ ∧
        Wide F u (Allowed F w) (copies x d) (copies y d) (power k d) s ∧
        (s : ℝ) ≤ K * d * ((M : ℝ) * (w : ℝ) ^ (-a) + (wd x + wd y : ℕ))

private theorem short_cost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ((2 + (Nat.clog 2 w) ^ 3) ^ 2 : ℕ) ≤ (w : ℝ) ^ ε := by
  let C := 1 + 1 / Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < C := by unfold C; positivity
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := (isLittleO_log_rpow_rpow_atTop 6 he).const_mul_left ((2 + C ^ 3) ^ 2)
  filter_upwards [eventually_gt_atTop 1, hlog.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually hg.eventuallyLE] with w hw hp hh
  change 1 ≤ Real.log (w : ℝ) at hp
  have hs : (Nat.clog 2 w : ℝ) ≤ C * Real.log w := by
    have hn : (2 : ℝ) ^ (Nat.clog 2 w).pred ≤ w := by
      exact_mod_cast (Nat.pow_pred_clog_lt_self 2 hw).le
    have hl := Real.log_le_log (by positivity) hn
    rw [Real.log_pow] at hl
    have := (le_div_iff₀ h2).mpr hl
    have heq : (Nat.clog 2 w : ℝ) = (Nat.clog 2 w).pred + 1 := by
      exact_mod_cast (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) hw)).symm
    rw [heq, show C * Real.log w = Real.log w + Real.log w / Real.log 2 by unfold C; ring]
    linarith
  rw [show (6 : ℝ) = (6 : ℕ) from rfl, Real.rpow_natCast,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hh
  push_cast
  calc
    _ ≤ (2 * (Real.log w) ^ 3 + (C * Real.log w) ^ 3) ^ 2 := by
      have ht : 1 ≤ (Real.log w) ^ 3 := one_le_pow₀ hp
      gcongr; linarith
    _ = (2 + C ^ 3) ^ 2 * (Real.log w) ^ 6 := by ring
    _ ≤ _ := (le_abs_self _).trans hh

private theorem cost {K d M e s v w a : ℝ}
    (hd : 0 ≤ d) (hM : 0 ≤ M) (he : 0 ≤ e) (hw : 1 ≤ w) (ha : 0 < a)
    (hbig : K + 1 ≤ w ^ (a / 16)) (hc : s ≤ K * d * (M * w ^ (-a) + e)) (hv : v ≤ w ^ (a / 16) * s) :
    v + d * e ≤ d * (M * w ^ (-(a / 2)) + e * w ^ (a / 2 / 4)) := by
  have hu : 1 ≤ w ^ (a / 16) := Real.one_le_rpow hw (by linarith)
  have hw' : 0 < w := zero_lt_one.trans_le hw
  let u := w ^ (a / 16)
  let S := d * (M * w ^ (-a) + e)
  have hS : 0 ≤ S := by unfold S; positivity
  have hex : d * e ≤ S := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hd
  have hs : s ≤ K * S := by rwa [mul_assoc] at hc
  have hprod : u * u = w ^ (a / 2 / 4) := by unfold u; rw [← Real.rpow_add hw']; congr 1; ring
  have hpow : w ^ (a / 2 / 4) * w ^ (-a) ≤ w ^ (-(a / 2)) := by
    rw [← Real.rpow_add hw']
    exact Real.rpow_le_rpow_of_exponent_le hw (by linarith)
  calc
    _ ≤ u * (K * S) + u * S := add_le_add (hv.trans (by gcongr)) (hex.trans (le_mul_of_one_le_left hS hu))
    _ = u * (K + 1) * S := by ring
    _ ≤ u * u * S := by gcongr
    _ = d * (M * (w ^ (a / 2 / 4) * w ^ (-a)) + e * w ^ (a / 2 / 4)) := by rw [hprod]; unfold S; ring
    _ ≤ _ := by gcongr

theorem descent {F : Type} [Field F] (compile : ¬Tagged.Hard F → Compilation F) :
    Diagonal.Descent F (Processor.Cheap F 50000 2) := by
  intro bad
  obtain ⟨K, a, ha, h⟩ := compile bad
  let C := 4 + 10 ^ 12 * K
  refine ⟨C, by unfold C; omega, a / 2, half_pos ha, fun κ hκ => ?_⟩
  have hp : 0 < a / 16 := by linarith
  have large := ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((C : ℝ) + 1)
  refine ((frequent_tags bad hp).and_eventually ((eventually_ge_atTop 64).and
    (large.and ((short_cost hp).and (h κ hκ))))).mono ?_
  rintro w ⟨⟨m, tag, cheap⟩, hw, hlarge, hshort, g⟩
  dsimp only
  intro x y k v M hv hm hn hM
  obtain ⟨d, u, s, hd, hd', network, hs⟩ := g x y k v M hv hm hn hM
  let e := wd x + wd y
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have hC : 1 ≤ (w : ℝ) ^ (a / 16) := Real.one_le_rpow hw' hp.le
  obtain ⟨⟨r, ht, hr⟩, s', hs', hsnet⟩ := expand hw hC tag cheap hshort network
  have hb : (10 ^ 12 * s : ℕ) ≤ (C : ℝ) * d * ((M : ℝ) * (w : ℝ) ^ (-a) + e) := by
    have hl : (10 : ℝ) ^ 12 * K ≤ C := by unfold C; push_cast; linarith
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ 10 ^ 12 * ((K : ℝ) * d * ((M : ℝ) * (w : ℝ) ^ (-a) + e)) := by gcongr
      _ = (10 ^ 12 * (K : ℝ)) * d * ((M : ℝ) * (w : ℝ) ^ (-a) + e) := by ring
      _ ≤ _ := by gcongr
  constructor
  · refine ⟨d, r + d * e, hd, hd', ⟨r, ht, rfl⟩, ?_⟩
    rw [Nat.cast_add, Nat.cast_mul]
    exact cost (by positivity) (by positivity) (by positivity) hw' ha hlarge hb hr
  · refine ⟨d, 2 ^ (w / 2), s', hd, hd', arity_cap w, hsnet, ?_⟩
    refine ((Nat.cast_le.mpr hs').trans hb).trans ?_
    gcongr; linarith

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly PackRows Coloring Classical

variable {F : Type} {x y : Wire} {S : Scheme F}

def Dimensions.position (D : Dimensions) (A : Assembly.Pattern F S.d S.k S.e) (src : D.Source)
    (h : Fintype.card (Parts.Unit A D.z) ≤ D.u) (q : Parts.Unit A D.z) :
    Option (Fin (D.PortCount S) × ℕ) :=
  match src (Parts.number _ _ h q) with
  | some (c, s, j) => some (Fin.natAdd _ c, Exterior.prior D src c s * D.b + j.val)
  | none => (A.inner q.1.2).map (fun t => (Fin.castAdd D.d t.1, A.innerPrior t.1 t.2))

namespace Assignment

variable [Field F] {D : Dimensions} {G : Diagram F x y}
    (t : Assignment D S G) (hw : t.Fits)

theorem coordinate_inj {a b : Endpoints t.inventory}
    (h₁ : a.1 = b.1) (h₂ : a.2.1 = b.2.1) (h₃ : t.coordinate hw a = t.coordinate hw b) :
    a = b := by
  rcases a with ⟨i, j, a⟩
  rcases b with ⟨k, l, b⟩
  change i = k at h₁
  change j = l at h₂
  subst k; subst l
  exact congrArg (fun x => (⟨i, j, x⟩ : Endpoints t.inventory)) ((t.index hw i j).injective h₃)

theorem coordinate_equiv (a : units S t.rows D.z) :
    t.coordinate hw (t.pieces.equiv a) =
      Parts.number _ _ (t.pieces.fits hw.room a.1 a.2.1) a.2.2 := by
  obtain ⟨i, j, q⟩ := a
  change Parts.number _ _ (t.pieces.fits hw.room i j) ((t.pieces.locate i j).symm (t.pieces.locate i j q)) = _
  rw [Equiv.symm_apply_apply]

variable {s : B S.m → B S.h → D.Source} (hs : t.Registered hw s)

include hs in
private theorem unmarked (q : Endpoints t.inner.inventory) :
    s q.1 q.2.1 (t.coordinate hw (extendL _ t.outerCount q)) = none := by
  cases he : s q.1 q.2.1 (t.coordinate hw (extendL _ t.outerCount q)) with
  | none => rfl
  | some x =>
    rcases x with ⟨c, b, k⟩
    obtain ⟨i, hl, _, hk⟩ := (hs ..).mp he
    have hpos : extendL _ t.outerCount q = t.endpoint i b k :=
      t.coordinate_inj hw (congrArg Prod.fst hl.symm) (congrArg Prod.snd hl.symm) hk.symm
    exact (channels_disjoint _ _ q _ (congrArg (fun a => a.2.2.1) hpos)).elim

include hs in
theorem position_eq (hc : Exterior.Accurate D t.loc t.lane s) (q : units S t.rows D.z) :
    D.position (S := S) (pattern S t.rows q.1 q.2.1) (s q.1 q.2.1)
      (t.pieces.fits hw.room q.1 q.2.1) q.2.2 =
      some ((t.pieces.equiv q).2.2.1, (t.pieces.equiv q).2.2.2.val) := by
  unfold Dimensions.position
  rw [← t.coordinate_equiv hw q]
  rcases t.post.unit_cases D.zpos q with h | ⟨i, b, rfl⟩
  · let a : outer S t.rows D.z := ⟨q, h⟩
    obtain ⟨⟨⟨i, b⟩, k⟩, he⟩ := (Exterior.point t.loc t.lane D.b).surjective (t.exposed a)
    have hu : t.pieces.equiv q = t.endpoint i b k :=
      (t.post.pieces_outer _ _ _ _ a).trans (congrArg (extendR _ _) he.symm)
    have hl : t.loc i b = (q.1, q.2.1) := (congrArg (fun j => (j.1, j.2.1)) hu).symm
    have hm := (hs q.1 q.2.1 _ _ b k).mpr ⟨i, hl, rfl, rfl⟩
    rw [hu, hm]
    have ho := hc.point_slot t.inject_names i b k
    rw [hl] at ho
    exact congrArg some (Prod.ext (congrArg (fun a => Fin.natAdd _ (t.lane a i))
      (congrArg Prod.fst hl.symm)) ho.symm)
  · have hu : t.pieces.equiv (t.post.unitOf D.zpos i b) =
        extendL _ _ (t.inner.point (i, b)) := t.post.pieces_inner ..
    rw [hu]
    have hm := t.unmarked hw hs (t.inner.point (i, b))
    change s (t.post.unitOf D.zpos i b).1 (t.post.unitOf D.zpos i b).2.1 _ = none at hm
    rw [hm]
    change ((S.pattern t.rows (t.post.span i b).1).inner (t.post.stub i b)).map _ = _
    rw [t.post.inner_spec D.zpos]
    exact congrArg some (Prod.ext rfl (t.post.channels_prior D.zpos i b).symm)

end Assignment
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Coloring PackRows Classical

variable {F : Type} {x y : Wire}

namespace Dimensions
variable (D : Dimensions) (S : Scheme F)

def lookupSlot (P : Assembly.Pattern F S.d S.k S.e) (a : D.Source) (s : Fin (D.PortCount S)) (k : ℕ) : ℕ :=
  if hh : Fintype.card (Parts.Unit P D.z) ≤ D.u then
    if h : ∃ i, D.position (S := S) P a hh i = some (s, k) then
      (Parts.number P D.z hh h.choose).val else 0
  else 0

def describe (label : B S.h → B S.ℓ) (src : B S.h → D.Source) :
    PackRows.Descriptor (2 ^ S.h) (D.PortCount S) S.ℓ where
  len j := Fin.append (S.decode (label j)).innerCount (Exterior.countAt D (src j))
  label j := keys _ (label j)
  slot j := D.lookupSlot S (S.decode (label j)) (src j)

end Dimensions

namespace Assignment
variable [Field F] {D : Dimensions} {S : Scheme F} {G : Diagram F x y}
    (t : Assignment D S G) (hw : t.Fits) {src : B S.m → B S.h → D.Source}
    (hs : t.Registered hw src) (hc : Exterior.Accurate D t.loc t.lane src)

include hc in
theorem describe_len (i : B S.m) :
    (D.describe S (t.rows i).2 (src i)).len = t.inventory i := by
  funext j k
  change Fin.append (S.decode ((t.rows i).2 j)).innerCount (Exterior.countAt D (src i j)) k =
    Fin.append (t.inner.inventory i j) (t.outerCount i j) k
  induction k using Fin.addCases with
  | left k => rw [Fin.append_left, Fin.append_left]; exact (t.post.channels_count D.zpos i j k).symm
  | right k => rw [Fin.append_right, Fin.append_right]; exact hc.countAt t.inject_names i j k

include hs hc in
theorem describe_slot (i : B S.m) (j : B S.h) (s : Fin (D.PortCount S))
    (k : Fin (t.inventory i j s)) :
    (D.describe S (t.rows i).2 (src i)).slot j s k.val = (t.index hw i j ⟨s, k⟩).val := by
  let P := pattern S t.rows i j
  let e := t.pieces.locate i j
  have hh : Fintype.card (Parts.Unit P D.z) ≤ D.u := t.pieces.fits hw.room i j
  have ok (a : Parts.Unit P D.z) :
      D.position (S := S) P (src i j) hh a = some (s, k.val) ↔ e a = ⟨s, k⟩ := by
    have he := t.position_eq hw hs hc ⟨i, j, a⟩
    change D.position P (src i j) hh a = some ((e a).1, (e a).2.val) at he
    rw [he, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg (t.inventory i j) h₁)).mpr h₂)
    · intro h; rw [h]; exact ⟨rfl, rfl⟩
  have found : ∃ a, D.position (S := S) P (src i j) hh a = some (s, k.val) :=
    ⟨e.symm ⟨s, k⟩, (ok _).mpr (e.apply_symm_apply _)⟩
  change D.lookupSlot S P (src i j) s k.val = _
  rw [Dimensions.lookupSlot, dite_eq_left hh, dite_eq_left found, e.eq_symm_apply.mpr ((ok _).mp found.choose_spec)]
  rfl

end Assignment
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Recipe
variable {F : Type} [Field F] (P : Recipe F) (w J z R Q V d T : ℕ)
    (hQ : 0 < Q * J) (hV : 0 < V * J) (hh : Q * J ≤ P.blocks R J + 1)
    (hz : 0 < z) (hv : 2 ^ (V * J) ∣ z)

private theorem two_half (i : ℕ) (hi : 0 < i) : 2 * 2 ^ (i - 1) = 2 ^ i := by
  rw [← pow_succ', Nat.sub_add_cancel hi]

def dimensions : Dimensions where
  h := P.blocks R J
  b := P.b ^ J
  q := 2 ^ (Q * J)
  u := 2 ^ (Q * J - 1) * P.b ^ J
  r := V * J - 1
  p := z / 2 ^ (V * J)
  K := 512 * T / (2 ^ (V * J - 1) * w) + 1
  d := d
  n := 2 ^ (P.blocks R J + 1 - Q * J)
  a := 3 * w
  e := 2 * w
  width := by rw [← mul_assoc, two_half _ hQ]
  cover := by rw [← pow_add, Nat.sub_add_cancel hh, pow_succ']
  bpos := pow_pos P.b_pos _
  qpos := Nat.two_pow_pos _
  ppos := Nat.div_pos (Nat.le_of_dvd hz hv) (by rw [← two_half _ hV]; positivity)

theorem dimensions_z : ((dimensions P w J z R Q V d T hQ hV hh hz hv)).z = z := by
  change 2 * 2 ^ (V * J - 1) * (z / 2 ^ (V * J)) = z
  rw [two_half _ hV, Nat.mul_div_cancel' hv]

theorem dimensions_copies : ((dimensions P w J z R Q V d T hQ hV hh hz hv)).copies = P.batch R J z := by
  unfold Dimensions.copies
  rw [dimensions_z]
  rfl

theorem dimensions_rows : 2 * ((dimensions P w J z R Q V d T hQ hV hh hz hv)).v = 2 ^ (V * J) := two_half _ hV

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Recipe
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
open Packing Coloring PackRows Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F} {G : Diagram F x y}
  (t : Assignment D S G) (hw : t.Fits)

theorem owner_location {i : D.Addr} {j : Stack.Outer x y}
    (h : (t.descriptor hw).owner i = some j) :
    ∃ (r : PortRows t.inventory D.u) (s : Cell D.h), (t.layout hw).portLoc r = i ∧
      (t.loc j s).1 = r.1 ∧ r.2.1 = Fin.natAdd (2 * 2 ^ S.d) (t.lane r.1 j) := by
  obtain ⟨s, hs⟩ := ((t.descriptor hw).owner_eq i j).mp h
  let e := t.endpoint j s ⟨0, D.bpos⟩
  let r := portRow t.inventory D.u e
  have he : (t.layout hw).portLoc r = i :=
    ((t.layout hw).locate e).symm.trans ((t.placement hw j s _).1.trans hs)
  exact ⟨r, s, he, rfl, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Packing Coloring PackRows Assembly
open scoped Classical

variable {F X Z : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F} {G : Diagram F x y}

omit [Field F] in
private theorem lane_eq (j : Fin (D.PortCount S)) (c : Fin D.d) :
    D.exteriorLane S j = some c ↔ j = Fin.natAdd (2 * 2 ^ S.d) c := by
  unfold Dimensions.exteriorLane
  split_ifs <;> simp [Fin.ext_iff] <;> omega

theorem Screen.observed (Q : Screen D S x y X) (t : Assignment D S G) (hw : t.Fits) (hc : D.CodeFits S)
    {user : D.Extras Z} {sd : B S.m → Z → Bool} {ext : B S.m → Fin D.d → D.Names → Bool}
    {rows : B S.m → B S.h → D.Source} (registered : t.Registered hw rows)
    (flags : ∀ i, user (sd i) = Exterior.program D (rows i))
    (name : ∀ j s, ext (t.loc j s).1 (t.lane (t.loc j s).1 j) = Q.names j)
    (v : X → Bool) (h : t.Observed hw hc user sd ext (v ∘ Q.tape)) : Q.Flags t hw hc v := by
  let pos := (t.layout hw).portLoc
  let bit i b := (v ∘ Q.tape) (D.userBit S i b)
  let ord (r : PortRows t.inventory D.u) := r.2.2.castLE (ports_le hw.position r.1 r.2.1)
  have get (r : PortRows t.inventory D.u) (c : Fin D.d) (he : r.2.1 = Fin.natAdd (2 * 2 ^ S.d) c) b :
      bit (pos r) b = Exterior.program D (rows r.1) c (ord r) b := by
    unfold bit pos Dimensions.userBit
    rw [h.flags, (lane_eq _ _).mpr he, Option.elim_some, flags]
  refine ⟨h.moves, h.format, h.head, ?_, ?_⟩
  · intro i
    change Exterior.flag (bit i (.inl ())) _ = _
    cases hi : (t.descriptor hw).owner i with
    | none =>
      have inactive : bit i (.inl ()) = false := by
        by_cases hp : i ∈ Set.range pos
        · obtain ⟨r, rfl⟩ := hp
          cases hl : D.exteriorLane S r.2.1 with
          | none =>
            exact (h.flags r _).trans (by rw [hl]; rfl)
          | some c =>
            have he := (lane_eq _ _).mp hl
            rw [get r c he, t.program_active hw registered r c (ord r) he rfl]
            exact congrArg Option.isSome hi
        · exact h.flags_off _ hp _
      rw [inactive]; rfl
    | some j =>
      obtain ⟨r, s, hp, hl, he⟩ := t.owner_location hw hi
      subst i
      have active : bit (pos r) (.inl ()) = true := by
        rw [get r _ he, t.program_active hw registered r _ (ord r) he rfl, hi]; rfl
      rw [active]
      apply congrArg some
      funext b
      rw [h.name, Dimensions.extNames, (lane_eq _ _).mpr he, Option.elim_some]
      simpa only [hl] using congrFun (name j s) b
  · intro i j hi q
    obtain ⟨r, _, rfl, _, he⟩ := t.owner_location hw hi
    change Exterior.decode (fun b => bit (pos r) (.inr (q, b))) = _
    simp_rw [get r _ he]
    rw [t.program_addr hw registered r _ (ord r) he rfl q hi, Exterior.decode_encode]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Coloring Classical

variable {F Z : Type} {x y : Wire} {D : Dimensions} {S : Scheme F} {A : Format}

structure View (D : Dimensions) (S : Scheme F) (x y : Wire) (A : Format) (Z : Type) where
  names : Stack.Outer x y ↪ (D.Names → Bool)
  rows : S.format.pins → A.pins ⊕ Bool
  short : B S.m → Z → A.pins ⊕ Bool
  long : B S.m → Fin D.d → D.Names → A.pins ⊕ Bool
  pattern : (Z → Bool) → B S.h → B S.ℓ
  source : (Z → Bool) → B S.h → D.Source

namespace View
variable (V : View D S x y A Z)

def record (a : A.obj) (i : B S.m) : Z → Bool := Sum.elim (A.code a) id ∘ V.short i
def origins (a : A.obj) (i : B S.m) (b : Fin D.d) := Sum.elim (A.code a) id ∘ V.long i b

def code : D.Description S Z := fun t => D.describe S (V.pattern t) (V.source t)
def user : D.Extras Z := fun t => Exterior.program D (V.source t)

variable [Field F] {G : Diagram F x y}

structure Valid (t : Assignment D S G) (hw : t.Fits) (a : A.obj) : Prop where
  rows : S.format.code t.rows = Sum.elim (A.code a) id ∘ V.rows
  label : ∀ i, V.pattern (V.record a i) = (t.rows i).2
  source : t.Registered hw (V.source ∘ V.record a)
  name : ∀ j s, V.origins a (t.loc j s).1 (t.lane (t.loc j s).1 j) = V.names j

end View
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Filter

variable {F : Type} [Field F] {x y : Wire}

def Dimensions.shortBudget (D : Dimensions) (M e J : ℕ) := M * 2 ^ D.h * 2 ^ (e * J)
def Dimensions.longBudget (D : Dimensions) (M c R J w : ℕ) := M * 2 ^ (D.h - R * J) * 2 ^ (c * J) * w

structure Transfer (G : Diagram F x y) (D : Dimensions) (M C c e R J w : ℕ) where
  start : Snapshot.{1} F (copies x D.copies) (copies y D.copies)
  stop : Snapshot.{1} F (copies x D.copies) (copies y D.copies)
  scale : ℕ
  size : ℕ
  labels : Finset (Table F)
  few : labels.card ≤ 2 ^ (w / 4)
  small : ∀ a ∈ labels, Processor.arity a ≤ w / 4
  transfer : Transforms F scale (Allowed F w ∪ (labels : Set (Table F))) start stop size
  first : start.state
  code : start.port.obj
  encoded : ∀ a b, start.encode first a b = code
  power : start.eval first = MatrixExponent.power G.eval D.copies
  cost : size + start.port.width + stop.port.width ≤
    D.shortBudget M e J + D.longBudget M c R J w
  scheme : Scheme F
  hosts : 2 ^ scheme.m * 2 ^ (R * J) ≤ M * 2 ^ D.h * 2 ^ (c * J)
  blocks : scheme.h ≤ (R + c) * J
  lanes : scheme.d ≤ c * J
  tag : scheme.ℓ ≤ 2 ^ (e * J)
  Z : Type
  [finite : Fintype Z]
  bits : Fintype.card Z ≤ 2 ^ (e * J)
  view : View D scheme x y stop.port Z
  correct : ∀ i a b, ∃ t : Assignment D scheme G,
    (t.state.X : ℝ) ≤ C * (D.copies : ℝ) * ((1 / 2 : ℝ) ^ J * M + (wd x + wd y : ℕ)) ∧
    (∀ u v, t.state.load u v ≤ (2 ^ (c * J) * D.b * D.z : ℕ)) ∧
    stop.eval i a b = t.state.diagram.eval a b ∧ ∀ hw, view.Valid t hw (stop.encode i a b)

instance proofInstance060_1 : ProjectionType (@Transfer.finite) := @Transfer.finite

def Encoded (F : Type) [Field F] : Prop :=
  ∃ (P : Recipe F) (C c d : ℕ), d ≤ c ∧
    ∀ Q R V : ℕ, c + 2 ≤ Q → Q + 2 * c + 10 ≤ R → R + c + 5 ≤ V →
      ∃ e : ℕ, ∀ B : ℕ, 100 * (1 + P.b + V + e) ≤ B →
        ∀ᶠ J : ℕ in atTop,
          ∀ (w z T : ℕ) (hQ : 0 < Q * J) (hV : 0 < V * J) (hh : Q * J ≤ P.blocks (R + J) J + 1)
            (hz : 0 < z) (hv : 2 ^ (V * J) ∣ z),
          2 ^ (B * J) ≤ w → w ≤ 2 ^ (2 * B * J) →
          16 * (2 ^ (Q * J) * P.b ^ J) * z ≤ w → w ≤ 32 * (2 ^ (Q * J) * P.b ^ J) * z →
          ∀ (x y : Wire) (G : Diagram F x y) (M : ℕ), Nonempty G.V → G.Trivalent →
            Fintype.card G.V + wd x + wd y ≤ M → 2 ^ w ≤ M →
            (M : ℝ) ≤ (2 ^ w : ℕ) ^ (21 / 20 : ℝ) →
            let D := P.dimensions w J z (R + J) Q V (2 ^ (d * J)) T hQ hV hh hz hv
            Nonempty (Transfer G D M C c e R J w)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.View

open Assembly Coloring PackRows Classical

variable {F Z : Type} [Field F] {x y : Wire} {D : Dimensions} {S : Scheme F} {A : Format}
    (V : View D S x y A Z) {G : Diagram F x y} (t : Assignment D S G) (hw : t.Fits)

abbrev form (A : Format) (D : Dimensions) (x y : Wire) :=
  A.pair (.wire (.pair (copies x D.copies) (copies y D.copies)))

def screen : Screen D S x y ((form A D x y).pins ⊕ D.Decisions S) where
  source i := .inl (.inr (Stack.strips D.h D.b D.z x y ((i.1, i.2.1), i.2.2)))
  tape := Sum.inr
  names := V.names

def display (hn : D.CodeFits S) (a : A.obj) :=
  D.decideRows S hn V.code V.user (V.record a) t.rows (V.origins a)
    t.inventory hw.position hw.reserve

theorem lengths {a : A.obj} (he : V.Valid t hw a) (i : B S.m) :
    (V.code (V.record a i)).len = t.inventory i := by
  rw [code, he.label]
  exact t.describe_len (t.accurate hw he.source) i

theorem flags (hn : D.CodeFits S) (a : (form A D x y).obj) (he : V.Valid t hw a.1) :
    V.screen.Flags t hw hn (Sum.elim ((form A D x y).code a) (V.display t hw hn a.1)) := by
  have hl (i) : (V.code (V.record a.1 i)).label = labels S t.rows i := by
    rw [code, he.label]
    rfl
  have hx i j u (k : Fin (t.inventory i j u)) :
      (V.code (V.record a.1 i)).slot j u k.val = (t.index hw i j ⟨u, k⟩).val := by
    rw [code, he.label]
    exact t.describe_slot hw he.source (t.accurate hw he.source) i j u k
  have ok := t.observed hw hn V.user (V.record a.1) (V.origins a.1) V.code
    (V.lengths t hw he) hl hx
  exact V.screen.observed t hw hn he.source (fun _ => rfl) he.name _ ok

theorem supplied (a : (form A D x y).obj) (b : D.Decisions S → Bool) :
    V.screen.supplied t (Sum.elim ((form A D x y).code a) b) =
      t.post.toPresentation.exterior a.2.1 a.2.2 := by
  funext i
  obtain ⟨⟨⟨⟨j, r⟩, k⟩, s⟩, rfl⟩ := (Exterior.ports t.post).surjective i
  rw [V.screen.supplied_at]
  exact (t.post.toPresentation.exterior_boundary a.2.1 a.2.2
    (Stack.strips D.h D.b D.z x y (((j, r), k), s))).symm

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.View
end
end

section
universe u

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open MvPolynomial IsLocalRing

variable {K E : Type*} [Field K] [Field E] {ι : Type}

theorem valuation_place (φ : K →+* E) (v : ι → E) (x : ι → K)
    (h : ∀ p : MvPolynomial ι K, eval₂ φ v p = 0 → eval x p = 0) :
    ∃ (V : ValuationSubring E) (f : K →+* V) (u : ι → V),
      (∀ a, (f a : E) = φ a) ∧ (∀ i, (u i : E) = v i) ∧
      (∀ i, residue V (u i) = residue V (f (x i))) := by
  let e := eval₂Hom φ v
  let I := Ideal.map e.rangeRestrict (RingHom.ker (eval x))
  have hI : I ≠ ⊤ := by
    intro he
    have h₁ : (1 : e.range) ∈ I := by rw [he]; exact Submodule.mem_top
    obtain ⟨p, hp, hp'⟩ := (Ideal.mem_map_iff_of_surjective _ e.rangeRestrict_surjective).mp h₁
    change eval x p = 0 at hp
    have he' : e p = 1 := congrArg Subtype.val hp'
    have hz := h (p - 1) (by change e (p - 1) = 0; rw [map_sub, map_one, he', sub_self])
    simp [hp] at hz
  obtain ⟨V, hV, hnon⟩ := I.image_subset_nonunits_valuationSubring hI
  let ev : MvPolynomial ι K →+* V := (Subring.inclusion hV).comp e.rangeRestrict
  refine ⟨V, ev.comp C, fun i => ev (X i), ?_, ?_, ?_⟩
  · intro a
    change eval₂ φ v (C a) = _
    simp
  · intro i
    change eval₂ φ v (X i) = _
    simp
  · intro i
    let p := X i - C (x i)
    have hp : p ∈ RingHom.ker (eval x) := by simp [p]
    have hz : (ev p : E) ∈ (V.nonunits : Set E) := hnon ⟨e.rangeRestrict p, Ideal.mem_map_of_mem _ hp, rfl⟩
    rw [← V.image_maximalIdeal] at hz
    obtain ⟨z, hz, he⟩ := hz
    have hz' : residue V (ev p) = 0 := by
      rw [← Subtype.ext he]
      exact (residue_eq_zero_iff _).mpr hz
    simpa only [p, map_sub, sub_eq_zero, RingHom.comp_apply] using hz'

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral Set
open scoped NNReal

variable {F : Type} [Field F] {A B : Tensor F (Fin 3)} {a b : ℝ}

private theorem large_power {u v : ℝ} (hu : 0 < u) (hv : u < v) (C : ℝ) :
    ∃ n : ℕ, C * u ^ n < v ^ n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div hu).mpr hv)
  rw [div_pow, lt_div_iff₀ (pow_pos hu _)] at hn
  exact ⟨n, hn⟩

private theorem compact_max {P : Set (Tensor F (Fin 3) → ℝ≥0)}
    (hc : IsCompact P) (hn : P.Nonempty) (hs : P ⊆ Spectrum.points (Tensor F (Fin 3)))
    (A : Tensor F (Fin 3)) :
    ∃ f : Point F, Monotone f ∧ ⇑f ∈ P ∧ ∀ g : Point F, ⇑g ∈ P → (g A : ℝ) ≤ f A := by
  obtain ⟨u, hu, hh⟩ := hc.exists_isMaxOn hn (continuous_apply A).continuousOn
  obtain ⟨f, hf, rfl⟩ := hs hu
  exact ⟨f, hf, hu, fun g hg => NNReal.coe_le_coe.mpr (hh hg)⟩

theorem detector (ha : 0 < a) (hl : ∀ n r : ℕ, A ^ n ≤ (r : Tensor F (Fin 3)) → a ^ n ≤ r) :
    ∃ f : Point F, Monotone f ∧ a ≤ (f A : ℝ) := by
  obtain ⟨g, hg, _⟩ := maximum_score F 0 0 0
  obtain ⟨f, hf, _, hmax⟩ := compact_max (Spectrum.compact_points Tensor.exists_bound)
    ⟨g, g, hg, rfl⟩ Set.Subset.rfl A
  have hA : A ≠ 0 := by
    intro he
    have := hl 1 0 (by simp [he])
    simp at this
    linarith
  have hf₁ : 1 ≤ (f A : ℝ) := by
    have he := hf (Tensor.one_le A hA)
    rw [map_one] at he
    exact_mod_cast he
  refine ⟨f, hf, ?_⟩
  by_contra! hlt
  obtain ⟨n, hn⟩ := large_power (zero_lt_one.trans_le hf₁) hlt 3
  let r := ⌈2 * (f A : ℝ) ^ n⌉₊
  have hrr := one_le_pow₀ (n := n) hf₁
  have hlo : (f A : ℝ) ^ n < r := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  have hhi : (r : ℝ) < a ^ n := lt_trans (Nat.ceil_lt_add_one (by positivity)) (by linarith)
  have hr : 0 < (r : ℝ) := (by positivity : 0 ≤ (f A : ℝ) ^ n).trans_lt hlo
  have hne : (r : Tensor F (Fin 3)) ≠ 0 := by
    intro he
    have hh : r ≤ 0 := (Tensor.natCast_le_iff (K := F) (S := Fin 3) r 0).mp (by simp [he])
    exact hr.not_ge (by exact_mod_cast hh)
  have hp (g : Point F) (hg : Monotone g) : g (A ^ n) < g (r : Tensor F (Fin 3)) := by
    rw [map_pow, map_natCast]
    exact_mod_cast (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hmax g ⟨g, hg, rfl⟩) n).trans_lt hlo
  obtain ⟨C, hC⟩ := Spectrum.strictComparison Tensor.add_le_add_right Tensor.mul_le_mul_left
    Tensor.zero_le Tensor.one_le Tensor.exists_bound hne hp
  obtain ⟨m, hm⟩ := large_power hr hhi C
  have he := hl (n * m) (C * r ^ m) (by rw [pow_mul, Nat.cast_mul, Nat.cast_pow]; exact hC m)
  rw [pow_mul, Nat.cast_mul, Nat.cast_pow] at he
  exact hm.not_ge he

theorem simultaneous (ha : 0 < a) (hb : 0 < b)
    (hmax : ∀ f : Point F, Monotone f → (f B : ℝ) ≤ b)
    (hl : ∀ m n r : ℕ, (A * B ^ m) ^ n ≤ (r : Tensor F (Fin 3)) → (a * b ^ m) ^ n ≤ r) :
    ∃ f : Point F, Monotone f ∧ a ≤ (f A : ℝ) ∧ (f B : ℝ) = b := by
  have hpoint (m : ℕ) : ∃ f : Point F, Monotone f ∧ a ≤ (f A : ℝ) ∧
      a * b ^ m ≤ (f A : ℝ) * (f B : ℝ) ^ m := by
    obtain ⟨f, hf, he⟩ := detector (by positivity) (hl m)
    simp only [f.map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow] at he
    refine ⟨f, hf, ?_, he⟩
    apply le_of_mul_le_mul_right _ (pow_pos hb m)
    exact he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hmax f hf) _) (by positivity))
  let P := Spectrum.points (Tensor F (Fin 3)) ∩ {g | a ≤ (g A : ℝ)}
  have hc : IsCompact P := (Spectrum.compact_points Tensor.exists_bound).inter_right
    (isClosed_le continuous_const (by fun_prop))
  obtain ⟨g, hg, hg', he⟩ := hpoint 1
  obtain ⟨f, hf, hf', hm⟩ := compact_max hc ⟨g, ⟨g, hg, rfl⟩, hg'⟩ inter_subset_left B
  refine ⟨f, hf, hf'.2, le_antisymm (hmax _ hf) ?_⟩
  by_contra! hlt
  have hpos : 0 < (f B : ℝ) := by
    have hh : 0 < (g A : ℝ) * (g B : ℝ) := by rw [pow_one, pow_one] at he; exact (mul_pos ha hb).trans_le he
    exact (pos_of_mul_pos_right hh (by positivity)).trans_le (hm g ⟨⟨g, hg, rfl⟩, hg'⟩)
  obtain ⟨R, hR⟩ := Tensor.exists_bound A
  obtain ⟨m, hh⟩ := large_power hpos hlt (R / a)
  obtain ⟨g, hg, hg', he⟩ := hpoint m
  have hg₁ : (g A : ℝ) ≤ R := by exact_mod_cast (show g A ≤ R by simpa using hg hR)
  have hg₂ := hm g ⟨⟨g, hg, rfl⟩, hg'⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ ha, mul_comm (b ^ m)] at hh
  exact hh.not_ge (he.trans (mul_le_mul hg₁ (pow_le_pow_left₀ (by positivity) hg₂ _) (by positivity)
    (by positivity)))

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Border
open MvPolynomial IsLocalRing

variable {K : Type u} {E : Type*} [Field K] [Field E] {i j k r : ℕ}

private abbrev Param (i j k r : ℕ) := Fin r × (Pos i k ⊕ Pos k j ⊕ Pos i j)

private def generic (K : Type*) [Field K] (i j k r : ℕ) :
    Coordinates i j k → MvPolynomial (Param i j k r) K := fun t =>
  ∑ l, X (l, .inl t.1) * X (l, .inr (.inl t.2.1)) * X (l, .inr (.inr t.2.2))

private theorem generic_mem (g : MvPolynomial (Param i j k r) K →+* E) :
    (fun t => g (generic K i j k r t)) ∈ rankSet E i j k r := by
  refine ⟨fun l x => g (X (l, .inl x)), fun l y => g (X (l, .inr (.inl y))),
    fun l z => g (X (l, .inr (.inr z))), fun x y z => ?_⟩
  simp only [generic, map_sum, map_mul]

private theorem generic_identity {p : MvPolynomial (Coordinates i j k) K}
    (hp : eval₂ C (generic K i j k r) p = 0)
    (φ : K →+* E) {v : Coordinates i j k → E} (hv : v ∈ rankSet E i j k r) :
    eval₂ φ v p = 0 := by
  obtain ⟨a, b, c, h⟩ := hv
  let g := eval₂Hom φ (fun t : Param i j k r => Sum.elim (a t.1) (Sum.elim (b t.1) (c t.1)) t.2)
  have hg : (fun t => g (generic K i j k r t)) = v := by
    funext t
    simpa [generic, g] using h t.1 t.2.1 t.2.2
  have he := congrArg g hp
  rwa [hom_eval₂, hg, show g.comp C = φ from eval₂Hom_comp_C _ _, map_zero] at he

theorem identity_of_rank [Infinite K] {p : MvPolynomial (Coordinates i j k) K}
    (hp : ∀ v ∈ rankSet K i j k r, eval v p = 0)
    (φ : K →+* E) {v : Coordinates i j k → E} (hv : v ∈ rankSet E i j k r) :
    eval₂ φ v p = 0 := by
  apply generic_identity _ φ hv
  apply MvPolynomial.funext
  intro x
  rw [map_zero, hom_eval₂, show (eval x).comp C = RingHom.id K from eval₂Hom_comp_C _ _]
  exact hp _ (generic_mem (eval x))

theorem integral_model {x : Coordinates i j k → K} (hx : ZClosure (rankSet K i j k r) x) :
    ∃ (L : Type u) (_ : Field L) (V : ValuationSubring L) (f : K →+* V)
      (v : Coordinates i j k → V),
      (fun t => (v t : L)) ∈ rankSet L i j k r ∧ ∀ t, residue V (v t) = residue V (f (x t)) := by
  let S := MvPolynomial (Param i j k r) K
  let L := FractionRing S
  let g := algebraMap S L
  let y t := g (generic K i j k r t)
  have he (p) (hp : eval₂ (g.comp C) y p = 0) : eval x p = 0 := by
    apply hx
    have hg : eval₂ C (generic K i j k r) p = 0 := by
      apply IsFractionRing.injective S L
      rw [map_zero, hom_eval₂]
      exact hp
    exact fun _ hv => generic_identity hg (RingHom.id K) hv
  obtain ⟨V, f, v, _, hv, hv'⟩ := valuation_place (g.comp C) y x he
  exact ⟨L, inferInstance, V, f, v, by simpa only [hv] using generic_mem g, hv'⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Border
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Border
open IsLocalRing MvPolynomial

variable {i j k r : ℕ}

def shear {R : Type*} [CommRing R] (u : Finset (Pos i j)) (o : Pos i j)
    (d : Pos i j → R) (v : Coordinates i j k → R)
    (a : Fin i → R) (b : Fin j → R) (c : Pos i j → R) : Coordinates i j k → R :=
  fun (x, y, z) => if z ∈ u then a x.1 * b y.2 * c z * (v (x, y, z) - d z * v (x, y, o)) else 0

private theorem map_shear {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : Finset (Pos i j)) (o : Pos i j) (d : Pos i j → R) (v : Coordinates i j k → R)
    (a : Fin i → R) (b : Fin j → R) (c : Pos i j → R) :
    φ ∘ shear u o d v a b c = shear u o (φ ∘ d) (φ ∘ v) (φ ∘ a) (φ ∘ b) (φ ∘ c) := by
  funext t
  simp only [shear, Function.comp_apply, apply_ite φ, map_mul, map_sub, map_zero]

variable {K : Type u} [Field K] {L : Type*} [Field L] {u : Finset (Pos i j)}

private theorem pivot (V : ValuationSubring L) (hu : u.Nonempty)
    {v : Coordinates i j k → L} (hv : v ∈ rankSet L i j k (r + 1)) :
    ∃ o ∈ u, ∃ d : Pos i j → V, d o = 1 ∧ ∀ a b c,
      shear u o (fun z => (d z : L)) v a b c ∈ rankSet L i j k r := by
  classical
  obtain ⟨A, B, C, h⟩ := hv
  obtain ⟨o, ho, hmax⟩ := u.exists_max_image (fun z => V.valuation (C 0 z)) hu
  have hd (z : Pos i j) : ∃ e : V, (z = o → e = 1) ∧ (z ∈ u → (e : L) * C 0 o = C 0 z) := by
    by_cases he : z = o
    · exact ⟨1, fun _ => rfl, fun _ => by simp [he]⟩
    by_cases hz : z ∈ u
    · obtain ⟨e, h'⟩ := (V.valuation_le_iff _ _).mp (hmax z hz)
      exact ⟨e, fun h => (he h).elim, fun _ => h'⟩
    · exact ⟨0, fun h => (he h).elim, fun h => (hz h).elim⟩
  choose d h₁ h₂ using hd
  refine ⟨o, ho, d, h₁ o rfl, fun a b c => ?_⟩
  let C' l z := if z ∈ u then c z * (C l z - (d z : L) * C l o) else 0
  refine ⟨fun l x => a x.1 * A l.succ x, fun l y => b y.2 * B l.succ y,
    fun l z => C' l.succ z, fun x y z => ?_⟩
  by_cases hz : z ∈ u
  swap; · simp [C', shear, hz]
  let f l := a x.1 * A l x * (b y.2 * B l y) * C' l z
  have hf : f 0 = 0 := by simp [f, C', hz, h₂ z hz]
  change ∑ l : Fin r, f l.succ = _
  rw [← zero_add (∑ l : Fin r, f l.succ), ← hf, ← Fin.sum_univ_succ]
  simp only [shear, hz, ↓reduceIte, ← h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  simp only [f, C', hz, ↓reduceIte]
  ring

theorem shear_identity [Infinite K] {v : Coordinates i j k → K}
    (hv : ZClosure (rankSet K i j k (r + 1)) v) (hu : u.Nonempty) :
    ∃ o ∈ u, ∃ (E : Type u) (_ : Field E) (φ : K →+* E) (d : Pos i j → E), d o = 1 ∧
      ∀ (a : Fin i → K) (b : Fin j → K) (c : Pos i j → K) (p : MvPolynomial (Coordinates i j k) K),
        (∀ x ∈ rankSet K i j k r, eval x p = 0) →
        eval₂ φ (shear u o d (φ ∘ v) (φ ∘ a) (φ ∘ b) (φ ∘ c)) p = 0 := by
  obtain ⟨L, _, V, g, w, hw, he⟩ := integral_model hv
  obtain ⟨o, ho, d, hd, h⟩ := pivot V hu hw
  let π := residue V
  let e : V →+* L := V.toSubring.subtype
  refine ⟨o, ho, ResidueField V, inferInstance, π.comp g, π ∘ d, by simp [hd], ?_⟩
  intro a b c p hp
  let y := shear u o d w (g ∘ a) (g ∘ b) (g ∘ c)
  have hy : eval₂ g y p = 0 := by
    apply Subtype.ext
    change e (eval₂ g y p) = e 0
    rw [map_zero, eval₂_comp_left]
    apply identity_of_rank hp
    unfold y
    rw [map_shear]
    exact h _ _ _
  have hπ := congrArg π hy
  rw [map_zero, eval₂_comp_left] at hπ
  unfold y at hπ
  rw [map_shear, show π ∘ w = (π.comp g) ∘ v from funext he] at hπ
  exact hπ

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Border
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Border
open MvPolynomial

variable {i j k r : ℕ} {K E : Type*} [Field K] [Field E]

private def scale {R : Type*} [One R] {n : ℕ} (o : Fin n) (t : R) (x : Fin n) : R :=
  if x = o then 1 else t

private def factor {R : Type*} [Monoid R] (o : Pos i j) (t : R) (x : Pos i j) : R :=
  scale o.1 t x.1 * scale o.2 t x.2

private def path {R : Type*} [CommRing R] (u : Finset (Pos i j)) (o : Pos i j)
    (d : Pos i j → R) (v : Coordinates i j k → R) (t : R) : Coordinates i j k → R :=
  fun (x, y, z) => if z ∈ u then v (x, y, z) - factor o t z * d z * v (x, y, o) else 0

private theorem shear_path (φ : K →+* E) (w : Fin i → Fin j → Fin k → K)
    (u : Finset (Pos i j)) (o : Pos i j) (d : Pos i j → E) {t : K} (ht : t ≠ 0) :
    shear u o d (φ ∘ coefficients w) (φ ∘ scale o.1 t⁻¹) (φ ∘ scale o.2 t⁻¹)
        (φ ∘ factor o t) = path u o d (φ ∘ coefficients w) (φ t) := by
  funext ⟨x, y, z⟩
  have hmap (p : Pos i j) : factor o (φ t) p = φ (factor o t p) := by
    simp only [factor, scale, map_mul, apply_ite φ, map_one]
  have he (p : Pos i j) :
      scale o.1 t⁻¹ x.1 * scale o.2 t⁻¹ y.2 * factor o t p * coefficients w (x, y, p) =
        coefficients w (x, y, p) := by
    by_cases h : x.1 = p.1 ∧ x.2 = y.1 ∧ y.2 = p.2
    · rw [h.1, h.2.2, factor, mul_mul_mul_comm]
      have hcancel {n : ℕ} (a b : Fin n) : scale a t⁻¹ b * scale a t b = 1 := by
        unfold scale
        split <;> simp [ht]
      rw [hcancel, hcancel, one_mul, one_mul]
    · simp [coefficients, h]
  have hz := congrArg φ (he z)
  have ho := congrArg φ (he o)
  simp only [show factor o t o = 1 by simp [factor, scale], mul_one, map_mul] at ho
  simp only [map_mul] at hz
  by_cases h : z ∈ u
  · simp only [shear, path, h, ↓reduceIte, Function.comp_apply, hmap]
    linear_combination hz - φ (factor o t z) * d z * ho
  · simp [shear, path, h]

private theorem path_zero (φ : K →+* E) (w : Fin i → Fin j → Fin k → K)
    (u : Finset (Pos i j)) (o : Pos i j) (d : Pos i j → E) (hd : d o = 1) :
    path u o d (φ ∘ coefficients w) 0 = φ ∘ coefficients (mask w (u.erase o)) := by
  funext ⟨x, y, z⟩
  have hscale : factor o (0 : E) z = if z = o then 1 else 0 := by
    simp only [factor, scale, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul]
  have hmask : coefficients (mask w (u.erase o)) (x, y, z) =
      if z ∈ u.erase o then coefficients w (x, y, z) else 0 := by
    by_cases h : x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2
    · simp [coefficients, mask, h.1, h.2.1, h.2.2]
    · simp [coefficients, h]
  simp only [path, Function.comp_apply, hscale, hmask, Finset.mem_erase]
  by_cases he : z = o
  · simp [he, hd]
  · simp [he, apply_ite φ]

private theorem path_identity [Infinite K] (φ : K →+* E) (v : Coordinates i j k → E)
    (u : Finset (Pos i j)) (o : Pos i j) (d : Pos i j → E) (p : MvPolynomial (Coordinates i j k) K)
    (h : ∀ t : K, t ≠ 0 → eval₂ φ (path u o d v (φ t)) p = 0) :
    eval₂ φ (path u o d v 0) p = 0 := by
  let Q := eval₂ (Polynomial.C.comp φ) (path u o (Polynomial.C ∘ d) (Polynomial.C ∘ v)
    Polynomial.X) p
  have he (t : E) : Q.eval t = eval₂ φ (path u o d v t) p := by
    let ev := Polynomial.evalRingHom t
    change ev Q = _
    unfold Q
    rw [eval₂_comp_left]
    have hc : ev.comp (Polynomial.C.comp φ) = φ := by ext a; simp [ev]
    rw [hc]
    congr 1
    funext a
    simp only [Function.comp_apply, path, factor, scale, apply_ite ev, map_mul, map_one, map_sub, map_zero]
    simp [ev]
  have hz : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((Set.infinite_range_of_injective φ.injective).sdiff (Set.finite_singleton 0)).mono
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    change Q.eval (φ t) = 0
    rw [he]
    exact h t (fun he => ht (by simp [he]))
  rw [← he, hz, Polynomial.eval_zero]

theorem erase [Infinite K] (w : Fin i → Fin j → Fin k → K) (u : Finset (Pos i j))
    (hu : u.Nonempty) (h : ZClosure (rankSet K i j k (r + 1)) (coefficients w)) :
    ∃ o ∈ u, ZClosure (rankSet K i j k r) (coefficients (mask w (u.erase o))) := by
  obtain ⟨o, ho, E, _, φ, d, hd, he⟩ := shear_identity h hu
  refine ⟨o, ho, fun p hp => ?_⟩
  apply φ.injective
  rw [map_zero, eval₂_comp, ← path_zero φ w u o d hd]
  apply path_identity
  intro t ht
  rw [← shear_path φ w u o d ht]
  exact he _ _ _ p hp

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Border
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open MvPolynomial

variable {F : Type*} [Field F] {i j k r : ℕ} {w : Fin i → Fin j → Fin k → F}

private theorem BorderRankLE.zero (h : BorderRankLE w 0) (a : Fin i) (b : Fin j) (c : Fin k) :
    w a b c = 0 := by
  let t : Coordinates i j k := ((a, c), (c, b), (a, b))
  have he := h (X t) (by
    rintro v ⟨A, B, C, hv⟩
    rw [eval_X]
    simpa [t] using (hv (a, c) (c, b) (a, b)).symm)
  simpa [t, coefficients] using he

private theorem BorderRankLE.erase {u : Finset (Pos i j)} (hu : u.Nonempty)
    (h : BorderRankLE (mask w u) (r + 1)) :
    ∃ o ∈ u, BorderRankLE (mask w (u.erase o)) r := by
  let φ := algebraMap F (AlgebraicClosure F)
  obtain ⟨o, ho, hr⟩ := Border.erase (fun x y z => φ (mask w u x y z)) u hu h
  refine ⟨o, ho, ?_⟩
  have he : (fun x y z => φ (mask w (u.erase o) x y z)) =
      mask (fun x y z => φ (mask w u x y z)) (u.erase o) := by
    funext x y z
    by_cases h' : (x, y) ∈ u.erase o
    · simp only [mask, h', Finset.mem_of_mem_erase h', ↓reduceIte]
    · simp only [mask, h', ↓reduceIte, map_zero]
  rwa [← he] at hr

private theorem delete_mask (hw : ∀ x y z, w x y z ≠ 0) (hk : 0 < k)
    (u : Finset (Pos i j)) (hr : BorderRankLE (mask w u) r) :
    u.card ≤ r ∧ ∀ q ≤ u.card, ∃ v : Finset (Pos i j),
      v.card = q ∧ BorderRankLE (mask w v) (r - (u.card - q)) := by
  induction r generalizing u with
  | zero =>
    have he : u.card = 0 := by
      by_contra hne
      obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      have h' := hr.zero a b ⟨0, hk⟩
      simp [mask, hab, hw] at h'
    exact ⟨he.le, fun q hq => ⟨u, by omega, by simpa using hr⟩⟩
  | succ r ih =>
    by_cases he : u.Nonempty
    · obtain ⟨o, ho, he'⟩ := BorderRankLE.erase he hr
      obtain ⟨hle, hd⟩ := ih (u.erase o) he'
      have hcard := Finset.card_erase_add_one ho
      refine ⟨by omega, fun q hq => ?_⟩
      rcases eq_or_lt_of_le hq with rfl | hlt
      · exact ⟨u, rfl, by simpa using hr⟩
      · rw [show r + 1 - (u.card - q) = r - ((u.erase o).card - q) by omega]
        exact hd q (by omega)
    · have he' := Finset.not_nonempty_iff_eq_empty.mp he
      subst u
      simp only [Finset.card_empty, zero_le, true_and, Nat.le_zero, Nat.zero_sub, Nat.sub_zero]
      exact fun q hq => ⟨∅, by simp [hq], hr⟩

theorem BorderRankLE.delete (h : BorderRankLE w r) (hw : ∀ x y z, w x y z ≠ 0)
    (hk : 0 < k) {q : ℕ} (hq : q ≤ i * j) :
    i * j ≤ r ∧ ∃ u : Finset (Pos i j), u.card = q ∧ BorderRankLE (mask w u) (r - (i * j - q)) := by
  have he : mask w Finset.univ = w := by funext a b c; simp [mask]
  have h' := delete_mask hw hk Finset.univ (he.symm ▸ h)
  simp only [Finset.card_univ, Pos, Fintype.card_prod, Fintype.card_fin] at h'
  exact ⟨h'.1, h'.2 q hq⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral
open scoped NNReal

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  {X : S → Type} [∀ s, Fintype (X s)] {A : Set ((∀ s, X s) → K)} {T : (∀ s, X s) → K}

def copyTable (T : (∀ s, X s) → K) (n : ℕ) (x : ∀ s, Fin n → X s) : K :=
  ∏ l, T (fun s => x s l)

omit [DecidableEq S] in
theorem table_pow (T : (∀ s, X s) → K) (n : ℕ) :
    Tensor.ofRaw (Raw.ofTable (fun s => Fin n → X s) (copyTable T n)) =
      (Tensor.ofRaw (Raw.ofTable X T)) ^ n := by
  classical
  induction n with
  | zero =>
    rw [pow_zero]
    apply Tensor.ofRaw_eq
    refine Raw.equiv_coeff (fun s => Equiv.ofUnique (Fin 0 → X s) Unit) fun x => ?_
    change (∀ s, Fin 0 → X s) at x
    change _ = (1 : Raw K S).coeff (fun _ => ())
    rw [Raw.coeff_ofTable]
    change copyTable T 0 x = ∑ _ : Unit, ∏ _ : S, (1 : K)
    simp [copyTable]
  | succ n ih =>
    rw [pow_succ', ← ih, ← Tensor.ofRaw_mul]
    apply Tensor.ofRaw_eq
    refine Raw.equiv_coeff (fun s => (Fin.consEquiv (fun _ => X s)).symm) fun x => ?_
    change (∀ s, Fin (n + 1) → X s) at x
    change _ = (Raw.ofTable X T * Raw.ofTable (fun s => Fin n → X s)
      (copyTable T n)).coeff (fun s => (x s 0, fun l => x s l.succ))
    rw [Raw.coeff_ofTable, Raw.coeff_mul]
    change _ = (Raw.ofTable X T).coeff (fun s => x s 0) *
      (Raw.ofTable (fun s => Fin n → X s) (copyTable T n)).coeff (fun s l => x s l.succ)
    rw [Raw.coeff_ofTable X T (fun s => x s 0),
      Raw.coeff_ofTable _ (copyTable T n) (fun s l => x s l.succ)]
    unfold copyTable
    rw [Fin.prod_univ_succ]

theorem ZClosure.price (h : ZClosure A T) (f : Tensor K S →+* ℝ≥0) (hf : Monotone f)
    {B : ℝ} (hB : 0 ≤ B) (hprice : ∀ t ∈ A, (f (Tensor.ofRaw (Raw.ofTable X t)) : ℝ) ≤ B) :
    (f (Tensor.ofRaw (Raw.ofTable X T)) : ℝ) ≤ B := by
  classical
  apply TensorSpectrum.le_of_pow_le_polynomial_mul_pow _ _ 1 (Fintype.card (∀ s, X s))
    hB (by positivity) (by norm_num) (by positivity)
  intro n _
  obtain ⟨d, hd, y, c, hy, he⟩ := h.power n
  have hs := hf (Tensor.span_le (fun s => Fin n → X s) (copyTable T n)
    (fun i => copyTable (y i) n) c (fun t => he (fun l s => t s l)))
  simp only [table_pow, map_pow, map_sum] at hs
  rw [one_mul, Real.rpow_natCast]
  calc
    _ ≤ ∑ t : Fin d, (f (Tensor.ofRaw (Raw.ofTable X (y t))) : ℝ) ^ n := by exact_mod_cast hs
    _ ≤ ∑ _ : Fin d, B ^ n := Finset.sum_le_sum fun t _ =>
      pow_le_pow_left₀ (by positivity) (hprice _ (hy t)) _
    _ = d * B ^ n := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral

variable {F : Type} [Field F] {i j k r : ℕ}

theorem legs_card (i j k : ℕ) (s : Fin 3) :
    Fintype.card (legs i j k s) ≤ max (i * j) (max (i * k) (j * k)) := by
  fin_cases s
  · change Fintype.card (Pos i j) ≤ _
    simp only [Pos, Fintype.card_prod, Fintype.card_fin]
    exact le_max_left _ _
  · change Fintype.card (Pos i k) ≤ _
    simp only [Pos, Fintype.card_prod, Fintype.card_fin]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · change Fintype.card (Pos k j) ≤ _
    simp only [Pos, Fintype.card_prod, Fintype.card_fin, mul_comm k j]
    exact (le_max_right _ _).trans (le_max_right _ _)

theorem wtensor_le_iff (T : Coordinates i j k → F) :
    wtensor T ≤ (r : Tensor F (Fin 3)) ↔ T ∈ rankSet F i j k r := by
  constructor
  · intro h
    obtain ⟨A, he⟩ := Speedup.exists_form h
    refine ⟨fun l => A l 1, fun l => A l 2, fun l => A l 0, fun x y z => ?_⟩
    have hh := congrFun he (tripleLeg (α := legs i j k) z x y)
    simp only [Speedup.form, Fin.prod_univ_three] at hh
    change T (x, y, z) = ∑ l, A l 0 z * A l 1 x * A l 2 y at hh
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh.symm
  · rintro ⟨a, b, c, h⟩
    let A : Speedup.Family F (legs i j k) r := fun l => tripleLeg (c l) (a l) (b l)
    have he : T ∘ ungroup = Speedup.form A := by
      funext x
      simp only [Speedup.form, Fin.prod_univ_three]
      change T (x 1, x 2, x 0) = ∑ l, c l (x 0) * a l (x 1) * b l (x 2)
      simpa only [mul_comm, mul_left_comm, mul_assoc] using (h (x 1) (x 2) (x 0)).symm
    rw [wtensor, he]
    exact Speedup.form_le A

theorem ordinary_le_tensor (F : Type) [Field F] (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    weightedTensor (fun (_ : Fin i) (_ : Fin j) (_ : Fin k) => (1 : F)) ≤ tensor F i j k := by
  let proj : (s : Fin 3) → legs i j k s → (Fin i × Fin j) × Fin k :=
    tripleLeg (fun z => (z, ⟨0, hk⟩)) (fun x => ((x.1, ⟨0, hj⟩), x.2))
      (fun y => ((⟨0, hi⟩, y.2), y.1))
  refine Raw.Restricts.pullback proj fun x => ?_
  change (∀ s, legs i j k s) at x
  rw [Raw.coeff_ofTable, coeff_wires (fun s => proj s (x s))]
  rfl

variable {i' j' k' I J K : ℕ}

private def split {n m N p q P : ℕ} (f : Fin N ≃ Pos n m) (g : Fin P ≃ Pos p q) (v : Pos N P) :=
    (((f v.1).1, (g v.2).1), ((f v.1).2, (g v.2).2))

private theorem product_le {w : Fin i → Fin j → Fin k → F} {v : Fin i' → Fin j' → Fin k' → F}
    {u : Fin I → Fin J → Fin K → F} (x : Fin I ≃ Pos i i') (y : Fin J ≃ Pos j j')
    (z : Fin K ≃ Pos k k')
    (h : ∀ (X : Pos I K) (Y : Pos K J) (Z : Pos I J),
      coefficients u (X, Y, Z) =
      coefficients w ((split x z X).1, (split z y Y).1, (split x y Z).1) *
      coefficients v ((split x z X).2, (split z y Y).2, (split x y Z).2)) :
    weightedTensor u ≤ weightedTensor w * weightedTensor v := by
  let proj : (s : Fin 3) → legs I J K s → legs i j k s × legs i' j' k' s :=
    tripleLeg (split x y) (split x z) (split z y)
  refine Raw.Restricts.pullback proj fun t => ?_
  change (∀ s, legs I J K s) at t
  rw [Raw.coeff_ofTable]
  let A := Raw.ofTable (legs i j k) (coefficients w ∘ ungroup)
  let B := Raw.ofTable (legs i' j' k') (coefficients v ∘ ungroup)
  change _ = (A * B).coeff (fun s => proj s (t s))
  rw [Raw.coeff_mul A B (fun s => proj s (t s))]
  unfold A B
  rw [Raw.coeff_ofTable _ _ (fun s => (proj s (t s)).1),
    Raw.coeff_ofTable _ _ (fun s => (proj s (t s)).2)]
  exact h (t 1) (t 2) (t 0)

private theorem product_full {w : Fin i → Fin j → Fin k → F} {v : Fin i' → Fin j' → Fin k' → F}
    (hw : ∀ a b c, w a b c ≠ 0) (hv : ∀ a b c, v a b c ≠ 0)
    (x : Fin I ≃ Pos i i') (y : Fin J ≃ Pos j j') (z : Fin K ≃ Pos k k') :
    ∃ u : Fin I → Fin J → Fin K → F, (∀ a b c, u a b c ≠ 0) ∧
      weightedTensor u ≤ weightedTensor w * weightedTensor v := by
  let u a b c := w (x a).1 (y b).1 (z c).1 * v (x a).2 (y b).2 (z c).2
  refine ⟨u, fun _ _ _ => mul_ne_zero (hw _ _ _) (hv _ _ _), ?_⟩
  apply product_le x y z
  have he {n m N : ℕ} (f : Fin N ≃ Pos n m) (a b : Fin N) :
      a = b ↔ (f a).1 = (f b).1 ∧ (f a).2 = (f b).2 :=
    f.injective.eq_iff.symm.trans Prod.ext_iff
  intro X Y Z
  simp only [coefficients, split, u, ite_mul, mul_ite, zero_mul, mul_zero, ← ite_and,
    he x X.1 Z.1, he z X.2 Y.1, he y Y.2 Z.2, and_comm, and_left_comm, and_assoc]

theorem tensor_full {w : Fin i → Fin j → Fin k → F} {v : Fin i' → Fin j' → Fin k' → F}
    (hw : ∀ a b c, w a b c ≠ 0) (hv : ∀ a b c, v a b c ≠ 0)
    (hi : I = i * i') (hj : J = j * j') (hk : K = k * k') :
    ∃ u : Fin I → Fin J → Fin K → F, (∀ a b c, u a b c ≠ 0) ∧
      weightedTensor u ≤ weightedTensor w * weightedTensor v := by
  let x := (finCongr hi).trans finProdFinEquiv.symm
  let y := (finCongr hj).trans finProdFinEquiv.symm
  let z := (finCongr hk).trans finProdFinEquiv.symm
  exact product_full hw hv x y z

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {i j k r : ℕ} {w : Fin i → Fin j → Fin k → F}

namespace Border

def digit {i j n : ℕ} (x : Pos (i ^ n) (j ^ n)) (l : Fin n) : Pos i j :=
  (finFunctionFinEquiv.symm x.1 l, finFunctionFinEquiv.symm x.2 l)

theorem coefficients_pow (w : Fin i → Fin j → Fin k → F) (n : ℕ)
    (x : Pos (i ^ n) (k ^ n)) (y : Pos (k ^ n) (j ^ n)) (z : Pos (i ^ n) (j ^ n)) :
    (∏ l, coefficients w (digit x l, digit y l, digit z l)) =
      coefficients (WPower w n) (x, y, z) := by
  classical
  unfold coefficients digit WPower
  simp only [Fintype.prod_ite_zero, forall_and, ← funext_iff, Equiv.symm_apply_eq,
    Equiv.apply_symm_apply]

def powerTable {R : Type*} [CommMonoid R] (v : Coordinates i j k → R) (n : ℕ) :
    Coordinates (i ^ n) (j ^ n) (k ^ n) → R :=
  fun (x, y, z) => ∏ l, v (digit x l, digit y l, digit z l)

theorem rankSet_power {v : Coordinates i j k → F} (hv : v ∈ rankSet F i j k r) (n : ℕ) :
    powerTable v n ∈ rankSet F (i ^ n) (j ^ n) (k ^ n) (r ^ n) := by
  obtain ⟨A, B, C, h⟩ := hv
  refine ⟨fun t x => ∏ l, A (finFunctionFinEquiv.symm t l) (digit x l),
    fun t y => ∏ l, B (finFunctionFinEquiv.symm t l) (digit y l),
    fun t z => ∏ l, C (finFunctionFinEquiv.symm t l) (digit z l), fun x y z => ?_⟩
  rw [← finFunctionFinEquiv.sum_comp]
  simp only [powerTable, ← h, Equiv.symm_apply_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

end Border

open Border MvPolynomial

theorem BorderRankLE.pow (h : BorderRankLE w r) (n : ℕ) : BorderRankLE (WPower w n) (r ^ n) := by
  let K := AlgebraicClosure F
  let v x y z := algebraMap F K (w x y z)
  have hv : (fun x y z => algebraMap F K (WPower w n x y z)) = WPower v n := by
    funext x y z
    simp only [WPower, map_prod, v]
  unfold BorderRankLE
  rw [hv, show coefficients (WPower v n) = powerTable (coefficients v) n from
    funext fun ⟨x, y, z⟩ => (coefficients_pow v n x y z).symm]
  intro p hp
  let q := eval₂ C (powerTable X n) p
  have he (z : Coordinates i j k → K) : eval z q = eval (powerTable z n) p := by
    unfold q
    rw [hom_eval₂, show (eval z).comp C = RingHom.id K from eval₂Hom_comp_C _ _]
    have hh : (fun t => eval z (powerTable X n t)) = powerTable z n := by
      funext t
      simp only [powerTable, map_prod, eval_X]
    rw [hh]
    rfl
  rw [← he]
  exact h q (fun z hz => (he z).trans (hp _ (rankSet_power hz n)))

theorem BorderRankLE.small (h : BorderRankLE w r) :
    ∃ (K : Type) (_ : Field K) (_ : Infinite K) (_ : Algebra K (AlgebraicClosure F))
      (u : Fin i → Fin j → Fin k → K),
      (∀ x y z, u x y z = 0 ↔ w x y z = 0) ∧ ZClosure (rankSet K i j k r) (coefficients u) := by
  let L := AlgebraicClosure F
  let a := algebraMap F L
  let e := Infinite.natEmbedding L
  let data : (Fin i × Fin j × Fin k) ⊕ ℕ → L :=
    Sum.elim (fun p => a (w p.1 p.2.1 p.2.2)) e
  obtain ⟨K, _, φ, v, hv⟩ := small_coefficients data
  have : Infinite K := Infinite.of_injective (fun n : ℕ => v (.inr n)) (by
    intro n m he
    apply e.injective
    exact (hv (.inr n)).symm.trans ((congrArg φ he).trans (hv (.inr m))))
  let u x y z := v (.inl (x, y, z))
  have hu x y z : φ (u x y z) = a (w x y z) := hv (.inl (x, y, z))
  refine ⟨K, inferInstance, inferInstance, φ.toAlgebra, u, ?_, fun p hp => ?_⟩
  · intro x y z
    rw [← φ.injective.eq_iff, hu, map_zero, ← map_zero a, a.injective.eq_iff]
  have he : φ ∘ coefficients u = coefficients (fun x y z => a (w x y z)) := by
    funext t
    simp only [Function.comp_apply, coefficients, apply_ite φ, map_zero, hu]
  apply φ.injective
  rw [map_zero, eval₂_comp, he, ← eval_map]
  exact h _ fun z hz => by rw [eval_map]; exact identity_of_rank hp φ hz

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector
open Coloring
variable {F S : Type} [Field F] {w : ℕ} {U : Coloring.Format}

abbrev Array (S : Type) (w : ℕ) := S → B w → ℕ

def fits (f : Array S w) := ∀ s i, f s i < 2 ^ w

def packed (F : Type) [Field F] (inp : S → U.obj) (f : Array S w) (c : ℕ) : Prop :=
  ∃ g, Coloring.Cheap F w w U (Perm w) g c ∧ ∀ s i, g (inp s) i = Fin.ofNat (2 ^ w) (f s i)

namespace packed

variable {inp : S → U.obj} {f g : Array S w} {m n : ℕ}

theorem mono (h : packed F inp f m) (le : m ≤ n) : packed F inp f n := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨a, ha.mono le, he⟩

theorem const (F : Type) [Field F] (inp : S → U.obj) (f : B w → ℕ)
    (hw : U.width ≤ 2 ^ w * (100 + w) ^ m) : packed F inp (fun _ => f) (m + 2) := by
  have h₁ : U.width ≤ 2 ^ w * (100 + w) ^ (m + 1) := hw.trans (by gcongr; omega)
  have h₂ : (Perm w).width ≤ 2 ^ w * (100 + w) ^ (m + 1) := by
    rw [Format.width_vec, Format.width_addr]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (Nat.le_pow (by omega)))
  exact ⟨_, Cheap.const F h₁ h₂ (fun i => Fin.ofNat (2 ^ w) (f i)), fun _ _ => rfl⟩

theorem width (hf : packed F inp f m) : U.width ≤ 2 ^ w * (100 + w) ^ m := by
  obtain ⟨_, ⟨v, _, hv⟩, _⟩ := hf
  omega

theorem lookup (hf : packed F inp f m) (hg : packed F inp g n) :
    packed F inp (fun s i => f s (Fin.ofNat (2 ^ w) (g s i))) (max m n + 10) := by
  obtain ⟨a, ha, he⟩ := hf
  obtain ⟨b, hb, hi⟩ := hg
  have h := (ha.pair hb).comp (Cheap.lookup F w w (.addr w) le_rfl (by simp))
  exact ⟨_, h.mono (by omega), fun s i => by simp only [Function.comp_apply, hi, he]⟩

theorem unary (hf : packed F inp f m) (h : fits f) (t : ℕ → ℕ) :
    packed F inp (fun s i => t (f s i)) (m + 12) := by
  have he := ((const F inp (fun i : B w => t i.val) hf.width).lookup hf).mono
    (n := m + 12) (by omega)
  convert he using 1
  funext s i
  exact congrArg t (Nat.mod_eq_of_lt (h s i)).symm

theorem add (hf : packed F inp f m) (hg : packed F inp g n) :
    packed F inp (fun s i => f s i + g s i) (max m n + 7) := by
  obtain ⟨a, ha, he⟩ := hf
  obtain ⟨b, hb, hi⟩ := hg
  have h : Coloring.Cheap F 0 w (.pair (.addr w) (.addr w)) (.addr w) (fun x => x.1 + x.2) 4 :=
    ⟨_, numeric_add F w, by simp only [Format.width_pair, Format.width_addr]; ring_nf; omega⟩
  refine ⟨_, (((ha.pair hb).zip).comp (Coloring.Cheap.map _ (fun _ => h))).mono (by omega), ?_⟩
  intro s i
  change a (inp s) i + b (inp s) i = _
  rw [he, hi]
  exact Fin.ext (Nat.add_mod _ _ _).symm

theorem select {t u : Array S w} {a b : ℕ}
    (hf : packed F inp f m) (hg : packed F inp g n)
    (ht : packed F inp t a) (hu : packed F inp u b) (h : fits f) (k : fits g) :
    packed F inp (fun s i => if f s i < g s i then t s i else u s i)
      (max (max m n) (max a b) + 12) := by
  obtain ⟨x, hx, hx'⟩ := hf
  obtain ⟨y, hy, hy'⟩ := hg
  obtain ⟨z, hz, hz'⟩ := ht
  obtain ⟨v, hv, hv'⟩ := hu
  have cmp : Coloring.Cheap F 0 w (.pair (.addr w) (.addr w)) .bit (fun x => decide (x.1 < x.2)) 3 :=
    ⟨_, numeric_lt F w, by simp only [Format.width_pair, Format.width_addr]; rw [Format.width_bit]; ring_nf; omega⟩
  have bit := ((hx.pair hy).zip).comp (Coloring.Cheap.map _ (fun _ => cmp))
  have step := (((hz.pair hv).zip.pair bit).zip).comp (Coloring.Cheap.map _ (fun _ => cheap_select F w))
  refine ⟨_, step.mono (by omega), ?_⟩
  intro s i
  simp only [Function.comp_apply, hx', hy', hz', hv', decide_eq_true_eq]
  change (if f s i % 2 ^ w < g s i % 2 ^ w then _ else _) = _
  rw [Nat.mod_eq_of_lt (h s i), Nat.mod_eq_of_lt (k s i)]
  split <;> rfl

end packed
end OAI.LinearAlgebra.MatrixExponent.Processor.Vector
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
open Coloring

variable {F S I J K : Type} [Field F] {w c : ℕ} {U : Coloring.Format} {inp : S → U.obj}

theorem casesOn (hw : 1 ≤ w) (f : S → K → I ⊕ J → ℕ) (idx : B w → K) (arg : B w → I ⊕ J)
    (h₁ : ∀ a : B w → I, packed F inp (fun s j => f s (idx j) (.inl (a j))) c)
    (h₂ : ∀ a : B w → J, packed F inp (fun s j => f s (idx j) (.inr (a j))) c) :
    packed F inp (fun s j => f s (idx j) (arg j)) (c + 14) := by
  classical
  rcases isEmpty_or_nonempty I with he|hi
  · let k := Sum.elim (isEmptyElim : I → J) id
    have h (x : I ⊕ J) : Sum.inr (k x) = x := by cases x; exact isEmptyElim ‹I›; rfl
    simpa only [Function.comp_apply, h] using (h₂ (k ∘ arg)).mono (n := c + 14) (by omega)
  rcases isEmpty_or_nonempty J with he|hj
  · let k := Sum.elim id (isEmptyElim : J → I)
    have h (x : I ⊕ J) : Sum.inl (k x) = x := by cases x; rfl; exact isEmptyElim ‹J›
    simpa only [Function.comp_apply, h] using (h₁ (k ∘ arg)).mono (n := c + 14) (by omega)
  let l := Sum.elim id (fun _ : J => hi.some)
  let r := Sum.elim (fun _ : I => hj.some) id
  let mask := Sum.elim (fun _ : I => 0) (fun _ : J => 1)
  have a := h₁ (l ∘ arg)
  have b := h₂ (r ∘ arg)
  have m := const F inp (mask ∘ arg) a.width
  have n := const F inp (fun _ => 1) a.width
  have hp : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
  have hf := m.select n a b (fun _ j => by cases h : arg j <;> simp [mask, h, hp])
    (fun _ _ => hp)
  convert hf.mono (n := c + 14) (by omega) using 1
  funext s j
  cases h : arg j <;> simp [l, r, mask, h]

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
open Coloring

variable {F S J : Type} [Field F] {w : ℕ} {U : Coloring.Format}
  {inp : S → U.obj} {c d : ℕ}

theorem reduce {f : Array S w} (h : packed F inp f c) :
    packed F inp (fun s i => f s i % 2 ^ w) c := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, ht, fun s i => (he s i).trans (Fin.ext (Nat.mod_mod _ _).symm)⟩

theorem fetch [Nonempty J] (keys : S → B w → J) (idx : J ↪ B w) (f : S → J → ℕ)
    (hk : packed F inp (fun s i => (idx (keys s i)).val) c)
    (ht : ∀ key : B w → J, packed F inp (fun s i => f s (key i)) d) :
    packed F inp (fun s i => f s (keys s i)) (max d c + 10) := by
  classical
  let j := Function.invFun idx
  have hh := (ht j).lookup hk
  have he (s : S) (i : B w) : Fin.ofNat (2 ^ w) (idx (keys s i)).val = idx (keys s i) :=
    Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
  have hi (k : J) : j (idx k) = k := Function.leftInverse_invFun idx.injective _
  simpa only [he, hi] using hh

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector
open Install Coloring

abbrev raw (I : Type) [Fintype I] : Coloring.Format := ⟨I → Bool, I, .refl _⟩

variable {F S I J : Type} [Field F] [Fintype I] [Fintype J] {w : ℕ}
  {inp : S → I → Bool} {f : Array S w} {m c : ℕ}

theorem packed.of_net (k : (I → Bool) → B w × slots (word w) → Bool)
    (hk : BNet F k m) (hc : Fintype.card I + 2 ^ w * w + m ≤ 2 ^ w * (100 + w) ^ c)
    (he : ∀ s j b, k (inp s) (j, b) = digits w (f s j) b) :
    packed (U := raw I) F inp f c := by
  refine ⟨(Perm w).code.symm ∘ k, ⟨m, ?_, ?_⟩, ?_⟩
  · simpa only [Circuit, Function.comp_def, Equiv.apply_symm_apply, raw, Equiv.refl_symm, Equiv.refl_apply] using hk
  · simpa [raw, Perm] using hc
  · intro s i
    change Control.decode w (fun t => k (inp s) (i, t)) = _
    simp only [he, digits, Equiv.apply_symm_apply]

theorem packed.reshape (k : (I → Bool) → J × slots (word w) → Bool) (idx : B w → J)
    (hk : BNet F k m) (hc : Fintype.card I + 4 * 2 ^ w * w + Fintype.card J * w + m ≤ 2 ^ w * (100 + w) ^ c)
    (he : ∀ s j b, k (inp s) (idx j, b) = digits w (f s j) b) :
    packed (U := raw I) F inp f c := by
  let e : B w × slots (word w) → J × slots (word w) := Prod.map idx id
  have h := hk.comp ((BNet.id F _).pull e)
  refine packed.of_net _ h ?_ he
  simp only [Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
  nlinarith only [hc]

theorem packed.unpack {U : Coloring.Format} {inp : S → U.obj}
    (h : packed F inp f c) (idx : J → B w) :
    ∃ k : (U.pins → Bool) → (J × slots (word w)) → Bool,
      BNet F k (2 ^ w * (100 + w) ^ c + 3 * Fintype.card J * w) ∧
      ∀ s j b, k (U.code (inp s)) (j, b) = digits w (f s (idx j)) b := by
  obtain ⟨g, ⟨m, hg, hm⟩, he⟩ := h
  let e : J × slots (word w) → B w × slots (word w) := Prod.map idx id
  have t := BNet.comp hg ((BNet.id F _).pull e)
  refine ⟨_, t.mono ?_, fun s j b => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, card_slots, wd_word, Perm, Format.width_vec,
      Format.width_addr] at hm ⊢
    nlinarith only [hm]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply]
    change (Control.decode w).symm (g (inp s) (idx j)) b = _
    rw [he]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector

open Coloring Install
variable {F S : Type} [Field F] {w R : ℕ} [NeZero R]

abbrev Pair (R : ℕ) := Fin R × Fin R

def index (w : ℕ) (p : Pair R) : B w := Fin.ofNat (2 ^ w) (p.1.val * R + p.2.val)

def atPair (R : ℕ) [NeZero R] (i : B w) : Pair R :=
  finProdFinEquiv.symm (Fin.ofNat (R * R) i.val)

theorem pair_index (hw : R ^ 2 ≤ 2 ^ w) (p : Pair R) : atPair R (index w p) = p := by
  apply finProdFinEquiv.injective
  simp only [atPair, Equiv.apply_symm_apply]
  apply Fin.ext
  have he : p.1.val * R + p.2.val = (finProdFinEquiv p).val := by
    change _ = p.2.val + R * p.1.val
    ring
  change (p.1.val * R + p.2.val) % 2 ^ w % (R * R) = _
  rw [he, Nat.mod_eq_of_lt ((finProdFinEquiv p).isLt.trans_le (by rwa [pow_two] at hw)),
    Nat.mod_eq_of_lt (finProdFinEquiv p).isLt]

def matrix (w : ℕ) (f : S → Fin R → Fin R → ℕ) : Array S w :=
  fun s i => f s (atPair R i).1 (atPair R i).2

theorem matrix_index (hw : R ^ 2 ≤ 2 ^ w) (f : S → Fin R → Fin R → ℕ) (s : S) (u v : Fin R) :
    matrix w f s (Fin.ofNat (2 ^ w) (u.val * R + v.val)) = f s u v := by
  change matrix w f s (index w (u, v)) = _
  rw [matrix, pair_index hw]

abbrev Cell (R w : ℕ) := Pair R × slots (word w)

private def decode (x : Cell R w → Bool) (p : Pair R) := (Control.decode w (fun k => x (p, k))).val

omit [NeZero R] in
private theorem decoded (F : Type) [Field F] (p : Pair R) :
    Register F w (fun x => decode (w := w) x p) (Fintype.card (Cell R w) + 3 * w) := by
  have hp := (BNet.id F (slots (word w))).pull (fun i => (p, i))
  unfold Register
  have he (x : Cell R w → Bool) : digits w (decode x p) = fun i => x (p, i) := by
    unfold digits decode
    rw [show Fin.ofNat (2 ^ w) (Control.decode w (fun k => x (p, k))).val =
      Control.decode w (fun k => x (p, k)) from Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))]
    exact (Control.decode w).symm_apply_apply _
  simp only [he]
  exact hp.mono (by unfold Cell; rw [card_slots, wd_word]; omega)

def prefixWords (x : Cell R w → Bool) (p : Pair R) :=
  ∑ j : Fin R, if j < p.2 then decode x (p.1, j) else 0

theorem prefixWords_net :
    BNet F (fun (x : Cell R w → Bool) (q : Cell R w) => digits w (prefixWords x q.1) q.2)
      (100000 * R ^ 5 * (w + 1)) := by
  let T := Fintype.card (Cell R w)
  have hj (p : Pair R) (j : Fin R) :
      Register F w (fun x : Cell R w → Bool => if j < p.2 then decode x (p.1, j) else 0)
        (T + 16 * w) := by
    by_cases h : j < p.2
    · simp only [ite_eq_left h]
      exact (decoded F _).mono (by omega)
    · simp only [ite_eq_right h]
      exact Register.const _
  have hp (p : Pair R) := Register.sum _ (hj p)
  apply (BNet.collect _ hp).mono
  have ht : Fintype.card (Cell R w) = R ^ 2 * w := by simp [Cell, Pair, pow_two]
  have hr : 1 ≤ R := NeZero.pos R
  have hR : R ^ 2 ≤ R ^ 5 := Nat.pow_le_pow_right hr (by decide)
  have h₁ : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ hr
  have hh : w ≤ R ^ 2 * w := Nat.le_mul_of_pos_left _ h₁
  unfold T
  rw [ht, show Fintype.card (Pair R) = R ^ 2 by simp [Pair, pow_two], Fintype.card_fin]
  calc
    _ ≤ R ^ 5 * w + R ^ 2 * (2 * (R ^ 2 * w) + (2 * R) * (40000 * R ^ 2 * (w + 1))) := by
      gcongr
      · omega
      · nlinarith only [hh, h₁]
    _ ≤ _ := by
      have h : R ^ 4 * w ≤ R ^ 5 * w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr (by decide))
      nlinarith only [h, Nat.zero_le (R ^ 5 * w), Nat.zero_le (R ^ 5)]

omit [NeZero R] in
theorem prefixWords_eq (x : Cell R w → Bool) (g : Pair R → ℕ) (p : Pair R)
    (h : ∀ q k, x (q, k) = digits w (g q) k) (hb : ∀ q, g q < 2 ^ w) :
    prefixWords x p = ∑ j ∈ Finset.Iio p.2, g (p.1, j) := by
  unfold prefixWords decode
  simp only [h, digits, Equiv.apply_symm_apply, Fin.val_ofNat, Nat.mod_eq_of_lt (hb _)]
  rw [← Finset.sum_filter, show Finset.univ.filter (fun j : Fin R => j < p.2) = Finset.Iio p.2 by
    ext; simp]

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed

open Install Coloring
variable {F S I : Type} [Field F] [Fintype I] {w c : ℕ}

private theorem slack (w c : ℕ) :
    2 * (2 ^ w * (100 + w) ^ c) + 35 * (2 ^ w * w) + 1 ≤ 2 ^ w * (100 + w) ^ (c + 2) := by
  let T := 2 ^ w * (100 + w) ^ c
  have hh : 2 ^ w ≤ T := Nat.le_mul_of_pos_right _ (by positivity)
  have ht : 0 < T := by unfold T; positivity
  rw [pow_add, ← mul_assoc (2 ^ w)]
  calc
    _ ≤ 2 * T + 35 * (T * w) + T := by gcongr; omega
    _ = T * (3 + 35 * w) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

theorem named (F : Type) [Field F] (inp : S → I → Bool) (idx : B w → I)
    (hi : Fintype.card I ≤ 2 ^ w * (100 + w) ^ c) :
    packed (U := raw I) F inp (fun s i => (inp s (idx i)).toNat) (c + 2) := by
  let k (x : I → Bool) (i : B w × slots (word w)) := digits w (x (idx i.1)).toNat i.2
  have hd : Depends k 1 := by
    intro i
    refine ⟨{idx i.1}, by simp, fun x y h => ?_⟩
    unfold k
    rw [h _ (Finset.mem_singleton_self _)]
  refine of_net k (hd.bnet F) ?_ (fun _ _ _ => rfl)
  simp only [Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
  rw [show localCost 1 = 34 by decide]
  have := slack w c
  omega

open Classical in
private theorem equal (z : I → Bool) :
    BNet F (fun x => fun _ : Unit => decide (x = z)) (10 * Fintype.card I + 1) := by
  let a := word (Fintype.card I)
  let e : I ≃ slots (word (Fintype.card I)) := Fintype.equivOfCardEq (by simp)
  let r := (bits a).trans (e.symm.arrowCongr (.refl Bool))
  apply BNet.of_layout (a := a) (b := .bit) e (.refl Unit)
  have h := Control.equal_net F a (r.symm z)
  change DNet F a .bit (fun x => decide (r x = z)) _
  simpa only [r.eq_symm_apply, a, wd_word] using h

theorem conjunction {inp : S → I → Bool} {f : Array S w} (hw : 1 ≤ w)
    (h : packed (U := raw I) F inp f c) (hfit : fits f) :
    ∃ b : (I → Bool) → Unit → Bool, BNet F b (2 ^ w * (100 + w) ^ (c + 2)) ∧
      ∀ s, b (inp s) () = decide (∀ i, f s i = 1) := by
  classical
  obtain ⟨k, hk, he⟩ := h.unpack id
  let z (i : B w × slots (word w)) := digits w 1 i.2
  have H := hk.comp (equal (F := F) z)
  refine ⟨_, H.mono ?_, fun s => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
    rw [mul_assoc 3]
    have := slack w c
    omega
  · simp only [Function.comp_apply, decide_eq_decide]
    have hm : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
    change k (inp s) = z ↔ _
    have hv (i j) : k (inp s) (i, j) = digits w (f s i) j := he s i j
    constructor
    · intro h i
      have hd : digits w (f s i) = digits w 1 := funext fun j =>
        (hv i j).symm.trans (congrFun h (i, j))
      have := congrArg Fin.val ((Control.decode w).symm.injective hd)
      simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt (hfit s i), Nat.mod_eq_of_lt hm] using this
    · intro h
      funext ⟨i, j⟩
      rw [hv, h]

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
open Coloring

variable {F S : Type} [Field F] {w m n : ℕ} {U : Coloring.Format}
  {inp : S → U.obj} {f g : Array S w} {c d : ℕ}

theorem binary (a : ℕ → ℕ → ℕ) (hw : m * n ≤ 2 ^ w)
    (hf : packed F inp f c) (hg : packed F inp g d)
    (hm : ∀ s i, f s i < m) (hn : ∀ s i, g s i < n) :
    packed F inp (fun s i => a (f s i) (g s i)) (max c d + 32) := by
  have hw' : fits f := fun s i => (hm s i).trans_le
    ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (hn s i))).trans hw)
  have he : fits (fun s i => f s i * n + g s i) := by
    intro s i
    exact (Nat.add_lt_add_left (hn s i) _).trans_le
      (by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ (hm s i)).trans hw)
  have ha := ((hf.unary hw' (·*n)).add hg).unary he (fun x => a (x / n) (x % n))
  convert ha.mono (n := max c d + 32) (by omega) using 1
  funext s i
  have hpos : 0 < n := Nat.zero_lt_of_lt (hn s i)
  rw [mul_comm (f s i), Nat.mul_add_div hpos, Nat.div_eq_of_lt (hn s i), add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (hn s i)]

theorem named_table {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (a : A → B → ℕ) (ha : Fintype.card A * Fintype.card B ≤ 2 ^ w)
    (x : S → Coloring.B w → A) (y : S → Coloring.B w → B)
    (p : A ≃ Fin (Fintype.card A)) (q : B ≃ Fin (Fintype.card B))
    (hp : packed F inp (fun s i => (p (x s i)).val) c)
    (hq : packed F inp (fun s i => (q (y s i)).val) d) :
    packed F inp (fun s i => a (x s i) (y s i)) (max c d + 32) := by
  let _ : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  let _ : NeZero (Fintype.card B) := ⟨Fintype.card_ne_zero⟩
  have h := binary (fun u v => a (p.symm (Fin.ofNat _ u)) (q.symm (Fin.ofNat _ v)))
    ha hp hq (fun _ _ => Fin.isLt _) (fun _ _ => Fin.isLt _)
  have he {m : ℕ} [NeZero m] (i : Fin m) : Fin.ofNat m i.val = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [he, Equiv.symm_apply_apply] using h

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
open Coloring
variable {F S T I J : Type} [Field F] [Fintype I] [Fintype J] {w c : ℕ}
  {inp : S → I → Bool} {f : Array S w}

theorem lift (h : packed (U := raw I) F inp f c)
    (inp' : T → J → Bool) (k : T → S) (p : I → J) (hi : Fintype.card J ≤ 2 ^ w)
    (he : ∀ t, inp' t ∘ p = inp (k t)) :
    packed (U := raw J) F inp' (fun t => f (k t)) (c + 2) := by
  have hw : (raw J).width ≤ 2 ^ w * (100 + w) ^ c :=
    hi.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hp := Cheap.project F (f := fun (x : (raw J).obj) => (x ∘ p : (raw I).obj))
    hw h.width p (fun _ _ => rfl)
  obtain ⟨a, ha, hf⟩ := h
  refine ⟨_, (hp.comp ha).mono (by omega), ?_⟩
  intro t i
  change a (inp' t ∘ p) i = _
  rw [he]
  exact hf _ _

theorem remap {D : Type} {U : Coloring.Format} {inp : S → U.obj}
    (a : S → B w → D) (idx : D ↪ B w) (ha : packed F inp (fun s j => (idx (a s j)).val) c)
    (fn : D → ℕ) : packed F inp (fun s j => fn (a s j)) (c + 12) := by
  classical
  let g (k : ℕ) := Function.extend idx fn (fun _ => 0) (Fin.ofNat (2 ^ w) k)
  have h := ha.unary (fun _ _ => Fin.isLt _) g
  have he (s : S) (j : B w) : g (idx (a s j)).val = fn (a s j) := by
    unfold g
    rw [show Fin.ofNat (2 ^ w) (idx (a s j)).val = idx (a s j) from
      Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))]
    exact idx.injective.extend_apply _ _ _
  simpa only [he] using h

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
open Coloring Install
variable {F S I J : Type} [Field F] [Fintype I] [Fintype J] {w c : ℕ}
  {inp : S → I → Bool}

private theorem read_flag (hw : 1 ≤ w) :
    ∃ (k : slots (word w)) (t : Bool → Bool), ∀ b : Bool, t (digits w b.toNat k) = b := by
  have hz : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
  have hn : digits w 0 ≠ digits w 1 := by
    intro he
    have := congrArg Fin.val ((Control.decode w).symm.injective he)
    simp only [Fin.val_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hz] at this
    omega
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  exact ⟨i, fun a => decide (a = digits w 1 i), by rintro (_|_) <;> simp [hi]⟩

theorem output (hw : 1 ≤ w) (hi : Fintype.card I ≤ 2 ^ w) (hj : Fintype.card J ≤ 2 ^ w)
    (f : S → J → Bool)
    (hf : ∀ ix : B w → J, packed (U := raw I) F inp (fun s j => (f s (ix j)).toNat) c) :
    ∃ t, BNet F t (2 ^ w * (100 + w) ^ (c + 2)) ∧ ∀ s, t (inp s) = f s := by
  classical
  have hsize : 2 ^ w * (100 + w) ^ c + 4 * Fintype.card J * w + 34 * Fintype.card J ≤ 2 ^ w * (100 + w) ^ (c + 2) := by
    have hc : 1 ≤ (100 + w) ^ c := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 2 ^ w * (100 + w) ^ c + 4 * 2 ^ w * w + 34 * 2 ^ w := by gcongr
      _ = 2 ^ w * ((100 + w) ^ c + (4 * w + 34)) := by ring
      _ ≤ 2 ^ w * ((100 + w) ^ c * (1 + (4 * w + 34))) := by
        rw [mul_add ((100 + w) ^ c), mul_one]
        gcongr
        exact Nat.le_mul_of_pos_left _ hc
      _ ≤ _ := by rw [pow_add]; gcongr; nlinarith
  cases isEmpty_or_nonempty J
  · have hd : Depends (fun (_ : I → Bool) (_ : J) => false) 0 :=
      fun _ => ⟨∅, by simp, fun _ _ _ => rfl⟩
    refine ⟨_, (hd.bnet F).mono ?_, fun _ => Subsingleton.elim _ _⟩
    simpa only [Fintype.card_eq_zero, mul_zero, add_zero] using
      hi.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (100 + w) ^ (c + 2)))
  · obtain ⟨idx⟩ : Nonempty (J ↪ B w) := Function.Embedding.nonempty_of_card_le (by simpa using hj)
    obtain ⟨k, t, he⟩ := read_flag hw
    obtain ⟨g, hg, hg'⟩ := (hf (Function.invFun idx)).unpack idx
    let a (x : J × slots (word w) → Bool) (j : J) := t (x (j, k))
    have ha : Depends a 1 := fun j => ⟨{(j, k)}, by simp, fun x y h => congrArg t (h _ (by simp))⟩
    refine ⟨_, (hg.comp (ha.bnet F)).mono ?_, fun s => funext fun j => ?_⟩
    · rw [Fintype.card_prod, card_slots, wd_word]
      rw [show localCost 1 = 34 by decide]
      exact le_trans (le_of_eq (by ring)) hsize
    · have h := hg' s j k
      rw [Function.leftInverse_invFun idx.injective j] at h
      exact (congrArg t h).trans (he _)

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end
end

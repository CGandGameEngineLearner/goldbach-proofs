import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book018
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book020
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring Transcript
open scoped Classical

namespace Fmt

abbrev Port (m V k : ℕ) := Σ s : Slot (2 ^ m) V k, Fin (capacity s)

abbrev payload (m V k : ℕ) : Format := ⟨Port m V k → Bool, Port m V k, Equiv.refl _⟩

theorem width_payload (m V k : ℕ) : (payload m V k).width ≤ (k + 1) * (2 * V) := by
  simpa only [Format.width, payload, Fintype.card_sigma, Fintype.card_fin] using
    sum_capacity (2 ^ m) V k

end Fmt

variable {m V k : ℕ}

structure Payload (m V k : ℕ) where
  length : B m → ℕ
  total : ∑ i, max 1 (length i) ≤ V
  longest : ∀ i, length i ≤ 2 ^ k

namespace Payload
variable (p : Payload m V k)

abbrev Bit := Σ i, Fin (p.length i)

def seat : Selector (B m) (Slot (2 ^ m) V k) :=
  Selector.packed (fun i => max 1 (p.length i)) (fun _ => lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (by simp)
    p.total (fun i => max_le (Nat.two_pow_pos k) (p.longest i))

theorem fits (i : B m) : p.length i ≤ capacity (p.seat.write i) :=
  (le_max_right 1 _).trans (Selector.packed_size (fun t => max 1 (p.length t)) _ _ _ _ i)

def wire : p.Bit ↪ Fmt.Port m V k :=
  Function.Embedding.sigmaMap ⟨p.seat.write, p.seat.injective⟩ (fun i => Fin.castLEEmb (p.fits i))

def store (f : p.Bit → Bool) : (Fmt.payload m V k).obj :=
  Function.extend p.wire f (fun _ => false)

@[simp] theorem read_store (f : p.Bit → Bool) (i : p.Bit) : p.store f (p.wire i) = f i :=
  p.wire.injective.extend_apply _ _ _

theorem padding (f : p.Bit → Bool) (i : Fmt.Port m V k) (hi : i ∉ Set.range p.wire) :
    p.store f i = false := Function.extend_apply' _ _ _ hi

theorem store_unique (f : p.Bit → Bool) (x : (Fmt.payload m V k).obj)
    (hr : ∀ i, x (p.wire i) = f i) (hz : ∀ i ∉ Set.range p.wire, x i = false) :
    x = p.store f := by
  funext i
  by_cases hi : i ∈ Set.range p.wire
  · obtain ⟨j, rfl⟩ := hi
    rw [hr, read_store]
  · rw [hz _ hi, padding _ _ _ hi]

theorem store_injective : Function.Injective p.store := by
  intro x y he
  funext i
  simpa using congrFun he (p.wire i)

end Payload
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

structure Pattern (F : Type) (d k e : ℕ) where
  width : B k → B e → ℕ
  direction : B k → B e → Bool
  peer : B k → B e → Option (B d × B k × B e)
  value : (j : B k) → (∀ s : B e, Fin (width j s) → Bool) → F

structure Scheme (F : Type) where
  m : ℕ
  d : ℕ
  h : ℕ
  k : ℕ
  e : ℕ
  ℓ : ℕ
  decode : B ℓ → Pattern F d k e

namespace Scheme
variable {F : Type} (S : Scheme F)

abbrev format := Fmt.rows S.m S.d S.h (.addr S.ℓ)
abbrev Vtx := B S.m × B S.h × B S.k
abbrev Span := S.Vtx × B S.e

variable (r : S.format.obj)

def pattern (v : S.Vtx) := S.decode ((r v.1).2 v.2.1)

def width (p : S.Span) := (S.pattern r p.1).width p.1.2.2 p.2

def direction (p : S.Span) := (S.pattern r p.1).direction p.1.2.2 p.2

def peer (p : S.Span) : Option S.Span :=
  ((S.pattern r p.1).peer p.1.2.2 p.2).map
    fun t => (((r p.1.1).1 t.1, p.1.2.1, t.2.1), t.2.2)

def Proper : Prop := ∀ p q, S.peer r p = some q →
  S.peer r q = some p ∧ S.width r p = S.width r q ∧ S.direction r p ≠ S.direction r q

abbrev Pin := Σ p : S.Span, Fin (S.width r p)
abbrev LocalPin (v : S.Vtx) := Σ s : B S.e, Fin (S.width r (v, s))
abbrev exposed := {p : S.Pin r // S.peer r p.1 = none}

def port (v : S.Vtx) (p : S.LocalPin r v) : S.Pin r := ⟨(v, p.1), p.2⟩

def table (v : S.Vtx) (x : S.LocalPin r v → Bool) :=
  (S.pattern r v).value v.2.2 fun s i => x ⟨s, i⟩

def Joins (p q : S.Pin r) : Prop := S.peer r p.1 = some q.1 ∧ p.2.val = q.2.val

def Agrees (x : S.exposed r → Bool) (y : S.Pin r → Bool) : Prop :=
  (∀ p, y p.val = x p) ∧ ∀ p q, S.Joins r p q → y p = y q

def eval [Field F] (x : S.exposed r → Bool) :=
  ∑ y : S.Pin r → Bool, if S.Agrees r x y then ∏ v, S.table r v (y ∘ S.port r v) else 0

end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Pattern
open Coloring Transcript

variable {F : Type} {d k e : ℕ} (P : Pattern F d k e) (j : B k)

abbrev Pin := Σ s, Fin (P.width j s)
private abbrev Side (b : Bool) := {s // P.direction j s = b}
private abbrev lengths (b : Bool) (s : P.Side j b) := P.width j s.1
private abbrev Group (b : Bool) := Σ s, Fin (P.lengths j b s)

def wire (b : Bool) := word (Fintype.card (Lex (P.Group j b)))

private def serial (b : Bool) : slots (P.wire j b) ≃ P.Group j b :=
  ((positions (P.wire j b)).trans (finCongr (wd_word _))).trans
    ((Fintype.orderIsoFinOfCardEq (Lex (P.Group j b)) rfl).toEquiv.trans ofLex)

private def flat (b : Bool) (q : P.Group j b) : P.Pin j := ⟨q.1.1, q.2⟩

private theorem flat_inj (b : Bool) : Function.Injective (P.flat j b) := by
  rintro ⟨⟨s, h⟩, i⟩ ⟨⟨t, h'⟩, l⟩ he
  have eq : s = t := congrArg Sigma.fst he
  subst t
  have : i = l := Fin.ext (congrArg (fun x => x.2.val) he)
  rw [this]

private def sides : P.Group j false ⊕ P.Group j true ≃ P.Pin j :=
  Equiv.ofBijective (Sum.elim (P.flat j false) (P.flat j true)) (by
    constructor
    · rintro (i|i) (l|l) h
      · exact congrArg Sum.inl (P.flat_inj j _ h)
      · have he : i.1.1 = l.1.1 := congrArg Sigma.fst h
        have := i.1.2
        rw [he, l.1.2] at this
        cases this
      · have he : i.1.1 = l.1.1 := congrArg Sigma.fst h
        have := i.1.2
        rw [he, l.1.2] at this
        cases this
      · exact congrArg Sum.inr (P.flat_inj j _ h)
    · rintro ⟨s, i⟩
      cases h : P.direction j s
      · exact ⟨.inl ⟨⟨s, h⟩, i⟩, rfl⟩
      · exact ⟨.inr ⟨⟨s, h⟩, i⟩, rfl⟩)

def orderedPin : slots (P.wire j false) ⊕ slots (P.wire j true) ≃ P.Pin j :=
  ((P.serial j false).sumCongr (P.serial j true)).trans (P.sides j)

theorem pin_side (i : slots (P.wire j false) ⊕ slots (P.wire j true)) :
    P.direction j (P.orderedPin j i).1 = i.isRight := by
  cases i with
  | inl i => exact (P.serial j false i).1.2
  | inr i => exact (P.serial j true i).1.2

def orderedTable : Table F :=
  ⟨P.wire j false, P.wire j true, fun x y => P.value j fun s i =>
    Sum.elim (bits (P.wire j false) x) (bits (P.wire j true) y) ((P.orderedPin j).symm ⟨s, i⟩)⟩

theorem sample_ordered (t : P.Pin j → Bool) :
    sample (P.orderedTable j) (t ∘ P.orderedPin j) = P.value j (fun s i => t ⟨s, i⟩) := by
  unfold sample orderedTable
  apply congrArg (P.value j)
  funext s i
  simp only [Equiv.apply_symm_apply]
  have h (x : slots (P.wire j false) ⊕ slots (P.wire j true)) :
      Sum.elim (t ∘ P.orderedPin j ∘ Sum.inl) (t ∘ P.orderedPin j ∘ Sum.inr) x =
        t (P.orderedPin j x) := by cases x <;> rfl
  rw [← Function.comp_assoc, ← Function.comp_assoc] at h
  rw [h, Equiv.apply_symm_apply]

def start (s : B e) :=
  Processor.start (P.lengths j (P.direction j s)) ⟨s, rfl⟩

private theorem start_eq (b : Bool) (s : P.Side j b) :
    P.start j s.1 = Processor.start (P.lengths j b) s := by
  obtain ⟨s, h⟩ := s
  subst b
  rfl

theorem start_left {s t : B e} (h : P.direction j s = P.direction j t) (ht : s < t) :
    P.start j s + P.width j s ≤ P.start j t := by
  rw [P.start_eq j _ ⟨s, h⟩]
  exact Processor.start_left (P.lengths j _) ⟨s, h⟩ ⟨t, rfl⟩ ht

private theorem serial_position (b : Bool) (i : slots (P.wire j b)) :
    (positions (P.wire j b) i).val = P.start j (P.serial j b i).1.1 + (P.serial j b i).2.val := by
  rw [P.start_eq]
  let g := Fintype.orderIsoFinOfCardEq (Lex (P.Group j b)) rfl
  let x := (finCongr (wd_word (Fintype.card (Lex (P.Group j b))))) (positions (P.wire j b) i)
  calc
    _ = (g.symm (g x)).val := by rw [OrderIso.symm_apply_apply]; rfl
    _ = _ := Processor.serial_rank (P.lengths j b) rfl (g x)

theorem position_left (i : slots (P.wire j false)) :
    (positions (P.wire j false) i).val = P.start j (P.orderedPin j (.inl i)).1 +
      (P.orderedPin j (.inl i)).2.val := P.serial_position j false i

theorem position_right (i : slots (P.wire j true)) :
    (positions (P.wire j true) i).val = P.start j (P.orderedPin j (.inr i)).1 +
      (P.orderedPin j (.inr i)).2.val := P.serial_position j true i

end OAI.LinearAlgebra.MatrixExponent.Assembly.Pattern
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring

abbrev Input (d h e k ℓ : ℕ) :=
  Format.pair (.vec h .bit) (.pair (.vec h (Fmt.occ d h e k ℓ)) (.vec h (.vec d (.addr ℓ))))

abbrev Labels (h ℓ d : ℕ) := Format.pair (.addr h) (.pair (.addr ℓ) (.addr d))

def rowIndex (h e : ℕ) : B (h + e) ≃ B h × B e :=
  (finCongr (pow_add 2 h e)).trans finProdFinEquiv.symm

variable {d h e k ℓ : ℕ}

def rows (x : (Input d h e k ℓ).obj) : Rows (h + e) (Labels h ℓ d).width :=
  let block i := (rowIndex h e i).1
  let stub i := (x.2.1 (block i)).2 (rowIndex h e i).2
  let code := (Labels h ℓ d).serial
  (fun i => (stub i).1, fun i => x.1 (block i),
   fun i => code (0, (x.2.1 (block i)).1, 0), fun i => code (block i, 0, 0),
   fun i => code (0, x.2.2 (block i) (stub i).2.1, (stub i).2.1))

theorem width_labels (h ℓ d : ℕ) : (Labels h ℓ d).width = h + (ℓ + d) := by simp [Labels]

variable (F : Type) [Field F]

theorem read_one (U : Format) {t : ℕ} (hh : d ≤ t) (hl : U.width ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F 0 t (.pair (.addr d) (.vec d U)) U (fun x => x.2 x.1) 12 := by
  let A := Format.pair (.addr d) (.vec d U)
  have ha : A.width ≤ 2 ^ d * (100 + t) ^ 2 := by
    simp only [A, Format.width_pair, Format.width_vec, Format.width_addr]
    calc
      _ ≤ 2 ^ d * d + 2 ^ d * U.width := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
      _ ≤ _ := by rw [← mul_add]; gcongr; ring_nf; omega
  have hi : (Perm d).width ≤ 2 ^ d * (100 + t) ^ 2 :=
    (column_width _ hh).trans (by gcongr; omega)
  have hv : Cheap F d t A (Perm d) (fun x _ => x.1) 3 :=
    Cheap.project F ha hi (fun j => Sum.inl j.2) (fun _ _ => rfl)
  have hs := ((Cheap.id F ha).snd.pair hv).comp (Cheap.lookup F d t U hh hl)
  have hk : U.width ≤ 2 ^ d * (100 + t) ^ 1 := by
    rw [pow_one]
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.mul_le_mul_left _ (by omega))
  have hm : (Format.vec d U).width ≤ 2 ^ d * (100 + t) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have out : Cheap F d t (.vec d U) U (fun x => x 0) 2 :=
    Cheap.project F hm hk (fun j => (0, j)) (fun _ _ => rfl)
  obtain ⟨m, hm, hc⟩ := (hs.comp out).mono (d := 11) (by decide)
  refine ⟨m, hm, hc.trans ?_⟩
  rw [pow_zero, one_mul, show 12 = 11 + 1 from rfl, pow_succ' (100 + t) 11]
  exact Nat.mul_le_mul_right _ (by omega)

theorem input_bound (t : ℕ) (h₁ : d ≤ t) (h₂ : k ≤ t) (h₃ : ℓ ≤ t) (hd : 2 ^ d ≤ t) :
    (Input d h e k ℓ).width ≤ 2 ^ (h + e) * (100 + t) ^ 2 := by
  unfold Input
  rw [Format.width_pair, Format.width_pair, Format.width_vec, Format.width_bit, Format.width_vec,
    Fmt.width_occ, Format.width_vec, Format.width_vec, Format.width_addr, ← mul_add, ← mul_add,
    pow_add, mul_assoc]
  apply Nat.mul_le_mul_left
  have he : 0 < 2 ^ e := by positivity
  calc
    _ ≤ 2 ^ e * (1 + (ℓ + (1 + (d + k)) + 2 ^ d * ℓ)) := by
      simp only [mul_add]
      have := Nat.le_mul_of_pos_left ℓ he
      have := Nat.le_mul_of_pos_left (2 ^ d * ℓ) he
      omega
    _ ≤ _ := by gcongr; nlinarith only [h₁, h₂, h₃, Nat.mul_le_mul hd h₃]

theorem cheap_rows (d h e k ℓ t : ℕ) (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t)
    (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Input d h e k ℓ) (RowFmt (h + e) (Labels h ℓ d).width) rows 30 := by
  let A := Input d h e k ℓ
  let b i := (rowIndex h e i).1
  let j i := (rowIndex h e i).2
  let stub (x : A.obj) i := (x.2.1 (b i)).2 (j i)
  have wt := ht
  rw [Rows.overhead, width_labels] at wt
  have ha := input_bound (h := h) (e := e) t (show d ≤ t by omega) hw (show ℓ ≤ t by omega) hd
  have hc (i : ℕ) (hi : i ≤ t) : (Column (h + e) i).width ≤ 2 ^ (h + e) * (100 + t) ^ 2 :=
    (column_width _ hi).trans (by gcongr; omega)
  have hb : (Format.vec (h + e) .bit).width ≤ 2 ^ (h + e) * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_bit]
    exact Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  have hn : (Format.vec (h + e) (.vec d (.addr ℓ))).width ≤ 2 ^ (h + e) * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have active : Cheap F (h + e) t A (.vec (h + e) .bit) (fun x i => (stub x i).1) 3 :=
    Cheap.project F ha hb (fun z => .inr (.inl (b z.1, .inr (j z.1, .inl z.2)))) (fun _ _ => rfl)
  have thick : Cheap F (h + e) t A (.vec (h + e) .bit) (fun x i => x.1 (b i)) 3 :=
    Cheap.project F ha hb (fun z => .inl (b z.1, z.2)) (fun _ _ => rfl)
  have label : Cheap F (h + e) t A (Column (h + e) ℓ) (fun x i => (x.2.1 (b i)).1) 3 :=
    Cheap.project F ha (hc ℓ (by omega)) (fun z => .inr (.inl (b z.1, .inl z.2))) (fun _ _ => rfl)
  have near : Cheap F (h + e) t A (Column (h + e) d) (fun x i => (stub x i).2.1) 3 :=
    Cheap.project F ha (hc d (by omega))
      (fun z => .inr (.inl (b z.1, .inr (j z.1, .inr (.inl z.2))))) (fun _ _ => rfl)
  have remote : Cheap F (h + e) t A (.vec (h + e) (.vec d (.addr ℓ))) (fun x i => x.2.2 (b i)) 3 :=
    Cheap.project F ha hn (fun z => .inr (.inr (b z.1, z.2))) (fun _ _ => rfl)
  have addr := (near.pair remote).zip.comp
    (Cheap.map (fun _ => _) (fun _ => read_one (d := d) F (.addr ℓ) (by omega) (by simp; omega) hd))
  have zero (i : ℕ) (hi : i ≤ t) : Cheap F (h + e) t A (Column (h + e) i) (fun _ _ => 0) 3 :=
    Cheap.const F ha (hc i hi) (fun _ => 0)
  have keys := cheap_keys (Labels h ℓ d) F (h + e) (show (Labels h ℓ d).width ≤ t by rw [width_labels]; omega)
  have block := Cheap.const F ha (hc h (by omega)) b
  have src := ((zero h (by omega)).pair (label.pair (zero d (by omega))).zip).zip.comp keys
  have item := (block.pair ((zero ℓ (by omega)).pair (zero d (by omega))).zip).zip.comp keys
  have dest := ((zero h (by omega)).pair (addr.pair near).zip).zip.comp keys
  exact (active.pair (thick.pair (src.pair (item.pair dest)))).mono (by decide)

theorem cheap_match (d h e k ℓ t : ℕ) (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t)
    (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Input d h e k ℓ) (.pair (.vec (h + e) .bit) (Perm (h + e)))
      (fun x => (rows x).control) 151 :=
  ((cheap_rows F d h e k ℓ t ht hw hd).comp ((Rows.cheap_control F _ _).widen ht)).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme

open Coloring
open scoped Classical
variable {F : Type} (S : Scheme F) (r : S.format.obj)

def owner (i : S.exposed r) : B S.m := i.val.1.1.1

abbrev fiber (i : B S.m) := {a : S.exposed r // S.owner r a = i}

def load (i : B S.m) := Fintype.card (S.fiber r i)

def Fits (V k : ℕ) : Prop :=
  (∑ i, max 1 (S.load r i)) ≤ V ∧ ∀ i, S.load r i ≤ 2 ^ k

def spanRows := S.h + S.k + S.e

def hostSpan : B S.m × B S.spanRows ≃ S.Span :=
  ((Equiv.refl _).prodCongr
    ((Match.rowIndex (S.h + S.k) S.e).trans
      ((Match.rowIndex S.h S.k).prodCongr (.refl _)))).trans (Equiv.prodAssoc _ _ _).symm

def spanIndex (p : S.Span) := (S.hostSpan.symm p).2

@[simp] theorem hostSpan_owner (i : B S.m) (t : B S.spanRows) : (S.hostSpan (i, t)).1.1 = i := rfl

@[simp] theorem spanIndex_hostSpan (i : B S.m) (t : B S.spanRows) :
    S.spanIndex (S.hostSpan (i, t)) = t := by rw [spanIndex, Equiv.symm_apply_apply]

@[simp] theorem hostSpan_spanIndex (p : S.Span) : S.hostSpan (p.1.1, S.spanIndex p) = p :=
  S.hostSpan.apply_symm_apply p

def extent (i : B S.m) (t : B S.spanRows) :=
  let p := S.hostSpan (i, t)
  if S.peer r p = none then S.width r p else 0

private def localBits (i : B S.m) : S.fiber r i ≃ Σ t, Fin (S.extent r i t) := by
  have he (a : S.fiber r i) : S.hostSpan (i, S.spanIndex a.val.val.1) = a.val.val.1 :=
    (congrArg (fun z => S.hostSpan (z, S.spanIndex a.val.val.1)) a.2.symm).trans
      (S.hostSpan_spanIndex _)
  let f : S.fiber r i → Σ t, Fin (S.extent r i t) := fun a =>
    ⟨S.spanIndex a.val.val.1, a.val.val.2.val, by
      unfold extent
      rw [he]
      simp only [a.val.property, ite_true]
      exact a.val.val.2.isLt⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b heq
    have h₁ : S.spanIndex a.val.val.1 = S.spanIndex b.val.val.1 := congrArg Sigma.fst heq
    have h₂ : a.val.val.2.val = b.val.val.2.val := congrArg (fun i => i.2.val) heq
    have h₃ : a.val.val.1 = b.val.val.1 := by rw [← he a, ← he b, h₁]
    exact Subtype.ext (Subtype.ext (Sigma.ext h₃ ((Fin.heq_ext_iff (congrArg _ h₃)).mpr h₂)))
  · rintro ⟨t, b⟩
    let u := S.hostSpan (i, t)
    have hb : b.val < if S.peer r u = none then S.width r u else 0 := b.isLt
    split at hb
    swap
    · omega
    rename_i hu
    let p : S.fiber r i := ⟨⟨⟨u, ⟨b.val, hb⟩⟩, hu⟩, rfl⟩
    have hp : (f p).1 = t := S.spanIndex_hostSpan _ _
    exact ⟨p, Sigma.ext hp ((Fin.heq_ext_iff (congrArg _ hp)).mpr rfl)⟩

theorem load_eq (i : B S.m) : S.load r i = ∑ j, S.extent r i j := by
  unfold load
  rw [Fintype.card_congr (S.localBits r i), Fintype.card_sigma]
  simp

def serial (i : B S.m) : S.fiber r i ≃ Fin (S.load r i) :=
  (S.localBits r i).trans (finSigmaFinEquiv.trans (finCongr (S.load_eq r i).symm))

variable {V k : ℕ} (h : S.Fits r V k)

def payload : Payload S.m V k := ⟨S.load r, h.1, h.2⟩

def index : S.exposed r ≃ (S.payload r h).Bit :=
  (Equiv.sigmaFiberEquiv (S.owner r)).symm.trans (Equiv.sigmaCongrRight (S.serial r))

def start (i : B S.m) (t : B S.spanRows) := ∑ j with j < t, S.extent r i j

private theorem strict_sum {n : ℕ} (f : Fin n → ℕ) (b : Fin n) :
    (∑ i : Fin b.val, f (i.castLE b.isLt.le)) = ∑ i with i < b, f i := by
  let e : Fin b.val ≃ {i // i < b} :=
    { toFun := fun i => ⟨i.castLE b.isLt.le, i.isLt⟩
      invFun := fun i => ⟨i.val.val, i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Finset.sum_subtype (p := (· < b)) _ Finset.mem_filter_univ]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem index_val (a : S.exposed r) :
    (S.index r h a).2.val = S.start r (S.owner r a) (S.spanIndex a.val.1) + a.val.2.val := by
  let i := S.owner r a
  let q := S.localBits r i ⟨a, rfl⟩
  change (finSigmaFinEquiv q).val = _
  rw [finSigmaFinEquiv_apply, strict_sum]
  rfl

def wire : S.exposed r ↪ Fmt.Port S.m V k :=
  (S.index r h).toEmbedding.trans (S.payload r h).wire

def store (x : S.exposed r → Bool) : (Fmt.payload S.m V k).obj :=
  (S.payload r h).store (x ∘ (S.index r h).symm)

@[simp] theorem read_store (x : S.exposed r → Bool) (i : S.exposed r) :
    S.store r h x (S.wire r h i) = x i := by
  simp [store, wire]

theorem store_unique (x : S.exposed r → Bool) (y : (Fmt.payload S.m V k).obj)
    (hx : ∀ i, y (S.wire r h i) = x i) (hy : ∀ i ∉ Set.range (S.wire r h), y i = false) :
    y = S.store r h x := by
  apply Payload.store_unique
  · intro i
    simpa [wire] using hx ((S.index r h).symm i)
  · intro i hi
    exact hy i fun ⟨j, hj⟩ => hi ⟨S.index r h j, hj⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

private abbrev Names (m : ℕ) := Format.pair (.addr m) (.addr m)

private def sorted {m : ℕ} (z : B m × B m) := if z.1 < z.2 then z else z.swap

private theorem sorted_swap {m : ℕ} (a b : B m) : sorted (a, b) = sorted (b, a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [sorted, h, not_lt.mpr h.le]
  · rfl
  · simp [sorted, h, not_lt.mpr h.le]

private theorem cheap_sorted (F : Type) [Field F] {m t : ℕ} (hm : m ≤ t) :
    Cheap F 0 t (Names m) (Names m) sorted 12 := by
  have lt : Cheap F 0 t (Names m) .bit (fun z => decide (z.1 < z.2)) 3 := by
    refine ⟨_, numeric_lt F m, ?_⟩
    simp only [Format.width_pair, Format.width_addr]
    rw [Format.width_bit]
    ring_nf
    omega
  have hw : (Names m).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [Names]; ring_nf; omega
  have a := Cheap.id F hw
  have l := (a.pair lt).comp ((cheap_select F m).widen hm)
  have r := ((a.snd.pair a.fst).pair lt).comp ((cheap_select F m).widen hm)
  convert (l.pair r).mono (d := 12) (by decide) using 1
  funext z
  obtain ⟨x, y⟩ := z
  by_cases he : x < y <;> simp [sorted, he]

variable {j m : ℕ} (host p : B j → B m)

private def keys := (Names m).keys (fun i => sorted (host i, p i))

private def neighbor (i : B j) :=
  if host i = p i then i else other (keys host p) i

private theorem reverse_eq
    (h : ∀ i, p i ≠ host i → ∃! l, p i = host l ∧ p l = host i)
    (i l : B j) (hi : p i ≠ host i) (hl : p i = host l ∧ p l = host i) :
    neighbor host p i = l := by
  have hn : l ≠ i := fun he => hi (he ▸ hl.1)
  have he : keys host p l = keys host p i := by
    unfold keys Format.keys
    simp only [Function.comp_apply, ← hl.1, hl.2, sorted_swap]
  rw [neighbor, ite_eq_right hi.symm]
  let t := other (keys host p) i
  obtain ⟨ht, hne⟩ := other_spec (keys host p) i
  have hti : t ≠ i := hne l he hn
  have hh : sorted (host t, p t) = sorted (host i, p i) := (Names m).serial.injective ht
  have hk : (host t = host i ∧ p t = p i) ∨ (p i = host t ∧ p t = host i) := by
    unfold sorted at hh
    split_ifs at hh <;> simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hh <;> tauto
  rcases hk with hk | hk
  · have hn' : p l ≠ host l := by rw [hl.2, ← hl.1]; exact hi.symm
    exact (hti ((h l hn').unique ⟨hl.2.trans hk.1.symm, hk.2.trans hl.1⟩ ⟨hl.2, hl.1⟩)).elim
  · exact (h i hi).unique hk hl

theorem contacts (F : Type) [Field F] (j m : ℕ) (host : B j → B m) :
    ∃ f : (B j → B m) → B j → B j,
      Cheap F j (j + 3 * m + 1) (.vec j (.addr m)) (Perm j) f 200 ∧
      ∀ p, (∀ i, p i ≠ host i → ∃! l, p i = host l ∧ p l = host i) →
        Function.Bijective (f p) ∧ ∀ i, host (f p i) = p i := by
  refine ⟨neighbor host, ?_, fun p h => ?_⟩
  · let t := j + 3 * m + 1
    have hm : m ≤ t := by omega
    have hj : j ≤ t := by omega
    have hw : j + (Names m).width ≤ t := by simp [Names]; omega
    have a := column_width j hm
    have pair := ((Cheap.const F a a host).pair (Cheap.id F a)).zip
    have sort := pair.comp (Cheap.map _ (fun _ => cheap_sorted F hm))
    have key := sort.comp (cheap_keys (Names m) F j (k := t) (by omega))
    have peer := key.comp ((cheap_other F j _).widen hw)
    have eq := pair.comp (Cheap.map _ (fun _ => cheap_eq F hm))
    have self := Cheap.const F a (column_width j hj) id
    have pick := (((self.pair peer).zip.pair eq).zip.comp (Cheap.map _ (fun _ => (cheap_select F j).widen hj)))
    convert pick.mono (d := 200) (by decide) using 1
    funext p i
    simp [neighbor, keys]
  · have both (i : B j) : neighbor host p (neighbor host p i) = i ∧
        host (neighbor host p i) = p i := by
      by_cases he : p i = host i
      · have hi : neighbor host p i = i := ite_eq_left he.symm
        rw [hi, hi]
        exact ⟨rfl, he.symm⟩
      · obtain ⟨l, hl, _⟩ := h i he
        have hn : p l ≠ host l := by rw [hl.2, ← hl.1]; exact Ne.symm he
        rw [reverse_eq host p h i l he hl]
        exact ⟨reverse_eq host p h l i hn ⟨hl.2, hl.1⟩, hl.1.symm⟩
    exact ⟨Function.Involutive.bijective (fun i => (both i).1), fun i => (both i).2⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u v n m d : ℕ} {L : Set (Table F)}
  {I : Type*} (A : Format)

abbrev Fmt.bank (m d : ℕ) (A : Format) := Format.vec m (.pair (.vec d (.addr m)) A)

namespace Fmt

def Reciprocal (x : (bank m d A).obj) := ∀ i j, (x i).1 j ≠ i →
  ∃! l, (x ((x i).1 j)).1 l = i

def gather (x : (bank m d A).obj) (i : B m) (j : B d) := (x ((x i).1 j)).2

end Fmt

private abbrev Col (m d : ℕ) := Format.vec (m + d) (.addr m)
private abbrev Vec (m d : ℕ) (A : Format) := Format.vec (m + d) A

private def targets (x : (Fmt.bank m d A).obj) (j : B (m + d)) :=
  (x (Match.rowIndex m d j).1).1 (Match.rowIndex m d j).2

private def hosts (m d : ℕ) (j : B (m + d)) := (Match.rowIndex m d j).1

private theorem reciprocal_edges (x : (Fmt.bank m d A).obj) (h : Fmt.Reciprocal A x)
    (i : B (m + d)) (hi : targets A x i ≠ hosts m d i) :
    ∃! l, targets A x i = hosts m d l ∧ targets A x l = hosts m d i := by
  let e := Match.rowIndex m d
  obtain ⟨t, ht, hu⟩ := h (e i).1 (e i).2 hi
  refine ⟨e.symm (targets A x i, t), ?_, fun j hj => ?_⟩
  · simpa only [targets, hosts, e, Equiv.apply_symm_apply, true_and] using ht
  · apply e.injective
    rw [e.apply_symm_apply]
    refine Prod.ext hj.1.symm (hu _ ?_)
    change (x (targets A x i)).1 (e j).2 = (e i).1
    rw [hj.1]
    exact hj.2

private theorem packets (hu : 3 ≤ u) (f : (Col m d).obj → (Perm (m + d)).obj)
    (hf : Circuit F (Col m d) (Perm (m + d)) f n) :
    Map F u L (Fmt.bank m d A) (exchangeIn A (m + d))
      (fun x => (f (targets A x), fun j => (x (hosts m d j)).2))
      (4 * (7 * (Fmt.bank m d A).width + 2 * ((Col m d).width + (Vec m d A).width) + n)) := by
  let X := Fmt.bank m d A
  have select : Circuit F X (Col m d) (targets A) (X.width + 2 * (Col m d).width) :=
    Circuit.project (fun p => let q := Match.rowIndex m d p.1; (q.1, .inl (q.2, p.2))) (fun _ _ => rfl)
  have data : Circuit F X (Vec m d A) (fun x j => (x (hosts m d j)).2)
      (X.width + 2 * (Vec m d A).width) :=
    Circuit.project (fun p => (hosts m d p.1, .inr p.2)) (fun _ _ => rfl)
  exact (Map.circuit hu ((select.comp hf).pair data)).mono (by unfold X; omega)

def gatherCost (m d v n : ℕ) :=
  4 * n + 4 * (2 ^ (m + d) * (100 + (m + d + 3 * m + 1)) ^ 200) + 1100 * 2 ^ (m + d) * (m + d + v + 1)

theorem gather_neighbors (hu : 3 ≤ u) (ht : Access F u L (m + d) v n) (ha : A.width ≤ v)
    (X : I → (Fmt.bank m d A).obj) (hx : ∀ i, Fmt.Reciprocal A (X i)) :
    Computes F u L (Fmt.bank m d A) (.vec m (.vec d A)) X (fun i => Fmt.gather A (X i))
      (fun _ => 1) (gatherCost m d v n) := by
  obtain ⟨f, ⟨c, hf, hc⟩, he⟩ := contacts F (m + d) m (hosts m d)
  let out := Format.vec m (.vec d A)
  have post : Map F u L (exchangeOut A (m + d)) out
      (fun x i j => x ((Match.rowIndex m d).symm (i, j)))
      (4 * ((Vec m d A).width + 2 * out.width)) :=
    Map.circuit hu (Circuit.project (fun z => ((Match.rowIndex m d).symm (z.1, z.2.1), z.2.2))
      fun _ _ => rfl)
  have pre := packets (L := L) A hu f hf
  have k := pre.then_kernel (ht A ha)
  let y i j := (X i (targets A (X i) j)).2
  have relay : Computes F u L (Fmt.bank m d A) (exchangeOut A (m + d))
      X y (fun _ => 1) _ := ⟨_, k, fun i z => by
        obtain ⟨hh, hh'⟩ := he _ (reciprocal_edges A (X i) (hx i))
        have hy : (fun j => (X i (hosts m d j)).2) ∘ f (targets A (X i)) = y i :=
          funext fun j => congrArg (fun l => (X i l).2) (hh' j)
        simp only [exchange, hh, true_and, hy, eq_comm]⟩
  have h := relay.comp (Computes.of_map (x := y) post (y := fun i => Fmt.gather A (X i)) (by
    intro i; funext j l
    simp only [y, targets, Fmt.gather, Equiv.apply_symm_apply]))
  simp only [mul_one] at h
  refine h.mono ?_
  have hc' : c ≤ 2 ^ (m + d) * (100 + (m + d + 3 * m + 1)) ^ 200 :=
    (Nat.le_add_left _ _).trans hc
  have hv : 2 ^ m * A.width ≤ 2 ^ (m + d) * v :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)) ha
  have ha' := Nat.mul_le_mul_left (2 ^ (m + d)) ha
  simp only [out, Fmt.bank, Col, Vec, Format.width_vec, Format.width_pair, Format.width_addr,
    gatherCost, mul_add, ← mul_assoc, ← pow_add]
  simp only [mul_assoc]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring

abbrev Rows (m d : ℕ) := Format.vec m (.vec d (.addr m))

variable {m d : ℕ} (g : B m → B d → B m)

def Reach : ℕ → B m → B m → Prop
  | 0, x, y => x = y
  | r + 1, x, y => ∃ z, (z = x ∨ ∃ i, g x i = z) ∧ Reach r z y

theorem Reach.refl (r : ℕ) (x : B m) : Reach g r x x := by
  induction r with
  | zero => rfl
  | succ r ih => exact ⟨x, Or.inl rfl, ih⟩

variable {g} {r : ℕ} {x y z : B m}

theorem Reach.tail (h : Reach g r x y) (he : z = y ∨ ∃ i, g y i = z) :
    Reach g (r + 1) x z := by
  induction r generalizing x with
  | zero =>
    change x = y at h
    subst x
    exact ⟨z, he, rfl⟩
  | succ r ih =>
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, ha, ih h⟩

theorem Reach.symm (h : Reach g r x y) (hg : ∀ i j, g i j ≠ i → ∃ l, g (g i j) l = i) :
    Reach g r y x := by
  induction r generalizing x with
  | zero => exact Eq.symm h
  | succ r ih =>
    obtain ⟨a, ha, h⟩ := h
    apply (ih h).tail
    by_cases he : a = x
    · exact .inl he.symm
    · obtain ⟨i, rfl⟩ := ha.resolve_left he
      exact .inr (hg _ _ he)

def Walk (d : ℕ) : ℕ → Type
  | 0 => Unit
  | r + 1 => Option (B d) × Walk d r

instance walkFinite (d : ℕ) : (r : ℕ) → Fintype (Walk d r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r + 1 =>
    let _ := walkFinite d r
    inferInstanceAs (Fintype (Option (B d) × Walk d r))

private def stay (d : ℕ) : (r : ℕ) → Walk d r
  | 0 => ()
  | r + 1 => (none, stay d r)

instance (d r : ℕ) : Nonempty (Walk d r) := ⟨stay d r⟩

private theorem walk_card (d r : ℕ) : Fintype.card (Walk d r) ≤ 2 ^ ((d + 1) * r) := by
  induction r with
  | zero => exact (Fintype.card_unit).le
  | succ r ih =>
    change Fintype.card (Option (B d) × Walk d r) ≤ _
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Nat.mul_succ, pow_add,
      Nat.mul_comm (2 ^ ((d + 1) * r))]
    apply Nat.mul_le_mul _ ih
    rw [pow_succ]
    have := Nat.two_pow_pos d
    omega

private def code (d r : ℕ) : Walk d r ↪ B ((d + 1) * r) :=
  let e := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (walk_card d r))
  e.trans (Equiv.swap (e (stay d r)) 0).toEmbedding

def path (d r : ℕ) := Function.invFun (code d r)

def run (g : B m → B d → B m) : (r : ℕ) → Walk d r → B m → B m
  | 0, _, x => x
  | r + 1, w, x => run g r w.2 (w.1.elim x (g x))

theorem path_surjective (d r : ℕ) : Function.Surjective (path d r) :=
  fun w => ⟨code d r w, Function.leftInverse_invFun (code d r).injective w⟩

def walks (r : ℕ) (g : B m → B d → B m) (x : B m) (i : B ((d + 1) * r)) :=
  run g r (path d r i) x

private theorem reach_iff : Reach g r x y ↔ ∃ w, run g r w x = y := by
  induction r generalizing x with
  | zero => exact ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  | succ r ih =>
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨w, hw⟩ := ih.mp h
      rcases ha with rfl | ⟨i, rfl⟩
      · exact ⟨(none, w), hw⟩
      · exact ⟨(some i, w), hw⟩
    · rintro ⟨⟨_|i, w⟩, hw⟩
      · exact ⟨x, Or.inl rfl, ih.mpr ⟨w, hw⟩⟩
      · exact ⟨g x i, Or.inr ⟨i, rfl⟩, ih.mpr ⟨w, hw⟩⟩

def dedup {q : ℕ} (x : B m) (a : B q → B m) (i : B q) :=
  if groupFirst a i = i then a i else x

def expand (r : ℕ) (g : B m → B d → B m) (x : B m) : B ((d + 1) * r) → B m :=
  dedup x (fun i => run g r (path d r i) x)

theorem origin : expand r g x 0 = x := by
  have hc : code d r (stay d r) = 0 := Equiv.swap_apply_left _ _
  have he : path d r 0 = stay d r := by
    rw [← hc]
    exact Function.leftInverse_invFun (code d r).injective _
  have hx (n : ℕ) : run g n (stay d n) x = x := by
    induction n with
    | zero => rfl
    | succ _ ih => exact ih
  simp only [expand, dedup, he, hx, ite_self]

theorem mem : (∃ i, expand r g x i = y) ↔ Reach g r x y := by
  let a i := run g r (path d r i) x
  constructor
  · rintro ⟨i, rfl⟩
    unfold expand dedup
    split
    · exact reach_iff.mpr ⟨_, rfl⟩
    · exact Reach.refl _ _ _
  · intro h
    obtain ⟨w, hw⟩ := reach_iff.mp h
    let i := code d r w
    have hi : a i = y := by
      unfold a path i
      rw [Function.leftInverse_invFun (code d r).injective]
      exact hw
    let j := groupFirst a i
    have hj : a j = a i := (first_spec a i).1
    have hfix : groupFirst a j = j := le_antisymm ((first_spec a j).2 j rfl)
      ((first_spec a i).2 _ ((first_spec a j).1.trans hj))
    exact ⟨j, (ite_eq_left hfix).trans (hj.trans hi)⟩

theorem unique {i j : B ((d + 1) * r)} (hi : expand r g x i = y) (hj : expand r g x j = y)
    (hy : y ≠ x) : i = j := by
  let a i := run g r (path d r i) x
  have least (t : B ((d + 1) * r)) (ht : expand r g x t = y) :
      a t = y ∧ ∀ v, a v = y → t ≤ v := by
    change (if groupFirst a t = t then a t else x) = y at ht
    split at ht
    next h => exact ⟨ht, fun v hv => h ▸ (first_spec a t).2 v (hv.trans ht.symm)⟩
    next => exact (hy ht.symm).elim
  exact le_antisymm ((least i hi).2 j (least j hj).1) ((least j hj).2 i (least i hi).1)

theorem reciprocal {A D : Format} {a : (Fmt.bank m d A).obj} (ha : Fmt.Reciprocal A a)
    (r : ℕ) (b : B m → D.obj) :
    Fmt.Reciprocal D (fun i => (expand r (fun j => (a j).1) i, b i)) := by
  intro i j h
  let g k := (a k).1
  have he : Reach g r i (expand r g i j) := mem.mp ⟨j, rfl⟩
  obtain ⟨l, hl⟩ := mem.mpr (he.symm fun i j h => (ha i j h).exists)
  exact ⟨l, hl, fun k hk => unique hk hl (Ne.symm h)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Finset

def total (h k : ℕ) (x : B h → B k) : B (k + h) :=
  ⟨∑ i, (x i).val, by
    have H := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => (x i).isLt)
    simpa [pow_add, mul_comm] using H⟩

private def plus (k : ℕ) (x : B k × B k) : B (k + 1) :=
  ⟨x.1.val + x.2.val, by have := x.1.isLt; have := x.2.isLt; rw [pow_succ]; omega⟩

variable (F : Type) [Field F]

private theorem plus_net (k : ℕ) :
    Circuit F (.pair (.addr k) (.addr k)) (.addr (k + 1)) (plus k) (20000 * (k + 2)) := by
  have t := numeric_extend F k
  have s := (t.par t).comp (numeric_add F (k + 1))
  convert s.mono (n := 20000 * (k + 2)) (by omega) using 1
  funext x
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (plus k x).isLt).symm

private def pairs (h k : ℕ) (x : B (h + 1) → B k) (i : B h) :=
  (x (halves h (.inl i)), x (halves h (.inr i)))

private theorem total_net (h k n : ℕ) (hn : n = k + h) :
    ∃ f : (B h → B k) → B n,
      Circuit F (.vec h (.addr k)) (.addr n) f (2 ^ h * 50000 * (k + 3)) ∧
      ∀ x, (f x).val = ∑ i, (x i).val := by
  induction h generalizing k with
  | zero =>
    simp only [add_zero] at hn
    subst n
    have t := Circuit.project (F := F) (A := .vec 0 (.addr k)) (D := .addr k)
      (f := fun x => x 0) (fun i => (0, i)) (fun _ _ => rfl)
    refine ⟨_, t.mono (by simp; omega), fun x => ?_⟩
    exact (Fin.sum_univ_one (fun i => (x i).val)).symm
  | succ h ih =>
    obtain ⟨f, hf, he⟩ := ih (k + 1) (by omega)
    have t := Circuit.project (F := F) (A := .vec (h + 1) (.addr k))
      (D := .vec h (.pair (.addr k) (.addr k))) (f := pairs h k)
      (fun p => p.2.elim (fun j => (halves h (.inl p.1), j)) (fun j => (halves h (.inr p.1), j)))
      (by rintro x ⟨i, j|j⟩ <;> rfl)
    have s := Circuit.map (A := .pair (.addr k) (.addr k)) (D := .addr (k + 1))
      (fun _ : B h => plus k) (fun _ => plus_net F k)
    refine ⟨_, ((t.comp s).comp hf).mono ?_, fun x => ?_⟩
    · simp only [Format.width_vec, Format.width_pair, Format.width_addr, pow_succ]
      ring_nf
      omega
    · simp only [Function.comp_apply, he, pairs, plus, sum_add_distrib]
      rw [← (halves h).sum_comp (fun i => (x i).val), Fintype.sum_sum_type]

theorem cheap_total (h k : ℕ) :
    Cheap F h k (.vec h (.addr k)) (.addr (k + h)) (total h k) 5 := by
  obtain ⟨f, hf, he⟩ := total_net F h k (k + h) rfl
  have eq : f = total h k := funext fun x => Fin.ext (he x)
  rw [eq] at hf
  refine ⟨_, hf, ?_⟩
  simp only [Format.width_vec, Format.width_addr]
  have hpow : h < 2 ^ h := Nat.lt_pow_self (by decide)
  have hk : k ≤ 2 ^ h * k := Nat.le_mul_of_pos_left _ (by positivity)
  ring_nf at hk ⊢
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Finset
open scoped Classical

variable {h k d : ℕ}

def rankAt (i : B k) (x : B k → B d) := permutation x (fun _ => true) i

theorem rankAt_le (x : B k → B d) (i j : B k) (hij : i ≤ j) :
    x (rankAt i x) ≤ x (rankAt j x) := by
  have he := Tuple.monotone_sort (fun j => toLex (false, toLex (x j, j))) hij
  change toLex (false, toLex (x (rankAt i x), rankAt i x)) ≤
    toLex (false, toLex (x (rankAt j x), rankAt j x)) at he
  rw [Prod.Lex.toLex_le_toLex] at he
  rcases he with hh | ⟨_, hh⟩
  · exact (lt_irrefl _ hh).elim
  · rw [Prod.Lex.toLex_le_toLex] at hh
    exact hh.elim (fun h => h.le) (fun h => h.1.le)

def elect (i : B k) (x : B k → B h → B d) := rankAt i (fun j => total h d (x j))

theorem elect_min (x : B k → B h → B d) (j : B k) :
    (∑ v, (x (elect ⊥ x) v).val) ≤ ∑ v, (x j v).val := by
  let y i := total h d (x i)
  have hx := rankAt_le y _ ((permutation y (fun _ => true)).symm j) bot_le
  rw [show rankAt _ y = j from (permutation y _).apply_symm_apply j] at hx
  exact hx

theorem elect_max (x : B k → B h → B d) (j : B k) :
    (∑ v, (x j v).val) ≤ ∑ v, (x (elect ⊤ x) v).val := by
  let y i := total h d (x i)
  have hx := rankAt_le y ((permutation y (fun _ => true)).symm j) _ le_top
  rw [show rankAt _ y = j from (permutation y _).apply_symm_apply j] at hx
  exact hx

variable (F : Type) [Field F]

private theorem cheap_rankAt (k d : ℕ) (i : B k) :
    Cheap F k (k + d) (.vec k (.addr d)) (.addr k) (rankAt i) 42 := by
  have addr (m : ℕ) (hm : m ≤ k + d) :
      (Format.vec k (.addr m)).width ≤ 2 ^ k * (100 + (k + d)) ^ 1 := by
    simp only [Format.width_vec, Format.width_addr, pow_one]
    gcongr
    omega
  have hv := addr d (by omega)
  have hf : (Format.vec k .bit).width ≤ 2 ^ k * (100 + (k + d)) ^ 1 := by
    rw [Format.width_vec, Format.width_bit, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have ho : (Format.addr k).width ≤ 2 ^ k * (100 + (k + d)) ^ 1 := by
    rw [Format.width_addr, pow_one]
    exact le_trans (by omega : k ≤ 100 + (k + d)) (Nat.le_mul_of_pos_left _ (by positivity))
  have flags := (Cheap.id F hv).pair (Cheap.const F hv hf (fun _ => true))
  have get := Cheap.project F (A := .vec k (.addr k)) (D := .addr k) (f := fun x => x i) (addr k (by omega)) ho (fun j => (i, j))
    (fun _ _ => rfl)
  exact (flags.comp (cheap_permutation F k d)).comp get

theorem election (h k d : ℕ) (i : B k) :
    Circuit F (.vec k (.vec h (.addr d))) (.addr k) (elect i)
      (2 ^ k * (2 ^ h * (100 + d) ^ 5 + (100 + (k + (d + h))) ^ 42)) := by
  obtain ⟨m, hm, hm'⟩ := cheap_total F h d
  obtain ⟨n, hn, hn'⟩ := cheap_rankAt F k (d + h) i
  have net := Circuit.map (A := .vec h (.addr d)) (D := .addr (d + h)) (fun _ : B k => total h d)
    (fun _ => hm)
  refine (net.comp hn).mono ?_
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {I : Type*} {A D : Format} {u m d h : ℕ} {L : Set (Table F)}

def Fmt.zip (x : (Fmt.rows m d h A).obj × (Format.vec m (.vec h D)).obj) :
    (Fmt.rows m d h (.pair A D)).obj := fun i => ((x.1 i).1, fun j => ((x.1 i).2 j, x.2 i j))

theorem map_zip (hu : 3 ≤ u) :
    Map F u L (.pair (Fmt.rows m d h A) (.vec m (.vec h D))) (Fmt.rows m d h (.pair A D))
      Fmt.zip (12 * (Fmt.rows m d h (.pair A D)).width) := by
  let X := Format.pair (Fmt.rows m d h A) (.vec m (.vec h D))
  let Y := Fmt.rows m d h (.pair A D)
  let pin : Y.pins → X.pins
    | (i, .inl j) => .inl (i, .inl j)
    | (i, .inr (j, .inl k)) => .inl (i, .inr (j, k))
    | (i, .inr (j, .inr k)) => .inr (i, j, k)
  have hp : Circuit F X Y Fmt.zip (X.width + 2 * Y.width) :=
    Circuit.project pin (by rintro x ⟨i, j|⟨j, k|k⟩⟩ <;> rfl)
  have hw : X.width = Y.width := by simp [X, Y, Fmt.rows, mul_add, add_assoc]
  exact (Map.circuit hu hp).mono (by change _ ≤ 12 * Y.width; omega)

variable (f : A.obj → D.obj) (g : A.obj → F)

def Fmt.update (x : (Fmt.rows m d h A).obj) : (Fmt.rows m d h D).obj :=
  fun i => ((x i).1, fun j => f ((x i).2 j))

def Fmt.weight (x : (Fmt.rows m d h A).obj) := ∏ i, ∏ j, g ((x i).2 j)

def updateCost (m d h : ℕ) (A D : Format) := 2 ^ m * (4 * (2 ^ d * m) + 2 ^ h * (1 + A.width + D.width))

def weightTable := lookup F A D (fun x y => if f x = y then g x else 0)

theorem update (hu : 3 ≤ u) (hw : A.width + D.width ≤ u) (hg : weightTable f g ∈ L) :
    Action F u L (Fmt.rows m d h A) (Fmt.rows m d h D) (Fmt.update f) (Fmt.weight g)
      (updateCost m d h A D) := by
  have hk : Action F u L A D f g (1 + A.width + D.width) := Kernel.lookup hw hg
  let P := Format.vec d (.addr m)
  have hP := Action.of_map (Map.circuit (L := L) hu (Circuit.id F P))
  have hb := Action.vec _ _ (fun _ : B h => hk)
  have hr := Action.vec _ _ (fun _ : B m => hP.par hb)
  have hp : P.width = 2 ^ d * m := by simp [P]
  simp only [one_mul, hp] at hr
  exact hr

theorem computes_update (hu : 3 ≤ u) (hw : A.width + D.width ≤ u) (hg : weightTable f g ∈ L)
    (x : I → (Fmt.rows m d h A).obj) :
    Computes F u L (Fmt.rows m d h A) (Fmt.rows m d h D) x
      (Fmt.update f ∘ x) (Fmt.weight g ∘ x) (updateCost m d h A D) :=
  Computes.of_action (update f g hu hw hg) (fun _ => rfl) (fun _ => rfl)

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Side

open Coloring Finset
open scoped Classical

abbrev Entry (a : ℕ) := Format.pair .bit (.addr a)
abbrev Input (n a : ℕ) := Format.vec n (Entry a)

variable {a n t : ℕ} (profile : B a → Fin 8 → ℕ)

def value (col : Bool) (q : (Entry a).obj) :=
  if q.1 then Packing.profileScore col (profile q.2) else 0

def pick (x : (Input n a).obj) : Bool :=
  decide ((∑ i, value profile true (x i)) < ∑ i, value profile false (x i))

theorem pick_eq_side {I : Type} [Fintype I] (f : I → Fin 8 → ℕ)
    (x : (Input n a).obj) (row : I ↪ B n)
    (active : ∀ i, (x i).1 = true ↔ i ∈ Set.range row)
    (code : ∀ e, profile (x (row e)).2 = f e) :
    pick profile x = Packing.side f := by
  have score (c : Bool) : ∑ i, value profile c (x i) = ∑ e, Packing.profileScore c (f e) := by
    unfold value
    rw [← sum_filter]
    have rows : (univ.filter fun i => (x i).1 = true) = univ.image row := by
      ext i
      simp only [mem_filter_univ, active, mem_image, mem_univ, true_and, Set.mem_range]
    rw [rows, sum_image row.injective.injOn]
    simp only [code]
  simp only [pick, Packing.side, score]

private theorem value_bound (hc : ∀ p, ∑ j, profile p j < 2 ^ t)
    (c : Bool) (q : (Entry a).obj) : value profile c q < 2 ^ t := by
  have he := Packing.score_sum (profile q.2)
  have ht := hc q.2
  unfold value
  split_ifs
  · cases c <;> omega
  · exact Nat.two_pow_pos _

private theorem cheap_row (F : Type) [Field F] (ha : 2 ^ a ≤ t) (f : (Entry a).obj → B t) :
    Cheap F 0 t (Entry a) (.addr t) f 3 := by
  have h : Install.Depends ((Format.addr t).code ∘ f ∘ (Entry a).code.symm) (1 + a) := by
    intro i
    refine ⟨univ, ?_, fun x y he => ?_⟩
    · change (Entry a).width ≤ _
      simp [Entry]
    · rw [funext (fun j => he j (mem_univ _))]
  refine ⟨_, h.bnet F, ?_⟩
  change (Entry a).width + (Format.addr t).width +
    ((Entry a).width + Install.localCost (1 + a) * (Format.addr t).width) ≤ _
  have hat : a ≤ t := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans ha
  have hp : Install.localCost (1 + a) ≤ 2 * (1 + t) + 32 * t := by
    unfold Install.localCost
    rw [show 1 + a + 1 = a + 1 + 1 by omega, pow_succ, pow_succ]
    omega
  have hs := Nat.mul_le_mul_right t hp
  simp only [Entry, Format.width_pair, Format.width_addr, pow_zero, one_mul]
  rw [Format.width_bit]
  ring_nf at hs ⊢
  omega

private theorem cheap_lt (F : Type) [Field F] (n t : ℕ) :
    Cheap F n t (.pair (.addr (t + n)) (.addr (t + n))) .bit (fun x => decide (x.1 < x.2)) 4 := by
  refine ⟨_, numeric_lt F _, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  have hn := Nat.lt_pow_self (n := n) (by decide : 1 < 2)
  have ht := Nat.le_mul_of_pos_left t (Nat.two_pow_pos n)
  rw [Format.width_bit]
  ring_nf at ht ⊢
  omega

theorem cheap_pick (F : Type) [Field F] (n t : ℕ) (ha : 2 ^ a ≤ t)
    (hc : ∀ p, ∑ j, profile p j < 2 ^ t) :
    Cheap F n t (Input n a) .bit (pick profile) 8 := by
  let score c q : B t := ⟨value profile c q, value_bound profile hc c q⟩
  have sum (c : Bool) : Cheap F n t (Input n a) (.addr (t + n))
      (fun x => total n t (fun i => score c (x i))) 6 :=
    (Cheap.map (A := Entry a) (D := .addr t) (h := n) (fun _ => score c)
      (fun _ => cheap_row F ha (score c))).comp (cheap_total F n t)
  exact ((sum true).pair (sum false)).comp (cheap_lt F n t)

theorem map_pick (F : Type) [Field F] {u : ℕ} (hu : 3 ≤ u) (L : Set (Table F))
    (n t : ℕ) (ha : 2 ^ a ≤ t) (hc : ∀ p, ∑ j, profile p j < 2 ^ t) :
    Map F u L (Input n a) .bit (pick profile) (4 * (2 ^ n * (100 + t) ^ 8)) := by
  obtain ⟨m, hm, hbound⟩ := cheap_pick profile F n t ha hc
  exact (Map.circuit hu hm).mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Side
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Side

open Coloring

abbrev Tagged (d h e k ℓ a : ℕ) := Format.pair (Match.Input d h e k ℓ) (.vec (h + e) (.addr a))

variable {m d h e k ℓ n a t : ℕ}

def clean (x : (Entry a).obj) : (Entry a).obj := (x.1, if x.1 then x.2 else 0)

def collect (x : (Tagged d h e k ℓ a).obj) : (Input (h + e) a).obj :=
  fun i => clean ((Match.rows x.1).control.1 i, x.2 i)

def extract (x : B m → (Tagged d h e k ℓ a).obj) : (Input (m + (h + e)) a).obj :=
  fun i => collect (x (Match.rowIndex m (h + e) i).1) (Match.rowIndex m (h + e) i).2

variable (F : Type) [Field F]

private theorem cheap_clean (ha : a ≤ t) : Cheap F 0 t (Entry a) (Entry a) clean 10 := by
  have hw : (Entry a).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by
    rw [Format.width_pair, Format.width_bit, Format.width_addr]
    simp only [pow_zero, one_mul, pow_one]; omega
  have hv : (Format.addr a).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by
    rw [Format.width_addr]; simp only [pow_zero, one_mul, pow_one]; omega
  have x := Cheap.id F hw
  have z := Cheap.const F hw hv (0 : B a)
  have y := ((x.snd.pair z).pair x.fst).comp ((cheap_select F a).widen ha)
  exact (x.fst.pair y).mono (by decide)

private theorem cheap_tag {A D V : Format} {f : A.obj → D.obj} {c : ℕ}
    (hf : Cheap F n t A D f c) (hv : V.width ≤ 2 ^ n * (100 + t)) :
    Cheap F n t (.pair A V) (.pair D V) (fun x => (f x.1, x.2)) (c + 2) := by
  obtain ⟨p, hp, hb⟩ := hf.mono (d := c + 1) (by omega)
  have hh : V.width ≤ 2 ^ n * (100 + t) ^ (c + 1) := by
    apply hv.trans
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨_, hp.par (Circuit.id F V), ?_⟩
  rw [Format.width_pair, Format.width_pair]
  have ht : 4 * (2 ^ n * (100 + t) ^ (c + 1)) ≤ 2 ^ n * (100 + t) ^ (c + 2) := by
    rw [mul_comm 4, show c + 2 = (c + 1) + 1 by omega, pow_succ (100 + t) (c + 1), ← mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem cheap_collect (ht : Rows.overhead (h + e) (Match.Labels h ℓ d).width ≤ t)
    (hk : k ≤ t) (hd : 2 ^ d ≤ t) (ha : a ≤ t) :
    Cheap F (h + e) t (Tagged d h e k ℓ a) (Input (h + e) a) collect 156 := by
  have mask := (Match.cheap_match F d h e k ℓ t ht hk hd).fst
  have hv : (Format.vec (h + e) (.addr a)).width ≤ 2 ^ (h + e) * (100 + t) := by
    rw [Format.width_vec, Format.width_addr]
    exact Nat.mul_le_mul_left _ (by omega)
  have tag := (cheap_tag F mask hv).zip
  exact (tag.comp (Cheap.map (A := Entry a) (D := Entry a) (h := h + e)
    (fun _ => clean) (fun _ => cheap_clean F ha))).mono (by decide)

private theorem batch {A D : Format} {f : A.obj → D.obj} {c : ℕ}
    (hf : Cheap F n t A D f c) :
    Cheap F (m + n) t (.vec m A) (.vec m D) (fun x i => f (x i)) c := by
  obtain ⟨p, hp, hb⟩ := hf
  refine ⟨_, Circuit.map _ (fun _ : B m => hp), ?_⟩
  simpa only [Format.width_vec, ← mul_add, pow_add, mul_assoc] using Nat.mul_le_mul_left (2 ^ m) hb

private theorem flatten (A : Format) (hw : A.width ≤ 100 + t) :
    Cheap F (m + n) t (.vec m (.vec n A)) (.vec (m + n) A)
      (fun x i => x (Match.rowIndex m n i).1 (Match.rowIndex m n i).2) 2 := by
  have hb : (Format.vec (m + n) A).width ≤ 2 ^ (m + n) * (100 + t) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ hw
  have he : (Format.vec m (.vec n A)).width = (Format.vec (m + n) A).width := by
    simp only [Format.width_vec, pow_add, mul_assoc]
  exact Cheap.project F (he.le.trans hb) hb
    (fun i => ((Match.rowIndex m n i.1).1, (Match.rowIndex m n i.1).2, i.2)) (fun _ _ => rfl)

theorem cheap_extract (ht : Rows.overhead (h + e) (Match.Labels h ℓ d).width ≤ t)
    (hk : k ≤ t) (hd : 2 ^ d ≤ t) (ha : a ≤ t) :
    Cheap F (m + (h + e)) t (.vec m (Tagged d h e k ℓ a)) (Input (m + (h + e)) a) extract 157 := by
  have hw : (Entry a).width ≤ 100 + t := by
    rw [Format.width_pair, Format.width_bit, Format.width_addr]
    omega
  exact ((batch F (m := m) (cheap_collect F ht hk hd ha)).comp
    (flatten F (Entry a) (m := m) (n := h + e) hw)).mono (by decide)

theorem map_layout {u : ℕ} (hu : 3 ≤ u) (L : Set (Table F)) (profile : B a → Fin 8 → ℕ)
    (ht : Rows.overhead (h + e) (Match.Labels h ℓ d).width ≤ t)
    (hk : k ≤ t) (hd : 2 ^ d ≤ t) (ha : 2 ^ a ≤ t) (hc : ∀ p, ∑ j, profile p j < 2 ^ t) :
    Map F u L (.vec m (Tagged d h e k ℓ a)) .bit (pick profile ∘ extract)
      (4 * (2 ^ (m + (h + e)) * (100 + t) ^ 158)) := by
  have hat : a ≤ t := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans ha
  obtain ⟨s, hs, hb⟩ := (cheap_extract F (m := m) ht hk hd hat).comp
    (cheap_pick profile F _ t ha hc)
  exact (Map.circuit hu hs).mono (Nat.mul_le_mul_left 4 ((Nat.le_add_left _ _).trans hb))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Side
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring
variable {h e t : ℕ}

private abbrev orderMask (x : B e → Bool) := permutation (fun _ => (0 : B 0)) x

def pick (x : B e → Bool) := orderMask x 0

theorem pick_marked (x : B e → Bool) (h : ∃ i, x i = true) : x (pick x) = true := by
  obtain ⟨i, hi⟩ := h
  let σ := orderMask x
  have he := Tuple.monotone_sort (fun j => toLex (!x j, toLex ((0 : B 0), j)))
    (show 0 ≤ σ.symm i from bot_le)
  change toLex (!x (σ 0), toLex ((0 : B 0), σ 0)) ≤
    toLex (!x (σ (σ.symm i)), toLex ((0 : B 0), σ (σ.symm i))) at he
  rw [Equiv.apply_symm_apply, hi, Prod.Lex.toLex_le_toLex] at he
  change x (σ 0) = true
  cases h : x (σ 0) <;> simp [h] at he ⊢
  exact absurd he (by decide)

variable (F : Type) [Field F]

private theorem bit_width (h t : ℕ) : (Format.vec h .bit).width ≤ 2 ^ h * (100 + t) ^ 1 := by
  rw [Format.width_vec, Format.width_bit, pow_one]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem cheap_orderMask (he : e ≤ t) :
    Cheap F e t (.vec e .bit) (Perm e) (fun x => ⇑(orderMask x)) 42 := by
  have hw := bit_width e t
  have hk := column_width e (Nat.zero_le t)
  have flags := (Cheap.const F hw hk (fun _ => 0)).pair (Cheap.id F hw)
  exact (flags.comp ((cheap_permutation F e 0).widen he)).mono (by decide)

private theorem cheap_pick (he : e ≤ t) (A : Format) (ha : A.width ≤ t) :
    Cheap F e t (.pair (.vec e .bit) (.vec e A)) A (fun x => x.2 (pick x.1)) 47 := by
  have hv : (Format.vec e A).width ≤ 2 ^ e * (100 + t) ^ 1 := by
    rw [Format.width_vec, pow_one]; exact Nat.mul_le_mul_left _ (by omega)
  have hw : (Format.pair (.vec e .bit) (.vec e A)).width ≤ 2 ^ e * (100 + t) ^ 1 := by
    rw [Format.width_pair, Format.width_vec, Format.width_bit, Format.width_vec, ← mul_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₀ : A.width ≤ 2 ^ e * (100 + t) ^ 1 := by
    rw [Format.width_vec] at hv
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans hv
  have head : Cheap F e t (.vec e A) A (fun x => x 0) 2 :=
    Cheap.project F hv h₀ (fun i => (0, i)) (fun _ _ => rfl)
  have x := Cheap.id F hw
  have gather := (x.snd.pair (x.fst.comp (cheap_orderMask F he))).comp (Cheap.lookup F e t A he ha)
  exact (gather.comp head).mono (by decide)

private theorem copies {A D : Format} {f : A.obj → D.obj} {n : ℕ}
    (hf : Cheap F e t A D f n) (h : ℕ) :
    Cheap F (h + e) t (.vec h A) (.vec h D) (fun x i => f (x i)) n := by
  obtain ⟨m, hm, hb⟩ := hf
  refine ⟨_, Circuit.map (fun _ => f) (fun _ => hm), ?_⟩
  simpa only [Format.width_vec, ← mul_add, pow_add, mul_assoc] using Nat.mul_le_mul_left (2 ^ h) hb

noncomputable def sampleRow (x : B (h + e) → Bool) (i : B h) :=
  (rowIndex h e).symm (i, pick (fun j => x ((rowIndex h e).symm (i, j))))

theorem sampleRow_block (x : B (h + e) → Bool) (i : B h) : (rowIndex h e (sampleRow x i)).1 = i := by
  simp [sampleRow]

theorem sampleRow_marked (x : B (h + e) → Bool) {i : B (h + e)} (hi : x i = true) :
    x (sampleRow x (rowIndex h e i).1) = true := by
  unfold sampleRow
  apply pick_marked (fun j => x ((rowIndex h e).symm ((rowIndex h e i).1, j)))
  exact ⟨(rowIndex h e i).2, by simpa using hi⟩

theorem cheap_sample (he : e ≤ t) (A : Format) (ha : A.width ≤ t) :
    Cheap F (h + e) t (.pair (.vec (h + e) .bit) (.vec (h + e) A)) (.vec h A)
      (fun x i => x.2 (sampleRow x.1 i)) 48 := by
  let L := Format.pair (.vec (h + e) .bit) (.vec (h + e) A)
  let R := Format.vec h (.pair (.vec e .bit) (.vec e A))
  have hl : L.width ≤ 2 ^ (h + e) * (100 + t) ^ 1 := by
    unfold L
    rw [Format.width_pair, Format.width_vec, Format.width_vec, Format.width_bit, ← mul_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have hr : R.width ≤ 2 ^ (h + e) * (100 + t) ^ 1 := by
    refine le_trans ?_ hl
    simp only [L, R, Format.width_vec, Format.width_pair, pow_add, mul_add, mul_assoc]
    exact le_rfl
  have prep : Cheap F (h + e) t L R (fun x i =>
      (fun j => x.1 ((rowIndex h e).symm (i, j)), fun j => x.2 ((rowIndex h e).symm (i, j)))) 2 := by
    apply Cheap.project F hl hr (fun p => Sum.elim
      (fun q => .inl ((rowIndex h e).symm (p.1, q.1), q.2))
      (fun q => .inr ((rowIndex h e).symm (p.1, q.1), q.2)) p.2)
    rintro x ⟨i, j|j⟩ <;> rfl
  exact (prep.comp (copies F (cheap_pick F he A ha) h)).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match

open Coloring Control Transcript.Messages

private theorem append_value (a b : ℕ) (x : Val (word a)) (y : Val (word b)) :
    Lookup.value (a + b) (appendWord a b y x) = Lookup.value b y + 2 ^ b * Lookup.value a x := by
  induction b with
  | zero => simp [appendWord, Lookup.value]
  | succ b ih =>
    change y.1.toNat + 2 * Lookup.value (a + b) (appendWord a b y.2 x) =
      y.1.toNat + 2 * Lookup.value b y.2 + 2 ^ (b + 1) * Lookup.value a x
    rw [ih]
    ring

private theorem append_wire (a b : ℕ) :
    Rewire (.pair (word b) (word a)) (word (a + b)) (fun x => appendWord a b x.1 x.2) := by
  induction b with
  | zero => exact (Rewire.swap _ _).comp (.unit _)
  | succ b ih => exact (Rewire.assoc _ _ _).comp ((Rewire.id .bit).par ih)

theorem append_address (F : Type) [Field F] (a b : ℕ) :
    Circuit F (.pair (.addr a) (.addr b)) (.addr (a + b)) (rowIndex a b).symm (a + b) := by
  have h := (DNet.id F (word (a + b))).pre ((Rewire.swap _ _).comp (append_wire a b))
  rw [wd_word] at h
  refine Circuit.of_dnet (.refl _) (.refl _) h (fun x => ?_)
  simp only [Equiv.coe_refl, Function.comp_id]
  have he : (Format.pair (.addr a) (.addr b)).code.symm (bits (.pair (word a) (word b)) x) =
      (index a x.1, index b x.2) := Prod.ext (decode_addr a x.1) (decode_addr b x.2)
  rw [he, ← code_addr]
  congr 1
  exact Fin.ext (append_value a b x.1 x.2)

theorem append_pin (a b : ℕ) (i : slots (word (a + b))) :
    ∃ k : slots (word a) ⊕ slots (word b), ∀ x y,
      (Format.addr (a + b)).code ((rowIndex a b).symm (x, y)) i =
        Sum.elim ((Format.addr a).code x) ((Format.addr b).code y) k := by
  obtain ⟨e, he⟩ := ((Rewire.swap _ _).comp (append_wire a b)).reindex_exists
  refine ⟨e i, fun x y => ?_⟩
  obtain ⟨r, rfl⟩ := (index a).surjective x
  obtain ⟨s, rfl⟩ := (index b).surjective y
  have hp : index (a + b) (appendWord a b s r) = (rowIndex a b).symm (index a r, index b s) :=
    Fin.ext (append_value a b r s)
  rw [← hp, code_addr, code_addr, code_addr,
    show appendWord a b s r = reindex e (r, s) from congrFun he (r, s), bits_reindex]
  cases e i <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring

variable (F : Type) [Field F] {m d q t : ℕ}

theorem width (hm : m ≤ t) (hd : 2 ^ d ≤ t) :
    (Rows m d).width ≤ 2 ^ m * (100 + t) ^ 2 := by
  simp only [Rows, Format.width_vec, Format.width_addr]
  apply Nat.mul_le_mul_left
  nlinarith only [Nat.mul_le_mul hd hm]

private theorem perm_width (hm : m ≤ t) :
    (Perm m).width ≤ 2 ^ m * (100 + t) ^ 2 := by
  simp only [Perm, Format.width_vec, Format.width_addr]
  apply Nat.mul_le_mul_left
  nlinarith

theorem column (hm : m ≤ t) (hd : 2 ^ d ≤ t) (i : B d) :
    Cheap F m t (Rows m d) (Perm m) (fun g x => g x i) 3 := by
  exact Cheap.project F (width hm hd) (perm_width hm) (fun z => (z.1, i, z.2)) fun _ _ => rfl

private theorem walk_cost (hm : m ≤ t) (hd : 2 ^ d ≤ t) (r : ℕ) (hr : r ≤ t) (w : Walk d r) :
    Cheap F m t (Rows m d) (Perm m) (fun g => run g r w) 10 := by
  let c := 2 ^ m * (100 + t) ^ 8
  have col (i : B d) : Cheap F m t (Rows m d) (Perm m) (fun g x => g x i) 8 :=
    (column F hm hd i).mono (by decide)
  obtain ⟨_, _, hc⟩ := col 0
  have hw : (Rows m d).width + (Perm m).width ≤ c := by unfold c; omega
  have bound {A D : Format} {f : A.obj → D.obj} (k : Cheap F m t A D f 8) :
      Circuit F A D f c := by
    obtain ⟨_, hk, hc⟩ := k
    exact hk.mono (by unfold c; omega)
  have get := bound (Cheap.lookup F m t (.addr m) hm (by simpa))
  have aux (a : ℕ) (l : Walk d a) :
      Circuit F (Rows m d) (Perm m) (fun g => run g a l) ((1 + 7 * a) * c) := by
    induction a with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, Nat.one_mul]
      exact bound ((Cheap.const F (width hm hd) (perm_width hm) id).mono (by decide))
    | succ a ih =>
      obtain ⟨_|i, l⟩ := l
      · exact (ih l).mono (by gcongr; omega)
      · refine (((ih l).pair (bound (col i))).comp get).mono ?_
        rw [show (1 + 7 * (a + 1)) * c = (1 + 7 * a) * c + 7 * c by ring]
        omega
  refine ⟨_, aux r w, ?_⟩
  calc
    _ ≤ c + (1 + 7 * r) * c := Nat.add_le_add_right hw _
    _ = c * (2 + 7 * r) := by ring
    _ ≤ c * (100 + t) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by unfold c; rw [mul_assoc, ← pow_add]

private theorem dedup_cheap (ht : q + m ≤ t) (hq : 2 ^ q ≤ t) (x : B m) :
    Cheap F 0 t (Column q m) (Column q m) (dedup x) 120 := by
  have hm : m ≤ t := by omega
  have hj : q ≤ t := by omega
  have a := column_width q hm
  have b := column_width q hj
  have first := (cheap_first F q m).widen ht
  have mask := (first.pair (Cheap.const F a b id)).zip.comp
    (Cheap.map _ (fun _ => cheap_eq F hj))
  have pair := ((Cheap.id F a).pair (Cheap.const F a a (fun _ => x))).zip
  have pick := (pair.pair mask).zip.comp (Cheap.map _ (fun _ => (cheap_select F m).widen hm))
  have h : Cheap F q t (Column q m) (Column q m) (dedup x) 119 := by
    convert pick.mono (d := 119) (by decide) using 1
    funext a i
    simp [dedup]
  obtain ⟨s, hs, hc⟩ := h
  refine ⟨s, hs, hc.trans ?_⟩
  rw [pow_zero, one_mul, show (100 + t) ^ 120 = (100 + t) * (100 + t) ^ 119 from pow_succ' _ _]
  exact Nat.mul_le_mul_right _ (by omega)

theorem cheap_walks (m d r : ℕ) (hr : 0 < r) :
    Cheap F m (m + 2 ^ ((d + 1) * r)) (Rows m d) (Rows m ((d + 1) * r)) (walks r) 20 := by
  let q := (d + 1) * r
  let t := m + 2 ^ q
  have hm : m ≤ t := Nat.le_add_right _ _
  have hq : 2 ^ q ≤ t := Nat.le_add_left _ _
  have hd : 2 ^ d ≤ t := (Nat.pow_le_pow_right (by decide) (show d ≤ q from
    (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hr))).trans hq
  have ht : q + m ≤ t := by have := Nat.lt_pow_self (n := q) (by decide : 1 < 2); omega
  have hr' : r ≤ t := (Nat.le_mul_of_pos_left r (by omega : 0 < d + 1)).trans (by omega)
  have all := Cheap.share _ (fun i => walk_cost F hm hd r hr' (path d r i)) hq
  have a : (Format.vec q (Perm m)).width ≤ 2 ^ m * (100 + t) ^ 2 := by
    simpa only [Rows, Perm, Format.width_vec, mul_left_comm (2 ^ q)] using width hm hq
  have transpose : Cheap F m t (.vec q (Perm m)) (Rows m q) (fun g i j => g j i) 3 :=
    Cheap.project F a (width hm hq) (fun z => (z.2.1, z.1, z.2.2)) fun _ _ => rfl
  exact (all.comp transpose).mono (by decide)

theorem cheap (m d r : ℕ) (hr : 0 < r) :
    Cheap F m (m + 2 ^ ((d + 1) * r)) (Rows m d) (Rows m ((d + 1) * r)) (expand r) 200 := by
  let q := (d + 1) * r
  let t := m + 2 ^ q
  have hq : 2 ^ q ≤ t := Nat.le_add_left _ _
  have ht : q + m ≤ t := by have := Nat.lt_pow_self (n := q) (by decide : 1 < 2); omega
  exact ((cheap_walks F m d r hr).comp (Cheap.map _ (dedup_cheap F ht hq))).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

variable {F : Type} [Field F] {I : Type*} {A : Format} {u m d h v n : ℕ}
  {L : Set (Table F)} (r : ℕ)

def Fmt.expand (x : (((Fmt.rows m d h A))).obj) : (((Fmt.rows m d h (Format.vec (((d + 1) * r)) A)))).obj :=
  fun i => ((x i).1, fun b j => (x (Neighborhood.expand r (fun k => (x k).1) i j)).2 b)

private def rebank (x : (((Fmt.rows m d h A))).obj) : (((Fmt.bank m (((d + 1) * r)) ((Format.vec h A))))).obj :=
  fun i => (Neighborhood.expand r (fun k => (x k).1) i, (x i).2)

private theorem prepare (hr : 0 < r) :
    Circuit F ((Fmt.rows m d h A)) (.pair ((Neighborhood.Rows m d)) ((Fmt.bank m (((d + 1) * r)) ((Format.vec h A))))) (fun x => (fun i => (x i).1, rebank r x))
      (40 * ((((Fmt.rows m d h A))).width + 2 ^ m * (100 + (m + 2 ^ (((d + 1) * r)))) ^ 200)) := by
  let E := Neighborhood.Rows m (((d + 1) * r))
  let D := Format.vec m ((Format.vec h A))
  have a : Circuit F ((Fmt.rows m d h A)) ((Neighborhood.Rows m d)) (fun x i => (x i).1) ((((Fmt.rows m d h A))).width + 2 * (((Neighborhood.Rows m d))).width) :=
    Circuit.project (fun x => (x.1, .inl x.2)) (fun _ _ => rfl)
  have b : Circuit F ((Fmt.rows m d h A)) D (fun x i => (x i).2) ((((Fmt.rows m d h A))).width + 2 * D.width) :=
    Circuit.project (fun x => (x.1, .inr x.2)) (fun _ _ => rfl)
  have zip : Circuit F (.pair E D) ((Fmt.bank m (((d + 1) * r)) ((Format.vec h A)))) (fun x i => (x.1 i, x.2 i))
      ((E.pair D).width + 2 * (((Fmt.bank m (((d + 1) * r)) ((Format.vec h A))))).width) :=
    Circuit.project (Equiv.prodSumDistrib _ _ _) (by rintro x ⟨i, j|j⟩ <;> rfl)
  obtain ⟨s, hs, hsSize⟩ := Neighborhood.cheap F m d r hr
  have hX : (((Fmt.rows m d h A))).width = (((Neighborhood.Rows m d))).width + D.width := by
    simp only [Fmt.rows, D, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
  have hB : (((Fmt.bank m (((d + 1) * r)) ((Format.vec h A))))).width = E.width + D.width := by
    simp only [Fmt.bank, E, D, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
  change (((Neighborhood.Rows m d))).width + E.width + s ≤ _ at hsSize
  refine (a.pair (((a.comp hs).pair b).comp zip)).mono ?_
  rw [Format.width_pair]
  omega

private def receive (x : (Format.pair ((Neighborhood.Rows m d)) ((Format.vec m (Format.vec (((d + 1) * r)) ((Format.vec h A)))))).obj) : (((Fmt.rows m d h (Format.vec (((d + 1) * r)) A)))).obj :=
  fun i => (x.1 i, fun b j => x.2 i j b)

private theorem receive_circuit : Circuit F (.pair ((Neighborhood.Rows m d)) ((Format.vec m (Format.vec (((d + 1) * r)) ((Format.vec h A)))))) ((Fmt.rows m d h (Format.vec (((d + 1) * r)) A))) (receive r)
    ((Format.pair ((Neighborhood.Rows m d)) ((Format.vec m (Format.vec (((d + 1) * r)) ((Format.vec h A)))))).width + 2 * (((Fmt.rows m d h (Format.vec (((d + 1) * r)) A)))).width) := by
  let e (i : (((Fmt.rows m d h (Format.vec (((d + 1) * r)) A)))).pins) : (Format.pair ((Neighborhood.Rows m d)) ((Format.vec m (Format.vec (((d + 1) * r)) ((Format.vec h A)))))).pins :=
    i.2.elim (fun j => .inl (i.1, j)) (fun j => .inr (i.1, j.2.1, j.1, j.2.2))
  exact Circuit.project e (by rintro x ⟨i, j|j⟩ <;> rfl)

def expandCost (m d h r v n : ℕ) (A : Format) :=
  200 * ((Fmt.rows m d h A).width + (Fmt.rows m d h (.vec ((d + 1) * r) A)).width +
    2 ^ m * (100 + (m + 2 ^ ((d + 1) * r))) ^ 200) + gatherCost m ((d + 1) * r) v n

theorem computes_expand (hu : 3 ≤ u) (hr : 0 < r) (ht : Access F u L (m + (((d + 1) * r))) v n)
    (hv : (((Format.vec h A))).width ≤ v) (X : I → (((Fmt.rows m d h A))).obj) (hx : ∀ i, Fmt.Reciprocal ((Format.vec h A)) (X i)) :
    Computes F u L ((Fmt.rows m d h A)) ((Fmt.rows m d h (Format.vec (((d + 1) * r)) A))) X (fun i => Fmt.expand r (X i)) (fun _ => 1)
      (expandCost m d h r v n A) := by
  have pre := Computes.of_map (L := L) (x := X) (Map.circuit hu
    (prepare (F := F) (m := m) (d := d) (h := h) (A := A) r hr)) (fun _ => rfl)
  have hget := gather_neighbors (L := L) ((Format.vec h A)) hu ht hv (fun i => rebank r (X i))
    (fun i => Neighborhood.reciprocal (hx i) r (fun j => (X i j).2))
  have keep := Computes.of_map (L := L) (x := fun i j => (X i j).1)
    (Map.circuit hu (Circuit.id F ((Neighborhood.Rows m d)))) (fun _ => rfl)
  have xy := pre.comp (keep.par hget)
  have hpost := xy.comp (Computes.of_map (Map.circuit hu (receive_circuit r)) (fun _ => rfl))
  simp only [mul_one] at hpost
  refine hpost.mono ?_
  have hN : (((Fmt.rows m d h (Format.vec (((d + 1) * r)) A)))).width = (((Neighborhood.Rows m d))).width + (((Format.vec m (Format.vec (((d + 1) * r)) ((Format.vec h A)))))).width := by
    simp only [Fmt.rows, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
    rw [mul_left_comm (2 ^ h)]
  unfold expandCost
  rw [Format.width_pair]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring

abbrev Mask (m q d : ℕ) := Format.vec m (.vec q (.vec d (.vec q .bit)))

variable {m q d t : ℕ}

def maskRows (u : B m → B q → B m) (g : B m → B d → B m) (x : B m)
    (i : B q) (j : B d) (k : B q) := decide (g (u x i) j = u x k)

def mask (r : ℕ) (g : B m → B d → B m) := maskRows (expand r g) g

variable (F : Type) [Field F]

theorem cheap_maskRows (hm : m ≤ t) (hq : 2 ^ q ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F m t (.pair (Rows m q) (Rows m d)) (Mask m q d)
      (fun x => maskRows x.1 x.2) 24 := by
  let A := Format.pair (Rows m q) (Rows m d)
  have ha : A.width ≤ 2 ^ m * (100 + t) ^ 3 := by
    have h := Nat.add_le_add (width hm hq) (width hm hd)
    rw [← Format.width_pair, ← mul_add] at h
    apply h.trans
    apply Nat.mul_le_mul_left
    ring_nf
    omega
  have base := Cheap.id F ha
  have col (i : B q) := base.fst.comp (column F hm hq i)
  have atHost (j : B d) := base.snd.comp (column F hm hd j)
  have get := Cheap.lookup F m t (.addr m) hm (by simpa)
  have bit (i : B q) (j : B d) (k : B q) :
      Cheap F m t A (.vec m .bit) (fun a x => maskRows a.1 a.2 x i j k) 14 := by
    have name := ((atHost j).pair (col i)).comp get
    exact ((name.pair (col k)).zip.comp (Cheap.map _ (fun _ => cheap_eq F hm))).mono (by decide)
  have all := Cheap.share _ (fun i => Cheap.share _ (fun j => Cheap.share _ (bit i j) hq) hd) hq
  let D := Format.vec q (.vec d (.vec q (.vec m .bit)))
  have hw : (Mask m q d).width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [Mask, Format.width_vec]
    rw [Format.width_bit, mul_one]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ t * (t * t) := Nat.mul_le_mul hq (Nat.mul_le_mul hd hq)
      _ ≤ _ := by ring_nf; omega
  have he : D.width = (Mask m q d).width := by
    simp only [D, Mask, Format.width_vec]
    ring
  have reorder : Cheap F m t D (Mask m q d) (fun a x i j k => a i j k x) 4 :=
    Cheap.project F (he.le.trans hw) hw (fun z => (z.2.1, z.2.2.1, z.2.2.2.1, z.1, z.2.2.2.2))
      fun _ _ => rfl
  exact (all.comp reorder).mono (by decide)

theorem cheap_mask (m d r : ℕ) (hr : 0 < r) :
    Cheap F m (m + 2 ^ ((d + 1) * r)) (Rows m d) (Mask m ((d + 1) * r) d) (mask r) 220 := by
  let q := (d + 1) * r
  let t := m + 2 ^ q
  have hm : m ≤ t := Nat.le_add_right _ _
  have hq : 2 ^ q ≤ t := Nat.le_add_left _ _
  have hd : 2 ^ d ≤ t := (Nat.pow_le_pow_right (by decide) (show d ≤ q from
    (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hr))).trans hq
  have args := (cheap F m d r hr).pair (Cheap.id F (width hm hd))
  exact (args.comp (cheap_maskRows F hm hq hd)).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {I : Type*} {A C D : Format} {m d h u r t v n v' n' : ℕ}
  {L : Set (Table F)}

abbrev Fmt.view (d r : ℕ) (A : Format) := Format.vec ((d + 1) * r) A
abbrev Fmt.wave (d r t : ℕ) (A C : Format) := view d t (view d r (A.pair C))
abbrev Fmt.waveIn (m d h : ℕ) (A C : Format) := (rows m d h A).pair (.vec m (.vec h C))

def Fmt.around (r t : ℕ) (x : (waveIn m d h A C).obj) :
    (rows m d h (wave d r t A C)).obj := expand t (expand r (zip x))

def waveCost (m d h r t v n v' n' : ℕ) (A C D : Format) :=
  12 * (Fmt.rows m d h (A.pair C)).width + expandCost m d h r v n (A.pair C) +
    expandCost m d h t v' n' (Fmt.view d r (A.pair C)) + updateCost m d h (Fmt.wave d r t A C) D

theorem computes_wave (hu : 3 ≤ u) (hr : 0 < r) (ht : 0 < t)
    (h₁ : Access F u L (m + (d + 1) * r) v n) (h₂ : Access F u L (m + (d + 1) * t) v' n')
    (hv : (Format.vec h (A.pair C)).width ≤ v)
    (hv' : (Format.vec h (Fmt.view d r (A.pair C))).width ≤ v')
    (f : (Fmt.wave d r t A C).obj → D.obj) (g : (Fmt.wave d r t A C).obj → F)
    (hw : (Fmt.wave d r t A C).width + D.width ≤ u) (hg : weightTable f g ∈ L)
    (X : I → (Fmt.waveIn m d h A C).obj) (hx : ∀ i, Fmt.Reciprocal (.vec h A) (X i).1) :
    Computes F u L (Fmt.waveIn m d h A C) (Fmt.rows m d h D)
      X (fun i => Fmt.update f (Fmt.around r t (X i))) (fun i => Fmt.weight g (Fmt.around r t (X i)))
      (waveCost m d h r t v n v' n' A C D) := by
  have p := Computes.of_map (L := L) (x := X)
    (map_zip (m := m) (d := d) (h := h) (A := A) (D := C) hu) (fun _ => rfl)
  have q := computes_expand (L := L) r hu hr h₁ hv (fun i => Fmt.zip (X i)) hx
  have w := computes_expand (L := L) t hu ht h₂ hv' (fun i => Fmt.expand r (Fmt.zip (X i))) hx
  have a := computes_update f g hu hw hg (fun i => Fmt.around r t (X i))
  have out := ((p.comp q).comp w).comp a
  simp only [one_mul, Function.comp_def] at out
  exact out

end OAI.LinearAlgebra.MatrixExponent.Assembly
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (S : Scheme F) (r : S.format.obj) (G : Diagram F x y)

structure Seating where
  vertex : G.V ↪ S.Vtx
  pin : ∀ v, G.Port v ≃ S.LocalPin r (vertex v)
  cover : ∀ p : S.Pin r, ∃ v, vertex v = p.1.1
  sample : ∀ v t, S.table r (vertex v) t = Transcript.sample (G.table v) (t ∘ pin v)
  vacant : ∀ v ∉ Set.range vertex, ∀ t, S.table r v t = 1

variable {S r G}

namespace Seating
variable (a : S.Seating r G)

def atPin (i : Σ v, G.Port v) := S.port r (a.vertex i.1) (a.pin i.1 i.2)

theorem atPin_bijective : Function.Bijective a.atPin := by
  constructor
  · rintro ⟨v, i⟩ ⟨w, j⟩ h
    have h' : v = w := a.vertex.injective (congrArg (fun p => p.1.1) h)
    subst w
    have hs : (a.pin v i).1 = (a.pin v j).1 := congrArg (fun p => p.1.2) h
    have hn : (a.pin v i).2.val = (a.pin v j).2.val := congrArg (fun p => p.2.val) h
    have ht : a.pin v i = a.pin v j :=
      Sigma.ext hs ((Fin.heq_ext_iff (congrArg (fun z => S.width r (a.vertex v, z)) hs)).mpr hn)
    rw [(a.pin v).injective ht]
  · rintro ⟨⟨v, j⟩, i⟩
    obtain ⟨u, hu⟩ := a.cover ⟨(v, j), i⟩
    change a.vertex u = v at hu
    subst v
    refine ⟨⟨u, (a.pin u).symm ⟨j, i⟩⟩, ?_⟩
    simp only [atPin, Equiv.apply_symm_apply]
    rfl

def ends : G.End ≃ S.Pin r := G.portEquiv.symm.trans (Equiv.ofBijective a.atPin a.atPin_bijective)

theorem ends_at (v : G.V) (p : G.Port v) :
    a.ends (G.portEquiv ⟨v, p⟩) = S.port r (a.vertex v) (a.pin v p) := by
  simp [ends, atPin]

end Seating

variable (S r G)

structure Presentation extends Seating S r G where
  proper : S.Proper r
  internal : ∀ e : G.E, S.Joins r (toSeating.ends (.inl (.inr e))) (toSeating.ends (.inr (.inr e)))
  input : ∀ i : slots x, S.peer r (toSeating.ends (.inl (.inl i))).1 = none
  output : ∀ i : slots y, S.peer r (toSeating.ends (.inr (.inl i))).1 = none

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {a b c : S.Pin r}

theorem Joins.symm (h : S.Joins r a b) (p : S.Proper r) : S.Joins r b a :=
  ⟨(p _ _ h.1).1, h.2.symm⟩

theorem Joins.unique (h : S.Joins r a b) (k : S.Joins r a c) : b = c := by
  have he := Option.some.inj (h.1.symm.trans k.1)
  exact Sigma.ext he ((Fin.heq_ext_iff (congrArg (S.width r) he)).mpr (h.2.symm.trans k.2))

namespace Presentation
variable [Field F] {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)
  (u : Val x) (v : Val y)

def read (z : G.E → Bool) : S.Pin r → Bool :=
  Sum.elim (Sum.elim (bits x u) z) (Sum.elim (bits y v) z) ∘ p.toSeating.ends.symm

theorem read_end (z : G.E → Bool) (t : G.End) :
    p.read u v z (p.toSeating.ends t) = Sum.elim (Sum.elim (bits x u) z) (Sum.elim (bits y v) z) t := by
  simp only [read, Function.comp_apply, Equiv.symm_apply_apply]

def exterior (q : S.exposed r) := p.read u v (fun _ => false) q.val

theorem read_agrees (z : G.E → Bool) : S.Agrees r (p.exterior u v) (p.read u v z) := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨t, rfl⟩ := p.toSeating.ends.surjective q
    change p.read u v z (p.toSeating.ends t) = p.read u v _ (p.toSeating.ends t)
    rw [read_end, read_end]
    rcases t with (i|e)|(i|e)
    · rfl
    · rw [(p.internal e).1] at h
      contradiction
    · rfl
    · rw [((p.internal e).symm p.proper).1] at h
      contradiction
  · intro q t h
    obtain ⟨i, rfl⟩ := p.toSeating.ends.surjective q
    rcases i with (i|e)|(i|e)
    · exact (by simpa [p.input i] using h.1 : False).elim
    · rw [h.unique (p.internal e), read_end, read_end]
      rfl
    · exact (by simpa [p.output i] using h.1 : False).elim
    · rw [h.unique ((p.internal e).symm p.proper), read_end, read_end]
      rfl

theorem read_injective : Function.Injective (p.read u v) := by
  intro z w h
  funext e
  have he := congrFun h (p.toSeating.ends (.inl (.inr e)))
  simpa only [read_end, Sum.elim_inl, Sum.elim_inr] using he

theorem read_surjective (w : S.Pin r → Bool) (hw : S.Agrees r (p.exterior u v) w) :
    ∃ z, p.read u v z = w := by
  let z e := w (p.toSeating.ends (.inl (.inr e)))
  refine ⟨z, funext fun q => ?_⟩
  obtain ⟨t, rfl⟩ := p.toSeating.ends.surjective q
  rcases t with (i|e)|(i|e)
  · exact ((p.read_agrees u v z).1 ⟨_, p.input i⟩).trans (hw.1 ⟨_, p.input i⟩).symm
  · rw [read_end]; rfl
  · exact ((p.read_agrees u v z).1 ⟨_, p.output i⟩).trans (hw.1 ⟨_, p.output i⟩).symm
  · rw [read_end]
    exact hw.2 _ _ (p.internal e)

theorem table_eq (z : G.E → Bool) (w : G.V) :
    S.table r (p.vertex w) (p.read u v z ∘ S.port r (p.vertex w)) = G.vertex u v z w := by
  rw [p.sample, ← Transcript.sample_wires]
  apply congrArg (Transcript.sample _)
  funext i
  simp only [Function.comp_apply, ← p.toSeating.ends_at, read_end]
  rcases i with i | i
  · change Sum.elim _ _ (G.src ⟨w, i⟩) = _
    simp only [Transcript.wires]
    cases G.src ⟨w, i⟩ <;> rfl
  · change Sum.elim _ _ (G.dst ⟨w, i⟩) = _
    simp only [Transcript.wires]
    cases G.dst ⟨w, i⟩ <;> rfl

theorem eval : S.eval r (p.exterior u v) = G.eval u v := by
  unfold Scheme.eval Diagram.eval
  symm
  refine Fintype.sum_of_injective (p.read u v) (p.read_injective u v) _ _ ?_ ?_
  · intro w hw
    exact ite_eq_right fun h => hw (p.read_surjective u v w h)
  · intro z
    rw [ite_eq_left (p.read_agrees u v z)]
    exact Fintype.prod_of_injective p.vertex p.vertex.injective _ _
      (fun i hi => p.vacant i hi _) (fun w => (p.table_eq u v z w).symm)

end Presentation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Transcript

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}
  {G : Diagram F x y} (p : S.Presentation r G)

def Directed : Prop :=
  ∀ t : G.End, S.direction r (p.toSeating.ends t).1 = t.isRight

theorem side (h : p.Directed) (v : G.V) (i : G.Port v) :
    S.direction r (p.vertex v, (p.pin v i).1) = i.isRight := by
  have he := h (G.portEquiv ⟨v, i⟩)
  rw [p.toSeating.ends_at] at he
  cases i <;> exact he

private theorem split {A B C D : Type} (e : A ⊕ B ≃ C ⊕ D)
    (h : ∀ i, (e i).isRight = i.isRight) :
    ∃ f : A ≃ C, ∃ g : B ≃ D, f.sumCongr g = e := by
  have l (a : A) : ∃ c, e (.inl a) = .inl c := by
    have hi := h (.inl a)
    cases he : e (.inl a) <;> simp_all
  have r (b : B) : ∃ d, e (.inr b) = .inr d := by
    have hi := h (.inr b)
    cases he : e (.inr b) <;> simp_all
  choose f hf using l
  choose g hg using r
  have he : Sum.map f g = e := by funext i; cases i <;> simp [hf, hg]
  have hk : Function.Bijective (Sum.map f g) := he.symm ▸ e.bijective
  obtain ⟨h₁, h₂⟩ := Sum.map_bijective.mp hk
  exact ⟨Equiv.ofBijective f h₁, Equiv.ofBijective g h₂, Equiv.ext (congrFun he)⟩

def stationTable (v : G.V) := (S.pattern r (p.vertex v)).orderedTable (p.vertex v).2.2

def stationPin (v : G.V) : Ports (p.stationTable v) ≃ S.LocalPin r (p.vertex v) :=
  (S.pattern r (p.vertex v)).orderedPin (p.vertex v).2.2

variable (h : p.Directed)

include h in
private theorem split_pin (v : G.V) :
    ∃ f : slots (p.stationTable v).1 ≃ slots (G.table v).1,
      ∃ g : slots (p.stationTable v).2.1 ≃ slots (G.table v).2.1,
        f.sumCongr g = (p.stationPin v).trans (p.pin v).symm := by
  apply split
  intro i
  rw [← p.side h, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (S.pattern r (p.vertex v)).pin_side _ i

private def left (v : G.V) := (p.split_pin h v).choose
private def right (v : G.V) := (p.split_pin h v).choose_spec.choose

def ordered : Diagram F x y where
  V := G.V
  E := G.E
  table := p.stationTable
  src := (Equiv.sigmaCongrRight (p.left h)).trans G.src
  dst := (Equiv.sigmaCongrRight (p.right h)).trans G.dst

private def seatOrdered : S.Seating r (p.ordered h) where
  vertex := p.vertex
  pin := p.stationPin
  cover := p.cover
  sample v t := ((S.pattern r (p.vertex v)).sample_ordered (p.vertex v).2.2 t).symm
  vacant := p.vacant

private theorem same_ends : (p.seatOrdered h).ends = p.toSeating.ends := by
  apply Equiv.ext
  intro t
  obtain ⟨⟨v, i⟩, rfl⟩ := (p.ordered h).portEquiv.surjective t
  rw [Seating.ends_at]
  let a := (p.left h v).sumCongr (p.right h v)
  have eq : (p.ordered h).portEquiv ⟨v, i⟩ = G.portEquiv ⟨v, a i⟩ := by cases i <;> rfl
  rw [eq]
  refine Eq.trans ?_ (p.toSeating.ends_at v (a i)).symm
  change S.port r (p.vertex v) (p.stationPin v i) = S.port r (p.vertex v) (p.pin v (a i))
  have ha : a = (p.stationPin v).trans (p.pin v).symm := (p.split_pin h v).choose_spec.choose_spec
  rw [ha]
  exact congrArg _ ((p.pin v).apply_symm_apply (p.stationPin v i)).symm

def toOrdered : S.Presentation r (p.ordered h) where
  toSeating := p.seatOrdered h
  proper := p.proper
  internal := by rw [same_ends]; exact p.internal
  input := by rw [same_ends]; exact p.input
  output := by rw [same_ends]; exact p.output

theorem ordered_ends : (p.toOrdered h).toSeating.ends = p.toSeating.ends := p.same_ends h

theorem ordered_eval (a : Val x) (b : Val y) : (p.ordered h).eval a b = G.eval a b := by
  rw [← (p.toOrdered h).eval, ← p.eval]
  unfold exterior read
  rw [ordered_ends]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Transcript

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}

private def startFromOrdered (S : Scheme F) (r : S.format.obj) (s : S.Span) :=
  (S.pattern r s.1).start s.1.2.2 s.2

private def location (z : S.Pin r) : S.Vtx × ℕ :=
  (z.1.1, S.startFromOrdered r z.1 + z.2.val)

private def remote (z : S.Pin r) : Option (S.Vtx × ℕ) :=
  (S.peer r z.1).map fun t => (t.1, S.startFromOrdered r t + z.2.val)

omit [Field F] in
private theorem Joins.remote_eq {z w : S.Pin r} (h : S.Joins r z w) :
    remote z = some (location w) := by
  simp only [remote, location, h.1, h.2, Option.map_some]

namespace Presentation
variable {G : Diagram F x y} (p : S.Presentation r G)

private def pinAt (v : G.V) (i : G.Port v) := S.port r (p.vertex v) (p.pin v i)

private def offset (G : Diagram F x y) (v : G.V) : G.Port v → ℕ :=
  Sum.elim (fun i => (positions (G.table v).1 i).val)
    (fun i => (positions (G.table v).2.1 i).val)

private def Aligned : Prop :=
  ∀ v i, offset G v i = S.startFromOrdered r (p.pinAt v i).1 + (p.pinAt v i).2.val

private def relabel (t : G.V × ℕ) : S.Vtx × ℕ := (p.vertex t.1, t.2)

private theorem relabel_inj : Function.Injective p.relabel := by
  intro i j h
  exact Prod.ext (p.vertex.injective (congrArg Prod.fst h)) (congrArg (Prod.snd (α := S.Vtx)) h)

private theorem loc_src (ha : p.Aligned) (e : slots x ⊕ G.E) :
    location (p.toSeating.ends (.inl e)) =
      p.relabel ((G.src.symm e).1, (positions (G.table (G.src.symm e).1).1 (G.src.symm e).2).val) := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.src.surjective e
  rw [Equiv.symm_apply_apply]
  have he : p.toSeating.ends (.inl (G.src ⟨v, i⟩)) = p.pinAt v (.inl i) :=
    p.toSeating.ends_at v (.inl i)
  rw [he, location, ← ha]
  rfl

private theorem loc_dst (ha : p.Aligned) (e : slots y ⊕ G.E) :
    location (p.toSeating.ends (.inr e)) =
      p.relabel ((G.dst.symm e).1, (positions (G.table (G.dst.symm e).1).2.1 (G.dst.symm e).2).val) := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.dst.surjective e
  rw [Equiv.symm_apply_apply]
  have he : p.toSeating.ends (.inr (G.dst ⟨v, i⟩)) = p.pinAt v (.inr i) :=
    p.toSeating.ends_at v (.inr i)
  rw [he, location, ← ha]
  rfl

private theorem mapped_peer (ha : p.Aligned) (v : G.V) (i : G.Port v) :
    (G.portPeer v i).2.map p.relabel = remote (p.pinAt v i) := by
  rcases i with i | i
  · have he : p.pinAt v (.inl i) = p.toSeating.ends (.inl (G.src ⟨v, i⟩)) :=
      (p.toSeating.ends_at v (.inl i)).symm
    rw [he]
    unfold Diagram.portPeer
    dsimp only
    cases G.src ⟨v, i⟩ with
    | inl i => simp only [remote, p.input, Sum.elim_inl, Option.map_none]
    | inr e => rw [(p.internal e).remote_eq, p.loc_dst ha]; rfl
  · have he : p.pinAt v (.inr i) = p.toSeating.ends (.inr (G.dst ⟨v, i⟩)) :=
      (p.toSeating.ends_at v (.inr i)).symm
    rw [he]
    unfold Diagram.portPeer
    dsimp only
    cases G.dst ⟨v, i⟩ with
    | inl i => simp only [remote, p.output, Sum.elim_inl, Option.map_none]
    | inr e => rw [((p.internal e).symm p.proper).remote_eq, p.loc_src ha]; rfl

private theorem adjacent (ha : p.Aligned) (v : G.V) (i j : G.Port v)
    (hb : i.isRight = j.isRight) (hs : (p.pinAt v i).1 = (p.pinAt v j).1)
    (hn : offset G v i + 1 = offset G v j) :
    G.portPeer v j = Diagram.advance (G.portPeer v i) := by
  have he : (p.pinAt v i).2.val + 1 = (p.pinAt v j).2.val := by
    rw [ha, ha] at hn
    have := congrArg (S.startFromOrdered r) hs
    omega
  apply Prod.ext
  · cases i <;> cases j <;> exact hb.symm
  · have inj : Function.Injective (Option.map p.relabel) := by
      rintro (_|a) (_|b) he <;> simp_all [p.relabel_inj.eq_iff]
    apply inj
    let a : S.Vtx × ℕ → S.Vtx × ℕ := fun t => (t.1, t.2 + 1)
    have eq : (Diagram.advance (G.portPeer v i)).2.map p.relabel =
        ((G.portPeer v i).2.map p.relabel).map a := by
      unfold Diagram.advance
      cases (G.portPeer v i).2 <;> rfl
    rw [eq, p.mapped_peer ha, p.mapped_peer ha]
    unfold remote
    rw [← he, ← hs]
    cases S.peer r (p.pinAt v i).1 <;> rfl

private def position (G : Diagram F x y) (v : G.V) : G.Port v ≃ Fin (G.arity v) :=
  positions (.pair (G.table v).1 (G.table v).2.1)

omit [Field F] in
private theorem position_val (v : G.V) (i : G.Port v) :
    (position G v i).val = (if i.isRight then wd (G.table v).1 else 0) + offset G v i := by
  cases i
  · exact (Nat.zero_add _).symm
  · rfl

private def block (v : G.V) (i : G.Port v) : Fin (2 ^ (S.e + 1)) :=
  ⟨(if i.isRight then 2 ^ S.e else 0) + (p.pin v i).1.val, by
    have := (p.pin v i).1.isLt
    rw [pow_succ]
    split <;> omega⟩

private theorem block_mono (h : p.Directed) (ha : p.Aligned) (v : G.V) (i j : G.Port v)
    (hn : (position G v i).val ≤ (position G v j).val) : p.block v i ≤ p.block v j := by
  simp only [position_val] at hn
  by_cases hb : i.isRight = j.isRight
  · rw [hb, ha, ha] at hn
    suffices he : (p.pin v i).1 ≤ (p.pin v j).1 by
      simp only [block, Fin.mk_le_mk, hb]
      exact Nat.add_le_add_left he _
    by_contra! he
    have hd := (p.side h v j).trans (hb.symm.trans (p.side h v i).symm)
    have ht : S.startFromOrdered r (p.pinAt v j).1 + S.width r (p.pinAt v j).1 ≤ S.startFromOrdered r (p.pinAt v i).1 :=
      (S.pattern r (p.vertex v)).start_left (p.vertex v).2.2 hd he
    have := (p.pinAt v j).2.isLt
    omega
  · rcases i with i | i <;> rcases j with j | j
    · exact (hb rfl).elim
    · have := (p.pin v (.inl i)).1.isLt
      change 0 + _ ≤ 2 ^ S.e + _
      omega
    · have : offset G v (.inl j) < wd (G.table v).1 := Fin.isLt _
      change wd _ + _ ≤ 0 + _ at hn
      omega
    · exact (hb rfl).elim

private theorem block_next (ha : p.Aligned) (v : G.V) (i j : G.Port v)
    (hn : (position G v i).val + 1 = (position G v j).val) (he : p.block v i = p.block v j) :
    G.portPeer v j = Diagram.advance (G.portPeer v i) := by
  have he' := congrArg Fin.val he
  simp only [block] at he'
  have hb : i.isRight = j.isRight := by
    have hi := (p.pin v i).1.isLt
    have hj := (p.pin v j).1.isLt
    cases hi' : i.isRight <;> cases hj' : j.isRight <;>
      simp [hi', hj'] at he' ⊢ <;> omega
  have hs : (p.pin v i).1 = (p.pin v j).1 := by
    rw [hb] at he'
    exact Fin.ext (Nat.add_left_cancel he')
  simp only [position_val, hb] at hn
  exact p.adjacent ha v i j hb (congrArg (Prod.mk (p.vertex v)) hs) (by omega)

private theorem portOrder (h : p.Directed) (ha : p.Aligned) : G.PortOrder (2 ^ (S.e + 1)) := by
  intro v
  let e := position G v
  refine ⟨p.block v ∘ e.symm, ?_, ?_⟩
  · intro i j hn
    apply p.block_mono h ha
    simpa only [e, Equiv.apply_symm_apply] using (show i.val ≤ j.val from hn)
  · intro i j hn he
    apply p.block_next ha v (e.symm i) (e.symm j) _ he
    simpa only [e, Equiv.apply_symm_apply] using hn

private theorem ordered_aligned (h : p.Directed) : (p.toOrdered h).Aligned := by
  rintro v (i|i)
  · exact (S.pattern r (p.vertex v)).position_left (p.vertex v).2.2 i
  · exact (S.pattern r (p.vertex v)).position_right (p.vertex v).2.2 i

theorem ordered_order (h : p.Directed) : (p.ordered h).PortOrder (2 ^ (S.e + 1)) := by
  apply (p.toOrdered h).portOrder
  · unfold Directed
    rw [p.ordered_ends h]
    exact h
  · exact p.ordered_aligned h

def route {d k e : ℕ} (A : Pattern F d k e) (j : Coloring.B k) (near : Coloring.B d → Pattern F d k e)
    (name : Coloring.B d → Coloring.B k → ℕ) : List (Bool × Option (ℕ × ℕ)) :=
  List.ofFn fun i : Fin (wd (A.wire j false) + wd (A.wire j true)) =>
    let arg := (positions (.pair (A.wire j false) (A.wire j true))).symm i
    let pin := A.orderedPin j arg
    (arg.isRight, (A.peer j pin.1).map (fun t =>
      (name t.1 t.2.1, (near t.1).start t.2.1 t.2.2 + pin.2.val)))

def peerRows (v : S.Vtx) (f : S.Vtx → ℕ) (r : S.format.obj) :=
  route (S.pattern r v) v.2.2 (fun j => S.pattern r ((r v.1).1 j, v.2.1, v.2.2))
    (fun j k => f ((r v.1).1 j, v.2.1, k))

def Canonical : Prop :=
  ∀ v, G.table v = p.stationTable v ∧ ∀ f : S.Vtx → ℕ,
    List.ofFn (fun i : Fin (G.arity v) =>
      ((G.peer v i).1, (G.peer v i).2.map (Prod.map (f ∘ p.vertex) id))) =
      peerRows (p.vertex v) f r

theorem canonical_ordered (h : p.Directed) : (p.toOrdered h).Canonical := by
  let q := p.toOrdered h
  have hq : q.Aligned := p.ordered_aligned h
  intro v
  refine ⟨rfl, fun f => ?_⟩
  let A := S.pattern r (p.vertex v)
  let j := (p.vertex v).2.2
  let G' := p.ordered h
  unfold peerRows route
  refine congrArg List.ofFn (funext fun i : Fin (G'.arity v) => ?_)
  let x := (position G' v).symm i
  have he := q.mapped_peer hq v x
  apply Prod.ext
  · change (G'.portPeer v x).1 = x.isRight
    cases x <;> rfl
  · have e : (G'.peer v i).2.map (Prod.map (f ∘ q.vertex) id) =
        (remote (q.pinAt v x)).map (Prod.map f id) := by
      rw [← he, Option.map_map]
      rfl
    change (G'.peer v i).2.map (Prod.map (f ∘ q.vertex) id) = _
    rw [e]
    let s := A.orderedPin j x
    change (((A.peer j s.1).map _).map _).map _ = (A.peer j s.1).map _
    cases A.peer j s.1 <;> rfl

end Presentation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
    (S : Scheme F) (r : S.format.obj) (G : HostNet F L h u)

def side (i : G.E) (t : Bool) := cond t (G.dst i) (G.src i)

def endBit (i : G.E) (t : Bool) (j : Fin u) : G.diagram.End :=
  let q := G.units.bits.symm (i, j)
  cond t (.inr (.inr q)) (.inl (.inr q))

def spanAt (host : G.V ↪ B S.m) (block : Cell h ↪ B S.h) (stub : G.E → Bool → B S.e)
    (i : G.E) (t : Bool) : S.Span :=
  ((host (side G i t), block (G.ix i), 0), stub i t)

def outgoing (p : S.Span) : Prop :=
  0 < S.width r p ∧ S.direction r p = false ∧ (S.peer r p).isSome

structure Posting extends S.Presentation r G.diagram where
  host : G.V ↪ B S.m
  block : Cell h ↪ B S.h
  stub : G.E → Bool → B S.e
  index : G.V → G.V → B S.d
  vertex_eq : ∀ v, vertex v = (host (G.units.place v).1, block (G.units.place v).2, 0)
  ordered : ∀ i t j, let p := toSeating.ends (endBit G i t j)
    p.1 = S.spanAt G host block stub i t ∧ p.2.val = j.val
  length : ∀ i t, S.width r (S.spanAt G host block stub i t) = u
  dir : ∀ i t, S.direction r (S.spanAt G host block stub i t) = t
  link : ∀ i t, let p := S.spanAt G host block stub i t
    (S.pattern r p.1).peer p.1.2.2 p.2 =
      some (index (side G i t) (side G i (!t)), 0, stub i (!t))

namespace Posting

variable {S r G} (p : S.Posting r G) (hu : 0 < u)

abbrev span := S.spanAt G p.host p.block p.stub

include hu in
theorem target (i : G.E) :
    (r (p.host (G.src i))).1 (p.index (G.src i) (G.dst i)) = p.host (G.dst i) := by
  let t : Fin u := ⟨0, hu⟩
  have he := (p.internal (G.units.bits.symm (i, t))).1
  change S.peer r (p.toSeating.ends (endBit G i false t)).1 =
    some (p.toSeating.ends (endBit G i true t)).1 at he
  rw [(p.ordered _ _ _).1, (p.ordered _ _ _).1, peer, p.link] at he
  exact congrArg (fun q : S.Span => q.1.1) (Option.some.inj he)

include hu in
theorem distinct {i j : G.E} (h : p.span i false = p.span j false) : i = j := by
  let t : Fin u := ⟨0, hu⟩
  have hi := p.ordered i false t
  have hj := p.ordered j false t
  have ht : p.toSeating.ends (endBit G i false t) = p.toSeating.ends (endBit G j false t) := by
    have hf := hi.1.trans (h.trans hj.1.symm)
    exact Sigma.ext hf ((Fin.heq_ext_iff (congrArg (S.width r) hf)).mpr (hi.2.trans hj.2.symm))
  have he := Sum.inr.inj (Sum.inl.inj (p.toSeating.ends.injective ht))
  exact (Prod.mk.inj (G.units.bits.symm.injective he)).1

include hu in
theorem enumerates (w : S.Span) : S.outgoing r w ↔ ∃ i, p.span i false = w := by
  constructor
  · rintro ⟨hl, hd, hp⟩
    obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨w, ⟨0, hl⟩⟩
    have he : (p.toSeating.ends q).1 = w := congrArg Sigma.fst hq
    rcases q with (i|e)|(i|e)
    · rw [← he, p.input] at hp
      cases hp
    · obtain ⟨⟨i, j⟩, rfl⟩ := G.units.bits.symm.surjective e
      exact ⟨i, (p.ordered i false j).1.symm.trans he⟩
    · rw [← he, p.output] at hp
      cases hp
    · obtain ⟨⟨i, j⟩, rfl⟩ := G.units.bits.symm.surjective e
      have : p.span i true = w := (p.ordered i true j).1.symm.trans he
      rw [← this, p.dir] at hd
      cases hd
  · rintro ⟨i, rfl⟩
    unfold outgoing span
    rw [p.length, p.dir, peer, p.link]
    exact ⟨hu, rfl, rfl⟩

end Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

abbrev Diagram.sweep (G : Diagram F x y) : Diagram F x y :=
  {G with table := fun v => ⟨(G.table v).1, (G.table v).2.1,
    fun a b => if G.arity v = 0 then 1 else (G.table v).2.2 a b⟩}

theorem Diagram.sweep_neutral (G : Diagram F x y) (v : G.V)
    (h : G.arity v = 0) (t : Transcript.Ports (G.table v) → Bool) :
    Transcript.sample (G.sweep.table v) t = 1 :=
  ite_eq_left h

namespace Packing

abbrev HostNet.sweep {T : Type} {L : Fringe x y T} {h u : ℕ}
    (G : HostNet F L h u) : HostNet F L h u :=
  {G with diagram := G.diagram.sweep, units :=
    ⟨G.units.place, G.units.bits, G.units.left, G.units.right⟩}

end Packing

namespace Assembly
open Coloring Packing

namespace Pattern
variable {d e k : ℕ} (P : Pattern F d k e)

def empty (j : B k) := ∀ s, P.width j s = 0

def charge (j : B k) := if P.empty j then P.value j (fun _ _ => false) else 1

abbrev sweep := {P with value := fun j t => if P.empty j then 1 else P.value j t}

theorem after_sweep (j : B k) (t : (s : B e) → Fin (P.width j s) → Bool) :
    P.value j t = P.charge j * P.sweep.value j t := by
  by_cases h : P.empty j
  · simp only [charge, ite_eq_left h, mul_one]
    apply congrArg (P.value j)
    funext s i
    exact (Nat.not_lt_zero _ (i.isLt.trans_eq (h s))).elim
  · simp only [charge, ite_eq_right h, one_mul]

end Pattern

namespace Scheme
variable (S : Scheme F) (r : S.format.obj)

abbrev sweep := {S with decode := fun i => (S.decode i).sweep}

def scalar (i : B S.ℓ) := ∏ j, (S.decode i).charge j

theorem sweep_eval (u : S.exposed r → Bool) :
    S.eval r u = Fmt.weight S.scalar r * S.sweep.eval r u := by
  have hc : Fmt.weight S.scalar r = ∏ v : S.Vtx, (S.pattern r v).charge v.2.2 := by
    simp only [Vtx, Fintype.prod_prod_type, pattern, Fmt.weight, scalar]
  unfold eval
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : S.Agrees r u y
  · rw [ite_eq_left h, ite_eq_left (show S.sweep.Agrees r u y from h), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (S.pattern r j).after_sweep j.2.2 _
  · rw [ite_eq_right h, ite_eq_right (show ¬ S.sweep.Agrees r u y from h), mul_zero]

variable {S r} {G : Diagram F x y} (p : S.Presentation r G)

theorem Presentation.empty_iff (v : G.V) :
    (S.pattern r (p.vertex v)).empty (p.vertex v).2.2 ↔ G.arity v = 0 := by
  have hc := Fintype.card_congr (p.pin v)
  simp only [Diagram.Port, LocalPin, Fintype.card_sigma, Fintype.card_sum, card_slots,
    Fintype.card_fin] at hc
  change G.arity v = ∑ s, S.width r (p.vertex v, s) at hc
  rw [hc, Finset.sum_eq_zero_iff]
  simp [Pattern.empty, width]

def Presentation.sweepSeats : S.sweep.Seating r G.sweep where
  vertex := p.vertex
  pin := p.pin
  cover := p.cover
  sample v t := by
    change (if (S.pattern r (p.vertex v)).empty (p.vertex v).2.2 then 1 else S.table r _ t) =
      if G.arity v = 0 then 1 else Transcript.sample _ _
    simp only [p.empty_iff]
    exact congrArg (fun z => if G.arity v = 0 then 1 else z) (p.sample v t)
  vacant v hv t := by
    change (if (S.pattern r v).empty v.2.2 then 1 else S.table r v t) = 1
    exact ite_eq_left_iff.mpr (fun _ => p.vacant v hv t)

theorem Presentation.sweep_end (t : G.End) : p.sweepSeats.ends t = p.toSeating.ends t := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective t
  change p.sweepSeats.ends (G.sweep.portEquiv ⟨v, i⟩) = _
  rw [Seating.ends_at, Seating.ends_at]
  rfl

def Presentation.sweep : S.sweep.Presentation r G.sweep where
  toSeating := p.sweepSeats
  proper := p.proper
  internal e := by erw [p.sweep_end, p.sweep_end]; exact p.internal e
  input i := by erw [p.sweep_end]; exact p.input i
  output i := by erw [p.sweep_end]; exact p.output i

def Posting.sweep {T : Type} {L : Fringe x y T} {h u : ℕ} {G : HostNet F L h u}
    (p : S.Posting r G) : S.sweep.Posting r G.sweep :=
  ⟨p.toPresentation.sweep, p.host, p.block, p.stub, p.index, p.vertex_eq, p.ordered, p.length, p.dir, p.link⟩

include p in
theorem Presentation.sweep_eval (a : Val x) (b : Val y) :
    G.eval a b = Fmt.weight S.scalar r * G.sweep.eval a b := by
  rw [← p.eval, ← p.sweep.eval]
  exact Scheme.sweep_eval S r _

end Scheme
end Assembly
end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {x y : Wire}
  {G : Diagram F x y} (p : S.Presentation r G)

def wirePin (e : G.E) (t : Bool) : S.Pin r :=
  p.toSeating.ends (cond t (.inr (.inr e)) (.inl (.inr e)))

theorem wirePin_at (e : G.E) (t : Bool) :
    (p.wirePin e t).1.1 = p.vertex (cond t (G.target e) (G.source e)) := by
  have h (a : G.End) : (p.toSeating.ends a).1.1 = p.vertex (G.station a) := by
    obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective a
    rw [Seating.ends_at, G.station_port]
    rfl
  cases t <;> exact h _

theorem wirePin_peer (e : G.E) (t : Bool) :
    S.peer r (p.wirePin e t).1 = some (p.wirePin e (!t)).1 := by
  cases t
  · exact (p.internal e).1
  · exact (p.proper _ _ (p.internal e).1).1

theorem wirePin_dir (h : p.Directed) (e : G.E) (t : Bool) :
    S.direction r (p.wirePin e t).1 = t := by cases t <;> exact h _

def Uniform (u : ℕ) : Prop := ∀ e, S.width r (p.wirePin e false).1 = u

theorem wirePin_width {u : ℕ} (h : p.Uniform u) (e : G.E) (t : Bool) :
    S.width r (p.wirePin e t).1 = u := by
  cases t
  · exact h e
  · exact (p.proper _ _ (p.internal e).1).2.1.symm.trans (h e)

abbrev Bundle := ↥(Set.range (fun e => (p.wirePin e false).1))

def root (i : p.Bundle) : G.E := i.property.choose

theorem origin (i : p.Bundle) : (p.wirePin (p.root i) false).1 = i.val := i.property.choose_spec

variable {u : ℕ} (hd : p.Directed) (hu : p.Uniform u)

def locate (e : G.E) : p.Bundle × Fin u :=
  (⟨(p.wirePin e false).1, ⟨e, rfl⟩⟩, (p.wirePin e false).2.cast (hu e))

theorem located (e : G.E) (t : Bool) :
    (p.wirePin e t).1 = (p.wirePin (p.root (p.locate hu e).1) t).1 ∧
    (p.wirePin e t).2.val = (p.locate hu e).2.val := by
  have h := (p.origin (p.locate hu e).1).symm
  cases t
  · exact ⟨h, rfl⟩
  · refine ⟨Option.some.inj ?_, (p.internal e).2.symm⟩
    exact (p.wirePin_peer e false).symm.trans ((congrArg (S.peer r) h).trans (p.wirePin_peer _ false))

include hd in
theorem locate_bijective : Function.Bijective (p.locate hu) := by
  constructor
  · intro i j h
    have he : (p.wirePin i false).1 = (p.wirePin j false).1 := congrArg (fun z => z.1.val) h
    have ht : (p.wirePin i false).2.val = (p.wirePin j false).2.val := congrArg (fun z => z.2.val) h
    have hp : p.wirePin i false = p.wirePin j false :=
      Sigma.ext he ((Fin.heq_ext_iff (congrArg (S.width r) he)).mpr ht)
    exact Sum.inr.inj (Sum.inl.inj (p.toSeating.ends.injective hp))
  · rintro ⟨⟨_, e, rfl⟩, j⟩
    let a : S.Pin r := ⟨(p.wirePin e false).1, j.cast (hu e).symm⟩
    obtain ⟨t, ht⟩ := p.toSeating.ends.surjective a
    have hdir : t.isRight = false := (hd t).symm.trans
      ((congrArg (fun x => S.direction r x.1) ht).trans (p.wirePin_dir hd e false))
    rcases t with (i|k)|i
    · have hh := p.input i
      rw [ht] at hh
      exact (Option.some_ne_none _ ((p.wirePin_peer e false).symm.trans hh)).elim
    · have hspan := congrArg Sigma.fst ht
      have hbit := congrArg (fun x => x.2.val) ht
      exact ⟨k, Prod.ext (Subtype.ext hspan) (Fin.ext hbit)⟩
    · contradiction

def packets : Packing.Packets G u where
  E := p.Bundle
  src i := G.source (p.root i)
  dst i := G.target (p.root i)
  bits := Equiv.ofBijective (p.locate hu) (p.locate_bijective hd hu)
  left e := p.vertex.injective ((p.wirePin_at _ false).symm.trans
    ((congrArg Prod.fst (p.located hu e false).1.symm).trans (p.wirePin_at e false)))
  right e := p.vertex.injective ((p.wirePin_at _ true).symm.trans
    ((congrArg Prod.fst (p.located hu e true).1.symm).trans (p.wirePin_at e true)))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj}
  {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)

def outer : slots x ⊕ slots y → S.exposed r
  | .inl i => ⟨_, p.input i⟩
  | .inr i => ⟨_, p.output i⟩

theorem outer_bijective : Function.Bijective p.outer := by
  constructor
  · intro i j h
    have e := congrArg (fun z => p.toSeating.ends.symm z.val) h
    cases i <;> cases j <;> simp [outer] at e <;> simp [e]
  · rintro ⟨a, ha⟩
    obtain ⟨t, rfl⟩ := p.toSeating.ends.surjective a
    rcases t with (i|e)|(i|e)
    · exact ⟨.inl i, rfl⟩
    · rw [(p.internal e).1] at ha
      contradiction
    · exact ⟨.inr i, rfl⟩
    · rw [((p.internal e).symm p.proper).1] at ha
      contradiction

def boundary := Equiv.ofBijective p.outer p.outer_bijective

@[simp] theorem exterior_boundary (a : Val x) (b : Val y) (i : slots x ⊕ slots y) :
    p.exterior a b (p.boundary i) = Sum.elim (bits x a) (bits y b) i := by
  cases i <;> simp [boundary, outer, exterior, read_end]

include p in
theorem exposed_card : Fintype.card (S.exposed r) = wd x + wd y := by
  rw [← Fintype.card_congr p.boundary, Fintype.card_sum, card_slots, card_slots]

include p in
theorem fits {V k : ℕ} (h : 2 ^ S.m + wd x + wd y ≤ V) (hl : ∀ i, S.load r i ≤ 2 ^ k) :
    S.Fits r V k := by
  refine ⟨le_trans ?_ h, hl⟩
  have he : ∑ i, S.load r i = wd x + wd y := by
    rw [← p.exposed_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv (S.owner r))]
    exact Fintype.card_sigma.symm
  calc
    _ ≤ ∑ i, (1 + S.load r i) := Finset.sum_le_sum fun i _ => by omega
    _ = _ := by simp [Finset.sum_add_distrib, he, add_assoc]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end
end

section
noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

structure Chart (h : ℕ) where
  base : B h → B h
  location : B h → B h
  mask : B h → Bool
  support : Finset (B h)
  degree : ℕ

namespace Chart

variable {h : ℕ} (p : Chart h)

def label (y : B h → B h) := colours p.support p.degree p.base (p.base ∘ y) p.mask

def route (b c : B h → B h) (i : B h) : B h :=
  if p.mask i then p.location (b i + c i) else i

def left (y : B h → B h) := p.route p.base (p.label y)
def right (y : B h → B h) := p.route (p.base ∘ y) (p.label y)

def run (inv : (B h → B h) → (B h → B h)) (y : B h → B h) :=
  (y ∘ inv (p.right y), p.right y ∘ inv (p.left y), p.left y)

end Chart
end OAI.LinearAlgebra.MatrixExponent.Coloring
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

open scoped Classical
variable {V : Type*} {t q : ℕ} (e : V ↪ B q) (R : V → (B t → V) → Prop)

def encode (V : Type*) [Fintype V] : V ↪ B (Fintype.card V) :=
  (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb Nat.lt_two_pow_self.le)

def test (x : B q × (B t → B q)) : Bool :=
  decide (∃ y z, e y = x.1 ∧ e ∘ z = x.2 ∧ R y z)

def check (h : ℕ) (x : (B h → B q) × (B t → B h → B h)) (i : B h) : Bool :=
  test e R (x.1 i, fun j => x.1 (x.2 j i))

theorem check_iff (h : ℕ) (x : B h → B q) (g : B t → B h → B h) :
    (∀ i, check e R h (x, g) i = true) ↔
      ∃! y : B h → V, e ∘ y = x ∧ ∀ i, R (y i) (fun j => y (g j i)) := by
  simp only [check, test, decide_eq_true_eq]
  constructor
  · intro H
    choose y z hy hz he using H
    refine ⟨y, ⟨funext hy, fun i => ?_⟩, fun w hw => funext fun i => ?_⟩
    · have hh : z i = fun j => y (g j i) :=
        funext fun j => e.injective ((congrFun (hz i) j).trans (hy _).symm)
      rw [← hh]
      exact he i
    · exact e.injective ((congrFun hw.1 i).trans (hy i).symm)
  · rintro ⟨y, ⟨rfl, hy⟩, _⟩ i
    exact ⟨y i, fun j => y (g j i), rfl, rfl, hy i⟩

theorem cheap_check (F : Type) [Field F] :
    ∃ k₀, ∀ h k : ℕ, h ≤ k → k₀ ≤ k →
      Cheap F h k (.pair (.vec h (.addr q)) (.vec t (Perm h))) (.vec h .bit)
        (check e R h) 17 := by
  let A := Format.addr q
  let Y := Format.pair A (.vec t A)
  let k₀ := 2 * Y.width + Format.bit.width + Install.localCost Y.width * Format.bit.width
  refine ⟨max k₀ (max A.width (2 ^ t)), fun h k hh hk => ?_⟩
  obtain ⟨hl, ht⟩ := max_le_iff.mp hk
  obtain ⟨ha, ht⟩ := max_le_iff.mp ht
  let X := Format.pair (.vec h A) (.vec t (Perm h))
  have g := Cheap.neighbors F A h k t hh ha ht
  have hx : X.width ≤ 2 ^ h * (100 + k) ^ 12 := by
    obtain ⟨m, _, hm⟩ := g
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hm)
  have hf : Cheap F 0 k Y .bit (test e R) 1 := Cheap.fixed F _ hl
  have hv := Cheap.map (A := Y) (D := .bit) (h := h) (fun _ => test e R) (fun _ => hf)
  have ans := (((Cheap.id F hx).fst.pair g).zip).comp hv
  simp only [Function.comp_def] at ans
  exact ans

end OAI.LinearAlgebra.MatrixExponent.Coloring
end
end

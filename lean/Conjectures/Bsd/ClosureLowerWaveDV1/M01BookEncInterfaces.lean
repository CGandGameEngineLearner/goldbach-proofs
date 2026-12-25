import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

/-!
Pure signature-only interfaces for WeakBSD Lower Sweet-Spot Wave D Part 1
(P20: `BookData.Binary`, `Coh.Book.Enc`, `EncArrowCoherence`, `RankOneFlipTheory`,
`EncReadingTheory`, and `EncAPI` over non-vacuous `Book2Keep.Book2` and
`MegaC14C15.Sheet.Back`).

Completely disjoint from:
- Wave A (`p277`, `ClosureLowerSweetSpotV1`: `C07.Stage`, `C08.SplitSpine`, `C06.Stage`)
- Wave B (`p293`, `ClosureLowerWaveBV1`: `Mix.*`, `BackAPI`, `Affordable`, `C15.Stage`, `Endpoint`)
- Conflicting legacy modules (`CatMaps`, `ZFacts`, `C04Full2`, `CatDiagramOps`, `CatStackA`,
  `C10C13e`, `C04Exact2`, `Book2` over vacuous `C04Full3.Book`).

Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- `OAI/NumberTheory/BSD/RADCOM/C02/Book/{Defs,Page,Wire,Enc,Arrow,Flip,Reading}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C14/NFlag/{Defs,Basic,Action,Tensor}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C14/Fee/Flags.lean`
-/

noncomputable section

namespace Conjectures.Bsd.LowerWaveDV1

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Real
open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform info prob)
open Conjectures.Bsd.Book2Keep (Book2 Bookable2)
open Conjectures.Bsd.MegaC14C15.Sheet (Back BackAPI obBack arrBack)
open Conjectures.Bsd.MegaC14C15.Coh (H Harr Free Register Regular)

/-! ## 1. Binary Alphabets & Non-Vacuous `Wire` Cardinality (`C02/Book/{Page,Enc}.lean`) -/

/-- Exact cardinality of binary words of length `n`. -/
lemma wire_card (n : ℕ) : Nat.card (Wire n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Fin n → Bool) = 2 ^ n
  simp

/-- Equivalence of binary word types determines word length uniquely. -/
lemma wire_eq {n m : ℕ} (g : Wire n ≃ Wire m) : n = m := by
  have h : (2 : ℕ) ^ n = 2 ^ m := by
    have e : Nat.card (Wire n) = Nat.card (Wire m) := Nat.card_congr g
    rwa [wire_card, wire_card] at e
  exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective h

/-- Finite alphabet with power-of-two cardinality (`C02/Book/Enc.lean:12`). -/
def Binary (α : Type*) : Prop := ∃ n : ℕ, Nat.card α = 2 ^ n

namespace Binary

variable {α β : Type*}

lemma card_pos (h : Binary α) : 0 < Nat.card α := by
  obtain ⟨n, e⟩ := h
  rw [e]; exact pow_pos (by decide) _

lemma finite (h : Binary α) : Finite α := (Nat.card_pos_iff.mp h.card_pos).2
lemma nonempty (h : Binary α) : Nonempty α := (Nat.card_pos_iff.mp h.card_pos).1

lemma equiv (h : Binary α) (e : α ≃ β) : Binary β :=
  h.imp fun _ hn => (Nat.card_congr e.symm).trans hn

lemma wire (n : ℕ) : Binary (Wire n) := ⟨n, wire_card n⟩

lemma labeling (h : Binary α) : ∃ n : ℕ, Nonempty (α ≃ Wire n) := by
  have := h.finite
  obtain ⟨n, e⟩ := h
  exact ⟨n, Finite.card_eq.mp (e.trans (wire_card n).symm)⟩

end Binary

/-! ## 2. Normalized Cuts & Dual Flags (`C14/NFlag/Defs.lean`, `C14/Fee/Flags.lean`) -/

/-- Cut bounded by the full cut of a host object (`C14/NFlag/Defs.lean:18`). -/
structure NC {C : Sheet} (X : C.Ob) where
  val : C.Cut
  le : val ≤ X.full

namespace NC

variable {C : Sheet} {X : C.Ob}

theorem ext {a b : NC X} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

theorem val_injective : Function.Injective (val : NC X → C.Cut) := fun _ _ => NC.ext

instance : LE (NC X) := ⟨fun a b => a.val ≤ b.val⟩
instance : LT (NC X) := ⟨fun a b => a.val < b.val⟩
instance : Max (NC X) := ⟨fun a b => ⟨a.val ⊔ b.val, sup_le a.le b.le⟩⟩
instance : Min (NC X) := ⟨fun a b => ⟨a.val ⊓ b.val, inf_le_left.trans a.le⟩⟩

instance : Lattice (NC X) :=
  val_injective.lattice val Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : BoundedOrder (NC X) where
  top := ⟨X.full, le_rfl⟩
  le_top a := a.le
  bot := ⟨⊥, bot_le⟩
  bot_le a := (bot_le : (⊥ : C.Cut) ≤ a.val)

end NC

/-- Minimal faithful normalized flag record on a sheet (`C14/NFlag/Defs.lean:84`). -/
structure NFlag (C : Sheet) [C.Length] [C.Complete] where
  host : C.Ob
  cut : ℝ → C.Cut
  cut_le (t : ℝ) : cut t ≤ host.full
  anti : Antitone cut
  mean : ℝ
  size : ℝ
  law : Measure ℝ

/-- Constant threshold (anchor) flag at level `t₀` on host `X`. -/
def anchorFlag {C : Sheet} [C.Length] [C.Complete] (X : C.Ob) (t₀ : ℝ) : NFlag C where
  host := X
  cut t := if t ≤ t₀ then X.full else ⊥
  cut_le t := by split_ifs <;> simp
  anti a b hab := by
    dsimp only
    by_cases hb : b ≤ t₀
    · rw [ite_eq_left hb, ite_eq_left (hab.trans hb)]
    · rw [ite_eq_right hb]; exact bot_le
  mean := t₀
  size := 0
  law := Measure.dirac t₀

/-- Abstract operations bundle for dual normalized flags (`C14/NFlag/{Basic,Action,Tensor}.lean`). -/
structure DualFlagOps (C : Sheet) [C.Tensor] [C.Length] [C.Complete] where
  act : C.Arr → NFlag C → NFlag C
  add : NFlag C → NFlag C → NFlag C
  mul : NFlag C → NFlag C → NFlag C
  rr : NFlag C → C.Ob → NFlag C
  ll : NFlag C → C.Ob → NFlag C
  displ : NFlag C → NFlag C → Measure ℝ
  d2 : NFlag C → NFlag C → ℝ
  host_act (f : C.Arr) (x : NFlag C) : (act f x).host = f.tgt
  host_rr (x : NFlag C) (Y : C.Ob) : (rr x Y).host = x.host * Y
  host_ll (x : NFlag C) (Y : C.Ob) : (ll x Y).host = Y * x.host

/-- Regular dual flag (`C14/Fee/Flags.lean:17`). -/
structure RegularF (W : Coh) [W.Metric] (A : W.C.Ob) (x : NFlag (Back W.G)) : Prop where
  host : x.host = H W A
  regular (t : ℝ) : Regular W A (x.cut t)

/-- Free dual flag (`C14/Fee/Flags.lean:25`). -/
structure FreeF (W : Coh) [W.Metric] (A : W.C.Ob) (x : NFlag (Back W.G)) : Prop where
  host : x.host = H W A
  free (t : ℝ) : Free W A (x.cut t)

/-- Every free dual flag is regular (`C14/Fee/Flags.lean:38`). -/
theorem FreeF.toRegularF {W : Coh} [W.Metric] {A : W.C.Ob} {x : NFlag (Back W.G)}
    (hx : FreeF W A x) : RegularF W A x :=
  ⟨hx.host, fun t => (hx.free t).toRegular⟩

/-! ## 3. Non-Vacuous `Enc` over `Book2Keep.Book2` (`C02/Book/Enc.lean:60`) -/

/-- Binary register encoding over non-vacuous `Book2Keep.Book2` (`perm_par := perm g * perm f`). -/
structure Enc {W : Coh} [W.Metric] (B : Book2 W) (α : Type) where
  n : ℕ
  label : α ≃ Wire n
  box : W.C.Ob
  link : W.C.Arr
  on : Arr.On link box (B.bit ^ n)
  iso : link.Iso

namespace Enc

variable {W : Coh} [W.Metric] {B : Book2 W} {α β : Type}

/-- Classical inverse of an arrow when it admits a two-sided inverse, else `f`. -/
def arrInv {C : Sheet} (f : C.Arr) : C.Arr :=
  @Classical.epsilon C.Arr ⟨f⟩ fun g =>
    Arr.On g f.tgt f.src ∧ Arr.comp g f = f.src.id ∧ Arr.comp f g = f.tgt.id

private lemma id_iso {C : Sheet} (X : C.Ob) : X.id.Iso := by
  constructor
  · apply le_antisymm _ bot_le
    intro x hx
    have hmem : x ∈ X.full := hx.1
    have hbot : X.id.run x ∈ (⊥ : C.Cut) := hx.2
    have hrun : X.id.run x = x := C.pr_self X hmem
    rw [hrun] at hbot
    exact hbot
  · apply le_antisymm
    · intro y hy
      rcases hy with ⟨x, _, rfl⟩
      exact C.pr_mem X x
    · intro x hx
      exact ⟨x, hx, C.pr_self X hx⟩

/-- Canonical encoding from an explicit word labeling (`C02/Book/Enc.lean:69`). -/
def decode (B : Book2 W) {n : ℕ} (label : α ≃ Wire n) : Enc B α where
  n := n
  label := label
  box := B.bit ^ n
  link := (B.bit ^ n).id
  on := ⟨rfl, rfl⟩
  iso := id_iso (B.bit ^ n)

/-- Encoding from a `Binary` proof (`C02/Book/Enc.lean:77`). -/
def encode (B : Book2 W) (h : Binary α) : Enc B α :=
  decode B h.labeling.choose_spec.some

/-- Product encoding on tensor product of boxes (`C02/Book/Enc.lean:97`). -/
def prod (e : Enc B α) (f : Enc B β) (hiso : (e.link * f.link).Iso) : Enc B (α × β) where
  n := e.n + f.n
  label := (e.label.prodCongr f.label).trans (Wire.zip rfl)
  box := e.box * f.box
  link := e.link * f.link
  on := by
    rw [pow_add]
    exact ⟨by rw [Tensor.src_mul, e.on.src, f.on.src],
           by rw [Tensor.tgt_mul, e.on.tgt, f.on.tgt]⟩
  iso := hiso

/-- Relabel keeping the same box (`C02/Book/Enc.lean:108`). -/
def relabel (e : Enc B α) (g : α ≃ β) : Enc B β :=
  { e with label := g.symm.trans e.label }

/-- Transport encoding along an isomorphic box (`C02/Book/Enc.lean:114`). -/
def move (e : Enc B α) {A : W.C.Ob} (j : W.C.Arr) (hj : Arr.On j A e.box)
    (hiso : (Arr.comp e.link j).Iso) : Enc B α where
  n := e.n
  label := e.label
  box := A
  link := Arr.comp e.link j
  on := e.on.comp hj
  iso := hiso

/-- Heterogeneous wire permutation induced by `Book2.perm` (`C02/Book/Enc.lean:126`). -/
def perm (B : Book2 W) {n m : ℕ} (g : Wire n ≃ Wire m) : W.C.Arr :=
  B.perm (g.trans (Equiv.cast (congrArg Wire (wire_eq g).symm)))

/-- Wire code connecting two encodings along an alphabet equivalence (`C02/Book/Arrow.lean:76`). -/
def code (e : Enc B α) (f : Enc B β) (g : α ≃ β) : Wire e.n ≃ Wire f.n :=
  e.label.symm.trans (g.trans f.label)

/-- Contravariant dual arrow action on encoded boxes (`C02/Book/Enc.lean:135`). -/
def arrow (e : Enc B α) (f : Enc B β) (g : α ≃ β) : (Back W.C).Arr :=
  arrBack (Arr.comp (arrInv f.link) (Arr.comp (perm B (e.code f g)) e.link))

end Enc

/-! ## 4. Wave D Task 1: Arrow Coherence (`C02/Book/Arrow.lean`) -/

/-- Coherence of `Book2.perm` and contravariant `Enc.arrow` over `MegaC14C15.Sheet.Back`. -/
class EncArrowCoherence : Prop where
  perm_on {W : Coh} [W.Metric] (B : Book2 W) {n m : ℕ} (g : Wire n ≃ Wire m) :
    Arr.On (Enc.perm B g) (B.bit ^ n) (B.bit ^ m)
  perm_iso {W : Coh} [W.Metric] (B : Book2 W) {n m : ℕ} (g : Wire n ≃ Wire m) :
    (Enc.perm B g).Iso
  perm_trans {W : Coh} [W.Metric] (B : Book2 W) {n m k : ℕ}
      (g : Wire n ≃ Wire m) (f : Wire m ≃ Wire k) :
    Enc.perm B (g.trans f) = Arr.comp (Enc.perm B f) (Enc.perm B g)
  perm_par {W : Coh} [W.Metric] (B : Book2 W) {n m n' m' : ℕ}
      (a : Wire (n + m) ≃ Wire (n' + m')) (g : Wire n ≃ Wire n') (f : Wire m ≃ Wire m')
      (h : ∀ x y, a (Wire.zip rfl (x, y)) = Wire.zip rfl (g x, f y)) :
    Enc.perm B a = Enc.perm B g * Enc.perm B f
  perm_swap {W : Coh} [W.Metric] (B : Book2 W) {n m : ℕ}
      (g : Wire (n + m) ≃ Wire (m + n))
      (h : ∀ x y, g (Wire.zip rfl (x, y)) = Wire.zip rfl (y, x)) :
    Enc.perm B g = (B.bit ^ n).swap (B.bit ^ m)
  arrow_on {W : Coh} [W.Metric] [BackAPI] (B : Book2 W) {α β : Type}
      (e : Enc B α) (f : Enc B β) (g : α ≃ β) :
    Arr.On (e.arrow f g) (obBack f.box) (obBack e.box)
  arrow_iso {W : Coh} [W.Metric] [BackAPI] (B : Book2 W) {α β : Type}
      (e : Enc B α) (f : Enc B β) (g : α ≃ β) :
    (e.arrow f g).Iso
  arrow_refl {W : Coh} [W.Metric] [BackAPI] (B : Book2 W) {α : Type} (e : Enc B α) :
    e.arrow e (Equiv.refl α) = (obBack e.box).id
  arrow_trans {W : Coh} [W.Metric] [BackAPI] (B : Book2 W) {α β γ : Type}
      (e : Enc B α) (f : Enc B β) (h : Enc B γ) (g : α ≃ β) (k : β ≃ γ) :
    e.arrow h (g.trans k) = Arr.comp (e.arrow f g) (f.arrow h k)
  arrow_symm {W : Coh} [W.Metric] [BackAPI] (B : Book2 W) {α β : Type}
      (e : Enc B α) (f : Enc B β) (g : α ≃ β) :
    f.arrow e g.symm = Enc.arrInv (e.arrow f g)
  arrow_prod {W : Coh} [W.Metric] [BackAPI] (B : Book2 W) {α β α' β' : Type}
      (e : Enc B α) (f : Enc B β) (e' : Enc B α') (f' : Enc B β')
      (hp : (e.link * f.link).Iso) (hp' : (e'.link * f'.link).Iso)
      (g : α ≃ α') (k : β ≃ β') :
    (e.prod f hp).arrow (e'.prod f' hp') (g.prodCongr k) = e.arrow e' g * f.arrow f' k
  arrow_prodComm {W : Coh} [W.Metric] [BackAPI] (B : Book2 W) {α β : Type}
      (e : Enc B α) (f : Enc B β)
      (hp : (e.link * f.link).Iso) (hq : (f.link * e.link).Iso) :
    (e.prod f hp).arrow (f.prod e hq) (Equiv.prodComm α β) = (obBack f.box).swap (obBack e.box)
  arrow_relabel {W : Coh} [W.Metric] [BackAPI] (B : Book2 W) {α β : Type}
      (e : Enc B α) (g : α ≃ β) :
    e.arrow (e.relabel g) g = (obBack e.box).id
  arrow_move {W : Coh} [W.Metric] [BackAPI] (B : Book2 W) {α : Type}
      (e : Enc B α) {A : W.C.Ob} (j : W.C.Arr) (hj : Arr.On j A e.box)
      (hi : (Arr.comp e.link j).Iso) :
    (e.move j hj hi).arrow e (Equiv.refl α) = arrBack j

/-! ## 5. Wave D Task 2: Rank-One Dual Flip Theory (`C02/Book/Flip.lean`) -/

/-- Interface for rank-one flag dualization `flip : X.Flag → NFlag (Back W.G)` preserving
Gaussian displacements (reversed), `d₂` distance, addition, padding, and `BookClear → FreeF`. -/
class RankOneFlipTheory : Prop where
  exists_flip {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] [BackAPI]
      (ops : DualFlagOps (Back W.G)) :
    ∃ flip : ∀ {A : W.C.Ob}, (W.η.ob A).Flag → NFlag (Back W.G),
      (∀ {A : W.C.Ob} (x : (W.η.ob A).Flag), (flip x).host = H W A) ∧
      (∀ {A : W.C.Ob}, W.r A = 1 → flip (0 : (W.η.ob A).Flag) = anchorFlag (H W A) 0) ∧
      (∀ {A : W.C.Ob}, W.r A = 1 → ∀ x y : (W.η.ob A).Flag,
        ops.displ (flip x) (flip y) = displ y x) ∧
      (∀ {A : W.C.Ob}, W.r A = 1 → ∀ x y : (W.η.ob A).Flag,
        ops.d2 (flip x) (flip y) = dist x y) ∧
      (∀ {A : W.C.Ob}, W.r A = 1 → W.Neutral A → ∀ {x : (W.η.ob A).Flag},
        Coh.BookClear W A x → FreeF W A (flip x)) ∧
      (∀ {A D : W.C.Ob}, W.r A = 1 → W.r D = 1 →
        ∀ (z : (W.η.ob (A * D)).Flag) (x : (W.η.ob A).Flag),
        (∀ t, z.atCut t = x.atCut t * (W.η.ob D).full) →
        flip z = ops.rr (flip x) (H W D))

/-! ## 6. Wave D Task 3: Encoded Reading Transport (`C02/Book/Reading.lean`) -/

/-- Complete reading transport contract over `Enc` and `DualFlagOps (Back W.G)`
(`C02/Book/Reading.lean`). -/
class EncReadingTheory : Prop where
  exists_read {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] [BackAPI]
      (ops : DualFlagOps (Back W.G)) (B : Book2 W) :
    ∃ read : ∀ {α β : Type}, Enc B α → (α → β) → NFlag (Back W.G),
      (∀ {α β : Type} (e : Enc B α) (r : α → β), (read e r).host = H W e.box) ∧
      (∀ {α β γ : Type} (e : Enc B α) (f : Enc B β) (g : α ≃ β) {r : β → γ},
        Uniform r → ops.act (Harr W (e.arrow f g)) (read f r) = read e (r ∘ g)) ∧
      (∀ {α β γ : Type} (e : Enc B α) {r : α → β}, Uniform r → ∀ g : β ≃ γ,
        read e (fun a => g (r a)) = read e r) ∧
      (∀ {α β γ : Type} (e : Enc B α) {r : α → β} {s : α → γ},
        Uniform (fun a => (r a, s a)) →
        read e (fun a => (r a, s a)) = ops.add (read e r) (read e s)) ∧
      (∀ {α β γ : Type} (e : Enc B α) (f : Enc B β) (hp : (e.link * f.link).Iso) {r : α → γ},
        Uniform r → read (e.prod f hp) (fun z => r z.1) = ops.rr (read e r) (H W f.box)) ∧
      (∀ {α β γ : Type} (e : Enc B α) (f : Enc B β) (hp : (e.link * f.link).Iso) {r : β → γ},
        Uniform r → read (e.prod f hp) (fun z => r z.2) = ops.ll (read f r) (H W e.box)) ∧
      (∀ {α β α' β' : Type} (e : Enc B α) (f : Enc B β) (hp : (e.link * f.link).Iso)
        {r : α → α'} {s : β → β'},
        Uniform r → Uniform s →
        read (e.prod f hp) (fun z => (r z.1, s z.2)) = ops.mul (read e r) (read f s)) ∧
      (∀ {α β : Type} (e : Enc B α) {r : α → β}, Uniform r → FreeF W e.box (read e r)) ∧
      (∀ {α β : Type} (e : Enc B α) {r : α → β}, Uniform r →
        (read e r).law = gaussianReal 0 (Real.log (Nat.card β)).toNNReal) ∧
      (∀ {α β : Type} (e : Enc B α) {r : α → β}, Uniform r →
        ∃ y, FreeF W e.box y ∧ y.law = (read e r).law ∧
          ops.add (read e r) y = anchorFlag (H W e.box) 0) ∧
      (∀ {α β γ : Type} (e : Enc B α) {r : α → β} {s : α → γ}, Uniform r → Uniform s →
        ops.displ (read e r) (read e s) =
          gaussianReal 0 (ops.d2 (read e r) (read e s) ^ 2).toNNReal) ∧
      (∀ {α β : Type} [AddCommGroup β] (e : Enc B α) {r s : α → β},
        Uniform r → Uniform s →
        ops.d2 (read e r) (read e s) ≤ 8 * √(info (fun a => r a - s a)))

/-! ## 7. Wave D Task 4: Full `EncAPI` Package (`C02/Book/Enc.lean:155,229`) -/

/-- Bundled `Enc.Laws` contract unifying `Register`, rank 1, arrow coherence, and reading transport. -/
structure EncLaws {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] [BackAPI]
    (ops : DualFlagOps (Back W.G)) (B : Book2 W) : Prop where
  register {α : Type} (e : Enc B α) : Register W e.box
  rank {α : Type} (e : Enc B α) : W.r e.box = 1
  arrows : EncArrowCoherence
  readings :
    ∃ read : ∀ {α β : Type}, Enc B α → (α → β) → NFlag (Back W.G),
      (∀ {α β : Type} (e : Enc B α) (r : α → β), (read e r).host = H W e.box) ∧
      (∀ {α β : Type} (e : Enc B α) {r : α → β}, Uniform r → FreeF W e.box (read e r)) ∧
      (∀ {α β : Type} (e : Enc B α) {r : α → β}, Uniform r →
        (read e r).law = gaussianReal 0 (Real.log (Nat.card β)).toNNReal) ∧
      (∀ {α β : Type} [AddCommGroup β] (e : Enc B α) {r s : α → β},
        Uniform r → Uniform s →
        ops.d2 (read e r) (read e s) ≤ 8 * √(info (fun a => r a - s a))) ∧
      (∀ {α β γ : Type} (e : Enc B α) (f : Enc B β) (g : α ≃ β) {r : β → γ},
        Uniform r → ops.act (Harr W (e.arrow f g)) (read f r) = read e (r ∘ g))

/-- Complete `EncAPI` provider class (`C02/Book/Enc.lean:229`). -/
class EncAPI : Prop where
  laws {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] [BackAPI]
      (ops : DualFlagOps (Back W.G)) (B : Book2 W) :
    EncLaws ops B

/-- Zero-gap assembly proposition deriving `EncAPI` from Tasks 1–3. -/
def GlueEncAPI : Prop :=
  ∀ [EncArrowCoherence] [RankOneFlipTheory] [EncReadingTheory], EncAPI

end Conjectures.Bsd.LowerWaveDV1

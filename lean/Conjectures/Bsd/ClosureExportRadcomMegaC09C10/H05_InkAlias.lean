import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H04_ExprCompareHull

/-!
Faithful explicit signature export for `Coh.Ink.PageCompactness`,
`Coh.WeakTrimTheory`, and `Coh.AliasTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`Hub/Ink/{Page,Language}.lean`, `Hub/Alias/Signature.lean`.
-/
noncomputable section
namespace Conjectures.Bsd.RadcomMegaC09C10.Coh
open Filter Set Topology
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomMegaC09C10

namespace Ink

variable {W V : SeedC03.Coh} {X Y Z : Type 1}

abbrev Rate := ℝ → ℕ

def Sublinear (A : W.C.Ob) (u : W.G.Cut) (b : Rate) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → (W.D A).pinCost u t t ≤ b ε + t * ε

abbrev Letter (X : Type 1) := X × SeedC03.SLaw
abbrev Host (X : Type 1) := Log.Expr (Letter X)

def letter (f : X → Y) : Letter X → Letter Y
  | (i, σ) => (f i, σ)

def renameTerm (f : X → Y) : Log.Term (Letter X) → Log.Term (Letter Y)
  | .atom i => .atom (letter f i)
  | .zero => .zero
  | .one => .one
  | .plus x y => .plus (renameTerm f x) (renameTerm f y)
  | .mul x y => .mul (renameTerm f x) (renameTerm f y)

def rename (f : X → Y) : Host X → Host Y :=
  Quotient.map (renameTerm f) (by
    intro x y h D _ _ _ g
    have hev : ∀ (t : Log.Term (Letter X)),
        (renameTerm f t).eval g = t.eval (g ∘ letter f) := by
      intro t
      induction t with
      | atom i => rfl
      | zero => rfl
      | one => rfl
      | plus a b ha hb => simp [renameTerm, Log.Term.eval, ha, hb]
      | mul a b ha hb => simp [renameTerm, Log.Term.eval, ha, hb]
    rw [hev x, hev y]
    exact h (g ∘ letter f))

inductive Label (X : Type 1)
  | top
  | bot
  | slot (i : X) (b : Rate)

def label (f : X → Y) : Label X → Label Y
  | .top => .top
  | .bot => .bot
  | .slot i b => .slot (f i) b

/-- Page of labeled cuts over anchors (`Hub/Ink/Page.lean:51`). -/
structure Page (W : SeedC03.Coh) (X : Type 1) where
  A : Anchors W (Letter X)
  law (i) : W.slope (A.val i) ∈ ({0, i.2} : Set SeedC03.SLaw)
  mark : Host X → Label X → W.G.Cut
  le (x a) : mark x a ≤ A.top x
  top (x) : mark x .top = A.top x
  bot (x) : mark x .bot = ⊥
  growth (x i b) : Sublinear (A.bun x) (mark x (.slot i b)) b

abbrev Cord (X : Type 1) := {w : Log.Wire (Letter X) // w.Valid}

def renameWire (f : X → Y) : Log.Wire (Letter X) → Log.Wire (Letter Y)
  | .id x => .id (rename f x)
  | .zero x y => .zero (rename f x) (rename f y)
  | .fst x y => .fst (rename f x) (rename f y)
  | .snd x y => .snd (rename f x) (rename f y)
  | .inl x y => .inl (rename f x) (rename f y)
  | .inr x y => .inr (rename f x) (rename f y)
  | .add a b => .add (renameWire f a) (renameWire f b)
  | .neg a => .neg (renameWire f a)
  | .comp a b => .comp (renameWire f a) (renameWire f b)
  | .mul a b => .mul (renameWire f a) (renameWire f b)
  | .swap x y => .swap (rename f x) (rename f y)

def Cord.src (c : Cord X) : Host X := c.val.src
def Cord.tgt (c : Cord X) : Host X := c.val.tgt
def Cord.hom (c : Cord X) : Log.Hom c.src c.tgt :=
  Quotient.mk _ ⟨c.val, c.property, rfl, rfl⟩

/-- Page test assertions (`Hub/Ink/Language.lean:22`). -/
inductive Test (X : Type 1)
  | gap (x : Host X) (a b : Label X) (r : ℝ)
  | sup (x : Host X) (a b c : Label X)
  | inf (x : Host X) (a b c : Label X)
  | map (w : Cord X) (a b : Label X)
  | comap (w : Cord X) (a b : Label X)
  | right (x y : Host X) (a b : Label X)
  | pressure (x : Host X) {n : ℕ} (w : Fin n → ℝ) (K : Fin n → Label X) (t r : ℝ)
  | spect (x y : Host X) (a : Label X) {n : ℕ} (K K' : Fin n → Label X) (r : ℝ)

abbrev Diagram (X : Type 1) := Set (Test X)

def Page.Holds (R : Page W X) : Test X → Prop
  | .gap x a b r =>
      (len (R.mark x a ⊔ R.mark x b) - len (R.mark x b)) = r
  | .sup x a b c => R.mark x a ⊔ R.mark x b = R.mark x c
  | .inf x a b c => R.mark x a ⊓ R.mark x b = R.mark x c
  | .map w a b => (R.A.arr w.hom).map (R.mark w.src a) = R.mark w.tgt b
  | .comap w a b => (R.A.arr w.hom).comap (R.mark w.tgt b) = R.mark w.src a
  | .right x y a b => R.mark x a * R.A.top y = R.mark (x * y) b
  | .pressure x w K t r =>
      (∀ j, 0 ≤ w j) ∧ (W.D (R.A.bun x)).P ⟨w, R.mark x ∘ K⟩ t = r
  | .spect x y a K K' r =>
      Spect.SpectBound (R.A.host x) (R.A.host y)
        (R.mark (x * y) a) (R.mark x ∘ K) (R.mark x ∘ K') r

def Page.diagram (R : Page W X) : Diagram X := {d | R.Holds d}

def Consistent (D : Diagram X) : Prop :=
  ∃ (W : SeedC03.Coh) (_ : W.Core) (R : Page W X), D ⊆ R.diagram

/-- Compactness for positive page diagrams (`Hub/Ink/Language.lean:134`). -/
class PageCompactness : Prop where
  consistent {X : Type 1} {D : Diagram X} :
    (∀ A ⊆ D, A.Finite → Consistent A) → Consistent D

end Ink

variable {W V : SeedC03.Coh} [W.Core] [V.Core]

/-- Trimming before strictification (`Hub/Alias/Signature.lean:12`). -/
structure StrongWeakTrim (F : W.Strong V) : Prop where
  ess {B} : V.Bundle B → ∃ A f, W.Bundle A ∧ Arr.On f (F.c.ob A) B ∧ f.Iso
  liftCut {A X} : W.Bundle A → V.Visible (F.c.ob A) X →
    ∃ Y, Y ≤ (W.η.ob A).full ∧ F.g.cut Y = X

/-- Existence of weak trims (`Hub/Alias/Signature.lean:19`). -/
class WeakTrimTheory : Prop where
  trim (V : SeedC03.Coh) [V.Core] :
    ∃ (W : SeedC03.Coh) (_ : W.Core) (_ : W.Dense) (_ : W.Trimmed) (F : W.Strong V),
      StrongWeakTrim F

/-- Approximate retraction witness over anchors (`Hub/Alias/Signature.lean:24`). -/
structure WeakReturn (F : W.Strong V) where
  J : Type 1
  A : Anchors W J
  covers : A.Covers
  I : Type 1
  l : Filter I
  neBot : l.NeBot
  small {K : Type 1} [Small.{0} K] {P : I → K → Prop} :
    (∀ k, ∀ᶠ i in l, P i k) → ∀ᶠ i in l, ∀ k, P i k
  h : I → V.Strong W
  spect (i) : StrongSpect (h i)
  iso : I → Log.Expr J → W.C.Arr
  isIso (x) : ∀ᶠ i in l,
    Arr.On (iso i x) ((h i).c.ob (F.c.ob (A.bun x))) (A.bun x) ∧ (iso i x).Iso
  one : ∀ᶠ i in l, iso i 1 = 1
  plus (x y) : ∀ᶠ i in l, iso i (HasPlus.plus x y) = HasPlus.plus (iso i x) (iso i y)
  mul (x y) : ∀ᶠ i in l, iso i (x * y) = iso i x * iso i y
  cut {x U} : U ≤ A.top x →
    ∀ᶠ i in l, (W.η.arr (iso i x)).map ((h i).g.cut (F.g.cut U)) = U

/-- Alias rigidity theory (`Hub/Alias/Signature.lean:46`). -/
class AliasTheory : Prop where
  trims : WeakTrimTheory → SeedC03.Coh.TrimTheory
  returns {W V : SeedC03.Coh} [W.Core] [V.Core] [W.Dense] [W.Trimmed] [V.Dense] [V.Trimmed]
      (F : W.Strong V) :
    WeakReturn F → Returns F

end Conjectures.Bsd.RadcomMegaC09C10.Coh

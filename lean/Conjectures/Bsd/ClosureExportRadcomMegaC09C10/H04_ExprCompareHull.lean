import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H03_AbelCarpet

/-!
Faithful explicit signature export for `Log.{Expr, Hom, studio}`, `Coh.Anchors`,
`Coh.Comparison`, `Coh.GenericViaTheory`, `Coh.ComparisonTheory`, and `Coh.HullTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`Hub/Expr/{Defs,Studio}.lean`, `Hub/Compare/{Defs,GenericSpec,Subcarpet}.lean`,
`Hub/Hull/{Certificate,Signature}.lean`.
-/
noncomputable section
namespace Conjectures.Bsd.RadcomMegaC09C10
open Filter Set Topology
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Log

variable {I J : Type 1}

inductive Term (I : Type 1)
  | atom (i : I)
  | zero
  | one
  | plus (x y : Term I)
  | mul (x y : Term I)

def Term.eval {α : Type 1} [Zero α] [HasPlus α] [Monoid α] (g : I → α) : Term I → α
  | .atom i => g i
  | .zero => 0
  | .one => 1
  | .plus x y => HasPlus.plus (x.eval g) (y.eval g)
  | .mul x y => x.eval g * y.eval g

def Term.eqv (I : Type 1) : Setoid (Term I) where
  r x y := ∀ {D : Type 1} [Zero D] [HasPlus D] [Monoid D] (g : I → D), x.eval g = y.eval g
  iseqv := by
    constructor
    · intros; rfl
    · intro x y h _ _ _ _ g; exact (h g).symm
    · intro x y z h k _ _ _ _ g; exact (h g).trans (k g)

def Expr (I : Type 1) := Quotient (Term.eqv I)

def Term.code (t : Term I) : Expr I := Quotient.mk _ t

namespace Expr

def eval {α : Type 1} [Zero α] [HasPlus α] [Monoid α] (g : I → α) : Expr I → α :=
  Quotient.lift (Term.eval g) (fun _ _ h => h g)

def atom (i : I) : Expr I := (Term.atom i).code

instance : Zero (Expr I) := ⟨Term.zero.code⟩
instance : One (Expr I) := ⟨Term.one.code⟩
instance : HasPlus (Expr I) :=
  ⟨Quotient.map₂ Term.plus (by
    intro x y h z w k _ _ _ _ g
    simp [Term.eval, h g, k g])⟩
instance : Mul (Expr I) :=
  ⟨Quotient.map₂ Term.mul (by
    intro x y h z w k _ _ _ _ g
    simp [Term.eval, h g, k g])⟩

instance : Monoid (Expr I) where
  one_mul x := by
    induction x using Quotient.inductionOn with
    | _ x => exact Quotient.sound (fun g => by simp [Term.eval])
  mul_one x := by
    induction x using Quotient.inductionOn with
    | _ x => exact Quotient.sound (fun g => by simp [Term.eval])
  mul_assoc x y z := by
    induction x, y, z using Quotient.inductionOn₃ with
    | _ x y z => exact Quotient.sound (fun g => by simp [Term.eval, mul_assoc])

end Expr

inductive Wire (I : Type 1)
  | id (x : Expr I)
  | zero (x y : Expr I)
  | fst (x y : Expr I)
  | snd (x y : Expr I)
  | inl (x y : Expr I)
  | inr (x y : Expr I)
  | add (f g : Wire I)
  | neg (f : Wire I)
  | comp (g f : Wire I)
  | mul (f g : Wire I)
  | swap (x y : Expr I)

namespace Wire

def src : Wire I → Expr I
  | .id x => x
  | .zero x _ => x
  | .fst x y => HasPlus.plus x y
  | .snd x y => HasPlus.plus x y
  | .inl x _ => x
  | .inr _ y => y
  | .add f _ => f.src
  | .neg f => f.src
  | .comp _ g => g.src
  | .mul f g => f.src * g.src
  | .swap x y => x * y

def tgt : Wire I → Expr I
  | .id x => x
  | .zero _ y => y
  | .fst x _ => x
  | .snd _ y => y
  | .inl x y => HasPlus.plus x y
  | .inr x y => HasPlus.plus x y
  | .add f _ => f.tgt
  | .neg f => f.tgt
  | .comp f _ => f.tgt
  | .mul f g => f.tgt * g.tgt
  | .swap x y => y * x

def Valid : Wire I → Prop
  | .add f g => f.Valid ∧ g.Valid ∧ f.src = g.src ∧ f.tgt = g.tgt
  | .neg f => f.Valid
  | .comp f g => f.Valid ∧ g.Valid ∧ g.tgt = f.src
  | .mul f g => f.Valid ∧ g.Valid
  | .id _ | .zero .. | .fst .. | .snd .. | .inl .. | .inr .. | .swap .. => True

def eval {C : Sheet} [C.Tensor] (a : I → C.Ob) : Wire I → C.Arr
  | .id x => (x.eval a).id
  | .zero x y => (x.eval a).zero (y.eval a)
  | .fst x y => (x.eval a).fst (y.eval a)
  | .snd x y => (x.eval a).snd (y.eval a)
  | .inl x y => (x.eval a).inl (y.eval a)
  | .inr x y => (x.eval a).inr (y.eval a)
  | .add f g => f.eval a + g.eval a
  | .neg f => -f.eval a
  | .comp f g => Arr.comp (f.eval a) (g.eval a)
  | .mul f g => f.eval a * g.eval a
  | .swap x y => (x.eval a).swap (y.eval a)

structure On (w : Wire I) (x y : Expr I) : Prop where
  valid : w.Valid
  src : w.src = x
  tgt : w.tgt = y

def eqv (x y : Expr I) : Setoid {w : Wire I // w.On x y} where
  r f g := ∀ {D : Sheet} [D.Tensor] (a : I → D.Ob), f.val.eval a = g.val.eval a
  iseqv := by
    constructor
    · intros; rfl
    · intro _ _ h _ _ a; exact (h a).symm
    · intro _ _ _ h k _ _ a; exact (h a).trans (k a)

end Wire

def Hom (x y : Expr I) := Quotient (Wire.eqv x y)

def Hom.eval {x y : Expr I} {C : Sheet} [C.Tensor] (a : I → C.Ob) (f : Hom x y) : C.Arr :=
  (Quotient.out f).val.eval a

end Log

namespace Coh

variable {I : Type 1} {W V : SeedC03.Coh}

/-- Interpretation of letters as bundles (`Hub/Compare/Defs.lean:13`). -/
structure Anchors (W : SeedC03.Coh) (I : Type 1) where
  val : I → W.C.Ob
  ok (i) : W.Bundle (val i)

namespace Anchors
variable (A : Anchors W I) {x y : Log.Expr I}

abbrev bun (x : Log.Expr I) : W.C.Ob := x.eval A.val
abbrev host (x : Log.Expr I) : W.G.Ob := W.η.ob (A.bun x)
abbrev top (x : Log.Expr I) : W.G.Cut := (A.host x).full
abbrev arr (f : Log.Hom x y) : W.G.Arr := W.η.arr (f.eval A.val)

def Covers : Prop :=
  ∀ ⦃X⦄, W.Bundle X → ∃ x f, Arr.On f (A.bun x) X ∧ f.Iso

end Anchors

/-- Comparison on cuts (`Hub/Compare/Defs.lean:29`). -/
structure Comparison (A : Anchors W I) (B : Anchors V I) where
  cut : Log.Expr I → W.G.Cut → V.G.Cut
  le {x U} : U ≤ A.top x → cut x U ≤ B.top x
  top (x) : cut x (A.top x) = B.top x
  bot (x) : cut x ⊥ = ⊥
  inf {x U₁ U₂} : U₁ ≤ A.top x → U₂ ≤ A.top x →
    cut x (U₁ ⊓ U₂) = cut x U₁ ⊓ cut x U₂
  sup {x U₁ U₂} : U₁ ≤ A.top x → U₂ ≤ A.top x →
    cut x (U₁ ⊔ U₂) = cut x U₁ ⊔ cut x U₂
  map {x y} (f : Log.Hom x y) {U} : U ≤ A.top x →
    cut y ((A.arr f).map U) = (B.arr f).map (cut x U)
  comap {x y} (f : Log.Hom x y) {U} : U ≤ A.top y →
    cut x ((A.arr f).comap U) = (B.arr f).comap (cut y U)
  right {x U} (y) : U ≤ A.top x →
    cut (x * y) (U * A.top y) = cut x U * B.top y
  len_cut {x U} : U ≤ A.top x → len (cut x U) = len U
  reg {x U} : W.Reg (A.bun x) U → V.Reg (B.bun x) (cut x U)
  deg {x U} : W.Reg (A.bun x) U →
    V.deg (B.bun x) (cut x U) = W.deg (A.bun x) U

/-- Witness that a coherent map extends a comparison (`Hub/Compare/Defs.lean:51`). -/
structure Comparison.Via [W.Strict] [V.Strict] {A : Anchors W I} {B : Anchors V I}
    (P : Comparison A B) (F : W.Map V) where
  iso : Log.Expr I → V.C.Arr
  on (x) : Arr.On (iso x) (F.c.ob (A.bun x)) (B.bun x)
  isIso (x) : (iso x).Iso
  one : iso 1 = 1
  plus (x y) : iso (HasPlus.plus x y) = HasPlus.plus (iso x) (iso y)
  mul (x y) : iso (x * y) = iso x * iso y
  cut {x U} : U ≤ A.top x →
    (V.η.arr (iso x)).map (F.g.cut U) = P.cut x U

/-- Pressure preservation on anchors (`Hub/Compare/Defs.lean:62`). -/
def Comparison.Deep {A : Anchors W I} {B : Anchors V I} (P : Comparison A B) : Prop :=
  ∀ x {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ),
    p.Nonneg → (∀ i, p.tgt i ≤ A.top x) →
    (V.D (B.bun x)).P (p.map (P.cut x)) t = (W.D (A.bun x)).P p t

/-- Comparison extension theory (`Hub/Compare/Defs.lean:71`). -/
class ComparisonTheory : Prop where
  extend {I : Type 1} {W V : SeedC03.Coh} [W.Strict] [W.Metric] [W.Trimmed] [W.G.FreeShape]
      [V.Strict] [V.Metric]
      {A : Anchors W I} {B : Anchors V I}
      (P : Comparison A B) :
    A.Covers → ∃ F : W.Map V, Nonempty (P.Via F)
  strong {I : Type 1} {W V : SeedC03.Coh} [W.Strict] [W.Metric] [W.Trimmed] [W.G.FreeShape]
      [V.Strict] [V.Metric]
      {A : Anchors W I} {B : Anchors V I}
      (P : Comparison A B) :
    A.Covers → P.Deep → ∃ F : W.Strong V, Nonempty (P.Via F.toMap)

/-- Generic comparison witness (`Hub/Compare/GenericSpec.lean:16`). -/
structure Comparison.GenericVia {A : Anchors W I} {B : Anchors V I}
    (P : Comparison A B) (g : W.G.Map V.G) [g.PP] where
  iso : Log.Expr I → V.G.Arr
  on (x) : Arr.On (iso x) (g.ob (A.host x)) (B.host x)
  isIso (x) : (iso x).Iso
  one : iso 1 = 1
  plus (x y) : iso (HasPlus.plus x y) = HasPlus.plus (iso x) (iso y)
  mul (x y) : iso (x * y) = iso x * iso y
  cut {x U} : U ≤ A.top x → (iso x).map (g.cut U) = P.cut x U

/-- Generic part of ComparisonTheory (`Hub/Compare/GenericSpec.lean:26`). -/
class GenericViaTheory : Prop where
  generic {I : Type 1} {W V : SeedC03.Coh} [W.Strict] [W.Metric] [W.Trimmed] [W.G.FreeShape]
      [V.Strict] [V.Metric]
      {A : Anchors W I} {B : Anchors V I}
      (P : Comparison A B) :
    A.Covers →
    ∃ (g : W.G.Map V.G) (_ : g.Total) (_ : g.PP) (_ : g.Sym) (_ : g.Strict),
      (∀ X, (g.ob X).rk = X.rk) ∧ Nonempty (P.GenericVia g)

/-- Sublattices stable under wire images, right cylinders, and limits (`Hub/Compare/Subcarpet.lean:13`). -/
structure Anchors.Sublattices (A : Anchors W I) (M : Log.Expr I → Set W.G.Cut) : Prop where
  le {x u} : u ∈ M x → u ≤ A.top x
  top (x) : A.top x ∈ M x
  bot (x) : ⊥ ∈ M x
  sup {x u v} : u ∈ M x → v ∈ M x → u ⊔ v ∈ M x
  inf {x u v} : u ∈ M x → v ∈ M x → u ⊓ v ∈ M x
  map {x y u} (f : Log.Hom x y) : u ∈ M x → (A.arr f).map u ∈ M y
  right {x u} : u ∈ M x → ∀ y, u * A.top y ∈ M (x * y)
  closed (x) : IsClosed (M x)

def Anchors.DenseIn (A : Anchors W I) (M : Log.Expr I → Set W.G.Cut) : Prop :=
  ∀ x, M x ⊆ closure {u | u ∈ M x ∧ W.Reg (A.bun x) u}

/-- Cut certificate for graph of an arrow (`Hub/Hull/Certificate.lean:19`). -/
structure Display (W : SeedC03.Coh) (A B : W.C.Ob) (X Y g : W.G.Cut) : Prop where
  ker_reg : W.Reg A X
  im_reg : W.Reg B Y
  reg : W.Reg (Ob.plus A B) g
  total : ((W.η.ob A).fst (W.η.ob B)).map g = (W.η.ob A).full
  single : ((W.η.ob A).inr (W.η.ob B)).comap g = ⊥
  ker : ((W.η.ob A).inl (W.η.ob B)).comap g = X
  im : ((W.η.ob A).snd (W.η.ob B)).map g = Y
  deg : W.deg (Ob.plus A B) g = W.d A
  exact_deg : W.deg A X + W.deg B Y = W.d A

/-- Closure under regular intervals (`Hub/Hull/Certificate.lean:77`). -/
structure Anchors.Framed (C : Anchors W I) (M : Log.Expr I → Set W.G.Cut) : Prop where
  left {x X} : X ∈ M x → W.Reg (C.bun x) X →
    ∃ y, ∃ g ∈ M (HasPlus.plus y x), Display W (C.bun y) (C.bun x) ⊥ X g
  right {x X} : X ∈ M x → W.Reg (C.bun x) X →
    ∃ y, ∃ g ∈ M (HasPlus.plus x y), Display W (C.bun x) (C.bun y) X (C.top y) g

/-- Surjectivity onto sublattices (`Hub/Hull/Certificate.lean:174`). -/
structure Comparison.Onto {C : Anchors W I} {D : Anchors V I}
    (P : Comparison C D) (M : Log.Expr I → Set V.G.Cut) : Prop where
  mem {x X} : X ≤ C.top x → P.cut x X ∈ M x
  surj {x Y} : Y ∈ M x → ∃ X, X ≤ C.top x ∧ P.cut x X = Y
  reg {x X} : X ≤ C.top x → V.Reg (D.bun x) (P.cut x X) → W.Reg (C.bun x) X

/-- Hull input data (`Hub/Hull/Signature.lean:9`). -/
structure Anchors.Hull {I : Type 1} {V : SeedC03.Coh} (A : Anchors V I)
    (M : Log.Expr I → Set V.G.Cut) : Prop extends A.Sublattices M where
  dense : A.DenseIn M
  framed : A.Framed M
  opt (x) {n : ℕ} (p : Pens (Fin n) V.G.Cut) (t : ℝ) :
    p.Nonneg → (∀ i, p.tgt i ∈ M x) →
      ∃ X ∈ M x, (V.D (A.bun x)).POpt p t X

/-- Hull existence theory (`Hub/Hull/Signature.lean:17`). -/
class HullTheory : Prop where
  hull {I : Type 1} {V : SeedC03.Coh} [V.Core] {A : Anchors V I} {M} : A.Hull M →
    ∃ (W : SeedC03.Coh) (_ : W.Core) (_ : W.Dense) (_ : W.Trimmed) (B : Anchors W I)
      (P : Comparison B A), B.Covers ∧ P.Onto M ∧ P.Deep

end Coh
end Conjectures.Bsd.RadcomMegaC09C10

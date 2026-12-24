import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomIsosat

/-!
Shared foundational signatures for `ClosureExportRadcomMegaC09C10` (`meets`, `Deg.cap`,
`obCross`, `Coh.cyl`, `Sheet.Map.{Spans, FlatImage, ExtendsAlong, ExtendsSymAlong,
GeneratorIso}`, `Positive.PositiveLemma`, `Coh.{SpectBound, Pin, Fix, near, Weight,
SaturationCard, Strong.SpectAt, Strong.Spect, Return, Returns, MonsterAt, Monster,
SatTheory}`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/
noncomputable section
universe u v w
namespace Conjectures.Bsd.RadcomMegaC09C10
open Filter Set Topology Cardinal
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-- Anchored infimum (`Cat/Meets.lean:18`). -/
def meets {α : Type*} {ι : Sort*} [InfSet α] (x : α) (f : ι → α) : α :=
  sInf (Set.insert x (Set.range f))

/-- Sum of two cylinders on a tensor sheet (`Cat/Cyl/Defs.lean:10`). -/
def obCross {C : Sheet} [C.Tensor] [C.Rectangle] (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  U * Y.full ⊔ X.full * V

/-- Capacity: unpenalized pressure with upper constraint (`Pressure/CapDefs.lean:12`). -/
def degCap {L : Type*} [LE L] [Len L] (D : Deg L ℝ) (x : L) (t : ℝ) : ℝ :=
  (D.restrict (· ≤ x)).H (-t)

/-- Coherent capacity (`Pressure/CapDefs.lean:15`). -/
abbrev cohCap (W : SeedC03.Coh) (A : W.C.Ob) : W.G.Cut → ℝ → ℝ :=
  degCap (W.D A)

/-- Sum of two cylinders on generic fibres (`C03/Cyl/Defs.lean:11`). -/
abbrev cohCyl (W : SeedC03.Coh) (A B : W.C.Ob) : W.G.Cut → W.G.Cut → W.G.Cut :=
  obCross (W.η.ob A) (W.η.ob B)

/-- Product over a `Finset` in a monoid, ordered via `toList` (`Cat/Tensor/Ten.lean:22`). -/
def finTen {ι A : Type*} [Monoid A] (s : Finset ι) (f : ι → A) : A :=
  (s.toList.map f).prod

namespace Positive

/-- Atom grammar for positive diagrams (`Hub/Positive/Signature.lean:11`). -/
structure Language where
  Atom : Type u → Type u
  map {X Y : Type u} : (X → Y) → Atom X → Atom Y
  map_id {X : Type u} (a : Atom X) : map id a = a
  map_comp {X Y Z : Type u} (g : Y → Z) (f : X → Y) (a : Atom X) :
    map (g ∘ f) a = map g (map f a)
  finitary {X : Type u} (a : Atom X) :
    ∃ s : Set X, s.Finite ∧
      ∀ {Y : Type u} (f g : X → Y), Set.EqOn f g s → map f a = map g a

abbrev Language.Diagram (L : Language.{u}) (X : Type u) := Set (L.Atom X)

/-- Contravariant, compact consistency (`Hub/Positive/Signature.lean:25`). -/
structure Theory (L : Language.{u}) where
  Consistent {X : Type u} : L.Diagram X → Prop
  maps {X Y : Type u} (f : X → Y) {D : L.Diagram X} {E : L.Diagram Y} :
    Set.MapsTo (L.map f) D E → Consistent E → Consistent D
  compact {X : Type u} {D : L.Diagram X} :
    (∀ A ⊆ D, A.Finite → Consistent A) → Consistent D

/-- Positive saturation (`Hub/Positive/Signature.lean:36`). -/
structure Theory.Saturated {L : Language.{u}} (T : Theory L) {X : Type u}
    (D : L.Diagram X) (μ : Cardinal.{u}) : Prop where
  consistent : T.Consistent D
  infinite : Cardinal.aleph0 ≤ Cardinal.mk X
  big : μ ≤ Cardinal.mk X
  power : Cardinal.mk X ^ μ ≤ Cardinal.mk X
  realize {Y : Type u} (R : L.Diagram Y) (p : Set Y) (g : Y → X) :
    Cardinal.mk Y ≤ Cardinal.mk X → Cardinal.mk p ≤ μ →
    (∃ (Z : Type u) (E : L.Diagram Z) (f : X → Z) (h : Y → Z),
      T.Consistent E ∧ Set.MapsTo (L.map f) D E ∧ Set.MapsTo (L.map h) R E ∧
        Set.EqOn h (f ∘ g) p) →
    ∃ h : Y → X, Set.MapsTo (L.map h) R D ∧ Set.EqOn h g p

/-- Existence of positively saturated diagrams (`Hub/Positive/Signature.lean:48`). -/
class PositiveLemma : Prop where
  exists_sat {L : Language.{u}} (T : Theory L)
    {X : Type u} [Nonempty X] {D : L.Diagram X} (hd : T.Consistent D) (μ : Cardinal.{u}) :
    ∃ (Y : Type u) (E : L.Diagram Y) (f : X ↪ Y),
      T.Saturated E μ ∧ Set.MapsTo (L.map f) D E

end Positive

namespace SheetMap

variable {C D E : Sheet}

/-- Every target object is a subquotient of some `j.ob X` (`Cat/Abel/Defs.lean:11`). -/
class Spans (j : C.Map D) : Prop where
  presents (A : D.Ob) : ∃ X, j.Dom X ∧ ∃ P i p,
    Arr.On i P (j.ob X) ∧ i.Mono ∧ Arr.On p P A ∧ p.Epi

/-- All images and their subobjects are flat (`Cat/Abel/Defs.lean:20`). -/
class FlatImage [D.Tensor] (j : C.Map D) : Prop where
  flat_sub {X : C.Ob} {P : D.Ob} {i : D.Arr} :
    j.Dom X → Arr.On i P (j.ob X) → i.Mono → P.Flat

/-- Literal extension along `j` (`Cat/Abel/Defs.lean:30`). -/
structure ExtendsAlong (H : D.Map E) (j : C.Map D) (F : C.Map E)
    [H.PP] [j.PP] [F.PP] : Prop where
  dom {X} : j.Dom X → F.Dom X
  ob (X) : j.Dom X → H.ob (j.ob X) = F.ob X
  arr (f : C.Arr) : j.Dom f.src → j.Dom f.tgt → H.arr (j.arr f) = F.arr f
  cut (X) : j.Dom X → ∀ U, U ≤ X.full → H.cut (j.cut U) = F.cut U

/-- Tensor compatibility for an extension (`Cat/Abel/Defs.lean:39`). -/
structure ExtendsSymAlong [C.Tensor] [D.Tensor] [E.Tensor]
    (H : D.Map E) (j : C.Map D) (F : C.Map E) [H.Sym] [j.Sym] [F.Sym] : Prop where
  unit : Arr.comp H.unit (H.arr j.unit) = F.unit
  split (X Y) : j.Dom X → j.Dom Y →
    Arr.comp (H.split (j.ob X) (j.ob Y)) (H.arr (j.split X Y)) = F.split X Y

/-- Natural isomorphism data on generators (`Cat/Abel/Defs.lean:48`). -/
structure GeneratorIso (j : C.Map D) (H K : D.Map E) [H.PP] [K.PP]
    (a : C.Ob → E.Arr) : Prop where
  on (X) : j.Dom X → Arr.On (a X) (H.ob (j.ob X)) (K.ob (j.ob X))
  iso (X) : j.Dom X → (a X).Iso
  natural (f : C.Arr) : j.Dom f.src → j.Dom f.tgt →
    Arr.comp (K.arr (j.arr f)) (a f.src) = Arr.comp (a f.tgt) (H.arr (j.arr f))
  cuts (X) : j.Dom X → ∀ U, U ≤ (j.ob X).full →
    (a X).map (H.cut U) = K.cut U

end SheetMap

namespace Spect

/-- Cut used in spectator tests (`Hub/Spect/Defs.lean:16`). -/
def spectCut {C : Sheet} [C.Tensor] [C.Rectangle] {n : ℕ}
    (T P : C.Ob) (D : C.Cut) (K : Fin n → C.Cut) (X : C.Ob) (M : C.Cut) (Z : Fin n → C.Cut) :
    C.Cut :=
  Finset.univ.fold (· ⊓ ·) (D * X.full ⊓ T.full * M) fun j =>
    obCross T (P * X) (K j) (Z j)

/-- Compare ranks with two choices of masks (`Hub/Spect/Defs.lean:22`). -/
structure SpectBound {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] {n : ℕ}
    (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut) (r : ℝ) : Prop where
  d_le : D ≤ (T * P).full
  k_le (j) : K j ≤ T.full
  k'_le (j) : K' j ≤ T.full
  bound (X : C.Ob) (M : C.Cut) (Z : Fin n → C.Cut)
      (hM : M ≤ (P * X).full) (hZ : ∀ j, Z j ≤ (P * X).full) :
    |len (spectCut T P D K X M Z) - len (spectCut T P D K' X M Z)| ≤ r * X.rk

end Spect

namespace Coh

/-- Parameters for the near-identity filter (`Hub/Sat/Defs.lean:10`). -/
inductive Pin (W : SeedC03.Coh)
  | g_ob (x : W.G.Ob)
  | g_arr (x : W.G.Arr)
  | g_cut (x : W.G.Cut)
  | c_ob (x : W.C.Ob)
  | c_arr (x : W.C.Arr)
  | c_cut (x : W.C.Cut)

def Fix (W : SeedC03.Coh) [W.Strict] (F : W.Strong W) : Pin W → Prop
  | .g_ob x => F.g.ob x = x
  | .g_arr x => F.g.arr x = x
  | .g_cut x => F.g.cut x = x
  | .c_ob x => F.c.ob x = x
  | .c_arr x => F.c.arr x = x
  | .c_cut x => F.c.cut x = x

/-- Near-identity filter on strong self-maps (`Hub/Sat/Defs.lean:31`). -/
def near (W : SeedC03.Coh) [W.Strict] : Filter (W.Strong W) where
  sets := {s | ∃ P : Set (Pin W), Small.{0} P ∧ ∀ F, (∀ p ∈ P, Fix W F p) → F ∈ s}
  univ_sets := ⟨∅, inferInstance, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro X Y ⟨P, h, H⟩ hXY
    exact ⟨P, h, fun F hF => hXY (H F hF)⟩
  inter_sets := by
    rintro X Y ⟨P, h, H⟩ ⟨Q, k, K⟩
    exact ⟨P ∪ Q, inferInstance, fun F hF =>
      ⟨H F (fun p hp => hF p (Or.inl hp)), K F (fun p hp => hF p (Or.inr hp))⟩⟩

/-- Weight bound on a coherent system (`Hub/Sat/Defs.lean:77`). -/
structure Weight (V : SeedC03.Coh) (k : Cardinal.{1}) : Prop where
  bundle : ∃ s : Set V.C.Ob, Cardinal.mk s ≤ k ∧ (∀ A ∈ s, V.Bundle A) ∧
    ∀ A, V.Bundle A → ∃ B ∈ s, ∃ f : V.C.Arr, Arr.On f A B ∧ f.Iso
  cut (A : V.C.Ob) : V.Bundle A → Cardinal.mk (Set.Iic (V.η.ob A).full) ≤ k

/-- Cardinal saturation bound (`Hub/Sat/Defs.lean:83`). -/
structure SaturationCard (k : Cardinal.{1}) : Prop where
  infinite : Cardinal.aleph0 ≤ k
  big (I : Type) : Cardinal.lift.{1} (Cardinal.mk I) ≤ k
  pow (I : Type) : k ^ (Cardinal.lift.{1} (Cardinal.mk I)) ≤ k

/-- Spectator preservation at a pair of generic objects (`Hub/Sat/Defs.lean:91`). -/
def StrongSpectAt {W V : SeedC03.Coh} [W.Strict] [V.Strict] (F : W.Strong V)
    (T P : W.G.Ob) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃D : W.G.Cut⦄ ⦃K K' : Fin n → W.G.Cut⦄ ⦃r : ℝ⦄,
    Spect.SpectBound T P D K K' r →
    Spect.SpectBound (F.g.ob T) (F.g.ob P) (F.g.cut D) (F.g.cut ∘ K) (F.g.cut ∘ K') r

/-- Spectator preservation on bundles (`Hub/Sat/Defs.lean:97`). -/
def StrongSpect {W V : SeedC03.Coh} [W.Strict] [V.Strict] (F : W.Strong V) : Prop :=
  ∀ ⦃T P : W.C.Ob⦄, W.Bundle T → W.Bundle P → StrongSpectAt F (W.η.ob T) (W.η.ob P)

/-- Return through a trim `D` (`Hub/Sat/Defs.lean:103`). -/
structure Return {W V : SeedC03.Coh} [W.Core] [V.Core] (F : W.Strong V)
    (D : SeedC03.Coh) [D.Core] [D.Dense] [D.Trimmed] where
  up : W.Strong D
  via : D.Strong V
  trim : via.Trim
  out : via.CompEq up F
  back : D.Strong W
  spect : StrongSpect back
  roundtrip : W.Strong W
  roundtrip_eq : back.CompEq up roundtrip

/-- Existence of returns fixing any small parameter set (`Hub/Sat/Defs.lean:116`). -/
def Returns {W V : SeedC03.Coh} [W.Core] [V.Core] (F : W.Strong V) : Prop :=
  ∀ ⦃P : W.Strong W → Prop⦄, (∀ᶠ g in near W, P g) →
    ∃ (D : SeedC03.Coh) (_ : D.Core) (_ : D.Dense) (_ : D.Trimmed) (r : Return F D),
      P r.roundtrip

/-- Monster property at cardinal `k` (`Hub/Sat/Defs.lean:121`). -/
structure MonsterAt (W : SeedC03.Coh) [W.Core] (k : Cardinal.{1}) : Prop
    extends SaturationCard k where
  weight : Weight W k
  returns {V : SeedC03.Coh} [V.Core] (F : W.Strong V) :
    StrongSpect F → Weight V k → Returns F

/-- Monster saturated coherent system (`Hub/Sat/Defs.lean:126`). -/
class Monster (W : SeedC03.Coh) [W.Core] : Prop where
  some : ∃ k : Cardinal.{1}, MonsterAt W k

/-- Saturation existence theory (`Hub/Sat/Defs.lean:130`). -/
class SatTheory : Prop where
  exists_sat (W : SeedC03.Coh) [W.Core] [W.Dense] [W.Trimmed] :
    ∃ (V : SeedC03.Coh) (_ : V.Core) (_ : V.Dense) (_ : V.Trimmed) (_ : Monster V),
      Nonempty (W.Strong V)

end Coh
end Conjectures.Bsd.RadcomMegaC09C10

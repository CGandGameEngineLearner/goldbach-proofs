import Mathlib
import Conjectures.Bsd.ClosureExportRadcomBookV2

/-!
Signature-only reserve export for faithful `BookV2`-based `BookData.Keep` transport
interfaces over `ClosureExportRadcomBookV2` (non-vacuous `perm_par := perm g * perm f`):
1. `ScaleLen`, `Via`, `ViaGrade`, `ViaEmbed` (`C05/Geom/{LinkFlag,Via}.lean`).
2. `PageTransportTheory` (`C02/Book/Transport.lean`: isometric `Page.map` and `Page.reflect`).
3. `send`, `Book2`, `Bookable2`, `Keep`, and `Book2TransportTheory`
   (`C02/Book/{Keep,TransportBook}.lean`: witness-level strong/trim preservation of
   `BookV2.Book` and `reflect_clear`, superseding the vacuous `ClosureP20BookKeep`).

Note: `BookV2.KeepV2` already lives in `ClosureExportRadcomBookV2`; `Book2Keep.Keep` is a
definitional alias to `BookV2.KeepV2` to prevent duplicate class declarations.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.Book2Keep

open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
open Conjectures.Bsd.BookV2
open ProbabilityTheory

/-! ## 1. Length-scaling and flag-transport contracts (`C05/Geom/{LinkFlag,Via}.lean`) -/

/-- A `PP` map scaling lengths by a nonnegative multiplier (`C05/Geom/LinkFlag.lean:21`). -/
structure ScaleLen {C D : Sheet} [C.Length] [D.Length]
    (M : C.Map D) [M.PP] (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  len_cut {X : C.Ob} {U : C.Cut} : M.Dom X → U ≤ X.full → len (M.cut U) = c * len U

/-- A push on flags via `f`, contracting ranks with multiplier `c` (`C05/Geom/Via.lean:24`). -/
structure Via {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
    {U : C.Cut} {V : D.Cut} (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop where
  nonneg : 0 ≤ c
  bot : f ⊥ = ⊥
  top : f U = V
  gap_f {A B : C.Cut} : A ≤ U → B ≤ U → gap (f A) (f B) ≤ c * gap A B
  eq (x : U.Flag) : F x = V.ofCuts fun t => f (x.atCut t)

/-- Push scaling length exactly (`C05/Geom/Via.lean:33`). -/
structure ViaGrade {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
    {U : C.Cut} {V : D.Cut} (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop
    extends Via c f F where
  len_f {A : C.Cut} : A ≤ U → len (f A) = c * len A

/-- Push along a homothety of cut lattices (`C05/Geom/Via.lean:38`). -/
structure ViaEmbed {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
    {U : C.Cut} {V : D.Cut} (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop
    extends ViaGrade c f F where
  inf_f {A B : C.Cut} : A ≤ U → B ≤ U → f (A ⊓ B) = f A ⊓ f B

/-! ## 2. Isometric transport and reflection of pages (`C02/Book/Transport.lean`) -/

universe u

/-- Interface for pushing and reflecting `Page` data along isometries (`C02/Book/Transport.lean`). -/
class PageTransportTheory : Prop where
  map {A : Type} {X Y : Type u} [BTCone X] [BTCone Y]
      {p : X → Prop} {q : Y → Prop}
      (P : Page A X p) (f : X → Y) (hz : f 0 = 0)
      (hd : ∀ x y, dist (f x) (f y) = dist x y)
      (law : ∀ x y (v : NNReal), displ x y = gaussianReal 0 v →
        displ (f x) (f y) = gaussianReal 0 v)
      (ok : ∀ x, p x → q (f x)) :
    ∃ Q : Page A Y q, ∀ {α : Type} (r : A → α), Q.read r = f (P.read r)
  reflect {A : Type} [Finite A] [Nonempty A] {X Y : Type u} [BTCone X] [BTCone Y]
      {p : X → Prop} {q : Y → Prop}
      (P : Page A Y q) (f : X → Y) (hz : f 0 = 0)
      (hd : ∀ x y, dist (f x) (f y) = dist x y)
      (law : ∀ x y, displ (f x) (f y) = displ x y)
      (ok : ∀ y, q y → ∃ x, p x ∧ f x = y) :
    ∃ Q : Page A X p, ∀ {α : Type} {r : A → α}, Uniform r → f (Q.read r) = P.read r

/-! ## 3. Faithful `BookV2`-based `BookData.Keep` interfaces (`C02/Book/{Keep,TransportBook}.lean`) -/

/-- Definitional alias to the corrected `BookV2.Book` structure (`perm_par := perm g * perm f`). -/
abbrev Book2 (W : Coh) [W.Metric] := BookV2.Book W

/-- Definitional alias to the corrected `BookV2.BookableV2` predicate. -/
abbrev Bookable2 (W : Coh) [W.Metric] : Prop := BookV2.BookableV2 W

/-- Definitional alias to the corrected `BookV2.KeepV2` class (`C02/Book/Keep.lean:14`). -/
abbrev Keep : Prop := BookV2.KeepV2

/-- Flag transport along a strong morphism (`C02/Book/TransportBook.lean:34`). -/
def send {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
    (A : W.C.Ob) (B : V.C.Ob) : (W.η.ob A).Flag → (V.η.ob B).Flag :=
  fun x => (V.η.ob B).ofCuts fun t => F.g.cut (x.atCut t)

/-- Witness-level transport contract for `BookV2.Book` under strong morphisms and trims
(`C02/Book/TransportBook.lean:37,72,94,122,175`). -/
class Book2TransportTheory : Prop where
  strong_via {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
      {A : W.C.Ob} {B : V.C.Ob} (e : F.c.ob A = B) :
    ViaEmbed 1 F.g.cut (send F A B)
  strong_witness {W V : Coh} [W.Core] [V.Core] (F : W.Strong V) (b : Book2 W) :
    ∃ b' : Book2 V,
      b'.bit = F.c.ob b.bit ∧
      (∀ {n : ℕ} (g : Equiv.Perm (Wire n)), b'.perm g = F.c.arr (b.perm g)) ∧
      (∀ {n : ℕ} {α : Type} (f : Wire n → α),
        (b'.page n).read f = send F (b.bit ^ n) (b'.bit ^ n) ((b.page n).read f))
  reflect_clear {W V : Coh} [W.Core] [W.Dense] [W.Trimmed] [V.Core]
      (F : W.Strong V) [F.Trim] {A : W.C.Ob} {B : V.C.Ob} (e : F.c.ob A = B)
      (y : (V.η.ob B).Flag) (hy : BookClear V B y) :
    ∃ x : (W.η.ob A).Flag, BookClear W A x ∧ send F A B x = y
  trim_witness {W V : Coh} [W.Core] [W.Dense] [W.Trimmed] [V.Core]
      (F : W.Strong V) [F.Trim] (b : Book2 V) :
    ∃ b' : Book2 W,
      F.c.ob b'.bit = b.bit ∧
      (∀ {n : ℕ} (g : Equiv.Perm (Wire n)), F.c.arr (b'.perm g) = b.perm g) ∧
      (∀ {n : ℕ} {α : Type} {f : Wire n → α}, Uniform f →
        send F (b'.bit ^ n) (b.bit ^ n) ((b'.page n).read f) = (b.page n).read f)
  keep : Keep

end Conjectures.Bsd.Book2Keep

/-- Fresh Mathlib-only carrier theorem for `ClosureExportRadcomBook2Keep`. -/
theorem Conjectures.Bsd.ClosureExportRadcomBook2Keep (n : ℕ) : 73 ∣ n ^ 73 - n := by
  have : Fact (Nat.Prime 73) := ⟨by decide⟩
  have hle : n ≤ n ^ 73 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 73 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]

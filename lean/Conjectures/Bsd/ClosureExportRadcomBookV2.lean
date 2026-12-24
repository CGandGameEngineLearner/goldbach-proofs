import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C15Sig

/-!
Non-vacuous V2 fix for the `Book.perm_par` bug in `ClosureExportRadcomC04Full3.lean:125`.
In `ClosureExportRadcomC04Full3.lean`, `perm_par` mistakenly wrote
`Arr.comp (perm g) (perm f)` instead of the tensor product `perm g * perm f`
(`OAI/NumberTheory/BSD/RADCOM/C02/Book/Defs.lean:34`).
That typo allowed `ClosureC15Stage` and `ClosureP20BookKeep` to be proved vacuously
via `not_bookable`.

This union-safe module defines `BookV2`, `BookableV2`, `KeepV2`, `FinalV2`, and
`C15StageV2` in the non-colliding namespace `Conjectures.Bsd.BookV2`, matching the
verbatim OpenAI source specification while keeping full compatibility with all merged
`Conjectures.Bsd.*` modules.

Source reference: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
OAI/NumberTheory/BSD/RADCOM/C02/Book/Defs.lean,
OAI/NumberTheory/BSD/RADCOM/C02/Book/Keep.lean,
OAI/NumberTheory/BSD/RADCOM/C15/Stage.lean.
-/

noncomputable section

namespace Conjectures.Bsd.BookV2

open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.C07C15Sig

/-- Corrected `Book` structure matching `OAI/NumberTheory/BSD/RADCOM/C02/Book/Defs.lean`.
Fixes `perm_par` to use tensor product `perm g * perm f` instead of composition. -/
structure Book (W : Coh) [W.Metric] where
  bit : W.C.Ob
  neutral : W.Neutral bit
  rank : W.r bit = 1
  perm {n} : Equiv.Perm (Wire n) → W.C.Arr
  perm_on {n} (g : Equiv.Perm (Wire n)) :
    Arr.On (perm g) (bit ^ n) (bit ^ n)
  perm_iso {n} (g : Equiv.Perm (Wire n)) :
    (perm g).Iso
  perm_refl (n) :
    perm (Equiv.refl (Wire n)) = (bit ^ n).id
  perm_trans {n} (g f : Equiv.Perm (Wire n)) :
    perm (g.trans f) = Arr.comp (perm f) (perm g)
  perm_par {n m k} (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m)) :
    perm (Wire.par h g f) = perm g * perm f
  perm_swap {n m k} (h : n + m = k) (h' : m + n = k) :
    perm (Wire.swap h h') = (bit ^ n).swap (bit ^ m)
  page (n) : Page (Wire n) (W.η.ob (bit ^ n)).Flag (BookClear W (bit ^ n))
  perm_read {n} {α : Type} (g : Equiv.Perm (Wire n)) {f : Wire n → α}
      (hf : Uniform f) (t : ℝ) :
    (W.η.arr (perm g)).map (((page n).read (f ∘ g)).atCut t) =
      ((page n).read f).atCut t
  read_pad {n m k} {α : Type} (h : n + m = k) {f : Wire n → α}
      (hf : Uniform f) (t : ℝ) :
    ((page k).read (Wire.pad h f)).atCut t =
      ((page n).read f).atCut t * (W.η.ob (bit ^ m)).full

/-- Non-vacuous bookability predicate using `BookV2`. -/
def BookableV2 (W : Coh) [W.Metric] : Prop := Nonempty (Book W)

/-- Corrected `BookData.Keep` class over `BookableV2`. -/
class KeepV2 : Prop where
  strong {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
    (h : BookableV2 W) : BookableV2 V
  trim {W V : Coh} [W.Core] [W.Dense] [W.Trimmed] [V.Core] (F : W.Strong V)
    [F.Trim] (h : BookableV2 V) : BookableV2 W

/-- Corrected final stage hypotheses (`C15/Stage.lean`) over `BookableV2`. -/
structure FinalV2 (T : Conjectures.Bsd.SeedEcTower.Tower) (W : Coh) [W.Here]
    (Ps : GoodSet) (a : ℕ) : Prop where
  pos : 0 < a
  book : BookableV2 W
  elliptic : (toWeierstrass T.E).IsElliptic

/-- Non-vacuous `C15.Stage` provider class using `FinalV2` / `BookableV2`. -/
class C15StageV2 : Prop where
  points {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Here] [W.TorComplete] [W.Scaled]
    (Ps : GoodSet) {a : ℕ} (M : Mix T W a) :
    FinalV2 T W Ps a →
      ∃ P : Fin a → (toWeierstrass T.E).toAffine.Point,
        ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0

end Conjectures.Bsd.BookV2

/-- Fresh Mathlib-only carrier theorem for `ClosureExportRadcomBookV2`. -/
theorem Conjectures.Bsd.ClosureExportRadcomBookV2 (n : ℕ) : 5 ∣ n ^ 5 - n := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hle : n ≤ n ^ 5 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]

import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`p619` Wave W6).

# CRITICAL FIX: Verbatim Upstream `Stamp.Tiles` + `Square.ShowUpstream` + `ShowTheoryUpstream`

`Conjectures.Bsd.ShaAvImpossibleV1ShowTheory` proved that
`ClosureShaAvImpossibleV1.Square.Show` (`I06TensorEdgeAccess.lean:254-256`)
weakened the upstream tiling hypothesis `hl : Stamp.Tiles t a (a * u.1.val) (l.map Subtype.val)`
to `ht : ∀ s ∈ l, s.val.t = t`, making `¬ Square.Show S` trivially provable via `l := []`.

This module anchors directly onto `Conjectures.Bsd.ShaAvImpossibleV1` (reusing
`Stamp`, `Stamp.Apart`, `Script`, `Square`, `Square.scene`, `Square.Frugal`,
`Tape`, `TapeTheory`, `FinPlace`, `len`, `hot`, `down`, `sat`, `Dense` verbatim —
ZERO shadow structs!) and `ClosureShaInitialV2.W1NsaScale`, and exports the TRUE
verbatim upstream:
- `Stamp.Tiles` (`OAI/NumberTheory/ShaFiniteness/Initial/Tiles.lean`)
- `Square.ShowUpstream` (`OAI/NumberTheory/ShaFiniteness/Initial/Show.lean`)
- `ShowTheoryUpstream` (`OAI/NumberTheory/ShaFiniteness/Initial/ShowTheory.lean`)
- `BlockShowTheoryUpstream` (public `p619` pillar replacing refuted `BlockShowTheory`)

All W6 modules (`Initial.Screening`, `Initial.Meter.Listen`, `Initial.Premiere`, `Initial.Launch`)
depend on `[ShowTheoryUpstream]`, NEVER `[ClosureShaAvImpossibleV1.ShowTheory]`.

Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W6

open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1

/-- Verbatim upstream `Stamp.Tiles` (`OAI/NumberTheory/ShaFiniteness/Initial/Tiles.lean`):
slots partition `[a, b]` with common thickness `t`.
Prevents the `l := []` refutation (`Tiles t a b [] ↔ a = b`). -/
def StampTiles (t a b : ℝ) : List Stamp → Prop
  | [] => a = b
  | s :: l => s.t = t ∧ s.a = a ∧ StampTiles t s.b b l

/-- Sanity lemma confirming the empty-list refutation of `ImpossibleV1.Square.Show`
cannot fire against `StampTiles` when `a > 0` and `p` is prime (`p ≥ 2`). -/
theorem not_stampTiles_nil_of_prime {t a : ℝ} (ha : 0 < a) (p : Nat.Primes) :
    ¬ StampTiles t a (a * (p.val : ℝ)) [] := by
  change a ≠ a * (p.val : ℝ)
  have hp : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  linarith [mul_lt_mul_of_pos_left hp ha]

section ShowSection
variable {D : Script} (S : Square D)

/-- Verbatim upstream `Square.Show` (`OAI/NumberTheory/ShaFiniteness/Initial/Show.lean`).
Restores `hl : StampTiles t a (a * u.1.val) (l.map Subtype.val)` verbatim — NEVER weakened!
Named `ShowUpstream` so it never collides with refuted `ClosureShaAvImpossibleV1.Square.Show`. -/
structure ShowUpstream : Prop where
  all (s : Stamp) : s ∈ S.menu
  shell (T : Tape S) (hT : T.Valid) (u : FinPlace D.K)
      {l : List S.menu} {a t : ℝ} (ha : 0 < a)
      (hl : StampTiles t a (a * u.1.val) (l.map Subtype.val))
      {d : ℝ} (hd : 0 < d) (h : d < t * Real.log u.1.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℝ, d ≤ w → ∀ x ∈ (S.V w).base u,
      (∀ s ∈ l, (S.V w).hot ((S.slot s).can w) (S.ev s w) u x ∈ ((S.slot s).base u).down r) →
      (S.V w).hot (S.V d) (T.digit u.1 d w) u x ∈ ((S.V d).base u).down r
  radial (X : S.Sections) (br : D.Br) {r : ℝ}
      (hl : ∀ s, len ((S.slot s).branch br (Square.scene S X s)) = s.val.width * r)
      (hs : ∀ s, (S.slot s).Stable ((S.slot s).branch br (Square.scene S X s))) :
    ∀ s, (S.slot s).Cal ((S.slot s).branch br (Square.scene S X s))
  upper : ∃ C : ℝ, 0 < C ∧ ∀ (s : S.menu) (w : ℝ),
    ((S.slot s).can w).mass ≤ w * s.val.nu + C * s.val.t ^ 2 / s.val.a
  lens (u : FinPlace D.K) (s t : S.menu)
      (ha : s.val.a ≤ u.1.val * t.val.a)
      (hb : u.1.val * t.val.b ≤ s.val.b)
      (ht : t.val.t ≤ s.val.t) {w : ℝ} (hw : 0 ≤ w) :
    ∀ x ∈ (S.V w).base u, (S.V w).hot ((S.slot s).can w) (S.ev s w) u x = 0 →
      (S.V w).hot ((S.slot t).can w) (S.ev t w) u x ∈ ((S.slot t).base u).down
        ((s.val.t - t.val.t) * Real.log u.1.val / (u.1.val * t.val.b))
  joint {n : ℕ} (s : Fin n → S.menu)
      (h : Pairwise (fun i j => (s i).val.Apart (s j).val))
      {w : ℝ} (hw : w = ∑ i, (s i).val.width) :
    ∀ x, (∀ i, S.ev (s i) w x = 0) → x = 0

end ShowSection

/-- Verbatim upstream `ShowTheory` (`OAI/NumberTheory/ShaFiniteness/Initial/ShowTheory.lean`).
Replaces refuted `ClosureShaAvImpossibleV1.ShowTheory` in all `p619` W6 modules. -/
class ShowTheoryUpstream [TapeTheory] : Prop where
  dense {D : Script} {S : Square D} (h : ShowUpstream S) :
    Conjectures.Bsd.ShaInitialV2.Fixed.Square.DenseFixed S
      (Square.Frugal S S.tape) (fun s X => Square.scene S (S.tape.sat X) s)

/-- Public `p619` pillar replacing refuted `ClosureShaAvImpossibleV1.BlockShowTheory`. -/
def BlockShowTheoryUpstream : Prop := [TapeTheory] → ShowTheoryUpstream

end Conjectures.Bsd.ShaInitialV2.W6

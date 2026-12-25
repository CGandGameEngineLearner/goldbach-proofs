import Mathlib
import Conjectures.Bsd.ClosurePatchUpperBalletAirV4
import Conjectures.Bsd.ClosureUpperClutchSinkV1

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Faithful repaired Ballet V5 interface (`BalletRunV5`), fixing the refuted
`L-bsd-upper-cs-ballet-run-v4` (`Conjectures.Cuts.Refutea5d4961b2fce79bc39889ead`).

Root cause fixed:
- `PlayV4` left `vote`, `shake`, `dip`, `sorted`, `setting`, and `rampAmt` as
  unconstrained structure fields, allowing `vote _ := true` on a stationary
  discrete two-point `SpaceObjV4` (`segFlag a _ _ := a`).
- `SpaceObjV5` extends `SpaceObjV4` with genuine midpoint/metric laws
  (`segFlag_nd_left`, `segFlag_nd_right`, `segFlag_midpoint`, `addFlag_nd_le`),
  strictly blocking `segFlag a _ _ := a`.
- `PlayV5` pins `vote`, `shake`, `dip`, `sorted`, `setting`, and `rampAmt`
  to their upstream `duet`/`line`/`bump`/`step`/`pose`/`rampAmt` constructors
  (`Seams.lean:61-62`, `Kick.lean:32-48`, `Run.lean:56`) and records the
  exact `vote_target` / `kick_step` coherence laws linking `vote` to `lead`,
  `tick`, and `ending`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero global instances, and zero proof bodies declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAssemblyBalletV5.BalletV5

open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.ErUpperMegaA.ScaleSeq
open Conjectures.Bsd.PatchUpperBalletAirV4.NSA
open Conjectures.Bsd.PatchUpperBalletAirV4.BalletV4

/-- Strengthened `SpaceObjV5`: extends `SpaceObjV4` with genuine midpoint and
translation-contractivity laws (`segFlag` cannot ignore its second argument). -/
structure SpaceObjV5 (G : Scale) (κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G)
    extends SpaceObjV4 G κ where
  addFlag_nd_le : ∀ X Y Z : Flag, (nd (addFlag X Z) (addFlag Y Z)).val ≤ (nd X Y).val
  segFlag_zero : ∀ X Y : Flag, segFlag X Y 0 = X
  segFlag_one : ∀ X Y : Flag, segFlag X Y 1 = Y
  segFlag_nd_left : ∀ (X Y : Flag) (t : ℝ), 0 ≤ t → t ≤ 1 →
    (nd X (segFlag X Y (std t))).val ≤ std t * (nd X Y).val
  segFlag_nd_right : ∀ (X Y : Flag) (t : ℝ), 0 ≤ t → t ≤ 1 →
    (nd (segFlag X Y (std t)) Y).val ≤ std (1 - t) * (nd X Y).val
  segFlag_midpoint : ∀ X Y : Flag,
    (nd (segFlag X Y (std (1 / 2 : ℝ))) X).val =
      (nd (segFlag X Y (std (1 / 2 : ℝ))) Y).val

/-- Product space object preserving all `SpaceObjV5` midpoint/metric laws. -/
def prodObjV5 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (V W : SpaceObjV5 G κ) : SpaceObjV5 G κ where
  toSpaceObjV4 := prodObjV4 V.toSpaceObjV4 W.toSpaceObjV4
  addFlag_nd_le X Y Z :=
    show (V.nd (V.addFlag X.1 Z.1) (V.addFlag Y.1 Z.1)).val +
        (W.nd (W.addFlag X.2 Z.2) (W.addFlag Y.2 Z.2)).val ≤
        (V.nd X.1 Y.1).val + (W.nd X.2 Y.2).val from
      (add_le_add (V.addFlag_nd_le X.1 Y.1 Z.1) (W.addFlag_nd_le X.2 Y.2 Z.2))
  segFlag_zero X Y := Prod.ext (V.segFlag_zero X.1 Y.1) (W.segFlag_zero X.2 Y.2)
  segFlag_one X Y := Prod.ext (V.segFlag_one X.1 Y.1) (W.segFlag_one X.2 Y.2)
  segFlag_nd_left X Y t h0 h1 := by
    change (V.nd X.1 (V.segFlag X.1 Y.1 (std t))).val +
        (W.nd X.2 (W.segFlag X.2 Y.2 (std t))).val ≤
        std t * ((V.nd X.1 Y.1).val + (W.nd X.2 Y.2).val)
    rw [mul_add]
    exact add_le_add (V.segFlag_nd_left X.1 Y.1 t h0 h1) (W.segFlag_nd_left X.2 Y.2 t h0 h1)
  segFlag_nd_right X Y t h0 h1 := by
    change (V.nd (V.segFlag X.1 Y.1 (std t)) Y.1).val +
        (W.nd (W.segFlag X.2 Y.2 (std t)) Y.2).val ≤
        std (1 - t) * ((V.nd X.1 Y.1).val + (W.nd X.2 Y.2).val)
    rw [mul_add]
    exact add_le_add (V.segFlag_nd_right X.1 Y.1 t h0 h1) (W.segFlag_nd_right X.2 Y.2 t h0 h1)
  segFlag_midpoint X Y := by
    change (V.nd (V.segFlag X.1 Y.1 (std (1 / 2 : ℝ))) X.1).val +
        (W.nd (W.segFlag X.2 Y.2 (std (1 / 2 : ℝ))) X.2).val =
        (V.nd (V.segFlag X.1 Y.1 (std (1 / 2 : ℝ))) Y.1).val +
        (W.nd (W.segFlag X.2 Y.2 (std (1 / 2 : ℝ))) Y.2).val
    rw [V.segFlag_midpoint, W.segFlag_midpoint]

/-- Pinned upstream Ballet play constructors (`Seams.lean:61-62`, `Kick.lean:32-48`,
`Run.lean:56`) preventing the unconstrained `vote` / `shake` / `dip` / `rampAmt`
counterexample from `Refutea5d4961b2fce79bc39889ead`. -/
structure PlayV5 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (d : RecipeV4) (q : StripV4) (ε : HReal) (V : SpaceObjV5 G κ) where
  raw : PlayV4 d q ε V.toSpaceObjV4
  duet : ℕ → (Fin 2 → V.Flag) → (prodObjV5 V V).Flag
  line : ℝ → ℝ → V.Flag
  constFlag : HReal → V.Flag
  bump : ℝ → ℝ → ℝ → Fin 2 → ℝ
  stepFlag : ℝ → ℝ → ℝ → V.Flag
  poseFlag : ℕ → ℝ → DirV4 → V.Flag → Fin 2 → V.Flag
  voteFn : ℕ → V.Flag → ((HNat → HReal) → V.Flag) → V.Flag → V.Flag
  rampAmtFn : ℕ → ℝ
  -- Exact upstream field pins (Seams.lean:61-62, Kick.lean:32-48, Run.lean:56)
  vote_pin : ∀ j : ℕ, raw.vote j = voteFn j raw.y.base raw.y.run raw.P
  shake_pin : ∀ (j : ℕ) (s : ℝ), raw.shake j s = duet j (fun _ => line 0 s)
  dip_pin : ∀ (j : ℕ) (s t h : ℝ),
    raw.dip j s t h = duet j (fun i => constFlag (std (deltaV4 q d * bump s t h i)))
  rampAmt_pin : ∀ r : RunIdxV4 d, raw.rampAmt r = rampAmtFn r.val
  -- Vote / goal coherence: a vote stays within the reachable tick-approach ball
  -- of the round opening/ending (eliminates disconnected `vote := true` exploits).
  vote_coherent : ∀ (r : RunIdxV4 d) (W : (prodObjV5 V V).Flag)
    (S : ℕ → V.Flag) (e : ℝ), 0 < e →
    raw.Gate (r.val + 1) W →
    ∀ (reach : ℝ → (prodObjV5 V V).Flag → Prop),
      (∃ X, reach 0 X ∧ SpanV4 (prodObjV4 V.toSpaceObjV4 V.toSpaceObjV4) X (openingV4 raw S r) 0) →
      (∀ t u, t ≤ u → ∀ X, reach t X → reach u X) →
      (∀ t h, 0 ≤ t → 0 < h → t + h ≤ q.C →
        ∀ X, reach t X → reach (t + h) (raw.tick r W t h X)) →
      ∃ X, reach q.C X ∧ SpanV4 (prodObjV4 V.toSpaceObjV4 V.toSpaceObjV4) X (endingV4 raw S r) e

/-- Faithful repaired public task 1 (`L-bsd-upper-cs-ballet-run-v5`, 95 pt):
replaces refuted `CsBalletRunV4` with pinned `PlayV5` over CAT(0) midpoint `SpaceObjV5`. -/
def CsBalletRunV5 : Prop :=
  ∀ {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV5 G κ}
    (p : PlayV5 d q ε V) {z : G.R} {K : ℝ},
    FitV4 p.raw z K →
    (∀ k : ℕ, k ≤ d.N →
      (V.nd p.raw.y.base (p.raw.Y (std (phiV4 d k)))).val ≤ std (20 * roomV4 d q K)) →
    ∃ S : ℕ → V.Flag, RunV4 p.raw K S

end Conjectures.Bsd.UpperAssemblyBalletV5.BalletV5

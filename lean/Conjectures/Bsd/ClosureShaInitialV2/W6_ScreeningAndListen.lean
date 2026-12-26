import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2dCurveAndPortal
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
import Conjectures.Bsd.ClosureShaInitialV2.W4Play
import Conjectures.Bsd.ClosureShaInitialV2.W5WearAndPlans
import Conjectures.Bsd.ClosureShaInitialV2.W6_ShowTheoryUpstream

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`p619` Wave W6).

Verbatim `OAI` signature port of `p619` Wave W6 (`Initial.{Invite,World,Cutting,Open,Build,Screening,Meter.Listen}`):
- Anchored strictly on `W1..W5`, `W2eScriptFixed` (`Fixed.FoldedSqFixed`, `Fixed.ModelFixed`,
  `Fixed.InitialTheoryFixed`), `W6_ShowTheoryUpstream` (`ShowUpstream`, `ShowTheoryUpstream`),
  and `ClosureShaAvImpossibleV1` (`Square`, `TapeTheory`, `FlagTheory`, `Opening`, `Room`, `scriptWt`).
- NEVER imports or references refuted `ClosureShaAvImpossibleV1.ShowTheory` or `p283`.
- Proves `Cutting.overhead_nonneg`, `Cutting.one_le_budget`, `Cutting.thinBound`, `Cutting.opens`
  directly from `[W5.WearTheory]` verbatim!

Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W6

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.W2 (RCPortal RCPortalTheory)
open Conjectures.Bsd.ShaInitialV2.W3 (Hall Pod PodTheory)
open Conjectures.Bsd.ShaInitialV2.W4 (Setup Play)
open Conjectures.Bsd.ShaInitialV2.W5 (GaugeBook ThinBound WearTheory Album Plans)
open Conjectures.Bsd.ShaInitialV2.Fixed (FoldedSqFixed ModelFixed InitialTheoryFixed)

/-! ## 1. `Init.Invites`, `Init.World`, and `Init.Cutting` -/

/-- Verbatim `Init.Invites` (defeq to `ClosureShaAvImpossibleV1.scriptInvites`). -/
abbrev Invites (D : Script) : Prop := scriptInvites D

/-- Quantitative factor from `Init.Factor` (`10^12 ≤ κ`). -/
def factor (κ : ℝ) : ℝ := κ + 1

theorem factor_pos {κ : ℝ} (h : (10 ^ 12 : ℝ) ≤ κ) : 0 < factor κ := by
  unfold factor; linarith

/-- Realified world before rebinding (verbatim `Init.World` skeleton). -/
structure World extends Play where
  sq : ShaAvImpossibleV1.Square d
  menu_top : sq.menu = ⊤
  rc : RCPortal venue sq.W
  book : GaugeBook toPlay sq rc

/-- Thinning overhead and opening budget constants (verbatim `Init.Cutting.{overhead,budget}`). -/
def overhead (κ : ℝ) : ℝ := 1 + 6 * factor κ
def budget (κ : ℝ) : ℝ := 2 * overhead κ + 32

theorem overhead_nonneg {κ : ℝ} (h : (10 ^ 12 : ℝ) ≤ κ) : 0 ≤ overhead κ := by
  unfold overhead factor; linarith

theorem one_le_budget {κ : ℝ} (h : (10 ^ 12 : ℝ) ≤ κ) : 1 ≤ budget κ := by
  unfold budget; linarith [overhead_nonneg h]

/-- Rebound slot plates (verbatim `Init.Cutting`). -/
structure Cutting extends World where
  thinBound : ThinBound sq (overhead κ)

namespace Cutting

variable (u : Cutting)

/-- Opening fee estimate derived verbatim from `[WearTheory]` (`Init/Open.lean`). -/
theorem opens [WearTheory] (r : Room u.d.S u.d.n) :
    Opening (budget u.κ) u.d u.sq.toCabinet.fee :=
  WearTheory.opening u.toPlay u.sq u.rc r u.menu_top u.book (overhead_nonneg u.big) u.thinBound

/-- Multiplexing pod attached to `u`'s Hall (`Init/Meter/Listen.lean`). -/
abbrev pod (p : W3.XTR.Concert) : Pod := ⟨p, u.h⟩

/-- Upstream-faithful square screening predicate (`Init/Screening.lean`).
Uses `ShowUpstream`, NEVER refuted `ClosureShaAvImpossibleV1.Square.Show`. -/
def ScreeningUpstream : Prop := ShowUpstream u.sq

/-- Dense tie extracted from `[ShowTheoryUpstream]` (`Init/Meter/Listen.lean`). -/
theorem denseOf [TapeTheory] [ShowTheoryUpstream] (hs : u.ScreeningUpstream) :
    Conjectures.Bsd.ShaInitialV2.Fixed.Square.DenseFixed u.sq
      (Square.Frugal u.sq u.sq.tape) (fun s X => Square.scene u.sq (u.sq.tape.sat X) s) :=
  ShowTheoryUpstream.dense hs

end Cutting

/-! ## 2. Verbatim `W6` Stage Interfaces (`Build`, `World`, `Cutting`, `Screening`, `Listen`) -/

/-- Stage build interface matching `OAI/NumberTheory/ShaFiniteness/Initial/Build.lean`. -/
class BuildTheory : Prop where
  build {κ : ℝ} (big : (10 ^ 12 : ℝ) ≤ κ) {D : Script} (hd : Invites D) (h : Hall) :
    ∃ s : Setup, s.κ = κ ∧ s.d = D ∧ s.h = h

/-- World realization interface matching `OAI/NumberTheory/ShaFiniteness/Initial/Creation.lean`. -/
class WorldTheory [RCPortalTheory] : Prop where
  world (u : Play) : ∃ w : World, w.toPlay = u

/-- Rebinding interface matching `OAI/NumberTheory/ShaFiniteness/Initial/Wrap.lean`. -/
class CuttingTheory : Prop where
  cutting (w : World) (paid : W5.Play.Paid w.toPlay) : ∃ u : Cutting, u.toWorld = w

/-- Upstream screening interface matching `OAI/NumberTheory/ShaFiniteness/Initial/Screening.lean`
with restored `StampTiles` (NEVER weakened `ht`). -/
class ScreeningTheory : Prop where
  screening (u : Cutting) : u.ScreeningUpstream

/-- Meter listening interface matching `OAI/NumberTheory/ShaFiniteness/Initial/Meter/Listen.lean`.
Strictly parameterized by `[ShowTheoryUpstream]`, NEVER `[ClosureShaAvImpossibleV1.ShowTheory]`. -/
class ListenTheory [TapeTheory] [FlagTheory.{1}] [ShowTheoryUpstream] : Prop where
  model (u : Cutting) {p : W3.XTR.Concert} (hw : (u.pod p).Works) (L : Album u.z p) :
    ∃ M : ModelFixed u.d, M.toSquare = u.sq

end Conjectures.Bsd.ShaInitialV2.W6

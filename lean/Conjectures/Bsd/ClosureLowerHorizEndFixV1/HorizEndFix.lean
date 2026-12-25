import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureLowerMixFixV1

/-!
Pure signature-only repairs for `RankLower` → `WeakBSD` shortcut soundness:
1. `HorizontalRealization` & `HorizontalAPIFixed` (fixes `BUG-1`: `HorizontalAPI.horiz_zero`
   vacuity in `ClosureExportRadcomMegaC14C15/Horizontal.lean:122`).
2. `GaugeSpec.HasOver`, `ArithmeticFixed`, `AxisPatchFixed`, and
   `EndpointSplitDescentFixed` (fixes `BUG-3`: `GaugeSpec.isOver := False`
   refutations `Refute025e106123ddd336fc99381a` and `Refute9de5ae04c5e0363abc7e7f5d`).
3. Fixed-gauge `ReturnsThmAt` / `PropagationThmAt` / `ComparisonThmAt` /
   `SupportThmAt` / `IndependenceAt` / `StageAt` and `C15StageAtGlue`
   reusing `ClosureLowerMixFixV1.{RestoresAt, BlockRestorationCoreFixed}` verbatim.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.LowerHorizEndFixV1

open Filter
open Conjectures.Bsd.SeedC03 (Coh NF)
open Conjectures.Bsd.SeedC03.Sheet (Arr)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.LowerMixFixV1 (RestoresAt BlockRestorationCoreFixed)

/-! ## 1. Fix `BUG-1`: Validity-scoped `HorizontalRealization` (`C04/Horizontal/Core.lean`) -/

/-- A single valid horizontal realization `(W, E)` carrying all laws of
`OAI/NumberTheory/BSD/RADCOM/C04/Horizontal/Core.lean` scoped to `hd` (eliminating
the bogus universal quantifier over arbitrary `HorizontalData` that made
`MegaC14C15.HorizontalAPI` inconsistent via `hd.horiz := fun _ => (W.place none).line 1`). -/
structure HorizontalRealization (W : Coh) [Coh.Coords W] (E : Curve) where
  hd : HorizontalData W E
  neutral_horiz : ∀ {s A}, hmatPD A s → W.Neutral (hd.horiz A)
  r_horiz : ∀ {s A}, hmatPD A s → W.r (hd.horiz A) = hmatDet (A.restr s)
  colors_horiz : ∀ {s A}, hmatPD A s →
    @Colors W.C _ (Coh.Zonal.toHere.toCore.toStrict.tag) (hd.horiz A) ((↑) '' (s : Set ℕ))
  horiz_zero : hd.horiz 0 = 1
  horiz_axis : ∀ (i : ℕ) {q : ℚ}, 0 < q → hd.horiz (q • HMat.diagId {i}) = hd.unary i q
  horiz_add : ∀ {s t A B}, hmatPD A s → hmatPD B t → Disjoint s t →
    hd.horiz (A + B) = hd.horiz A * hd.horiz B
  act_congr : ∀ (gs : GaugeSpec E) {s A B} {m n : LitMult E},
    hmatPD A s → hmatPD B s → LitMult.Adm gs (B - A) m → m =ᶠ[divFilter] n →
    hd.act A B m = hd.act A B n
  act_one : ∀ {s A}, hmatPD A s → hd.act A A 1 = (W.η.ob (hd.horiz A)).id
  act_add : ∀ (gs : GaugeSpec E) {s A B} {m n : LitMult E},
    hmatPD A s → hmatPD B s → LitMult.Adm gs (B - A) m → LitMult.Adm gs (B - A) n →
    hd.act A B (m + n) = hd.act A B m + hd.act A B n
  act_smul : ∀ (gs : GaugeSpec E) (x : KB) {s A B} {m : LitMult E},
    hmatPD A s → hmatPD B s → LitMult.Adm gs (B - A) m →
    hd.act A B (x • m) = x • hd.act A B m
  act_comp : ∀ (gs : GaugeSpec E) {s A B C} {m n : LitMult E},
    hmatPD A s → hmatPD B s → hmatPD C s →
    LitMult.Adm gs (B - A) m → LitMult.Adm gs (C - B) n →
    Arr.comp (hd.act B C n) (hd.act A B m) = hd.act A C (n * m)
  act_tensor : ∀ (gs : GaugeSpec E) {s t A B C D} {m n : LitMult E},
    hmatPD A s → hmatPD B s → hmatPD C t → hmatPD D t → Disjoint s t →
    LitMult.Adm gs (B - A) m → LitMult.Adm gs (D - C) n →
    hd.act (A + C) (B + D) (m * n) = hd.act A B m * hd.act C D n
  integral_act : ∀ (gs : GaugeSpec E) {s A B c} {m : LitMult E},
    hmatPD A s → hmatPD B s → LitMult.Good gs (B - A) m c →
    W.Integral (hd.horiz A) ((W.place none).shift c (hd.horiz B)) (hd.act A B m)
  spec_act : ∀ (gs : GaugeSpec E) (p : Nat.Primes) {h s A B} {m : LitMult E},
    0 ≤ h → hmatPD A s → hmatPD B s → LitMult.Adm gs (B - A) m →
    MegaC14C15.Coh.Place.Specializes (W.place p) h (hd.horiz A) (hd.horiz B)
      (hd.act A B m) (hd.actAt p h A B m)
  act_image_le : ∀ (gs : GaugeSpec E) {ι : Type} [Fintype ι] {s}
    {A d : HMat ℕ} {e : ι → HMat ℕ} {m : LitMult E} {t : ι → LitMult E},
    hmatPD A s → hmatPD (A - d) s → (∀ i, hmatPD (A - e i) s) →
    LitMult.Adm gs d m → (∀ i, LitMult.Adm gs (e i) (t i)) → LitMult.ImgLE A d m e t →
    (hd.act (A - d) A m).im ≤ Finset.univ.sup fun i => (hd.act (A - e i) A (t i)).im
  actAt_image_le : ∀ (gs : GaugeSpec E) {ι : Type} [Fintype ι] {p : Nat.Primes} {h}
    {S : Zone (some p)} {s} {A d : HMat ℕ} {e : ι → HMat ℕ} {m : LitMult E} {t : ι → LitMult E},
    CurveGood E p → 0 ≤ h → hmatPD A s → hmatPD (A - d) s → (∀ i, hmatPD (A - e i) s) →
    LitMult.Adm gs d m → (∀ i, LitMult.Adm gs (e i) (t i)) →
    (∀ v ∈ S, LitMult.ImgLEAt gs v h A d m e t) →
    Coh.part W S ((W.place (some p)).red h (hd.horiz A)) (hd.actAt p h (A - d) A m).im ≤
      Finset.univ.sup fun i => (hd.actAt p h (A - e i) A (t i)).im

/-- Fixed non-vacuous horizontal API: asserts existence of a valid realization
per `(W, E)` instead of universally quantifying all bogus `HorizontalData`. -/
class HorizontalAPIFixed : Prop where
  realize (W : Coh) [Coh.Coords W] (E : Curve) : Nonempty (HorizontalRealization W E)

/-- Public task 1 (`L-bsd-lower-mix-horiz-api-v2`, `85 pt`): rules out the
`ClosureMegaMix*` `v.line 1 = 1` vacuity exploit and extracts all canonical laws
from `HorizontalAPIFixed`. -/
def HorizApiFixedContract : Prop :=
  (∀ (W : Coh) [Coh.Coords W] (E : Curve) (hd : HorizontalData W E),
    hd.horiz = (fun _ => (W.place none).line 1) → hd.horiz 0 ≠ 1) ∧
  (HorizontalAPIFixed → ∀ (W : Coh) [Coh.Coords W] (E : Curve),
    ∃ r : HorizontalRealization W E,
      r.hd.horiz 0 = 1 ∧
      (∀ (i : ℕ) {q : ℚ}, 0 < q → r.hd.horiz (q • HMat.diagId {i}) = r.hd.unary i q) ∧
      (∀ {s t A B}, hmatPD A s → hmatPD B t → Disjoint s t →
        r.hd.horiz (A + B) = r.hd.horiz A * r.hd.horiz B) ∧
      (∀ {s A}, hmatPD A s → r.hd.act A A 1 = (W.η.ob (r.hd.horiz A)).id))

/-! ## 2. Fix `BUG-3`: `GaugeSpec.HasOver` (`Refute025e106123ddd336fc99381a` / `Refute9de5ae04c5e0363abc7e7f5d`) -/

/-- Missing field-of-definition existence and closure laws for `GaugeSpec.isOver`,
eliminating the degenerate `isOver := fun _ _ => False` counterexample used in
`Refute025e106123ddd336fc99381a` and `Refute9de5ae04c5e0363abc7e7f5d`. -/
structure HasOver {E : Curve} (gs : GaugeSpec E) : Prop where
  over_zero : ∀ F : NF, gs.isOver F 0
  over_one : ∀ F : NF, gs.isOver F 1
  over_add : ∀ (F : NF) (f g : (Ec.world E).Fn),
    gs.isOver F f → gs.isOver F g → gs.isOver F (f + g)
  over_mul : ∀ (F : NF) (f g : (Ec.world E).Fn),
    gs.isOver F f → gs.isOver F g → gs.isOver F (f * g)
  over_pencil : ∀ (F : NF) (d : LitMult.Coord) (i : ℕ) (b : Bool),
    gs.isOver F (d.pencil E gs i b)
  over_proj_z : ∀ (F : NF) (i : ℕ),
    gs.isOver F ((Ec.projE E i).comap (E.sz KB))

/-- Non-vacuous arithmetic gauge existence (`GaugeSpec` with `HasOver`). -/
def ArithmeticFixed : Prop :=
  ∀ E : Curve, ∃ gs : GaugeSpec E, HasOver gs

/-- Fixed `Endpoint.AxisPatch` gated on `HasOver gs`. -/
class AxisPatchFixed : Prop where
  axis (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
      (gs : GaugeSpec T.E) (hgs : HasOver gs) (bm : BaseMultSpec T) {a : ℕ} :
    0 < a → ∃ C, Nonempty (Endpoint.Patch T gs bm (Endpoint.center a) (Endpoint.Tube T.E a) C)

/-- Fixed `EndpointSplitDescentBundle` gated on `HasOver gs` (repairing
`Refute9de5ae04c5e0363abc7e7f5d`). -/
structure EndpointSplitDescentFixed : Prop where
  rectangle : Endpoint.Rectangle
  axisPatch : AxisPatchFixed
  splitting : Endpoint.Splitting
  descent : Endpoint.Descent

/-- Public task 2 (`L-bsd-lower-endpoint-gauge-fix-v2`, `85 pt`): excludes
`emptyGauge` (`isOver := False`), proves `ArithmeticFixed` is inhabited, and
assembles `EndpointSplitDescentFixed`. -/
def EndpointGaugeFixContract : Prop :=
  (∀ (E : Curve) (gs : GaugeSpec E),
    (∀ (F : NF) (f : (Ec.world E).Fn), ¬ gs.isOver F f) → ¬ HasOver gs) ∧
  ArithmeticFixed ∧
  (Endpoint.Rectangle → AxisPatchFixed → Endpoint.Splitting → Endpoint.Descent →
    EndpointSplitDescentFixed)

/-! ## 3. Fixed-Gauge `C15.StageAt` Glue Reusing `p461` (`ClosureLowerMixFixV1`) -/

/-- Fixed-gauge `ReturnsThm` taking `RestoresAt gs M` and `HorizontalRealization W T.E`. -/
class ReturnsThmAt : Prop where
  simultaneous {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
      {Ps : GoodSet} [Coh.RRegular W Ps]
      {a : ℕ} (gs : GaugeSpec T.E) (hgs : HasOver gs)
      (hr : HorizontalRealization W T.E) (bm : BaseMultSpec T)
      (M : Mix T W a) [Mix.Core M gs hr.hd bm] [Mix.Energy M] [Mix.Transfer M gs]
      [Mix.Translates gs M Ps] [RestoresAt gs M]
      (cfg : C15.Final T W Ps a)
      {p : Nat.Primes} (hp : p ∈ Ps) (C : ℝ)
      (post : Fin a → Mix.Post a) (dir : ∀ i, (post i).lane.1 = i) :
    ∃ R > C, ∃ c : Fin a → ℤ, ∀ i,
      C * R < (c i : ℝ) ^ 2 ∧ M.Returns gs (W.place (some p)) R (c i) (post i)

/-- Fixed-gauge `PropagationThm` taking `RestoresAt gs M`. -/
class PropagationThmAt : Prop where
  propagates {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [Coh.Zonal W]
      (gs : GaugeSpec T.E) (hgs : HasOver gs) (M : Mix T W a)
      [Mix.Laws M] [Mix.Action M gs] [Mix.Energy M] [Mix.Transfer M gs]
      [RestoresAt gs M] :
    M.Propagates gs

/-- Fixed-gauge `ComparisonThm` taking `HorizontalRealization W T.E` and `HasOver gs`. -/
class ComparisonThmAt : Prop where
  comparison {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
      (Ps : GoodSet) [Coh.RRegular W Ps]
      {a : ℕ} (gs : GaugeSpec T.E) (hgs : HasOver gs)
      (hr : HorizontalRealization W T.E) (bm : BaseMultSpec T)
      (M : Mix T W a) [Mix.Core M gs hr.hd bm] [Mix.Energy M]
      [Mix.Transfer M gs] [Mix.Translates gs M Ps] :
    C15.Final T W Ps a →
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ p ∈ Ps, ∀ (c : ℚ) {l h : Mix.Post a}, l.Twin h →
      M.Comparable gs (W.place (some p)) R c l h

/-- Fixed-gauge `SupportThm` taking `HorizontalRealization W T.E` and `HasOver gs`. -/
class SupportThmAt : Prop where
  support {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
      (Ps : GoodSet) [Coh.RRegular W Ps]
      {a : ℕ} (gs : GaugeSpec T.E) (hgs : HasOver gs)
      (hr : HorizontalRealization W T.E) (bm : BaseMultSpec T)
      (M : Mix T W a) [Mix.Core M gs hr.hd bm] [Mix.Energy M]
      [Mix.Transfer M gs] [Mix.Translates gs M Ps]
      {v : W.Place} {R : ℝ} {c : ℚ} {f k l h : Mix.Post a} :
    C15.Final T W Ps a → 0 < R → l.Apart h →
    M.Comparable gs v R c l h →
    M.Propagated gs v R c f k l h →
    M.SupportedAt gs f R c

/-- Fixed-gauge `Independence` taking `HorizontalRealization W T.E` and `HasOver gs`. -/
class IndependenceAt : Prop where
  independent {T : Tower} {W : Coh} {a : ℕ}
      [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
      (gs : GaugeSpec T.E) (hgs : HasOver gs)
      (hr : HorizontalRealization W T.E) (bm : BaseMultSpec T)
      (M : Mix T W a) [Mix.Core M gs hr.hd bm] [Mix.Energy M] [Mix.Transfer M gs] :
    0 < a → M.Supported gs →
      ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0

/-- Non-vacuous fixed-gauge `C15.StageAt` (replaces buggy `HorizontalAPI` and
buggy `Mix.Restores` with `HorizontalRealization W T.E` + `HasOver gs`). -/
class StageAt : Prop where
  points {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
      (Ps : GoodSet) [Coh.RRegular W Ps]
      {a : ℕ} (gs : GaugeSpec T.E) (hgs : HasOver gs)
      (hr : HorizontalRealization W T.E) (bm : BaseMultSpec T)
      (M : Mix T W a) [Mix.Core M gs hr.hd bm] [Mix.Energy M]
      [Mix.Transfer M gs] [Mix.Translates gs M Ps] :
    C15.Final T W Ps a →
      ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0

/-- Public task 3 (`L-bsd-lower-c15-stage-at-glue-v2`, `75 pt`): connects `p461`'s
`BlockRestorationCoreFixed` → `RestoresAt gs M` → non-vacuous `StageAt`
(zero-gap mirror of `ClosureMegaC15Stage.lean` over fixed `gs` and valid `hr`). -/
def C15StageAtGlue : Prop :=
  (BlockRestorationCoreFixed →
    ∀ {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.Here]
      (gs : GaugeSpec T.E) (M : Mix T W a) [Mix.Laws M] [Mix.Action M gs] [Mix.Energy M],
      Nonempty (W.Linear ℂ) → RestoresAt gs M) ∧
  (∀ [ReturnsThmAt] [PropagationThmAt] [ComparisonThmAt] [SupportThmAt] [IndependenceAt],
    BlockRestorationCoreFixed → StageAt)

end Conjectures.Bsd.LowerHorizEndFixV1

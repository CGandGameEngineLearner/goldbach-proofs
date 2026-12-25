import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureLowerMixFixV1
import Conjectures.Bsd.ClosureLowerHorizEndFixV1

/-!
Pure signature-only sweet-spot partition (`p499`) carving the 4 remaining non-vacuous
Wave B Direct Track shortcut leaves over `p461` (`ClosureLowerMixFixV1`) and `p487`
(`ClosureLowerHorizEndFixV1`):
1. `ReturnsCoreV2` (`C14/Returns.lean`, `C14/SimultaneousReturns.lean`, `C14/Stage/Assembly.lean`)
2. `PropagationMeshV2` (`C15/Propagation.lean`, `C15/Propagation/{Mesh,Found,Spread}.lean`)
3. `CompareBeamV2` (`C14/Compare/Goal.lean`, `C14/Compare/*.lean`, `C15/Support.lean`)
4. `SupportAlignV2` (`C15/Support.lean`, `C15/Found.lean`, `C15/Align.lean`)

Zero shadow definitions: reuses `MegaC14C15`, `LowerMixFixV1.{RestoresAt, BlockRestorationCoreFixed}`,
and `LowerHorizEndFixV1.{HasOver, HorizontalRealization, ReturnsThmAt, PropagationThmAt,
ComparisonThmAt, SupportThmAt, IndependenceAt, StageAt, C15StageAtGlue}` verbatim.
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.LowerWaveBMixLeavesV1

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.LowerMixFixV1 (RestoresAt BlockRestorationCoreFixed)
open Conjectures.Bsd.LowerHorizEndFixV1
  (HasOver HorizontalRealization ReturnsThmAt PropagationThmAt
   ComparisonThmAt SupportThmAt IndependenceAt StageAt C15StageAtGlue)

/-- Leaf 1/4 (`90 pt`, `C14/Returns.lean` + `C14/SimultaneousReturns.lean` +
`C14/Stage/Assembly.lean`): non-vacuous simultaneous returns over fixed `gs` (`HasOver gs`),
valid `HorizontalRealization W T.E`, and `RestoresAt gs M`. -/
def ReturnsCoreV2 : Prop :=
  0 < Mix.returnPrecision ∧
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (_ : HasOver gs)
    (hr : HorizontalRealization W T.E) (bm : BaseMultSpec T)
    (M : Mix T W a) [Mix.Core M gs hr.hd bm] [Mix.Energy M] [Mix.Transfer M gs]
    [Mix.Translates gs M Ps] [RestoresAt gs M]
    (_ : C15.Final T W Ps a)
    {p : Nat.Primes} (_ : p ∈ Ps) (C : ℝ)
    (post : Fin a → Mix.Post a) (_ : ∀ i, (post i).lane.1 = i),
    ∃ R > C, ∃ c : Fin a → ℤ, ∀ i,
      C * R < (c i : ℝ) ^ 2 ∧ M.Returns gs (W.place (some p)) R (c i) (post i)

/-- Leaf 2/4 (`90 pt`, `C15/Propagation.lean` + `C15/Propagation/{Mesh,Found,Spread}.lean`):
mesh/initial-segment/rectangle spread yielding aligned `Mix.Found` cut sequences over
fixed `gs` (`HasOver gs`) and `RestoresAt gs M`. -/
def PropagationMeshV2 : Prop :=
  ∀ {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [Coh.Zonal W]
    (gs : GaugeSpec T.E) (_ : HasOver gs) (M : Mix T W a)
    [Mix.Laws M] [Mix.Action M gs] [Mix.Energy M] [Mix.Transfer M gs]
    [RestoresAt gs M],
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ {v : W.Place}, v.weight = 1 → v.Extended →
      ∀ {c : ℚ} {r f k l h : Mix.Post a},
        List.Pairwise Mix.Post.Twin [r, f, k, l, h] →
        M.Returns gs v R c r → Nonempty (M.Found gs v R c f k l h)

/-- Leaf 3/4 (`90 pt`, `C14/Compare/Goal.lean` + `C14/Compare/*.lean` + `C15/Support.lean`):
twin-post comparison beams yielding `Mix.Comparable` at cofinitely many primes over
fixed `gs` (`HasOver gs`) and valid `HorizontalRealization W T.E`. -/
def CompareBeamV2 : Prop :=
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
    (Ps : GoodSet) [Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (_ : HasOver gs)
    (hr : HorizontalRealization W T.E) (bm : BaseMultSpec T)
    (M : Mix T W a) [Mix.Core M gs hr.hd bm] [Mix.Energy M]
    [Mix.Transfer M gs] [Mix.Translates gs M Ps],
    C15.Final T W Ps a →
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ p ∈ Ps, ∀ (c : ℚ) {l h : Mix.Post a}, l.Twin h →
      M.Comparable gs (W.place (some p)) R c l h

/-- Leaf 4/4 (`80 pt`, `C15/Support.lean` + `C15/Found.lean` + `C15/Align.lean`):
rational coordinate-label stabilization from `Comparable` + `Propagated` cuts over
fixed `gs` (`HasOver gs`) and valid `HorizontalRealization W T.E`. -/
def SupportAlignV2 : Prop :=
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
    (Ps : GoodSet) [Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (_ : HasOver gs)
    (hr : HorizontalRealization W T.E) (bm : BaseMultSpec T)
    (M : Mix T W a) [Mix.Core M gs hr.hd bm] [Mix.Energy M]
    [Mix.Transfer M gs] [Mix.Translates gs M Ps]
    {v : W.Place} {R : ℝ} {c : ℚ} {f k l h : Mix.Post a},
    C15.Final T W Ps a → 0 < R → l.Apart h →
    M.Comparable gs v R c l h →
    M.Propagated gs v R c f k l h →
    M.SupportedAt gs f R c

/-- Zero-gap end-to-end glue proposition composing the 4 non-vacuous leaves with `p461`
(`BlockRestorationCoreFixed`), `p487` (`C15StageAtGlue`), and `IndependenceAt` to obtain
non-vacuous `LowerHorizEndFixV1.StageAt`. -/
def GlueWaveBMixLeavesToStageAt : Prop :=
  ReturnsCoreV2 → PropagationMeshV2 → CompareBeamV2 → SupportAlignV2 →
  IndependenceAt → BlockRestorationCoreFixed → C15StageAtGlue → StageAt

end Conjectures.Bsd.LowerWaveBMixLeavesV1

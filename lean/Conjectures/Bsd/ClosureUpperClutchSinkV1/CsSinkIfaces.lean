import Mathlib
import Conjectures.Bsd.ClosureUpperAirClutchV1
import Conjectures.Bsd.ClosureUpperAirBudgetV1
import Conjectures.Bsd.ClosureUpperAirSubsV1
import Conjectures.Bsd.ClosureUpperAirMidV1
import Conjectures.Bsd.ClosurePatchUpperBalletAirV4
import Conjectures.Bsd.ClosureUpperSweetSpotV1

/-!
Pure signature-only reserve pack directly targeting the missing Track-A
realization chain between the merged component packs (p367, p379, p421, p373,
p397) and `Conjectures.Bsd.UpperAirClutchV1.StadiumSink.ClutchGameSupply`.

Reuses verbatim already-merged modules on `origin/main` (`1c6cddd4d`):
- `ClosureUpperAirClutchV1` (`BoxTowBank`, `TourRace`, `StadiumSink`, `ClutchGameSupply`)
- `ClosureUpperAirBudgetV1` (`LedgerAir`: `Run`, `Reg`, `tag`, `load`, `pulse`, `rush`, `recipeEdge`, `blemish`, `buy`, `loss`, `layoutBlemish`, `layoutError`)
- `ClosureUpperAirSubsV1`, `ClosureUpperAirMidV1` (merged subsystem/middle-layer vocabularies)
- `ClosurePatchUpperBalletAirV4` (`airspace`, `BalletRunTheoremV4`, `AirBudgetDeliversCellTestsV4`)
- `ClosureUpperSweetSpotV1` (`SweetBalletRunV4`, `AirBudgetProducerProp`)

Zero theorems, zero lemmas, zero global instances, zero proof bodies, zero
shadow definitions, and zero custom tactics are declared here.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/Assembly/{Sink,Championship,Tour,Bank,Tow,Clutch,Stadium,BoxOffice,Airport}.lean
- OAI/NumberTheory/RankCircuits/Torque/Ballet/Run.lean
-/

noncomputable section

namespace Conjectures.Bsd.UpperClutchSinkV1

open scoped BigOperators
open Conjectures.Bsd
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.UpperAirClutchV1.BoxTowBank
open Conjectures.Bsd.UpperAirClutchV1.TourRace
open Conjectures.Bsd.UpperAirClutchV1.StadiumSink
open Conjectures.Bsd.UpperSweetSpotV1
open Conjectures.Bsd.BridgeUpperMega

/-- Real-valued pre-receipt game output for one legal layout `L`, gear `G`,
tracks `R`, color `χ`, fuel `fuel`, overhead `overhead`, and scale `K`.

Mirror of the exact pre-assembly outputs of `Assembly/{Sport,Tow,Bank,Tour,BoxOffice}.lean`
before `AcTowRecourse`, `AcBankReceipt`, `AcTourDebitPrize`, and `AcAirportLeaseCap`
package them into `BankReceipt` and `TourReceipt` at raised constant `K'`.
Never embeds `BankReceipt`, `TourReceipt`, `LedgerCert`, or `Layout.Bound`. -/
structure PreReceiptCert {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (fuel overhead K : ℝ) : Prop where
  exists_scores :
    ∃ (scores : I × Bool → Reg L.d → ℝ)
      (tallyRA scoreAB : I × Bool → ℝ)
      (echoBill dotBill prize : Run L.d → ℝ),
      (∀ i : I × Bool, -(∑ j : Reg L.d, scores i j) ≤ K * loss (L.slot i) L.d) ∧
      (∀ i : I × Bool, scores i none = tallyRA i + scoreAB i) ∧
      (∀ i : I × Bool,
        buy (L.slot i) * tallyRA i ≤
          G.charge * rush L.d none + pulse L.d none * (K * blemish (L.slot i))) ∧
      (∀ i : I × Bool,
        scoreAB i ≤ -(recipeEdge L.d G * (L.slot i).mass / buy (L.slot i)) +
          fuel * loss (L.slot i) L.d) ∧
      (∀ j : Run L.d,
        tag L.d j * (∑ i : I × Bool, buy (L.slot i) * scores i (some j)) + prize j ≤
          G.charge * rush L.d (some j) + dotBill j + echoBill j) ∧
      (∀ j : Run L.d, dotBill j ≤ pulse L.d (some j) * (K * layoutBlemish L)) ∧
      (∀ j : Run L.d, echoBill j ≤ load L.d j ^ 2 * (L.cover + K * layoutError L θ)) ∧
      (∀ j : Run L.d, load L.d j ^ 2 * L.reward R χ ≤ prize j)

/-- Single-color (`clear` only) pre-receipt supply for untwisted environments
(`e.Untwisted`, where `e.flip = clear` identically). -/
structure PreSupplyClear (e : SeedEc.Env) : Prop where
  provide : ∀ G : Gear (e.r : ℝ),
    ∃ (R : Tracks (PatchUpperBalletAirV4.Air.airspace e) e.θ) (fuel overhead K : ℝ),
      0 ≤ fuel ∧ 0 ≤ overhead ∧
      ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
        L.Legal (PatchUpperBalletAirV4.Air.airspace e) →
        PreReceiptCert L G R clear fuel overhead K

/-- Dual-color (`clear` and non-rank `e.flip`) pre-receipt supply for twisted
environments (`¬ e.Untwisted`; the `L.d.rank = true` case under `e.flip = clear`
reuses the `clear` branch directly). -/
structure PreSupplyDual (e : SeedEc.Env) : Prop where
  provide : ∀ G : Gear (e.r : ℝ),
    ∃ (R : Tracks (PatchUpperBalletAirV4.Air.airspace e) e.θ) (fuel overhead K : ℝ),
      0 ≤ fuel ∧ 0 ≤ overhead ∧
      ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
        L.Legal (PatchUpperBalletAirV4.Air.airspace e) →
        PreReceiptCert L G R clear fuel overhead K ∧
        (L.d.rank = false → PreReceiptCert L G R e.flip fuel overhead K)

/-- Public task 1 (`OAI/Torque/Ballet/Run.lean`): exact V4 Ballet run theorem
(only remaining V4 Ballet pillar; `SweetBalletPerfV4` is already merged). -/
def CsBalletRunV4 : Prop :=
  SweetBalletRunV4

/-- Public task 2 (`Assembly/{BoxOffice,Tow,Bank,Tour,Airport,Clutch}.lean`):
packages any `PreReceiptCert` into raised-constant `net ∧ BankReceipt ∧ TourReceipt`
for a uniform `K' ≥ max K (max fuel (max G.charge (max (1000 * overhead) 3200)))`. -/
def CsPreReceiptStitch : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (fuel overhead K K' : ℝ),
    0 ≤ fuel → 0 ≤ overhead →
    K ≤ K' → fuel ≤ K' → G.charge ≤ K' → 1000 * overhead ≤ K' → 3200 ≤ K' →
    PreReceiptCert L G R χ fuel overhead K →
    ∃ scores : I × Bool → Reg L.d → ℝ,
      (∀ i : I × Bool, -(∑ j : Reg L.d, scores i j) ≤ K' * loss (L.slot i) L.d) ∧
      (∀ i : I × Bool, BankReceipt L G K' i (scores i none)) ∧
      (∀ j : Run L.d, TourReceipt L G R χ K' j (fun i => scores i (some j)))

/-- Public task 3 (`Assembly/Sink.lean` untwisted rank-1 slice):
single-color `clear` pre-receipt supply for all untwisted `e` with `e.r = 1`. -/
def CsClutchSupplyUntwistedR1 : Prop :=
  ∀ e : SeedEc.Env, e.Untwisted → e.r = 1 → PreSupplyClear e

/-- Public task 4 (`Assembly/Sink.lean` untwisted higher-rank slice):
single-color `clear` pre-receipt supply for all untwisted `e` with `2 ≤ e.r`. -/
def CsClutchSupplyUntwistedRGe2 : Prop :=
  ∀ e : SeedEc.Env, e.Untwisted → 2 ≤ e.r → PreSupplyClear e

/-- Public task 5 (`Assembly/Sink.lean` twisted rank-1 slice):
dual-color `clear` and non-rank `e.flip` pre-receipt supply for twisted `e` with `e.r = 1`. -/
def CsClutchSupplyTwistedR1 : Prop :=
  ∀ e : SeedEc.Env, ¬ e.Untwisted → e.r = 1 → PreSupplyDual e

/-- Public task 6 (`Assembly/Sink.lean` twisted higher-rank slice):
dual-color `clear` and non-rank `e.flip` pre-receipt supply for twisted `e` with `2 ≤ e.r`. -/
def CsClutchSupplyTwistedRGe2 : Prop :=
  ∀ e : SeedEc.Env, ¬ e.Untwisted → 2 ≤ e.r → PreSupplyDual e

/-- Public task 7 (`Assembly/Sink.lean` → `AirBudgetProducerProp` → `HwTestsProvider`):
connects `∀ e, ClutchGameSupply e` to `AirBudgetProducerProp` and `Frozen.HwTestsProvider`
given `AirBudgetDeliversCellTestsV4`. -/
def CsAirBudgetFromSupply : Prop :=
  (∀ e : SeedEc.Env, ClutchGameSupply e) →
    AirBudgetProducerProp ∧
    (PatchUpperBalletAirV4.Air.AirBudgetDeliversCellTestsV4 → Frozen.HwTestsProvider)

end Conjectures.Bsd.UpperClutchSinkV1

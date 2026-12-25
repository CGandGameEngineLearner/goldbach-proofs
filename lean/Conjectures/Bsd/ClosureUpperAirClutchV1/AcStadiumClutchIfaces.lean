import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1
import Conjectures.Bsd.ClosureUpperAirSqvfV1
import Conjectures.Bsd.UpperAbCabAirbudgetSink
import Conjectures.Bsd.ClosureUpperAirClutchV1.AcBoxOfficeIfaces
import Conjectures.Bsd.ClosureUpperAirClutchV1.AcBankTourIfaces

/-!
Pure signature-only interfaces for `OAI/NumberTheory/RankCircuits/Assembly/{Stadium,Airport,Clutch,Sink}.lean`
connecting `p367` (`ClosureUpperAirBudgetV1` + `UpperAbCabAirbudgetSink`) and `p379`
(`ClosureUpperAirSqvfV1`) directly to `AirClutchFamily` and `Frozen.RankUpperRational`.

Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirClutchV1.StadiumSink

open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.UpperAirClutchV1.BoxTowBank
open Conjectures.Bsd.UpperAirClutchV1.TourRace

/-- Pure real-valued dance quota certificate (mirror of `Assembly/Stadium.lean` `Quota`). -/
structure DanceQuota {J : Type*} (prem : ℝ) (gateVal rampVal jitterVal : J → ℝ) (k : ℝ) : Prop where
  gate : ∀ j, gateVal j ≤ k * prem
  ramp : ∀ j, rampVal j ≤ k * prem
  jitter : ∀ j, jitterVal j ≤ k * prem

/-- Pure real-valued per-layout game-strategy certificate supplying `net`, `BankReceipt`,
and `TourReceipt` for a single gear `G` and track set `R` (mirror of `Assembly/Clutch.lean`
combined with `Bank` and `Tour`). -/
structure ClutchGameSupply (e : Conjectures.Bsd.SeedEc.Env) : Prop where
  provide : ∀ G : Gear (e.r : ℝ),
    ∃ (R : Tracks (Conjectures.Bsd.PatchUpperBalletAirV4.Air.airspace e) e.θ)
      (fuel overhead K : ℝ),
      0 ≤ fuel ∧ 0 ≤ overhead ∧
      (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
        L.Legal (Conjectures.Bsd.PatchUpperBalletAirV4.Air.airspace e) →
        (∃ scores : I × Bool → Reg L.d → ℝ,
          (∀ i, -(∑ j : Reg L.d, scores i j) ≤ K * loss (L.slot i) L.d) ∧
          (∀ i, BankReceipt L G K i (scores i none)) ∧
          (∀ j : Run L.d, TourReceipt L G R clear K j (fun i => scores i (some j)))) ∧
        ((L.d.rank = true → e.flip = clear) →
          ∃ scores : I × Bool → Reg L.d → ℝ,
            (∀ i, -(∑ j : Reg L.d, scores i j) ≤ K * loss (L.slot i) L.d) ∧
            (∀ i, BankReceipt L G K i (scores i none)) ∧
            (∀ j : Run L.d, TourReceipt L G R e.flip K j (fun i => scores i (some j)))))

/-- Public task 7 (`Assembly/Stadium.lean` — `quota_mono` & exit-cost monotonicity):
monotonicity of `DanceQuota`, nonnegativity/positivity preservation of `max k wingK`,
and exit-loss monotonicity when raising `K₁ ≤ K₂`. -/
def AcStadiumQuotaMono : Prop :=
  (∀ {J : Type*} {prem k K : ℝ} {gateVal rampVal jitterVal : J → ℝ},
    0 ≤ prem → k ≤ K →
    DanceQuota prem gateVal rampVal jitterVal k →
    DanceQuota prem gateVal rampVal jitterVal K) ∧
  (∀ (k wingK overhead K : ℝ),
    1 ≤ K → 0 ≤ overhead →
    1 ≤ K + overhead ∧ k ≤ max k wingK ∧ wingK ≤ max k wingK) ∧
  (∀ (K₁ K₂ lossVal scoreExit : ℝ),
    K₁ ≤ K₂ → 0 ≤ lossVal →
    scoreExit ≤ K₁ * lossVal →
    scoreExit ≤ K₂ * lossVal)

/-- Public task 8 (`Assembly/Airport.lean` + `Assembly/Clutch.lean` — `Cab.lease` & `Clutch.launch`):
power-of-two lease scaling bound `1 ≤ 2 ^ r` and uniform constant `K'` raising for
`fuel`, `G.charge`, `1000 * overhead`, and `3200`. -/
def AcAirportLeaseCap : Prop :=
  (∀ (r : ℕ) (c : ℝ), 0 ≤ c →
    (1 : ℝ) ≤ (2 : ℝ) ^ r ∧ c ≤ (2 : ℝ) ^ r * c) ∧
  (∀ (K fuel charge overhead : ℝ),
    0 ≤ fuel → 0 ≤ overhead →
    ∃ K' : ℝ,
      1 ≤ K' ∧ K ≤ K' ∧ fuel ≤ K' ∧ charge ≤ K' ∧ 1000 * overhead ≤ K' ∧ 3200 ≤ K') ∧
  (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K K' : ℝ)
    (scores : I × Bool → Reg L.d → ℝ),
    K ≤ K' →
    (∀ i, 0 ≤ blemish (L.slot i)) →
    (∀ i, 0 ≤ loss (L.slot i) L.d) →
    (∀ i, 0 ≤ buy (L.slot i)) →
    (∀ j, 0 ≤ pulse L.d j) →
    0 ≤ layoutError L θ →
    (∀ i, -(∑ j : Reg L.d, scores i j) ≤ K * loss (L.slot i) L.d) →
    (∀ i, BankReceipt L G K i (scores i none)) →
    (∀ j : Run L.d, TourReceipt L G R χ K j (fun i => scores i (some j))) →
    LedgerCert L G R χ K' scores)

/-- Public task 9 (`Assembly/Sink.lean` + `Championship.lean` — exact endgame closure):
converts `ClutchGameSupply` directly into `UpperAirBudgetV1.LedgerAir.AirClutchFamily`,
invokes merged `UpperAbCabAirbudgetSink` to produce `AirBudgetProducerProp`, and
closes any target `T` implied by `AirBudgetProducerProp` (specifically
`Frozen.RankUpperRational` via `SubmitRankUpperDirect.lean`). -/
def AcAirClutchToRankUpper : Prop :=
  (∀ e : Conjectures.Bsd.SeedEc.Env, ClutchGameSupply e → AirClutchFamily e) ∧
  ((∀ e : Conjectures.Bsd.SeedEc.Env, ClutchGameSupply e) →
    Conjectures.Bsd.UpperSweetSpotV1.AirBudgetProducerProp) ∧
  (∀ {T : Prop},
    (Conjectures.Bsd.UpperSweetSpotV1.AirBudgetProducerProp → T) →
    (∀ e : Conjectures.Bsd.SeedEc.Env, ClutchGameSupply e) →
    T)

end Conjectures.Bsd.UpperAirClutchV1.StadiumSink

import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1
import Conjectures.Bsd.UpperAbCabAirbudgetSink
import Conjectures.Bsd.UpperAbLedgerClutchBudget
import Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureHwSupportNoLoss
import Conjectures.Bsd.ClosureStage2WindowFoundation.Stage2RecycleB
import Conjectures.Bsd.ClosureStage2WindowFoundation.Windows

/- SPDX-License-Identifier: Apache-2.0
   Original proofs and credits below. W33 grouped the modules and scoped their imports. -/

-- Stage2RecycleA/AirClutchIfaces.lean
section
/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 recycling pack A, module 1/4 (seat C11): self-contained source-inline copy of the
signature-only interfaces of the p421 reserve pack (`RankCircuits/Assembly/{BoxOffice,Tow,
Bank,Tour,Championship,Fairway,Stadium,Airport,Clutch,Sink}`): structures `BankReceipt`,
`TourReceipt`, `FairwayCert`, `DanceQuota`, `ClutchGameSupply` and the 9 task statements.

Copied from goldbach-official-mirror at a59f38bcb745ab54448585e607055e13c27b7194:
- `Conjectures/Bsd/ClosureUpperAirClutchV1/AcBoxOfficeIfaces.lean` (git blob bdff0ec68219d564957c64225b05e0f41fd0708f)
- `Conjectures/Bsd/ClosureUpperAirClutchV1/AcBankTourIfaces.lean` (git blob 708eab0cd01125d89dd546424e898cb77bd922ef)
- `Conjectures/Bsd/ClosureUpperAirClutchV1/AcStadiumClutchIfaces.lean` (git blob b9224f19a9736a73170ef065e629862d3dd113f0)

Namespace map (the only edit to copied code):
- `Conjectures.Bsd.UpperAirClutchV1.{BoxTowBank,TourRace,StadiumSink}` ->
  `Conjectures.Bsd.Stage2RecycleA.AirClutch.{BoxTowBank,TourRace,StadiumSink}`
- `Conjectures.Bsd.UpperAssemblyBalletV5.Pillars` -> `Conjectures.Bsd.Stage2RecycleA.Pillars`
- theorem `Conjectures.Bsd.<Name>` -> `Conjectures.Bsd.Stage2RecycleA.<Name>` (16 recycled names)
Zero theorems, zero lemmas, zero instances and zero proof bodies are declared here.
Depends only on Mathlib and the merged p367 modules `ClosureUpperAirBudgetV1` and
`UpperAbCabAirbudgetSink` (the same upstream context as the original files, minus the
carrier-prime pack itself).
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

-- Verbatim copy of mirror `Conjectures/Bsd/ClosureUpperAirClutchV1/AcBoxOfficeIfaces.lean` (blob bdff0ec68219d564957c64225b05e0f41fd0708f).
noncomputable section

namespace Conjectures.Bsd.Stage2RecycleA.AirClutch.BoxTowBank

open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

/-- Pure real-valued single-strip storage receipt (mirror of `Assembly/Bank.lean` `Bank`). -/
structure BankReceipt {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} (G : Gear r) (K : ℝ) (i : I × Bool) (scoreNone : ℝ) : Prop where
  wins :
    let q := L.slot i
    buy q * scoreNone ≤
      G.charge * rush L.d none + K * (blemish q + buy q * loss q L.d) -
        recipeEdge L.d G * q.mass

/-- Public task 1 (`Assembly/BoxOffice.lean` — `dot_cap`, `dot_bill`, `echo_bill`):
pure real-valued cell-blemish billing, summed register dot-bill, and echo-bill monotonicity. -/
def AcBoxOfficeBills : Prop :=
  (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    (j : Reg L.d) (i : I × Bool) (overhead K qBlem : ℝ),
    0 ≤ pulse L.d j →
    0 ≤ blemish (L.slot i) →
    0 ≤ overhead →
    1000 * overhead ≤ K →
    qBlem ≤ overhead * blemish (L.slot i) →
    1000 * (pulse L.d j * qBlem) ≤ pulse L.d j * (K * blemish (L.slot i))) ∧
  (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    (j : Reg L.d) (overhead K : ℝ) (qBlem : I × Bool → ℝ),
    0 ≤ pulse L.d j →
    (∀ i, 0 ≤ blemish (L.slot i)) →
    0 ≤ overhead →
    1000 * overhead ≤ K →
    (∀ i, qBlem i ≤ overhead * blemish (L.slot i)) →
    1000 * (pulse L.d j * ∑ i : I × Bool, qBlem i) ≤
      pulse L.d j * (K * layoutBlemish L)) ∧
  (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    (θ : Nat.Primes → ℝ) (j : Run L.d) (K : ℝ),
    0 ≤ layoutError L θ →
    3200 ≤ K →
    load L.d j ^ 2 * (L.cover + 3200 * layoutError L θ) ≤
      load L.d j ^ 2 * (L.cover + K * layoutError L θ))

/-- Public task 2 (`Assembly/Tow.lean` — solo recourse score split and rank/non-rank bound):
pure real-valued telescoping score decomposition and compensation inequality. -/
def AcTowRecourse : Prop :=
  (∀ (scoreRB tallyRA scoreAB : ℝ),
    scoreRB = tallyRA + scoreAB →
    ∀ (b : ℝ), 0 ≤ b →
    ∀ (bound1 bound2 : ℝ),
    b * tallyRA ≤ bound1 →
    scoreAB ≤ bound2 →
    b * scoreRB ≤ bound1 + b * bound2) ∧
  (∀ {r : ℝ} (G : Gear r) (d : Recipe) (q : Strip)
    (fuel lossVal scoreAB : ℝ),
    d.rank = false →
    0 ≤ fuel →
    0 ≤ lossVal →
    scoreAB = 0 →
    scoreAB ≤ -(recipeEdge d G * q.mass / buy q) + fuel * lossVal) ∧
  (∀ (q : Strip) (d : Recipe) (edgeVal fuel hor vol : ℝ),
    0 < buy q →
    0 < vol →
    buy q * (hor / vol) = q.mass →
    buy q * (-(edgeVal * (hor / vol)) + fuel * loss q d) =
      -(edgeVal * q.mass) + fuel * (buy q * loss q d))

/-- Public task 3 (`Assembly/Bank.lean` — `Clutch.bank_of` pure real-valued assembly):
combines a solo `gain` bound on `tallyRA` with a `Tow` recourse bound on `scoreAB`
to produce a `BankReceipt`. -/
def AcBankReceipt : Prop :=
  (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} (G : Gear r) (K fuel : ℝ) (i : I × Bool)
    (tallyRA scoreAB : ℝ),
    0 ≤ K →
    fuel ≤ K →
    0 ≤ blemish (L.slot i) →
    0 ≤ buy (L.slot i) →
    0 ≤ loss (L.slot i) L.d →
    buy (L.slot i) * tallyRA ≤
      G.charge * rush L.d none + pulse L.d none * (K * blemish (L.slot i)) →
    scoreAB ≤ -(recipeEdge L.d G * (L.slot i).mass / buy (L.slot i)) +
      fuel * loss (L.slot i) L.d →
    0 < buy (L.slot i) →
    BankReceipt L G K i (tallyRA + scoreAB)) ∧
  (∀ (K blemishVal buyLoss fuel : ℝ),
    0 ≤ K → 0 ≤ blemishVal → 0 ≤ buyLoss → fuel ≤ K →
    (1 / 4 : ℝ) * (K * blemishVal) + fuel * buyLoss ≤
      K * (blemishVal + buyLoss))

end Conjectures.Bsd.Stage2RecycleA.AirClutch.BoxTowBank

end

-- Verbatim copy of mirror `Conjectures/Bsd/ClosureUpperAirClutchV1/AcBankTourIfaces.lean` (blob 708eab0cd01125d89dd546424e898cb77bd922ef).
noncomputable section

namespace Conjectures.Bsd.Stage2RecycleA.AirClutch.TourRace

open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.Stage2RecycleA.AirClutch.BoxTowBank

/-- Pure real-valued single-run tour receipt (mirror of `Assembly/Tour.lean` `Tour`). -/
structure TourReceipt {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ)
    (j : Run L.d) (scoreRun : I × Bool → ℝ) : Prop where
  wins :
    tag L.d j * (∑ i : I × Bool, buy (L.slot i) * scoreRun i) ≤
      G.charge * rush L.d (some j) + pulse L.d (some j) * (K * layoutBlemish L) +
        load L.d j ^ 2 * (L.cover + K * layoutError L θ - L.reward R χ)

/-- Pure real-valued `Fairway` alignment certificate (mirror of `Assembly/Fairway.lean` `Valid`). -/
structure FairwayCert {ι : Type*} (δ : ℝ) (siteErr : ι → ℝ)
    (headNorm : ℝ) (lampNorm : ι → ℝ) (v : ℝ) : Prop where
  clear_err : ∀ i, siteErr i ≤ δ
  head_fit : headNorm ≤ v
  lamp_fit : ∀ i, lampNorm i ≤ v

/-- Public task 4 (`Assembly/Tour.lean` — `debit` and `Clutch.tour` bill aggregation):
subtracts a rewarded lower bound from a sum of capped bills to produce a `TourReceipt`. -/
def AcTourDebitPrize : Prop :=
  (∀ {x y s t : ℝ}, x + y ≤ s → t ≤ y → x ≤ s - t) ∧
  (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ)
    (j : Run L.d) (scoreRun : I × Bool → ℝ) (echoBill dotBill prize : ℝ),
    tag L.d j * (∑ i : I × Bool, buy (L.slot i) * scoreRun i) + prize ≤
      G.charge * rush L.d (some j) + dotBill + echoBill →
    dotBill ≤ pulse L.d (some j) * (K * layoutBlemish L) →
    echoBill ≤ load L.d j ^ 2 * (L.cover + K * layoutError L θ) →
    load L.d j ^ 2 * L.reward R χ ≤ prize →
    TourReceipt L G R χ K j scoreRun)

/-- Public task 5 (`Assembly/Championship.lean` — `Clutch.race → LedgerCert`):
assembles per-strip `net`, per-strip `BankReceipt`, and per-run `TourReceipt`
into an exact `UpperAirBudgetV1.LedgerAir.LedgerCert`. -/
def AcClutchRaceToLedger : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ)
    (scores : I × Bool → Reg L.d → ℝ),
    (∀ i : I × Bool, -(∑ j : Reg L.d, scores i j) ≤ K * loss (L.slot i) L.d) →
    (∀ i : I × Bool, BankReceipt L G K i (scores i none)) →
    (∀ j : Run L.d, TourReceipt L G R χ K j (fun i => scores i (some j))) →
    LedgerCert L G R χ K scores

/-- Public task 6 (`Assembly/Fairway.lean` — `alignment` & `Hoard.valid` bounds):
box monotonicity, finite-error clearing, global height nonnegativity, and
`FairwayCert` construction. -/
def AcFairwayAlignment : Prop :=
  (∀ {ι : Type*} (δ₁ δ₂ : ℝ) (siteErr : ι → ℝ) (headNorm : ℝ)
    (lampNorm : ι → ℝ) (v₁ v₂ : ℝ),
    δ₁ ≤ δ₂ → v₁ ≤ v₂ →
    FairwayCert δ₁ siteErr headNorm lampNorm v₁ →
    FairwayCert δ₂ siteErr headNorm lampNorm v₂) ∧
  (∀ {ι : Type*} (a b c d δ : ℝ) (f : ι → ℝ),
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    (∀ i, f i ≤ a + b + c + d) →
    a + b + c + d ≤ δ →
    ∀ i, f i ≤ δ) ∧
  (∀ {ι : Type*} [Fintype ι] (height : ι → ℝ) (B : ℝ),
    (∀ i, 0 ≤ height i) →
    (∀ i, height i ≤ B) →
    0 ≤ ∑ i : ι, height i ∧ ∑ i : ι, height i ≤ (Fintype.card ι : ℝ) * B)

end Conjectures.Bsd.Stage2RecycleA.AirClutch.TourRace

end

-- Verbatim copy of mirror `Conjectures/Bsd/ClosureUpperAirClutchV1/AcStadiumClutchIfaces.lean` (blob b9224f19a9736a73170ef065e629862d3dd113f0).
noncomputable section

namespace Conjectures.Bsd.Stage2RecycleA.AirClutch.StadiumSink

open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.Stage2RecycleA.AirClutch.BoxTowBank
open Conjectures.Bsd.Stage2RecycleA.AirClutch.TourRace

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

end Conjectures.Bsd.Stage2RecycleA.AirClutch.StadiumSink

end
end

-- Stage2RecycleA/AirClutchProofs.lean
section
/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 recycling pack A, module 3/4 (seat C11): the 9 merged p421 proofs, copied verbatim
against the inlined interfaces of module 1/4.

Copied from goldbach-official-mirror at a59f38bcb745ab54448585e607055e13c27b7194:
- `Conjectures/Bsd/UpperAcBoxOfficeBills.lean` (git blob 6a7b5ed4de62a12ca2f130700ce674e0b3c9d246)
- `Conjectures/Bsd/UpperAcTowRecourse.lean` (git blob 5c42f789f22ce2f9b596a02bb71ceffb6cc75087)
- `Conjectures/Bsd/UpperAcBankReceipt.lean` (git blob 19a68d1505ea47341d3a54076f047f8b2b76ce51)
- `Conjectures/Bsd/UpperAcTourDebitPrize.lean` (git blob cf16a8ce7825d9704d65351ae948216533d0005b)
- `Conjectures/Bsd/UpperAcClutchRaceToLedger.lean` (git blob aa7fb6e16fcb5a4ed00f678c5ca75d06dd6a1980)
- `Conjectures/Bsd/UpperAcFairwayAlignment.lean` (git blob f6a5226c44172a592a5b853a125d258c1b6cb888)
- `Conjectures/Bsd/UpperAcStadiumQuotaMono.lean` (git blob 16e28317521facdcb4f223d431046da6f93252d2)
- `Conjectures/Bsd/UpperAcAirportLeaseCap.lean` (git blob f38320e83ba335228e9c7a3fecbcb827ff5ec58b)
- `Conjectures/Bsd/UpperAcAirClutchToRankUpper.lean` (git blob 471cd4205ab8175fb24f430c651e415426764018)

Namespace map (the only edit to copied code):
- `Conjectures.Bsd.UpperAirClutchV1.{BoxTowBank,TourRace,StadiumSink}` ->
  `Conjectures.Bsd.Stage2RecycleA.AirClutch.{BoxTowBank,TourRace,StadiumSink}`
- `Conjectures.Bsd.UpperAssemblyBalletV5.Pillars` -> `Conjectures.Bsd.Stage2RecycleA.Pillars`
- theorem `Conjectures.Bsd.<Name>` -> `Conjectures.Bsd.Stage2RecycleA.<Name>` (16 recycled names)
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

-- [p421 1/9] verbatim copy of mirror `Conjectures/Bsd/UpperAcBoxOfficeBills.lean` (blob 6a7b5ed4de62a12ca2f130700ce674e0b3c9d246).
section

open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.Stage2RecycleA.UpperAcBoxOfficeBills :
    (Conjectures.Bsd.Stage2RecycleA.AirClutch.BoxTowBank.AcBoxOfficeBills) := by
  have cap (p b h K q : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b)
      (hk : 1000 * h ≤ K) (hq : q ≤ h * b) :
      1000 * (p * q) ≤ p * (K * b) := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hp
    calc
      1000 * q ≤ 1000 * (h * b) := mul_le_mul_of_nonneg_left hq (by norm_num)
      _ = (1000 * h) * b := (mul_assoc ..).symm
      _ ≤ K * b := mul_le_mul_of_nonneg_right hk hb
  refine ⟨?_, ?_, ?_⟩
  · intro I E _ _ L j i h K q hp hb _ hk hq
    exact cap _ _ _ _ _ hp hb hk hq
  · intro I E _ _ L j h K q hp hb _ hk hq
    unfold layoutBlemish
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => cap _ _ _ _ _ hp (hb i) hk (hq i)
  · intro I E _ _ L θ j K he hk
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk he)

end

-- [p421 2/9] verbatim copy of mirror `Conjectures/Bsd/UpperAcTowRecourse.lean` (blob 5c42f789f22ce2f9b596a02bb71ceffb6cc75087).
section

open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.Stage2RecycleA.UpperAcTowRecourse :
    (Conjectures.Bsd.Stage2RecycleA.AirClutch.BoxTowBank.AcTowRecourse) := by
  refine ⟨?_, ?_, ?_⟩
  · intro score tally rest h b hb cap limit ht hr
    rw [h, mul_add]
    exact add_le_add ht (mul_le_mul_of_nonneg_left hr hb)
  · intro r G d q fuel ℓ score hfalse hf hℓ hz
    simpa [hz, recipeEdge, hfalse] using mul_nonneg hf hℓ
  · intro q d edge fuel hor vol _ _ hmass
    rw [← hmass]
    ring

end

-- [p421 3/9] verbatim copy of mirror `Conjectures/Bsd/UpperAcBankReceipt.lean` (blob 19a68d1505ea47341d3a54076f047f8b2b76ce51).
section

open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.Stage2RecycleA.UpperAcBankReceipt :
    (Conjectures.Bsd.Stage2RecycleA.AirClutch.BoxTowBank.AcBankReceipt) := by
  have absorb (K B X f : ℝ) (hk : 0 ≤ K) (hb : 0 ≤ B) (hx : 0 ≤ X) (hf : f ≤ K) :
      (1 / 4 : ℝ) * (K * B) + f * X ≤ K * (B + X) := by
    rw [mul_add K]
    exact add_le_add (mul_le_of_le_one_left (mul_nonneg hk hb) (by norm_num))
      (mul_le_mul_of_nonneg_right hf hx)
  refine ⟨?_, absorb⟩
  intro I E _ _ L r G K fuel i tally score hk hf hb hbuy hl ht hs hpos
  constructor
  dsimp only
  rw [mul_add]
  have hscaled := mul_le_mul_of_nonneg_left hs hbuy
  rw [mul_add, mul_neg, mul_div_cancel₀ _ hpos.ne', mul_left_comm (buy (L.slot i)) fuel] at hscaled
  have hbudget := absorb K _ _ fuel hk hb (mul_nonneg hbuy hl) hf
  rw [pulse] at ht
  linarith only [ht, hscaled, hbudget]

end

-- [p421 4/9] verbatim copy of mirror `Conjectures/Bsd/UpperAcTourDebitPrize.lean` (blob cf16a8ce7825d9704d65351ae948216533d0005b).
section

theorem Conjectures.Bsd.Stage2RecycleA.UpperAcTourDebitPrize : (Conjectures.Bsd.Stage2RecycleA.AirClutch.TourRace.AcTourDebitPrize) := by
  constructor
  · intro x y s t h h'
    linarith
  · intro I E fi fe L r S θ G R χ K j a echo dot prize h hd he hp
    constructor
    rw [mul_sub]
    linarith only [h,hd,he,hp]

end

-- [p421 5/9] verbatim copy of mirror `Conjectures/Bsd/UpperAcClutchRaceToLedger.lean` (blob aa7fb6e16fcb5a4ed00f678c5ca75d06dd6a1980).
section

theorem Conjectures.Bsd.Stage2RecycleA.UpperAcClutchRaceToLedger : (Conjectures.Bsd.Stage2RecycleA.AirClutch.TourRace.AcClutchRaceToLedger) := by
  intro I E _ _ L r S θ G R χ K scores hnet hbank htour
  exact ⟨hnet, fun i => (hbank i).wins, fun j => (htour j).wins⟩

end

-- [p421 6/9] verbatim copy of mirror `Conjectures/Bsd/UpperAcFairwayAlignment.lean` (blob f6a5226c44172a592a5b853a125d258c1b6cb888).
section

theorem Conjectures.Bsd.Stage2RecycleA.UpperAcFairwayAlignment : (Conjectures.Bsd.Stage2RecycleA.AirClutch.TourRace.AcFairwayAlignment) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι δ₁ δ₂ siteErr headNorm lampNorm v₁ v₂ hδ hv h
    exact ⟨fun i => le_trans (h.clear_err i) hδ, le_trans h.head_fit hv,
      fun i => le_trans (h.lamp_fit i) hv⟩
  · intro ι a b c d δ f _ _ _ _ hf hs i
    exact le_trans (hf i) hs
  · intro ι _ height B h0 hB
    refine ⟨Finset.sum_nonneg (fun i _ => h0 i), ?_⟩
    have := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hB i)
    simpa [Finset.sum_const, nsmul_eq_mul] using this

end

-- [p421 7/9] verbatim copy of mirror `Conjectures/Bsd/UpperAcStadiumQuotaMono.lean` (blob 16e28317521facdcb4f223d431046da6f93252d2).
section

theorem Conjectures.Bsd.Stage2RecycleA.UpperAcStadiumQuotaMono : (Conjectures.Bsd.Stage2RecycleA.AirClutch.StadiumSink.AcStadiumQuotaMono) := by
  refine ⟨?_, ?_, ?_⟩
  · intro J prem k K g r t hp hk h
    have hm := mul_le_mul_of_nonneg_right hk hp
    exact ⟨fun j => (h.gate j).trans hm, fun j => (h.ramp j).trans hm,
      fun j => (h.jitter j).trans hm⟩
  · intro k w h K hK hh
    exact ⟨hK.trans (le_add_of_nonneg_right hh), le_max_left .., le_max_right ..⟩
  · intro a b l s h hl hs
    exact hs.trans (mul_le_mul_of_nonneg_right h hl)

end

-- [p421 8/9] verbatim copy of mirror `Conjectures/Bsd/UpperAcAirportLeaseCap.lean` (blob f38320e83ba335228e9c7a3fecbcb827ff5ec58b).
section

theorem Conjectures.Bsd.Stage2RecycleA.UpperAcAirportLeaseCap : (Conjectures.Bsd.Stage2RecycleA.AirClutch.StadiumSink.AcAirportLeaseCap) := by
  refine ⟨?_,?_,?_⟩
  · intro r c hc
    have hh : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    exact ⟨hh, by simpa using mul_le_mul_of_nonneg_right hh hc⟩
  · intro K fuel charge overhead hf hu
    refine ⟨|K| + fuel + |charge| + 1000 * overhead + 3200, ?_⟩
    have h := le_abs_self K
    have h' := le_abs_self charge
    have h0 := abs_nonneg K
    have h1 := abs_nonneg charge
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro I E fi fe L r S θ G R χ K K' scores hk _ _ _ _ _ net bank pay
    exact AirLaunch.raised (K := K)
      ⟨net, fun i => (bank i).wins, fun j => (pay j).wins⟩ hk

end

-- [p421 9/9] verbatim copy of mirror `Conjectures/Bsd/UpperAcAirClutchToRankUpper.lean` (blob 471cd4205ab8175fb24f430c651e415426764018).
section

open Conjectures.Bsd.Stage2RecycleA.AirClutch.StadiumSink
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.Stage2RecycleA.UpperAcAirClutchToRankUpper : (Conjectures.Bsd.Stage2RecycleA.AirClutch.StadiumSink.AcAirClutchToRankUpper) := by
  have bundle : ∀ e : Conjectures.Bsd.SeedEc.Env, ClutchGameSupply e → AirClutchFamily e := by
    intro e s
    constructor
    intro G
    obtain ⟨R,f,u,k,hf,hu,book⟩ := s.provide G
    refine ⟨R,f,u,k,hf,hu,?_⟩
    intro I E fi fe L h
    constructor
    · obtain ⟨a,net,bank,pay⟩ := (book L h).1
      exact ⟨a,net,fun i => (bank i).wins,fun j => (pay j).wins⟩
    · intro good
      obtain ⟨a,net,bank,pay⟩ := (book L h).2 good
      exact ⟨a,net,fun i => (bank i).wins,fun j => (pay j).wins⟩
  have sink : (∀ e : Conjectures.Bsd.SeedEc.Env, ClutchGameSupply e) →
      Conjectures.Bsd.UpperSweetSpotV1.AirBudgetProducerProp :=
    fun supply => Conjectures.Bsd.UpperAbCabAirbudgetSink.2.2 (fun e => bundle e (supply e))
  exact ⟨bundle,sink,fun forward supply => forward (sink supply)⟩

end
end

-- Stage2RecycleA/PillarsIfaces.lean
section
/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 recycling pack A, module 2/4 (seat C11): self-contained source-inline copy of the
7 pillar task statements of the p503 reserve pack (`Por/Motion`, `Echo/Audible`, `Pas/Long`,
`Pas/Pulse`, `Collision/Rich`, `Assembly/Championship`, `Assembly/Sink`) with the structures
`PorTableData` and `PasData`. The pack's Ballet run task (public task 1) and its Ballet
interface file are deliberately NOT copied.

Copied from goldbach-official-mirror at a59f38bcb745ab54448585e607055e13c27b7194:
- `Conjectures/Bsd/ClosureUpperAssemblyBalletV5/PillarsIfaces.lean` (git blob d5fad88b624569fc09fd048e39bfadc6753b23c1)

Namespace map (the only edit to copied code):
- `Conjectures.Bsd.UpperAirClutchV1.{BoxTowBank,TourRace,StadiumSink}` ->
  `Conjectures.Bsd.Stage2RecycleA.AirClutch.{BoxTowBank,TourRace,StadiumSink}`
- `Conjectures.Bsd.UpperAssemblyBalletV5.Pillars` -> `Conjectures.Bsd.Stage2RecycleA.Pillars`
- theorem `Conjectures.Bsd.<Name>` -> `Conjectures.Bsd.Stage2RecycleA.<Name>` (16 recycled names)
Zero theorems, zero lemmas, zero instances and zero proof bodies are declared here.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

-- Verbatim copy of mirror `Conjectures/Bsd/ClosureUpperAssemblyBalletV5/PillarsIfaces.lean` (blob d5fad88b624569fc09fd048e39bfadc6753b23c1).
noncomputable section

namespace Conjectures.Bsd.Stage2RecycleA.Pillars

open Filter
open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.Stage2RecycleA.AirClutch.BoxTowBank
open Conjectures.Bsd.Stage2RecycleA.AirClutch.TourRace
open Conjectures.Bsd.Stage2RecycleA.AirClutch.StadiumSink

/-! ## 2. `Por/Motion.lean` — Bridge, Table assembly, and Slow-filter motion -/

/-- Minimal abstract `Por.Table` pairing cold and hot stages. -/
structure PorTableData (Cold Hot : Type*) where
  cold : Cold
  hot : Hot

/-- Public task 2 (`Por/Motion.lean`): `Bridge.passes`, `Take.table` assembly,
and nested `∀ᶠ ξ in Slow, ∀ᶠ ε in Slow` existence of `PorTableData`. -/
def PorBridgeTable : Prop :=
  (∀ {Epi Seen : Prop}, Epi → (Epi → Seen) → Epi ∧ Seen) ∧
  (∀ {Cold Hot : Type*}, Cold → Hot → Nonempty (PorTableData Cold Hot)) ∧
  (∀ {α : Type} {Slow : Filter α} {Cold Hot : Type*}
    {Take : α → α → Type}
    (_mkCold : ∀ _ξ _ε, Take _ξ _ε → Cold)
    (_mkHot : ∀ _ξ _ε, Take _ξ _ε → Hot),
    (∀ᶠ ξ in Slow, ∀ᶠ ε in Slow, Nonempty (Take ξ ε)) →
    ∀ᶠ ξ in Slow, ∀ᶠ ε in Slow, Nonempty (PorTableData Cold Hot))

/-! ## 3. `Echo/Audible.lean` — `Flash.perform` swell-filter & `resonance` -/

/-- Public task 3 (`Echo/Audible.lean`): lifts pointwise `Swell`-eventual
illumination over a finite `I` into uniform `Ideal ∧ ∀ᶠ b in Swell, Echo`. -/
def EchoFlashResonance : Prop :=
  ∀ {I : Type} [Fintype I] {α : Type} {Swell : Filter α}
    {Illum : I → α → Prop} {Ideal : Prop} {Echo : α → Prop},
    (∀ i : I, ∀ᶠ q in Swell, Illum i q) →
    (∀ q : α, (∀ i : I, Illum i q) → Ideal ∧ ∀ᶠ b in Swell, Echo b) →
    Swell.NeBot →
    Ideal ∧ ∀ᶠ b in Swell, Echo b

/-! ## 4. `Pas/Long.lean` — `diagonalize`, `portEnd`, and `PAS` laws -/

/-- Abstract `PAS` interface matching `OAI/NumberTheory/RankCircuits/Pas/Long.lean`. -/
structure PasData (Slot Param Flag : Type*) where
  orbit : Slot → Param → Flag
  lamp : Slot → Param → Flag
  d : Flag → Flag → ℝ
  compose : ∀ s q r, d (orbit s q) (orbit s r) = d (lamp s q) (lamp s r)
  upper : ∀ s q r, d (orbit s q) (orbit s r) ≤ d (orbit s q) (lamp s r) + d (lamp s r) (orbit s r)

/-- Public task 4 (`Pas/Long.lean`): metric congruence (`diagonalize`),
`portEnd` existential lifting, and `PAS` triangle/upper-bound laws. -/
def PasLongDiagBounds : Prop :=
  (∀ {Flag : Type} (d : Flag → Flag → ℝ)
    (sym : ∀ a b, d a b = d b a)
    (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (a b c : Flag) (δ : ℝ),
    d a b ≤ δ → d b c ≤ δ → d a c ≤ 2 * δ) ∧
  (∀ {S Q : Type} {Good : S → Prop} {Match : S → Q → Prop},
    (∀ s, Good s → ∃ q, Match s q) →
    ∀ s, Good s → ∃ q, Match s q) ∧
  (∀ {Slot Param Flag : Type} (P : PasData Slot Param Flag) (s : Slot) (q r : Param),
    P.d (P.lamp s q) (P.lamp s r) ≤
      P.d (P.orbit s q) (P.lamp s r) + P.d (P.lamp s r) (P.orbit s r))

/-! ## 5. `Pas/Pulse.lean` — `beatStep`, `hum_strike` cancellation & `rise` -/

/-- Public task 5 (`Pas/Pulse.lean`): `beatStep w j = tick / w (-j)` satisfies
positivity, `hum_strike` argument cancellation `(b * beatStep w j) * w (-j) = b * tick`,
and geometric step-rise `beatStep w (j + 1) = s * beatStep w j`. -/
def PasPulseBeatPitch : Prop :=
  (∀ {tick : ℝ} {w : ℤ → ℝ} {j : ℤ} {b : ℝ},
    0 < tick → (∀ n, 0 < w n) →
    let beatStep := fun k : ℤ => tick / w (-k)
    0 < beatStep j ∧
    (b * beatStep j) * w (-j) = b * tick ∧
    (∀ s : ℝ, s ≠ 0 → (∀ n, w (n + 1) = s * w n) →
      beatStep (j + 1) = s * beatStep j)) ∧
  (∀ {C x v : ℝ}, 0 ≤ C → 0 ≤ v → v ≤ C * |x| → v ≤ C * |x|)

/-! ## 6. `Collision/Rich.lean` — `Compass.rich` finite layout assembly -/

/-- Public task 6 (`Collision/Rich.lean`): stitches `Bandpass`, `ticketed`,
`takes`, and `demonstrated` over any `Layout.Legal` into the `Rich` conclusion. -/
def CollRichTicketStitch : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (L : Layout I E) (leg : L.Legal S)
    {Ticket : E → Prop} {Takes : Prop} {Demo : I → Prop},
    ((∀ i : I × Bool, L.d.rank = true → (L.slot i).σ = 1) →
      ∀ e : E, Ticket e) →
    ((∀ e : E, Ticket e) → Takes) →
    (∀ i : I, L.ret.Pair (L.slot (i, false)) (L.slot (i, true)) → Demo i) →
    Takes ∧ ∀ i : I, Demo i

/-! ## 7. `Assembly/Championship.lean` — `Clutch.race` & `Clutch.budget` -/

/-- Public task 7 (`Assembly/Championship.lean`): assembles `bank`, `tour`,
`net`, and `UpperAbLedgerClutchBudget` into `LedgerCert` and `Budget G R χ (1024 * K)`. -/
def AsmClutchRaceBudget : Prop :=
  ∀ {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ),
    0 < r → G.charge ≤ K →
    (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
      L.Legal S → (L.d.rank = true → χ = clear) →
      ∃ scores : I × Bool → Reg L.d → ℝ,
        (∀ i, -(∑ j : Reg L.d, scores i j) ≤ K * loss (L.slot i) L.d) ∧
        (∀ i, BankReceipt L G K i (scores i none)) ∧
        (∀ j : Run L.d, TourReceipt L G R χ K j (fun i => scores i (some j)))) →
    Budget G R χ (1024 * K)

/-! ## 8. `Assembly/Sink.lean` — `Cab.airBudget` filter & launch stitch -/

/-- Public task 8 (`Assembly/Sink.lean`): stitches `Por.motion`, `Echo.resonance`,
and `Clutch.launch` (`ClutchCert` → `Budget (1024 * K)`) into `AirBudgetV4 e`. -/
def AsmCabAirBudgetStitch : Prop :=
  ∀ (e : Conjectures.Bsd.SeedEc.Env)
    {α : Type} {Slow : Filter α}
    (PorOk : α → α → Prop),
    Slow.NeBot →
    (∀ᶠ ξ in Slow, ∀ᶠ ε in Slow, PorOk ξ ε) →
    (∀ (G : Gear (e.r : ℝ)) (ξ ε : α), PorOk ξ ε →
      ∃ (R : Tracks (Conjectures.Bsd.PatchUpperBalletAirV4.Air.airspace e) e.θ)
        (fuel overhead K : ℝ),
        0 ≤ fuel ∧ 0 ≤ overhead ∧
        ClutchCert G R clear fuel overhead K ∧
        ClutchCert G R e.flip fuel overhead K) →
    Conjectures.Bsd.PatchUpperBalletAirV4.Air.AirBudgetV4 e

end Conjectures.Bsd.Stage2RecycleA.Pillars

end
end

-- Stage2RecycleA/PillarsProofs.lean
section
/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 recycling pack A, module 4/4 (seat C11): the 7 merged p503 pillar proofs, copied
verbatim against the inlined interfaces of modules 1/4 and 2/4 (the Ballet run proof of
that pack is excluded).

Copied from goldbach-official-mirror at a59f38bcb745ab54448585e607055e13c27b7194:
- `Conjectures/Bsd/UpperPorBridgeAndTable.lean` (git blob 227a0ab237c831f9aa59c0036fab218a7db279ed)
- `Conjectures/Bsd/UpperEchoFlashResonance.lean` (git blob b94dbb05efb719c98d9140f586bec5e6671e282a)
- `Conjectures/Bsd/UpperPasLongDiagBounds.lean` (git blob b16404dce9d96ef98c55a7418edeccd40c884683)
- `Conjectures/Bsd/UpperPasPulseBeatPitch.lean` (git blob 00fe0739b776bab76b2ce649e9c0dce28548cb41)
- `Conjectures/Bsd/UpperCollRichTicketStitch.lean` (git blob b1ef271c0d84e3bbdbae9e1fb4a23645b1d4a8b7)
- `Conjectures/Bsd/UpperAsmClutchRaceBudget.lean` (git blob 081d773c1809dfad7c6b783806e96db0ca9bb42b)
- `Conjectures/Bsd/UpperAsmCabAirbudgetStitch.lean` (git blob 436fef32dcc37980251bb4b8da614bb402b86b2d)

Namespace map (the only edit to copied code):
- `Conjectures.Bsd.UpperAirClutchV1.{BoxTowBank,TourRace,StadiumSink}` ->
  `Conjectures.Bsd.Stage2RecycleA.AirClutch.{BoxTowBank,TourRace,StadiumSink}`
- `Conjectures.Bsd.UpperAssemblyBalletV5.Pillars` -> `Conjectures.Bsd.Stage2RecycleA.Pillars`
- theorem `Conjectures.Bsd.<Name>` -> `Conjectures.Bsd.Stage2RecycleA.<Name>` (16 recycled names)
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

-- [p503 1/7] verbatim copy of mirror `Conjectures/Bsd/UpperPorBridgeAndTable.lean` (blob 227a0ab237c831f9aa59c0036fab218a7db279ed).
section

theorem Conjectures.Bsd.Stage2RecycleA.UpperPorBridgeAndTable : (Conjectures.Bsd.Stage2RecycleA.Pillars.PorBridgeTable) := by
  refine ⟨fun h see => ⟨h, see h⟩, fun cold hot => ⟨⟨cold, hot⟩⟩, ?_⟩
  intro α slow Cold Hot Take cold hot h
  refine h.mono fun ξ hξ => hξ.mono fun ε hε => ?_
  obtain ⟨t⟩ := hε
  exact ⟨⟨cold ξ ε t, hot ξ ε t⟩⟩

end

-- [p503 2/7] verbatim copy of mirror `Conjectures/Bsd/UpperEchoFlashResonance.lean` (blob b94dbb05efb719c98d9140f586bec5e6671e282a).
section

theorem Conjectures.Bsd.Stage2RecycleA.UpperEchoFlashResonance : (Conjectures.Bsd.Stage2RecycleA.Pillars.EchoFlashResonance) := by
  intro I _ α Swell Illum Ideal Echo hIllum hRes hNe
  letI : Swell.NeBot := hNe
  obtain ⟨q, hq⟩ := ((Filter.eventually_all (p := Illum)).mpr hIllum).exists
  exact hRes q hq

end

-- [p503 3/7] verbatim copy of mirror `Conjectures/Bsd/UpperPasLongDiagBounds.lean` (blob b16404dce9d96ef98c55a7418edeccd40c884683).
noncomputable section

open Conjectures.Bsd.Stage2RecycleA.Pillars

theorem Conjectures.Bsd.Stage2RecycleA.UpperPasLongDiagBounds :
    Conjectures.Bsd.Stage2RecycleA.Pillars.PasLongDiagBounds := by
  refine ⟨?_, ?_, ?_⟩
  · intro Flag d sym tri a b c δ h1 h2
    linarith [tri a b c, h1, h2]
  · intro S Q Good Match h s hs
    exact h s hs
  · intro Slot Param Flag P s q r
    rw [← P.compose s q r]
    exact P.upper s q r

end

-- [p503 4/7] verbatim copy of mirror `Conjectures/Bsd/UpperPasPulseBeatPitch.lean` (blob 00fe0739b776bab76b2ce649e9c0dce28548cb41).
section

open Conjectures.Bsd.Stage2RecycleA.Pillars

theorem Conjectures.Bsd.Stage2RecycleA.UpperPasPulseBeatPitch : (Conjectures.Bsd.Stage2RecycleA.Pillars.PasPulseBeatPitch) := by
  constructor
  · intro tick w j b hpos hw
    dsimp only
    constructor
    · exact div_pos hpos (hw (-j))
    constructor
    · have hwne : w (-j) ≠ 0 := ne_of_gt (hw (-j))
      field_simp [hwne]
    · intro s hs hgeo
      have h1 := hgeo (-(j+1))
      have hneg : -(j+1) + 1 = -j := by ring
      rw [hneg] at h1
      have hwne : w (-(j+1)) ≠ 0 := ne_of_gt (hw _)
      rw [h1]
      field_simp [hs, hwne]
  · intro C x v hC hv h
    exact h

end

-- [p503 5/7] verbatim copy of mirror `Conjectures/Bsd/UpperCollRichTicketStitch.lean` (blob b1ef271c0d84e3bbdbae9e1fb4a23645b1d4a8b7).
noncomputable section

open Conjectures.Bsd.Stage2RecycleA.Pillars

theorem Conjectures.Bsd.Stage2RecycleA.UpperCollRichTicketStitch :
    (Conjectures.Bsd.Stage2RecycleA.Pillars.CollRichTicketStitch) := by
  intro I E _ _ S θ L leg Ticket Takes Demo h1 h2 h3
  constructor
  · apply h2
    apply h1
    intro i hrank
    exact (leg.rank hrank).2 i
  · intro i
    exact h3 i (leg.pairs i)

end

-- [p503 6/7] verbatim copy of mirror `Conjectures/Bsd/UpperAsmClutchRaceBudget.lean` (blob 081d773c1809dfad7c6b783806e96db0ca9bb42b).
noncomputable section

open Conjectures.Bsd.Stage2RecycleA.Pillars

theorem Conjectures.Bsd.Stage2RecycleA.UpperAsmClutchRaceBudget :
    Conjectures.Bsd.Stage2RecycleA.Pillars.AsmClutchRaceBudget := by
  intro r S θ G R χ K hr hcharge h I E _ _ L leg hrank
  obtain ⟨scores, hnet, hbank, htour⟩ := h L leg hrank
  have hledger : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores :=
    Conjectures.Bsd.Stage2RecycleA.UpperAcClutchRaceToLedger L G R χ K scores hnet hbank htour
  exact Conjectures.Bsd.UpperAbLedgerClutchBudget.2.2 L G R χ K scores hr hcharge hledger

end

-- [p503 7/7] verbatim copy of mirror `Conjectures/Bsd/UpperAsmCabAirbudgetStitch.lean` (blob 436fef32dcc37980251bb4b8da614bb402b86b2d).
noncomputable section

open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.Stage2RecycleA.UpperAsmCabAirbudgetStitch :
    (Conjectures.Bsd.Stage2RecycleA.Pillars.AsmCabAirBudgetStitch) := by
  intro e α Slow PorOk hne hpor hclut
  haveI : Slow.NeBot := hne
  obtain ⟨ξ, hξ⟩ := Filter.Eventually.exists (f := Slow) hpor
  obtain ⟨ε, hε⟩ := Filter.Eventually.exists (f := Slow) hξ
  have fam : AirClutchFamily e := by
    refine ⟨fun G => ?_⟩
    obtain ⟨R, fuel, overhead, K, hf, hu, ccl, cfl⟩ := hclut G ξ ε hε
    refine ⟨R, fuel, overhead, K, hf, hu, ?_⟩
    intro I E _ _ L hL
    exact ⟨ccl.ledger L hL (fun _ => rfl), fun hd => cfl.ledger L hL hd⟩
  exact Conjectures.Bsd.UpperAbCabAirbudgetSink.2.1 e fam

end
end

-- Bsd/Stage2Balance.lean
section
/- SPDX-License-Identifier: Apache-2.0
   The finite signed transportation problem inside the actual ledger.
   No nonnegativity is imposed on the register scores in LedgerCert. -/
noncomputable section
namespace Conjectures.Bsd.W29

open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem signed_table {B J : Type} [Fintype B] [Fintype J] [Nonempty B] [Nonempty J]
    (d : B → ℝ) (c : J → ℝ) (h : ∑ i, d i ≤ ∑ j, c j) :
    ∃ w : B → J → ℝ, (∀ i, ∑ j, w i j = d i) ∧ (∀ j, ∑ i, w i j ≤ c j) := by
  let m : ℝ := Fintype.card B
  let n : ℝ := Fintype.card J
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let C := ∑ j, c j
  let w (i : B) (j : J) := d i / n + (c j - C / n) / m
  refine ⟨w, ?_, ?_⟩
  · intro i
    unfold w
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    change n * (d i / n) + (C - n * (C / n)) / m = d i
    rw [mul_div_cancel₀ _ hn.ne', mul_div_cancel₀ _ hn.ne', sub_self, zero_div, add_zero]
  · intro j
    unfold w
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    change (∑ i, d i) / n + m * ((c j - C / n) / m) ≤ c j
    rw [mul_div_cancel₀ _ hm.ne']
    exact (add_le_add_left (div_le_div_of_nonneg_right h hn.le) _).trans_eq
      (by unfold C; ring)

variable {I E : Type} [Fintype I] [Fintype E] {A : Set Nat.Primes}
    {θ : Nat.Primes → ℝ} {ρ : ℝ}

def bankLimit (L : Layout I E) (G : Gear ρ) (k : ℝ) (i : I × Bool) : ℝ :=
  let q := L.slot i
  G.charge * rush L.d none + k * (blemish q + buy q * loss q L.d) -
    recipeEdge L.d G * q.mass

def need (L : Layout I E) (G : Gear ρ) (k : ℝ) (i : I × Bool) : ℝ :=
  - (buy (L.slot i) * (k * loss (L.slot i) L.d)) - bankLimit L G k i

def capacity (L : Layout I E) (G : Gear ρ) (R : Tracks A θ) (χ : Color)
    (k : ℝ) (j : Run L.d) : ℝ :=
  (G.charge * rush L.d (some j) + pulse L.d (some j) * (k * layoutBlemish L) +
    load L.d j ^ 2 * (L.cover + k * layoutError L θ - L.reward R χ)) / tag L.d j

def Balance (L : Layout I E) (G : Gear ρ) (R : Tracks A θ) (χ : Color) (k : ℝ) : Prop :=
  ∑ i, need L G k i ≤ ∑ j, capacity L G R χ k j

private theorem buy_pos (q : Strip) : 0 < buy q :=
  mul_pos (mul_pos q.weight q.s_pos) q.pos

private theorem tag_pos (d : Recipe) (j : Run d) : 0 < tag d j := by
  unfold tag
  positivity

theorem balance_of_cert (L : Layout I E) (G : Gear ρ) (R : Tracks A θ)
    (χ : Color) (k : ℝ) (s : I × Bool → Reg L.d → ℝ)
    (cert : LedgerCert L G R χ k s) : Balance L G R χ k := by
  unfold Balance
  calc
    _ ≤ ∑ i, ∑ j : Run L.d, buy (L.slot i) * s i (some j) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hn := cert.net i
      rw [Fintype.sum_option] at hn
      have hb : buy (L.slot i) * s i none ≤ bankLimit L G k i := cert.bank i
      rw [← Finset.mul_sum]
      unfold need
      linarith only [hb, mul_le_mul_of_nonneg_left hn (buy_pos (L.slot i)).le]
    _ = _ := Finset.sum_comm
    _ ≤ ∑ j, capacity L G R χ k j := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold capacity
      rw [le_div_iff₀ (tag_pos _ _), mul_comm]
      exact cert.pay j

theorem cert_of_balance [Nonempty I] (L : Layout I E) (G : Gear ρ) (R : Tracks A θ)
    (χ : Color) (k : ℝ) (b : Balance L G R χ k) :
    ∃ s, LedgerCert L G R χ k s := by
  have : Nonempty (Run L.d) := ⟨⟨0, L.d.pos⟩⟩
  obtain ⟨w, rows, cols⟩ := signed_table (need L G k) (capacity L G R χ k) b
  let s (i : I × Bool) (j : Reg L.d) : ℝ :=
    (match j with
    | none => bankLimit L G k i
    | some u => w i u) / buy (L.slot i)
  have bank (i : I × Bool) : buy (L.slot i) * s i none = bankLimit L G k i :=
    mul_div_cancel₀ _ (buy_pos _).ne'
  have run (i : I × Bool) (j : Run L.d) : buy (L.slot i) * s i (some j) = w i j :=
    mul_div_cancel₀ _ (buy_pos _).ne'
  refine ⟨s, ?_, fun i => (bank i).le, ?_⟩
  · intro i
    rw [Fintype.sum_option]
    apply (mul_le_mul_iff_right₀ (buy_pos (L.slot i))).mp
    rw [mul_neg, mul_add, bank, Finset.mul_sum, Finset.sum_congr rfl (fun j _ => run i j), rows]
    unfold need
    exact le_of_eq (by ring)
  · intro j
    rw [Finset.sum_congr rfl (fun i _ => run i j)]
    have col := cols j
    unfold capacity at col
    rw [le_div_iff₀ (tag_pos _ _), mul_comm] at col
    exact col

end Conjectures.Bsd.W29

open OAI.NumberTheory.RankCircuits.Assembly Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir Conjectures.Bsd.W29

/-- Exact criterion for a finite ledger with at least one slot. -/
theorem Conjectures.Bsd.Stage2Balance {I E : Type} [Fintype I] [Fintype E] [Nonempty I]
    {A : Set Nat.Primes} {θ : Nat.Primes → ℝ} {ρ : ℝ}
    (L : Layout I E) (G : Gear ρ) (R : Tracks A θ) (χ : Color) (k : ℝ) :
    (∃ s, LedgerCert L G R χ k s) ↔ Balance L G R χ k :=
  ⟨fun ⟨s,h⟩ => balance_of_cert L G R χ k s h, cert_of_balance L G R χ k⟩
end
end

-- Bsd/Stage2Ledger.lean
section
/- SPDX-License-Identifier: Apache-2.0
   Optional adapter for C12 receipts, using the actual merged p367 LedgerCert.
   Only the clear-colour ledger is used. All signs of the prices and error
   terms are proved here for arbitrary strips. See openai/math
   25d68c071b4859f800ddbe07a3d51f37830104d2, Assembly/Bank, Assembly/Clutch,
   and goldbach-proofs 2d64e3328556d68d871e4b17370b919dae6abd12,
   UpperAbLedgerClutchBudget (the moment argument). -/
namespace Conjectures.Bsd.W29

open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.Stage2RecycleB
open Conjectures.Bsd.Stage2RecycleB.BoxTowBank
open Conjectures.Bsd.Stage2RecycleB.TourRace

variable {I E : Type} [Fintype I] [Fintype E] {A : Set Nat.Primes}
    {θ : Nat.Primes → ℝ} {ρ : ℝ}

private theorem signs (q : Strip) (d : Recipe) :
    0 ≤ blemish q ∧ 0 < buy q ∧ 0 ≤ loss q d := by
  have hl := q.pos
  have hs := q.s_pos
  have hb : 0 < q.b := lt_of_lt_of_le zero_lt_one q.bank_one
  have hw := q.weight
  have hη := d.jitter
  have hn := d.casts
  have hx : 0 ≤ invWidth q := by
    unfold invWidth Strip.s
    exact sub_nonneg.mpr (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith)))
  have hb₁ : 0 ≤ Real.log (2 / q.ℓ) :=
    Real.log_nonneg ((one_le_div hl).mpr (by linarith [q.short]))
  have htax : 0 ≤ q.taxLog d := by
    apply Real.log_nonneg
    apply (one_le_div (by positivity)).mpr
    have := mul_le_mul d.small q.short hl.le (by norm_num)
    linarith
  refine ⟨mul_nonneg (mul_nonneg q.amp_pos.le (mul_nonneg q.amp_pos.le hx)) hb₁,
    mul_pos (mul_pos hw hs) hl, ?_⟩
  unfold loss store premium Strip.tail
  have := q.amp_pos
  positivity

private theorem error_sign (L : Layout I E) (θ : Nat.Primes → ℝ) :
    0 ≤ layoutError L θ := by
  have hm (a : ℝ) : 0 ≤ L.moment a := by
    unfold Layout.moment
    refine Finset.sum_nonneg fun i _ => ?_
    unfold Strip.moment
    apply MeasureTheory.integral_nonneg
    intro x
    have hb := lt_of_lt_of_le zero_lt_one (L.slot i).bank_one
    have hw := (L.slot i).weight
    change 0 ≤ (L.slot i).f x * (L.slot i).bankAt x * Real.exp (a * x)
    unfold Strip.f Strip.bankAt
    positivity
  exact mul_nonneg (L.ret.error_nonneg L.d θ) (mul_nonneg (hm _) (hm _))

/-- Concrete tally and recourse estimates are sufficient at the bank.
    No assumption on the value of the pulse is needed. -/
theorem bank_of_split (L : Layout I E) (G : Gear ρ) (K₀ fuel : ℝ)
    (i : I × Bool) (a b : ℝ) (hk : 3200 ≤ K₀) (hf : fuel ≤ K₀)
    (ht : buy (L.slot i) * a ≤
        G.charge * rush L.d none + (3 / 4 : ℝ) * (K₀ * blemish (L.slot i)))
    (hs : b ≤ -(recipeEdge L.d G * (L.slot i).mass / buy (L.slot i)) +
        fuel * loss (L.slot i) L.d) : BankReceipt L G K₀ i (a+b) := by
  have q := signs (L.slot i) L.d
  exact UpperAsmCoreBankApplicable L G K₀ fuel i a b hk hf q.1 q.2.1 q.2.2 ht hs

/-- Raise the constant after the scores have been produced. -/
theorem bound_of_receipts (L : Layout I E) (G : Gear ρ)
    (R : Tracks A θ) (k k' : ℝ) (scores : I × Bool → Reg L.d → ℝ)
    (hr : 0 < ρ) (hk : k ≤ k') (hg : G.charge ≤ k')
    (net : ∀ i, -(∑ j : Reg L.d, scores i j) ≤ k * loss (L.slot i) L.d)
    (bank : ∀ i, BankReceipt L G k i (scores i none))
    (tour : ∀ j : Run L.d, TourReceipt L G R clear k j (fun i => scores i (some j))) :
    L.Bound G R clear (1024 * k') := by
  have hp (j : Reg L.d) : 0 ≤ pulse L.d j := by
    cases j with
    | none => norm_num [pulse]
    | some j => unfold pulse load tag; positivity
  have cert := UpperAsmCoreClutchV1.2.2 L G R clear k k' scores hk
    (fun i => (signs (L.slot i) L.d).1) (fun i => (signs (L.slot i) L.d).2.2)
    (fun i => (signs (L.slot i) L.d).2.1.le) hp (error_sign L θ) net bank tour
  exact UpperAbLedgerClutchBudget.2.2 L G R clear k' scores hr hg cert

/-- One clear-colour ledger per environment, with no requirement
    that k dominate the charge, and no universal gear quantifier. -/
def OneLedger : Prop :=
  ∀ e : SeedEc.Env, e.Untwisted →
    ∃ (A : Set Nat.Primes) (ρ : ℝ) (G : Gear ρ) (R : Tracks A e.θ) (k : ℝ),
      Aᶜ.Finite ∧ 0 < ρ ∧ G.charge - 4*G.g < -2 * ((e.r : ℝ) - 1) ∧
      ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E), L.Legal A →
        ∃ scores, LedgerCert L G R clear k scores

theorem oneBudget_of_ledger (h : OneLedger) : OneBudget := by
  intro e hu
  obtain ⟨A,ρ,G,R,k,hA,hr,hg,led⟩ := h e hu
  obtain ⟨k',h1,hle,_,hcharge,_,_⟩ :=
    UpperAsmCoreClutchV1.2.1 k 0 G.charge 0 le_rfl le_rfl
  refine ⟨A,ρ,G,R,1024*k',hA,hr,by linarith only [h1],hg,?_⟩
  intro I E instI instE L hL _
  obtain ⟨s,cert⟩ := led L hL
  exact bound_of_receipts L G R k k' s hr hle hcharge cert.net
    (fun i => ⟨cert.bank i⟩) (fun j => ⟨cert.pay j⟩)

/-- Take just one gear from each untwisted family and keep only its clear ledger. -/
theorem ledger_of_clutch
    (supply : ∀ e : SeedEc.Env, e.Untwisted → AirClutchFamily e) : OneLedger := by
  intro e hu
  have hr : 0 < (e.r : ℝ) := Nat.cast_pos.mpr e.r_pos
  obtain ⟨G,hg⟩ := Gear.choose hr (sub_lt_self (e.r : ℝ) zero_lt_one)
  obtain ⟨R,_,_,k,_,_,cert⟩ := (supply e hu).provide G
  refine ⟨(e.bad : Set Nat.Primes)ᶜ, e.r, G, R, k, by simp, hr, hg, ?_⟩
  intro I E instI instE L hL
  exact (cert L hL).1

end Conjectures.Bsd.W29

open Conjectures.Bsd.W29 in
theorem Conjectures.Bsd.Stage2Ledger (h : OneLedger) : Core ∧ Full :=
  endpoints_of_one_budget (oneBudget_of_ledger h)
end

-- Bsd/Stage2Local.lean
section
/- SPDX-License-Identifier: Apache-2.0
   A scalar estimate with a linearly growing allowance. Gear and scale
   can be chosen separately for each normalized finite picture. -/
namespace Conjectures.Bsd.W29

open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Filter

variable {I : Type} [Fintype I] {A : Set Nat.Primes} {θ : Nat.Primes → ℝ}
  {S : Scene} {d : Recipe} {U D c : ℝ}

/-- The empty-index exception to signed_table never arises. -/
theorem slots (P : Picture I A) (hm : P.M = P.S.target P.d) : Nonempty P.StripIdx := by
  have h : 0 < P.M := by rw [hm]; exact lt_of_lt_of_le zero_lt_one (P.S.target_lb P.d)
  unfold Picture.M at h
  obtain ⟨i,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨t,_⟩ := Tile.cover P.S.P (P.C i).a.1 (x := width) ⟨width_pos,le_rfl⟩
  exact ⟨⟨i,t⟩⟩

def Affordable (P : Picture I A) (R : Tracks A θ) (c : ℝ) : Prop :=
  ∃ (ρ : ℝ) (G : Gear ρ) (k : ℝ), 0 < ρ ∧
    G.charge + G.g ≤ P.S.X/10^24 ∧ k ≤ P.S.X/10^24 ∧
    (P.d.rank = true → G.charge - 4*G.g ≤ -2*c) ∧ Balance P.plan G R clear k

def LocalAt (A : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (S : Scene) (d : Recipe) (U c : ℝ) : Prop :=
  ∀ e : Return, e.p ∈ A → 100 * (U+1) < logp e.p → e.Accurate d θ S.X U →
    (d.rank = true → e.ζ = 1) →
    ∃ R : Tracks A θ, ∀ {I : Type} [Fintype I] (P : Picture I A),
      P.S = S → P.d = d → P.U = U → P.e = e →
      P.M = P.S.target P.d → Affordable P R c

def LocalSupply : Prop :=
  ∀ e : SeedEc.Env, e.Untwisted →
    ∃ (A : Set Nat.Primes) (t : ℝ), Aᶜ.Finite ∧ (e.r : ℝ) - 1 < t ∧
      ∀ᶠ X : ℝ in atTop, ∀ S : Scene, S.X = X →
        LocalAt A e.θ S (recipe S false) S.X 0 ∧
        (∀ hx : 0 < S.X, S.P = Palette.hot hx →
          LocalAt A e.θ S (recipe S false) (S.X^27) 0 ∧
          LocalAt A e.θ S (recipe S true) (S.X^27) t)

private theorem local_cover (big : 10^24 ≤ S.X) (h : LocalAt A θ S d U c)
    (make : ∀ {ρ : ℝ} (G : Gear ρ) (K₀ : ℝ),
      (d.rank = true → G.charge - 4*G.g ≤ -2*c) →
      10^20 * (K₀ + G.charge + G.g) ≤ S.X → Scenario G K₀ S d U D c) :
    CoverAt A θ S d U c := by
  intro e hp hl ha he
  obtain ⟨R,hR⟩ := h e hp hl ha he
  refine ⟨R, ?_⟩
  intro I inst P hS hd hU heq hm
  obtain ⟨ρ,G,k,hr,hg,hk,hgain,hb⟩ := hR P hS hd hU heq hm
  subst S d U e
  have : Nonempty P.StripIdx := slots P hm
  obtain ⟨s,cert⟩ := cert_of_balance P.plan G R clear k hb
  have hcharge : G.charge ≤ P.S.X/10^24 := by linarith only [hg,G.hg]
  have bound := bound_of_receipts P.plan G R k (P.S.X/10^24) s hr hk hcharge cert.net
    (fun i => ⟨cert.bank i⟩) (fun j => ⟨cert.pay j⟩)
  have sc := make G (1024*(P.S.X/10^24)) hgain (by linarith only [big,hg])
  exact margin_of_bound P hr sc hm ha (by linarith only [big]) bound

theorem pictures_of_local (supply : LocalSupply) : PictureSupply := by
  intro e hu
  obtain ⟨A,t,hA,hgap,h⟩ := supply e hu
  have h₁ : (1 : ℝ) ≤ e.r := by exact_mod_cast e.r_pos
  have ht : 0 ≤ t := by linarith
  refine ⟨A,t,hA,hgap,?_⟩
  filter_upwards [h, eventually_ge_atTop (10^24)] with X H hx S hS
  subst X
  obtain ⟨a,b⟩ := H S rfl
  refine ⟨local_cover (D := S.X^10) hx a ?_, ?_⟩
  · intro ρ G K₀ _ hb
    exact trial_zero G hb (by simpa using pow_le_pow_right₀ S.big (show 1 ≤ 27 by decide))
  · intro hp hP
    obtain ⟨h₀,h₁⟩ := b hp hP
    refine ⟨local_cover (D := S.X^10) hx h₀ (fun G _ _ hb => trial_zero G hb le_rfl),
      local_cover (D := S.X^24) hx h₁ ?_⟩
    intro ρ G K₀ hg hb
    apply trial_rank ht (hg rfl) hb (by linarith only [hx])
    rw [hP]
    exact fun a => (radius_mem hp.le a).1

/-- A global ledger is a sufficient special case. -/
theorem local_of_ledger (supply : OneLedger) : LocalSupply := by
  intro e hu
  obtain ⟨A,ρ,G,R,k,hA,hr,hgain,led⟩ := supply e hu
  let t := (4*G.g - G.charge)/2
  refine ⟨A,t,hA,by unfold t; linarith,?_⟩
  filter_upwards [eventually_ge_atTop (10^24*(G.charge + G.g)),
    eventually_ge_atTop (10^24*k)] with X hg hk S hS
  subst X
  have all (d : Recipe) (U c : ℝ) (hc : d.rank = true → c = t) :
      LocalAt A e.θ S d U c := by
    intro ret _ _ _ _
    refine ⟨R, ?_⟩
    intro I inst P hS hd _ _ _
    obtain ⟨s,cert⟩ := led P.plan P.legal
    refine ⟨ρ,G,k,hr,?_,?_,?_,balance_of_cert P.plan G R clear k s cert⟩
    · rw [hS]; linarith only [hg]
    · rw [hS]; linarith only [hk]
    · intro hh
      rw [hd] at hh
      rw [hc hh]
      unfold t
      linarith
  exact ⟨all _ _ _ (by simp [recipe]), fun _ _ =>
    ⟨all _ _ _ (by simp [recipe]), all _ _ _ (fun _ => rfl)⟩⟩

end Conjectures.Bsd.W29

open Conjectures.Bsd.W29 in
theorem Conjectures.Bsd.Stage2Local (supply : LocalSupply) : Core ∧ Full :=
  Conjectures.Bsd.Stage2Pictures (pictures_of_local supply)
end

-- C13/Frozen.lean
section
/- Frozen task propositions, openai/math (Apache-2.0),
   25d68c071b4859f800ddbe07a3d51f37830104d2, RankCircuits/Analytic/HW
   and EllipticRank/Main. Only the indentation of the task expressions changes. -/
namespace Conjectures.Bsd.C13

def Provider : Prop :=
  ∀ (e : Conjectures.Bsd.SeedEc.Env) (r : ℕ), (r = 0 ∨ r = e.r ∧ e.Untwisted) → ∀ T : Set Nat.Primes, Tᶜ.Finite → ∃ S ⊆ T, Sᶜ.Finite ∧ Conjectures.Bsd.SeedTests.Window.CellTests S e.θ e.flip r

end Conjectures.Bsd.C13
end

-- C13/Cofinite.lean
section
/- This interface can be imported with either implementation of delivery.
   No assembly modules are needed to restrict support or lower a test rank. -/
namespace Conjectures.Bsd.C13

open SeedTests.Window

theorem lower_rank {A : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color}
    {r k : ℕ} (le : r ≤ k) (cells : CellTests A θ χ k) : CellTests A θ χ r := by
  refine ⟨cells.raw, cells.twist, ?_⟩
  intro c hc
  exact cells.long c (hc.trans_le (Nat.cast_le.mpr le))

/-- One cofinite witness per environment suffices. In the twisted case
    the only requested index is zero. In the untwisted case the rank
    witness also works at every smaller index on the very same set. -/
theorem provider_iff_split : Provider ↔
    (∀ e : SeedEc.Env, e.Untwisted →
      ∃ A : Set Nat.Primes, Aᶜ.Finite ∧ CellTests A e.θ e.flip e.r) ∧
    (∀ e : SeedEc.Env, ¬ e.Untwisted →
      ∃ A : Set Nat.Primes, Aᶜ.Finite ∧ CellTests A e.θ e.flip 0) := by
  constructor
  · intro tests
    have h : (Set.univ : Set Nat.Primes)ᶜ.Finite := by simp
    constructor
    · intro e hu
      obtain ⟨A, _, hA, cells⟩ := tests e e.r (.inr ⟨rfl, hu⟩) Set.univ h
      exact ⟨A, hA, cells⟩
    · intro e _
      obtain ⟨A, _, hA, cells⟩ := tests e 0 (.inl rfl) Set.univ h
      exact ⟨A, hA, cells⟩
  · rintro ⟨untwisted, twisted⟩ e r gate T hT
    by_cases hu : e.Untwisted
    · obtain ⟨A, hA, cells⟩ := untwisted e hu
      have le : r ≤ e.r := gate.elim (fun hz => hz ▸ Nat.zero_le e.r) (fun h => h.1.le)
      exact ClosureHwSupportNoLoss.2.2.2.2 A T e.θ e.flip r hA hT (lower_rank le cells)
    · obtain ⟨A, hA, cells⟩ := twisted e hu
      have hz : r = 0 := gate.resolve_right (fun h => hu h.2)
      subst r
      exact ClosureHwSupportNoLoss.2.2.2.2 A T e.θ e.flip 0 hA hT cells

end Conjectures.Bsd.C13
end

import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1
import Conjectures.Bsd.ClosureUpperAirClutchV1

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure signature-only sweet-spot reserve pack decomposing the 10 core
`OAI/NumberTheory/RankCircuits/Assembly/` modules:
`Fairway`, `Hoard`, `Freight`, `Stadium`, `BoxOffice`, `Tour`, `Bank`, `Tow`,
`Airport`, and `Clutch`.

Reuses verbatim already-merged modules on `origin/main` (`1c6cddd4d`):
- `ClosureUpperAirBudgetV1` (`LedgerAir`: `Run`, `Reg`, `tag`, `load`, `pulse`,
  `rush`, `recipeEdge`, `blemish`, `buy`, `loss`, `layoutBlemish`, `layoutError`,
  `LedgerCert`)
- `ClosureUpperAirClutchV1` (`BoxTowBank.BankReceipt`, `TourRace.TourReceipt`,
  `TourRace.FairwayCert`, `StadiumSink.DanceQuota`)

Zero theorems, zero lemmas, zero global instances, zero proof bodies, zero
shadow definitions, and zero custom tactics are declared here.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/Assembly/{Fairway,Hoard,Freight,Stadium,BoxOffice,Tour,Bank,Tow,Airport,Clutch}.lean
-/

noncomputable section

namespace Conjectures.Bsd.UpperAssemblyCoreV1

open Filter
open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.UpperAirClutchV1.BoxTowBank
open Conjectures.Bsd.UpperAirClutchV1.TourRace
open Conjectures.Bsd.UpperAirClutchV1.StadiumSink

/-- Public task 1 (`Assembly/Fairway.lean` — `fair_site`, `clear_site`, `alignment`):
nonnegative four-term hit-side clearance and finite-board `FairwayCert` construction
with energy/cost bounds. -/
def AsmCoreFairwayProp : Prop :=
  ∀ {I : Type} [Fintype I] {δ v a b c d : ℝ}
    (siteErr : I → ℝ) (lampNorm : I → ℝ) (headNorm : ℝ),
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    a + b + c + d ≤ δ →
    (∀ i, siteErr i ≤ a + b + c + d) →
    headNorm ≤ v →
    (∀ i, lampNorm i ≤ v) →
    FairwayCert δ siteErr headNorm lampNorm v ∧
      ∀ {δ' v' : ℝ}, δ ≤ δ' → v ≤ v' →
        FairwayCert δ' siteErr headNorm lampNorm v'

/-- Public task 2 (`Assembly/Hoard.lean` — `nd_stable`, `slow_pace`, horizontal floor):
Lipschitz stability of squared distance under perturbation on any `MetricSpace`,
combined with `Slow`-filter pace positivity and horizontal `Hoard` cost floor. -/
def AsmCoreHoardProp : Prop :=
  (∀ {V : Type} [MetricSpace V] {X Y X' Y' : V} {δ₁ δ₂ : ℝ},
    0 ≤ δ₁ → 0 ≤ δ₂ →
    dist X X' ≤ δ₁ → dist Y Y' ≤ δ₂ →
    |dist X Y ^ 2 - dist X' Y' ^ 2| ≤
      (dist X Y + dist X' Y') * (δ₁ + δ₂)) ∧
  (∀ {α : Type} {Slow : Filter α} {eps : α → ℝ} {d : ℝ},
    0 < d →
    (∀ᶠ a in Slow, 0 < eps a) →
    (∀ᶠ a in Slow, eps a < d) →
    ∀ᶠ a in Slow, 0 < eps a ∧ eps a < d) ∧
  (∀ {opt rankR m ndSq err : ℝ},
    0 ≤ m → 0 ≤ err →
    opt ≤ rankR + m / 2 * ndSq + err →
    opt - err ≤ rankR + m / 2 * ndSq)

/-- Public task 3 (`Assembly/Freight.lean` — `marker_rate`, `marker_fee`, `Lit.freight`):
charge rate identity, quadratic marker fee inequality, and `Slow`-filter pairing of
upper/lower ladder bounds into an `AnchorPay` envelope. -/
def AsmCoreFreightProp : Prop :=
  (∀ {m r₁ r₀ charge : ℝ},
    charge = m * (r₁ - r₀) →
    ∀ {p₁ p₀ w ε : ℝ},
      0 ≤ m → 0 ≤ charge → 0 ≤ w → 0 ≤ ε →
      p₁ - p₀ ≤ w * (r₁ - r₀) * ε ^ 2 →
      m * (p₁ - p₀) ≤ charge * w * ε ^ 2 + ε ^ 3) ∧
  (∀ {α : Type} {Slow : Filter α} {Hi Lo : α → Prop},
    (∀ᶠ a in Slow, Hi a) →
    (∀ᶠ a in Slow, Lo a) →
    ∀ᶠ a in Slow, Hi a ∧ Lo a)

/-- Public task 4 (`Assembly/Stadium.lean` — `quota_mono`, `Lit.stadium`):
`Slow`-filter combination of `flight` and `choreo` with `Ballet` constant `K ≥ 1`,
`overhead ≥ 0`, and `DanceQuota` monotonicity over `max k wingK`. -/
def AsmCoreStadiumProp : Prop :=
  ∀ {α : Type} {Slow : Filter α} {J : Type}
    {Flight Choreo : α → Prop} {wingK overhead : ℝ}
    {prem : ℝ} {gateVal rampVal jitterVal : J → ℝ},
    0 ≤ prem → 0 ≤ overhead →
    (∀ᶠ a in Slow, Flight a) →
    (∀ᶠ a in Slow, Choreo a) →
    (∀ a, Flight a → Choreo a →
      ∃ k K : ℝ, 1 ≤ K ∧ DanceQuota prem gateVal rampVal jitterVal k) →
    ∀ᶠ a in Slow, ∃ K' : ℝ, 1 ≤ K' ∧
      DanceQuota prem gateVal rampVal jitterVal (max K' wingK)

/-- Public task 5 (`Assembly/BoxOffice.lean` — `dot_bill`, `board_h`, `board_v`, `echo_bill`):
weighted moment sums over live `Layout`, summed cell-blemish dot-bill (`1000 * overhead ≤ K`),
and echo-bill bound (`3200 ≤ K`) over live `LedgerAir.layoutError`. -/
def AsmCoreBoxOfficeProp : Prop :=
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
    (θ : Nat.Primes → ℝ) (j : Run L.d) (blur hVal vVal K : ℝ),
    0 ≤ layoutError L θ →
    3200 ≤ K →
    (1 + 100 * (4 * blur)) * hVal * vVal ≤
      load L.d j ^ 2 * (L.cover + 3200 * layoutError L θ) →
    (1 + 100 * (4 * blur)) * hVal * vVal ≤
      load L.d j ^ 2 * (L.cover + K * layoutError L θ))

/-- Public task 6 (`Assembly/Tour.lean` — `debit`, `Clutch.tour`):
combines `Swell`-eventual `echo` and `prize` existence with `dot_bill`, `echo_bill`,
and `debit` subtraction straight into `TourReceipt L G R χ K j`. -/
def AsmCoreTourProp : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ) (j : Run L.d)
    {α : Type} {Swell : Filter α} {Echo Prize : α → Prop}
    (scoreRun : I × Bool → ℝ) (dotBill echoBill prizeVal : ℝ),
    Swell.NeBot →
    (∀ᶠ b in Swell, Echo b) →
    (∀ᶠ b in Swell, Prize b) →
    (∀ b, Echo b → Prize b →
      tag L.d j * (∑ i : I × Bool, buy (L.slot i) * scoreRun i) + prizeVal ≤
        G.charge * rush L.d (some j) + dotBill + echoBill ∧
      dotBill ≤ pulse L.d (some j) * (K * layoutBlemish L) ∧
      echoBill ≤ load L.d j ^ 2 * (L.cover + K * layoutError L θ) ∧
      load L.d j ^ 2 * L.reward R χ ≤ prizeVal) →
    TourReceipt L G R χ K j scoreRun

/-- Public task 7 (`Assembly/Bank.lean` — `Clutch.bank_of`, `Clutch.bank`):
telescoping `score = tally + recourse` split with `(3/4) + (1/4)` pulse partition,
`fuel ≤ K`, and `3200 ≤ K` directly yielding `BankReceipt L G K i`. -/
def AsmCoreBankProp : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} (G : Gear r) (K fuel : ℝ) (i : I × Bool)
    (tallyRA scoreAB : ℝ),
    3200 ≤ K →
    fuel ≤ K →
    0 ≤ blemish (L.slot i) →
    0 < buy (L.slot i) →
    0 ≤ loss (L.slot i) L.d →
    buy (L.slot i) * tallyRA ≤
      G.charge * rush L.d none + (3 / 4 : ℝ) * (K * blemish (L.slot i)) →
    scoreAB ≤ -(recipeEdge L.d G * (L.slot i).mass / buy (L.slot i)) +
      fuel * loss (L.slot i) L.d →
    (pulse L.d none = 1) →
    BankReceipt L G K i (tallyRA + scoreAB)

/-- Public task 8 (`Assembly/Tow.lean` — `Flight.tow`):
grip-radius doubling (`grip + grip ≤ rad / 3`) and rank-branched solo recourse
(`rank = true` marked vs `rank = false` trivial zero-score reply). -/
def AsmCoreTowProp : Prop :=
  (∀ {grip rad : ℝ}, 0 < grip → grip + grip ≤ rad / 3 →
    grip ≤ rad / 3 ∧ grip + grip ≤ rad / 3) ∧
  (∀ {r : ℝ} (G : Gear r) (d : Recipe) (q : Strip) (fuel lossVal : ℝ),
    0 ≤ fuel → 0 ≤ lossVal →
    (d.rank = true → ∃ s : ℝ, s ≤ -(recipeEdge d G * q.mass / buy q) + fuel * lossVal) →
    ∃ s : ℝ, s ≤ -(recipeEdge d G * q.mass / buy q) + fuel * lossVal)

/-- Public task 9 (`Assembly/Airport.lean` — `Cab.lease`):
exponential charge cap `1 ≤ 2 ^ r` and uniform scaling across any finite panel set. -/
def AsmCoreAirportProp : Prop :=
  ∀ {P : Type} [Fintype P] (r : ℕ) (charge : P → ℝ),
    (∀ p, 0 ≤ charge p) →
    (1 : ℝ) ≤ (2 : ℝ) ^ r ∧
      (∀ p, charge p ≤ (2 : ℝ) ^ r * charge p) ∧
      (∑ p : P, charge p ≤ (2 : ℝ) ^ r * ∑ p : P, charge p)

/-- Public task 10 (`Assembly/Clutch.lean` — `Clutch.launch`, `Tap.eased`, `LedgerCert` stitch):
uniform raised constant `K'`, eased tap radius `r / 12 ≤ r / 3`, and zero-gap assembly
of per-strip `BankReceipt`, per-run `TourReceipt`, and `net` into `LedgerCert`. -/
def AsmCoreClutchProp : Prop :=
  (∀ {r : ℝ}, 0 < r → r / 12 ≤ r / 3) ∧
  (∀ (K fuel charge overhead : ℝ),
    0 ≤ fuel → 0 ≤ overhead →
    ∃ K' : ℝ,
      1 ≤ K' ∧ K ≤ K' ∧ fuel ≤ K' ∧ charge ≤ K' ∧
      1000 * overhead ≤ K' ∧ 3200 ≤ K') ∧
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

end Conjectures.Bsd.UpperAssemblyCoreV1

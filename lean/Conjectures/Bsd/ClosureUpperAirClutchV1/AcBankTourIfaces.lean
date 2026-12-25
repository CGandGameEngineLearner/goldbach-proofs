import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1
import Conjectures.Bsd.ClosureUpperAirClutchV1.AcBoxOfficeIfaces

/-!
Pure signature-only interfaces for `OAI/NumberTheory/RankCircuits/Assembly/{Tour,Championship,Fairway}.lean`
(pure real-valued tour debit receipts, `Clutch.race → LedgerCert`, and fairway alignment bounds).

Reuses verbatim `ClosureUpperAirBudgetV1` (`UpperAirBudgetV1.LedgerAir.*`).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirClutchV1.TourRace

open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.UpperAirClutchV1.BoxTowBank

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

end Conjectures.Bsd.UpperAirClutchV1.TourRace

import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1

/-!
Pure signature-only interfaces for `OAI/NumberTheory/RankCircuits/Assembly/{BoxOffice,Tow,Bank}.lean`
(pure real-valued accounting receipts feeding `LedgerCert.bank` and `LedgerCert.pay`).

Reuses verbatim `ClosureUpperAirBudgetV1` (`UpperAirBudgetV1.LedgerAir.*`) and
`ClosureDotPort02.AssemblyLayout` (`Gear`, `Recipe`, `Strip`, `Layout`).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirClutchV1.BoxTowBank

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

end Conjectures.Bsd.UpperAirClutchV1.BoxTowBank

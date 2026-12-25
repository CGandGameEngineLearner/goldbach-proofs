import Mathlib
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosurePatchUpperBalletAirV4
import Conjectures.Bsd.ClosureUpperSweetSpotV1

/-!
Pure signature-only ledger, clutch, and AirBudgetV4 assembly interfaces for
WeakBSD Upper Bound (OAI Assembly/{Price,Register,Ledger,Clutch,Championship,Sink}.lean).

Reuses verbatim already-merged `Gear`, `Recipe`, `Strip`, `Layout`, `Budget`, `Budgets`
from `ClosureDotPort02.AssemblyLayout`, `airspace`/`AirBudgetV4` from
`ClosurePatchUpperBalletAirV4`, and `AirBudgetProducerProp` from `ClosureUpperSweetSpotV1`.
Pure real-valued form (no nonstandard extensions), zero shadow copies, zero proof bodies, zero instances.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

open Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

/-- Run index `Fin d.N` (OAI Assembly/Register.lean). -/
abbrev Run (d : Recipe) := Fin d.N

/-- Register index `Option (Fin d.N)` (OAI Assembly/Register.lean). -/
abbrev Reg (d : Recipe) := Option (Run d)

/-- Numerical tag `j + 1` (OAI Assembly/Register.lean). -/
def tag (d : Recipe) (j : Run d) : ℝ := (j.val : ℝ) + 1

/-- Normalized sweep load `(j + 1) / N` (OAI Assembly/Register.lean). -/
def load (d : Recipe) (j : Run d) : ℝ := tag d j / d.N

/-- Peak sweep factor `(j + 4) / N` (OAI Assembly/Register.lean). -/
def peak (d : Recipe) (j : Run d) : ℝ := (tag d j + 3) / d.N

/-- Sum of post-weight loads squared `(N + 1) / (2 * N)` (OAI Assembly/Register.lean). -/
def wind (d : Recipe) : ℝ := ((d.N : ℝ) + 1) / (2 * (d.N : ℝ))

/-- Activation pulse probability (OAI Assembly/Register.lean). -/
def pulse (d : Recipe) : Reg d → ℝ
  | none => 1 / 4
  | some j => load d j / 4

/-- Vertical marker charge factor allowance (OAI Assembly/Register.lean). -/
def rush (d : Recipe) : Reg d → ℝ
  | none => 16 * d.fee
  | some j => peak d j ^ 2

/-- Rank edge weight `if d.rank then G.g else 0` (OAI Assembly/Ledger.lean). -/
def recipeEdge (d : Recipe) {r : ℝ} (G : Gear r) : ℝ :=
  if d.rank then G.g else 0

/-- Slot horizontal inverse width `s⁻¹ - exp (-(x + ℓ))` (OAI Assembly/Price.lean). -/
def invWidth (q : Strip) : ℝ :=
  q.s⁻¹ - (Real.exp (q.x + q.ℓ))⁻¹

/-- Slot horizontal factor `amp * invWidth` (OAI Assembly/Price.lean). -/
def hor (q : Strip) : ℝ :=
  q.amp * invWidth q

/-- Slot blemish `amp * hor * log (2 / ℓ)` (OAI Assembly/Price.lean). -/
def blemish (q : Strip) : ℝ :=
  q.amp * hor q * Real.log (2 / q.ℓ)

/-- Slot buy weight `m * s * ℓ` (OAI Assembly/Price.lean). -/
def buy (q : Strip) : ℝ :=
  q.m * q.s * q.ℓ

/-- Slot storage radius `b / √s` (OAI Assembly/Price.lean). -/
def store (q : Strip) : ℝ :=
  q.b / Real.sqrt q.s

/-- Slot premium `N * amp / s * taxLog` (OAI Assembly/Price.lean). -/
def premium (q : Strip) (d : Recipe) : ℝ :=
  (d.N : ℝ) * q.amp / q.s * q.taxLog d

/-- Slot SK-compatible loss allowance (OAI Assembly/Price.lean). -/
def loss (q : Strip) (d : Recipe) : ℝ :=
  store q * (premium q d + (q.b / d.N + q.tail + Real.sqrt d.η) / Real.sqrt q.s)

/-- Total layout blemish (OAI Assembly/Ledger.lean). -/
def layoutBlemish {I E : Type} [Fintype I] [Fintype E] (L : Layout I E) : ℝ :=
  ∑ i : I × Bool, blemish (L.slot i)

/-- Total layout echo error (OAI Assembly/Ledger.lean). -/
def layoutError {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    (θ : Nat.Primes → ℝ) : ℝ :=
  L.ret.error L.d θ * L.cover

/-- Pure real-valued `Layout.Ledger` score certificate (OAI Assembly/Ledger.lean).
Contains strictly the three game-level inequalities `net`, `bank`, `pay` — never
the concluded `Layout.Bound`! -/
structure LedgerCert {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ)
    (scores : I × Bool → Reg L.d → ℝ) : Prop where
  net : ∀ i : I × Bool,
    -(∑ j : Reg L.d, scores i j) ≤ K * loss (L.slot i) L.d
  bank : ∀ i : I × Bool,
    let q := L.slot i
    buy q * scores i none ≤
      G.charge * rush L.d none + K * (blemish q + buy q * loss q L.d) -
        recipeEdge L.d G * q.mass
  pay : ∀ j : Run L.d,
    tag L.d j * (∑ i : I × Bool, buy (L.slot i) * scores i (some j)) ≤
      G.charge * rush L.d (some j) + pulse L.d (some j) * (K * layoutBlemish L) +
        load L.d j ^ 2 * (L.cover + K * layoutError L θ - L.reward R χ)

/-- Pure real-valued `Clutch` certificate over a single hyperbolic `Gear r`
(OAI Assembly/{Clutch,Championship}.lean), combining `fuel`, `charge`, `overhead`,
`K ≥ 3200`, and a `LedgerCert` for every legal layout. -/
structure ClutchCert {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (fuel overhead K : ℝ) : Prop where
  fuel_nonneg : 0 ≤ fuel
  overhead_nonneg : 0 ≤ overhead
  fuel_le : fuel ≤ K
  charge_le : G.charge ≤ K
  fee_le : 1000 * overhead ≤ K
  big : 3200 ≤ K
  ledger : ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
    L.Legal S → (L.d.rank = true → χ = clear) →
    ∃ scores : I × Bool → Reg L.d → ℝ, LedgerCert L G R χ K scores

/-- Family of pure real-valued `Clutch` certificates across all gears `G : Gear (e.r : ℝ)`
for both `clear` and `e.flip` (OAI Assembly/Sink.lean `Cab.airBudget`). -/
structure AirClutchFamily (e : Conjectures.Bsd.SeedEc.Env) : Prop where
  provide : ∀ G : Gear (e.r : ℝ),
    ∃ (R : Tracks (Conjectures.Bsd.PatchUpperBalletAirV4.Air.airspace e) e.θ)
      (fuel overhead K : ℝ),
      0 ≤ fuel ∧ 0 ≤ overhead ∧
      (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
        L.Legal (Conjectures.Bsd.PatchUpperBalletAirV4.Air.airspace e) →
        (∃ scores, LedgerCert L G R clear K scores) ∧
        ((L.d.rank = true → e.flip = clear) →
          ∃ scores, LedgerCert L G R e.flip K scores))

/-- Public task 9 (OAI Assembly/{Price,Register,Ledger}.lean): proves all real-valued
price/register budget inequalities (`wind_eq`, `wind_bounds`, `load_sum`, `peak_sum`,
`loss_expand`, `loss_budget`, `blemish_budget`, `loss_budget_sum`) and closes
`LedgerCert → L.Bound G R χ (1024 * K)` unconditionally. -/
def AbLedgerClutchBudget : Prop :=
  (∀ d : Recipe,
    (∑ j : Run d, load d j ^ 2 / tag d j = wind d) ∧
    (1 / 2 ≤ wind d ∧ wind d ≤ 1 ∧ (2 - 2 / (d.N : ℝ)) * wind d ≤ 1) ∧
    (∑ j : Run d, load d j / tag d j = 1) ∧
    (∑ j : Run d, peak d j ^ 2 / tag d j ≤ wind d * (1 + 30 / (d.N : ℝ)))) ∧
  (∀ (q : Strip) (d : Recipe),
    blemish q ≤ 64 * q.cost d ∧
    buy q * loss q d + d.fee ≤ 8 * q.cost d) ∧
  (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ)
    (scores : I × Bool → Reg L.d → ℝ),
    0 < r → G.charge ≤ K →
    LedgerCert L G R χ K scores →
    L.Bound G R χ (1024 * K))

/-- Public task 10 (OAI Assembly/{Clutch,Championship,Sink}.lean): proves uniform
`Clutch.launch` constant raising, `ClutchCert → Budget G R χ (1024 * K)`, and
`AirClutchFamily e → AirBudgetV4 e` (hence `(∀ e, AirClutchFamily e) → AirBudgetProducerProp`). -/
def AbCabAirBudgetSink : Prop :=
  (∀ {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (fuel overhead K : ℝ),
    0 < r → 0 ≤ fuel → 0 ≤ overhead →
    (∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
      L.Legal S → (L.d.rank = true → χ = clear) →
      ∃ scores, LedgerCert L G R χ K scores) →
    ∃ K' : ℝ, 1 ≤ K' ∧ ClutchCert G R χ fuel overhead K' ∧ Budget G R χ (1024 * K')) ∧
  (∀ e : Conjectures.Bsd.SeedEc.Env,
    AirClutchFamily e → Conjectures.Bsd.PatchUpperBalletAirV4.Air.AirBudgetV4 e) ∧
  ((∀ e : Conjectures.Bsd.SeedEc.Env, AirClutchFamily e) →
    Conjectures.Bsd.UpperSweetSpotV1.AirBudgetProducerProp)

end Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

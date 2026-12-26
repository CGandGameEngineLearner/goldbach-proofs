import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces

/- PC1-W29. Consolidated from C12. Sections isolate the former modules.
   The namespace and carrier are now Stage2RecycleB. See source headers below. -/

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.AsmCertsLedger`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Verbatim pure-real ledger receipt structures `BankReceipt` and `TourReceipt` over the merged
`UpperAirBudgetV1.LedgerAir` objects, consumed by the Tour, Bank and Clutch lemmas of this pack.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperAirClutchV1/AcBoxOfficeIfaces.lean` (`BankReceipt`)
- `lean/Conjectures/Bsd/ClosureUpperAirClutchV1/AcBankTourIfaces.lean` (`TourReceipt`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Assembly/Bank.lean`, `OAI/NumberTheory/RankCircuits/Assembly/Tour.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperAirClutchV1.BoxTowBank` to `Conjectures.Bsd.Stage2RecycleB.BoxTowBank`
- `Conjectures.Bsd.UpperAirClutchV1.TourRace` to `Conjectures.Bsd.Stage2RecycleB.TourRace`

Dependencies: Mathlib and the merged clean module `Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces`.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.BoxTowBank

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

end Conjectures.Bsd.Stage2RecycleB.BoxTowBank

namespace Conjectures.Bsd.Stage2RecycleB.TourRace

open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.Stage2RecycleB.BoxTowBank

/-- Pure real-valued single-run tour receipt (mirror of `Assembly/Tour.lean` `Tour`). -/
structure TourReceipt {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ)
    (j : Run L.d) (scoreRun : I × Bool → ℝ) : Prop where
  wins :
    tag L.d j * (∑ i : I × Bool, buy (L.slot i) * scoreRun i) ≤
      G.charge * rush L.d (some j) + pulse L.d (some j) * (K * layoutBlemish L) +
        load L.d j ^ 2 * (L.cover + K * layoutError L θ - L.reward R χ)

end Conjectures.Bsd.Stage2RecycleB.TourRace

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.AsmCertsPure`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Verbatim pure-real certificate structures `FairwayCert` and `DanceQuota` consumed by the
Assembly-core Fairway and Stadium lemmas of this pack.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperAirClutchV1/AcBankTourIfaces.lean` (`FairwayCert`)
- `lean/Conjectures/Bsd/ClosureUpperAirClutchV1/AcStadiumClutchIfaces.lean` (`DanceQuota`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Assembly/Fairway.lean`, `OAI/NumberTheory/RankCircuits/Assembly/Stadium.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperAirClutchV1.TourRace` to `Conjectures.Bsd.Stage2RecycleB.TourRace`
- `Conjectures.Bsd.UpperAirClutchV1.StadiumSink` to `Conjectures.Bsd.Stage2RecycleB.StadiumSink`

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.TourRace

/-- Pure real-valued `Fairway` alignment certificate (mirror of `Assembly/Fairway.lean` `Valid`). -/
structure FairwayCert {ι : Type*} (δ : ℝ) (siteErr : ι → ℝ)
    (headNorm : ℝ) (lampNorm : ι → ℝ) (v : ℝ) : Prop where
  clear_err : ∀ i, siteErr i ≤ δ
  head_fit : headNorm ≤ v
  lamp_fit : ∀ i, lampNorm i ≤ v

end Conjectures.Bsd.Stage2RecycleB.TourRace

namespace Conjectures.Bsd.Stage2RecycleB.StadiumSink

/-- Pure real-valued dance quota certificate (mirror of `Assembly/Stadium.lean` `Quota`). -/
structure DanceQuota {J : Type*} (prem : ℝ) (gateVal rampVal jitterVal : J → ℝ) (k : ℝ) : Prop where
  gate : ∀ j, gateVal j ≤ k * prem
  ramp : ∀ j, rampVal j ≤ k * prem
  jitter : ∀ j, jitterVal j ≤ k * prem

end Conjectures.Bsd.Stage2RecycleB.StadiumSink

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreAirportV1`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Assembly-core task (`AsmCoreAirportProp`): Power-of-two charge cap scaling over a finite panel set.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperAssemblyCoreV1/CoreIfaces.lean` (`AsmCoreAirportProp`)
- `lean/Conjectures/Bsd/UpperAsmCoreAirportV1.lean` (proof of `AsmCoreAirportProp`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Assembly/Airport.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperAssemblyCoreV1` to `Conjectures.Bsd.Stage2RecycleB.AsmCore`
- `Conjectures.Bsd.UpperAsmCoreAirportV1` to `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreAirportV1`

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.AsmCore

open Filter
open scoped BigOperators

/-- Public task 9 (`Assembly/Airport.lean` — `Cab.lease`):
exponential charge cap `1 ≤ 2 ^ r` and uniform scaling across any finite panel set. -/
def AsmCoreAirportProp : Prop :=
  ∀ {P : Type} [Fintype P] (r : ℕ) (charge : P → ℝ),
    (∀ p, 0 ≤ charge p) →
    (1 : ℝ) ≤ (2 : ℝ) ^ r ∧
      (∀ p, charge p ≤ (2 : ℝ) ^ r * charge p) ∧
      (∑ p : P, charge p ≤ (2 : ℝ) ^ r * ∑ p : P, charge p)

end Conjectures.Bsd.Stage2RecycleB.AsmCore

theorem Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreAirportV1 : (Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreAirportProp) := by
  intro P _ r charge hcharge
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have scale (x : ℝ) (hx : 0 ≤ x) : x ≤ (2 : ℝ) ^ r * x := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hx
  exact ⟨hpow, fun p => scale (charge p) (hcharge p),
    scale (∑ p : P, charge p) (Finset.sum_nonneg fun p _ => hcharge p)⟩

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Seat C12 companion to `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreBankV1`
(Stage-2 Recycling Pack B). This module is NOT part of the verbatim recycle; it is an
additive, strictly stronger restatement provided for downstream integration.

Signature audit finding: the verbatim `AsmCoreBankProp` carries the hypothesis
`pulse L.d none = 1`, but the merged definition
`Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.pulse` sends `none` to `1 / 4`, so that
hypothesis can never be discharged and the verbatim theorem can never be applied.
The merged proof never uses that hypothesis. This module records
`pulse_none_ne_one` (the hypothesis is unsatisfiable) and proves the applicable statement
`UpperAsmCoreBankApplicable` (identical to `AsmCoreBankProp` minus that hypothesis) with the
same proof script as the merged `Conjectures/Bsd/UpperAsmCoreBankV1.lean`
(goldbach-proofs mirror `a59f38bcb745ab54448585e607055e13c27b7194`, Apache-2.0; upstream
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, `OAI/NumberTheory/RankCircuits/Assembly/Bank.lean`).

Dependencies: Mathlib, `Conjectures.Bsd.Stage2RecycleB.AsmCertsLedger` and the merged clean
module `Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces`.
-/

noncomputable section

open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.Stage2RecycleB.BoxTowBank

/-- The extra hypothesis `pulse L.d none = 1` of `AsmCoreBankProp` is unsatisfiable:
`pulse d none = 1 / 4` by definition. -/
theorem Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreBankApplicable.pulse_none_ne_one
    (d : Recipe) : pulse d none ≠ 1 := by
  intro h
  have h' : (1 / 4 : ℝ) = 1 := h
  norm_num at h'

/-- Applicable form of `AsmCoreBankProp`: the same telescoping tally/recourse split into a
`BankReceipt`, without the unsatisfiable `pulse L.d none = 1` hypothesis. -/
theorem Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreBankApplicable :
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
      BankReceipt L G K i (tallyRA + scoreAB) := by
  intro I E _ _ L r G K fuel i t s hK hf he hb hl ht hs
  refine ⟨?_⟩
  dsimp only
  have aux (b e l k f T S A C : ℝ) (hk : 0 ≤ k) (hf' : f ≤ k)
      (he' : 0 ≤ e) (hb' : 0 < b) (hl' : 0 ≤ l)
      (hT : b * T ≤ A + 3 / 4 * (k * e))
      (hS : S ≤ -(C / b) + f * l) :
      b * (T + S) ≤ A + k * (e + b * l) - C := by
    have h := mul_le_mul_of_nonneg_left hS hb'.le
    rw [mul_add, mul_neg, mul_comm b (C / b), div_mul_cancel₀ _ hb'.ne'] at h
    have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf' hl') hb'.le
    linarith only [hT, h, h', mul_nonneg hk he']
  have hk : 0 ≤ K := by linarith only [hK]
  exact aux _ _ _ _ _ _ _ _ _ hk hf he hb hl ht hs

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreBankV1`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Assembly-core task (`AsmCoreBankProp`): Telescoping tally/recourse split assembled into a `BankReceipt`.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperAssemblyCoreV1/CoreIfaces.lean` (`AsmCoreBankProp`)
- `lean/Conjectures/Bsd/UpperAsmCoreBankV1.lean` (proof of `AsmCoreBankProp`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Assembly/Bank.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperAssemblyCoreV1` to `Conjectures.Bsd.Stage2RecycleB.AsmCore`
- `Conjectures.Bsd.UpperAsmCoreBankV1` to `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreBankV1`
- `Conjectures.Bsd.UpperAirClutchV1.*` receipt namespaces to `Conjectures.Bsd.Stage2RecycleB.*`

Dependencies: Mathlib, `Conjectures.Bsd.Stage2RecycleB.AsmCertsLedger` (inlined receipts) and the merged clean module `Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces`.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.AsmCore

open Filter
open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.Stage2RecycleB.BoxTowBank
open Conjectures.Bsd.Stage2RecycleB.TourRace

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

end Conjectures.Bsd.Stage2RecycleB.AsmCore

theorem Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreBankV1 : (Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreBankProp) := by
  intro I E _ _ L r G K fuel i t s hK hf he hb hl ht hs _
  refine ⟨?_⟩
  dsimp only
  have aux (b e l k f T S A C : ℝ) (hk : 0 ≤ k) (hf' : f ≤ k)
      (he' : 0 ≤ e) (hb' : 0 < b) (hl' : 0 ≤ l)
      (hT : b * T ≤ A + 3 / 4 * (k * e))
      (hS : S ≤ -(C / b) + f * l) :
      b * (T + S) ≤ A + k * (e + b * l) - C := by
    have h := mul_le_mul_of_nonneg_left hS hb'.le
    rw [mul_add, mul_neg, mul_comm b (C / b), div_mul_cancel₀ _ hb'.ne'] at h
    have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf' hl') hb'.le
    linarith only [hT, h, h', mul_nonneg hk he']
  have hk : 0 ≤ K := by linarith only [hK]
  exact aux _ _ _ _ _ _ _ _ _ hk hf he hb hl ht hs

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreBoxofficeV1`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Assembly-core task (`AsmCoreBoxOfficeProp`): Summed cell-blemish dot-bill and echo-bill ledger bounds over `LedgerAir`.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperAssemblyCoreV1/CoreIfaces.lean` (`AsmCoreBoxOfficeProp`)
- `lean/Conjectures/Bsd/UpperAsmCoreBoxofficeV1.lean` (proof of `AsmCoreBoxOfficeProp`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Assembly/BoxOffice.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperAssemblyCoreV1` to `Conjectures.Bsd.Stage2RecycleB.AsmCore`
- `Conjectures.Bsd.UpperAsmCoreBoxofficeV1` to `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreBoxofficeV1`

Dependencies: Mathlib and the merged clean module `Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces`.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.AsmCore

open Filter
open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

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

end Conjectures.Bsd.Stage2RecycleB.AsmCore

theorem Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreBoxofficeV1 : (Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreBoxOfficeProp) := by
  unfold Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreBoxOfficeProp
  refine And.intro ?_ ?_
  · intro I E _ _ L j overhead K qBlem hp hb ho hK hq
    have hS : ∑ i : I × Bool, qBlem i ≤
        overhead * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L := by
      unfold Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hq i)
    have hB : 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L := by
      unfold Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish
      exact Finset.sum_nonneg (fun i _ => hb i)
    have hKB : (1000 * overhead) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤
        K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L :=
      mul_le_mul_of_nonneg_right hK hB
    have h1 : 1000 * ∑ i : I × Bool, qBlem i ≤
        K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L := by
      have h2 := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 1000 by norm_num)
      calc 1000 * ∑ i : I × Bool, qBlem i
          ≤ 1000 * (overhead * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) := h2
        _ = (1000 * overhead) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L := by
          ring
        _ ≤ K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L := hKB
    have h3 := mul_le_mul_of_nonneg_left h1 hp
    calc 1000 * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.pulse L.d j * ∑ i : I × Bool, qBlem i)
        = Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.pulse L.d j *
            (1000 * ∑ i : I × Bool, qBlem i) := by ring
      _ ≤ _ := h3
  · intro I E _ _ L θ j blur hVal vVal K hE hK h
    refine le_trans h ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_right hK hE
    linarith

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreClutchV1`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Assembly-core task (`AsmCoreClutchProp`): Uniform raised constant and zero-gap assembly of receipts into `LedgerAir.LedgerCert`.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperAssemblyCoreV1/CoreIfaces.lean` (`AsmCoreClutchProp`)
- `lean/Conjectures/Bsd/UpperAsmCoreClutchV1.lean` (proof of `AsmCoreClutchProp`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Assembly/Clutch.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperAssemblyCoreV1` to `Conjectures.Bsd.Stage2RecycleB.AsmCore`
- `Conjectures.Bsd.UpperAsmCoreClutchV1` to `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreClutchV1`
- `Conjectures.Bsd.UpperAirClutchV1.*` receipt namespaces to `Conjectures.Bsd.Stage2RecycleB.*`

Dependencies: Mathlib, `Conjectures.Bsd.Stage2RecycleB.AsmCertsLedger` (inlined receipts) and the merged clean module `Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces`.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.AsmCore

open Filter
open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.Stage2RecycleB.BoxTowBank
open Conjectures.Bsd.Stage2RecycleB.TourRace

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

end Conjectures.Bsd.Stage2RecycleB.AsmCore

noncomputable section

open Filter
open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.Stage2RecycleB.BoxTowBank
open Conjectures.Bsd.Stage2RecycleB.TourRace

theorem Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreClutchV1 :
    Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreClutchProp := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    linarith
  · intro K fuel charge overhead hf hO
    let K' : ℝ := max 1 (max K (max fuel (max charge (max (1000 * overhead) 3200))))
    have h1 : 1 ≤ K' := le_max_left _ _
    have h2 : K ≤ K' := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : fuel ≤ K' := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h4 : charge ≤ K' := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h5 : 1000 * overhead ≤ K' := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have h6 : 3200 ≤ K' := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    exact ⟨K', h1, h2, h3, h4, h5, h6⟩
  · intro I E _ _ L r S θ G R χ K K' scores hKK hblem hloss hbuy hpulse herr hnet hbank htour
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have h1 := hnet i
      have h2 : K * loss (L.slot i) L.d ≤ K' * loss (L.slot i) L.d :=
        mul_le_mul_of_nonneg_right hKK (hloss i)
      linarith
    · intro i
      dsimp only
      have h1 := (hbank i).wins
      dsimp only at h1
      have hsum_nn : 0 ≤ blemish (L.slot i) + buy (L.slot i) * loss (L.slot i) L.d := by
        have hb := mul_nonneg (hbuy i) (hloss i)
        linarith [hblem i]
      have h2 : K * (blemish (L.slot i) + buy (L.slot i) * loss (L.slot i) L.d) ≤
          K' * (blemish (L.slot i) + buy (L.slot i) * loss (L.slot i) L.d) :=
        mul_le_mul_of_nonneg_right hKK hsum_nn
      linarith
    · intro j
      have h1 := (htour j).wins
      have hLB : 0 ≤ layoutBlemish L := by
        dsimp only [layoutBlemish]
        exact Finset.sum_nonneg fun i _ => hblem i
      have h1a : K * layoutBlemish L ≤ K' * layoutBlemish L :=
        mul_le_mul_of_nonneg_right hKK hLB
      have h1b : pulse L.d (some j) * (K * layoutBlemish L) ≤
          pulse L.d (some j) * (K' * layoutBlemish L) :=
        mul_le_mul_of_nonneg_left h1a (hpulse (some j))
      have h2a : K * layoutError L θ ≤ K' * layoutError L θ :=
        mul_le_mul_of_nonneg_right hKK herr
      have h2b : L.cover + K * layoutError L θ - L.reward R χ ≤
          L.cover + K' * layoutError L θ - L.reward R χ := by linarith
      have h2c : load L.d j ^ 2 * (L.cover + K * layoutError L θ - L.reward R χ) ≤
          load L.d j ^ 2 * (L.cover + K' * layoutError L θ - L.reward R χ) :=
        mul_le_mul_of_nonneg_left h2b (sq_nonneg _)
      linarith

end

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreFairwayV1`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Assembly-core task (`AsmCoreFairwayProp`): Four-term clearance and monotone `FairwayCert` construction.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperAssemblyCoreV1/CoreIfaces.lean` (`AsmCoreFairwayProp`)
- `lean/Conjectures/Bsd/UpperAsmCoreFairwayV1.lean` (proof of `AsmCoreFairwayProp`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Assembly/Fairway.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperAssemblyCoreV1` to `Conjectures.Bsd.Stage2RecycleB.AsmCore`
- `Conjectures.Bsd.UpperAsmCoreFairwayV1` to `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreFairwayV1`
- `Conjectures.Bsd.UpperAirClutchV1.*` receipt namespaces to `Conjectures.Bsd.Stage2RecycleB.*`

Dependencies: Mathlib and `Conjectures.Bsd.Stage2RecycleB.AsmCertsPure` (inlined certificates).
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.AsmCore

open Filter
open scoped BigOperators
open Conjectures.Bsd.Stage2RecycleB.TourRace
open Conjectures.Bsd.Stage2RecycleB.StadiumSink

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

end Conjectures.Bsd.Stage2RecycleB.AsmCore

theorem Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreFairwayV1 : (Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreFairwayProp) := by
  intro I _ δ v a b c d siteErr lampNorm headNorm _ _ _ _ hsum hsite hhead hlamp
  have clearErr (i : I) : siteErr i ≤ δ := (hsite i).trans hsum
  refine ⟨⟨clearErr, hhead, hlamp⟩, ?_⟩
  intro δ' v' hδ hv
  exact ⟨fun i => (clearErr i).trans hδ, hhead.trans hv, fun i => (hlamp i).trans hv⟩

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreFreightV1`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Assembly-core task (`AsmCoreFreightProp`): Marker charge-rate fee inequality and `Slow`-filter ladder pairing.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperAssemblyCoreV1/CoreIfaces.lean` (`AsmCoreFreightProp`)
- `lean/Conjectures/Bsd/UpperAsmCoreFreightV1.lean` (proof of `AsmCoreFreightProp`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Assembly/Freight.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperAssemblyCoreV1` to `Conjectures.Bsd.Stage2RecycleB.AsmCore`
- `Conjectures.Bsd.UpperAsmCoreFreightV1` to `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreFreightV1`

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.AsmCore

open Filter
open scoped BigOperators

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

end Conjectures.Bsd.Stage2RecycleB.AsmCore

theorem Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreFreightV1 : (Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreFreightProp) := by
  refine ⟨?_, ?_⟩
  · intro m r₁ r₀ charge hc p₁ p₀ w ε hm _ _ hε h
    subst hc
    have h1 := mul_le_mul_of_nonneg_left h hm
    have h2 : 0 ≤ ε ^ 3 := pow_nonneg hε 3
    linarith
  · intro α Slow Hi Lo h1 h2
    exact h1.and h2

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreHoardV1`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Assembly-core task (`AsmCoreHoardProp`): Squared-distance stability, `Slow`-filter pace pairing, horizontal cost floor.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperAssemblyCoreV1/CoreIfaces.lean` (`AsmCoreHoardProp`)
- `lean/Conjectures/Bsd/UpperAsmCoreHoardV1.lean` (proof of `AsmCoreHoardProp`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Assembly/Hoard.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperAssemblyCoreV1` to `Conjectures.Bsd.Stage2RecycleB.AsmCore`
- `Conjectures.Bsd.UpperAsmCoreHoardV1` to `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreHoardV1`

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.AsmCore

open Filter
open scoped BigOperators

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

end Conjectures.Bsd.Stage2RecycleB.AsmCore

theorem Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreHoardV1 : (Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreHoardProp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ X Y X' Y' δ₁ δ₂ _ _ hX hY
    have ha : 0 ≤ dist X Y := dist_nonneg
    have hb : 0 ≤ dist X' Y' := dist_nonneg
    have h1 : dist X Y ≤ dist X X' + dist X' Y' + dist Y' Y := dist_triangle4 X X' Y' Y
    have h2 : dist X' Y' ≤ dist X' X + dist X Y + dist Y Y' := dist_triangle4 X' X Y Y'
    rw [dist_comm Y' Y] at h1
    rw [dist_comm X' X] at h2
    have hab : |dist X Y - dist X' Y'| ≤ δ₁ + δ₂ := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have he : dist X Y ^ 2 - dist X' Y' ^ 2 =
        (dist X Y + dist X' Y') * (dist X Y - dist X' Y') := by ring
    rw [he, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
    exact mul_le_mul_of_nonneg_left hab (add_nonneg ha hb)
  · intro α Slow eps d _ h1 h2
    exact h1.and h2
  · intro opt rankR m ndSq err _ _ h
    linarith

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreStadiumV1`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Assembly-core task (`AsmCoreStadiumProp`): `Slow`-filter `DanceQuota` assembly with raised constant `max K' wingK`.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperAssemblyCoreV1/CoreIfaces.lean` (`AsmCoreStadiumProp`)
- `lean/Conjectures/Bsd/UpperAsmCoreStadiumV1.lean` (proof of `AsmCoreStadiumProp`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Assembly/Stadium.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperAssemblyCoreV1` to `Conjectures.Bsd.Stage2RecycleB.AsmCore`
- `Conjectures.Bsd.UpperAsmCoreStadiumV1` to `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreStadiumV1`
- `Conjectures.Bsd.UpperAirClutchV1.*` receipt namespaces to `Conjectures.Bsd.Stage2RecycleB.*`

Dependencies: Mathlib and `Conjectures.Bsd.Stage2RecycleB.AsmCertsPure` (inlined certificates).
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.AsmCore

open Filter
open scoped BigOperators
open Conjectures.Bsd.Stage2RecycleB.TourRace
open Conjectures.Bsd.Stage2RecycleB.StadiumSink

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

end Conjectures.Bsd.Stage2RecycleB.AsmCore

theorem Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreStadiumV1 : (Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreStadiumProp) := by
  unfold Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreStadiumProp
  intro α Slow J Flight Choreo wingK overhead prem gateVal rampVal jitterVal hprem hover hF hC hstep
  filter_upwards [hF, hC] with a hFa hCa
  obtain ⟨k, K, hK, hq⟩ := hstep a hFa hCa
  refine ⟨max 1 k, le_max_left _ _, ?_⟩
  have hk : k ≤ max (max 1 k) wingK := le_trans (le_max_right 1 k) (le_max_left _ _)
  have hmul : k * prem ≤ max (max 1 k) wingK * prem := mul_le_mul_of_nonneg_right hk hprem
  exact ⟨fun j => le_trans (hq.gate j) hmul, fun j => le_trans (hq.ramp j) hmul,
    fun j => le_trans (hq.jitter j) hmul⟩

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreTourV1`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Assembly-core task (`AsmCoreTourProp`): `Swell`-eventual echo/prize bills assembled into a `TourReceipt`.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperAssemblyCoreV1/CoreIfaces.lean` (`AsmCoreTourProp`)
- `lean/Conjectures/Bsd/UpperAsmCoreTourV1.lean` (proof of `AsmCoreTourProp`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Assembly/Tour.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperAssemblyCoreV1` to `Conjectures.Bsd.Stage2RecycleB.AsmCore`
- `Conjectures.Bsd.UpperAsmCoreTourV1` to `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreTourV1`
- `Conjectures.Bsd.UpperAirClutchV1.*` receipt namespaces to `Conjectures.Bsd.Stage2RecycleB.*`

Dependencies: Mathlib, `Conjectures.Bsd.Stage2RecycleB.AsmCertsLedger` (inlined receipts) and the merged clean module `Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces`.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.AsmCore

open Filter
open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.Stage2RecycleB.BoxTowBank
open Conjectures.Bsd.Stage2RecycleB.TourRace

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

end Conjectures.Bsd.Stage2RecycleB.AsmCore

theorem Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreTourV1 : (Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreTourProp) := by
  intro I E _ _ L r S θ G R χ K j α Swell Echo Prize score dotBill echoBill prizeVal hn he hp ledger
  letI : Swell.NeBot := hn
  obtain ⟨b,hb,ha⟩ := (he.and hp).exists
  obtain ⟨h, hd, hf, hv⟩ := ledger b hb ha
  refine ⟨?_⟩
  rw [mul_sub]
  linarith only [h,hd,hf,hv]

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreTowV1`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Assembly-core task (`AsmCoreTowProp`): Grip-radius doubling and rank-branched solo recourse bound.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperAssemblyCoreV1/CoreIfaces.lean` (`AsmCoreTowProp`)
- `lean/Conjectures/Bsd/UpperAsmCoreTowV1.lean` (proof of `AsmCoreTowProp`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Assembly/Tow.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperAssemblyCoreV1` to `Conjectures.Bsd.Stage2RecycleB.AsmCore`
- `Conjectures.Bsd.UpperAsmCoreTowV1` to `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreTowV1`

Dependencies: Mathlib and the merged clean module `Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces`.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.AsmCore

open Filter
open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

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

end Conjectures.Bsd.Stage2RecycleB.AsmCore

theorem Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreTowV1 : (Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreTowProp) := by
  refine ⟨fun h1 h2 => ⟨by linarith, h2⟩, ?_⟩
  intro r G d q fuel lossVal _ _ _
  exact ⟨_, le_rfl⟩

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperEchoAudibleResonance`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Task 10 (`PeEchoAudibleResonance`): `EchoSceneParams` budget inequalities and the eventual `Resonance` contract.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperPorEchoV1/PeEchoIfaces.lean` (Task 10 definitions and `PeEchoAudibleResonance`)
- `lean/Conjectures/Bsd/UpperEchoAudibleResonance.lean` (proof of `PeEchoAudibleResonance`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Echo/Resonance.lean`, `OAI/NumberTheory/RankCircuits/Echo/Audible.lean`, `OAI/NumberTheory/RankCircuits/Echo/Concert.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperPorEchoV1.Echo` to `Conjectures.Bsd.Stage2RecycleB.Echo`
- `Conjectures.Bsd.UpperEchoAudibleResonance` to `Conjectures.Bsd.Stage2RecycleB.UpperEchoAudibleResonance`

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.Echo

open Filter

/-! ## Task 10: `Echo/Resonance.lean` + `Echo/Audible.lean` + `Echo/Concert.lean` -/

/-- Scene parameter legality bundle matching `SQ.Setup.Flash.perform`. -/
structure EchoSceneParams where
  m : ℝ
  p : ℝ
  ε : ℝ
  ξ : ℝ
  η : ℝ
  q : ℝ
  b : ℝ
  ε_pos : 0 < ε
  q_pos : 0 < q
  b_pos : 0 < b
  q_lt_m : q < m
  bε_lt_one : b * ε < 1
  η_nonneg : 0 ≤ η

/-- Public task 10 (`90 pt`): `EchoSceneParams` positivity/budget inequalities,
`Swell` filter intersection yielding `q` and eventual `b`, and the `Resonance` contract
(`Ideal ∧ ∀ᶠ b, Echo (4 * η)`) mirroring `Echo/Audible.lean`. -/
def PeEchoAudibleResonance : Prop :=
  (∀ sc : EchoSceneParams,
    0 < sc.ε / sc.q ∧ 0 < sc.ε / sc.b ∧ sc.b * sc.ε < 1 ∧
    sc.η + sc.η + sc.η + sc.η = 4 * sc.η) ∧
  (∀ (Swell : Filter ℝ) [Swell.NeBot] (m M ε η : ℝ)
    (Ideal : Prop) (Echo : ℝ → ℝ → Prop) (Show : ℝ → Prop),
    0 < ε → 0 ≤ η →
    (∀ᶠ q in Swell, Show q) →
    (∀ᶠ q in Swell, 0 < q) →
    (∀ᶠ q in Swell, M < q) →
    (∀ᶠ q in Swell, q < m) →
    (∀ᶠ b in Swell, 0 < b) →
    (∀ᶠ b in Swell, b * ε < 1) →
    (∀ q : ℝ, Show q → 0 < q → M < q → q < m →
      Ideal ∧ (∀ b : ℝ, 0 < b → b * ε < 1 → Echo b (4 * η))) →
    Ideal ∧ ∀ᶠ b in Swell, Echo b (4 * η))

end Conjectures.Bsd.Stage2RecycleB.Echo

theorem Conjectures.Bsd.Stage2RecycleB.UpperEchoAudibleResonance : (Conjectures.Bsd.Stage2RecycleB.Echo.PeEchoAudibleResonance) := by
  refine ⟨?_, ?_⟩
  · intro sc
    exact ⟨div_pos sc.ε_pos sc.q_pos, div_pos sc.ε_pos sc.b_pos, sc.bε_lt_one, by ring⟩
  · intro Swell _ m M ε η Ideal Echo Show _ _ hShow hq hM hm hb hbε H
    obtain ⟨q, hq1, hq2, hq3, hq4⟩ := (hShow.and (hq.and (hM.and hm))).exists
    obtain ⟨hI, hE⟩ := H q hq1 hq2 hq3 hq4
    exact ⟨hI, (hb.and hbε).mono fun b hb' => hE b hb'.1 hb'.2⟩

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperEchoBreathSaturate`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Task 9 (`PeEchoBreathSlotFee`): Zero-drift weighted mean balance, convex-hull bounds, `overhang` triangle/sum inequalities.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperPorEchoV1/PeEchoIfaces.lean` (Task 9 definitions and `PeEchoBreathSlotFee`)
- `lean/Conjectures/Bsd/UpperEchoBreathSaturate.lean` (proof of `PeEchoBreathSlotFee`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Echo/Breath.lean`, `OAI/NumberTheory/RankCircuits/Echo/Saturate.lean`, `OAI/NumberTheory/RankCircuits/Echo/SlotFee.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperPorEchoV1.Echo` to `Conjectures.Bsd.Stage2RecycleB.Echo`
- `Conjectures.Bsd.UpperEchoBreathSaturate` to `Conjectures.Bsd.Stage2RecycleB.UpperEchoBreathSaturate`
- 1 auxiliary `private theorem` made public (same name and statement)

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.Echo

open Filter

/-! ## Task 9: `Echo/Breath.lean` + `Echo/Saturate.lean` + `Echo/SlotFee.lean` -/

/-- Weighted mean matching `Echo/Breath.lean` zero-drift balance. -/
def wMean {I : Type*} (s : Finset I) (p x : I → ℝ) : ℝ :=
  ∑ i ∈ s, p i * x i

/-- Positive overhang matching `SlotFee.weave_over`. -/
def overhang (x y : ℝ) : ℝ :=
  max (x - y) 0

/-- Public task 9 (`85 pt`): zero-drift `Held` balance, `Saturate` convex-hull bounds,
and `SlotFee` overhang triangle/integral inequalities. -/
def PeEchoBreathSlotFee : Prop :=
  (∀ {I : Type*} (s : Finset I) (p x : I → ℝ) (a b : ℝ),
    (∀ i ∈ s, 0 ≤ p i) → (∑ i ∈ s, p i) = 1 →
    (∑ i ∈ s, p i * (x i - wMean s p x)) = 0 ∧
    ((∀ i ∈ s, a ≤ x i ∧ x i ≤ b) → a ≤ wMean s p x ∧ wMean s p x ≤ b)) ∧
  (∀ {I : Type*} (s : Finset I) (w x y z : I → ℝ),
    (∀ i ∈ s, 0 ≤ w i) →
    (∀ a b c : ℝ, overhang a c ≤ overhang a b + overhang b c) ∧
    (∀ a b : ℝ, 0 ≤ overhang a b ∧ overhang a b ≤ |a - b|) ∧
    ((∑ i ∈ s, w i * overhang (x i) (z i)) ≤
      (∑ i ∈ s, w i * overhang (x i) (y i)) + (∑ i ∈ s, w i * overhang (y i) (z i))))

end Conjectures.Bsd.Stage2RecycleB.Echo

open Conjectures.Bsd.Stage2RecycleB.Echo in
theorem Conjectures.Bsd.Stage2RecycleB.UpperEchoBreathSaturate.aux_tri (a b c : ℝ) :
    overhang a c ≤ overhang a b + overhang b c := by
  unfold overhang
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have h1 := le_max_left (a - b) 0
  have h2 := le_max_left (b - c) 0
  linarith

theorem Conjectures.Bsd.Stage2RecycleB.UpperEchoBreathSaturate : (Conjectures.Bsd.Stage2RecycleB.Echo.PeEchoBreathSlotFee) := by
  open Conjectures.Bsd.Stage2RecycleB.Echo in
  refine ⟨?_, ?_⟩
  · intro I s p x a b hp hs
    refine ⟨?_, ?_⟩
    · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, wMean, sub_self]
    · intro hx
      refine ⟨?_, ?_⟩
      · calc a = ∑ i ∈ s, p i * a := by rw [← Finset.sum_mul, hs, one_mul]
          _ ≤ ∑ i ∈ s, p i * x i :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi).1 (hp i hi)
      · calc wMean s p x = ∑ i ∈ s, p i * x i := rfl
          _ ≤ ∑ i ∈ s, p i * b :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi).2 (hp i hi)
          _ = b := by rw [← Finset.sum_mul, hs, one_mul]
  · intro I s w x y z hw
    refine ⟨Conjectures.Bsd.Stage2RecycleB.UpperEchoBreathSaturate.aux_tri, ?_, ?_⟩
    · intro a b
      exact ⟨le_max_right _ _, max_le (le_abs_self _) (abs_nonneg _)⟩
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (Conjectures.Bsd.Stage2RecycleB.UpperEchoBreathSaturate.aux_tri _ _ _) (hw i hi)

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperEchoForkContract`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Task 8 (`PeEchoForkContract`): `ForkPair` leak subadditivity, additivity, zero-kernel law, weighted sum bound.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperPorEchoV1/PeEchoIfaces.lean` (Task 8 definitions and `PeEchoForkContract`)
- `lean/Conjectures/Bsd/UpperEchoForkContract.lean` (proof of `PeEchoForkContract`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Echo/DigitGrades.lean`, `OAI/NumberTheory/RankCircuits/Echo/Radix.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperPorEchoV1.Echo` to `Conjectures.Bsd.Stage2RecycleB.Echo`
- `Conjectures.Bsd.UpperEchoForkContract` to `Conjectures.Bsd.Stage2RecycleB.UpperEchoForkContract`

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.Echo

open Filter

/-! ## Task 8: `Echo/DigitGrades.lean` + `Echo/Radix.lean` -/

/-- Join-side leakage matching `Sub.leak_eq` in `Echo/DigitGrades.lean`. -/
def supLeak {L : Type*} [Lattice L] (dim : L → ℝ) (S T : L) : ℝ :=
  dim (S ⊔ T) - dim T

/-- Two-grade contraction matching `Square.Fork`. -/
structure ForkPair {L M N : Type*} [Lattice L] [Lattice M] [Lattice N]
    (dimL : L → ℝ) (dimM : M → ℝ) (dimN : N → ℝ) where
  f : L → M
  g : L → N
  monoF : Monotone f
  monoG : Monotone g
  dim_add : ∀ U : L, dimM (f U) + dimN (g U) = dimL U

/-- Public task 8 (`95 pt`): `leak` subadditivity, `tr` additivity, `owe` subadditivity,
weighted `d_sq` sum bound, and `Radix.length` zero-kernel law. -/
def PeEchoForkContract : Prop :=
  (∀ {L M N : Type*} [Lattice L] [Lattice M] [Lattice N]
    (dimL : L → ℝ) (dimM : M → ℝ) (dimN : N → ℝ),
    Monotone dimM → Monotone dimN →
    ∀ (fk : ForkPair dimL dimM dimN) (S T : L) (botL : L) (botM : M) (botN : N),
    fk.f botL = botM → fk.g botL = botN →
    supLeak dimM (fk.f S) (fk.f T) + supLeak dimN (fk.g S) (fk.g T) ≤
      supLeak dimL S T ∧
    (dimM (fk.f S) - dimM botM) + (dimN (fk.g S) - dimN botN) =
      dimL S - dimL botL) ∧
  (∀ {L M N : Type*} [Lattice L] [Lattice M] [Lattice N]
    (dimL : L → ℝ) (dimM : M → ℝ) (dimN : N → ℝ)
    (fk : ForkPair dimL dimM dimN) (U : L),
    0 ≤ dimM (fk.f U) → 0 ≤ dimN (fk.g U) → dimL U = 0 →
    dimM (fk.f U) = 0 ∧ dimN (fk.g U) = 0) ∧
  (∀ {I : Type*} (s : Finset I) (w a b c : I → ℝ),
    (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, a i + b i ≤ c i) →
    (∑ i ∈ s, w i * a i) + (∑ i ∈ s, w i * b i) ≤ ∑ i ∈ s, w i * c i)

end Conjectures.Bsd.Stage2RecycleB.Echo

theorem Conjectures.Bsd.Stage2RecycleB.UpperEchoForkContract : (Conjectures.Bsd.Stage2RecycleB.Echo.PeEchoForkContract) := by
  unfold Conjectures.Bsd.Stage2RecycleB.Echo.PeEchoForkContract
  refine ⟨?_, ?_, ?_⟩
  · intro L M N _ _ _ dimL dimM dimN hM hN fk S T botL botM botN hf hg
    have h1 : dimM (fk.f S ⊔ fk.f T) ≤ dimM (fk.f (S ⊔ T)) :=
      hM (sup_le (fk.monoF le_sup_left) (fk.monoF le_sup_right))
    have h2 : dimN (fk.g S ⊔ fk.g T) ≤ dimN (fk.g (S ⊔ T)) :=
      hN (sup_le (fk.monoG le_sup_left) (fk.monoG le_sup_right))
    have e1 := fk.dim_add (S ⊔ T)
    have e2 := fk.dim_add T
    have e3 := fk.dim_add S
    have e4 := fk.dim_add botL
    rw [hf, hg] at e4
    refine ⟨?_, ?_⟩
    · unfold Conjectures.Bsd.Stage2RecycleB.Echo.supLeak
      linarith
    · linarith
  · intro L M N _ _ _ dimL dimM dimN fk U h1 h2 h3
    have e := fk.dim_add U
    constructor <;> linarith
  · intro I s w a b c hw hab
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hmul := mul_le_mul_of_nonneg_left (hab i hi) (hw i hi)
    have hdist := mul_add (w i) (a i) (b i)
    linarith

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperEchoLaxOrder`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Task 6 (`PeEchoLaxOrder`): `LaxSeq` asymptotic order: `of_le`, `trans`, `weaken`, `add`, `mul`, `mul_bounded`, `Finset.sum`.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperPorEchoV1/PeEchoIfaces.lean` (Task 6 definitions and `PeEchoLaxOrder`)
- `lean/Conjectures/Bsd/UpperEchoLaxOrder.lean` (proof of `PeEchoLaxOrder`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Echo/Smaller.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperPorEchoV1.Echo` to `Conjectures.Bsd.Stage2RecycleB.Echo`
- `Conjectures.Bsd.UpperEchoLaxOrder` to `Conjectures.Bsd.Stage2RecycleB.UpperEchoLaxOrder`

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.Echo

open Filter

/-! ## Task 6: `Echo/Smaller.lean` -/

/-- Asymptotic `x ≤ y` up to `o(e)` matching `Square.Prism.Lax`. -/
def LaxSeq {α : Type*} (l : Filter α) (e x y : α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, x n ≤ y n + ε * |e n|

/-- Public task 6 (`75 pt`): `of_le`, `trans`, `weaken`, `add`, `mul`, `mul_bounded`,
and `Finset.sum` closure mirroring `Echo/Smaller.lean`. -/
def PeEchoLaxOrder : Prop :=
  ∀ {α : Type*} (l : Filter α) (e f x y z u v : α → ℝ),
    ((∀ᶠ n in l, x n ≤ y n) → LaxSeq l e x y) ∧
    (LaxSeq l e x y → LaxSeq l e y z → LaxSeq l e x z) ∧
    (LaxSeq l e x y → (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, |e n| ≤ C * |f n|) →
      LaxSeq l f x y) ∧
    (LaxSeq l e x y → LaxSeq l e u v →
      LaxSeq l e (fun n => x n + u n) (fun n => y n + v n)) ∧
    (LaxSeq l e x y → (∀ᶠ n in l, 0 ≤ z n) →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, z n * |e n| ≤ C * |f n|) →
      LaxSeq l f (fun n => z n * x n) (fun n => z n * y n)) ∧
    (LaxSeq l e x y → (∀ᶠ n in l, 0 ≤ z n ∧ z n ≤ 1) →
      LaxSeq l e (fun n => z n * x n) (fun n => z n * y n)) ∧
    (∀ {I : Type*} (s : Finset I) (p q : I → α → ℝ),
      (∀ i ∈ s, LaxSeq l e (p i) (q i)) →
      LaxSeq l e (fun n => ∑ i ∈ s, p i n) (fun n => ∑ i ∈ s, q i n))

end Conjectures.Bsd.Stage2RecycleB.Echo

open Filter Conjectures.Bsd.Stage2RecycleB.Echo

theorem Conjectures.Bsd.Stage2RecycleB.UpperEchoLaxOrder : (Conjectures.Bsd.Stage2RecycleB.Echo.PeEchoLaxOrder) := by
  intro α l e f x y z u v
  have ofLe {a b : α → ℝ} (h : ∀ᶠ n in l, a n ≤ b n) : LaxSeq l e a b := by
    intro ε hε
    filter_upwards [h] with n hn
    exact hn.trans (le_add_of_nonneg_right (mul_nonneg hε.le (abs_nonneg _)))
  have addLax {a b c d : α → ℝ} (hab : LaxSeq l e a b) (hcd : LaxSeq l e c d) :
      LaxSeq l e (fun n => a n + c n) (fun n => b n + d n) := by
    intro ε hε
    filter_upwards [hab (ε / 2) (half_pos hε), hcd (ε / 2) (half_pos hε)] with n h₁ h₂
    linarith only [h₁, h₂]
  have scale {g w : α → ℝ} (h : LaxSeq l e x y) (hw : ∀ᶠ n in l, 0 ≤ w n)
      (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, w n * |e n| ≤ C * |g n|) :
      LaxSeq l g (fun n => w n * x n) (fun n => w n * y n) := by
    obtain ⟨C, hC, hbound⟩ := hb
    intro ε hε
    have hδ := div_pos hε hC
    filter_upwards [h (ε / C) hδ, hw, hbound] with n hn hwn hbn
    calc
      w n * x n ≤ w n * (y n + ε / C * |e n|) := mul_le_mul_of_nonneg_left hn hwn
      _ = w n * y n + ε / C * (w n * |e n|) := by ring
      _ ≤ w n * y n + ε / C * (C * |g n|) := by
        linarith only [mul_le_mul_of_nonneg_left hbn hδ.le]
      _ = w n * y n + ε * |g n| := by rw [← mul_assoc, div_mul_cancel₀ ε hC.ne']
  refine ⟨ofLe (a := x) (b := y), ?_, ?_, addLax (a := x) (b := y) (c := u) (d := v),
    scale (g := f) (w := z), ?_, ?_⟩
  · intro hxy hyz ε hε
    filter_upwards [hxy (ε / 2) (half_pos hε), hyz (ε / 2) (half_pos hε)] with n h₁ h₂
    linarith only [h₁, h₂]
  · intro h hb
    have h' := scale (g := f) (w := fun _ => 1) h
      (Eventually.of_forall fun _ => zero_le_one) (by simpa only [one_mul] using hb)
    simpa only [one_mul] using h'
  · intro h hz
    apply scale (w := z) (g := e) h (hz.mono fun _ hn => hn.1)
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hz] with n hn
    rw [one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hn.2
  · intro I s p q
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro _
      apply ofLe
      exact Eventually.of_forall fun n => by simp
    | @insert i s hi ih =>
      intro h
      have hhead := h i (Finset.mem_insert_self i s)
      have htail := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using addLax hhead htail

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperEchoTwinsEquiv`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Task 7 (`PeEchoTwinsEquiv`): `TwinsSeq` equivalence laws plus Lipschitz and quadratic stability.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperPorEchoV1/PeEchoIfaces.lean` (Task 7 definitions and `PeEchoTwinsEquiv`)
- `lean/Conjectures/Bsd/UpperEchoTwinsEquiv.lean` (proof of `PeEchoTwinsEquiv`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Echo/Shadow.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperPorEchoV1.Echo` to `Conjectures.Bsd.Stage2RecycleB.Echo`
- `Conjectures.Bsd.UpperEchoTwinsEquiv` to `Conjectures.Bsd.Stage2RecycleB.UpperEchoTwinsEquiv`

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.Echo

open Filter

/-! ## Task 7: `Echo/Shadow.lean` -/

/-- Asymptotic twin relation matching `Square.Twins` (`d₁` tiny relative to `g`). -/
structure TwinsSeq {α V : Type*} [PseudoMetricSpace V]
    (l : Filter α) (Fits : V → Prop) (g : α → ℝ) (X Y : α → V) : Prop where
  left : ∀ᶠ n in l, Fits (X n)
  right : ∀ᶠ n in l, Fits (Y n)
  tiny : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, dist (X n) (Y n) ≤ ε * |g n|

/-- Public task 7 (`80 pt`): `refl`, `symm`, `trans` equivalence laws plus
`owe` Lipschitz stability and `d_sq` quadratic stability mirroring `Echo/Shadow.lean`. -/
def PeEchoTwinsEquiv : Prop :=
  (∀ {α V : Type*} [PseudoMetricSpace V]
    (l : Filter α) (Fits : V → Prop) (g : α → ℝ) (X Y Z : α → V),
    ((∀ᶠ n in l, Fits (X n)) → TwinsSeq l Fits g X X) ∧
    (TwinsSeq l Fits g X Y → TwinsSeq l Fits g Y X) ∧
    (TwinsSeq l Fits g X Y → TwinsSeq l Fits g Y Z → TwinsSeq l Fits g X Z)) ∧
  (∀ (x y M : ℝ), 0 ≤ x → 0 ≤ y → x ≤ M → y ≤ M →
    |x ^ 2 - y ^ 2| ≤ 2 * M * |x - y|) ∧
  (∀ {α V : Type*} [PseudoMetricSpace V]
    (l : Filter α) (Fits : V → Prop) (g : α → ℝ) (X Y : α → V) (d : V → ℝ) (C : ℝ),
    0 < C → (∀ a b : V, |d a - d b| ≤ C * dist a b) →
    TwinsSeq l Fits g X Y →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, |d (X n) - d (Y n)| ≤ ε * |g n|)

end Conjectures.Bsd.Stage2RecycleB.Echo

theorem Conjectures.Bsd.Stage2RecycleB.UpperEchoTwinsEquiv : (Conjectures.Bsd.Stage2RecycleB.Echo.PeEchoTwinsEquiv) := by
  unfold Conjectures.Bsd.Stage2RecycleB.Echo.PeEchoTwinsEquiv
  refine ⟨?_, ?_, ?_⟩
  · intro α V inst l Fits g X Y Z
    refine ⟨?_, ?_, ?_⟩
    · intro hX
      refine ⟨hX, hX, ?_⟩
      intro ε hε
      apply Filter.Eventually.of_forall
      intro n
      rw [dist_self]
      exact mul_nonneg hε.le (abs_nonneg _)
    · intro hXY
      refine ⟨hXY.right, hXY.left, ?_⟩
      intro ε hε
      refine (hXY.tiny ε hε).mono fun n hn => ?_
      rw [dist_comm]
      exact hn
    · intro hXY hYZ
      refine ⟨hXY.left, hYZ.right, ?_⟩
      intro ε hε
      have hhalf := half_pos hε
      filter_upwards [hXY.tiny (ε / 2) hhalf, hYZ.tiny (ε / 2) hhalf] with n h₁ h₂
      calc
        dist (X n) (Z n) ≤ dist (X n) (Y n) + dist (Y n) (Z n) :=
          dist_triangle _ _ _
        _ ≤ ε / 2 * |g n| + ε / 2 * |g n| := add_le_add h₁ h₂
        _ = ε * |g n| := by rw [← add_mul, add_halves]
  · intro x y M hx hy hxM hyM
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx hy), two_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add hxM hyM) (abs_nonneg _)
  · intro α V inst l Fits g X Y d C hC hd hXY ε hε
    filter_upwards [hXY.tiny (ε / C) (div_pos hε hC)] with n hn
    calc
      |d (X n) - d (Y n)| ≤ C * dist (X n) (Y n) := hd _ _
      _ ≤ C * (ε / C * |g n|) := mul_le_mul_of_nonneg_left hn hC.le
      _ = ε * |g n| := by rw [← mul_assoc, mul_div_cancel₀ ε hC.ne']

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperPorBrakeFuel`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Task 4 (`PePorBrakeFuel`): `Brake` fuel bounds and quantitative positivity of `Oath.lower`.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperPorEchoV1/PePorIfaces.lean` (Task 4 definitions and `PePorBrakeFuel`)
- `lean/Conjectures/Bsd/UpperPorBrakeFuel.lean` (proof of `PePorBrakeFuel`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Por/Brake.lean`, `OAI/NumberTheory/RankCircuits/Por/Oath.lean`, `OAI/NumberTheory/RankCircuits/Por/Recur.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperPorEchoV1.Por` to `Conjectures.Bsd.Stage2RecycleB.Por`
- `Conjectures.Bsd.UpperPorBrakeFuel` to `Conjectures.Bsd.Stage2RecycleB.UpperPorBrakeFuel`

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.Por

open Filter
open scoped Topology

/-! ## Task 4: `Por/Brake.lean` + `Por/Oath.lean` + `Por/Recur.lean` -/

/-- Fuel functional matching `Por.Body.fuel`. -/
def bodyFuel (mass pace : ℝ) : ℝ :=
  mass * pace

/-- Pointer lower bound polynomial matching `Por.Oath.lower`. -/
def oathLower (x : ℝ) : ℝ :=
  2 * x ^ 2 - 4 * |x| ^ 3

/-- Public task 4 (`80 pt`): `Brake` fuel finiteness/monotonicity/superadditivity
and `Oath.lower` quantitative positivity bounds. -/
def PePorBrakeFuel : Prop :=
  (∀ (m₁ m₂ m₃ s₁ s₂ s₃ : ℝ),
    0 < m₁ → 0 ≤ m₂ → 0 ≤ m₃ → 0 ≤ s₁ → 0 ≤ s₂ → 0 ≤ s₃ →
    (s₁ ≤ 1 → bodyFuel m₁ s₁ ≤ m₁) ∧
    (bodyFuel m₂ s₂ ≤ bodyFuel m₁ s₁ → bodyFuel m₂ s₂ ≤ bodyFuel m₁ s₁) ∧
    (bodyFuel m₂ s₂ + bodyFuel m₃ s₃ ≤ bodyFuel m₁ s₁ →
      0 ≤ bodyFuel m₁ s₁ - bodyFuel m₂ s₂ - bodyFuel m₃ s₃) ∧
    (m₂ * s₂ ≤ m₁ * s₁ → s₁ ≤ 1 → m₁ ≤ m₂ → s₂ ≤ 1)) ∧
  (∀ x : ℝ,
    (0 < |x| → |x| < (1 / 2 : ℝ) → 0 < oathLower x) ∧
    (|x| ≤ (1 / 2 : ℝ) → 0 ≤ oathLower x) ∧
    (|x| ≤ (1 / 3 : ℝ) → (2 / 3 : ℝ) * x ^ 2 ≤ oathLower x) ∧
    oathLower x ≤ 2 * x ^ 2)

end Conjectures.Bsd.Stage2RecycleB.Por

open Conjectures.Bsd.Stage2RecycleB.Por

theorem Conjectures.Bsd.Stage2RecycleB.UpperPorBrakeFuel : (Conjectures.Bsd.Stage2RecycleB.Por.PePorBrakeFuel) := by
  constructor
  · intro m₁ m₂ m₃ s₁ s₂ s₃ hm₁ _ _ _ _ _
    have bound (hs : s₁ ≤ 1) : m₁ * s₁ ≤ m₁ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hm₁.le
    refine ⟨bound, fun h => h, ?_, ?_⟩
    · intro h
      linarith only [h]
    · intro h hs hm
      have hm₂ : 0 < m₂ := lt_of_lt_of_le hm₁ hm
      have hle : m₂ * s₂ ≤ m₂ := h.trans ((bound hs).trans hm)
      exact le_of_mul_le_mul_left (by simpa only [mul_one] using hle : m₂ * s₂ ≤ m₂ * 1) hm₂
  · intro x
    have factor : oathLower x = (2 - 4 * |x|) * x ^ 2 := by
      unfold oathLower
      rw [← sq_abs x]
      ring
    rw [factor]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hx h
      have hx₂ : 0 < x ^ 2 := by
        rw [← sq_abs x]
        exact sq_pos_of_pos hx
      exact mul_pos (by linarith only [h]) hx₂
    · intro h
      exact mul_nonneg (by linarith only [h]) (sq_nonneg x)
    · intro h
      exact mul_le_mul_of_nonneg_right (by linarith only [h]) (sq_nonneg x)
    · exact mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg x]) (sq_nonneg x)

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperPorColdHotTable`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Task 5 (`PePorColdHotMotion`): `Passes` identity/composition closure and eventual cold/hot `MotionTable` assembly.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperPorEchoV1/PePorIfaces.lean` (Task 5 definitions and `PePorColdHotMotion`)
- `lean/Conjectures/Bsd/UpperPorColdHotTable.lean` (proof of `PePorColdHotMotion`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Por/ColdLaw.lean`, `OAI/NumberTheory/RankCircuits/Por/Take.lean`, `OAI/NumberTheory/RankCircuits/Por/Motion.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperPorEchoV1.Por` to `Conjectures.Bsd.Stage2RecycleB.Por`
- `Conjectures.Bsd.UpperPorColdHotTable` to `Conjectures.Bsd.Stage2RecycleB.UpperPorColdHotTable`

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.Por

open Filter
open scoped Topology

/-! ## Task 5: `Por/ColdLaw.lean` + `Por/Take.lean` + `Por/Motion.lean` -/

/-- Abstract bridge-passing relation matching `Por.Bridge.passes`. -/
structure Passes (Epi : Prop) (P Q : ℝ → Prop) : Prop where
  epi : Epi
  seen : ∀ h : ℝ, P h → Q h

/-- Abstract motion table combining cold and hot passes matching `Por.Table`. -/
structure MotionTable (ColdOK HotOK : ℝ → ℝ → ℕ → Prop) (ξ ε : ℝ) (m : ℕ) : Prop where
  cold : ColdOK ξ ε m
  hot : HotOK ξ ε m

/-- Public task 5 (`95 pt`): `Passes` identity/composition closure, `winter`/`summer`/`table`
assembly, and eventual simultaneous angle-coverage theorem mirroring `Por.motion`. -/
def PePorColdHotMotion : Prop :=
  (∀ (E₁ E₂ : Prop) (P Q R : ℝ → Prop),
    Passes True P P ∧
    (Passes E₁ P Q → Passes E₂ Q R → Passes (E₁ ∧ E₂) P R)) ∧
  (∀ (Slow : Filter ℝ) (ColdOK HotOK : ℝ → ℝ → ℕ → Prop),
    (∀ ξ ε m, ColdOK ξ ε m → HotOK ξ ε m) →
    (∀ᶠ ξ in Slow, ∀ᶠ ε in Slow, ∃ m : ℕ, ColdOK ξ ε m) →
    ∀ᶠ ξ in Slow, ∀ᶠ ε in Slow, ∃ m : ℕ, MotionTable ColdOK HotOK ξ ε m) ∧
  (∀ (x : ℝ) (v : ℝ × ℝ), x * v.1 = (x * v.1 + 0 * v.2))

end Conjectures.Bsd.Stage2RecycleB.Por

theorem Conjectures.Bsd.Stage2RecycleB.UpperPorColdHotTable : (Conjectures.Bsd.Stage2RecycleB.Por.PePorColdHotMotion) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e₁ e₂ P Q R
    refine ⟨⟨trivial, fun _ a => a⟩, ?_⟩
    intro h g
    exact ⟨⟨h.epi, g.epi⟩, fun x hx => g.seen x (h.seen x hx)⟩
  · intro slow cold hot step h
    refine h.mono fun ξ hξ => hξ.mono fun ε hε => ?_
    obtain ⟨m, hm⟩ := hε
    exact ⟨m, hm, step ξ ε m hm⟩
  · intro x v
    simp

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperPorRatioZoom`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Task 1 (`PePorRatioZoom`): Prime-ratio positivity, vanishing limits, and `AtMost` asymptotic upper-bound rules.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperPorEchoV1/PePorIfaces.lean` (Task 1 definitions and `PePorRatioZoom`)
- `lean/Conjectures/Bsd/UpperPorRatioZoom.lean` (proof of `PePorRatioZoom`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Por/Ratio.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperPorEchoV1.Por` to `Conjectures.Bsd.Stage2RecycleB.Por`
- `Conjectures.Bsd.UpperPorRatioZoom` to `Conjectures.Bsd.Stage2RecycleB.UpperPorRatioZoom`
- 1 auxiliary `private theorem` made public (same name and statement)

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.Por

open Filter
open scoped Topology

/-! ## Task 1: `Por/Ratio.lean` -/

/-- Prime ratio `(p : ℝ) ^ (-j)` matching `Por.Grove.ratio`. -/
def groveRatio (p : ℕ) (j : ℤ) : ℝ :=
  (p : ℝ) ^ (-j)

/-- Zoomed span `s * (p : ℝ) ^ (-j)` matching `Por.Grove.distill`. -/
def zoomSpan (s : ℝ) (p : ℕ) (j : ℤ) : ℝ :=
  s * groveRatio p j

/-- Asymptotic upper bound predicate matching `Por.AtMost`. -/
def AtMost {ι : Type*} (m : Filter ι) (f : ι → ℝ) (b : ℝ) : Prop :=
  ∃ g : ι → ℝ, (∀ j, f j ≤ g j) ∧ Tendsto g m (𝓝 b)

/-- Public task 1 (`75 pt`): positivity, vanishing limits, and `AtMost` rules. -/
def PePorRatioZoom : Prop :=
  (∀ (p : ℕ), 1 < p →
    (∀ j : ℤ, 0 < groveRatio p j) ∧
    Tendsto (groveRatio p) atTop (𝓝 0) ∧
    (∀ s : ℝ, Tendsto (zoomSpan s p) atTop (𝓝 0))) ∧
  (∀ {ι : Type*} (m : Filter ι) (f g h : ι → ℝ) (b : ℝ),
    ((∀ j, f j ≤ g j) → Tendsto g m (𝓝 b) → AtMost m f b) ∧
    (AtMost m f b → (∀ j, h j ≤ f j) → AtMost m h b))

end Conjectures.Bsd.Stage2RecycleB.Por

open Filter Topology in
theorem Conjectures.Bsd.Stage2RecycleB.UpperPorRatioZoom.aux_lim (p : ℕ) (hp : 1 < p) :
    Tendsto (Conjectures.Bsd.Stage2RecycleB.Por.groveRatio p) atTop (𝓝 0) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlim : Tendsto (fun j : ℤ => ((j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun j => (zpow_pos hp0 _).le
  · filter_upwards [eventually_ge_atTop (1 : ℤ)] with j hj
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ j by omega)
    have hn : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast (show 0 < n by omega)
    have hle : (n : ℝ) ≤ (p : ℝ) ^ n := by
      exact_mod_cast (Nat.lt_pow_self hp).le
    unfold Conjectures.Bsd.Stage2RecycleB.Por.groveRatio
    rw [zpow_neg, zpow_natCast]
    push_cast
    exact inv_anti₀ hn hle

theorem Conjectures.Bsd.Stage2RecycleB.UpperPorRatioZoom : (Conjectures.Bsd.Stage2RecycleB.Por.PePorRatioZoom) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    refine ⟨fun j => zpow_pos hp0 _, Conjectures.Bsd.Stage2RecycleB.UpperPorRatioZoom.aux_lim p hp, fun s => ?_⟩
    have h := (Conjectures.Bsd.Stage2RecycleB.UpperPorRatioZoom.aux_lim p hp).const_mul s
    rw [mul_zero] at h
    exact h
  · intro ι m f g h b
    refine ⟨fun hfg hg => ⟨g, hfg, hg⟩, ?_⟩
    rintro ⟨g', h1, h2⟩ hhf
    exact ⟨g', fun j => (hhf j).trans (h1 j), h2⟩

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperPorRefundAlgebra`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Task 3 (`PePorRefundDiamond`): Lattice leakage/refund ledger inequalities and the `diamond` rebate inequality.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperPorEchoV1/PePorIfaces.lean` (Task 3 definitions and `PePorRefundDiamond`)
- `lean/Conjectures/Bsd/UpperPorRefundAlgebra.lean` (proof of `PePorRefundDiamond`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Por/Refund.lean`, `OAI/NumberTheory/RankCircuits/Por/Diamond.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperPorEchoV1.Por` to `Conjectures.Bsd.Stage2RecycleB.Por`
- `Conjectures.Bsd.UpperPorRefundAlgebra` to `Conjectures.Bsd.Stage2RecycleB.UpperPorRefundAlgebra`

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.Por

open Filter
open scoped Topology

/-! ## Task 3: `Por/Refund.lean` + `Por/Diamond.lean` -/

/-- Leakage function on a lattice with dimension functional matching `Sub.leak`. -/
def latLeak {L : Type*} [Lattice L] (dim : L → ℝ) (U V : L) : ℝ :=
  dim U - dim (U ⊓ V)

/-- Kernel refund matching `Por.refund`. -/
def latRefund {L : Type*} [Lattice L] (dim : L → ℝ) (K U V : L) : ℝ :=
  latLeak dim (U ⊓ K) V

/-- Submodular dimension lattice laws for exact kernel-image pairs. -/
structure DimMap {L M : Type*} [Lattice L] [Lattice M]
    (dimL : L → ℝ) (dimM : M → ℝ) where
  img : L → M
  ker : L
  mono : Monotone img
  dim_eq : ∀ U : L, dimL (U ⊓ ker) + dimM (img U) = dimL U

/-- Public task 3 (`85 pt`): `refund_both`, `refund_left`, `map_inf_le`, `refund_le`,
`refund_comp_le`, `refund_le_comp`, `refund_mono`, and `diamond` rebate inequality. -/
def PePorRefundDiamond : Prop :=
  (∀ {L M N : Type*} [Lattice L] [Lattice M] [Lattice N]
    (dimL : L → ℝ) (dimM : M → ℝ) (dimN : N → ℝ),
    Monotone dimL → Monotone dimM → Monotone dimN →
    (∀ A B : L, dimL (A ⊔ B) + dimL (A ⊓ B) = dimL A + dimL B) →
    ∀ (f : DimMap dimL dimM) (g : DimMap dimM dimN) (Kcomp : L),
      (∀ U : L, dimL (U ⊓ Kcomp) + dimN (g.img (f.img U)) = dimL U) →
      ∀ (U V K₁ K₂ : L),
    latRefund dimL f.ker U V = latRefund dimL f.ker U (V ⊓ f.ker) ∧
    latLeak dimL U V - latRefund dimL f.ker U V =
      dimM (f.img U) - dimM (f.img (U ⊓ V)) ∧
    f.img (U ⊓ V) ≤ f.img U ⊓ f.img V ∧
    latLeak dimM (f.img U) (f.img V) + latRefund dimL f.ker U V ≤ latLeak dimL U V ∧
    latLeak dimM (f.img U) (f.img V) - latRefund dimM g.ker (f.img U) (f.img V) ≤
      latLeak dimL U V - latRefund dimL Kcomp U V ∧
    latRefund dimL f.ker U V + latRefund dimM g.ker (f.img U) (f.img V) ≤
      latRefund dimL Kcomp U V ∧
    (K₁ ≤ K₂ → latRefund dimL K₁ U V ≤ latRefund dimL K₂ U V)) ∧
  (∀ (lb lr lq lv lB eL eB eR eQ eV : ℝ),
    lb + lr + lq ≤ lB + lv →
    (lb + lr + lq ≤ lB + lv → eL + eR + eQ ≤ eB + eV) →
    eL - eV ≤ eB - eR - eQ)

end Conjectures.Bsd.Stage2RecycleB.Por

open Conjectures.Bsd.Stage2RecycleB.Por

theorem Conjectures.Bsd.Stage2RecycleB.UpperPorRefundAlgebra : (Conjectures.Bsd.Stage2RecycleB.Por.PePorRefundDiamond) := by
  constructor
  · intro L M N _ _ _ dimL dimM dimN hL hM hN hmod f g Kcomp hKcomp U V K₁ K₂
    have hinf_uv : f.img (U ⊓ V) ≤ f.img U ⊓ f.img V :=
      le_inf (f.mono inf_le_left) (f.mono inf_le_right)
    have h1 : latRefund dimL f.ker U V = latRefund dimL f.ker U (V ⊓ f.ker) := by
      unfold latRefund latLeak
      have hEq : (U ⊓ f.ker) ⊓ V = (U ⊓ f.ker) ⊓ (V ⊓ f.ker) := by
        apply le_antisymm
        · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))
        · exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
      rw [hEq]
    have h2 : latLeak dimL U V - latRefund dimL f.ker U V =
        dimM (f.img U) - dimM (f.img (U ⊓ V)) := by
      unfold latRefund latLeak
      have hcomm : (U ⊓ f.ker) ⊓ V = (U ⊓ V) ⊓ f.ker := inf_right_comm U f.ker V
      rw [hcomm]
      have hU := f.dim_eq U
      have hUV := f.dim_eq (U ⊓ V)
      linarith
    have h4 : latLeak dimM (f.img U) (f.img V) + latRefund dimL f.ker U V ≤ latLeak dimL U V := by
      have hle : dimM (f.img (U ⊓ V)) ≤ dimM (f.img U ⊓ f.img V) := hM hinf_uv
      unfold latLeak at h2 ⊢
      linarith
    have h5 : latLeak dimM (f.img U) (f.img V) - latRefund dimM g.ker (f.img U) (f.img V) ≤
        latLeak dimL U V - latRefund dimL Kcomp U V := by
      unfold latRefund latLeak
      have hcommM : (f.img U ⊓ g.ker) ⊓ f.img V = (f.img U ⊓ f.img V) ⊓ g.ker :=
        inf_right_comm (f.img U) g.ker (f.img V)
      have hcommL : (U ⊓ Kcomp) ⊓ V = (U ⊓ V) ⊓ Kcomp := inf_right_comm U Kcomp V
      rw [hcommM, hcommL]
      have hgU := g.dim_eq (f.img U)
      have hgUV := g.dim_eq (f.img U ⊓ f.img V)
      have hKU := hKcomp U
      have hKUV := hKcomp (U ⊓ V)
      have hNle : dimN (g.img (f.img (U ⊓ V))) ≤ dimN (g.img (f.img U ⊓ f.img V)) :=
        hN (g.mono hinf_uv)
      linarith
    have h6 : latRefund dimL f.ker U V + latRefund dimM g.ker (f.img U) (f.img V) ≤
        latRefund dimL Kcomp U V := by
      unfold latRefund latLeak
      have hcomm1 : (U ⊓ f.ker) ⊓ V = (U ⊓ V) ⊓ f.ker := inf_right_comm U f.ker V
      have hcomm2 : (f.img U ⊓ g.ker) ⊓ f.img V = (f.img U ⊓ f.img V) ⊓ g.ker :=
        inf_right_comm (f.img U) g.ker (f.img V)
      have hcomm3 : (U ⊓ Kcomp) ⊓ V = (U ⊓ V) ⊓ Kcomp := inf_right_comm U Kcomp V
      rw [hcomm1, hcomm2, hcomm3]
      have hfU := f.dim_eq U
      have hfUV := f.dim_eq (U ⊓ V)
      have hgU := g.dim_eq (f.img U)
      have hgUV := g.dim_eq (f.img (U ⊓ V))
      have hKU := hKcomp U
      have hKUV := hKcomp (U ⊓ V)
      have hMle : dimM (f.img (U ⊓ V) ⊓ g.ker) ≤ dimM ((f.img U ⊓ f.img V) ⊓ g.ker) :=
        hM (inf_le_inf_right g.ker hinf_uv)
      linarith
    have h7 : K₁ ≤ K₂ → latRefund dimL K₁ U V ≤ latRefund dimL K₂ U V := by
      intro hK
      unfold latRefund latLeak
      have hleK : U ⊓ K₁ ≤ U ⊓ K₂ := inf_le_inf_left U hK
      have hsup : (U ⊓ K₁) ⊔ ((U ⊓ K₂) ⊓ V) ≤ U ⊓ K₂ := sup_le hleK inf_le_left
      have hinf : (U ⊓ K₁) ⊓ ((U ⊓ K₂) ⊓ V) = (U ⊓ K₁) ⊓ V := by
        apply le_antisymm
        · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
        · exact le_inf inf_le_left (le_inf (inf_le_left.trans hleK) inf_le_right)
      have hm := hmod (U ⊓ K₁) ((U ⊓ K₂) ⊓ V)
      rw [hinf] at hm
      have hdim_sup : dimL ((U ⊓ K₁) ⊔ ((U ⊓ K₂) ⊓ V)) ≤ dimL (U ⊓ K₂) := hL hsup
      linarith
    exact ⟨h1, h2, hinf_uv, h4, h5, h6, h7⟩
  · intro _ _ _ _ _ _ _ _ _ _ h1 h2
    linarith [h2 h1]

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) recycled helper module `Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloor`
(Apache-2.0 source-inline Recycling Pack B, seat C12).

Task 2 (`PePorSlopeFloor`): `SuperSlope` floor: `floor_le`, `pack`, `slope_bound`, `small`, `limit_small`, `const`.

Source-inlined verbatim (namespace rename only; statements and proof scripts unchanged)
from the merged goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194` (Apache-2.0):
- `lean/Conjectures/Bsd/ClosureUpperPorEchoV1/PePorIfaces.lean` (Task 2 definitions and `PePorSlopeFloor`)
- `lean/Conjectures/Bsd/UpperPorSlopeFloor.lean` (proof of `PePorSlopeFloor`)

Upstream source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/RankCircuits/Por/Slope.lean`.

Namespace renames applied:
- `Conjectures.Bsd.UpperPorEchoV1.Por` to `Conjectures.Bsd.Stage2RecycleB.Por`
- `Conjectures.Bsd.UpperPorSlopeFloor` to `Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloor`
- `Conjectures.Bsd.UpperPorSlopeFloorAux` to `Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloorAux`

Dependencies: Mathlib only.
-/

noncomputable section

namespace Conjectures.Bsd.Stage2RecycleB.Por

open Filter
open scoped Topology

/-! ## Task 2: `Por/Slope.lean` -/

/-- Nonnegative rate function with superadditive total matching `Por.Slope`. -/
structure SuperSlope where
  f : {x : ℝ // 0 < x} → ℝ
  nn : ∀ x, 0 ≤ f x
  add : ∀ x y : {x : ℝ // 0 < x},
    x.1 * f x + y.1 * f y ≤ (x.1 + y.1) * f ⟨x.1 + y.1, add_pos x.2 y.2⟩

/-- Infimum of the rate matching `Por.Slope.floor`. -/
def SuperSlope.floor (s : SuperSlope) : ℝ :=
  sInf {v : ℝ | ∃ x : {x : ℝ // 0 < x}, s.f x = v}

/-- Public task 2 (`95 pt`): `floor_le`, `pack`, `slope_bound`, `small`, `limit_small`,
and `const` under doubling equality. -/
def PePorSlopeFloor : Prop :=
  ∀ s : SuperSlope,
    (∀ x, s.floor ≤ s.f x) ∧
    (∀ x y : {x : ℝ // 0 < x}, (y.1 - x.1) * s.f x ≤ y.1 * s.f y) ∧
    (∀ (C D : ℝ), (∀ y : {x : ℝ // 0 < x}, y.1 * s.f y ≤ y.1 * C + D) →
      ∀ x, s.f x ≤ C) ∧
    (∀ a : ℝ, s.floor < a →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : {x : ℝ // 0 < x}, x.1 < δ → s.f x < a) ∧
    (∀ {ι : Type*} (l : Filter ι) (z : ι → {x : ℝ // 0 < x}),
      Tendsto (fun i => (z i).1) l (𝓝 0) →
      Tendsto (fun i => s.f (z i)) l (𝓝 s.floor)) ∧
    ((∀ x : {x : ℝ // 0 < x},
        (x.1 + x.1) * s.f ⟨x.1 + x.1, add_pos x.2 x.2⟩ = x.1 * s.f x + x.1 * s.f x) →
      ∀ x, s.f x = s.floor)

end Conjectures.Bsd.Stage2RecycleB.Por

open Filter
open scoped Topology

namespace Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloorAux

open Conjectures.Bsd.Stage2RecycleB.Por

theorem aux_congr (s : SuperSlope) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a = b) :
    s.f ⟨a, ha⟩ = s.f ⟨b, hb⟩ := by
  subst h
  rfl

theorem aux_add (s : SuperSlope) (x y z : {x : ℝ // 0 < x}) (h : x.1 + y.1 = z.1) :
    x.1 * s.f x + y.1 * s.f y ≤ z.1 * s.f z := by
  obtain ⟨z, hz⟩ := z
  dsimp only at h
  subst h
  exact s.add x y

theorem aux_floor_le (s : SuperSlope) (x : {x : ℝ // 0 < x}) : s.floor ≤ s.f x := by
  unfold SuperSlope.floor
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨y, rfl⟩
    exact s.nn y
  · exact ⟨x, rfl⟩

theorem aux_mult (s : SuperSlope) (x : {x : ℝ // 0 < x}) :
    ∀ n : ℕ, ∀ y : {x : ℝ // 0 < x}, (n : ℝ) * x.1 ≤ y.1 →
      (n : ℝ) * (x.1 * s.f x) ≤ y.1 * s.f y := by
  intro n
  induction n with
  | zero =>
    intro y _
    simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg y.2.le (s.nn y)
  | succ n ih =>
    intro y hy
    have hx := x.2
    have hfx := s.nn x
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast at hy ⊢
    have hxy : x.1 ≤ y.1 := by nlinarith
    rcases eq_or_lt_of_le hxy with h | h
    · have hn : (n : ℝ) * x.1 ≤ 0 := by linarith
      have h3 : (n : ℝ) * (x.1 * s.f x) ≤ 0 := by
        have e : (n : ℝ) * (x.1 * s.f x) = ((n : ℝ) * x.1) * s.f x := by ring
        rw [e]
        exact mul_nonpos_of_nonpos_of_nonneg hn hfx
      have hyx : y = x := Subtype.ext h.symm
      subst hyx
      linarith
    · have hpos : 0 < y.1 - x.1 := sub_pos.mpr h
      have h1 := ih ⟨y.1 - x.1, hpos⟩ (by dsimp only; linarith)
      have h2 := aux_add s x ⟨y.1 - x.1, hpos⟩ y (by dsimp only; ring)
      dsimp only at h1 h2
      linarith

theorem aux_pack (s : SuperSlope) (x y : {x : ℝ // 0 < x}) :
    (y.1 - x.1) * s.f x ≤ y.1 * s.f y := by
  have hx := x.2
  have hy := y.2
  have hfx := s.nn x
  have h1 : ((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) ≤ y.1 / x.1 := Nat.floor_le (div_nonneg hy.le hx.le)
  have h2 : y.1 / x.1 < ((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1' : ((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) * x.1 ≤ y.1 := by
    rwa [le_div_iff₀ hx] at h1
  have h2' : y.1 < (((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) + 1) * x.1 := by
    rwa [div_lt_iff₀ hx] at h2
  have key := aux_mult s x ⌊y.1 / x.1⌋₊ y h1'
  have h3 : (y.1 - x.1) ≤ ((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) * x.1 := by linarith
  have h4 : (y.1 - x.1) * s.f x ≤ (((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) * x.1) * s.f x :=
    mul_le_mul_of_nonneg_right h3 hfx
  have e : (((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) * x.1) * s.f x
      = ((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) * (x.1 * s.f x) := by ring
  linarith

theorem aux_slope (s : SuperSlope) (C D : ℝ)
    (hCD : ∀ y : {x : ℝ // 0 < x}, y.1 * s.f y ≤ y.1 * C + D)
    (x : {x : ℝ // 0 < x}) : s.f x ≤ C := by
  by_contra hcon
  rw [not_le] at hcon
  have hx := x.2
  have hε : 0 < s.f x - C := sub_pos.mpr hcon
  obtain ⟨n, hn⟩ := exists_nat_gt (D / ((s.f x - C) * x.1))
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos : 0 < ((n : ℝ) + 1) * x.1 := by positivity
  have h1 := aux_mult s x (n + 1) ⟨((n : ℝ) + 1) * x.1, hpos⟩ (by push_cast; exact le_rfl)
  have h2 := hCD ⟨((n : ℝ) + 1) * x.1, hpos⟩
  have h3 : D < n * ((s.f x - C) * x.1) := (div_lt_iff₀ (mul_pos hε hx)).mp hn
  dsimp only at h1 h2
  push_cast at h1
  have h4 : 0 ≤ (s.f x - C) * x.1 := (mul_pos hε hx).le
  nlinarith

theorem aux_small (s : SuperSlope) (a : ℝ) (ha : s.floor < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : {x : ℝ // 0 < x}, x.1 < δ → s.f x < a := by
  have hne : ({v : ℝ | ∃ x : {x : ℝ // 0 < x}, s.f x = v}).Nonempty :=
    ⟨s.f ⟨1, one_pos⟩, ⟨_, rfl⟩⟩
  obtain ⟨b, ⟨x0, hx0⟩, hb⟩ := exists_lt_of_csInf_lt hne ha
  subst hx0
  have hx0pos := x0.2
  have hb0 := s.nn x0
  have hapos : 0 < a := lt_of_le_of_lt hb0 hb
  refine ⟨x0.1 * (a - s.f x0) / a, div_pos (mul_pos hx0pos (sub_pos.mpr hb)) hapos, ?_⟩
  intro x hx
  have hx' : x.1 * a < x0.1 * (a - s.f x0) := (lt_div_iff₀ hapos).mp hx
  have hxpos := x.2
  have hxlt : x.1 < x0.1 := by nlinarith
  have hp := aux_pack s x x0
  by_contra hcon
  rw [not_lt] at hcon
  have hm : 0 ≤ (x0.1 - x.1) * (s.f x - a) :=
    mul_nonneg (sub_nonneg.mpr hxlt.le) (sub_nonneg.mpr hcon)
  nlinarith

theorem aux_limit (s : SuperSlope) {ι : Type*} (l : Filter ι) (z : ι → {x : ℝ // 0 < x})
    (hz : Tendsto (fun i => (z i).1) l (𝓝 0)) :
    Tendsto (fun i => s.f (z i)) l (𝓝 s.floor) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with i
    exact lt_of_lt_of_le ha (aux_floor_le s (z i))
  · intro a ha
    obtain ⟨δ, hδ, hsmall⟩ := aux_small s a ha
    have hev := (tendsto_order.1 hz).2 δ hδ
    filter_upwards [hev] with i hi
    exact hsmall (z i) hi

theorem aux_const (s : SuperSlope)
    (hd : ∀ x : {x : ℝ // 0 < x},
        (x.1 + x.1) * s.f ⟨x.1 + x.1, add_pos x.2 x.2⟩ = x.1 * s.f x + x.1 * s.f x)
    (x : {x : ℝ // 0 < x}) : s.f x = s.floor := by
  have hdouble : ∀ y : {x : ℝ // 0 < x}, s.f ⟨y.1 + y.1, add_pos y.2 y.2⟩ = s.f y := by
    intro y
    have h := hd y
    have hy := y.2
    have hne : (y.1 + y.1) ≠ 0 := by positivity
    have h' : (y.1 + y.1) * s.f ⟨y.1 + y.1, add_pos y.2 y.2⟩ = (y.1 + y.1) * s.f y := by
      rw [h]; ring
    exact mul_left_cancel₀ hne h'
  obtain ⟨x, hx⟩ := x
  have hiter : ∀ n : ℕ, ∀ h : 0 < x * (1 / 2 : ℝ) ^ n, s.f ⟨x * (1 / 2 : ℝ) ^ n, h⟩ = s.f ⟨x, hx⟩ := by
    intro n
    induction n with
    | zero =>
      intro h
      exact aux_congr s _ _ h hx (by ring)
    | succ n ih =>
      intro h
      have h' : 0 < x * (1 / 2 : ℝ) ^ n := by positivity
      calc s.f ⟨x * (1 / 2 : ℝ) ^ (n + 1), h⟩
          = s.f ⟨x * (1 / 2 : ℝ) ^ (n + 1) + x * (1 / 2 : ℝ) ^ (n + 1), add_pos h h⟩ :=
            (hdouble ⟨x * (1 / 2 : ℝ) ^ (n + 1), h⟩).symm
        _ = s.f ⟨x * (1 / 2 : ℝ) ^ n, h'⟩ := aux_congr s _ _ _ _ (by ring)
        _ = s.f ⟨x, hx⟩ := ih h'
  apply le_antisymm _ (aux_floor_le s ⟨x, hx⟩)
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨δ, hδ, hsmall⟩ := aux_small s (s.f ⟨x, hx⟩) hcon
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hx) (by norm_num : (1 / 2 : ℝ) < 1)
  have hpos : 0 < x * (1 / 2 : ℝ) ^ n := by positivity
  have hlt : x * (1 / 2 : ℝ) ^ n < δ := by
    have := (lt_div_iff₀ hx).mp hn
    linarith [mul_comm x ((1 / 2 : ℝ) ^ n)]
  have hfin := hsmall ⟨x * (1 / 2 : ℝ) ^ n, hpos⟩ hlt
  rw [hiter n hpos] at hfin
  exact lt_irrefl _ hfin

end Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloorAux

theorem Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloor : (Conjectures.Bsd.Stage2RecycleB.Por.PePorSlopeFloor) := by
  intro s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloorAux.aux_floor_le s
  · exact Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloorAux.aux_pack s
  · exact Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloorAux.aux_slope s
  · exact Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloorAux.aux_small s
  · intro ι l z hz
    exact Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloorAux.aux_limit s l z hz
  · exact Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloorAux.aux_const s

end

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Stage-2 (RankUpper) Recycling Pack B aggregator `Conjectures.Bsd.Stage2RecycleB` (seat C12).

Re-exports the twenty source-inlined helper modules of this pack and bundles their
statements into the single carrier theorem `Conjectures.Bsd.Stage2RecycleB`:
- Por/Echo inequality family (ten modules `Conjectures.Bsd.Stage2RecycleB.UpperPor*` and `Conjectures.Bsd.Stage2RecycleB.UpperEcho*`),
  each depending on Mathlib only;
- Assembly-core ledger family (ten modules `Conjectures.Bsd.Stage2RecycleB.UpperAsmCore*V1`), depending on Mathlib,
  the two inlined certificate modules `Conjectures.Bsd.Stage2RecycleB.AsmCertsPure` and `Conjectures.Bsd.Stage2RecycleB.AsmCertsLedger`, and the
  merged clean module `Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces`.
Also re-exports the additive seat C12 companion `Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreBankApplicable`
(applicable form of the Bank lemma; not part of the bundled verbatim statement below).

Source attribution: goldbach-proofs mirror at `a59f38bcb745ab54448585e607055e13c27b7194`
(Apache-2.0) and openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
see the header of each re-exported module for exact per-file provenance.
-/

theorem Conjectures.Bsd.Stage2RecycleB :
    (Conjectures.Bsd.Stage2RecycleB.Por.PePorRatioZoom ∧
      Conjectures.Bsd.Stage2RecycleB.Por.PePorSlopeFloor ∧
      Conjectures.Bsd.Stage2RecycleB.Por.PePorRefundDiamond ∧
      Conjectures.Bsd.Stage2RecycleB.Por.PePorBrakeFuel ∧
      Conjectures.Bsd.Stage2RecycleB.Por.PePorColdHotMotion ∧
      Conjectures.Bsd.Stage2RecycleB.Echo.PeEchoLaxOrder ∧
      Conjectures.Bsd.Stage2RecycleB.Echo.PeEchoTwinsEquiv ∧
      Conjectures.Bsd.Stage2RecycleB.Echo.PeEchoForkContract ∧
      Conjectures.Bsd.Stage2RecycleB.Echo.PeEchoBreathSlotFee ∧
      Conjectures.Bsd.Stage2RecycleB.Echo.PeEchoAudibleResonance) ∧
    (Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreFairwayProp ∧
      Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreHoardProp ∧
      Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreFreightProp ∧
      Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreStadiumProp ∧
      Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreBoxOfficeProp ∧
      Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreTourProp ∧
      Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreBankProp ∧
      Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreTowProp ∧
      Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreAirportProp ∧
      Conjectures.Bsd.Stage2RecycleB.AsmCore.AsmCoreClutchProp) :=
  ⟨⟨Conjectures.Bsd.Stage2RecycleB.UpperPorRatioZoom, Conjectures.Bsd.Stage2RecycleB.UpperPorSlopeFloor, Conjectures.Bsd.Stage2RecycleB.UpperPorRefundAlgebra, Conjectures.Bsd.Stage2RecycleB.UpperPorBrakeFuel, Conjectures.Bsd.Stage2RecycleB.UpperPorColdHotTable, Conjectures.Bsd.Stage2RecycleB.UpperEchoLaxOrder, Conjectures.Bsd.Stage2RecycleB.UpperEchoTwinsEquiv, Conjectures.Bsd.Stage2RecycleB.UpperEchoForkContract, Conjectures.Bsd.Stage2RecycleB.UpperEchoBreathSaturate, Conjectures.Bsd.Stage2RecycleB.UpperEchoAudibleResonance⟩,
    ⟨Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreFairwayV1, Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreHoardV1, Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreFreightV1, Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreStadiumV1, Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreBoxofficeV1, Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreTourV1, Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreBankV1, Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreTowV1, Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreAirportV1, Conjectures.Bsd.Stage2RecycleB.UpperAsmCoreClutchV1⟩⟩

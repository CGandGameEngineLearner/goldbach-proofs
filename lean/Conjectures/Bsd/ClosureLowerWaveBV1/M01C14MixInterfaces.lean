import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

/-!
Pure signature-only interfaces for Wave B Part 1 (`Mix.RestorationThm`, `C14.Back`,
`C14.Affordable + Mix.Energy/Transfer`, and `C14.SimultaneousReturns`),
strictly disjoint from Wave A (`p277`: `C07.Stage`, `C08.SplitSpine`, `C06.Stage`).

Reuses `Conjectures.Bsd.ClosureExportRadcomMegaC14C15` verbatim (including non-vacuous
`Book2Keep.Bookable2`) with zero duplicate shadow declarations and zero proof bodies.

Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- `OAI/NumberTheory/BSD/RADCOM/Mix/{Restore,Restoration,Variation,Shorten}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C14/Back/{Defs,Rules,PriceRules,Sector,Local,LocalKit}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C14/Affordable.lean`
- `OAI/NumberTheory/BSD/RADCOM/Mix/{EnergyAlgebra,EnergySlope,Transfer,TransferAPI,TransferSplit}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C14/{Returns,SimultaneousReturns}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C14/Stage/{Assembly,Exit,Grid,Noon,Shelf,Spark,Torch,Zed}.lean`
-/

noncomputable section

namespace Conjectures.Bsd.LowerWaveBV1

open Filter
open Conjectures.Bsd.SeedC03 (Sheet Coh)
open Conjectures.Bsd.SeedC03.Sheet (Arr Ob)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back backKit)
open Conjectures.Bsd.MegaC14C15.Coh (Affordable BHost Regular Free)

/-! ## Task 1: Free Auxiliary Restoration (`Mix/{Restore,Restoration,Variation,Shorten}.lean`) -/

/-- Sub-contract for rank-one auxiliary restoration families with kernel preservation. -/
class RestorationCore : Prop where
  reaches_of_aux_step {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.Here]
    (gs : GaugeSpec T.E) (M : Mix T W a) [Mix.Laws M] [Mix.Action M gs] [Mix.Energy M]
    (hℂ : Nonempty (W.Linear ℂ))
    {b : Mix.Frame a} {Q P D : HMat ℕ} :
    b.OK Q → b.OK P → D.Step → D.On b.aux → hmatInner D b.gram = 0 →
    P - D ≤ Q → ∃ s : Finset (Back W.G).Arr, M.Reaches b Q P s
  restoration_from_core {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.Here]
    (gs : GaugeSpec T.E) (M : Mix T W a) [Mix.Laws M] [Mix.Action M gs] [Mix.Energy M]
    (hℂ : Nonempty (W.Linear ℂ)) :
    Mix.Restores M

/-- Zero-gap glue proposition yielding `MegaC14C15.Mix.RestorationThm`. -/
def GlueRestorationThm : Prop :=
  ∀ [RestorationCore], Mix.RestorationThm

/-! ## Task 2: Dual `Back` Category Laws (`C14/Back/{Defs,Rules,PriceRules,Sector,Local,LocalKit}.lean`) -/

/-- Dual `Back` mirror laws plus `BHost`/`Regular`/`Free` dual cut compatibility contracts. -/
class C14BackGenericTheory : Prop where
  mirror_laws (C : Sheet) : (backKit C).Laws
  bhost_le_full (W : Coh) {A : W.C.Ob} {X : (Back W.G).Cut} :
    BHost W A X → X ≤ (Coh.H W A).full
  regular_bpre_cost (W : Coh) [W.Metric] {A : W.C.Ob} {X : (Back W.G).Cut} :
    Regular W A X → Coh.cost W A X = W.d A - W.deg A (Sheet.obOrth (W.η.ob A) X)
  free_zero_cost (W : Coh) [W.Metric] {A : W.C.Ob} {X : (Back W.G).Cut} :
    Free W A X → Coh.cost W A X = 0

/-- Zero-gap glue proposition yielding `MegaC14C15.Sheet.BackAPI`. -/
def GlueBackAPI : Prop :=
  ∀ [C14BackGenericTheory], Sheet.BackAPI

/-! ## Task 3: Affordable Cuts, Energy & Transfer (`C14/Affordable.lean`, `Mix/{Energy*,Transfer*}`) -/

/-- Combined non-vacuous contract for `Coh.Affordable.API`, `Mix.EnergyService`, and
`Mix.TransferAPI` over `MegaC14C15`. -/
class AffordableTransferBundle : Prop where
  affordable : Coh.Affordable.API
  energy : Mix.EnergyService
  transfer : Mix.TransferAPI

/-! ## Task 4: Simultaneous Returns (`C14/{Returns,SimultaneousReturns}.lean`, `C14/Stage/*`) -/

/-- Witness package certifying simultaneous return cuts across all `a` axes at prime `p ∈ Ps`. -/
structure ReturnsPostWitness {T : Tower} {W : Coh} {a : ℕ} [W.Here]
    (Ps : GoodSet) (gs : GaugeSpec T.E) (M : Mix T W a)
    (p : Nat.Primes) (C : ℝ) (post : Fin a → Mix.Post a) : Prop where
  mem_good : p ∈ Ps
  exists_scale :
    ∃ R > C, ∃ c : Fin a → ℤ, ∀ i,
      C * R < (c i : ℝ) ^ 2 ∧ M.Returns gs (W.place (some p)) R (c i) (post i)

/-- Sweet-spot contract for `C14.SimultaneousReturns` over non-vacuous `C15.Final`. -/
class SimultaneousReturnsTheory : Prop where
  witness {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
    (M : Mix T W a) [Mix.Core M gs hd bm] [Mix.Energy M] [Mix.Transfer M gs]
    [Mix.Translates gs M Ps] [Mix.Restores M]
    (cfg : C15.Final T W Ps a)
    {p : Nat.Primes} (hp : p ∈ Ps) (C : ℝ)
    (post : Fin a → Mix.Post a) (dir : ∀ i, (post i).lane.1 = i) :
    ReturnsPostWitness Ps gs M p C post

/-- Zero-gap glue proposition yielding `MegaC14C15.Mix.ReturnsThm`. -/
def GlueReturnsThm : Prop :=
  ∀ [SimultaneousReturnsTheory], Mix.ReturnsThm

end Conjectures.Bsd.LowerWaveBV1

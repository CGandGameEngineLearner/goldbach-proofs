import Mathlib
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Goldbach.BsdClosureExportArithEnv

/-!
Faithful AirBudget V4 interface fixing Audit Bug 4
(`FaithfulBalletAirDown.lean:115`, where `TrueAir.Assembly.Param.dsq`
replaced the real hyperbolic SPD metric with a flat Euclidean formula,
making `gain = 0` identically, `Gear r` empty, `AirBudgetV2` vacuous,
and `AirBudgetDeliversCellTestsV2 ↔ Frozen.HwTestsProvider`).

Directly reuses the already-merged `Conjectures.Bsd.ClosureDotPort02.AssemblyLayout`
(which transitively imports `AssemblyGain`, `AssemblyParam`, `AssemblyRecipe`,
`SPDBasic`, `SPDBinary`, `SPDChord`, and `ClosureHwCelltestsRadial.Part1` over
the exact canonical `Conjectures.Bsd.SeedTests.Window`!).

Sources (openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0):
- OAI/NumberTheory/RankCircuits/Assembly/{Gain,Param,Recipe,Layout,Deliver,Air}.lean

No extra public theorems, lemmas, or typeclass instances are exported.
-/

noncomputable section

namespace Conjectures.Bsd.PatchUpperBalletAirV4.Air

abbrev Param := OAI.NumberTheory.RankCircuits.Assembly.Param
abbrev Gear := OAI.NumberTheory.RankCircuits.Assembly.Gear
abbrev Recipe := OAI.NumberTheory.RankCircuits.Assembly.Recipe
abbrev Strip := OAI.NumberTheory.RankCircuits.Assembly.Strip
abbrev Return := OAI.NumberTheory.RankCircuits.Assembly.Return
abbrev Layout := OAI.NumberTheory.RankCircuits.Assembly.Layout
abbrev Budget := @OAI.NumberTheory.RankCircuits.Assembly.Budget
abbrev Budgets := OAI.NumberTheory.RankCircuits.Assembly.Budgets

/-- Verbatim `airspace` (OAI/NumberTheory/RankCircuits/Assembly/Air.lean:45). -/
def airspace (e : Conjectures.Bsd.SeedEc.Env) : Set Nat.Primes :=
  (e.bad : Set Nat.Primes)ᶜ

/-- Verbatim `AirBudget` (OAI/NumberTheory/RankCircuits/Assembly/Air.lean:45-46)
using genuine hyperbolic SPD `Gear` and `Budgets` from `ClosureDotPort02.AssemblyLayout`. -/
def AirBudgetV4 (e : Conjectures.Bsd.SeedEc.Env) : Prop :=
  OAI.NumberTheory.RankCircuits.Assembly.Budgets (airspace e) e.θ e.flip (e.r : ℝ)

/-- Verbatim `AirBudget.tests` (OAI/NumberTheory/RankCircuits/Assembly/Air.lean:48-51)
over `SeedEc.Env` and `SeedTests.Window.CellTests` — non-vacuous because
`0 < e.r` gives `Nonempty (Gear (e.r : ℝ))` via `Gear.choose`! -/
def AirBudgetDeliversCellTestsV4 : Prop :=
  ∀ (e : Conjectures.Bsd.SeedEc.Env),
    AirBudgetV4 e →
    ∀ (r : ℕ), (r = 0 ∨ r = e.r ∧ e.Untwisted) →
    ∀ T : Set Nat.Primes, Tᶜ.Finite →
      ∃ S ⊆ T, Sᶜ.Finite ∧
        Conjectures.Bsd.SeedTests.Window.CellTests S e.θ e.flip r

end Conjectures.Bsd.PatchUpperBalletAirV4.Air

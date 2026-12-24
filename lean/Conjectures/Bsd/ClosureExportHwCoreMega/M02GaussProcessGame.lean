import Mathlib

/-!
Faithful zero-sugar signature export for HeckeWeil M Gaussian probability
models, tilts, scans, walks, and adaptive branch games.
Disjoint from M.Gauss.Mills slices in ErZeroMacro.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/M/Gauss/{Centered,Model,Tilt,Reader}
- OAI/NumberTheory/HeckeWeil/M/{Scan,Walk,Game}
-/

noncomputable section

namespace Conjectures.Bsd.HwCoreMega.M

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology

/-- Sample space of real-valued Gaussian observables indexed by `ι`. -/
abbrev Sample (ι : Type*) := ι → ℝ

/-- Measurable observable on `Sample ι`. -/
structure RV (ι : Type*) where
  eval : Sample ι → ℝ
  measurable : Measurable eval

/-- Centered Gaussian law with variance `v`. -/
structure Centered (μ : Measure ℝ) (v : ℝ) : Prop where
  nonneg : 0 ≤ v
  isGauss : μ = gaussianReal 0 v.toNNReal

/-- Centered Gaussian family model over index set `ι`. -/
structure GaussModel (ι : Type*) where
  P : Measure (Sample ι)
  prob : IsProbabilityMeasure P
  c : RV ι → RV ι → ℝ
  symm : ∀ X Y, c X Y = c Y X
  var_nonneg : ∀ X, 0 ≤ c X X
  law : ∀ X, Centered (P.map X.eval) (c X X)

/-- Upper-tail spike event `{ω | u ≤ X ω}`. -/
def spike {ι : Type*} (X : RV ι) (u : ℝ) : Set (Sample ι) :=
  {ω | u ≤ X.eval ω}

/-- Union event that some observable in family `X` reaches threshold `u`. -/
def scan {ι J : Type*} (X : J → RV ι) (u : ℝ) : Set (Sample ι) :=
  ⋃ i, spike (X i) u

/-- A threshold query on a single key with boolean outcome. -/
structure Ask (ι : Type*) where
  key : ι
  t : ℝ
  yes : Bool

/-- Adaptive query history, newest question first. -/
abbrev History (ι : Type*) := List (Ask ι)

/-- Predicate that a history queries only keys in `Q`. -/
def History.uses {ι : Type*} (h : History ι) (Q : Set ι) : Prop :=
  ∀ q ∈ h, q.key ∈ Q

/-- Event of sample consistency with a single threshold answer. -/
def Ask.event {ι : Type*} (q : Ask ι) : Set (Sample ι) :=
  if q.yes then {ω | q.t ≤ ω q.key} else {ω | q.t ≤ ω q.key}ᶜ

/-- Event of sample consistency with an entire history. -/
def History.event {ι : Type*} : History ι → Set (Sample ι)
  | [] => univ
  | q :: h => History.event h ∩ q.event

/-- Superadditive budget on adaptive query histories. -/
structure Game (ι : Type*) where
  budget : History ι → ℝ
  nonneg : ∀ h, 0 ≤ budget h
  branch : ∀ (h : History ι) (i : ι) (t : ℝ),
    budget (⟨i, t, true⟩ :: h) + budget (⟨i, t, false⟩ :: h) ≤ budget h

/-- Finite signed-measure interface on measurable splits and increasing limits. -/
structure Charge {α : Type*} [MeasurableSpace α] (p : Set α → ℝ) : Prop where
  split : ∀ (s : Set α) {t : Set α}, MeasurableSet t → p (s ∩ t) + p (s \ t) = p s
  cont : ∀ {f : ℕ → Set α}, Monotone f → Tendsto (fun n => p (f n)) atTop (𝓝 (p (⋃ n, f n)))

/-- Sub-sigma-algebra readable from keys in `Q`. -/
def fields {ι : Type*} (Q : Set ι) : MeasurableSpace (Sample ι) :=
  ⨆ i : {x : ι // x ∈ Q}, MeasurableSpace.comap (fun ω : Sample ι => ω i.val) inferInstance

/-- Payoff achievable on keys `Q` inside a branch game. -/
def Game.Gets {ι : Type*} (g : Game ι) (Q : Set ι) (p : Set (Sample ι) → ℝ) : Prop :=
  ∀ h : History ι, h.uses Q → p h.event ≤ g.budget h

/-- Finite-step adaptive walk over Gaussian coordinates. -/
structure Walk (ι : Type*) where
  steps : ℕ
  time : Fin steps → ℝ
  time_pos : ∀ k, 0 < time k
  coord : Fin steps → ι

/-- Core fork-splitting law for adaptive games (M.Game). -/
def GameForkProp : Prop :=
  ∀ (ι : Type) (g : Game ι) (Q : Set ι) (a : Set (Sample ι))
    (p q : Set (Sample ι) → ℝ),
    MeasurableSet[fields Q] a →
    Charge p → Charge q →
    g.Gets Q p → g.Gets Q q →
    g.Gets Q (fun s => p (s ∩ a) + q (s \ a))

/-- Tail union bound for centered unit-variance Gaussian scan (M.Scan). -/
def ScanTailProp : Prop :=
  ∀ (ι J : Type) [Fintype J] (S : GaussModel ι) (Y : J → RV ι) (u : ℝ),
    (∀ i, S.c (Y i) (Y i) = 1) →
    S.P.real (scan Y u) ≤ (Fintype.card J : ℝ) * (gaussianReal 0 1).real (Ici u)

end Conjectures.Bsd.HwCoreMega.M

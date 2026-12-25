import Conjectures.Cuts.Refute79862646144ed6bb44188e94.MarkedContradiction
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Transverse
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Annuli

/-! # An upper bound for the mass of the interior mark -/

open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Peres

variable {E X Ω Z : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    {π : Measure E} {ν : Measure Ω}

/-- Common innovation variance and spatial entropy rates for all shifts. -/
structure CircleObservations (π : Measure E) (X : Type*) where
  H : E → X → ℕ → ℝ
  G : E → X → ℕ → ℝ
  K : ℝ
  σ : ℝ
  entropy : 1 ≤ K
  variance : 0 < σ
  grids : ∀ a : ℕ, ∃ (points : ℕ → Finset X) (D : ℝ), 0 ≤ D ∧
    Strip.GridLaws π points (fun e x j => H e x (j-a)) (fun e x j => G e x (j-a)) K σ D ∧
    Strip.Oscillation π points (fun e x j => H e x (j-a)) (fun e x j => G e x (j-a))

structure MarkedSample (π : Measure E) (ν : Measure Ω) (X : Type*) where
  base : Ω → E
  measurable : AEMeasurable base ν
  dominated : ν.map base ≤ π
  x : Ω → X
  b : Ω → ℝ
  q : Ω → ℝ
  aperture : ∀ᵐ ω ∂ν, b ω ≤ 1/2
  slope_bound : ∀ᵐ ω ∂ν, |q ω| ≤ b ω
  R : Set Ω
  measurable_R : MeasurableSet R

variable (F : CircleObservations π X) (S : MarkedSample π ν X)

def CircleObservations.τ := Strip.tolerance F.K F.σ
theorem CircleObservations.τ_pos : 0 < F.τ := Strip.tolerance_pos F.entropy F.variance

def MarkedSample.read (H : E → X → ℕ → ℝ) (a : ℕ) (j : ℕ) (ω : Ω) :=
  H (S.base ω) (S.x ω) (j - a)

/-- The center list may depend on the mark, fields and scale window. Only
the local implication, on one good level, is required of the pivot argument. -/
structure LocalFrames (F : CircleObservations π X) (S : MarkedSample π ν X)
    (Z : Type*) where
  lists : ℕ → Finset (ℕ → Z)
  success : E → ℕ → Z → Prop
  osc : E → ℕ → Z → ℝ
  C : ℝ
  B : ℝ
  D : ℝ
  net : AnnulusNet π lists success osc C
  cutoff : 0 < B
  oscillations : 25 * C ≤ B ^ 2
  nonneg : 0 ≤ D
  exclude : ∀ᵐ ω ∂ν, ω ∈ S.R → ∀ᶠ J : ℕ in atTop, ∃ z ∈ lists J,
    ∀ j ∈ Finset.Ico J (2 * J), success (S.base ω) j (z j) →
      |osc (S.base ω) j (z j)| ≤ B →
      abs (F.H (S.base ω) (S.x ω) j - S.b ω * |F.G (S.base ω) (S.x ω) j|) ≤ D

open Transverse

/-- The raw data at a fixed enlargement. The two martingale limits
and the estimate for the final residual will be derived below. -/
structure Resolution (F : CircleObservations π X) (S : MarkedSample π ν X)
    (a : ℕ) (L : ℝ) where
  filtration : Filtration ℕ mΩ
  visible : StronglyMeasurable[filtration 0] S.b
  signed : TransverseData ν filtration
  G : ∀ j, Field ν (filtration j) (S.read F.G a j)
  H : ∀ j, Field ν (filtration j) (S.read F.H a j)
  corr : Correction ν (slope ν filtration S.q) (slopeLimit ν filtration S.q)
  B : ℝ
  budget : 0 < B
  energy : ∀ᶠ J in atTop, block corr.fieldEnergy J ≤ B
  rotation : ∀ᶠ j in atTop, ∀ φ : Ω → ℝ, Measurable[filtration j] φ → (∀ ω, |φ ω| ≤ 1) →
    |∫ ω, φ ω * (signed.density j ω - (G j).exterior ω +
      slopeLimit ν filtration S.q ω * (H j).exterior ω) ∂ν| ≤ corr.cost j
  location : ∀ᶠ J in atTop, block (fun j =>
    (∫ ω, |(G j).exterior ω - (G j).center ω| + |(H j).exterior ω - (H j).center ω| ∂ν) +
    (∫ ω, |S.read F.G a j ω - (G j).center ω| + |S.read F.H a j ω - (H j).center ω| ∂ν)) J ≤ L

variable {F S} {a : ℕ} {L : ℝ}

theorem MarkedSample.q_bound (S : MarkedSample π ν X) :
    ∀ᵐ ω ∂ν, |S.q ω| ≤ 1/2 :=
  (S.slope_bound.and S.aperture).mono fun _ h => h.1.trans h.2

variable [IsFiniteMeasure ν]

namespace Resolution

variable (D : Resolution F S a L)

def level (j : ℕ) : Level ν (D.signed.density j) (S.read F.G a j)
    (slope ν D.filtration S.q j) (S.read F.H a j) (slopeLimit ν D.filtration S.q) where
  F := D.filtration j
  le := D.filtration.le j
  m_meas := (D.signed.adapted j).aestronglyMeasurable
  m_int := D.signed.integrable j
  G := D.G j
  H := D.H j
  projection := slope_ae_eq_condExp ν D.filtration S.q j

def estimate : TransverseEstimate ν D.signed.density (S.read F.G a)
    (slope ν D.filtration S.q) (S.read F.H a) L where
  P := slopeLimit ν D.filtration S.q
  level := D.level
  correction := D.corr
  meanSquare := tendsto_integral_sq_slope ν D.filtration S.q (by norm_num : (0:ℝ) ≤ 1/2)
    S.q_bound
  B := D.B
  positive := D.budget
  energy := D.energy
  weak := D.rotation
  location := D.location

include D
theorem integrable_aperture : Integrable S.b ν := by
  refine (integrable_const (1/2 : ℝ)).mono'
    (D.visible.mono (D.filtration.le 0)).aestronglyMeasurable ?_
  filter_upwards [S.slope_bound, S.aperture] with ω hq hb
  rwa [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hq)]

set_option maxHeartbeats 650000 in
/-- At a fixed enlargement the interior mass has an explicit upper
bound proportional to the location error. -/
theorem bound [IsFiniteMeasure π] (A : LocalFrames F S Z) (hL : 0 ≤ L) :
    F.τ / 10 / 2 * (ν S.R).toReal ≤ L := by
  by_contra! h
  have hr : 0 < ν S.R := by
    by_contra! hn
    have : ν S.R = 0 := nonpos_iff_eq_zero.mp hn
    rw [this, ENNReal.toReal_zero, mul_zero] at h
    exact h.not_ge hL
  obtain ⟨points, D', hD', hl, ho⟩ := F.grids a
  have net := Strip.net_of_grid F.entropy F.variance hD' hl ho
  have hw := coneWindows_of_annuli (h := observed F.H S.base S.x) (g := observed F.G S.base S.x)
    S.measurable S.dominated A.net A.cutoff A.oscillations A.exclude
  exact marked_contradiction (x := S.x) (H := fun e x j => F.H e x (j-a))
    (G := fun e x j => F.G e x (j-a)) D.signed S.measurable S.dominated
    S.measurable_R hr A.nonneg F.τ_pos S.aperture D.visible D.integrable_aperture
    S.slope_bound (fun j => (D.H j).circle_int) (fun j => (D.G j).circle_int)
    (hw.mono fun _ hi hiR => hi hiR a) net (D.estimate.eventually_le h)

end Resolution

/-- Uniformity of the energy bound across enlargements is unnecessary. -/
theorem interior_null [IsFiniteMeasure π] (A : LocalFrames F S Z)
    (D : ∀ ε : ℝ, 0 < ε → ∃ a : ℕ, Nonempty (Resolution F S a ε)) :
    ν S.R = 0 := by
  by_contra h
  have hr : 0 < (ν S.R).toReal := ENNReal.toReal_pos h (measure_ne_top ν _)
  have ht := F.τ_pos
  have hp : 0 < F.τ / 10 / 2 * (ν S.R).toReal := by positivity
  obtain ⟨a, ⟨d⟩⟩ := D _ (half_pos hp)
  exact (half_lt_self hp).not_ge (d.bound A (half_pos hp).le)

end Peres
end

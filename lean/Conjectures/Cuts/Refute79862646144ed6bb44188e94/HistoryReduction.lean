import Conjectures.Cuts.Refute79862646144ed6bb44188e94.FieldReduction
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.AbsoluteContinuity

/-!
# A sufficient condition for the resolution input using actual grid laws

The extension uses a single Markov kernel on the full history, both
before and after passage to the limit. Prelimit observations are the
transverse values at the actual finite-grid pivot. The L¹ bound,
absolute continuity of the signed measures, conditional projections
and the weak test estimate are derived in this file or its imports.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Peres.FieldModel

open GridMark Frame.Grid Transverse

variable (A : FieldModel) {L : ℝ}

abbrev Law (L : ℝ) := Limit A.π A.H A.G L

def locationMark (z : Raw A.E) : ℂ := z.2.1.val

theorem location_meas : Measurable A.locationMark :=
  measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)

variable {A} (N : A.Law L)

abbrev pre (n : ℕ) : Measure (Raw A.E) :=
  (sequence A.π A.H A.G L (N.φ n) : Measure (Raw A.E))

def transverse (n : ℕ) : Raw A.E → ℝ :=
  (paths (N.φ n)).markedTransverse (values A.H (N.φ n)) (values A.G (N.φ n))

theorem first_moment (hL : 0 ≤ L) (n : ℕ) :
    Integrable (transverse N n) (pre N n) ∧
      (∫ z, |transverse N n z| ∂pre N n) ≤ 21 / 2 * (L + 2) :=
  (paths (N.φ n)).marked_first_moment A.π (site (N.φ n))
    (A.observableH _) (A.observableG _) (by linarith)

structure LabelKernel (A : FieldModel) where
  Λ : Type
  [meas : MeasurableSpace Λ]
  κ : Kernel (Raw A.E) Λ
  [prob : IsMarkovKernel κ]

instance {A : FieldModel} (K : LabelKernel A) : MeasurableSpace K.Λ := K.meas
instance {A : FieldModel} (K : LabelKernel A) : IsMarkovKernel K.κ := K.prob

variable (K : LabelKernel A)

def extend : Extension N where
  Ω := Raw A.E × K.Λ
  meas := inferInstance
  ν := (N.law : Measure (Raw A.E)) ⊗ₘ K.κ
  finite := inferInstance
  raw := Prod.fst
  measurable := measurable_fst
  projected := Measure.fst_compProd _ _

/-- The missing history data are given as observations, nesting,
and conditional probabilities for each initial segment. -/
structure HistoryData (N : A.Law L) (K : LabelKernel A) where
  view : ℕ → Localization.Observation (N.law : Measure (Raw A.E))
    (pre N) A.locationMark (transverse N) K.Λ
  parent : ∀ j, Fin (view (j + 1)).count → Fin (view j).count
  prefix_eq : ∀ j l, (view j).read l = parent j ((view (j + 1)).read l)
  increasing : ∀ j i, ((view j).branch (parent j i)).exterior ≤
    ((view (j + 1)).branch i).exterior
  probabilities : ∀ j, (view j).Probabilities K.κ (N.law : Measure (Raw A.E))
  preprobabilities : ∀ j n, (view j).Probabilities K.κ (pre N n)

variable {N K}

def HistoryData.nested (T : HistoryData N K) (hL : 0 ≤ L) :
    Localization.Nested (N.law : Measure (Raw A.E)) (pre N)
      A.locationMark (transverse N) K.κ where
  view := T.view
  parent := T.parent
  prefix_eq := T.prefix_eq
  increasing := T.increasing
  probabilities := T.probabilities
  preprobabilities := T.preprobabilities
  measurableX := A.location_meas
  integrableM n := (first_moment N hL n).1
  C := 21 / 2 * (L + 2)
  bound n := (first_moment N hL n).2

variable (N K)

abbrev labelled (n : ℕ) := (pre N n) ⊗ₘ K.κ
def markedM (n : ℕ) (z : Raw A.E × K.Λ) : ℝ := transverse N n z.1

variable {N K}

/-- The harmonic estimates need only be stated for each fixed
enlargement, on this actual filtration. -/
structure ExteriorData (N : A.Law L) (K : LabelKernel A) (hL : 0 ≤ L) (a : ℕ) where
  history : HistoryData N K
  visible : StronglyMeasurable[(history.nested hL).filtration 0] (extend N K).sample.b
  G : ∀ j, Field (extend N K).ν ((history.nested hL).filtration j)
    ((extend N K).sample.read A.circles.fields.G a j)
  H : ∀ j, Field (extend N K).ν ((history.nested hL).filtration j)
    ((extend N K).sample.read A.circles.fields.H a j)
  corr : Correction (extend N K).ν
    (slope (extend N K).ν (history.nested hL).filtration (extend N K).sample.q)
    (slopeLimit (extend N K).ν (history.nested hL).filtration (extend N K).sample.q)


namespace ExteriorData

variable {hL : 0 ≤ L} {a : ℕ} (D : ExteriorData N K hL a)

abbrev tower := (D.history.nested hL).system

def level (j : ℕ) : Level (extend N K).ν (D.tower.data.density j)
    ((extend N K).sample.read A.circles.fields.G a j)
    (slope (extend N K).ν (D.history.nested hL).filtration (extend N K).sample.q j)
    ((extend N K).sample.read A.circles.fields.H a j)
    (slopeLimit (extend N K).ν (D.history.nested hL).filtration (extend N K).sample.q) where
  F := (D.history.nested hL).filtration j
  le := (D.history.nested hL).filtration.le j
  m_meas := (D.tower.data.adapted j).aestronglyMeasurable
  m_int := D.tower.data.integrable j
  G := D.G j
  H := D.H j
  projection := slope_ae_eq_condExp _ _ _ j


/-- Detailed weak tests on each block of the history expansion. -/
def Tests : Prop :=
  ∀ᶠ j in atTop, ∃ R : HistoryExpansion D.corr j (D.level j) (labelled N K) (markedM N K),
    ∀ φ : Raw A.E × K.Λ → ℝ, Measurable[(D.history.nested hL).filtration j] φ →
      (∀ x, |φ x| ≤ 1) → Nonempty (R.Lift φ)

structure Bounds (D : ExteriorData N K hL a) (ε : ℝ) : Prop where
  tests : D.Tests
  finite_energy : ∃ b : ℝ, 0 < b ∧ ∀ᶠ J in atTop, block D.corr.fieldEnergy J ≤ b
  location : ∀ᶠ J in atTop, block (fun j => (D.level j).locationCost) J ≤ ε

set_option maxHeartbeats 1100000 in
theorem resolution {ε : ℝ} (B : D.Bounds ε) :
    Nonempty (Resolution A.circles.fields (extend N K).sample a ε) := by
  obtain ⟨b,hb,he⟩ := B.finite_energy
  refine ⟨{
    filtration := (D.history.nested hL).filtration
    visible := D.visible
    signed := D.tower.data
    G := D.G
    H := D.H
    corr := D.corr
    B := b
    budget := hb
    energy := he
    rotation := ?_
    location := B.location }⟩
  change ∀ᶠ j in atTop, (D.level j).Weak (D.corr.cost j)
  filter_upwards [D.corr.square_integrable, B.tests] with j hsq htest
  obtain ⟨R,hr⟩ := htest
  exact R.weak hsq (fun _ hφ hb' => D.tower.tendsto_test j hφ hb') hr

end ExteriorData

def HistoryInput (A : FieldModel) : Prop :=
  ∀ L : ℝ, ∀ hL : 0 ≤ L, ∀ N : A.Law L, ∃ K : LabelKernel A,
    ∀ ε : ℝ, 0 < ε → ∃ (a : ℕ) (D : ExteriorData N K hL a), D.Bounds ε

theorem resolution_of_history (A : FieldModel) (H : A.HistoryInput) : A.ResolutionInput := by
  intro L hL N
  obtain ⟨K, hK⟩ := H L hL N
  refine ⟨extend N K, ?_⟩
  intro ε hε
  obtain ⟨a,D,hD⟩ := hK ε hε
  exact ⟨a, D.resolution hD⟩

end Peres.FieldModel
end

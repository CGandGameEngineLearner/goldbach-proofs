import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Problem
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Topology


noncomputable section
open MeasureTheory ProbabilityTheory
namespace Peres

abbrev PathR := ContinuousMap NNReal ℝ
abbrev Coordinates := PathR × PathR
abbrev StartedPath := (ℝ × ℝ) × Coordinates
abbrev Sample := StartedPath × StartedPath

def unitTimes := Set.Icc (0:ℝ) 1

def position (z : StartedPath) (t : ℝ) : ℂ :=
  (z.2.1 t.toNNReal : ℂ) + (z.2.2 t.toNNReal : ℂ) * Complex.I +
  (z.1.1 : ℂ) + (z.1.2 : ℂ) * Complex.I

def trace (z : StartedPath) : Set ℂ := position z '' unitTimes

def event : Set Sample :=
  {z | ∃ C : Set ℂ, C ⊆ trace z.1 ∩ trace z.2 ∧
    IsCompact C ∧ IsConnected C ∧ ¬ C.Subsingleton}

def oneLaw (P : Measure PathR) : Measure StartedPath :=
  let U := (volume : Measure ℝ).restrict unitTimes
  (U.prod U).prod (P.prod P)

def pairLaw (P : Measure PathR) : Measure Sample :=
  (oneLaw P).prod (oneLaw P)

def BrownianLaw (P : Measure PathR) : Prop :=
  IsProbabilityMeasure P ∧ IsBrownianReal (fun t (x : PathR) => x t) P

def ZeroProbability : Prop := ∀ P, BrownianLaw P → pairLaw P event = 0

theorem trace_shift (z : StartedPath) :
    trace z =
      (fun a : ℂ => a + (z.1.1 : ℂ) + (z.1.2 : ℂ) * Complex.I) ''
        ((fun t : ℝ => (z.2.1 t.toNNReal : ℂ) + (z.2.2 t.toNNReal : ℂ) *
          Complex.I) '' Set.Icc 0 1) := by
  rw [Set.image_image]
  rfl

theorem continuous_position : Continuous (Function.uncurry position) := by
  unfold Function.uncurry position
  fun_prop

theorem compact_trace (z : StartedPath) : IsCompact (trace z) := by
  have hz : Continuous (position z) :=
    continuous_position.uncurry_left z
  exact isCompact_Icc.image hz

theorem target_iff :
    Peres.Problem ↔
    ∀ P, BrownianLaw P → 0 < pairLaw P event := by
  unfold Peres.Problem
  simp only [event, trace_shift, pairLaw, oneLaw, BrownianLaw, unitTimes, and_imp]

theorem refute_of_zero (h : ZeroProbability) (hex : ∃ P, BrownianLaw P) :
    ¬ Peres.Problem := by
  obtain ⟨P,hP⟩ := hex
  exact fun ht => (target_iff.mp ht P hP).ne' (h P hP)

theorem event_zero_iff_ae (P : Measure PathR) :
    pairLaw P event = 0 ↔ ∀ᵐ z ∂pairLaw P, z ∉ event := by
  rw [ae_iff]
  simp


theorem trace_range (z : StartedPath) :
    trace z = Set.range (fun t : Set.Icc (0:ℝ) 1 => position z t) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.1, t.2, rfl⟩

set_option maxHeartbeats 1200000 in
theorem measurable_event : MeasurableSet event := by
  let f : Sample → Set.Icc (0:ℝ) 1 → ℂ := fun z t => position z.1 t
  let g : Sample → Set.Icc (0:ℝ) 1 → ℂ := fun z t => position z.2 t
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f position
    fun_prop
  have hg : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g position
    fun_prop
  have ht : event = {z | HasContinuum (Set.range (f z) ∩ Set.range (g z))} := by
    ext z
    change HasContinuum (trace z.1 ∩ trace z.2) ↔ _
    rw [trace_range, trace_range]
    rfl
  rw [ht]
  exact measurableSet_hasContinuum_inter_range hf hg

theorem zero_iff_totallyDisconnected (P : Measure PathR) :
    pairLaw P event = 0 ↔
    ∀ᵐ z ∂pairLaw P, IsTotallyDisconnected (trace z.1 ∩ trace z.2) := by
  rw [event_zero_iff_ae]
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun z =>
    not_hasContinuum_iff ((compact_trace z.1).inter (compact_trace z.2))

end Peres
end

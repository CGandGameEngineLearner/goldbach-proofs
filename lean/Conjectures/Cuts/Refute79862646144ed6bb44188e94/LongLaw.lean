import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Laws
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.TilePatterns

/-! # A countable family of fixed crossing events for the exact path law -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Peres

abbrev longEvent (d : LongCrossingData) : Set Sample := d.sampleEvent

theorem closed_longEvent (d : LongCrossingData) : IsClosed (longEvent d) :=
  d.isClosed_sampleEvent

theorem measurable_longEvent (d : LongCrossingData) : MeasurableSet (longEvent d) :=
  (closed_longEvent d).measurableSet

theorem positive_iff_longEvent (P : Measure PathR) :
    0 < pairLaw P event ↔
      ∃ d : LongCrossingData, d.Valid ∧ 0 < pairLaw P (longEvent d) :=
  pos_event_iff_long_crossing P

def crossingProbability (P : Measure PathR) (d : LongCrossingData) :=
  (pairLaw P).real (longEvent d)

theorem zero_iff_long {P : Measure PathR} (hp : BrownianLaw P) :
    pairLaw P event = 0 ↔ ∀ d : LongCrossingData, d.Valid → ¬ 0 < crossingProbability P d := by
  let _ : IsProbabilityMeasure (pairLaw P) := pairLaw_probability hp
  constructor
  · intro h d hd hc
    have hu : 0 < pairLaw P (longEvent d) := by
      by_contra! hn
      have hz : pairLaw P (longEvent d) = 0 := nonpos_iff_eq_zero.mp hn
      simp [crossingProbability, Measure.real_def, hz] at hc
    exact ((positive_iff_longEvent P).mpr ⟨d,hd,hu⟩).ne' h
  · intro h
    by_contra hn
    obtain ⟨d,hd,hc⟩ := (positive_iff_longEvent P).mp (pos_iff_ne_zero.mpr hn)
    exact h d hd (ENNReal.toReal_pos hc.ne' (measure_ne_top _ _))

theorem target_false_iff_long :
    (¬ Peres.Problem) ↔
      ∀ (P : Measure PathR), BrownianLaw P →
        ∀ d : LongCrossingData, d.Valid → ¬ 0 < crossingProbability P d := by
  rw [target_false_iff_zero]
  exact ⟨fun h P hp => (zero_iff_long hp).mp (h P hp),
    fun h P hp => (zero_iff_long hp).mpr (h P hp)⟩

end Peres
end

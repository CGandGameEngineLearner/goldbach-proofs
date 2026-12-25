import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Model
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Wiener
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Crossings

/-!
# Equivalence with the negation of the exact target

The original problem quantifies over Brownian laws. Existence and uniqueness
are needed to turn the negation of that universal proposition into a universal
zero-probability statement. Neither is assumed here.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Peres

theorem exists_law : ∃ P, BrownianLaw P := exists_brownianLaw

theorem law_unique {P Q : Measure PathR} (hp : BrownianLaw P) (hq : BrownianLaw Q) :
    P = Q := by
  let ev : PathR → NNReal → ℝ := fun f t => f t
  have hm : Measurable ev := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have project (μ : Measure PathR) (hμ : BrownianLaw μ) :
      IsProjectiveLimit (μ.map ev) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map I.measurable_restrict hm]
    exact (hμ.2.hasLaw I).map_eq
  have he : P.map ev = Q.map ev := (project P hp).unique (project Q hq)
  have hms : (inferInstance : MeasurableSpace PathR) =
      MeasurableSpace.comap ev (inferInstance : MeasurableSpace (NNReal → ℝ)) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval (X := NNReal) (Y := ℝ)]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  ext A hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hms.le _ hA)
  rw [← Measure.map_apply hm hB, ← Measure.map_apply hm hB, he]

theorem unique_law : ∃! P, BrownianLaw P := by
  obtain ⟨P, hP⟩ := exists_law
  exact ⟨P, hP, fun _ hQ => law_unique hQ hP⟩

theorem target_false_iff_zero :
    (¬ Peres.Problem) ↔ ZeroProbability := by
  constructor
  · intro h P hp
    by_contra hpos
    apply h
    apply target_iff.mpr
    intro Q hq
    rw [law_unique hq hp]
    exact pos_iff_ne_zero.mpr hpos
  · exact fun h => refute_of_zero h exists_law


theorem pairLaw_probability {P : Measure PathR} (hp : BrownianLaw P) :
    IsProbabilityMeasure (pairLaw P) := by
  let _ : IsProbabilityMeasure P := hp.1
  have _ : IsProbabilityMeasure ((volume : Measure ℝ).restrict unitTimes) := by
    constructor
    simp [unitTimes, Real.volume_Icc]
  unfold pairLaw oneLaw
  infer_instance

def crossingEvent (R : RationalRectangle) : Set Sample :=
  {z | HasCrossing R (trace z.1 ∩ trace z.2)}

theorem pos_event_iff_crossing (P : Measure PathR) :
    0 < pairLaw P event ↔ ∃ R : RationalRectangle, 0 < pairLaw P (crossingEvent R) :=
  measure_hasContinuum_pos_iff_exists_crossing (pairLaw P)
    (fun z => trace z.1 ∩ trace z.2)

theorem zero_of_crossings (h : ∀ (P : Measure PathR), BrownianLaw P →
    ∀ R, pairLaw P (crossingEvent R) = 0) : ZeroProbability := by
  intro P hp
  by_contra hne
  obtain ⟨R, hpos⟩ := (pos_event_iff_crossing P).1 (pos_iff_ne_zero.mpr hne)
  exact hpos.ne' (h P hp R)

theorem zero_iff_components (P : Measure PathR) :
    pairLaw P event = 0 ↔
      ∀ᵐ z ∂pairLaw P, ∀ x ∈ trace z.1 ∩ trace z.2,
        connectedComponentIn (trace z.1 ∩ trace z.2) x = {x} := by
  rw [event_zero_iff_ae]
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun z =>
    not_hasContinuum_iff_components ((compact_trace z.1).inter (compact_trace z.2))

end Peres
end

import EHP.MaximizerExistence
import P114MathlibBridge
import FrozenShape

/- Local audit adapter. The analytic input is Teng Zhang's
   EHP.exists_length_maximizer_on_unit_circle, not our result. -/

theorem applyZhangH1 : P114Bridge.CircleDominator := by
  intro n hn p hp hd
  obtain ⟨q, hq, hdegree, _, unit, largest⟩ :=
    EHP.exists_length_maximizer_on_unit_circle n hn
  refine ⟨q, hq, hdegree, largest p hp hd, ?_⟩
  intro z hz
  exact unit (q.eval z) ⟨z, hz, rfl⟩

theorem remainingExact : P114Bridge.NonCollisionBound → frozenP114 :=
  P114Bridge.comparison_from_two_analytic_inputs applyZhangH1

#print axioms EHP.exists_length_maximizer_on_unit_circle
#print axioms applyZhangH1
#print axioms remainingExact

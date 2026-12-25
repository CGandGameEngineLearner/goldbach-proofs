import Mathlib
import Conjectures.Bsd.ClosureUpperSweetSpotV1
import Conjectures.Bsd.UpperSsBudgetsDeliverLong.Deliver

theorem Conjectures.Bsd.UpperSsBudgetsDeliverLong : (Conjectures.Bsd.UpperSweetSpotV1.BudgetsDeliverLongProp) := by
  intro S θ χ r b hr rt ht
  exact OAI.NumberTheory.RankCircuits.Assembly.budgets_long b hr rt ht

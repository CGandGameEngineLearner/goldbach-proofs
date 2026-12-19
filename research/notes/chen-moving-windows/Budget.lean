import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Final rational implications in the moving-window Chen note.
The inputs represent normalized leading coefficients. The distribution
estimates and the enclosures produced by the Python certificates are inputs. -/

namespace MovingWindowChenBudget

theorem window093 {a j : ℝ} (ha : (20529279549152 : ℝ) / 10^13 ≤ a)
    (hj : j ≤ (4657200718826 : ℝ) / 10^13) :
    (26765686971 : ℝ) / 10^13 ≤ a - (1893 / 430) * j := by linarith

theorem window094 {a j : ℝ} (ha : (20490461796963 : ℝ) / 10^13 ≤ a)
    (hj : j ≤ (4656975938366 : ℝ) / 10^13) :
    (20935740599 : ℝ) / 10^13 ≤ a - (967 / 220) * j := by linarith

theorem window095 {a j : ℝ} (ha : (20451145689727 : ℝ) / 10^13 ≤ a)
    (hj : j ≤ (4656748824943 : ℝ) / 10^13) :
    (13192513588 : ℝ) / 10^13 ≤ a - (79 / 18) * j := by linarith

/-- The upper certificate for the actual fixed-triple sum in units of U. -/
theorem fixedTripleUpper {b j : ℝ} (hj : (729527583 : ℝ) / 10^9 ≤ j)
    (hb : b ≤ (1017489658103527 : ℝ) / 297000000000000) :
    b ≤ (4696041 / 10^6) * j := by linarith

/-- The hypothesis hb is the outstanding estimate for the actual triple sum. -/
theorem doubleSuffices {r b j : ℝ} (hj : j ≤ (729530695 : ℝ) / 10^9)
    (hb : b ≤ 2*j)
    (hbudget : (20959719711133000 : ℝ) / 10^16 -
      (1600 / 297) * ((1181799105236429 : ℝ) / 10^16) ≤ (825 / 1000)*r + b) :
    (30440058 : ℝ) / 10^11 ≤ r := by linarith

end MovingWindowChenBudget

#print axioms MovingWindowChenBudget.window093
#print axioms MovingWindowChenBudget.window094
#print axioms MovingWindowChenBudget.window095
#print axioms MovingWindowChenBudget.fixedTripleUpper
#print axioms MovingWindowChenBudget.doubleSuffices

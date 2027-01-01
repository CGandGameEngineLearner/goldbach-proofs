
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.Spherical
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.NonVanishing
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.FiniteModel

/-! Exact tests, including the borderline order tuple which the trigonometric
argument by itself cannot exclude. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global.Regression
open Local PowerSeries

theorem symbolic_Q (a b c d : ℚ) :
    (mk fun n => chi a b n * chi c d n) * den a b c d = 1 - C (a*b*c*d) * X^2 :=
  cauchy a b c d

theorem coefficients_Q :
    let f := series (2 : ℚ) (-1) 3 5
    coeff 0 f = 1 ∧ coeff 1 f = 8 ∧ coeff 2 f = 147 ∧ coeff 3 f = 1360 ∧
    coeff 4 f = 15851 ∧ coeff 5 f = 156408 := by
  simp only [series, coeff_mk]
  decide +kernel

theorem rational_value :
    let u : ℚ := 1/20
    let D := denominator 2 (-1) 3 5 u
    let N := 1 - 2*(-1)*3*5*u^2
    D = 161/320 ∧ N / D = 344/161 ∧ N⁻¹ * (N / D) = 320/161 := by
  norm_num [denominator]

theorem repeated_roots :
    coeff 3 (series (2 : ℚ) 2 1 1) = 128 := by
  rw [series, coeff_mk]
  decide +kernel

theorem finite_gl2 :
    letI : TopologicalSpace FiniteModel.K := ⊥
    letI : DiscreteTopology FiniteModel.K := ⟨rfl⟩
    FiniteModel.form FiniteModel.swap = 2 ∧
    whittaker FiniteModel.frame FiniteModel.form ≠ 0 ∧
    ∀ g, FiniteModel.form g = ∑ a : FiniteModel.Kˣ,
      whittaker FiniteModel.frame FiniteModel.form (torus a * g) :=
  FiniteModel.regression

theorem order_sharp (m n : ℤ) (hn : -1 ≤ n) (hm : 0 < m) :
    -3 + 4*m + n ≤ 0 ↔ m = 1 ∧ n = -1 := by
  exact ⟨fun h => exceptional_only h hn hm, by rintro ⟨rfl, rfl⟩; decide⟩

theorem order_regular (m n : ℤ) (hn : 0 ≤ n) (h : -3 + 4*m + n ≤ 0) :
    m ≤ 0 := by omega

theorem equality_case :
    -3 + 4 * (1 : ℤ) + (-1) = 0 ∧ 0 < (1 : ℤ) := by decide

theorem mixed_sign :
    oscillation ((1 : ℂ) * starRingEnd ℂ (-1)) 0 = -1 := by simp [oscillation]

end LanglandsAutomorphic.GL2Global.Regression

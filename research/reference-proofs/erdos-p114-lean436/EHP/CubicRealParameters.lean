module

public import EHP.CubicScalarComparison

@[expose] public section

noncomputable section

open Real

namespace EHP

/-- Rational half-angle coordinates for the entire range of two
distinct unit-circle cubic critical values. -/
theorem cubic_real_parameters (C S : ℝ) (hC : 0≤C) (hS : 0<S)
    (hCS : C^2+S^2=1) :
    ∃ a b τ : ℝ,
      0<b ∧ b≤a ∧ 0<a ∧ a^2+b^2=1 ∧
      C=a^2-b^2 ∧ S=2*a*b ∧
      0<τ ∧ τ<1 ∧ a=(1-τ^2)/(1+τ^2) ∧
      b=2*τ/(1+τ^2) ∧ b≤5/7 := by
  have hC1 : C<1 := by nlinarith [sq_pos_of_pos hS]
  let a := Real.sqrt ((1+C)/2)
  let b := Real.sqrt ((1-C)/2)
  have ha : 0<a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0<b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a^2=(1+C)/2 := Real.sq_sqrt (by positivity)
  have hb2 : b^2=(1-C)/2 := Real.sq_sqrt (by linarith)
  have hba : b≤a := by nlinarith
  have hab : a^2+b^2=1 := by linarith
  have hdiff : C=a^2-b^2 := by linarith
  have hprod : S=2*a*b := by
    apply (sq_eq_sq₀ hS.le (by positivity)).mp
    nlinarith [sq_nonneg (a^2-b^2),sq_nonneg (a^2+b^2),hCS]
  have hb1 : b<1 := by nlinarith [sq_pos_of_pos ha]
  let τ := b/(1+a)
  have hden : 0<1+a := by positivity
  have hτ : 0<τ := div_pos hb hden
  have hτ1 : τ<1 := by
    dsimp only [τ]
    rw [div_lt_one hden]
    linarith
  have hτden : 0<1+τ^2 := by positivity
  have haτ : a=(1-τ^2)/(1+τ^2) := by
    apply (eq_div_iff hτden.ne').mpr
    dsimp only [τ]
    field_simp
    linear_combination (a+1)*hab
  have hbτ : b=2*τ/(1+τ^2) := by
    apply (eq_div_iff hτden.ne').mpr
    dsimp only [τ]
    field_simp
    linear_combination hab
  have hbmax : b≤5/7 := by nlinarith
  exact ⟨a,b,τ,hb,hba,ha,hab,hdiff,hprod,hτ,hτ1,haτ,hbτ,hbmax⟩

end EHP

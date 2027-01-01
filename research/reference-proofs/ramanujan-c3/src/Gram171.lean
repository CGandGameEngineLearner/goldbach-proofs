import PlaceTests169
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module
open scoped InnerProductSpace ComplexConjugate Classical
noncomputable section
variable {I J E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem gram_norm [Fintype I] (v : I → E) (w : I → H) (a : ℝ) (ha : 0 < a)
    (h : ∀ i j, ⟪w i,w j⟫_ℂ = (a : ℂ)^2 * ⟪v i,v j⟫_ℂ) (c : I → ℂ) :
    ‖Fintype.linearCombination ℂ w c‖ = a * ‖Fintype.linearCombination ℂ v c‖ := by
  let x := Fintype.linearCombination ℂ v c
  let y := Fintype.linearCombination ℂ w c
  have e : ⟪y,y⟫_ℂ = (a : ℂ)^2 * ⟪x,x⟫_ℂ := by
    simp only [x,y,Fintype.linearCombination_apply,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at e
  have q : ‖y‖^2 = (a * ‖x‖)^2 := by
    apply Complex.ofReal_injective
    push_cast
    rw [mul_pow]
    exact e
  change ‖y‖ = a * ‖x‖
  nlinarith [norm_nonneg y,mul_nonneg ha.le (norm_nonneg x)]

#print axioms gram_norm

import Gram171
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module
open scoped InnerProductSpace ComplexConjugate Classical
noncomputable section
variable {I J E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem gram_extend [Fintype I] (v : I → E) (w : I → H) (a : ℝ) (ha : 0 < a)
    (h : ∀ i j, ⟪w i,w j⟫_ℂ = (a : ℂ)^2 * ⟪v i,v j⟫_ℂ) :
    ∃ f : E →ₗ[ℂ] H, (∀ i, f (v i) = w i) ∧
      ∀ x ∈ Submodule.span ℂ (Set.range v), ‖f x‖ = a * ‖x‖ := by
  let V := Fintype.linearCombination ℂ v
  let W := Fintype.linearCombination ℂ w
  obtain ⟨g,hg⟩ := V.rangeRestrict.exists_rightInverse_of_surjective V.range_rangeRestrict
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (W.comp g)
  have comp (c : I → ℂ) : f (V c) = W c := by
    let x := V.rangeRestrict c
    have e : V (g x) = V c := congrArg Subtype.val (LinearMap.congr_fun hg x)
    have z : W (g x) = W c := by
      have q : ‖W (g x - c)‖ = a * ‖V (g x - c)‖ := gram_norm v w a ha h _
      rwa [map_sub,map_sub,e,sub_self,norm_zero,mul_zero,norm_eq_zero,sub_eq_zero] at q
    exact (LinearMap.congr_fun hf x).trans z
  refine ⟨f,fun i => ?_,?_⟩
  · simpa [V,W,Fintype.linearCombination_apply,Pi.single_apply,ite_smul] using
      comp (Pi.single i 1)
  · rw [← Fintype.range_linearCombination]
    rintro _ ⟨c,rfl⟩
    change ‖f (V c)‖ = a * ‖V c‖
    rw [comp]
    exact gram_norm v w a ha h c
#print axioms gram_extend

module

public import EHP.RotatingEndpointArgumentMean
public import EHP.ParallelSliceCost
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section
noncomputable section
open Complex MeasureTheory Set Filter

namespace EHP

/-- For a positive height, the exceptional directions for a fixed root
form a countable set, including for a root at the origin. -/
theorem ae_rotating_root_height (ξ : ℂ) (h : ℝ) (hh : 0<h) :
    ∀ᵐ θ : ℝ, normalProjection θ ξ≠h := by
  by_cases hξ : ξ=0
  · subst ξ
    exact Eventually.of_forall (fun _ => by simpa [normalProjection] using hh.ne)
  have hnorm := (norm_pos_iff.mpr hξ).ne'
  have he (θ : ℝ) : normalProjection θ ξ=‖ξ‖*Real.sin (ξ.arg-θ) := by
    rw [normalProjection,clockwise_rotation_polar,circleMap_zero_im]
  by_cases hex : ∃ a : ℝ, normalProjection a ξ=h
  · obtain ⟨a,ha⟩ := hex
    have hct : {θ : ℝ | normalProjection θ ξ=h}.Countable := by
      let f := fun k : ℤ => ξ.arg-(2*(k:ℝ)*Real.pi+(ξ.arg-a))
      let g := fun k : ℤ => ξ.arg-((2*(k:ℝ)+1)*Real.pi-(ξ.arg-a))
      apply ((Set.countable_range f).union (Set.countable_range g)).mono
      intro θ hθ
      have heq : Real.sin (ξ.arg-a)=Real.sin (ξ.arg-θ) :=
        mul_left_cancel₀ hnorm (by simpa only [←he] using ha.trans hθ.symm)
      obtain ⟨k,hk|hk⟩ := Real.sin_eq_sin_iff.mp heq
      · exact Or.inl ⟨k,by dsimp [f]; linarith only [hk]⟩
      · exact Or.inr ⟨k,by dsimp [g]; linarith only [hk]⟩
    rw [ae_iff]
    simpa only [not_not] using hct.measure_zero volume
  · exact Eventually.of_forall (fun θ heq => hex ⟨θ,heq⟩)

theorem intervalIntegrable_endpoint_arg (f : ℝ → ℂ) (hf : Measurable f) (a b : ℝ) :
    IntervalIntegrable (fun t => (f t).arg) volume a b :=
  (intervalIntegrable_const (c:=Real.pi)).mono_fun' (Complex.measurable_arg.comp hf).aestronglyMeasurable
    (Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs] using Complex.abs_arg_le_pi (f t)))

def rotatingRootDrop (ξ : ℂ) (s h θ : ℝ) : ℝ :=
  horizontalRootArgument (Complex.exp (-(θ:ℂ)*I)*ξ) h (-s)-
  horizontalRootArgument (Complex.exp (-(θ:ℂ)*I)*ξ) h s

theorem measurable_rotatingRootDrop (ξ : ℂ) (s : ℝ) :
    Measurable (fun v : ℝ×ℝ => rotatingRootDrop ξ s v.2 v.1) := by
  unfold rotatingRootDrop horizontalRootArgument
  exact (Complex.measurable_arg.comp (by fun_prop)).sub (Complex.measurable_arg.comp (by fun_prop))

theorem intervalIntegrable_rotatingRootDrop (ξ : ℂ) (s h a b : ℝ) :
    IntervalIntegrable (rotatingRootDrop ξ s h) volume a b := by
  unfold rotatingRootDrop horizontalRootArgument
  exact (intervalIntegrable_endpoint_arg _ (by fun_prop) a b).sub
    (intervalIntegrable_endpoint_arg _ (by fun_prop) a b)

theorem intervalIntegrable_above_root (ξ : ℂ) (h a b : ℝ) :
    IntervalIntegrable (fun θ => if h<normalProjection θ ξ then (1:ℝ) else 0) volume a b := by
  have hm : MeasurableSet {θ : ℝ | h<normalProjection θ ξ} :=
    measurableSet_lt measurable_const (by unfold normalProjection; fun_prop)
  apply (intervalIntegrable_const (c:=(1:ℝ))).mono_fun'
    ((Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable)
  exact Eventually.of_forall (fun θ => by by_cases hθ : h<normalProjection θ ξ <;> simp [hθ])

end EHP

import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Common

noncomputable section
namespace DistantBridge

open MeasureTheory
variable {d : ℕ}

def eval (F : ℝ → W d → ℝ) (t : ℝ) (p : Paths d) : ℝ :=
  F t (fun _ u i => Real.sqrt t * p u.val i)

def target (κ : Measure (W d)) (θ : Y d) (F : ℝ → W d → ℝ) (t : ℝ) : ℝ :=
  ∫ w, F t (fun i a k => (a.val:ℝ)*θ k + Real.sqrt t*w i a k) ∂κ

lemma eval_meas (F : ℝ → W d → ℝ) (hm : Measurable (Function.uncurry F)) (t : ℝ) :
    Measurable (eval F t) := by
  have h : Measurable (fun p : Paths d => (t, (fun (_ : Fin 1) (u : Q) (i : Fin d) =>
      Real.sqrt t * p u.val i))) := by fun_prop
  exact hm.comp h

end DistantBridge
end

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Prod

namespace LanglandsBCKit.GlobalInterfaces

/-! A product formula from invariance in the compact additive fiber.
The normalization is probability Haar on the fiber. The base measure
is forced to be the marginal of the original quotient measure. -/

noncomputable section
namespace LanglandsBCGlobal.Fiber

open MeasureTheory
variable {Q Z Y : Type*} [AddCommGroup Q] [MeasurableSpace Q] [MeasurableAdd₂ Q]
  [MeasurableSpace Z] [MeasurableSpace Y] (e : Z × Q ≃ᵐ Y)

def shift (a : Q) (y : Y) : Y := e ((e.symm y).1, (e.symm y).2 + a)

def marginal (ν : Measure Y) : Measure Z := ν.map (fun y => (e.symm y).1)

omit [MeasurableAdd₂ Q] in
theorem shiftCoords (z : Z) (x a : Q) : shift e a (e (z,x)) = e (z, x + a) := by
  rw [shift, MeasurableEquiv.symm_apply_apply]

theorem measurableShift : Measurable (fun p : Y × Q => shift e p.2 p.1) := by
  have h : Measurable (fun p : Y × Q => e.symm p.1) := e.symm.measurable.comp measurable_fst
  exact e.measurable.comp (h.fst.prodMk (h.snd.add measurable_snd))

theorem preserving (ν : Measure Y) [SFinite ν] (μ : Measure Q)
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (inv : ∀ a : Q, MeasurePreserving (shift e a) ν ν) :
    MeasurePreserving e ((marginal e ν).prod μ) ν := by
  refine ⟨e.measurable, Measure.ext_of_lintegral ν fun f hf => ?_⟩
  have hm : Measurable (Function.uncurry (fun z a => f (e (z,a)))) :=
    hf.comp e.measurable
  rw [lintegral_map hf e.measurable, lintegral_prod (fun p => f (e p)) (hf.comp e.measurable).aemeasurable, marginal,
    lintegral_map hm.lintegral_prod_right e.symm.measurable.fst]
  calc
    _ = ∫⁻ y, ∫⁻ a, f (shift e a y) ∂μ ∂ν := by
      refine lintegral_congr fun y => ?_
      exact (lintegral_add_left_eq_self (μ := μ)
        (fun a => f (e ((e.symm y).1, a))) (e.symm y).2).symm
    _ = ∫⁻ a, ∫⁻ y, f (shift e a y) ∂ν ∂μ :=
      lintegral_lintegral_swap (hf.comp (measurableShift e)).aemeasurable
    _ = _ := by
      simp_rw [fun a => (inv a).lintegral_comp hf]
      rw [lintegral_const, measure_univ, mul_one]

end LanglandsBCGlobal.Fiber
end

end LanglandsBCKit.GlobalInterfaces

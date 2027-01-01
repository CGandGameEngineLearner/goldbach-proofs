import PeriodConsequence172
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open MeasureTheory Set Filter Topology
open scoped Pointwise InnerProductSpace ComplexConjugate Classical
noncomputable section
variable {A B : Type} [Group A] [Group B]

open Module
variable {I J E H L : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]


variable {X Y Z Ω : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace Ω] {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {σ : Measure Ω}

theorem local_product (v w : Lp ℂ 2 μ) :
    Integrable (fun x => conj (v x) * w x) μ ∧
    (∫ x, conj (v x) * w x ∂μ) = ⟪v,w⟫_ℂ := by
  have e : (fun x => conj (v x) * w x) = fun x => ⟪v x,w x⟫_ℂ := by
    funext x
    rw [RCLike.inner_apply,mul_comm]
  rw [e]
  exact ⟨L2.integrable_inner v w,(L2.inner_def v w).symm⟩

variable [SFinite μ] [SFinite ν] [SFinite ρ]
theorem triple_product {p : Ω → X × Y × Z}
    (hp : MeasurePreserving p σ (μ.prod (ν.prod ρ)))
    {f : X → ℂ} {g : Y → ℂ} {h : Z → ℂ}
    (hf : Integrable f μ) (hg : Integrable g ν) (hh : Integrable h ρ) :
    Integrable (fun x => f (p x).1 * (g (p x).2.1 * h (p x).2.2)) σ ∧
    (∫ x, f (p x).1 * (g (p x).2.1 * h (p x).2.2) ∂σ) =
      (∫ x, f x ∂μ) * ((∫ y, g y ∂ν) * ∫ z, h z ∂ρ) := by
  have i := hf.mul_prod (hg.mul_prod hh)
  refine ⟨(hp.integrable_comp i.1).mpr i,?_⟩
  rw [← integral_prod_mul g h,← integral_prod_mul f (fun y : Y × Z => g y.1 * h y.2)]
  exact (integral_map hp.measurable.aemeasurable (by rw [hp.map_eq];exact i.1)).symm.trans
    (by rw [hp.map_eq])
#print axioms triple_product
#print axioms local_product

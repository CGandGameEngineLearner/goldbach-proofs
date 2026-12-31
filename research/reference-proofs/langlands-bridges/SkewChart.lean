import Mathlib

open MeasureTheory
namespace V1Assembly.TraceRoute

theorem skewChart {H Y N : Type*} [Group H] [Group N]
    [MeasurableSpace H] [MeasurableSpace Y] [MeasurableSpace N]
    (e : H × Y ≃ᵐ N) (ι : H →* N) (s : Y → N)
    (he : ∀ h y, e (h,y) = ι h * s y)
    (α : H ≃* H) (a : N ≃* N) (ha : Measurable a)
    (compat : ∀ h, a (ι h) = ι (α h)) :
    ∃ (k : Y → H) (β : Y → Y), Measurable k ∧ Measurable β ∧
      (∀ y, a (s y) = ι (k y) * s (β y)) ∧
      let T : H × Y → H × Y := fun p => (α p.1 * k p.2, β p.2)
      Measurable T ∧ ∀ (ν : Measure H) (ξ : Measure Y) (μ : Measure N) (d : ENNReal),
        (ν.prod ξ).map e = μ → μ.map a = d • μ → (ν.prod ξ).map T = d • ν.prod ξ := by
  let f : Y → H × Y := fun y => e.symm (a (s y))
  have hs : Measurable s := by
    have eq : s = fun y => e (1,y) := by funext y; simp [he]
    rw [eq]
    exact e.measurable.comp (measurable_const.prodMk measurable_id)
  have hf : Measurable f := e.symm.measurable.comp (ha.comp hs)
  have dec (y : Y) : a (s y) = ι (f y).1 * s (f y).2 := by
    rw [← he,Prod.mk.eta]
    exact (e.apply_symm_apply _).symm
  refine ⟨fun y => (f y).1, fun y => (f y).2,hf.fst,hf.snd,dec,?_⟩
  intro T
  have eq : T = e.symm ∘ a ∘ e := by
    funext ⟨h,y⟩
    apply e.injective
    change e (α h * (f y).1,(f y).2) = e (e.symm (a (e (h,y))))
    rw [e.apply_symm_apply,he,he,map_mul,map_mul,compat,dec,mul_assoc]
  rw [eq]
  refine ⟨e.symm.measurable.comp (ha.comp e.measurable),?_⟩
  intro ν ξ μ d hm hd
  rw [← Measure.map_map e.symm.measurable (ha.comp e.measurable),
    ← Measure.map_map ha e.measurable,hm,hd,Measure.map_smul d e.symm.measurable.aemeasurable,
    ← hm,e.map_symm_map]

#print axioms skewChart
end V1Assembly.TraceRoute

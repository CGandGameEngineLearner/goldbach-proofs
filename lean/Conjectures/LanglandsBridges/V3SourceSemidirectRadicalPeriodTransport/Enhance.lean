import Mathlib
import Conjectures.LanglandsBridges.V3SourceSemidirectRadicalPeriodTransport.Unique

open MeasureTheory

theorem SD.enhance (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : Subgroup G) (D : Set G) (r : G → D) (μ : MeasureTheory.Measure D) : (by
  classical
  exact
    let chart := fun {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      (L : Subgroup G) (D : Set G) (r : G → D) (μ : MeasureTheory.Measure D) =>
      IsOpen D ∧ IsCompact D ∧ Continuous r ∧ (∀ d : D, r d.val = d) ∧
      (∀ x, x * (r x).val⁻¹ ∈ L) ∧ (∀ x y, r x = r y ↔ x*y⁻¹ ∈ L) ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      ∀ a : G, MeasureTheory.MeasurePreserving (fun d : D => r (d.val*a)) μ μ
    chart L D r μ →
    ∀ (u : MulAut G), Continuous u → Continuous u.symm → (∀ x, u x ∈ L ↔ x ∈ L) →
      ∀ a : G, MeasureTheory.MeasurePreserving (fun d : D => r (u d.val*a)) μ μ) := by
  classical
  intro chart hc u co _ hL a
  have hc' := hc
  obtain ⟨_,_,hr,_,hl,he,hm,hu⟩ := hc
  let f := fun d : D => r (u d.val * a)
  have mf : Measurable f :=
    (hr.comp ((co.comp continuous_subtype_val).mul continuous_const)).measurable
  have hm' : IsProbabilityMeasure (Measure.map f μ) :=
    ⟨by rw [Measure.map_apply mf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  refine ⟨mf, SD.unique G L D r μ (Measure.map f μ) hc' hm' ?_⟩
  intro g
  let b := u.symm (a*g*a⁻¹)
  have e : (fun d : D => r (d.val * g)) ∘ f = f ∘ (fun d : D => r (d.val * b)) := by
    funext d
    have left (x : G) : r ((r x).val * g) = r (x*g) := by
      symm
      apply (he _ _).mpr
      rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
      exact hl x
    have right (x : G) : r (u (r x).val * a) = r (u x*a) := by
      symm
      apply (he _ _).mpr
      rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right,← map_inv,← map_mul]
      exact (hL _).mpr (hl x)
    change r ((r (u d.val * a)).val * g) = r (u (r (d.val*b)).val * a)
    rw [left,right,map_mul,show u b = a*g*a⁻¹ from u.apply_symm_apply _]
    congr 1
    group
  refine ⟨(hu g).measurable,?_⟩
  rw [Measure.map_map (hu g).measurable mf,e,← Measure.map_map mf (hu b).measurable,(hu b).map_eq]

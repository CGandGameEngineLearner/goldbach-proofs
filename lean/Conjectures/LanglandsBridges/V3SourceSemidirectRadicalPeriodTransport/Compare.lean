import Mathlib
import Conjectures.LanglandsBridges.V3SourceSemidirectRadicalPeriodTransport.Unique
open MeasureTheory
namespace SD

theorem realize (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : Subgroup G) (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : X → G) (R : G → X) (κ : Measure X) [IsProbabilityMeasure κ]
    (cP : Continuous P) (cR : Continuous R) (rp : ∀ z, R (P z) = z)
    (hr : ∀ x y, R x = R y ↔ x*y⁻¹ ∈ L)
    (inv : ∀ a : G, MeasurePreserving (fun z => R (P z * a)) κ κ)
    (ho : IsOpen (Set.range P)) (hc : IsCompact (Set.range P)) (hi : Function.Injective P) : (by
  classical
  exact
    let chart := fun {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      (L : Subgroup G) (D : Set G) (r : G → D) (μ : MeasureTheory.Measure D) =>
      IsOpen D ∧ IsCompact D ∧ Continuous r ∧ (∀ d : D, r d.val = d) ∧
      (∀ x, x * (r x).val⁻¹ ∈ L) ∧ (∀ x y, r x = r y ↔ x*y⁻¹ ∈ L) ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      ∀ a : G, MeasureTheory.MeasurePreserving (fun d : D => r (d.val*a)) μ μ
    ∃ T t ρ, chart L T t ρ) := by
  classical
  intro chart
  let u := Equiv.ofInjective P hi
  let t := u ∘ R
  have cu : Continuous u := cP.subtype_mk fun z => ⟨z,rfl⟩
  refine ⟨Set.range P,t,κ.map u,ho,hc,cu.comp cR,?_,?_,?_,
    (Measure.isProbabilityMeasure_map_iff cu.measurable.aemeasurable).mpr inferInstance,?_⟩
  · rintro ⟨_,z,rfl⟩
    change u (R (P z)) = _
    rw [rp]
    rfl
  · intro x
    exact (hr x (P (R x))).mp (rp (R x)).symm
  · intro x y
    exact u.injective.eq_iff.trans (hr x y)
  · intro a
    have cm : Measurable (fun d : Set.range P => t (d.val * a)) :=
      ((cu.comp cR).comp (continuous_subtype_val.mul continuous_const)).measurable
    refine ⟨cm,?_⟩
    rw [Measure.map_map cm cu.measurable]
    exact (Measure.map_map cu.measurable (inv a).measurable).symm.trans
      (congrArg (Measure.map u) (inv a).map_eq)

theorem compare (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : Subgroup G) (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : X → G) (R : G → X) (κ : Measure X) [IsProbabilityMeasure κ]
    (cP : Continuous P) (cR : Continuous R) (rp : ∀ z, R (P z) = z)
    (hr : ∀ x y, R x = R y ↔ x*y⁻¹ ∈ L)
    (inv : ∀ a : G, MeasurePreserving (fun z => R (P z * a)) κ κ)
    (T : Set G) (t : G → T) (ρ : Measure T) : (by
  classical
  exact
    let chart := fun {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      (L : Subgroup G) (D : Set G) (r : G → D) (μ : MeasureTheory.Measure D) =>
      IsOpen D ∧ IsCompact D ∧ Continuous r ∧ (∀ d : D, r d.val = d) ∧
      (∀ x, x * (r x).val⁻¹ ∈ L) ∧ (∀ x y, r x = r y ↔ x*y⁻¹ ∈ L) ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      ∀ a : G, MeasureTheory.MeasurePreserving (fun d : D => r (d.val*a)) μ μ
    chart L T t ρ →
    ∃ u : X ≃ₜ ↥T, (∀ z, u z = t (P z)) ∧ MeasurePreserving u κ ρ) := by
  classical
  intro chart hT
  have ct := hT.2.2.1
  have tt := hT.2.2.2.1
  have ht := hT.2.2.2.2.1
  have eqt := hT.2.2.2.2.2.1
  have er (x : G) : R (t x).val = R x := ((hr x _).mpr (ht x)).symm
  have et (x : G) : t (P (R x)) = t x := (eqt _ _).mpr ((hr _ _).mp (rp _))
  let u : X ≃ₜ ↥T :=
    { toFun := fun z => t (P z)
      invFun := fun d => R d.val
      left_inv := fun z => (er _).trans (rp _)
      right_inv := fun d => (et _).trans (tt _)
      continuous_toFun := ct.comp cP
      continuous_invFun := cR.comp continuous_subtype_val }
  have mu : Measurable u := u.continuous.measurable
  refine ⟨u,fun _ => rfl,mu, SD.unique G L T t ρ _ hT
    ((Measure.isProbabilityMeasure_map_iff mu.aemeasurable).mpr inferInstance) ?_⟩
  intro a
  have cm : Measurable (fun d : T => t (d.val * a)) :=
    (ct.comp (continuous_subtype_val.mul continuous_const)).measurable
  have comm : (fun d : T => t (d.val * a)) ∘ u = u ∘ (fun z => R (P z * a)) := by
    funext z
    change t ((t (P z)).val * a) = t (P (R (P z * a)))
    rw [et]
    symm
    apply (eqt _ _).mpr
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    exact ht _
  refine ⟨cm,?_⟩
  rw [Measure.map_map cm mu,comm,← Measure.map_map mu (inv a).measurable,(inv a).map_eq]

end SD
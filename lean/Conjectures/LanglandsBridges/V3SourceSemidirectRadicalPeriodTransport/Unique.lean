import Mathlib
import Conjectures.LanglandsBridges.BridgeV1StabilizerToLeviPeriod

open MeasureTheory

theorem SD.unique (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : Subgroup G) (D : Set G) (r : G → D) (μ ν : MeasureTheory.Measure D) : (by
  classical
  exact
    let chart := fun {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      (L : Subgroup G) (D : Set G) (r : G → D) (μ : MeasureTheory.Measure D) =>
      IsOpen D ∧ IsCompact D ∧ Continuous r ∧ (∀ d : D, r d.val = d) ∧
      (∀ x, x * (r x).val⁻¹ ∈ L) ∧ (∀ x y, r x = r y ↔ x*y⁻¹ ∈ L) ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      ∀ a : G, MeasureTheory.MeasurePreserving (fun d : D => r (d.val*a)) μ μ
    chart L D r μ → MeasureTheory.IsProbabilityMeasure ν →
    (∀ a : G, MeasureTheory.MeasurePreserving (fun d : D => r (d.val*a)) ν ν) → ν = μ) := by
  classical
  intro chart hc hn hv
  obtain ⟨ho,_,hr,hd,hl,he,hm,hu⟩ := hc
  have er (g : L) (d : D) : r (g.val * d.val) = d := by
    refine Eq.trans ((he _ d.val).mpr ?_) (hd d)
    rw [mul_inv_cancel_right]
    exact g.property
  letI : DiscreteTopology L := by
    apply discreteTopology_of_isOpen_singleton_one
    let d := r 1
    have es : ({1} : Set L) = (fun g : L => g.val * d.val) ⁻¹' D := by
      ext g
      change g = 1 ↔ g.val * d.val ∈ D
      constructor
      · rintro rfl
        simpa using d.property
      · intro h
        have e : g.val * d.val = d.val :=
          congrArg Subtype.val ((hd ⟨_,h⟩).symm.trans (er g d))
        exact Subtype.ext (mul_right_cancel (e.trans (one_mul d.val).symm))
    rw [es]
    exact ho.preimage (continuous_subtype_val.mul continuous_const)
  letI : Countable L := countable_of_Lindelof_of_discrete
  let E : L × D ≃ᵐ G :=
    { toFun := fun p => p.1.val * p.2.val
      invFun := fun x => (⟨x * (r x).val⁻¹, hl x⟩,r x)
      left_inv := by
        rintro ⟨g,d⟩
        apply Prod.ext
        · apply Subtype.ext
          change g.val * d.val * (r (g.val * d.val)).val⁻¹ = g.val
          rw [er,mul_inv_cancel_right]
        · exact er g d
      right_inv := by
        intro x
        exact inv_mul_cancel_right x (r x).val
      measurable_toFun := (measurable_subtype_coe.comp measurable_fst).mul
        (measurable_subtype_coe.comp measurable_snd)
      measurable_invFun := by
        have a : Measurable (fun x => (⟨x * (r x).val⁻¹,hl x⟩ : L)) :=
          (measurable_id.mul (measurable_subtype_coe.comp hr.measurable).inv).subtype_mk
        exact a.prodMk hr.measurable }
  have hE : ∀ g d, E (g,d) = g.val * d.val := fun _ _ => rfl
  exact sp_uniq L D E μ ν (sp_rinv L D E hE μ hu) (sp_rinv L D E hE ν hv)

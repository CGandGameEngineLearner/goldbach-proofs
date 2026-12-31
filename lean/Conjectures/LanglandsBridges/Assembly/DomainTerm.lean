import Conjectures.LanglandsBridges.Assembly.UniqueOrbit
namespace LiuAssembly
open MeasureTheory TopologicalSpace LiuSynthesis
noncomputable section
attribute [local instance] periodMeasurable periodBorel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Γ : Subgroup G}
namespace RadicalData
attribute [local instance] localCompact countableBase compact
set_option maxHeartbeats 3600000

theorem domainTerm (d : RadicalData Γ) (D : Type) [TopologicalSpace D]
    [MeasurableSpace D] [BorelSpace D] (u : D → d.N) (hu : Continuous u)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (right : ∀ g : d.N, ∃ k : D → D, MeasurePreserving k μ μ ∧
      ∀ t, u t * g * (u (k t))⁻¹ ∈ Γ.subgroupOf d.N) :
    ∀ f ∈ locallyConstantQuotient Γ, ∀ g : G,
      (∫ t, f ((u t).val * g) ∂μ) = d.period.term f g := by
  let A := Γ.subgroupOf d.N
  let p := fun t => (↑((u t)⁻¹) : d.N ⧸ A)
  have hp : Continuous p := QuotientGroup.continuous_mk.comp hu.inv
  let ν := μ.map p
  have prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
  have inv (g : d.N) : MeasurePreserving (fun x : d.N ⧸ A => g • x) ν ν := by
    obtain ⟨k,hk,h⟩ := right g⁻¹
    have eq : (fun x : d.N ⧸ A => g • x) ∘ p = p ∘ k := by
      funext t
      change (↑(g * (u t)⁻¹) : d.N ⧸ A) = ↑((u (k t))⁻¹)
      apply QuotientGroup.eq.mpr
      simpa only [mul_inv_rev, inv_inv] using h t
    have hc : Continuous (fun x : d.N ⧸ A => g • x) := continuous_const_smul g
    refine ⟨hc.measurable,?_⟩
    unfold ν
    rw [Measure.map_map hc.measurable hp.measurable,eq,← Measure.map_map hp.measurable hk.measurable,hk.map_eq]
  let μ₀ : Measure (d.N ⧸ A) := d.period.μ
  have : IsProbabilityMeasure μ₀ := d.period.prob
  have he : ν = d.period.μ := uniqueCompactOrbit A d.cover
    (compactCover A d.elliptic).choose_spec.2 ν μ₀ inv d.period.invariant
  intro f hf g
  have hf' := d.period.integrand_continuous f hf g
  unfold Period.term
  rw [← he]
  refine Eq.trans ?_ (integral_map (μ := μ) (φ := p) (f := d.period.integrand f g)
    hp.measurable.aemeasurable hf'.aestronglyMeasurable).symm
  apply integral_congr_ae
  filter_upwards with t
  have ht := d.period.integrand_mk f hf g ((u t)⁻¹)
  change d.period.integrand f g (p t) = f (((u t).val⁻¹)⁻¹ * g) at ht
  rw [inv_inv] at ht
  exact ht.symm
#print axioms domainTerm
end RadicalData
end
end LiuAssembly

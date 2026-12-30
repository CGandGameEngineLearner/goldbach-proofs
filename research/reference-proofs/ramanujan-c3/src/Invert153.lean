import PeriodConsequence152
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open scoped InnerProductSpace
variable {π : G →* End ℂ V}
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem diagonal_symm (h : IsUnitaryAction π) (x : V) {c : ModCenter G → ℝ}
    (he : Descends π x x c) (q : ModCenter G) : c q⁻¹ = c q := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  change c ↑(g⁻¹) = c ↑g
  rw [he,diagonal_read x he]
  change ‖⟪π g⁻¹ x,x⟫_ℂ‖ = ‖⟪x,π g x⟫_ℂ‖
  rw [← h g (π g⁻¹ x) x,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
  rfl

variable [MeasurableSpace (ModCenter G)]
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem diagonal_inv_mem (h : IsUnitaryAction π) (x : V) {c : ModCenter G → ℝ}
    (he : Descends π x x c) {μ : Measure (ModCenter G)} [MeasurableInv (ModCenter G)]
    (hm : MemLp c 2 μ) : MemLp c 2 μ.inv := by
  have hp : MeasurePreserving Inv.inv μ.inv μ := ⟨measurable_inv, Measure.inv_inv μ⟩
  have e : c ∘ Inv.inv = c := funext (diagonal_symm h x he)
  simpa only [e] using hm.comp_measurePreserving hp

#print axioms diagonal_inv_mem

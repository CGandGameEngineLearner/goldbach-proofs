import Space154
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable {χ : Subgroup.center G →* ℂˣ} (A : Phase χ)
  [MeasurableSpace (ModCenter G)] (μ : Measure (ModCenter G))

variable [BorelSpace (ModCenter G)] [μ.IsMulRightInvariant]

theorem rotated (f : space A μ) (a : G) :
    (fun x => f.val (x*a)) ∈ space A μ ∧
    eLpNorm (coord A (fun x => f.val (x*a))) 2 μ = eLpNorm (coord A f.val) 2 μ := by
  let b := fun x => f.val (x*a)
  have hb : Cov χ b := by
    intro x z
    change f.val (x*z.val*a) = (χ z : ℂ) * f.val (x*a)
    rw [mul_assoc,← Subgroup.mem_center_iff.mp z.property a,← mul_assoc,f.property.1]
  have cb : Continuous b := f.property.2.1.comp (continuous_id.mul continuous_const)
  have hm := (coord_cont A hb cb).aestronglyMeasurable (μ := μ)
  have hp := measurePreserving_mul_right μ (↑a : ModCenter G)
  have ht := f.property.2.2.comp_measurePreserving hp
  have he : ∀ᵐ q ∂μ, ‖coord A b q‖ = ‖coord A f.val (q * ↑a)‖ := by
    apply Filter.Eventually.of_forall
    intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    change ‖coord A b ↑x‖ = ‖coord A f.val ↑(x*a)‖
    rw [coord_norm A hb,coord_norm A f.property.1]
  exact ⟨⟨hb,cb,ht.mono hm (he.mono fun _ e => e.le)⟩,
    (eLpNorm_congr_norm_ae hm ht.aestronglyMeasurable he).trans
      (eLpNorm_comp_measurePreserving f.property.2.2.aestronglyMeasurable hp)⟩

#print axioms rotated
